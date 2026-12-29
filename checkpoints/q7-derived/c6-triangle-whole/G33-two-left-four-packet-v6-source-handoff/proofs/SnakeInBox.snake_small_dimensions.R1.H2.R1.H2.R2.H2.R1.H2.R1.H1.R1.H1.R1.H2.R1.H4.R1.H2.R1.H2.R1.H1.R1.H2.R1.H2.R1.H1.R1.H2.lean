import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
  let v : Nat := (if page < 9 then (if page < 4 then (if page < 2 then (if page < 1 then 0x8d08e006ec1ba0668199212419601483f616bc3e01a103e516b475d0fd05ae1a0910c43942ae0abc2b013a42b74390259132825f096c295177022c08ac5da176422a07681d914204d806304dc013c1a809201ac056815c0b84184089c2240b6c2d90b6018206042220a602900a3c219 else 0x279caae1a3495e1a20a5d1a2895c2c6068b2574a5c452111217005c5170c5c116d08c116c4a5b16c88bf2ab45b32300a5a20c04df28883fc22f43f7256c3f822ec9e30fe88bc256113b44b511c443d0e827a42bb20cc2bc0b182c00b9d10e439c26e09d027009c8238239423708d48e1) else (if page < 3 then 0x1e1c77d1db47653104766310876c3320c401a446901a3d16d15a439010084012fb44002fa8be943b42cc0b3cb8e0bb0b8c0ba423c2f4c23b2f40bcf437c1a306841a045251131de0791285078d2b1c78e2844b361e3ca122b14b4d1e40a132b18b351d889e81d7cab01d809e52c64761 else 0x459514e451112544610f12cb8b2d2cb0aed2c6cb1d2c7cccb2c70cca3334d812b28acb29cca2e298118045e114c44d112344590ef280ca0a2810a07281917030589f227b89f027e49f127e8c4927e0c4b45bc929259c9622fdc9612fd8bf535d0d6545dd167458914b448911543b877c)) else (if page < 6 then (if page < 5 then 0x3eecf953b74f383b68f5a3b6cf353d98edc3cd8f591d187471d3074a1758e8f3a34e8c16843d00f483d50f50e853a10ec83b1cec63a04e8039e8e7739d81fd3970e5d38c4e302d54b562d6cb572d70b5e2d60b5d2d7cb60462d188460d14f45151264464b452d10b422d05187460916a else 0x3f6cf673fdcf683f650083da4fda3fd8f5e3f34f5b3fc4f5c3f2d0073d74fcc3fc0b142c40f3d3eccf3a3fbcf3b3ec4ff53cf0fb23fb8a543fb0feb3b8cfaf3b7cfc93b84fad3f60ee23eb8fc827409de27449d6274c9d23f3894e2550951236ce9a3a64fc03a60e973ef8e963ef0e95) else (if page < 7 then 0x36f4dbc3f7907b3f890c64328d873610d853f58fd53f510c435e10c135b8fb742e4d3334acd3033a4ce73db4f713db107431b0c6931a8eef3bb8eed41b506c3b08c313178c60317d03540d0c5c3a80b9e2e70f722da0b6d2d90b702d94b6a2dc8b662dacb6e2dccb672db0b6f2dc4f6a else (if page < 8 then 0x385ce0637a4dc53668d8b3608d7635b0d3633ccc742fe0b4f2b3ca26285c9fb25b08ec20c88151e4876f1a585eb14584070bbc2a209081eb06910214089025408d02640a1024409d02940a8e213878e1d3854e12383ce10380ce02404100f40450c937f4dfb37e4de43ff50bf36fcdbb else 0x24d8926245890923d888d3864811383880e2024db42010d311fe8b131f98aa61f549dc1f3c9531f0c7b71cc471c1c146e11b286bf1d686b1163c57b15b45a914e84c412d44a7127049211f046f11583cd0f243bd0edc3a80e5838b0ddc36b0f683520cfc3052d48b5140acb7f38a0e25)))) else (if page < 13 then (if page < 11 then (if page < 10 then 0xa78bd4058c1112fd0bef2ecc7d31ee87af1eb843710a0427089819c064c18805e4170116423208a4194062d1c5470d1c246f8dee3760dcf36c0dad368cd1d3464d123430d0530b4c29308cc1c302cb0a2be8af42b90ad42a3ca7c28d49c7270c9b826c49a12644986252494524fc93c else 0x40ecf863e40f8f42ecf19421d084420800142190834204bcc2f14e2d2de50854114f8b3e24f883e1ce7e39f0e7939d4e513924e4038e0e3638cce943928e393744dca37248eb35fc8e935ec8522e68b992e608061ffcd801ff8d6a17a85e933244b71284ccc0a842a02fcc29f2fb8bec) else (if page < 12 then 0x3ddc07701e4fc73fa89d80bb8fd71dc8f823cd00f63e35013038cf783decd2f043c0910bb45a802840e218d89cb275074b27549d7273c7491e1802906ac2490ad900a3128b26257cb692c68a2d297cd3224310b62978b611ad4f923a8ca563d14fc6431cfc443150c33ea503d40f0faa else 0x6bcb430a8c2aa0f9017f05f425d0914b623b9004a0134ee50fe404906283df0945088205c9603f3c2a90a943fd011404c3e10e2338683f32d8cac80b2c8180844b393b647d21d3c68935a47731d4c2611c0021d27fd07839482463f941ff0928f85023808d3b610200b28ebe3b80763)) else (if page < 15 then (if page < 14 then 0x46ccdfe34d0d3530ccc342ec0b17296495734f91bd00ac03641a4c3536d82a62d500051c2c87e0fb404e1b6c3e71d5c3e61bfc3dd31207770fc82681b4871400185780fc42c12730eca3dcc9cd072428a0a2028c38a400209587591dd87081d0824c09b0c54090c04b0f84b4e0fd42b9 else 0x23588d5233c8d3059826017445cf17385cb171c5ca172027e0a0c2850a0827b09f427f09e827c081420905ac68116b00260bc82f31098d9b3670dc73720d3a35e4d3935886a31eb07ab3890e164724d3f471cc9e327cca62ec51bc2c551bb27811ba27891b946e08b925551b746d51b4) else (if page < 16 then 0xc86dd0fc003e1a680381a6c5a723882b41d4005a0104f9342243ec1e4cd3836d43e9011004727f49ce11d4f8c313495927d00430fa095a30e46df2e486de087cd8c0b08b5a1a64b530b1c6d53574411003c7a91e987a21e8479b0038025008c021007401c0058013004801017108d1 else (if page < 17 then 0x93c1e11a189ca091024d091cbce19d025310242b21a1ca011e102f00144d221e042a409489ea09702bf0b0c25019cc67019c867719c4d3c415101f2d4118c3af431d01009d90fac9fe0f7802a0a9c3ea1a78c36113c70d09cc6d310281d210a803c1a7cd601a94b591a309dd0fb8ff3 else 0x11ca3b0c7950d083a51a0c3db0d0c32e0d1032d1dc0e1b0b7ce1400d426200ccede35dc24b1de89ed27ac77427b02650cc07751a5077b099c264402c69709a896434847820f8874d1c24fd32ca03ef1a38c62095c6850ce02f617782f125942d71e0c3e3)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 9 then (if page < 4 then (if page < 2 then (if page < 1 then 0x9611f809407a20954346350402a35243fd16e43e91a343ed16d87660fec5b71a304011df49eb14e0bf23c391f8099c32e47e11f80f6c25326649ea3c3c68f25c09d527002520d1027526b899a1e7817c19ec68e1a580351e84339169c223094433447e020e47e03eb09940003898697 else 0x2810acc1a5096c1a40a7b1a4896a2cd869325aca7a47e11f847e0e4247e11f816f48cc16e8a7916ec8ca2b2c5bc232ca7847e0cfa3e5440423243fe25a43ff2318a0110088c725991f840dcfa147e11f847e03d50958bf640c50322c2c7830f8d1f809e51f8405c99827f069534e47a0) else (if page < 3 then 0x25d8dd447e026947e11f800d11f847e11f847e11f847e11f834f8e1547e11f847e11f847e11f838c09ef1e1832f34fcdd933ecd912820eff47e11f847e0be547e100647e0dc21e0479b28d07972bac79828bcb581e64a302b8cb6b1e68a312b90b531daca061da0acf1da4a022cdc76a else 0x47e11f847e0f5b3df51f847e11f83e24ef92fdd1f847e104047e11f847e11f8409d007441110547e09e81c411f8092c9fa47e11f847e103b43691f80d151f847e11f825c91f847e11f83e3478447e11f847e11f847e11f847e11f847e11f843f441c47e11f847e11f847e11f847e0bf9)) else (if page < 6 then (if page < 5 then 0x47e11f841290533bd90d74360f5743ecef83d610d947e11f847e11f83da51f847e11f847e11f847e11f847e11f805690fc3ef11f847e11f847e11f847e11f847e0b3b47e0bd534f4b863760a7d29f0f7e3500dda3858f8047e11f847e0ef73df102547e0a1440151f83e311f847e0d38 else 0x29d4a73258510340106bd4060fa03e88f823fe0f8b4084f7f3fd50393e28ff6407cfa34064f5f3f70f5c4078f5d3f690243d78fdb40750463ea48fe3c00fd93becff43bf4fd6400cefe3f5cff138b51f847e11f847e11f847e0dcb47e11f8406841147e071147e11f827c91f847e11f8) else (if page < 7 then 0x47e11f8038508547e11f847e11f847e11f847e11f847e11f847e11f847e11f847e11f847e11f801dd1f847e11f847e007547e11f847e11f847e11f847e008b02311f8013c77c47e11f847e0ef547e11f847e0ed94008eda3bf07760480f983d587511d4c68503809ed27b09e20af009f else (if page < 8 then 0x47e11f83c9d1f847e11f847e11f847e11f847e11f847e11f847e075747e11f847e11f809211f847e11f847e11f847e11f847e11f847e11f847e077b2d5901609986910910a270868e3438f11f847e039447e11f847e11f847e00f4098d1f847e11f847e077a0b3cc4b259408f47e11f8 else 0x1dfc24a47e02411d28b6c1d891f8090d1f847e017e47e018847e03e847e02aa47e01ad47e004a47e11f80ac4f0c47e0f0b0938e4310011f847e09f647e09e147e11f847e11f847e11f847e11f847e0ffe0ab11f810342b047e097747e08231d6d1f847e11f81d74aec47e11f847e11f8)))) else (if page < 13 then (if page < 11 then (if page < 10 then 0x47e11f847e11f847e11f847e11f847e11f847e11f808711f83fc91f847e11f8366c2c847e11f847e11f836b51f847e11f847e077e47e06a00d0cce80b306dc0ab40040fe46e247e11f847e11f847e03f847e0ffc1b651f80f748891c70dc70fbd1f80fd404b47e07600fb878033a83e6 else 0x47e11f81a885b047e11f847e11f847e11f847e11f847e11f823b11f81d611f847e005800f83f41e74dc60fc404147e11f847e11f847e00441a2ca1b278d1f847e11f847e0c50259c0400fc11f847e11f847e11f847e03aa47e09681b991f824111f847e11f847e11f847e11f847e11f8) else (if page < 12 then 0x47e11f847e11f847e11f847e11f847e11f847e11f847e11f847e11f847e11f847e11f847e11f80a0431e0fcd1f828703e7009d1f80ab83f247e11f81a951f8116071547e11f809e86da074043300e86a635203680fd902200c06e40fdc03c1a851f847e11f847e11f847e11f847e0036 else 0x47e11f847e11f847e11f847e11f847e11f847e11f847e11f847e11f847e11f847e11f847e11f847e11f847e11f847e0c4947e11f847e11f847e11f847e11f847e11f847e11f847e11f847e11f847e11f847e11f847e11f847e11f847e11f847e11f847e11f847e11f847e11f847e11f8)) else (if page < 15 then (if page < 14 then 0x47e11f847e11f847e11f847e11f847e11f847e11f847e11f847e11f847e11f847e11f847e11f847e11f847e11f847e11f847e11f847e11f847e11f847e11f847e11f847e11f847e11f847e11f847e11f847e11f847e11f847e11f847e11f847e11f847e11f847e11f847e11f847e11f8 else 0x47e11f847e11f824151f847e11f847e11f847e11f847e11f847e11f847e11f847e11f847e11f847e11f847e11f847e11f847e11f847e0f0a47e11f847e11f847e11f847e11f847e11f847e11f847e11f847e11f847e11f847e11f847e11f847e11f847e11f847e11f847e11f847e11f8) else (if page < 16 then 0x47e11f847e11f847e11f847e11f847e11f847e11f847e11f847e11f847e11f847e11f847e11f847e11f847e11f847e11f847e11f847e11f847e11f847e11f847e11f847e11f847e11f847e11f847e11f847e11f847e11f847e11f847e11f847e11f847e11f847e11f847e11f847e11f8 else (if page < 17 then 0x47e11f847e11f847e11f847e11f847e11f847e11f847e11f847e11f847e11f847e11f847e11f847e11f847e11f847e11f847e11f847e11f847e11f847e11f847e11f847e11f847e11f847e11f847e11f847e11f847e11f847e11f847e11f847e11f847e11f847e11f847e11f847e11f8 else 0x11f847e11f847e11f847e11f847e11f847e11f847e11f847e11f847e11f847e11f847e11f847e11f847e11f847e11f847e11f847e11f847e11f847e11f847e11f847e11f847e11f847e11f847e11f847e11f847e11f847e11f847e11f847e11f847e11f8)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 9 then (if page < 4 then (if page < 2 then (if page < 1 then (0x2f01680ac017d80bc05a02b9402a00d003801800a404c0089402a00d003801800a4048008ce02f013801f7017809c00f9c05e029013de029013801e480a403200d0050025011001308104042011c2041010806608084032011c204101080760808403a0118202100e80670810404201f8202100f80460808403e0198202100f80763e11d8f84463c05e01f008003e01a00b003a3c09e01f008003e01a00b003a3c09e02f008003e01a00b003a3c09e02f00f804001f00d005a3c09e02f00f804001f00d003a3a1118e02700b802000e806802800c8e02700b803c01000740340148e02700b803c010007403400c8e02700b803c010007402800c8403a01b006db01d80740376c03a01b005f601d00d802ed807c03a01bec03e01d00dfc03a01b005d900c8054013c806402a009b203900c805f900c805c02bf00c805c00fe80d403a0158a02500a803400c00540240048802400a002000880380180088802400a0030010004401c00c8802400a0030010004401800887023809c01e008003c01400687023809c02e00f003c0140069e02f00f803ef00f803c00f3c05e00f005de01f007802e780bc02200f9e01f008803ef00f804401f3c02200f003de011007801e7804401e00b9a02d00e8036680b402200d9a01d00880366807401a00b,0xef20ec50e980e340dd00da20d750d470d1a0cb60c880c5a0c2c0bfe0bd00ba20b740b460b180aea0ad40abe0a5a09f60992092e08ca08b4085007ec0788072406f706c9069b066e0640061305e705b9058c055e0531050504d80474041003ac034802e402800252022501f701ca019c016e0141011300e600b8008a005c002e0000) else (0x10407e03b017c101f80ec06ff408203d00efd02080f405b0407a02d00efd02080f406b0407a03500ec101e80d405bf408203d01dc101e80ec03b0407a03b016c101e80ec06b3b097cec23b3a05d00f807803b01900a80353a05d01e807c03c01d80c80353a05d01e807c03c01d80a80353a05d01e807803b01900a8035e408203900cf902080e40530407202900cf902080e406b0407203500cc101c80d4053e408203901bc101c80dc03304072037014c101c80dc06bd4072035012f20350128057b01b80d4067c4082031008f102080c405304062029008f102080c405b0406202d008c101880b4053c4082031017c101880bc0230406202f014c101880bc05b2f096cbc2532f08fcbc23b2f088ff03780fc05f2e05700f806002f015009801d2e05701b807c03001780a804d2e05701b806002f015009801d2e05701b807c03001780a801d2e05701b807c030017809801df80bc05600f9684765a1119602b007803001680a804800c9602b00d803c01800b405400c9602b00d803c01680a804800c9602b00d803c01800b404800cd602f015802f580ec05e02bec05e02b005f602d015802f580bc05a02b,0xd610d330d050cd70ca90c7b0c4d0c1f0bf10bc30b950b670b390b230b0d0aa90a4509e1097d094f092108f308c508970869083b080d07df07b107830756072906fb06cd069f06710643061505e705b9058b055d05470531051b050504ef04c1045d03f90395033102cd02a0028a0274021001ac014800e400b60088005b002e0000)) else (if page < 3 then (0x2c00e004001840bc05c02c0082c00e004001840b80580280083f817c0b601fbe05b027807ff817c0b604fc205f027807ff81840be04fc205f02d807ff81840be05bc205f02d813fe817409a01dc205d0268076e816c09a01dac851eb00d803c01640ac0540240062a00d003801800a204e02400438814409a011c20510268047881840a204da204f02680478814409e04dc205102781369e111a701b80bc050027812808c00ea703380dc05e028013c09400ecf02f813c08f9e051027803f3c0a204f023d1027811c01f6c09a04b005eb02d81340973c09a04b005eb02781340976c09e04d025d1c21f8e067023801f1c09e047003e7027811c00f41097d0423b40040010407c03c01c00c004182081020808704102041018e08104062021c104081040738204101c808704082039018e0820408203dc102080f40438204101e80c70408203d01ce0820408203fc102080fc0438204101f80c70408203f01ce0810407e03dfe04101f807ff810407e02f8203f017807ff810407e0378203f01b807e080fc06e02ffe04101f80ee080fc07601f,0xc960c320bce0ba00b720b440b160ae80aba0a8c0a5e0a300a0209d409be095a08f608c8089a086c083e081007e207cc0768070406d506a606770649061b05ed05bf05910563054d051e04ef04c104ab04950431040203d303a403750346031702e802b9028a025b022c01fd01ce019f01700142011400e600b8008a005c002e0000) else (0x17d09ddf425f7d096df423f7d08edf42237c07e02000fa07a03a01700797c07e02000fa07a03601700797c07e02000fa07403601700797a07d01f80f807b03901a8075ec0d605b01dff03d816c077fc0f606b01dff03d81ac0b7f40f605b01dfd03d81ac0b7fc0fa07b02dff03e81ec0d7e40ea05901cf903b81640737607b01e00ee072033015806d7407a01e00ea0720320150069f40f207501adc42c3710a7dc425f71094dc423f7108edc42237004001c40dc06c03401400617007802000e206e03601a00617007801c40dc06c03401400617007802000e206e03601400617007802000e206e03401400616f0a3db81dc07e03801bc0d40660277f037813c05fbc0ce04f017ef035813c05ffc0de06b017f1037813c05ffc0e206f017f1037819c09fc40de06b017f103781ac09f6d0a3db01d807c03801b40d40640167d036813405bc40da04d016fd03881b409bb40d604d016fd03681ac09bc40da06b026c081e40e2069f2071034819ec214fb08506c213bb084bec211fb08476c2111b003800c205e02e01600a0020,0xc650c4f0c390c230c0d0bf70be10b7d0b190ab50a510a2309f509c70999096b093d090f08e108b30885082107bd078f07790763074d07370721070b06f50691062d05c90565050104eb04870459042b03fd03cf03a103730345031702e902d3026f0241021301e501b70189015b012c00fe00e800d200bc00a60090007a00640000))) else (if page < 6 then (if page < 5 then (0x5d82bc15a0abb505682a414bc20c10508247841820a104ce08284132091e1060828413b820a104e82470414209d04cf0830414209fc1050827c123820a104f82670414209f04edf028013e09a04b023803dbc0a004f826812c08e00f6f02f814009f04d023803dbc0be050027c12c08e00f6d02e813c09c04d82480357609f04d822eec13a09b045cf827413608bd8050026412c0940440062c01400910470230110010d0058024411c08c0440043401600a00488238118010d0058028012208e04400433c13e08f045d7827c11e08bcf057824411f9e09f048823ebc13e091047d7824411e08b9f048823c1175a09d046822eb412208d045ce824411a08bca055026811c08c045802a84132091044d48264122089a9048822410f32091044821e040e2061020c081e40c20418103c81c40830207d0308106040fa071020c081f40f20418103f81840830207f0388106040fe079020c081fc0fa041bf85f6fe171bf8586fe12fbf84b6fe11fbf8476fc0fe04001fc0f407603700fafc0fe04001fc0f407602f00fafc0fe04001fc0f406e02f00fafc0fe04001fc0ec06e02f00fafa171be8586fa141,0xd470d180ce90cba0c8b0c5c0c2d0bfe0bcf0ba00b710b420b130abd0a670a1109bb09650936090708d80882082c07d60780072a06fb06cc069d066e063f061005e105b20583055404fe04cf04a004710442041303e403b503860357032802f902ca029b026c02560240022a021401fe01e801d2016e010a00a60042002c00160000) else (0x7f830417e0afc105f82bc13ffe0c105f82df0417e0b704fe082fc16e0afff06082fc177820bf05d827f0417e0bb057e082fc1760b7fd06082f413bfa0c105e82b70417a0ad04efe830417a0b5c105e82d413b820bd05a82b7f41820bd05de082f417609dc105e82ec15b820bd05d82d7e817c0bc05d82c815403afa05f02f01760aa04d00ebe41820b904cfc83041720a9c105c82a4133f20c105c82d7041720b504ce082e416a0a9f906082e416f820b905b8267041720b7054e082e416e0b5f405e02e016a0b204a00d2f41760b5059dd82dc16a0b3f106082c4123e20c105882a7041620a9048f883041620adc105882b4123820b105682a7c41820b1057e082c415e091c105882bc153820b105782b6f81600af055029811c02eee05f02c015e0aa05300bbb81600af055029811c02eee05f02c015e0aa04700bbb817c0b0057829811c02eee05f02bc1540a604700bbf41da0bd056de02c015a0aa0520230059d80bc05802b41540a40167602f01600ad0550230059d40ba05602ac14408a0157582ec15608beb05782ac117d60bb05782aeec15e0ab045f582b415608beb05d82b4157760ad055822fac15e0ad055d782b415608b,0xdbb0d8c0d5d0d2e0cff0cd00ca10c720c430c140be50bb60b870b580b290afa0acb0a9c0a6d0a3e09e8099209630934090508d608a708780849081a07eb07bc07660737070806d906aa067b064c061d05ee05bf05900561053204dc0486043003da0384032e02ff02a9025301fd01a701780149011a00eb00bc008d005e002f0000)) else (if page < 7 then (0x2000f107703b01a00b00384001e20ee0740340160070f1077833c15ffe0f1077833fc41de0eb057ff83c41de0eb8083f41e20edfc07803b41d40e406601b3f01da0ea072033015806cfc07803b41c80cc05601b3f41e20ed056fe83b41d60adf107683ac15bfa0f107683afe81dc0ec075832815406a8083e41e20e9f807483981c80c805401a3c41d20e7054fc83c41d20e78003841bc0dc06c03400c1c20de06e03601a00a00304001c20de06e0360140060fe070037c1b40d604f017bf81be0da06b033813c05eff06f833c13ffe0e106f827f841be0cf04fff83841be0cff0070034419c0cc0640143c01a20ce0660320120050f007003441980c80480143c41c20d1048f8834419e091e1068833c123e20e1068833f841be0d1067f703781a00cf065031811ddc0de068033c19408e02777833c19604fef068833c09fbe0d1067813fbc1a20cf063ef834419e0c7d1067832c09fd60cf065822f9c18e087023e7831c10e04780030417c0bc05c02c01410106082840830106082c4083820b10508106020c105c8107041720a1020e082e416204180830417a041c105e8284083820bd05881070417a0b9020c041820bf020e082fc142041c105f82c4083820bf05c81070417e0bd020ff830417e09f,0xe8a0e330ddc0dad0d7e0d4f0d200cf00c9a0c440bee0bbf0b900b610b320adc0aac0a560a2709f809a1094b08f4089e0848081907ea07bb078c073606e0068a065b062c05fd05ce059f054904f304c4049504660437040803d903aa037b034c02f502c5029502660236020701d801a80179014a011b00eb00bc008d005e002f0000) else (if page < 8 then (0x7e81f7ec0f7ee077f1038f781bfb40dbd606be9034f3819f840c3be05fd1028e68136fc07f72039b3019d880c6bc05f5a02dab015d280968c047420219f00fce80766c0372e01791008c7803e3401b1600b89004c3801e020f10708306020f90708306020f90788306020fd0708306020fd0788306020fd07c8306020ff0708306020ff0788306020ff07c8306020ff07e8306000ff07d03d81dc0be03f4001fe0fa077037817c07e8003fc1ec0ee06f02f80fd0007e83e81e80ec06e01f2000fd07d03d01b80bc03e7e83e81e80ec06e02f00f90007e83d01d80dc05e01f3f81f80fb079036817407afe07d83c81d40da05d01ebfc1f60eb05dfe83ec1d60bbff07e83ec177fe0fd07d83ae000f907b03d01d00d803c4001f20f607a03601700788003e41e80e806c02e00f1f00f707903981ac0b603b7f83dc1ce0b7ff07c83dc1cf0007883b81d80e805801c3c41dc0ec0740340160070,0xac30aae0a990a840a6f0a5a0a450a300a1b0a0609f109dc09c709b2099d09880973095e09490934091f090a08f508e008cb08b608a1088c08770862084d08380823080e07de07ae077e074e071e06ee06be068e065e062e05d70580052904d2047b042503ce0378032202f302c402950266020f01b80161010b00dc00ad00560000) else (0x1e00d505601c0059c00d50560180059aa0ce0560138059aa0ba05600e8059aa0ae05600b8059c00d50540180051fc0d505181fbf81aa07e011fe035414607cfc06a81f0047f00d503c008fc01aa0a30387803540e0023e006a828c0c1c00d5030008f541740a301d6a82e8074023d505b028c06daa0b401a008f5415c0a30176a82b805c023d5056028c059aa0ac016008f54150028011ea82780e601ee006a82780c001ed5067027809c01ed5057027805c01ed5056027805801ed5054027805001ed5051827803daa09e011807b5413007300c70035413006000c6a833813004e00c6a828c130018d504c008c031fc0d503f004fc01aa070009f003540c0013d50670138027aa0ba01d004f5415c02e009ea82b0058013d504f0078027fc0d504801f8021f80d504801f0021aa0900398043c01aa0900380043801aa09003000435419c09002700435417409001d00435415c0900170043541580900160043541460900086a8240046010d504f024003c010d5048004c0219e0cb060813c096041cb0638304096047020f1c18dc7023404103fe07f,0xcad0c710c350bf90bbd0b810b450b160ae70ab80a890a5a0a2b09fc09cd099e096f0940091108e208b308840855082607f707c8078c0750071406d8069c066d063e060f05d3059705680539050a04db04ac047d044e041f03f003c103850349031a02de02a20266022a01ee01b201830154011800e900a000570041002b00150000))))) else (if page < 13 then (if page < 11 then (if page < 10 then (0x13409600dba04d025d180cc056027012008e0069a005ca04daa04d9a049cc0475808e7011ca023d804ee013a804eb007802e3809c00f1c02e0078e00f003c7004801fc0120078c0271802e600b8c00f3003f02377ec4358eb034ee5e325fe03e01aa07c03c7f03540fc073f806a81e00e7fc0f006a81f80e1f80f006a81f00e1e00d503981c3f81c00d503f0183f01c00d503e0183e01c00d503c0183801aa0730307803801aa0700307f035419c07e0277e035419c07c0276a83380e604ef006a83380e004ee006a83380c004efe06a82e80fc03ad505d01cc075e00d505d01c0075c00d505d0180075aa0ce05d0138075aa0b603980db801aa0b603000db801aa0b403000d3f81aa0ae03f00bbf01aa0ae03e00bb5415c07301778035415c07001770035415c0600176a833815c04e0176a82e815c03a0177f035415807e0167e035415807c0167c03541580780166a82b00e602c,0xaa90a880a670a1009fc09e809d409c009ad099a0987097409620950093e091e08fd08dc08bb089a087c0869085608440831081f080707ef07d707bf07830754072506e906ad067e0642060605ca059b055f052304e704b8047c0440040403d50399035d032102f202b6027a023e020201d30197015b011f00e300a7006b002f0000) else (0x74839c18fe40ea0730390145d60a3e7051f5839f5412bea0d5dd06aec835754127e60d5db06aeb8357a81b40ce066032c095d40da066032c11404ae606b03381900c70437303581900c7043011b941abaa0c9b3051d5828e9c1474a0a3cb046822eac11a08b9b046822e3c11a08bc7053821f1c12e087c7047821f1c112087a7044821e5c112087a3045d1821e2c10fec0e7dc0e7d40e7ec0d602bf606f035ed03580af781b40d79c08e027ee067023ef033811f4819c08fcc047ac047cc0d79c047cc0cfec0b601bbe05b00dfb02f816f9804ed804f9816f6813401b7409a00dda05d026d102680376814409b740a204d,0x78707650729071406ff06ea06d506c006ab06960681066c0657064205f905b00567051e050904f404df04ca04b504a0047e045c043a041803f603d403b20390036e034c03370322030d02f902e502d102b0028f026e024d022c020b01ea01c901b501a1018d0179016501440123010200ee00da00c600a500840063004200210000)) else (if page < 12 then (0x7083781aa0d005071c1820a10278078020005e1060828403c010002f803b41d40e406602b2000f107703a01a00b08003c41d60d005f02c015e08e0176f027803ffc1e20e506082c015f5c080037010407c03c01b80c005e02a0148083c81de0e406782bc145c20de06e03581a80d006403041400989a010407603701a8017f81f80f807903c01c80a38003f41f40f407602f30417e0a301d00b800b0007083541a00a08003841bc0d50504001c20de06a82800c17e07f03800e606e02f010400b1805b028c130041010005800b7c09e00fd505c028013209600c47008203b0100074034005da06b030417e0360170017341820b104e826812804100e75833c17c0b0057823811602ec105b82bc1540a904700bb8419e0c105f027c12c08e00f77039c1820be05782a411c02ee706382f81600af04700baf81600af051823805dc20cf060827c134096047007ac008003081780b8050010554005001800910048013c06002000880300111002800c00400110070032000bc04101f00f0070030010007c03400e8003fc1fa0e506082ef8e067027df01f808003e81e80e205b02680f2e00f004001f40e206e028010405be80c105f82d41640a4020df01f808003f81f40e805c02080efd01820bf05a82c814804101a5f01f808003e81e80f206c02080d7820e106f03601a00b10307603041720ad055029008202ce80717075039af00f804001f40f207602c010406bf80f8078028c102041e8067830417c0bd051810405c02800f57e051f602c015a0aa0520233541820a301a7d02f81760b2055026bec1d60abfb07783afb41d60abfb07683afbc1da0ebe7063829fdc1ce0c7ef073831fa41ce0a7,0x1347130b12b4126b122211d81167114610fd1066101d0fa00f560f000eb60e6d0e300df30da90d450ce10cc00c770c200bca0b670b040aae0a4b09e80992094908e6088f085d07f907a2071806ce06ab063a05c905730502049f042e03d70374034202d10288020b01f301aa017b0132011000ee00cc00aa00880066004400220000) else (0x220050027810405201f0088022fc08003f81cc0bc03e880140082029010006402200e88014008202d00e804401d6004001f40c205e027808003a011e084b82200ae04801b80a003001780a402200e003c4008e0300100044018007ac04e01b00b803c01800b405402000e80680199806b02e013c09a04a02080b40400110070033b583f81f0081020c001c20de06c033c182091aa804f008803c009550220050027810406002d00e80440090007083781b80cf0608246e007f03e81c409e0410168046aa00bc02200f0024400a004101800b403a011003c700b804101680740280118e017008203c00e805002200cd340d5aa8023fc04001f40e807103701a00b8041016fe83e81d60e106d830415b10028010406002d00e804401d1e04f01fc09e04100f806802200eb803c010007f03881b009e041008d5409702b80dc03e01800bc05a0290070012aa013c05e00f0027903c41de0e4067828b820ff07d03d81dc0de03f7f83e81dc0e706f030416e07e88014009e04d01800b404001f008e082c4126041b805a02a014009304801040732e057019c08e03e01800bc01d2805401a008203701800a404c0248e016c09a04101e007402200c005f042fc0fe03f81d80dc05e01ee082b413a093048cb815c06e01f00c005e023c1057824c12201ef004001f40f407103701ac0b805002080c003bfc0de067a001fc0e204101f00f007002901067830415e0a004f824c03d1c04e017008203b010007c03a00ccf06082e413e093020807af014008203e01800b403e01a00880380177003c81c40dc06c0338104061c7073833f9c19e0be05802bc10f9806c02e013c09a04a02080b40400110070033f41e20ee07583a01820b0ac04501b009403c01800b405401a00700300178209e04e02040bc05c020808003e01d00d0038019fe0f2077839019e0a2e505e02ec0820310088016200f0054024008202000880177c19e08f8083fc1ba0da06a03301832e05701b80d604101f00bc05a00eee06082f815e0a6048823bb819e0c105f02bc154091bf01fc0ec06e030817808201f,0x17ca1766171c16b8166115f0154b14f4145d13c61387133012f11271121a11b61177111310bc1058104010280fab0f550ef10e800e0f0d820d430cfa0ca30c400bcf0ba00b3d0ad90a6809f709930957090008c4082d080c079b074506d4067e05f50591056e0525048e043803a102fd02b4025e01fa01d80181011000ba00640000))) else (if page < 15 then (if page < 14 then (0xb4c57fed60f803c70237683800c1bbc1c0060d6069b067013b4e833809d97c190048c900ba01d62005a00d2fc02b0059c58dda0e4032672324d54043001800955011400a00271819dc60274001fa0f1068033c19a0c105781c23c07f027810403e01a008803afc0fe06081fc0f407603701780832408a04200c805402400b404a02200e805402401100480180090007903841be0cf050013c03da702000f107703901a80d006603040e004c0144001fc0fc079028009e04101800b403a011fe07e03c81820a003f01f40c2054027810406002d00e8044009fc0de06783041460a004d01f805c01e8883f00fc07d03881900b8050027810406002d00e8047781820bb050027c13409600f4001fc0fc079030414007f03e818009e04101f00c005a01d008e4a05d027807401ebf05c00fe07103501900b405602a013c08203e018009c044012008c001f80f206e035419e0a004901f00c004ffe04001fc0f406e02f010407c03c01c00c00411c03d816c08202d00e8047f010007d03d014009a04a01e00b403a00c8003c81cc0e0068033c1820be04f02480e0060017007a000f2070833c1820be050027c12408e038018003d900a804c02401040720150048018009c00d505c028012808803000623805502080b403a0119701b807c030017809801de40ee072030417c0af054828812408e0176782bc144092047ff83901c20dc06a033c1820a0ee075830417c0af054828812408e0176402a013008904300233015809c04682280199809c048023411400ccc056027012008d006510248114086fe03f81b80c204f02080ec06002d00e804401400900300123803c010007402600cde067830415e0a004f826803dfc08003f81e40dc05e02080f80780370180082000f2070837019e0a004901c00c004f00f7903841ba0d906a033c1820be050027c12408e00f4f01780b804101f00ec04001f00e80380192c01e00c005a0230064001e40e106f833c140092027c0010407c03c01800a4040019008803801955009e01f00780123809c02e00f005a02000e80680239201740b602080fec00e004001840bc05c02780800231e04f017807c03b010007c03a00e,0x18cc18b4188f185d1838180617e117bc17971772174d171b170316d1169f168916731602159e152d146113fd136312d8120d119010de107b0faf0f700e970e0c0d750d1e0c940be20b3d0ac10a5e0a1409bd093308f70894081707ce0785073c06f306c4060605bc055904c204370393030902bf025b01d10192012100e200710000) else (0x2e20ea03d01b80d806b02500aac20ea03d01b80d806b02500aa3a0ea03d01b80d806b02500aa760ea03d01b80d806b02500ab9810c07603701a00ce046013005801c008003ed03300f406c02f01700b6050026812803400cbf83680f405e02e016c09401ab883680f405e02e016c09401ab083680f405e02e016c09401a9d83680f405e02e016c09401a8e83680f405e02e016c09401a9783680f405e02e016c09401a8f83680f405e02e016c09401a9683300d805c028013409400cb883300d805c028013409400cbe83300d805c028013409400cb083300d805c028013409400c8e83300d805c028013409400c9483300d805c028013409400c9783300d805c028013409400c8883300d805c028013409400c8f83300d805c028013409400c8e822809402a00d003801800b97822809402a00d003801800b97821808c02600b0038010007b4c09c00e5a604c0062c00248114086009002800c004b005550490240024010afc09204800480215f8aaa09200976a39f83c81e007203874107903c00e4070ed474107901cba183c80e5d08e060ea07201a80c9d00e2e0ea03574238183981c806603274038b83980cd748b4e0a204f008803d748b520a20115d02d38288045dac1fc07eed60fc03e76a3a1f4038183900c9cf8e2fb141b40d602d015b7703681ac05a02b6ec06b015b4e19cc190048c94623c9462105d00eb2418871117e415c02ec445fbc400ae0176202fcdfa2e9df805400a2fd174415802cbf05d1ba05a9b50581,0x114610e2107e101a0fb60f1f0e880e240dc00d5c0cf80c940c300bcc0b680b040aa00a3c09d80974091008ac084807e40780071c06f706d2066c062005e105af0563052404f204cd0481044f040303d103850353032102fc02d702bf028d0275023601f701d201a001880156013e010c00f400cf00b7009f007a0048003000180000)) else (if page < 16 then (0x53825c07203701900bc050027812808203e01800bc05a0220090038014004f2078835019e0c1057828013e09204700b803d840bc055028010405a01d008e4808f03f41b60c104901780ae03e011008003e01d0090038009888ba00fe079035019e0c1057828013407e017008803d2e09601c80c805e02d01580a804f026810407c03001780b404401d009004401c004c400db06783041440a004d00b804401ed806483041520a004c82500319201fa0fa060827c13402f01680ae3c05e01f008003e0160076f035c19e0c105d828814009f04d024803d55025c06e027810407603001780b4009920aa811e07e836c1820af02f010404001f00e805801c004e80717051eee36283681ad0007f03c814007f027810406002d00e8046fd169c1dc0c105f02bc15408e01700a0045d08e060e403501980c90007e83c41dc0e406a034018e0c105781c2000fe07902800c004f02080c005a01d008f402aa071825c0e5027810406002f016807c01c004aa812e03f819c08203001780b401c004b803c00fe07103381400920410187903c41c80d606703201820af04f823805dd081e20d5063830413e08e03301900ac02e009eb03381900a380039418207f03981c00de04fb801fc0e20500278134082030016f4038b81bc09e02faa812e08f01b80bc04101800bc04001f0070012000fe07903401820a003f81900c004f02080c005a01d008dc00fe071037014009a04101800b77814409fe20de067830415e0a004f823805c01ee846c5072038018e06603201800ac047ee06f02f81600af050027c11c02e00f4b80fe04f02080c005e02d007002e000fe072834019c0c103801ba5c07f037010406002f013003a000ee068032418209303c01cc0e0041c445a707003781820a004d02380c002e011007afc0fe06081fc0e606e02f01065c07f037010406002f015003b8019e0c1050024c0c002e00f74238b828c0d4066e406a03301900b405602a0088025c80d4066032008802400a0030012ee07203501980c8022b681c80d4066032008ab207203501980c8022a881c80d4066032008a4a07203501980c8022e405a02b015004401200500180097b01100480140060025d404401200500180096d01100480140060025640440120050018009510110048014006002494044012005001800915011004801400600243c04401200500180090901100480140060027503680f406e03601ac0bc05c02d812805401a9683a80f406e03601ac09402a,0x1c371b441aad1a4b197d18c917bc173c16d91666160f158515051444141f13ed136212d5128911fe117310cc104c0fdb0f510eb70e880e240db30d740cda0c1b0baa0b890b0c0a8c0a0f099e093a08d6085807be075a06f60693065405e50576052c04e20498044e04040395034b030102b7026d022301d9018f014500fb00640000) else (if page < 17 then (0x71c25c0eb06a8328138086033813407402f011004802200f00676b0be05b02c01580a003ec1d60d506882400da06a030817c0b805b02b014009a03e01e00c0058020004ea833c0ac04d025808803bdc0be05782b411c08b0174400a0029010004401c00cc900bf05781780b8022010007401c00c88014005e0200088038019e40d5067813809a04be106a833c18e09d0458073301940aa047022c0d805c01680a804001d0088033811bb4ba055506a833c04201d0095d008f02780bc022010006802c00ef206a833c0ac04e026812c04c01de826ef0b803c81aa0cf04f81c80dc06c0300140061d042c00f207703ac1940ad05501c80c205e02e01400417401c20d5067828814002200f004802174038e0a204902180ce01200270237683fc1aa0cf0488182c007103081780b80500105c02800c005a01d00d004401db00b802d015008003a01a0088033b599201d60ad04f822c07e02fd805c01780b405402000e80680192e01d80bc05a02600776b097035419e09104581cc0dc030017809801d8802580ee06a833c14408b03600b4038013008803c019aa0b104e822c039aa09d047822c039aa0ab04e822c039b809d04d025011801cd505e028013a08b00e70307903a81cc0e403271c1e40d5067832f020703401820ad04e824411daa0ce060813805801c0086482aa04781e40e406782f81600a202f010404001f00e805801c004c400ee06782f81600aa051024805d0007f03c81a807f039013c08203001680740237003f81c40ca04f02080c23805b02080b403a014008c780fe07202b015009e041011007c03a012008803800c0048f01fc0b604f020807c03a0110074001fc0f206a01fc0e4064027810406002d00e80478103501820a103001680ac054011007af814409fca0c1050818003c013e506082840c005500f7f038814009e04d02080f006002d01500330417c0b0051828411c060017007ae9155414409e01100780255541e40e406a033c1820be051028413c08e030015005c02200f0048022009c1050818003c018009c001fc0f206a03040fe072032017809e04101800b403a01100700138b03901a80c105081900c0054011007ba01c5c0d4066ba009e011007b7684001f80f206a034019e0b004081fc0e40700320107a085f02000fc079034019e0b005102000f4072038016c07801df106782f81600af055029805d0007f03c814004f02080c005a01d008c001fa0f907603701820b5,0x1be71b1b19cb1975191f18c8184817f117a8175216ae163b15c8155814b113fd137d131712be126712051196113010c110770fdd0f290eed0eb10e750e2c0de30d970d5a0d520d4b0d420cf90ca30bc80b550abd0a660a0f095008df083a07ba079907500707067e060e05b504c00477039e031e02ec02ba0206013800d500570000) else (0xed67032fc03f01e20ed072035419e0c1056828811807d03601900c205c028013c08203c0178088040010cf051024812208fed65d008003d81dc06102f813c045c0cba00fd076835419e0ad05102300e406c03201840b805002780bc0440200086ef06a833c1600910460180021d80d506781840b805a02b014009a02f011008003b5f81aa0900085d007883b01c20d50678288044010d5067828c11806c02e015809a04a01600740217402000f1076035419e0a20110042000ff07d03781aa0cf05f02300fc06c02e015809a04a0160074021d04ba011d07e03c819e08003e81c80d806102e014009e03c0178088041fe0fa078837819e0be03f6a833c10007202e01680ac05002680f005e022010007401fd041f80d503e74137797401fa0ec06a82b411806c02e014009e02f016008804000a0026a833c0b8056028013405e02201000740197401e20ec06782f015a09f04900880240100050012000f1076035419e0a2048f1707e83b01aa0bb03e01c80e006ab805b02780f005e02000f807401c00cb002000c205c02d814009e020ed617e07e83ec176080037016c09e02fe8217007e83c01aa0bb03901b00a004f017eed0bf05801fa0ec06a81900b805b028013c07402f01600838185f81fa0ec06a82b40c805b02780be3805c02d80ec04001d006702376835419e060024008803c010ed66ef07e83b01aa0ad03981700a004f0178082f80fc06a81cc0d805c00ef6b37785801fa0ec06a82b40b805002780825806b02680bc05a01d0065f025811c07583540e606c02e00bc05a02000e8033f41d80eb06a82efa09bbcba0160075835419e09a04881c80b8050027808804001ee825d106a81c80d806b03081780b8050026812805e020006741075835419e09103901b409a02ddde0d5067827c122060e82160075835419e09103901840bc05c02800835419e05c02b014009a02f011008003a011e106a833c13e09a047007b7784001aa0cf04f81c00c004f00f4001fa0ec06a82b6f80fc06a81cc0c205c01e74307583540e606d027813406002d00e8047b599201d80eb06a80f403bc7067813e3805c010007402600cd506781700ac050027013405e02200eea833c1460a00300078021aa0cf050018003c01300875035419e0a3048816c03a01be2e1c7075835419e072036813405a0220090043a083e81aa072036813405baa0cf051017c0ac04e0268088024010007f410b003ac1aa0cf06502b415407203081780b805001062106a81c80da05e02e016c09a04a016808003a011,0x1cd81b881b4c1ad919d7197118cd189b18281791171e1645155d150714491417132f12a511fe11a7113410b810540fd40f470e860e060daf0d3c0ca20c4b0bbe0b670ac20a8609b808f708840838079e071406be064b060e05b7052a04d104ae046403e70391033b02d8023e01e5015b00a70000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1145 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<4554 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank) i else 0x8000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001002201000208002000020040000100020001012100180021000800500010000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<4555 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<4555 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<4555 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<4555 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<4555 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<4555 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<4555 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<4555 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<4555 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<4555 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<4555 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<4555 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<4555 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<4555 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<4555 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<4555 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<4555 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 57, refAt (1088+i.val)<4555 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1145) : refAt i<4555 ∧ rawSeed i=rootMask (refAt i) := by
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
  · by_cases he9_13 : i<832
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
        · have h := seedPg12 ⟨i-768,by omega⟩
          rw [show 768+(i-768)=i by omega] at h
          exact h
    · by_cases he13_15 : i<960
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
theorem seedOk (f : Nat → Bool) (h : ∀ j<4555, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1145) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<4555, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1145
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1790398c00e40e63053f0398c1f740e6301e103b341c8e107a0723828781c8e0ada072382b481c8e0ade072382b881c8e083a072383a281c8e08460723819d81c8e0bc20723837f81c8e06b20723813781c8e0e62072381f581c8e06920723829f81c8e00720723821281c8e03be076682d0c20f40b43041502d0c11f40b43033f02d0c09ec0bc1051d841e814760ada051d81de814760936041c825fc20f4097f056b025fc1574097f0647025fc0fe4097f08df025fc2334097f0707025fc1074097f02b5025fc0cec06fd014d841e805361076014d8287805360a1a014d8391805360ae6014d82b6805360ad6014d82ad805360ad2014d82b8805360ace014d82ae8053609e6014d827b8053609f2014d80b680536029a04bf8262812fe0e7e04bf83a0812fe08fe04bf8392812fe0f8e04bf8266812fe0fc604bf8265812fe099204bf838d812fe0dd204bf838a812fe0e1a04bf8382812fe0e5a04bf837f812fe0e8604bf8324812fe0b7a04bf828e812fe07fe04bf8175812fe0b4204bf81b4812fe0e6e04bf83be812fe074204bf8201812fe075604bf8463812fe097e084f810b8213e021a084f80f2808220efb083b03bec05b40efb04c503bec15a40efb03fd03bec1df4109f02230427c12fc109f03930427c1bc4109f003f0427c021c0f05077d81fe81df6118e077d810b81df60efa084f84628213e010e06f082d0c20f40b43083b02d0c0bac0b4303ff02d0c05b40b43057302d0c15c40b43089d02d0c0eac0b43040302d0c12fc0b43039f02d0c231c0b43010d02d0c0ff40b4302170104414761076051d8286814760ad6051d839f8147602da051d825e8147601f6051d811481476118e051d80c7814760406051d80a88147603e2051d809a8147603c2080c8262c20ec098b00b50262c06b4098b022f0262c216c098b01d100de4053609e6014d82ad805360de6014d8263805360e32014d8388805360ada014d80a681316098a051d81b9814760936051c8262c20f4098b083b0262c13cc098b055b0262c1bcc098b04c70262c1c64098b07110262c0534098b056b0262c1574098b06470262c0fe4098b016d0262c143c098b070b0262c15b4098b04f90262c0e1c098b051d0262c0aec098b08ef0262c0cfc098b02510262c094c098b037d0262c09b4098b02770262c1ddc098b053f0262c061c098b08c70262c08a4098b022d0262c1214098b08d50262c13140b43036702d0c0d6c0b41077781e081dde0ad6077782ad81dde0aba0777822381dde102e077781b381dde0dca077782be81dde0a72077781ae81a9a0a7f083b029fc042c0a7f0039029fc006c0099051d841d814760ad6051d8286814760e76051d8287814760ada051d82ad814760ad2051d82b3814760aba051d82798147609ee051d820a814760846051d83a28147606ce051d807d814760452051d837f81476118e051d8396814760406051d83828147603e2051d83868147603c2051d838a814760e72051d837481476099a051d838d814760fc6051d826581322070f083d01c3c15ac070f055d01c3c191c070f03f901c3c15b4070f055b01c3c0dac070f036501c3c1c1c070f041501c3c15f4070f072d01c3c0aec070f08ef01c3c0cfc070f06ff01c3c0944070f025301c3c0df4070f074301c3c09dc070f03c101c3c0d74070f06e501c3c14e40d4d014d841e805361076014d80b6805360ada014d80a680e1e070e051d820181476075e051d846381476042e051d824d814760846051d821281476021a051d80da8147603be0208824dc20f40937083b024dc0c7c0937031d024dc23bc0937033f012840e1e10760387841e80e1e029a038782b580e1e0aba0387832380e1e07f20387846f80e1e119a0387838380e1e08460387815a80e1e01f60387811480e1e06fe0387846380e1e065e0387810180e1e03e2038781fe80e1e03be038780f180e1e084a0387820c80e1e05ea08d880a6c20f4029b03b500a6c2274029b0707046f401d610760075841e801d610f600758451801d611a2007581e2801d60a1600758003801d611c200758000801d61122007582b6801d60ad6007582ad801d60ad2007582b3801d60aba00758279801d609ee0075827c801d60e420075838f801d6099600758266801d609920075838d801d60dd20075838a801d60e1a00758382801d60dda00758396801d60dfe00758472801d6056600758474801d611ce007580a6801d60a220075828c801d60a3a007583a1801d60fba00758324801d60dca007582de801d60e4e0075829f801d609760075805a801d6035a00758117801d6037a007580e6801d603a200758102801d6109e007582df801d6116e0075803a80e1e07d6038780ba80e1e02e6038781b480e1e09360387822780e1e09860387842080e1e05f2038781c381dde07560777830880e920a7f083b029fc15740a7f0725029fc0dac0a7f08f1029fc03ec11a9014d841d805361072014d841e805360ada014d843d805361146014d846880536078a014d828580536000e014d8470805360ab6014d8279805360ace014d82b4805360e42014d8265805360992014d838d805360dd2014d838a805360e1a014d8382805360e5a014d837f8053611ca014d8477805360e3e014d8376805360566014d84748053611ce014d82ae8053609ee014d8266805360e4a014d8000805361122014d81e7805360ad6014d827a8053609f2014d81f3805360e76014d839e8053611d6014d846a8053601f6014d81148053611b6014d846b8053611e2014d81b8805360e7e014d82bb805360b12014d82c580536016a014d80d6805360e6a014d80de8053603a2014d82df8053607d6014d80a6814fe02ea053f80b9814fe1016053f8456814fe0e56053f8136814fe079a053f8180814fe0c8a053f846e814fe04c2053f812a814fe008e053f81fd814fe075a053f81e5814fe0a7e077781e081dde09ca0777837e81dde0f2e077780c881dde00ee07768478c20ec11e3083d0478c157411e307250478c23c411a9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x22700e7c06f4039f01c900e7c0734039f01cf03a0c08140e8305b103a0c144c0e8301e103a0c1f140e83015103a0c22ec0e83013503ee41cc6107a0731841d81cc60ae6073182b881cc607fe0731844e81cc6073a0731820a81cc608fa0731818881cc6067a05e081c3c20f4070f056b01c3c1434070f073b01c3c143c070f04f301c3c156c070f06f301c3c131c070f071901c3c1c44070f070b01c3c15b4070f056901c3c1574070f04f701c3c13e4070f03f901c3c191c070f051d01c3c12fc070f03870398c16840e6302b50398c0d9c0e63057d0398c0fbc0e6307230398c23bc0e63033f0398c094c0e6302510398c0df40e63026d0398c09ec0e6302770398c1ddc0e6304b70398c1bec0e63) (ReplayFast.packedGroup 2 0x1926107a064982b6819260ad6064982b881926096e0649813d81b0a039f083b00e7c15ac039f050d00e7c1cec039f050f00e7c15b4039f055d00e7c13cc039f04f700e7c13e4039f041f00e7c1d1c039f042300e7c02d4039f01ad00e7c1924039f05bd00e7c03ec039f))))
def a0 : List (Nat × Nat) := [(58,0x35419e05c02d01580a004d017808804001d), (166,0x38b835419e0a204601b00c205c02d814009e04d02500bc058022010007402000a), (231,0x37696001f80f006a833c12006c030016c0a004f026812805e022010007402000a), (451,0x1bb41e20d5067828811806002e016c09e04d02500bc058022010007402000a), (589,0x8083c419e0a20490244118010), (607,0x17e82000f1076035419e0a203000b0044010), (610,0x1e007103601840bc05c028013c05e020), (654,0x8083c41aa0cf05102300c0010), (671,0x11e04f01780b604f017808003e01d), (720,0x8003c41aa0cf0560180058010), (804,0x8003f01aa0cf04881f00c004f), (913,0xba410007e03c41aa0cf05102400c005c02d813c09402f011008003a010), (920,0x8003f41d80d50678180058010)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x56b015ec1434057b073b015ec15b4057b0571015ec1574057b04f7015ec1cc4057b06c3015ec16c4057b01e1015ec078c057b0739015ec127c057b02dd015ec0a1c052901cf82b58073e0ade01cf82b88073e0dae035480e4c20ec0393083d00e4c223c0393057500e4c15b4039301c900e7c0c64039f03bd00e7c1474039f06b500e7c11f4039f041d00e7c10f4039f023d00e7c08c40d3d01c9841e8072607f201c982b5807260a1a01c9839d80726111e01c98279807260ab601c9837980726098e01c9838c807260e2201c982b6807260ae201c982ae8072609ee01c981f380726097e01c982d0807260d2a01c9815a8072606d601c981b380726083a01c98361807260e7201c9847780726067e01c980f08072604a201c980f880726078a076080d9c15ac0367050d00d9c1cec0367055d00d9c13dc0367072500d9c0f9c0367000700d9c1d6c0367076300d9c1d94036708b300d9c1f74036701b300e4c0724039f01bd039f40726107a01c9800380726039201cf81da8073e077a01cf81d78073e11aa01cf825c8073e03be06bc80e4c20f40393088f00e4c15ac0393055d00e4c191c039303f900e4c15b40393057100e4c1a540393041d00e4c10f4039302bb00e4c23bc0393033f00e4c093c0393037d00e4c0f040393023500e4c0fc40393047500e4c01cc00f5014d844680536111e014d82ad805360ad2014d82b3805360e42014d838f805360996014d837c805360992014d8430805360e36014d8382805360dd2014d838a81c3200eb083b003ac20f400eb0839003ac224400eb087b003ac13cc00eb055b003ac1bcc00eb04c7003ac1c6400eb0711003ac1c2c00eb055d003ac13dc00eb0567003ac1c7400eb06eb003ac15b400eb056b003ac15a400eb03e7003ac228c00eb08d1003ac0f1400eb050b003ac001c00eb0001003ac238400eb007500a6c1cbc029b070100a6c05340393038700e4c0724039f040300e7c0c2c039f031d00e7c0c7c039f031300e7c1d14039f077700e7c0dc4039f01cf015ec15dc057b0589015ec162c057b058d015ec23bc057b08e9015ec0944057b07e3015ec0cbc057b033d015ec132c057b04b7015ec12c4057b04c9015ec03ec057b00b5015ec06b4057b071b015ec06f4057b06e9015ec0814057b05b1015ec07bc057b01df015ec078c057b04b9015ec1bc4057b03ad015ec1914057b02d9015ec12d4057b03fb015ec0e24057b01d3015ec0af4092d0777841e81dde10760777820181dde0ad60777828681dde0e76077782ae81dde076e077781d581dde0df60777823e81dde09620777825c81dde06d20777805a81dde035a077780bb81dde021a0777839c81dde037a077780f281dde0432020883a2c20f40e8b083b03a2c0c4c0e8b031f03a2c0c740e8b040303a2c15ac0e8b050d03a2c1cec0e8b04f303a2c156c0e8b06f303a2c131c0e8b071903a2c1c440e8b070b03a2c1cbc0e8b070103a2c15b40e8b056903a2c159c0e8b055d03a2c13dc0e8b051303a2c073c0e8b08ef03a2c23a40e8b025103a2c1f8c0e8b033d03a2c132c0e8b04b703a2c1bec0e8b047d03a2c12c40e8b04c903a2c03ec0e8b029503a2c02d40e8b01ad03a2c1c6c0e8b01bd03a2c1ba40e8b020503a2c16c40e8b01e103a2c078c0e8b073903a2c0a1c0de10513841e8144e1076051382018144e076e0513837d8144e08fa051382588144e117e0513805a8144e035a0513810c806f20393083b00e4c20f40393056700e4c1c740393087b00e4c2244039308a300e4c2344039303c500e4c001c0393000100e4c142c039308e100e4c01d40393055d00e4c13dc039306eb00e4c05340393038700e4c13cc0393055b00e4c1bcc039304c700e4c1c640393071100e4c1c2c0393072f00e4c1c040393056900e4c0f9c0393077700e4c0e340393037100e4c073c0393058b00e4c19240393074100e4c03ec039306f900e4c12c4039307e300e4c02d4039301ad00e4c089c039304cb00e4c06f4039304c900e4c07240a2702050289c1c6c0a2705b10289c1ba40a27051303a2c077c0e8b01e303a2c1c540e8b04b903a2c1bc40e8b070d03a2c0bd40e8b070503a2c23740e8b034f03a2c14fc1015038d841e80e361076038d82b580e360a1a038d839d80e360ae6038d82ad80e360ad2038d82b880e360ace038d82ae80e3609e6038d827b80e3607fe038d81c681d160e820745837d81d1608fa0745837c81d1609620745839281d1605d6074581b481d160fc6074580d681d160e7a074581d081d160e720745826581d1607fa0745826481d160e360745837481d160e8a0779808c81de602420779811081de60972077981c981de60de20779801f81de6010e077983bc8037a0e8b083b03a2c0ff40e8b01ad03a2c02d40e8b01bd03a2c08640e8b077f03a2c23140e8b0087037840e361076038d841e80e3607fe038d82b580e360a1a038d839d80e360a1e038d82b980e360ada038d82ad80e360ad2038d82b780e360ae2038d82b380e360aba038d827980e3609ee038d820a80e36083e038d820e80e360e8a038d817580e3606d2038d837f80e360742038d82be80e360e5a038d838280e360e1a038d838a80e360dd2038d838d80e360992038d826580e360fc6038d826680e360e4a038d839c80e360e7a038d83be80e360442038d811580e36084a038d837e80e360692038d81c280e360bbe038d818b80e320efb083b03bec0ff40efb041f03bec06b40efb00b503bec06f40efb021903bec1dfc0efb08c503bec021c08310777841d81dde107a077782b581dde0a1a0777839d81dde0ab6077782b481dde0ace077782ae81dde09e60777827b81dde0e62077780e781dde0c920777807d81dde0e820777837d81dde08fa0777837c81dde09620777815981dde0fc60777805a81dde035a0777811381dde0996077780de81dde09920777810281dde0e36077782d881dde0dd2077780f081dde03c60777839c81dde0de20777816e81dde050e029483a0c20f40e83027b03a0c0cf40bc1) (ReplayFast.packedGroup 3 0x4748197c20ec065f083d0197c0c4c065f031d0197c1574065f04f70197c1c94065f050d0197c15ac065f073f0197c1cf4065f073b0197c144c065f08d50197c16c4065f01e10197c077c065f01e30197c1ce4065f072b0197c0ec4065f047d0197c127c065f0287014a40af6107a02bd82ae80af609ee02bd827980af6117602bd839280af60a1a02bd82b580af60e7e02bd844780af60ada02bd82b880af607ce02bd80e780af608fa02bd820e80af6087a02bd822680af6056602bd847780af6057a032f812880cbe04aa032f81c680cbe0652032f811880cbe06e2032f836180cbe0b62032f834f80cbe0b1a032f80f180cbe0472032f812e8127a057b083d015ec1074057b047d015ec0acc057b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x7980e5801e6040a007983b1801e6078a00798000801e6057a0079818e801e6063200798189801e6065e007983bb801e606e2007981b6801e611aa007982d8801e60aee007982c6801e603be0079839a801e6053200798395801e607ae007981d8801e6075a0079820e801e6087a0079835a801e6096a007981e0801e6046a007980c8801e600f2) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x7982ae801e609ee00798279801e6117600798392801e60ad600798286801e60e7a0079839d801e60aea007981f3801e60366007980e4801e60e7e007980d6801e6037a) (ReplayFast.packedGroup 0 0x79841d801e6107a))))))
def a1 : List (Nat × Nat) := [(58,0x1aa0cf02e01580a004d017808804001d), (60,0xdda0d5067828010006c03001700b6050027813409403c01c00c005e02200f0074030010), (166,0x1aa0cf05001800b4056024008803c010), (231,0x8003841aa0cf050018009e01e), (649,0xdda10107e83c01d80d503601900c005b028013c05e02c), (928,0x100070835419e091), (955,0xdda10107e83c01da0d503601900c005b028013c05e02c)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9832e80026001a00098004800a60b7600298045800a60f0a002983c4800a60f1606d88013c20f4004f00030013c0f24004f00750013c21ec004f03cf0013c1574004f04f70013c159c004f071d0013c1bac004f03e70013c1b84004f04070013c1014004f061d0013c0c8c004f00290013c0fd4004f00490013c05f4004f002700ddc14f40377055700ddc154c0377045500ddc1164037706a300ddc0aa40b2d002782878009e0a1a002781fa8009e080e002782028009e0646002782b58009e107e0027830e8009e09e6002782ad8009e0de6002782638009e0e32002782b68009e0ad2002782ae8009e09f2002782be8009e0d3e002781f98009e0786002780e58009e065e002780dd8009e004e038780cd80e1e0e7e0387824780e1e101a038782f680e1e057a085e8013c0fd4004f04f70013c0684004f08d50013c009c101901bb8286806ee0a1e01bb81f9806ee039601bb82b5806ee0e7601bb81fa806ee000601bb82ad806ee0ad201bb82b3806ee0aba01bb8279806ee09ee01bb827c806ee07fe01bb8457806ee034201bb8013806ee0e6a01bb83d1806ee099a01bb8012806ee0fc601bb8025806ee099601bb845e806ee099201bb8378806ee0e3606e88013c20ec004f022f0013c0304004f05250013c04e4004f05230013c06ec004f01c50013c071c004f01d1001340cbe1076032f820380cbe080a032f828680cbe0a1e032f830e80cbe0aba032f82b580cbe0afa032f81f980cbe0646032f82b680cbe0d3e032f81e180cbe0396032f81fa80cbe107e032f800180cbe079e032f827980cbe0ab6032f837980cbe098e032f838c80cbe0ad2032f827b80cbe09f2032f81fc80cbe0c8e032f80d080cbe07fe032f807d80cbe0452032f815e80cbe10be032f83d180cbe004a032f802580cbe0306032f802280cbe0a2a05be815ec20f4057b03f3015ec1c44057b0705015ec1c1c057b0713015ec0aa4057b0281015ec1ab4057b0363015ec1734057b03fd015ec0bfc057b02f101cd4072e09ee01cb827c8072e0f2201cb809c81e7a02fb083d00bec143402fb03f500bec15ac02fb056900bec067402fb019900bec067c02fb017d00e5c15540397057b00e5c155c039707e500e5c11bc0397045900e5c221c039708cb00e5c0ff40397039900e5c11a4039702af00e5c0bfc100901c9841e80726055e080480bec143c02fb06e100bec101c02fb040500bec0c8c02fb061d00bec15b402fb056b00bec156c02fb056900bec159c02fb055d00bec13cc02fb04f900bec15f402fb069f00bec05f4039304cd00e4c1f8c039304cb00e4c13240393071b00e4c1ba40393071500e4c1c340393070f00e4c1c14039306ad00e4c217c0393001d0399405f60aba017d82b5805f60afa017d80cf805f60a1a017d839d805f60a1e017d82b6805f609ee017d827c805f60e4a017d839a805f60e7a017d8443805f611aa017d842f805f60722017d8382805f60e56017d8386805f602de08808024c20ec0093083d0024c0fd4009306e10024c101c009304050024c0c8c0093056b0024c20fc0093061d0024c01d40093056d0024c156c009305690024c159c0093055d0024c13cc009304f70024c1c840093071f0024c01e4009304cb0024c1334009306ff0024c1324009307250024c2104009305990024c1c6c009303f30024c1a7c009306e90024c1c540093070d0024c1c3c009305ed0024c1ab40093028f0024c0d8c009303fd0024c0074009306ed0024c21e40093030b0024c0bfc009302f10024c22740735001d841d80076107a001d8147800760786001d81fa800760ad6001d837080076107e001d8202800760006001d81e480076079e001d82b6800760ad2001d827c8007607ce001d81ed80076033a001d80cf800760172001d83508007611aa001d811c80076115e001d81e68007604be001d842c8007607a2001d817e8007609ba001d800e801260b9a004983c380126055e04328014c20f40053083b0014c1b84005304050014c000c005303c90014c0f3c0053056d0014c13e4005303e70014c1d74005307570014c1d7c005308930014c0094005306e70014c1d0c005306ff0014c01e4005300270014c04ac005301210014c008c005306370014c0114005303c70014c1e1c00530039000e4009e10760027841e8009e0006002784498009e07da002781e48009e079e002782ba8009e0ada0027827a8009e09f2002782df8009e02fa0027828a8009e0092002780228009e00520027808e8009e0b2a002780108009e0d3e002780198009e0786002783c48009a0323083b00c8c000c032306e100c8c10140323002500c8c224c032303cf00c8c13e4032300f700c8c19e40323068700c8c18dc032303c700c8c00e403230787000e401e60ad6007982ad801e60ad2007982b3801e60aba00798279801e609ee00798390801e60e3e00798265801e6099a00798264801e610820079838d801e60af600798374801e60e5a0079838a801e60e1a07048012c0f24004b04dd0012c136c00490075841d801d6107a0075843d801d60ace0075838e801d60ae6007582b5801d60ad2007582b8801d60aba00758279801d609ee00758448801d600ea007981e9801e6025a0079808f801e6024a00798094801e600ca00798031801e600b600798033801e6111e0079845d801e60e4a007980a6801e60a1a0079839d801e60e7a0079803c8064607ea019180c880726062601c980d980726039201cb839f8072e032a01cb80cd8072e0e7201cb83948072e076e01cb81d58072e073e01cb84578072e08fa01cb825c8072e07fa01cb824f8072e117e01cb80bb8072e007e077280e4c20ec0393083d00e4c0c640393057500e4c15b4039303bd00e4c14740393041d00e4c10f4039306b500e4c11f40393023d00e4c08c40d3d01b3841e806ce0e7a01b380ce806ce033e01b3839f806ce076a072880c8c0fd40323056b00c8c1cf40323088f00c8c073c0323041d00c8c23340323073f00c8c06740323019b00c8c1cc40e51) (ReplayFast.packedGroup 3 0x8c70014c06040053012b0014c04840053022d0014c16ec005300230014c18dc005300430014c1364005300330014c1e3c02c5000d82ad800360ad2000d82b38003609e6000d827c800360e42000d8265800360992000d838d800360dd2000d838a80036001a002982cc800a60af20029803c81bfa001b083b0006c20f4001b070d0006c1c14001b070f0006c0fb4001b056d0006c15ac001b055d0006c17b4001b06ad0006c1cb4001b06ff0006c1d0c001b06690006c16e4001b08770006c04ac001b07090006c1a0c001b06af0006c05d4001b02fd040540026107600098001800261126000981e48002609ea000982798002609ee0009827c8002607ce000981ed8002601ee0009830c800260172))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x29839d800a6110e0029839e800a6119600298025800a60be60029839c800a6072200298378800a60b760029834e81caa001b083d0006c20ec001b00270006c0fb4001b00030006c0f24001b00750006c21ec001b03cf0006c15bc001b04f50006c13cc001b04f90006c0f9c001b075d0006c1d5c001b075f0006c224c001b000d0014c05b40053) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x2980cf800a611aa0029805c800a60332002980ce800a607ea00298001800a60792002982b5800a609f200298269800a6099e00298274800a60a2200298449800a610b2) (ReplayFast.packedGroup 0 0x29841d800a60aba0029827b800a60e4a))))))
def a2 : List (Nat × Nat) := [(4,0x12c08e04400d805c027813409402d011008003a011), (6,0x6a833c0d806102e01580a004d011008003a011), (14,0x741075835419e0af047022c0da05c028013809a02e016808803a011), (18,0x4400a00470100044018007), (19,0x6a833c0c205c02b014009c04d011008003a011), (20,0x1c5ce0664806a81b40c205c028013c09a02d0100074026011), (36,0x6a833c0da05c02d01580a004e026808803a011), (58,0xd506781700ac05002680bc04401d), (60,0x169c1cc0d502d015809a022), (200,0x11c08801700b6050027013405c02d011008003a011), (217,0x1d042020f203901b409a02d), (228,0x3c419e0be05782a814c02e), (350,0x1888ba20fc07903b81d80eb06d033c1940a2049022c05c02c)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4f900c8c1c840323071f00c8c132c032304cd00c8c1be4032304c900c8c1c940323071b00c8c1ba40323071500c8c1c340323070f00c8c1c14032305ed00c8c1ab40323072d00c8c1bfc0323074300c8c19a4032305b900c8c21dc032300c100c8c1c240323017d00c8c1abc032303bd00c8c0cec0323030902f0400a6107a00298001800a607ce0029843d800a60eba00298449800a60eae002981e4800a600ea002981e7800a609e6002982ad800a60de600298263800a60ada002982b5800a60aba0029827c800a60dc200298203800a6080a0029830e800a6064600298012800a60dce002983a1800a60dfe0029803c800a6117a002980c8800a6004e0029829e800a60aae002982a9800a608b200298230800a608aa00298351800a605ba0029815480a62004f083d0013c1c64004f07110013c1a7c004f072d0013c1c14004f07070013c1c34004f07130013c1c5c004f05ed0013c1ab4004f02f1043c40036107a000d8001800360792000d803a8003610f6000d81e7800360aba000d827b800360ace000d838e800360dd6000d81f380036004e000d8006800a607ea0029801480a1e0a1a0287814380e360a7a038d82ab80e360aa6038d83f280e3608b2038d835180e36070e038d822a80e360552059681c3c20f4070f083b01c3c1164070f055701c3c1554070f03f501c3c15cc070f056b01c3c15c4070f019d01c3c067c070f01b301c3c11a4070f046f01c3c0e74070f030300e440a1e10760287841e80a1e0ad60287828680a1e0e76028780b680a1e0a1e0287800180a1e079e028782b680a1e0ab6028782b480a1e0ace028782ae80a1e09e6028780dd80a1e065e028781c380a1e01f6028780cd80a1e032e0287811480a1e0cee028780c280a1e031e0287845e80a1e0c6e0287802280a1e079a0287801c80a1e050e038d826680e360fc6038d826580e360992038d838d80e360dd2038d838a80e360de2038d838680e360e1e038d837680e360bda038d835680e3605e2038d815480e3604fe02a08143c20f4050f04f30143c156c050f06f30143c131c050f07190143c15b4050f056b0143c1574050f04f70143c13e4050f07250143c1ce4050f07dd0143c05f4050f06470143c0e24050f07170143c0a1c071b06ad01c6c0abc071b02f101c6c0a3405410287841e80a1e0ada0287838980a1e08920287823b80a1e0e0a0287817980a1e05ba0287814380e360e5a038d816b80e360dfe038d81cb80e360e86038d824a80e360cd2038d82de80e360c56038d809a805420713083d01c4c1c340713070f01c4c1c14071306ed01c4c0abc0713080b01c4c0a0c071302fd041840e1e107a0387800180e1e0ada038782b580e1e0ab6038782b480e1e0ace038782ae80e1e09e60387827b80e1e09f20387846a80e1e090a0387824980e1e0e4a0387815480e1e0bda0387835680e1e099a038783f180e1e09960387826480e1e0e360387837480e1e0e2a0387838680e1e0e0a0387839680e1e0dfe038783a180e1e0cd2038780e580e1e10f20387815080e1e0d3e0387814180e1e0c36057c8197c0fd4065f055b0197c15a4065f05670197c13cc065f032f01c3c1334070f07e301c3c132c070f04c901c3c1c6c070f06e901c3c1c54070f070d01c3c06040dd9032f81fa80cbe065e038782b580e1e0a1a0387839d80e1e09e6038782ad80e1e0de60387826380e1e0aba0387827b80e1e0e4a038780be80e1e032a0387842d80e1e0e72038780c280e1e115e0387845e80e1e08f20387838b80602065f083b0197c20f4065f03ff0197c15cc065f056d0197c15ac065f05710197c1574065f03f90197c191c065f03b50197c2274065f03a30197c0e74065f04770197c0c0c065f030f0197c0b84065f06ad0197c00cc065f02a10197c0f64065f05910149406ee107601bb841e806ee0a1e01bb8286806ee07ea01bb82b6806ee09f201bb80ce806ee033201bb80cf806ee017201bb8440806ee0e1a01bb8387806ee0e0a01bb8356806ee0e5a01bb837f806ee0e8601bb8334806ee10b201bb801e806ee007e01bb801c806ee0dca01bb8405806ee05fa01bb80dd80cbe11aa032f825e80cbe0e6e032f815781732037708cb00ddc00cc094100298006800a6004e0029803a800a60aba0029827b800a60ace0029838e800a60dd6002982ad800a60ad200298279800a60e420029838f800a6099600298266800a609920029838d800a60dd200298014806ee0b3201bb82bc806ee00f206fe8014c20f40053083b0014c1c540053070d0014c1c140053070f0014c1574005304f70014c1c94005303f50014c000c0053056d0014c15ac005304f90014c17b4005306ad0014c1cb4005306ff0014c00a4037706ed00ddc0aa40377018100ddc23540377019700ddc08a4037701bb0197c1d0c065f06690197c072c065f08790197c20c4065f069f0197c0a0c065f061b02be4072e107a01cb838a8072e0e1a01cb83828072e05fa01cb843a8072e02ea080a80ddc20f40377070f00ddc0aa40377055d00ddc15ac037705ed00ddc0fb40377056d00ddc14440377089300ddc1cec0377018500ddc1ce40377068300ddc0a0c0377017500ddc20c4037702fd02134060610760181841e806060e1e01818154806060aba018182b5806060bda018182b9806060ada018182b4806060ae2018181ff80606113a01818175806060616018181d580606073e018184188060607fa018181418060604fe03988014c20ec0053083d0014c1c540053070f0014c1574005304f70014c1c94005303f50014c15cc0053056d0014c15c4005304f90014c06740053019f0014c02e4005308d50014c00a40303074300c0c19a40303085900c0c05f4030303b500c0c00cc0303039d00c0c1b94030302e100c0c00ec0de1017d82b5805f60976073e8019c20f40067083b0019c15b4006706ad0019c15740067056b0019c17b4006705730019c15c4006702af0019c0ed4006703830019c0e74006703030019c17340067029f0019c16040af9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x3c90008c01d4002304f30008c156c002306f30008c131c002307190008c1c440023070b0008c15b40023056b0008c15a4002305670008c1574002304f70008c13e4002301910008c1434002308bd0008c0a1c002305ed0008c1ab40023038d0008c1c34002307150008c1c5c002306e90008c0bc40023071b0008c1324002304cb0008c1f8c002304cd0008c1be4002307250008c10f40023017d0008c0304002300230008c17cc002306690008c004409430865040b410f6107a043d82b6810f60d5a043d82ae810f60ad6043d82f6810f6077a043d8157810f60676043d814f810f60bee043d82fa810f60b02057c81c6c20ec071b083d01c6c224c071b03cf01c6c15b4071b056b01c6c1574071b070501c6c1cb4071b06ff01c6c1d0c071b066901c6c16e4071b087701c6c0474071b070901c6c0114071b06af01c6c00e4071b02fd040540a1e10760287841e80a1e00060287844980a1e079e0287827980a1e0ab60287837980a1e098e0287838c80a1e0ada028782b480a1e0ace028782ae80a1e09ee0287827c80a1e0e1e0287838980a1e091a0287838a80a1e0e0a0287837480a1e0e5a0287838d80a1e0dfe0287826480a1e0e860287826580a1e0cd2028783f180a1e0b720287826680a1e023a0287806080a1e0e4a0287802280a1e02fa0287801c80a1e077a0287844f8202a0323083b00c8c20f40323056d00c8c15ac0323055b00c8c15a40323056700c8c1574032304f300c8c13dc0323) (ReplayFast.packedGroup 1 0x8c20f40023083b0008c00a4002300030008c0f9c0023087b0008c1d74002308930008c1d5c002307630008c00340023))))
def a3 : List (Nat × Nat) := [(6,0x35419e06102e01580a004d011008003a011), (8,0x6a833c14406c02e01580a004d011008003a011), (19,0x325169c1e40e4067828812408601d00b8058022), (20,0x6a833c0d805c02b014009c04d011008003a011), (25,0x3f41e20ec06a833c15e0a204581f00e002e), (190,0x3a083c01aa070), (192,0x31003f41d80d506782b414402e), (221,0xe2e0d506782880da05e02e016c0a004f026812805c02d011008003a011), (229,0x192017e0af030817009e022010007401c00c), (407,0x7e835419e0a203681840bc05c02d814009a02e016008003a00c), (451,0x74106a833c146072036813405c02d), (452,0x18801e20ee075833c14409201700b004401e), (542,0x7883841aa0cf05f02bc14402e)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6ad000ec17b4003b073d000ec0f0c003b083f000ec0f3c003b0569000ec0f9c003b001d001bc00dc0303087900c0c0bf4030302ff00c0c0bc40303072b00c0c05bc0303086300c0c1d7c030303c500c0c08e4030303cd012f400de107a003782b6800de080e00378202800de06460037834f800de0aba003782b5800de0c3a003782be800de051e003782f6800de0a1e00378286800de0786003781f9800de09e6003782ad800de0de600378263800de0e3200378388800de0ad20037827b800de09f200378383800de082a0037842f800de0c06003783d1800de07ca0037817e800de05fe00378178800de09ba0037826f800de101600378395800de08f20037801c800de02e2003783f6800de03d20766800ec20ec003b050d000ec0f0c003b03cf000ec0f9c003b03db000ec001c003b00f7000ec1d74003b075f000ec0114003b03cd000ec1454003b0239000ec22940d410011841e800461076001182b680046080e001182028004606460011834f800460786001182ae800460ad60011830e800460afa0011841f80046001a0011803a8004610f6001181e7800460ab6001182b4800460ace001182798004607ce001183908004600f200118265800460dfe001182648004611ca0011838d8004611de00118374800460e2a00118386800460e1e00118382800460bda00118147800460c060011817e8004605e200118405800460de20011801b8004604be0011811c80046078a001183ae81892001b00750006c1574001b04f70006c159c001b071d0006c1bac001b000d0008c0044003b03f5000ec00740303018100ddc15540377059900ddc15e40377055700ddc1f940377046500ddc1164037706ff00ddc0e240377007900ddc07240377050d00ddc11a40377038700ddc066c0377045500ddc128408dd0181841e806061076018180068060600220181800e8060607ea0181803a8060610f6018182ae8060609ee018182b3806060e3a01818375806060ae6018182b6806060ad6018182ad806060ad2018182b88060609e601818143806060a1a0181839d80606071a018182f6806060d5a018180dd80606030204b1838a812c60dd204b1838d812c6099204b18265812c60fc604b18266812c60df204b18392812c6009204b181c4812c6032a04b180cd812c60e7204b1846a812c6076e04b181d1812c6073a04b182c8812c6061e02a080c0c20f40303056d00c0c1ab40303055d00c0c15ac030305ed00c0c143c0303000300c0c13dc030304f900c0c1c340303070500c0c1bb40303072d00c0c0aa4030306ff00c0c1d0c0303066900c0c0604096307250258c1bec096303890258c20c4096308790258c0a0c0963069f0258c186c0af90389841d80e26107a038982b680e260ad6038982b780e260ae20389818580e2606120389834680d520533083d014cc0ef40533033b01bf40606107a0181841d8060607ea01818386806060dda018180c080a660552029982b680a660d5a029982ae80a660ad6029982f680a660a1a0299839d80a6609ee0299846a80a660336029980cb80a660092029980be80a660df60299839c80a660506029981c480a660542029981e880a6602f2029981f280a6605e2029983488127a037701bb014cc175c0531038d828780e3607ea038d827980e360ab6038d837980e36098e038d838c80e360ada038d82b580e360ad2038d82b380e360aba038d827b80e3609f2038d838780e360e26038d824680e360e2a038d838280e360dd2038d839680e360e36038d837f80e360992038d83a180e360996038d833480e360fc6038d826680e360e4a038d814c80e3608ee038d825080e3611aa038d80cd80e36091e038d832380e320943083d0250c0edc1139038d841e80e36091e038d81de80e360676038d815a80dfa0533083b014cc02e4053301bb014cc145410b1028781fa80a1e0ad6028782ad80a1e0ad2028782b380a1e0aba0287827980a1e09ee0287839080a1e0e3e0287826580a1e099a0287837c80a1e09920287839280a1e0e360287837480a1e0e2a0287838680a1e0e1e028782f680a1e0092028780ce80a1e03360287837680a1e030208d48024c20f40093017d0024c0ef4009302af0024c0cec06fd001d841e8007607ea001d8001800760792001d803a80076079e001d82ae8007609ee001d82b3800760e3a001d8375800760ad6001d81f3800760092001d8286800760a1e001d839d80076003a0287829e80a1e0aae028782a980a1e0fca0287822c80a1e0d46028781c380a1e08aa028781548165a003b083d000ec1b84003b0407000ec1014003b0323000ec15ac003b083f000ec1874003b03f5000ec13cc003b055b000ec1bcc003b04c7000ec1c64003b0711000ec15b4003b0569000ec159c003b055d000ec13dc003b04f9000ec15f4003b069f000ec0fcc003b0029000ec17b4003b06ad000ec0a3c003b0363000ec0644003b001d0143c0a1c05330715014cc1ba40533071b014cc1324053304cb014cc1f8c053304cd014cc1be405330735014cc217c05330707014cc0af4053303b7044e40a1e107a028781fe80a1e0ada0287835680a1e0aba028782b580a1e0bda028782b480a1e0e1a0287837680a1e10f2028780c080a1e05fe0287817880e6a032304f300c8c13dc032304f900c8c1c940323080d00c8c13340323085f00c8c1f8c0323070500c8c132c0323070d00c8c13240323071500c8c1c6c0dd100298279800a60ab600298379800a6098e0029838c800a60ada002982b4800a60ace002982ae800a609ee0029827c800a60e1e00298389800a60e2a00298382800a60dd20029842f800a60e360029839a800a6099200298266800a60fc604ca8008c20f4002300030008c0f24002300750008c21ec002303cf0008c0f9c0023075d0008c1d5c002307650008c00a4002300090008c00440323059900c8c14f40323057900c8c155c0323055300c8c11640323045500c8c1bfc032306a300c8c0aa40323007900c8c0a64032308bd00c8c0b7408c1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x5ed000ec1ab4003b028f000ec0074006f003700ddc06040377087900ddc0c2c0377030900ddc0bf4037702f100ddc06ec050f03550143c0cac0bc101bb81e1806ee079e01bb82b6806ee0ad201bb820e806ee093e01bb811e806ee007e01bb812f808e20303083d00c0c20ec0303041500c0c11f40303060300c0c0c2c0e810037841d800de107a003781e1800de079e003781f3800de07b600378003800de01ee003783ae800de008a003781e6800de00720037811c800de0d4200378301800de06160037817e800de0e82044c800ec20f4003b056d000ec101c003b0405000ec0c8c003b069f000ec1574003b056b000ec1874003b057d000ec143c003b050d000ec1cec003b0029000ec0a3c003b) (ReplayFast.packedGroup 2 0x23083b0008c20f40023000d0008c01d40023087b0008c1574002304f70008c159c0023071d0008c1bac0023056d0008c15ac0023055b0008c15a40023056f0008c15c4002304070008c10140023061d0008c20fc002303230008c15f40023069f0008c0fcc00230011000ec1434003b050f000ec1cec003b0191000ec00a4003b))))
def a4 : List (Nat × Nat) := [(6,0x1aa0cf02e01580a004d011008003a011), (8,0xe3835419e0a203601700ac050026808804001d), (20,0xe841c7073035415c0a2043013405c012), (36,0x3a083b81d80e106a833c15e070), (192,0xee06a833c15e0ac0550180058010), (200,0x74038b871c1c80da06b032014409204301a809a012), (332,0x3c41dc0ec070833c160070), (452,0x1c20d506782fc0c004f), (592,0xfd07603841aa0ad)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x331842d80cc6114a0331820180cc6045a0331811180cc608fe033182be80cc609060331824380cc606b6033181c280e3a0377083d00ddc20ec0377016d00ddc143c0377050d00ddc13cc0377055b00ddc1bcc037704c700ddc1c640377071100ddc1c2c0377072f00ddc1c040377056d00ddc15ac0377056900ddc159c0377055d00ddc13dc037704f900ddc23940377074700ddc1054037706ff00ddc1cb40377070500ddc1c340377071500ddc1ba40377071b00ddc1324037704cb00ddc1f8c037704cd00ddc1c940377073d00ddc05440377071700ddc00fc0377017900ddc0004037706e500ddc21e4037702ff00ddc1cac0377022300ddc07a40377076f0463405e607ce017983ae822f202a3083d00a8c0aa402a302f100a8c09fc05410135841d804d6107a013580b6804d6079e01358279804d60ab601358379804d6098e013581f3804d607b601358003804d601ee013583ae804d60ebe013583b2804d6117a01358022804d6118e0135842d804d6007201358095804d6045201358111804d6011e013581ec804d6026a015183018054605fa0151817881b1a026b083d009ac1064026b040f009ac1094026b041f009ac108c026b02f1009ac0e4c026b034f046c4014610760051841e801460a1e00518279801460ab60051837980146098e0051838c801460ada005182b4801460ace005181f380146082e00518387801460e2600518477801460e2a00518382801460dd20051838d80146099200518265801460fc600518028804d60df20135813d804d60e820135819e804d610c20135818e804d6076e013581d8804d604a2013580bc804d6007201358249804d6092a013581e2804d603be07748028c20ec00a3083d0028c157400a304f70028c15a400a305670028c156c00a304f30028c1c3c00a307150028c1ba400a3071b0028c132400a304cb0028c1f8c00a304cd0028c1c9400a3050f0028c15b400a306f30028c131c00a307190028c1c4c00a307050028c1cb400a306ff0028c1d0c00a304170028c23bc00a3056b0028c13e400a303e70028c05b400a301bb0028c11dc00a302b30028c06a400a301870028c074400a3075f0028c0f1400a300010028c1b9400a301350028c014402a303f700a8c184402a3064700a8c0ccc02a3033100a8c125402a3017d00a8c08e402a3025100a8c088c02a301bd00a8c0f3402a3026d00a8c045402a3044900a8c1a240099013582b5804d60a1a0135839d804d60ad2013582ae804d6051201358142804d60e7201358244804d6007e013580f581dba00a3083d0028c13e400a303e70028c1d7c00a300010028c16f400a306e50028c0f1400a304170028c0acc00a3016d0028c15a400a305670028c156c00a304f30028c1c3c00a307150028c1ba400a3071b0028c132400a304cb0028c1f8c00a304cd0028c15ac00a3050d0028c1cec00a3055d0028c13dc00a301350028c1ce400a3005100a8c09b402a3025100a8c0ca402a3023900a8c0f3402a3025d00a8c1dbc02a301eb024440146031e005180c3801460ad20051822480146007200518344801460ede00518028805460a5e0151826f805420353083b00d4c05b4035308c700d4c216c0353040300d4c08a40353048f00d4c124c0353036b046f404d602da013582ae804d609ee013582b4804d60ace013582ad804d609e601358387804d60e2a01358374804d60e3601358264804d60996013583f1804d6099a01358392804d60ad601358286804d60e760135827c804d607ce013582bb804d607e601358452804d60e6a013580c7804d60ebe013581e2804d6000201358372804d60b7a01358193804d6026a01a9811c806a6079a01a983b7806a607fa01a981b1806a606ce01a981b4806a602fa01a98249806a60352038d80f180e3602a2038d824480e360d12038d812e811220377083b00ddc20f40377016d00ddc14340377056b00ddc1574037704f700ddc15a40377056700ddc156c037704f300ddc1c3c0377071500ddc1ba40377071b00ddc1324037704cb00ddc1f8c037704cd00ddc1c940377073d00ddc0f3c037703e700ddc001c037700f700ddc1d740377075f00ddc22f40377004500ddc231c0377085b00ddc22940377048900ddc00e40377040300ddc08a40377022d00ddc088c0377048f00ddc15f40377044900ddc124c037706fd00ddc1cac0377064700ddc0e14037702f300ddc0e4c07510037841e800de002200378370800de001a0037803a800de10f6003781e7800de0ad6003782ad800de0ad2003782b3800de0aba00378279800de09ee003781f3800de0e420037838f800de099600378266800de099200378392800de0e3600378374800de0e2a00378386800de0e1e00378382800de0bda00378396800de0dfe00378472800de055a0037801b806ee0df201bb8474806ee071201bb81e2806ee0c0601bb8143806ee0a9e06a4801bc20ec006f083d001bc1c54006f070f001bc1c34006f0705001bc1cb4006f06ff001bc2394006f02ad001bc15b4006f06ad001bc13e4006f003700ddc1bb40377028700ddc0f940377030900ddc0bf4037702f100ddc06ec071b080b01c6c1bc4071b074301c6c05d4071b068901c6c0074071b068101c6c0f14071b018701c6c0944071b085b01c6c0cfc02f90287841e80a1e055a028782b680a1e0d5a028782ae80a1e0ad6028782f680a1e0c060287843c80a1e05060287834f80a1e0c36057c80ddc20f40377083b00ddc139c037704e900ddc0f94037702fd00ddc0bfc0377042700ddc10d40377017500ddc088c0377004f00ddc061c0b7d0037841e800de10760037838a800de0e1a00378382800de0e5a0037837f800de0ada00378387800de0d5a003782ae800de0ad6003782f6800de09f2003781f3800de07b600378003800de01ee003783ae800de0eca00378449800de0e860037800e800de0c0600378357800de07b200378384800de016e008e800ec20f4003b0715000ec1c34003b0705000ec0bf4003b01cb000ec1a241015) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x13581e7804d609e6013582ad804d60de601358263804d60e3201358388804d60e16013582b4804d609ee0135827c804d602da0135809a806ee037601eb8156807ae070a01eb8143807ae02a201eb81f2807ae061201eb817e807ae05fe01eb81c6807ae078a01eb8000807ae04a201eb812a807ae065201eb812f807ae084a01eb81ec807ae050601eb8140807ae0afa01eb834f807ae0dca01eb81f7807ae077e01eb83a1807ae102e01eb83d1807ae0dfe01eb801c807ae0e5a01eb8382807ae0e1a01eb838b807ae01da01eb80f5811be0eda00de8212c0a8c084b02390212c15040d3d025f82b68097e0ad2025f81e68097a071b083b01c6c0f9c071b075f01c6c05e4071b08c701c6c088c09490385841e80e16055a038580b680e160ada0385835680e160aba038582b580e160bda0385828680e160e760385828780e1609e6038582ad80e160de60385826380e160e320385838880e160ad2038582b380e1609ee0385827c80e1607ce0385838380e160dda0385839680e160e1a0385837f80e160e2a038583a180e160dd20385838d80e1609920385826580e160fc60385826680e160e4a0385819880e16030e038583af80e1600020385837280e1606660385830180e160b9a0385814580e160e720385823c80e1603d60385801f81dba0667083d0199c0f94066702fd0199c202c066700390199c1a2400990331841d80cc602da0331828680cc60ae6033182b580cc60ade033182ae80cc6118e) (ReplayFast.packedGroup 1 0x135841e804d61076013582b6804d600a201358356804d60aba013582b5804d60bda01358287804d60a1a))))
def a5 : List (Nat × Nat) := [(14,0x324155017e0af030817009e0220100074018004), (27,0x6a833c14406c02e01680ac050026808804001d), (40,0x6a833c15c0a203601700b6050027813409402e011008003a010), (154,0x6a833c14406c03081700b6050027813409402e011008003a010), (168,0x1dc0bb05782b411c02e), (188,0xd805c02d814009a04a01d808003a00c), (212,0x2e805801aa0cf05702b414406102e016c0a004f0170088040010), (303,0xd505d027813809b), (323,0x6a833c17c0af056828812202e), (408,0xe8216006a833c1580a204881840b805b028013c058020), (409,0x2e8155023c0bf05781780b604f011008003a004)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x830024c0544009300110024c142c009303f50024c13cc0093055b0024c1bcc009304c70024c1c64009307110024c1c2c0093072f0024c1c040093000d0024c15a4009305670024c13dc0093040d0024c1084009308e50024c1d1c009304190024c1cec009306ff0024c1cb4009307050024c1c34009307150024c1ba40093071b0024c1324009304cb0024c1c84009307e30024c22f4009304cd0024c0614009307250024c1cf4009301810024c1b84009308b50024c108c009301a90024c066c00930049020e406a6107601a981148231a030304f700c0c13e40303040700c0c10140303061d00c0c0c8c0303073500c0c04e40dcd0083841e8020e0ada008380288020e0d5a008382ae8020e0ad6008382f68020e0022008382858020e001a0083803a8020e10f6008381e78020e09ee008382b38020e0e3a008383758020e07ce0083804180606055a018180dd806060a1a018180d48060603d6018180c080a3608fa028d813d80a36067a028d812880a360a9e06a480f5c20f403d703f500f5c067403d7019f00f5c00dc03d706fb00f5c1d0403d7029900f5c0edc097901a9841d806a6107a01a98041806a6035201eb8370807ae0aba01eb82b5807ae0bda01eb8285807ae07ea01eb81e7807ae09e601eb82ad807ae0de601eb8263807ae0e3201eb8388807ae0ada01eb81f3807ae02da01eb80f580a360e0e028d819780a36090a028d80cd80a3608fe028d846f80a360616028d824d80a360c06028d82a781a9203d7083d00f5c143c03d7050d00f5c157403d7056b00f5c17b403d7050b00f5c0fd403d7056d00f5c156c03d7056900f5c159c03d704f300f5c13e403d7019d00f5c066403d7019f00f5c00dc03d704cd00f5c1f8c03d704cb00f5c132403d7071b00f5c1ba403d7071500f5c1c3403d7070500f5c1cb403d706ff00f5c1d0c03d7001d00f5c180c03d701eb0146c1bc4051b028d0149c232c052708d5039b407ae02da01eb82b9807ae0ad201eb82b8807ae007e01eb845e807ae030a01eb83b5807ae118e01eb81fe807ae080601eb8466807ae074604bc80ddc20f4037703f500ddc156c0377056900ddc159c0377055d00ddc13cc037704f700ddc1c840377071f00ddc132c037704cd00ddc13240377072500ddc1c6c037706e900ddc1c540377070d00ddc1c14037706ed00ddc06740377019f00ddc05f4037708d500ddc0ed411bd0083841e8020e0ada008383568020e0aba008382b58020e0bda008381fa8020e09e6008382ad8020e0de6008382638020e0e32008383888020e0e16008383978020e0e02008382b98020e0ae20083827c8020e081a008382108020e11ca008383a38020e082a0083837f8020e033a008380cc8020e033e008383968020e083e008382118020e0e0a008381578020e0066008384658020e076a008383868020e0dca0083838b8020e074600838041806ee026a01bb8150806ee0b22029280d4c20f40353055d00d4c15ac035305ed00d4c0fd40353056d00d4c101c0353040500d4c18740353083f00d4c0c8c0353057d00d4c1a7c035303f300d4c0a3c0353036300d4c04d40353060300d4c10340353042100d4c222408290135841d804d6107a013581fe804d60ae6013582b5804d60ad2013582b8804d6061601358181804d605fe01358178804d60736013581ff80e7200a300110028c0fd400a3000d0028c01d400a304f30028c156c00a306f30028c131c00a307190028c15a400a305670028c105c00a304910028c1c3c00a307130028c1c5400a307050028c1ba400a3071b0028c132400a304cb0028c1c8400a307e30028c133400a300370028c11dc00a30051009ac1234026b08e3009ac1284026b048f009ac066c09250051841d80146107a0051820b801460922005182b4801460ace005182ad8014609e600518387801460e2a00518374801460e3600518264801460996005183f180146099a0051801b8014608ee00518014801460dc20051837980146098e0051838c801460e2600518382801460856005182858014607ea005181e7801460ada0051827c8014602da005181978014603520051824980146030a0051807d8014603360051845e80146008a005182478014609120051801e8014600720051816e80146119e0448801bc1574006f04f7001bc1c94006f056b001bc1cec006f0199001bc22a40e71002982b5800a609220029839d800a6085600298203800a6080a0029830e800a6064600288008c20f40023083b0008c13cc0023055b0008c1bcc002304c70008c1c64002307110008c1c2c0023072f0008c1c040023000d0008c01d40023087b0008c15d4002305730008c15b40023056b0008c15a40023055d0008c0044006f06e1001bc00dc00a30051009ac17b4026b06ad009ac04d4037701bb00f5c054403d701eb0160c0a1c058303e50160c0c14058303030160c0bfc058302f70160c0e24058304b90160c12640583049f0160c05dc058301e90160c00fc058300ed0160c1db4058300e10160c0f84058300c30160c0b04092d01eb80a8807ae0a1e01eb82b6807ae09f201eb83a3807ae083a01eb820c807ae071201eb80bc807ae10f201eb800081b920377083d00ddc15b4037706ad00ddc06ec03d702ad00f5c07ac065303c50194c001c0653047d0194c09ec0653033d0128407ae107a01eb82b6807ae0d5a01eb80dd807ae055a01eb82ae807ae0ad601eb82f6807ae079e01eb81f3807ae0eba01eb83b2807ae02f201eb80f580ca603020329823e80ca608f20329813d80ca6067a0329814580ca60d4a025080f5c20ec03d7083d00f5c0f3c03d700f700f5c011403d703cd00f5c00e403d701eb0194c0bf4065303890226407ae107a01eb841d807ae0ada01eb8356807ae0aba01eb82b5807ae0bda01eb8301807ae0d5e01eb81ec807ae011e01eb805b807ae088a01eb8450811d20377083b00ddc0f3c037703e700ddc10540377041d00ddc001c037700f700ddc1d740377004500ddc0f340377003900ddc2284081d) (ReplayFast.packedGroup 3 0x4981118012603d2004983b9808220023083b0008c20f4002300750008c21ec002305670008c1c740023056d0008c15ac0023055b0008c15a40023055d0008c13cc002304f70008c0044009303f50024c142c009300510024c17b4009306ad0024c020c009301510024c0124051b02870146c0c2c051b02fd0146c1d04051b089d0146c2334051b01eb0146c1c94051b04cd0146c1bec051b07e30146c1c7c051b04cb0146c1324051b071b0146c1ba4051b07150146c1bc4051b070d0146c00fc051b08bd0146c1c14051b01850146c202c051b01710146c1dac051b085b0146c078c097901eb846a807ae0336017c8024c01d4009300510024c15740093056b0024c17b40093056d0024c1ab40093))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xd841d8003600ea000d843d800360ad2000d8006800460022004982aa801260b32004982bc801260af6004982ab8012608260049822c801260dfe0049812480126055a0049803c801260b8600498151801261116004981f28012606160049817e8012605fe004981788012607ee004983a0801260886004982398012608c2004982328012602e2) (ReplayFast.packedGroup 0 0x36107a))))
def a6 : List (Nat × Nat) := [(6,0xd506781700ac050026808804001d), (20,0x71c1aa0cf057028809a02e), (27,0x381835419e09103901b409a02d), (154,0xfb076035417e0af), (192,0x1d08e065540e3839019e04d), (212,0xb001f40c205c02d814009e020), (221,0x1aa0cf05602880da05a02b0134044010), (245,0xe820fc07803540da04d)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7270109c1cec042705370109c14d4042704810109c113c0427034f0109c1cac0427010d0109c088c0427020b0109c083c042702130148c086c1161009781f58025e001a009780aa8025e0dc20097830e8025e080a009782818025e0a0a009782b58025e0ab6009782b48025e0ace009782ae8025e09e60097827b8025e0a1e009782748025e0a22009782738025e0852009784498025e0e420097838f8025e10a60097839d8025e00b2009781078025e0996009782668025e0e6a009782648025e0e4a009782928025e0a4e0097838d8025e0e7a009783748025e0e2a009783868025e0e0a009781068025e069e009784348025e084e0097804b8013a041b083b0106c1cac041b010d0106c088c040d00758279801d60ab600758379801d6098e0075838c801d60e2200758385801d60e5e00758380801d60ada007582b5801d60ad2007582b3801d60aba00758206801d6084200758472801d60e8e0075839d801d60dfe007580c0801d60e5a00758266801d60e0a007583f1801d60e1a00758265801d60e2a00758264801d60e3606e88005c20ec0017083d0005c0034001703e90005c1574001704f70005c159c0017071d0005c1bac0017056d0005c15ac001705690005c05640017015f0005c1b84001704070005c10140017061d0005c20fc001703230005c15f40017069f0005c0fcc001700510005c191c0017000b003ac0abc00eb03dd003ac1ab400eb05cd003ac0cd400eb030b003ac0c2400eb02fd003ac0bfc00eb03eb003ac178406a5000b841e8002e1076000b82b58002e0aba000b827b8002e0ace000b838e8002e0dd6000b80068002e02be000b80ac8002e0dc2000b82038002e080a000b81918002e0c3a000b82be8002e07e6000b80288002e0c8e000b82b68002e0d3e000b841f8002e02ba000b82818002e07d2000b80148002e001600758144801d6056a007581b3801d606c60075814c801d606fe007581fe801d60df600758259801d60806007581da801d6075e00758392801d60e760075846a801d609720075839a801d601f6007580f8801d6021a00758315801d60a4e0075810d8083200a3056d0028c156c00a305690028c159c00a3055d0028c05f400a3043300c84002e1076000b80068002e0a0a000b81f38002e079e000b81e48002e0d42000b80ac8002e0dc2000b80148002e0166000b82b68002e080e000b82028002e0646000b834f8002e0786000b82ae8002e0ad6000b830e8002e0afa000b81f98002e02ba000b80af8002e0a06000b81f48002e09e6000b82ad8002e0de6000b82638002e0e32000b83888002e09ee000b82b38002e0e3a000b83758002e0ad2000b827c8002e00a2000b82868002e0a1e000b80c88002e02fa000b803a8002e0e0e000b823e8002e10be000b80418002e0f46000b81f58002e0696000b800580a460ce60291826f80a46088e0291802b80a4600720868803ac20ec00eb050d003ac15ac00eb055d003ac159c00eb0569003ac156c00eb056d003ac13dc00eb06eb003ac1b8400eb061d003ac15f400eb03f3003ac101c00eb0405003ac0c8c00eb050f003ac064400eb073d003ac1cec00eb0029003ac02cc00eb069f003ac0f3c00eb00f7003ac01d4052303c70148c182c0523024d0148c020c052306fb0148c1134052307350148c042c052300390148c18ec052300a703434020e107a008382b78020e0ae2008381de80d6200eb050f003ac143400eb056d003ac1b8400eb0407003ac101400eb0323003ac1a7c00eb055d003ac15ac00eb061d003ac15f400eb083f003ac13cc00eb055b003ac1bcc00eb04c7003ac0cd400eb00750041c0f64010702910041c215c0107003f0041c00e40107049f0041c0d2c0d8d0075841d801d601ee00758059801d60ada00758203801d6080a00758191801d60d3e007581e1801d60aba007582b5801d60c3a007582be801d607e60075841f801d6079e00758279801d60ab600758379801d6098e0075838c801d60e2200758385801d609ee0075827c801d607ce0075811c801d610da007581e6801d600fa00758343801d6009600758053801d60ce6007582de801d60f4600758292801d60a520075843f801d60d62007583d9801d6021600758395801d6069e08168028c20f400a3083b0028c003400a305050028c0f9c00a303cf0028c0f2400a306a10028c0f0c00a3056b0028c056400a306e10028c20fc00a3015d0028c057c00a303e90028c156c00a305690028c15bc00a305710028c159c00a3055d0028c13cc00a304f70028c1c8400a3071f0028c132c00a304cd0028c1be400a304c90028c1c9400a3071b0028c05f400a306e90028c0ef400a307150028c178400a303590028c1c3400a3031b0028c09bc00a303eb0028c182c00a307050028c1bb400a302990028c202c00a300f70028c163400a3000f0028c042c00a302390028c0f3400a306870028c01640099000d841d80036107a000d843d8003609e6000d82ad800360de6000d8263800360e32000d8388800360ace000d838e800360ada000d82b5800360aba000d803a80036001a005181e980146023e005180948014600ca0051802d8014600ce005180a680146111a0051845d80146111e00518286801460e76005180088014611de00518024801460bda005181568014600a2008383708020e051a008383018020e050e008381ec8020e01060293800380a4e006e008f81f38023e0eca008e8146c20f4051b02fd0146c0e240899008384478020e111a008383838020e10c2047c8028c20f400a304f30028c156c00a306f30028c131c00a307190028c1c4400a3070b0028c15b400a3056b0028c157400a304070028c101400a3061d0028c060400a303230028c15f400a308170028c1a7c00a302fd02e640126111e00498446801260e2600498246801260e0a08608008c20ec0023083d0008c223c0023056d0008c15ac0023055d0008c105c0023040f0008c1074002305ed0008c1ab40023034b0008c0bf4002305df0008c0c740f71) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x4f300ebc04c403af00a700ebc083c03af018500ebc04bc03af00a100ebc05fc03af029300ebc082c03af03fb00ebc076403af01d70160c033402c50293841e80a4e07fa029380ef80a4e0fde08d4810ac20ec042b069f010ac0f0c042b06e1010ac1014042b0407010ac1464042b085f010ac04e4042b0525010ac14a4042b0527010ac1cf4042b0707010ac1e1c042b020d010ac1cac042b00af010ac007c042b021503d940a4609e6029182ad80a460de60291826380a460e320291838880a460e16029182b480a460ace029182ae80a46102e0291840580a4603020291838280a46099a0291838680a460fc60291838a80a4609960291837480a460992071a8109c20ec042703eb0109c15ac0427) (ReplayFast.packedGroup 2 0x766107601d98386807660dda01d9807b807660e0a01d98286807660ad601d9846f807660b1601d981b28076605ae01d982c980766100e01d9815f80766040201d980fd807660dde01d9809780766018a008a80ebc20ec03af00af00ebc15ac03af050d00ebc1cf403af072b00ebc088c03af010d00ebc0fb403af056f00ebc13d403af))))
def a7 : List (Nat × Nat) := [(5,0x1aa0cf05101700ac04d011008003a011), (6,0x6a833c0b8056028013404401d), (8,0x6a833c14009003000b803c010), (36,0xc440d506782b8140060017008803c010), (40,0x7170e383c01aa0a204301c00d404d), (58,0xe3835419e0a20480134044010), (65,0x1e20e106f03541a0060), (71,0x2b00d805c028013409403c01800b405400c), (75,0xdf06a833c15806102e015809a02f011008003a013), (235,0x1d04c901760ac04741fc0d5057027c13406603081780b805b02b013407802f016809804000e), (236,0x74131004001e20eb06a834019e0be05d82c01580aa051026810007a03801b00b603e01d00c004402000e805402000c), (262,0x3b585f81fc07603701840bc02f), (265,0xe860eb06f835419e0ac03601840b802f010007803a00c), (266,0x1d04bf40fe07902b014409204702180ce06102f013805e02200f0048020004), (326,0x35419e0bf057818009e01e), (328,0xe841c706a833c14409e026808803c012)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc783828031e056600c7811e8031e0e1a00c784748031e0e2a00c783f18031e0dd200c782658031e0992071a804cc20ec0133056b004cc1cec0133010b004cc0f44013303e9004cc1574013304f3004cc13dc013304f9004cc1cd4013307a3004cc1e6c0133085d004cc137c013304e1004cc137401330161004cc1cac01330053004cc02d4013301ab004cc02a4013100c5841d80316001600c5800c8031609e600c580068031607d200c582828031600ea00c580178031600de00c5808580316011600c5801c803160a1a00c582b680316080e00c5820280316064600c5834f80316078600c582ae803160ad600c5830e803160afa00c581f980316112a00c582818031610f600c581e7803160ab600c5837980316098e00c5838c803160e2200c582b48031609f200c5842f803160a4600c5809c803160a4a00c58383803160f1a00c583ca8031601ee00c580578031610a600c580b080316008a00c5803e8031607f200c5805380316038e00c5831d80316038200c5844280316044200c58113803160ed6009781fe807b20117083d0045c20ec011704070045c1014011703230045c18740117056d0045c15ac0117055b0045c15a40117056f0045c15c4011705670045c1574011704f30045c13e4011707210045c1c7c011700790045c132c011704cd0045c1be4011706ff0045c13240117027b0045c1d04011703570045c1d0c0117071b0045c100c0117030b0045c0c74011703b10045c0fac011706e70045c0604011706e90045c137c011704dd0045c1c9c0117073b0045c20cc0117072b0045c08440cf9006f8203801be080a006f8191801be00ea006f830e801be0ace006f838e801be0ada006f82b5801be0ab6006f82b4801be0aba006f8279801be09ee006f827c801be1176006f80378022e0a1a008b839d8022e0522008b839a8022e114e008b842f8022e0fc6008b83828022e0996008b83868022e0992008b838a8022e0e3606e88037c20f400df05690037c159c00df071f0037c053400df027b037c400be107a002f841d800be0ad2002f82b7800be0ae2002f82b3800be0a1e002f8274800be09ce002f8218800be1126002f838f800be04f6002f802c800be114e002f81ab800be029a002f81f5800be0216004e800cc002c0033000d000cc1574003304f7000cc159c0033071d000cc1bac0033056d000cc15ac00330155000cc056c003306e1000cc101c00330405000cc187400330323000cc15f40033069f000cc0fcc00330051000cc01d4003300190017c08f4005f03670017c126c11990019841e800661076001980068006602aa001981f4800660ad6001982ae8006609ee001982b3800660e3a001983758006602b60019837080066080e001982028006606460019830e800660afa001981f98006600a20019832380066107e001982b68006600160019803a8006611de0019819a8006607d60019834f800660786001981f6800660a060019828280066079e00198279800660ab60019837980066098e0019838c800660e22001982b48006609ea0019827c80066012e001980c88006600de001981e8800660216001981a980066075e001984668006606ca0019846a8006601f600198062800660032002f8383800be10be002f83d2800be0f46002f801c800be09be002f8022800be00b2004e800cc20ec00330229000cc03ec0033010b000cc0f44003303ed000cc0f3c00330573000cc15a400330567000cc13d4003304f7000cc13e4003300af000cc00bc003304cd000cc1c7c00330039000cc011400330059000cc04c400330095000cc0614003301f7000cc01340033012f000cc022c0033017f000cc07bc003300190063c031c02c701db00b1c1e4c03a900c5841e80316107600c582ae803160ace00c582b4803160ab600c582b68031609ee00c5838e803160dd600c580068031602aa00c58370803160ad600c5830e803160afa00c581f980316080e00c5820280316064600c580c88031602b600c5802880316001600c5803a8031607d200c5832380316107e00c5847780316066a00c581f58031607da00c581e88031606a600c581d780316119a00c581b28031611aa00c5807d80316057600c5828280316079e00c582798031609f200c5828680316113600c583908031600f200c580fc8031603ee00c58265803160dfe00c5831280316099200c583a180316094600c5838d803160dce00c5817a803160dd200c5826f8031609ba08328017c20ec005f02290017c03ec005f03d10017c0fb4005f03cf0017c15ac005f056f0017c1574005f04f50017c13cc005f04f70017c13e4005f073b0017c1cd4005f01390017c1e5c005f078f0017c00e4005f00450017c0164005f01310017c0614005f01f70017c013c005f012f0017c05fc005f01ef0017c00bc018b01db00b1401be1076006f841e801be0aba006f82b3801be0ad2006f82ad801be0ada006f827b801be0e3a006f8375801be001a006f80aa801be0dc2006f82b5801be0c3a006f82be801be07e6006f8203801be080a006f8191801be07d2006f80ad801be00a2006f8323801be107e006f8005801be00ea006f8477801be066a006f804b801be0322006f81f5801be0576006f834f801be0786006f8281801be0a0a006f81e7801be09e6006f8379801be098e006f838c801be0e22006f827c801be0426006f8148801be04da006f81a7801be04a2006f82a7801be0a9a006f810a801be0e6a006f8266801be0fc6006f838f801be0996006f8286801be0992006f839e801be0f46006f83cc801be0f3a006f83d0801be0e36006f8395801be09c2006f826e801be0dd2006f8086801be0446006f838a801be0e1a006f8376801be01ee006f8057801be03ae006f845e801be008a006f8021801be0de2006f828b801be00de00c581798076200df083d0037c20ec00df04f70037c13e400df03b50037c0ee400df08d50037c1bf400df01f10037c080400df01fb0037c04bc00df008b0037c031400df00d90037c0f5c00dd) (ReplayFast.packedGroup 3 0x99820f802660dfe0099832380266077a00998041802660e5a009982f08026606960099838280266063600998207802660e1a0099814c802660e2a00998374802660e360099826480266099600998390802661192009983918026601ee009981b581c1a005f002f02064022e1076008b841e8022e0032008b80058022e001a008b82828022e07d2008b82ae8022e09ee008b82b38022e0e3a008b83758022e0ada008b82b58022e0ab6008b82b48022e09e6008b827c8022e080e008b82028022e0c3a008b844a8022e00ea008b81918022e0afa008b834f8022e07e6008b81e18022e005e008b80c88022e00de008b80858022e0116009982868026600720099839e80266013200c5842f80316018a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xc7819b8031e069e00c7825c8031e0faa00c780538031e0e9e00c7845e8031e079600c783788031e05e602668062c20f4018b055d0062c1334018b06f90062c1c94018b07410062c0ef402f90099841e802661076009982ad802660de600998263802660e3200998388802660e16009982b5802660ad2009982b3802660aba0099847280266083a) (ReplayFast.packedGroup 1 0xc7841d8031e107a00c780578031e0ad600c782868031e0e7600c782ad8031e0ace00c782ae8031e09ee00c7827c8031e0e6a00c782af8031e00ee))))
def a8 : List (Nat × Nat) := [(12,0x6a833c15c0a203081700ac04d017808804001d), (23,0x1aa0d006781800b805602400bc04402000e804c02000c), (55,0x71c1aa0cf05101800ac04d0110078024010), (69,0xe3835419e0ae05101700ac04d017808804001d), (75,0x5e80fc07c03d81c80d403a), (76,0x3541a00cf05102400e006002e015809e04a02400bc04402000e804001c00c), (98,0x1bbc1aa0cf04881c00c8060), (99,0x70332415501dc0e607003541a00cf065028013e09a04702180c005c02d813408c02f016808003c01d0070030010007)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7382e1801ce008a007381f2801ce05fe0073817b801ce05e200738072801ce08e60073822e801ce08c200738061801ce03d200e0802cc20f400b3055b002cc13cc00b30569002cc159c00b3056b002cc157400b304f7002cc15e400b3057b002cc210400b304cd002cc1f8c00b304cb002cc132400b3071b002cc1ba400b30715002cc1c3c00b30557002cc155400b303e9002cc057c00b3015d002cc11a400b30465002cc0dec00b302af002cc020c00b3060b015140066107a001982b5800660aba0019827b800660af2001982bd80066108200198375800660032005982328016600b200738209801ce10ba007383a0801ce077a007381db801ce077605e6802cc20f400b3083b002cc119400b30595002cc03cc00b30505002cc0fa400b303cf002cc057c00b300b3002cc11a400b303bd002cc020c00b305e1002cc0fac00b30349002cc0d2c00b30279002cc11cc00b30443002cc10e400b3010d002cc003c00b30039002cc034c00b3061302db40066107a0019841d800660ab600198279800660ad2001982b3800660ad6001982ae8006609ee001982bc800660af60019842080066099a001983f180066099600198264800660e3600198374800660e2a00198386800660e0a00198381800660e0200198286800660e7600198287800660b2a001980798006607ce0019829e800660ac60019829d800660a06001982828006607d2001981e7800660ada0019827c8006602aa001980ae8006602b6001983708006608260019823480066080e00198202800661116001980228006600b20019804a8006600e60019803b8006608aa0019800c802260886008980858022602e20089802780226009a0089826f80226002a0748800cc091c00330019019a401de0a7a0077829d801de09f200778429801de11660077803f801de0f4e0077809c81d2200e7083b0039c083c00e7056b0039c143400e7073b0039c15a400e703f70039c0de400e704730039c043400e7016f0039c088c00e702070039c1dac00e705270039c07940f4d0019841e800660ab2001982ab800660ad2001981f580066069e001983b58006608e6001981fe8006603d2001982308006605ba0019817980b620017083d0005c20ec0017000d0005c140c001705050005c0fa4001703cf0005c15b40017056b0005c156c001705690005c159c0017055d0005c13cc001704f70005c13e40017000b000cc006400e703dd0039c17b400e706ad0039c00bc00e70073003bc01dc011306e10044c055c011308210044c052c011300c50044c1f8c0113071f0044c132c0113050f0044c13240113071b0044c1ba4011307150044c21d40113070d0044c180c011306af0044c0a1c011307050044c0f64011307090044c1bb40113072d0044c02dc011300f70044c1bfc011306710044c1d0c0113003d0044c00fc011306e50044c0a2c0de10077841d801de107a00778156801de0ada00778356801de0aba007782b5801de0bda007781ee801de0ad2007782b3801de080e00778202801de0c3a0077841f801de112a00778191801de0afa0077819a801de0d3e007782e6801de07d600778185801de05fa0077817f801de0e8203528039c00bc00e703dd0039c107400e700750039c1b8400e701570039c0e2400e7043d020f400be107a002f82b6800be0d5a002f82ae800be0ad6002f82f6800be07ba002f81f4800be0ad2002f82b3800be07da002f80aa800be0dc2002f8203800be080a002f830e800be107e002f803a800be0646002f82be800be066a002f8156800be0d3e002f81f5800be0b9a002f817e800be05fe0352800cc20f40033000b000cc0034003300190017c00a4005f04170017c1b84005f01570017c0554005f048f0017c1234005f03bd03a04006610760019841e80066001600198006800660a06001982828006607d20019843d800660aba0019827b800660ace0019838e800660dd6001982b6800660ad6001982ad800660ad200198279800660032002f8045800be0dc2002f80a4800be02ae002f83df800be1042002f80a5800be005e0073804c801ce11de00738062801ce0fc60073838f801ce099600738286801ce09920073839d801ce0e3600738374801ce0e2a00738386801ce0e0a00738396801ce0dfe007383a1801ce0112007381e8801ce02160073801c801ce11920073829f801ce023a00738054801ce0ece0073804d801ce0d6200738298801ce00e6007782bb801de0e720077839b801de0df6007780be801de077a07408039c20ec00e7083d0039c1c5400e7070d0039c03dc00e706ed0039c0acc00e7055d0039c13dc00e706eb0039c15ac00e704f90039c15f400e700c70039c1c9400e707330039c1bec00e700770039c01cc02c3027b00b0c1b9c02c3070900b0c08cc049d00c7841d8031e0e2a00c783868031e01ee00c783768031e0ad600c780be8031e0e7a00c781b38225a0113083d0044c20ec0113056d0044c156c011304f30044c15a4011305670044c13dc011300c50044c1f8c011304cb0044c13240113071b0044c1ba4011307150044c1c34011307050044c1cb4011306ff0044c1d0c0113056b0044c14340113073b0044c23bc0113055d0044c13e4011303e70044c22ec0113080b0044c1c940113026d0044c05f40113073d0044c2184011306470044c0aec011302510044c093c011303c10044c031c0113023d0044c1a7c011306e50044c150c011302330044c00f4011307090044c02c4011301310044c15dc011307390044c158c0113008900b0c0cdc02c3075100b0c1eac02c3034f0395404c6107a0131815d804c60ad6013182ae804c60c8e013182ad804c60afa013181b3804c6119a013181c0804c60772013181f880d7a018f07150063c1c34018f056b0063c1434018f073b0063c0f3c018f055d0063c13dc018f04f90063c0f9c018f06ed0063c1a94018f03c30063c14e4018f05510063c1534018f05bd0063c031c026305770098c1ce4026308b30098c0204026307810098c145c10a5) (ReplayFast.packedGroup 4 0x17083b0005c20f4001705670005c1c740017056d0005c15ac0017055b0005c15a40017055d0005c13cc001704f70005c13e40017000d0005c0fa40017000b0037c0f4c00df01170037c049400df01290037c019400df00630037c016c00df00670037c223400df08bb0037c223c00df07250037c01bc00e706e10039c052400e701570039c1efc00e7014b0039c05f400e706470039c006400e708ef0039c031400e702bb0039c094400e707e30039c093c00e704cb0039c0f0400e704c90039c1c6c00e706e90039c1c5400e7070d0039c1c1400e7072d0039c202c00e706ff0039c1d2c00e707430039c08d400e702310039c1c2400e7069f0039c153c00e7023d0039c153400e706ed0039c01c400e7070f0039c0a3410610071841e801c6107600718373801c607ba00718038801ce0c9600738055801ce0e9e0073803d801ce0796007381f8801ce04ce00738185817da0033056f000cc15c40033040f000cc10740033034b01ab4002e1076000b841e8002e001a000b82828002e10f6000b81e78002e0ace000b838e8002e0ad6000b82ad8002e0ad2000b82ae8002e09e6000b827b8002e0016001982cc800660af2001982bd800660b2a0019837f800661082001980798006600f200198266800660fc6001982658006609920019838d800660dd20019838a80066003200738387801ce00b200738209801ce049200738445801ce055a))
def a9 : List (Nat × Nat) := [(5,0x35419e05c02b013404401d), (12,0x6a834019e0a0048018003c010), (23,0xd506782bc1440610288134044010), (44,0x35419e0a3028813405c011), (56,0x15501e20ee06802c01500a004f826811c086037011807c03801800bc05a02900f0038010004), (99,0x3a099201d60d503901c007a01d), (152,0x1e20e606a834019e0ad0540288122070)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x83c80fbc09d4107901ef8137820f203db027b041e407960b6a083c80edc0bec107901d9817f820f203af03ad041e407560756083c80e0c0bd4107901bf81d8820f203570301041e4064e075e083c8097c04bc107500f9807c820ea015f00af041d402e60172083a8075c03ac1075017f82d7820ea017700bb041d4035e01ae083a8065c032c107500d18068820ea017b00bd041d4036601b2083a8058c02c4107500b7805b820ea017f00bf041d4058e045a083a80b0c089410750153810e820ea01df00ef041d4052e0452083a80a4c089c107500b38059820ea00cb0065041d401b600da083a8034c01a41075005f802f820ea018300c1041d403860b3a083a8061c0c84107900ab841d802ae0632083c8054c20f401530317041d4026e1076009b8186820f20133083b004cc0c141079008b841d8022e062a083c8030c018410750073841d801ce107a0073838a801ce0e1a00738382801ce0aba0073827b801ce099a00738392801ce079e0073815d801ce00e6008b81fa8022e112e008b80448022e1172008b846a8022e1136008b81148022e03ee008b81018022e0b7e008b80228022e07d6008b80ba8022e079a008b84058022e04da02648044c20f40113083b0044c0fd4011305730044c15c4011303e70044c1bb4011306a50044c067c011302550044c23540113031f0044c0c440739007381f3801ce0eba007383b2801ce0ec2007383af801ce116e00738458801ce06ca0073845a81bb2001b000b0006c1b8c001b04050006c101c001b056b0006c15a4001b05670006c1574001b04f70006c000c001b000d0039c15dc00e703250039c01cc011304cb0044c1c84011307e30044c14340113073b0044c01ec011307390266401ee0a1e007b8371801ee080a007b82b3801ee0ab6007b83e6801ee0ada007b8279801ee0286007b803b801ee0e86007b837f801ee0e5a007b8382801ee0e1a007b838a801ee0dd2007b838d801ee0dea007b8009801ee02da007b80d8801ee10e6007b80a98053a00ef083b003bc02cc00ef03dd003bc13e400ef03e7003bc198400ef06e7003bc21cc00ef04e1003bc029400ef0757003bc14ac00ef052d004e401ce000600738371801ce080a00738203801ce0ace007382ad801ce0f9a0073832c801ce0ada00738279801ce09f200738264801ce0dee0073838d801ce00260073809b801ce0dd200738439801ce0dce0073838a801ce009600738386801ce112600738382801ce0e860073839681bfa001b083b0006c20f4001b00030006c002c001b06e30006c101c001b05670006c156c001b07cd0006c1964001b056b0006c15a4001b055d0006c13dc001b04f90006c15f4001b05610006c0fcc001b03bf0006c003400e704cd0039c1f8c00e7071f0039c132c00e7050d0039c143c00e706f70039c004c00e705b30039c21cc00e707a30039c012c00e701830039c18dc00e701210463400361076000d841e800360ace000d8005800360dc6000d8203800360ab6000d82b0800360a72000d83e6800360aba000d82b5800360afa000d81f9800360166000d80018003607ba000d820280036079e000d82b68003609e6000d827b8003609f2000d8006801ce0a1a00738287801ce0e76007383ee801ce0b660073837a801ce0e3600738374801ce0e2a00738386801ce0e0a00738396801ce0dfe007383a1801ce0cc200738372801ce10e60073801e801ce009600738052801ce008a00738088818ea001b083b0006c159c001b000b0006c1b8c001b04070006c156c001b05610006c14e4001b07cd0006c1574001b056b0006c15f4001b00b30006c000c001b06590006c15b4001b05690006c13cc001b04f70006c13e4001b03e70006c1c84001b071f0006c01e4001b04cb0006c1bfc001b04c90006c1bdc001b071b0006c004c001b05b30006c1ba4001b08730006c1cd4001b07150006c012c001b01f50006c1c9c001b073b0006c1c34001b08930006c1d0c001b06e50006c0504001b07570006c0fd4001b08990006c225c001b06ed0006c22e41135000b841e8002e1076000b82ad8002e0ad2000b82b38002e0aba000b82798002e09ee000b8005800360a12000d82808003602d2000d80b5800360a0e000d80b3800360e42000d838f800360996000d8266800360df2000d8264800360e4a000d838d8003611aa000d837480036076e000d838a800360e82000d8386800360e0a000d8037800360e5a000d8006801ce0dfe007380328239200df056b0037c157400df05790037c15ec1081000d841d80036107a000d8386800360e0a000d846a80036076e000d82b9800360ada000d82b5800360ad2000d82b7800360ae2000d82ae8003609f2000d81f380036001a006f8387801be0bda006f8356801be0056006f81ac801be0bc2006f81a4801be0622006f8184801be0742006f81ce801be087a006f81fe801be0b16006f81cc801be02a205f88015c20ec0057083d0015c15b4005706ad0015c15740057056b0015c17b4005703b70015c15cc0057056f0015c15c4005703390015c0cec005703550015c0c440057031b0015c0c24005703a10015c0e740057058b0015c15f4005705f90015c186c00570879034f40036107a000d841d8003611aa000d81db800360e82000d8396800360dfe000d8472800360ada000d82b7800360ae2000d8006800ae06b2002b82f0800ae07d6002b81a5800ae04f2002b8405800ae0e96002b8007800ae0216002b8439800ae00ae002b8026800ae0fda002b8274800ae006a002b8015801be0e8605bc8006c20ec001b083d0006c2354001b03b70006c1d04001b072d0006c1bfc001b08e50006c02cc001b05730006c15ac001b056f0006c15c4001b055d0006c0ce4001b033b0006c0d54001b017d0006c0c5c001b03110006c09bc001b03a10006c0e74001b080b0006c162c001b000f0006c15f4001b08730006c1874001b01c50006c1b84001b01ad0006c06fc001b01bd0006c0fc4001b01930006c0e2c001b04c10006c1bf40e79) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x83a813cc20ec04f3030b041e409d6077a083c8139c0eec1079026f81dc820f204d303b7041e40926076a083c8123c20f4048f05ad041d408d60b56083a8118c20f40463040b041d408b61076022d8204820f2045305a7041d403d601ea083a806ac0354107500f18078820ea01e700f3041d403a601d2083a8069c034c107500c98064820ea044f059f041d40336019a083a8067c033c107501078083820ea01b700db041d4018e00c6083a802ec01741075006b8035820ea020b0105041d403fe01fe083a8086c04341075010b8085820ea016b00b5041d4089605d2083c810ec0b7c107902158139820f204270269041e4084605de083c8105c0bc4107902078179820f2040305a5041c407e604f2) (ReplayFast.packedGroup 2 0xba605f2083c816fc0bf4107902d9841e80b660612083a816bc20ec05af0307041e40b06107602c18181820f202070103041d404260212083a810fc087c1075010f8087820ea04470223041d40afe107a02bf818f820ea0527083d0149c0c741075027b841e809ee0626))))
def a10 : List (Nat × Nat) := [(5,0x1aa0cf02b013404401d), (6,0x3540c205c02b014009a02f011008003a011), (21,0x3f41c20d5068833c1980af05101f00c002e), (46,0x8403e019), (47,0x8403e011), (48,0x18404201f), (49,0x8403a019), (50,0x8403a011), (52,0x84032011), (53,0x184042019), (54,0x184042011), (55,0x3818354146064), (57,0x3b59bbcc900f1075835412c091047022811007303081700a004f026812805e022010007402000c), (59,0x2aa02180d605c0280134094047017808002200c), (61,0x1aa0ce04301ac0c205c02d814009a02f011008002200c), (68,0xe825f806a82c015809c0488238114088036813402000c), (69,0x1720b1), (76,0x17e0b9), (77,0x17a0b9), (84,0x1720a1), (85,0x2020b9), (87,0xc405e02d), (88,0xc405e029), (89,0xc405e011), (90,0x1c406202f), (91,0xc405a029), (92,0xc405a011), (93,0x1c406202d), (94,0xc4052011), (95,0x1c4062029), (96,0x1c4062011), (97,0x2000be05e02e01600a0), (100,0xe406e035), (101,0xe406e029), (102,0xe406e019), (103,0x1e4072037), (104,0xe406a029), (105,0xe406a019), (106,0x1e4072035), (107,0xe4052019), (108,0x1e4072029), (109,0x1e4072019), (112,0xfc07c03c0146081), (116,0xf4076035), (117,0xf407602d), (119,0x1f407a03b), (120,0xf406a02d), (121,0xf406a01d), (122,0x1f407a035), (124,0x1f407a02d), (127,0xfc07602f), (129,0x1fc07e03b), (130,0xfc06e02f), (131,0xfc06e01f), (132,0x1fc07e037), (133,0xfc05e01f), (134,0x1fc07e02f), (135,0x1fc07e01f), (151,0x50010003e01e00e0060020), (164,0x2040fa071), (165,0x2040fa061), (169,0x2040fe07d), (176,0x2040fa079), (177,0x2040f2061), (191,0xb803c010007d03881b80a002d), (201,0x4041fe0f1), (213,0x3fc17e09f), (223,0x4041fe0e1), (224,0x3fc17e0bb), (234,0x4041fe0fd), (235,0x4041fe0f9), (236,0x3fc17e0af), (237,0x3fc17e0b7), (242,0x10007f83f41ca0bb), (246,0x384142091), (247,0x38414209f), (251,0x38414209d), (252,0x384142099), (256,0x1c20de06c0340162060), (259,0x2fc17609f), (261,0x2fc1760af), (264,0x2fc1760b7), (265,0x28413e09d), (266,0x28413a091), (270,0x2f417609d), (271,0x2040fe079), (273,0x2040fe061), (274,0x2f415a09d), (275,0xbc03e010007d03c81d80b0035), (276,0xbe03f010007d03d01e40d8035), (278,0x65831c096047), (280,0x67832c09e04b), (282,0xbe03f010007f03e81d00b803b), (291,0xf405f82d41640a4), (292,0x4041fa0f1), (308,0x4041fa0e1), (311,0x4041f20f1), (313,0x4041f20e1), (314,0x4041e20e1), (316,0x2020bf), (317,0x2020bd), (329,0x2020b1), (351,0x2020a1), (352,0x17e0bd), (363,0x17e0b1), (364,0x17e0a1), (367,0x2fc15e09f), (372,0x2fc16e09f)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5b301d3c05b4074f06e901d3c1ccc074f07a301d3c1e7c074f073d01d3c005c074f003d01d3c0e5c074f03f501d3c225c074f004501d3c0614074f075301d3c06a4074f085b01d3c01fc03410397809e80e5e079e039781f380e5e0eba039783af80e5e008a039780908231a04c3056b0130c143404c3073b0130c143c04c303f30130c1b8c04c304050130c159c04c3055b0130c1f3404c303cf0130c15b404c3055d0130c13cc04c304f70130c13e404c307250130c1f7404c3073d0130c16cc04c305230130c149404c305290130c1bd404c3041b0130c1c6c04c306e90130c1c5404c3070d0130c1c1404c3072d0130c1bfc04c307430130c1b9404c301450130c00f404c301c30130c0fd404c308970130c011404c300a70130c061404c300150130c1d4c04c300850130c127404c308af0130c12b404c3014b0130c16fc04c303eb0130c05c404c3016f0130c112c04c304af0130c081c04c303970130c07ac04c301930130c0dd4074d001581ee80056002a0261827180986089602618136809860bb20261804f809860256026182df8098607d6026180b78098604c205db80d5812ba0bb303e502ecc04640bb3026102ecc0fac0b7d01c381e78070e07ce01c383ae8070e0ec601c380228070e024201c3808e8070e038600c68039c002c00e706e30039c101c00e705670039c156c00e705610039c151c00e705430039c151400e705390039c1f3400e7055d0039c15ac00e7057d0039c003400e706590039c15b400e705690039c13cc00e704f70039c13e400e707210039c1c7c00e700790039c132c00e704cd0039c1bfc00e704c90039c1bdc00e707250039c239400e7071b0039c16cc00e706e90039c1cd400e707150039c1c9c00e7073b0039c1c3400e705110039c1d0c00e706e50039c050400e7007302ecc05f40bb300b502ecc08bc0bb301ad02ecc174c0bb303f502ecc07ac0bb3019d02ecc22e40dd905d381f38174e0ec601bc82e8c20d4107905cf8417820ea0b97082d041d417261056083a82e3c20a4107505c38413820ea0b830825041d416ee1046083c82dbc207c107905b5840e820f20b5f081b041d416b61032083c82d5c2054107905a98409820f20b4f083d02d3c2044107505a58407820f20b470809041d4167e1006083a82cec20041079059b83ff820ea0b3307fd041e4165e0ff6083a82cac1fe41079059383fb820f20b0307f5041d415ee0fe6083c82bcc1fc41079056383f7820f20abf07eb041e415660fd2083a82abc20f40aaf07e7041d415560fc2083a82a9c1f7c1079055183ed820f20a9f07d9041d415360fae083a82a0c1f541075053d83e9820ea0a7707d1041e414d60f9e083c8298c1f2c1079052f83e4820ea0a5b07c5041d414ae107a052b83e1820ea0a3307c1041d4145e0f7a083c8273c1edc107504db83da820f209b307b3041d4133e107a04cf83d8820ea098307af041e412f6107a04bd83d6820ea097707ab041d412e60f52083c825bc1b74107504b5835b820ea096706bf041d412c60d9e083c8252c1acc1075049f835d820f2093306d5041e4125e0d72083c824ac1b7c107904938366820ea091f06d3041d41236107a048d8368820ea091306cb041e4121e107a04878364820ea090b06c1041d4120e107a0483836d820ea090306c5041d411fe0d2e083a823ec1a44107504798345820ea08ef0693041e411d60d0a083a8239c1a641079046f8337820ea08d30675041c411960cbe083a8230c19741075045d833d820ea08b3067f041d411560cce083a8227c19e41075044d8332820f20893066b041e4111e0cb6083a8222c19b4107504438331820ea087306af041e410960ca6083c8211c193c1075041f8326820ea083b0651041d410660caa083a820ac18e4107504138313820f20817083d0205c188c10750409831e820ea07f7083b01fdc18fc107903e18317820f207af083b01ebc184c107903bd8314820ea07770635041c40ee60c2e083c81dbc1894107503b58316820ea07670619041d40ec60c3e083a81d7c1884107503ad8321820f207570645041c40e660bd2083a81c6c17bc1075038b8303820ea070b05d9041d40dee0bc6083c81bcc18241079035382fd820f2069305fd041e40ce60c1a083a819bc183c107503298319820f206430837041e40c7e0be2083c818ec18141079031b8301820f206330601041d40c5e0bb6083a818ac1aac1079031382f5820f2062305c1041e40c3e0b92083c8186c20f4061b05cf041d40c2e0ba2083c8184c171c1079030782e5820f2060b06a9041e40c0e0b6e083a8180c174c107502ff841d80bfe0b52083c8166c0b34107902c38161820f2058f02c7041e40bf60b2a083c807bc03dc107500ed8076820ea01f700fb041d40486107a01218090820ea0237083d008dc046c10750127841e8049e024e083a817dc20f405f705a3041d40ac60562083c8168c0b44107902cb8165820f2058b02c5041e40b4e05a6083c8167c0b3c107902c98164820f205ab02d5041e40be60766083c815bc0adc107902b38159820f2023b083d008ec047410750123841e8048e0246083a8095c20f40257012b041d40aee0576083c815cc0ae4107902b5815a820f200b7005b041d4019e00ce083a8094c20f402530129041d40496107a01258092820ea023f083d008fc047c1075012d841e804b6025a083a8155c0aac107902a98154820f2055b02ad041e40bde05ee083c8157c0abc107900fd807e820ea02030101041d40466107a0119808c820ea022f083d008bc045c10750115841e80456022a083a8089c20f402270113041d40446107a01118088820ea05eb083d017ac166c107502e78173820f205cb02e5041e40b6e05b6083c8179c20ec05e7030f041e40b8e05c6083c816ec0b74107902ed8176820f205d702eb041e40b8605c2083c8138c09c41079026b8135820f204ef0277041e409b604da083c8178c20ec05e3031b041e40bbe107602ef8188820f204430221041d408be045e083a8115c08ac1075) (ReplayFast.packedGroup 3 0x26182668098609920261837b809860e4a0261838d80986026e02618374809860dce0261838a809860e1a02618382809860e5a0261837f809860e86026182888098611260261839d809860e7a0261804a80986030a0261839c8098611660261809f809860852026183ae8098607ea026180cb80986116a08d48039c003400e7000b0039c1b8c00e704070039c159c00e7055b0039c1f3400e703cf0039c157400e704f70039c1c7400e706eb0039c196400e7056b0039c15a400e704f30039c13e400e7057d0039c158400e703f30039c14e400e703bf0039c151400e705470039c01cc04c3050d0130c143c04c3026101d3c1334074f07e301d3c132c074f04c901d3c1bdc074f071b01d3c04f4074f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x55811e80156074e0055811c80156048200558225801560216005580b8801560072005481d3c0f34074f025d01d3c112c074f017104344098600160261837180986080a02618203809860ace026182ad809860f9a0261832c809860ada026182b5809860ad2026182ae8098609e60261827b8098609f2026181f3809860e420261838f809860996) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x55837a801560e3600558374801560e2a00558386801560e0a005580a1801560786005581f3801560eca005580bc801560eaa0055845980156093a0055823d80156050a) (ReplayFast.packedGroup 0 0x5582ad8015609e6))))))
def a11 : List (Nat × Nat) := [(10,0x2c012e06a833812c09104701b80c205c02d814009c02f013008001e00b), (42,0x6a833819409104581b00d606102e016c0a004e02680bc04402000e805801c00c), (45,0x8403e01d), (51,0x18404201d), (57,0x7303540c205c02b014009a02f011008003a00c), (118,0xf407601d), (123,0xf405a01d), (125,0x1f407a01d), (126,0xfc076037), (128,0xfc07601f), (136,0x7e03d), (137,0x7e039), (138,0x7e031), (139,0x7e021), (140,0x10203f), (141,0x7a039), (142,0x7a031), (143,0x7a021), (144,0x10203d), (145,0x72031), (146,0x72021), (147,0x102039), (148,0x62021), (149,0x102031), (150,0x102021), (225,0x3a099201d60d503901b80d806802e014009a04a010007403400c), (272,0x2040fe071), (277,0x2040f2071), (279,0x2040e2061), (304,0xea06a82180b805a02b014009a02f011008003a00c), (309,0x28413e099), (310,0x28413e091), (312,0x28413a099), (315,0x284132091), (340,0x2c415e0ad), (341,0x2c415e0a9), (342,0x2c415e091), (343,0x3c41620af), (344,0x2c415a0a9), (345,0x2c415a091), (346,0x3c41620ad), (347,0x2c4152091), (348,0x3c41620a9), (349,0x3c4162091), (353,0x2e416e0b5), (354,0x2e416e0a9), (355,0x2e416e099), (356,0x3e41720b7), (357,0x2e416a0a9), (358,0x2e416a099), (359,0x3e41720b5), (360,0x2e4152099), (361,0x3e41720a9), (362,0x3e4172099), (365,0x2f41760b5), (366,0x2f41760ad), (368,0x3f417a0bb), (369,0x2f416a0ad), (370,0x2f416a09d), (371,0x3f417a0b5), (373,0x3f417a0ad), (374,0x3f417a09d), (375,0x17a0a1), (376,0x1620a1), (377,0x17a0b1), (378,0x74033c17c0bd05180b805001e), (379,0x2fc16e0af), (380,0x4041fa0f9), (381,0x1d80b905682a814802c), (382,0x354146034), (383,0x1e80bf05a82c8148034), (384,0x23803b0100074034005), (385,0x10005e01f00f0070030010007c03400e), (386,0xee07582f815e0a9051024811c02e), (387,0x16e0af05502a411c02e), (388,0x3b81ce0be05782a411c02e), (389,0x1b40d605f80d805c005), (390,0x19a0b104e826812801c), (391,0x38419e0be04f825811c01e), (392,0x38419e09f04d025811c01e), (393,0xe106f03701ac0d40680320140098), (394,0x3fc1c80e106e035019e0a0), (395,0x5f81fc0e003981b80bc005), (396,0x5f80fe07603701840bc01f), (397,0x1dc0cf05f02bc154091), (398,0x1dc0be057829812208e), (399,0xff07883941600af), (400,0xd0056827412208e), (404,0x568274126091), (411,0x1ca0bc05d80c4022005), (412,0x4401e00a80480080022005), (420,0x38e0a10278078020005), (425,0xe10508078020005), (444,0x2020ff06e83681a80cc), (445,0xbf05180e805c005), (450,0x46016c0a304c008002c005), (453,0x9702b80dc06b01f00bc05a00e), (454,0x2b810006e01f00f006e03001780a8052020), (459,0x1b00c205c02d814009e04d010007403400c), (460,0x13401d80dc06a005), (469,0x1fe0fa07b03b81bc07e), (470,0x3fc1f40ee073837816e07e), (471,0xbc05001f00c005a01f00d004401c00b), (472,0x5c00f207103701b00ce030), (473,0x3300d805c027813409402d010004401c00c), (474,0x3c010007d03d01c40dc06b02e014006001d), (475,0x8e02700b803b010007c03a00c), (476,0x1fa0f107703ac1d00b0), (477,0x5f81fc07f03b01b80bc03d), (478,0xa001fc0e203e01e00e0052020), (491,0x27813808102f017004001f00e806801c00c), (496,0x57824c12201e), (509,0x162093), (516,0x2e01680a8050024c120039), (517,0xcf05c827c12601e), (521,0x19e0af050027c12601e), (522,0x9402a00d003701800a404c024), (524,0xfc04001f40e807103701a00b802d), (526,0x4400a0030016807402200e), (527,0xb803c010007f03881b009e011), (529,0x8f02780fe04f00f806802200e), (530,0x1fa0fa07583841b60ad), (540,0x1e40ee07202f815e0a9051024811c02e), (545,0x5c00fe07d038813c05a011), (546,0x3b583f81f0081), (547,0x4700b803c00e805002200c), (548,0x2000e106f036019e091), (550,0x2000e106f037019e091), (551,0x220050016807402200e), (554,0x554088014009e0300168074022004), (556,0x4400a004f014807c022008), (558,0x4400a0029010006402200e), (560,0x23805c0168074028011), (562,0x4400a00300168074022007), (564,0x97044015c090037014006002f014804401c007), (567,0x3300d605c027813409402d010004401c00c), (569,0x37819e0af050027c13401e), (570,0x32402e816c03f), (571,0x7903841ba0d906a033c17c0a004f824811c01e), (572,0x10003e01e00c005202000c804401c00c), (574,0x13c05e02e00f807602000f807401c00c), (575,0x3f810007f03c81b80bc03e01e00dc060020), (576,0xbf05c00fe07103501900b405602a013c07c0300138088024011), (577,0x5f81fc07f03d01d80dc05e), (578,0x3f810007f03d01b80bc03e01e00e0060020), (579,0x2000fe07e03c814007f03e818009e03e01800b403a011), (580,0x3781760a004f826812c01e), (582,0x1fc0fc07902800fc07d030815009e0300168074022004), (583,0x2000fe07e03c814004f01800b403a011), (585,0x11107e01f80fa07103201700a004f01800b403a011), (586,0x8003f41e20d0067833415e070), (587,0x8003c81c20cf05f028013e09204701c00c001e), (588,0x1a702000f107703901a80d006601c0098028), (591,0x10007903981c00d006782f813c092038018005c01e), (594,0x11c02a80b403a011), (600,0xfe06f033c1460a004d01f805c01e), (601,0x23807b02d80b403a011), (602,0x6402a013009003900a802400c004), (603,0x4780fe04f00f806802200e), (604,0x38019e0a0049818005c01e), (605,0x4b80fe06e01800bc05400e), (606,0x2fc0fe03f81cc0dc05e), (608,0x1888b4e0e006f028013408e03000b804401e), (615,0x8003b81a00c904981e00e6070), (620,0x4b80fe06e01800bc04c00e), (621,0x4001fc0e506803380e006e), (627,0x9701fc09e03001780b401c00b), (651,0xf106f033c15e0a004f823805c01e), (652,0xb801fc0e206e028013406002d), (661,0x10007f03c81a00a003f81900c004f01800b403a011), (662,0x155025c11e037017806002f010007c01c004), (663,0xb801fc0e2050027813406002d), (664,0x4001ca07f03981c00de04f), (666,0x1d081e20d5063827c11c066032015805c013), (669,0x1e40f1072035819c0c8057827c11c02e), (670,0xb803c00fe0710338140092030), (672,0x55409701fc0ce03001780b401c004), (678,0x3a0155038c12e072813c06002f016807c01c004), (679,0x2000fe07902800c004f01800b403a011), (680,0x2000fd07883b81c80d4068031c15e070), (681,0xbf45a707702f815e0aa04700b8050022), (682,0x2000fe07902800fe04f01800b403a011), (683,0x6482aa04781fa0db057817804001f00e805801c004), (684,0x55409701b809e03b01800bc05a004), (687,0x1bc0d706782ec1440a004f826812401e), (689,0x32403f41f409f04d00bc05a02b), (700,0x3601920a90500264128018), (701,0x62006d833c1440a004d00b804401e), (704,0x9704b00e406402f01680ac054027813407c03001780b404401d009004401c004), (713,0x6222e803f81e40d406782bc14009a03f00b804401e), (714,0x192023c0fd06d82480bc05701f008804001f00e804801c004), (715,0x1840bc05502800b403a011), (716,0x3c81e20d406782bc14009f049023805c01e), (717,0x29c12e03901b80c805e028013c09403e01800bc05a0220090038014004), (718,0x2000fd07c83b01b80b5), (719,0x10007f03c814004f01800b403a011), (721,0x6ed08003f01e40d4068033c16008103f81c80e0064), (722,0x7160720350142064030015004401e), (723,0x4001fc0f206a01fc0e406402f013c06002d00e804401c004), (724,0xa10300078030013), (725,0xaaa0f2072035019e0be051028413c08e030015005c02200f0048022009), (726,0x5f02c01460a1047018005c01e), (727,0xfe071028013c09a03c01800b405400c), (730,0xe505081800aa01e), (731,0xe5050818003c013), (733,0x70206a02840c005a02b015004401e), (736,0x8003f81e40d403f81c80c804f01800b403a011), (737,0x8f01fc0b604f00f807402200e), (739,0x23c07f03901580a804f011007c03a012008803800c004), (740,0x23805b0168074028011), (741,0x2e007f038819409e030), (743,0x4001fc0f206a01fc0e404f01800b403a011), (744,0x1aa0ce02700b0038010), (745,0x3c010007103701b00b8050026812806000c)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6e500a7c090c029f02ad00a7c0a04029f053900a7c1584029f058700a7c160c0545013982b4804e60ace0139832c804e60dee01398265804e60fc601398266804e60ad601398255804e60e7601398245804e60dc601398202804e6080e013982ad804e60f9a013982b6804e60aba0139827b804e609f20139809c8053e0aee014f82c38053e0afe014f82c18053e064a014f839c8053e0d3e014f83738053e0286014f80a7805ce032a017380cb805ce033201738254805ce095a0173823d805ce055e04e280a7c1b8c029f040500a7c0f9c029f075700a7c05e4029f002500a7c1274029f041b00a7c082c029f0243018e404e60aba0139827b804e60ad2013982b3804e60cb20139837b804e60996013983f1804e6099a01398392804e60ab601398279804e60dea0139838d804e60dd2013982b5804e609560139839d804e6091601398371804e6080a01398203804e60f9a013982b9804e609f2013982be804e60ac20139839a804e60a72013982a2804e60a9201398291804e60a4a01398372804e6028a0139801e804e60386013981fa804e600aa01398443804e608f601398154804e6050601398151804e6054e013981bb804e605820139813c804e60bca01ea802ac04d400ab0591002ac163c0539000d81f68003609e6000d82ad800360de6000d8263800360e32000d8388800360e16000d82b3800360016000d83e6800360e5e000d8380800360dc6000d820280036080e000d82b6800360ad6000d82b4800360aba000d827b8003609f2000d81f380036001a0055802a804e6078a01398285804e609fe01398003804e60002013980b9804e60a1a01398287804e60272014f82d98053e026e014f80b68053e0b7a014f83d18053e0e8e014f83a18053e07e6014f80d88053e0dfe014f82be8053e0e5a014f82bf8053e0b06014f82c28053e0e0a014f83838053e0e1a014f81598053e0e2a014f83748053e0e36014f82648053e0996014f83f18053e099a014f83928053e0e7a014f80398053e118e014f80c78053e0406014f80a780746078e01d1800d80746102e01d181368074604a201d181a38074609c601d1846a8074601f601d180f0807c20273056b009cc14340273073b009cc143c027306e3009cc101402730407009cc159c0273055b009cc1f3402730659009cc15b402730569009cc1574027304f3009cc13dc027304f9009cc0f9c027306f5009cc106c027306f7009cc11ec0273071b009cc0acc027304cb009cc1ba4027307e3009cc1c54027304cd009cc1c3402730725009cc1c140273073d009cc1cb4027306ff009cc1d0c027306e5009cc16f402730539009cc04e403a3056100e8c1f7403a3057f00e8c160c03a3058500e8c01cc03a303a500e8c16fc03a301d102ecc080c0bb303a702ecc138c0bb304a902ecc02d40bb301a700de4138e07f204e381248138e06d6038281d3c12b4074f00fb01d3c078403e103a5837180e96080e03a582b380e960ab603a5829c80e960ac203a582c280e960b0603a5820d80e9607da03a581f580e9602e203a580b780e96089603a5825780e9604da03a5812080e96035603a5812880e96074a03a780c980d1a02e7005500b9c000402e7000700b9c13fc02e7050b00b9c0f1402e7000d00b9c002c02e706e300b9c101402e7040700b9c159c02e7055b00b9c1f3402e7065900b9c15b402e7056b00b9c15a402e7055d00b9c13cc02e704f700b9c13e402e703e700b9c1c8402e7071f00b9c132c02e704cd00b9c132402e706f700b9c1c9402e7071b00b9c16cc02e7013700b9c1ba402e705bd00b9c1c5402e7070d00b9c1c1402e706ed00b9c1cb402e706ff00b9c239402e7074300b9c0acc02e7051100b9c1cec02e7073d00b9c1cd402e707dd00b9c15fc02e7058300b9c161402e7032500b9c06c402e7069f00b9c01cc02e703a700b9c05cc09c705bf0271c063c029d017382b3805ce0ab6017383e6805ce0e5a0173837f805ce11ca017381f6805ce02ea017380b98138e11da04e384058138e086a04e3815f8138e048204e380c98138e068e025081d3c1574074f04f701d3c1334074f072501d3c15ac074f04f901d3c1b8c074f040501d3c101c074f013701d3c16f4074f056d01d3c159c074f055b01d3c1f34074f072d01d3c1bfc074f074301d3c1444074f073d01d3c16cc074f073b01d3c1cd4074f057f01d3c1614074f007301d3c13a4074f04e501d3c2394074f02b301d3c0fb4074f03cf01d3c0f9c074f03c701d3c175c074f001b01d3c202c074f026d01d3c0944074f034701d3c16fc074f018501d3c011c074f00fb01d3c2354074f036b0469401ce0ae6007382b7801ce0806007380b1801ce071e06fc802ac003400ab000b002ac1b8c00ab0405002ac101c00ab0567002ac156c00ab07cd002ac196400ab056d002ac15a400ab04f3002ac13e400ab0073002ac15dc00ab057f002ac160c00ab0325002ac098400ab050f002ac0154074f04cd01d3c1f8c074f04cb01d3c1324074f06f701d3c1c6c074f013701d3c1ba4074f06e701d3c1c54074f074301d3c1c34074f06ff01d3c1c140e59005582b5801560a1a0055839d801560a1e00558279801560ab60055837980156098e0055838c801560e2200558385801560ace005583e6801560e5e00558380801560dc60055820280156080e005582b6801560ad2005582ae8015609ee0055827c8015607ce00558392801560e72005580a1801560aca0055802a80e9e026e03a780b680e9e0dce03a783a380e9e0e8603a7837f80e9e0e5a03a7845580e9e07ea03a780ca80e9e032e03a780be80e9e11aa03a7815d80e9e04920382802ac143c00ab0567002ac156c00ab07cd002ac15b400ab069f002ac1b8c00ab0405002ac13cc00ab04f9002ac1bd400ab041b002ac1c6c00ab06e9002ac1c5400ab070d002ac1c1400ab072d002ac1bfc00ab0743002ac1b9c00ab04df002ac137400ab005501d3c0fd4074f019501d3c065c074f04a901d3c12b4074f02bb01d3c09240705) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x17382a4805ce0a8a017382ae805ce09ee0173838e805ce0dd601738006805ce0272017382d9805ce0e66017383e6805ce0ad6017382be805ce07da017382b9805ce0ada017382b4805ce0ae201738279805ce09f201738390805ce0e3e0173803c805ce099601738266805ce0dfe01738264805ce0e6a0173838d805ce0e7601738374805ce0a2201738248805ce0e2a017383a1805ce0e1a0173800e805ce02e6034781fa80d1e00aa034780e880d1e0dda034780cf80d1e11aa02a781cf80a9e04f603a280e8c0aa403a3028301534063e0172089880b9c1b8c02e7040500b9c101c02e7013700b9c13e402e7056d00b9c15ac02e705b300b9c13dc02e7055d00b9c133402e7073500b9c1cec02e7051100b9c1d0c02e705bd00b9c050402e7072700b9c159c02e7055b00b9c158402e7054900b9c150c02e7054500b9c14e402e707cd00b9c15f402e703cf00b9c0f9c02e7075d00b9c1d5c02e7076500b9c1d8402e7075f00b9c22dc02e7014f00b9c1bb402e706a500b9c002402e708e500b9c0ab402e7025300b9c0c7402e7037701a34053e06d208b4809cc002c027306e3009cc101c02730567009cc156c027307cd009cc19640273056d009cc15a4027304f3009cc13e4027306f5009cc10bc027306f7009cc122c0273071b009cc132c027306e9009cc1c8402730715009cc1c3402730705009cc1cb4027306ff009cc1d0c0273013900a7c000c029f000700a7c0004029f041b00a7c11ec029f) (ReplayFast.packedGroup 0 0x1738005805ce0dc601738203805ce0ace017382ad805ce0ac2))))
def a12 : List (Nat × Nat) := [(6,0x1aa06102e01580a004d017808804001d), (42,0x7d83b01d60d5057829811c02e), (57,0xed60f60740354102061), (156,0x1aa05c02b014009c04d017008804001d), (167,0x1dacdde16007e83ac1aa0ad02e014009e020), (185,0x7303540c205c02d01580a004d011008003a00c), (199,0xe860eb06a81cc0da04f02680b403a011), (232,0x3ac17c0af056829811c02e), (339,0x1fa0fa07a03b01b807c), (466,0x6a83381980b0046022c0c205f02d814009c010), (467,0x5f01f80d506702000d806b02e016c09c01d), (625,0x1fa0f107703a01600ad)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3f9004fc06b4037900358005800d60dc600358202800d6080e0035801a8027e0aee009f819280982006b0567001ac156c006b000b001ac1f34006b04f3001ac15a4006b0721001ac132c006b04c9001ac1c6c006b06e9001ac1c54006b070d001ac1c14006b072d001ac1bfc006b055d001ac13dc006b071f001ac1334006b0725001ac0034006b06f9001ac1b8c006b0405001ac101c006b0053001ac04dc006b05b3001ac15ac006b04f9001ac15f4006b0561001ac05d4006b0735001ac092c006b0539001ac1514006b0543001ac151c006b0727001ac1cec006b0141001ac027c006b03f5001ac225c006b0089001ac1bb4006b08b9001ac2354006b01eb001ac09d4006b003500a1c05cc028708e500a1c07b40287034102f0400d60a660035829b800d6079e00358025800d603ea00358022800d603e6003581e6800d6006a014380a98050e1016014382618050e03de014381a6809920113056b0044c1cec011303cf0044c0f6c0113018f0044c0674011308e50044c05f4011302bb00444027e07ce009f83ae8027e0eca009f83b08027e0ebe009f845b8027e1162009f80a781bb200a7000d0029c002c00a706e30029c101400a704070029c159c00a7055b0029c1f3400a706590029c15b400a7056b0029c15a400a7055d0029c13cc00a704f70029c13e400a703e70029c1bd400a704ab0029c10bc00a706f70029c129c00a7071b0029c1cec00a704cb0029c1ba400a707210029c1f8c00a707150029c133400a7070d0029c1c1400a7072d0029c1bfc00a707430029c027c00a705770029c15fc00a705830029c0c9400a707390029c1a7c00a706e70029c050c00a704df0029c137400a700770029c159400a7041b0029c014c028b019500a2c065c028b019900a2c12a4028b04ad00a2c11ec028b02b502714014e0786005380a18014e07ce005383ae8014e0eca005383aa8014e02f2005384598014e093a0053823d8014e050a0053811e8014e028a0053811c8014e0482005382258014e02160053801c8014a028b03cf00a2c0f34028b025d00a2c0114028b044b00a2c044400a5009f82558027e0ad6009f82ae8027e09ee009f82b48027e0ace009f832c8027e0dee009f82658027e0fc6009f82668027e0e4a009f839e8027e0ab6009f82798027e0dea009f838d8027e0dd2009f839d8027e0dc6009f82028027e080e009f83e68027e079e009f827c8027e0afa009f82b08027e0e6a009f829c8027e0a8a009f82a18027e0a46009f82928027e0a52009f83728027e028a009f801e8027e0386009f81fa8027e112e009f80228027e0096009f80538027e013e039f823d80e7e0942039f80f580e7e056a039f80b980e7e0836039f80f680e7e0682024e80b9c198410e5009f82ae8027e09ee009f82b48027e0ace009f832c8027e0dee009f82658027e0fc6009f82668027e0e4a009f82558027e07ba009f80578027e033e009f84438027e00fe009f804f805ce095a017381c8805ce021a04ae8006c13cc001b055b0006c1bcc001b04c70006c1c64001b07110006c1c2c001b05670006c002c001b07cd0006c1cbc001b07010006c1b8c001b04050006c101c001b056d0006c15a4001b04f90006c003402e7013900b9c16cc02e7013700b9c05cc073f000301cfc001c073f000101cfc16f4073f024b01cfc161c073f058301cfc0c94073f069f01cfc0d1c073f071501cfc1ba4073f071b01cfc1324073f04cb01cfc1c84073f050f01cfc1d0c073f074701cfc1bfc073f072d01cfc1c14073f070701cfc1c4c073f02a901cfc0a04073f0243015140d1e0e1a0347838780d1e0e0a0347837680d1e0e5a0347815480d1e05020347837f80d1e05460347812182392049704f90125c16f40497056b0125c1574049704f70125c15f4049703f30125c05d40497050d0125c143c0f45017582b6805d60ad6017582b4805d60ace017582ae805d609ee0175838f805d600f201758266805d60dfe0175839a805d60e860175828881cea02e7000b00b9c1b8c02e7040500b9c101c02e7000d00b9c04e402e7013700b9c16cc02e7056700b9c156c02e707cd00b9c13cc02e706f300b9c131c02e7071900b9c1c4402e7056d00b9c15ac02e7056900b9c157402e704f700b9c13e402e703e700b9c05cc02eb057f00bac160c02eb058500bac0c9402eb069f00bac1b9c02eb03c300bac05d40497050d0125c143c0497013d0125c1e8c049707430125c1bfc0497072d0125c1c140497070d0125c1c4c049707150125c1ba40497071b0125c1324049704cb0125c1f8c049704cd0125c1c940497073d0125c01cc049708c70125c1d7c049701950125c065c049701990125c05f4049708d50125c1c1c049702af0271405d609f201758005805d60dc601758202805d6080e01758006805d602720175809b805d602e601758192805d60dce017582b3805d60ab6017583e6805d60ada0175834f805d60b0a017582bf805d60b66017582b5805d60ad2017582ae805d609e60175827b805d607ce01758390805d60e3e01758265805d6099a01758264805d60e4a0175838d805d60dd20175838a805d60e1a01758387805d60e0a01758396805d60dfe017583a1805d60a2201758449805d60e760175839e805d6030a017583ee805d600e60175809f805d60b7e017583ae805d602ea024b80ca8092e1016024b80be8092e0496053480b9c002c02e706e300b9c101402e7040700b9c003402e7013900b9c04dc02e705b300b9c159c02e7055b00b9c1f3402e703cf00b9c157402e704f700b9c1c7402e706eb00b9c15ac02e7056900b9c13cc02e704f900b9c15f402e7056100b9c1ccc02e703f300b9c151402e7054900b9c05cc068f050d01a3c143c068f016d01a3c1cec068f073d01a3c1e7c068f07a301a3c1cd4068f003d01a3c1334068f039701a3c1f8c068f03f501a3c132c068f04c901a3c1c6c068f06e901a3c1c54068f089701a3c1c3c068f004501a3c0154068f018501a3c221c068f01a901a3c216c0341) (ReplayFast.packedGroup 4 0xa2c1574028b04f700a2c15a4028b056700a2c156c028b04f300a2c1c14028b070d00a2c1c54028b06e900a2c1c6c028b04c900a2c132c028b07e300a2c1334028b072500a2c04f4028b050f00a2c1434028b06f300a2c131c028b071900a2c1c44028b056d00a2c0f9c028b076300a2c1d5c028b076500a2c05e4028b08b300a2c1c5c028b070700a2c0b74028b028500a2c027c028b074700a2c0acc028b023d00a2c0a54028b014300a2c09d4028b034102fb4050e0aba0143846180dc2013f00130439402160ad60085801a802160a1a0085839d8021600a60085809e802160a1e00858005802160dc60085820280216080e0085809b802160b6600858006802160ace008582ad802160f9a008581e7802160aba0085827b802160e3a00858375802160ada008582b48021609e60085827c802160afa008582b0802160e660085839a8021604960085829c802160a8a008582a1802160e7a00858266802160df60085800b80216007a008583f180216099600858264802160e3600858374802160e2a00858386802160e0a00858396802160dfe008583a180216013e008581fa80216112e0085846480216008a008584058021600960085810780216030a008583a98021603de008580b98021600fe008580428050e11ca014383768050e1182014381598050e03d6014381a08093a013f03cf004fc0f9c013f075d004fc1d8c013f0045004fc0484013f011d004fc031c013f))
def a13 : List (Nat × Nat) := [(6,0xd503081700ac050026808804001d), (26,0x3540b805a02b014009a02f011008003a00c), (41,0x3540b8056028013809a02f011008003a00c), (66,0x3981aa05c02b014009a02f011008003a00c), (68,0x1d0ce825f82bf03ac1aa08e04502200da04f02680b403a00c), (79,0x4400a004f017808002200c), (161,0x7410b803c01da0ea06a8330176072036014009e02f), (162,0x2e89600aaa0ee07503a01c20d504581b00d605c02d814009e04d017808003a00c), (185,0x2aa04400a002f0100044018004), (293,0xe606a82880cc0560268088014006), (419,0xc400ee06a829814408b01700b0044010)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1ed00bac0acc02eb06e900bac1f8c02eb014100bac1c5402eb04cd00bac12a402eb070d00bac1f7402eb00b500bac069c02eb070500bac1cb402eb06ff00bac1d0c02eb05bd00bac138402eb04dd00bac063c02eb017500cbc12b4032f01e100cbc05240769017582b9805d60ad2017582b8805d607fe01758134805d605d6017582ee805d60742017581f5805d607fa017480c7c0f34031f003f00c7c00e4031f049d00c7c112c031f028500c7c090404710175805a805d60ed2017583b8805d60d620175808c806f2028b04f300a2c156c028b06f300a2c131c028b071900a2c1c44028b070b00a2c159c028b07cd00a2c1cbc028b070100a2c1b8c028b040700a2c15b4028b056b00a2c1574028b04f700a2c13e4028b057d00a2c1584028b03f300a2c14e4028b03bf00a2c1514028b054300a2c1e8c028b06e500a2c16cc028b074700a2c129c028b047b00a2c07b4028b02b3012a40226006a0089800080226000e0089827f8022600060089828580226001a00898005802260dc60089820280226080e008982b3802260ab6008983e680226079e0089832c802260ada008982b5802260ad2008982ae8022609e60089827b8022609f200898390802260e3e0089826580226099a0089837c8022609920089837b802260e4a0089838d802260b660089809b802260dd2008982de8022604960089838a802260aee008982c3802260afe008982c180226064a00898386802260d3e00898382802260dda008981a3802260e5a0089837f802260e86008984728022609ca00898274802260a22008980f68022605660089839d802260fba008980d88022601120145846a8051601f60145802380516038e014580a08051602fa0145805a80516029201bc80a0c09d40283034102fb402260362008982b5802260a220089839e8022609d20089827280226079e008982b9802260ae2008981ff8022604d2008981758022609c6008982ee802260742008980be8022607d6008981fe80226016a0089802980226008e008980888022602420089807680226037a00898216802260432008981c9802260412072a8029c06c400a705110029c071c00a7077b0029c230c00a700870216400d609e6003582ad800d60de600358263800d60e3200358388800d60e16003582b3800d60016003583e6800d60e5e00358380800d60dc600358202800d6080e003582b6800d60ad2003582ae800d609ee0035827c800d6006a0053809c8014e0b660053809b8014e00a600898286802260a1e0089809e802260112014182c3805060afe014182c180506064a0141834f805060dce014181e1805060e86014183d1805060dfe01418396805060e0a01418386805060e260141838a805060dd20141838d80506099201418265805060fc601418266805060e4a014180a080516032a014580cb805160332014580be8051611aa0145838380516055e04e280a0c143c028304f300a0c156c028306f300a0c131c0283056d00a0c0f9c0283075700a0c05e40283071700a0c082c0283028b00a0c0a74028302a500a0c0f1c0283024300a0c0f7c028305b903a3402260ad600898029802260a1a0089839d80226006a0089809c80226027a00898005802260dc60089820280226080e0089809b802260b6600898006802260ace008982ad802260f9a008981e7802260aba0089827b802260e3a00898375802260ad2008982798022607ce008982be802260ac200898399802260e6a00898125802260a8a008982a4802260e7a00898266802260df60089801e802260fc6008982658022609920089838d802260dd20089838a802260e1a0089838780226010a00898022802260eba008981fa8022600aa00898443802260dda0089815480226050600898250802260546008981bb807aa010b07150042c1c34010b00fb0042c03dc010b08970042c2354010b036903764014e0016005383718014e080a005382038014e006a0053809c8014e026e005382d98014e0ace005382ad8014e0f9a005382b68014e0ad6005382b48014e0aba005382798014e09ee0053827c8014e07ce005383908014e0e3e005382658014e099a005382648014e0e4a0053838d8014e0dd20053838a8014e0e1a005383878014e0e0a005383968014e0dfe00538029802160afe008582c180216064a00858373802160e86008582888021611260085839d802160fba0085809f802160eba008580ca80216032e008580cc8021602fa0085846a802160dda008581578138a00a705670029c156c00a7000b0029c1f3400a704f30029c15a400a707210029c132c00a704c90029c1c6c00a706e90029c1c5400a7070d0029c1c1400a7072d0029c1bfc00a700350029c1c3c00a7055d0029c13dc00a7071f0029c133400a707250029c003400a706f90029c1b8c00a704050029c101c00a701390029c04dc00a705b30029c15ac00a7057d0029c158400a707350029c092c00a705390029c151400a705430029c152400a707270029c1cec00a701410029c014c010b03f50042c0224010b06ed0042c0aa4010b02830042c1284010b02a30042c0ddc03d5005381e78014e07ce005383ae8014e0eae005383b28014e0ec2005383af8014e116e005380a78014e0dda005383528014e0012005384728014e03da0053815680952006b000d001ac13cc006b055b001ac1bcc006b04c7001ac1c64006b0711001ac1c2c006b0567001ac002c006b07cd001ac1cbc006b0701001ac1b8c006b0405001ac101c006b056d001ac15ac006b0569001ac1574006b04f7001ac13e4006b0053001ac16cc006b0137001ac00d4010b050d0042c143c010b073b0042c0214028b057700a2c15fc028b058300a2c0c94028b069f00a2c1b9c028b03c300a2c1d0c028b07a300a2c1bfc028b072d00a2c1c14028b070d00a2c1c54028b06e900a2c1c6c028b04c900a2c132c028b07e300a2c1eec028b04cd00a2c1c94028b014500bac065402eb019700bac066402eb017d00bac235402eb070700bac0ad409c5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x182858000600060001827f80006000e0001800080226011201398286804e60a1e0139839d804e6028a013982bb804e607de013982c3804e60afe013982c1804e6064a013982b2804e60d3e0139809c805d6026e017582de805d60f46017583a1805d60e8e0175837f805d60e5a01758382805d60e0e01758386805d605660175838a805d60dd20175838d805d6099201758265805d60fc6017583dd805d6099a017580f6805d6028201758392805d602ea018f80438063e0e26018f81408063e048602a28043c05f4010f01a50043c02d4010f008700c7c2354031f01e100c7c05240769008782b98021e0ae2008781ff8021e04d2008781758021e0bba008781d08021e07d6008781fe8021a02eb050f00bac1c6402eb071100bac1c2c02eb03cd00bac00fc02eb003900bac1c5c02eb081700bac0a1402eb0241011c4021e02fa008780d28021e0a1a008782b48021e0ee2008783c18021e11860087804381c5a02730567009cc156c0273000b009cc1f340273056d009cc1b8c02730405009cc101c0273000d009cc00d4027303c5009cc000c02730007009cc000402730089009cc14340273050f009cc051402730325009cc1a7c027304ff009cc0f9c02730569009cc15dc02730565009cc160c0273057f009cc0fbc0273056b009cc1cec0273050b009cc19640273055d009cc13cc027304f7009cc13e4027306f5009cc1bdc0273013900bac129c02eb041b00bac11ec02eb071b00bac132c02eb) (ReplayFast.packedGroup 2 0x609e6000182ad800060de600018263800060e3200018388800060e16000182b3800060016000183e6800060e5e00018380800060dc60001820280006080e000182b6800060ad6000182b4800060aba0001827b8000609f2000181f380006001a0001801a80006078a))))
def a14 : List (Nat × Nat) := [(0,0x6a81700ac050026808804001d), (41,0xe8211d07e83c01d40d503d01b00d6050027812805e013), (66,0x1dace82648075835407a01d), (67,0x3a09928c420f007503841aa0ad05001b00d606002e016c0a004f02500bc03a01a), (160,0x1e20ee0740384160091)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x18f001dc0d040077040d001dc02cc00770013001dc16e400770093001dc22cc007706ed001dc0ad409c5001782ad8005e09e6001782b38005e0ad2001780b38005e0e42001782658005e09920017838d8005e0dd20017838a8005e02d20017838f8005e0df2001780b58005e0aba0017827b8005e099a001783928005e11aa001781348005e0016001783718005e080a001782038005e0cb20017837b8005e026e001782d98005e0a0e0017827e8005e0a12001783e68005e0ae6001782b58005e0ae2001782be8005e0ac2001781258005e0e6a0017829c8005e0a8a001782a48005e0e4e001780428005e002e003b8387800ee006a003b82c5800ee0b1a003b82c4800ee0742003b817980a8a006b0573001ac15c4006b005501534005e0e2a001783868005e11aa001782b98005e0ae20017800b800d6006a003b82c5800ee06ca003b81b4800ee0742003b80be800ee0dda003b8170800ee016a003b803f800ee0de2003b801d81852006b0715001ac1c34006b089d001ac22bc006b06ed001ac1bc4006b00af001ac01fc006b003b030a4000600160001837180006080a00018203800060ace000182ad800060f9a000182ae8000609ee0001838e800060dd6000182b5800060002003581f4800d6006a00c780ac8031e02ae00c780aa8031e0b6600c7809b8031e031e00c782be8031e0ac200c783998031e049600c78063805d607e6017582a2805d60a92017580be805d609a6017580ba8065e0a1a0197839d8065e0e6a0197837d8065e04ea019782f08065e05e2019780f68065e007a041680c7c15b4031f055b00c7c15a4031f056700c7c13cc031f04f700c7c13e4031f057f00c7c160c031f032500c7c1b9c031f014700c7c1f8c031f071f00c7c132c031f050f00c7c1324031f074300c7c1c6c031f06ff00c7c1ba4031f072d00c7c1c54031f070d03824051e0aba014782668051e0df2014783928051e02fa0147813a8051e0bc20147817880df2018f000b0063c1b8c018f04050063c0004018f00350063c051c018f04070063c04dc018f05b30063c0554018f01570063c0564018f05050063c0fa4018f05670063c156c018f07cd0063c1574018f04f70063c1c74018f06eb0063c15ac018f05690063c13cc018f057d0063c1ccc018f024b0063c0fcc018f017d0063c134c018f01750063c1434018f073b0063c1cd4018f04cd0063c1bec018f07e30063c09d4018f04cb0063c1784018f04c90063c07b4018f01ef0063c1c6c018f040f0063c1ba4018f00c70464405d60ad2017582b3805d609ea0175827b805d60e3e017583d2805d60df201758210805d603da0175813a81782006b0001001ac140c006b03e9001ac002c006b06e3001ac1014006b0407001ac159c006b055b001ac1f34006b0659001ac15b4006b056b001ac15a4006b055d001ac13cc006b04f7001ac13e4006b03e7001ac1bd4006b04ab001ac10bc006b06f7001ac1c6c006b073b001ac132c006b06e9001ac1c84006b07e3001ac1c54006b04cd001ac1c34006b0705001ac1cb4006b06ff001ac1d0c006b003500bac15dc02eb058700bac15fc02eb058300bac161402eb032500bac1ce402eb069f00bac1b9c02eb04e100bac137402eb008100bac1c3c02eb013900bac05d4031f04a900c7c0df4031f014500c7c09e4031f02810152405d607d2017580ad805d602be01758253805d60836017580f6805d60bc201758121805d604f2031c80a2c0fe4028b05f700a2c0e04028b037301b7402060a06008182828020607d2008182b4802060ace008180408051608f6014580a2805d60952017580ad805d602be01758253805d60836017580f6805d60bfe017582f0805d6047a01758159805d607d6017580df805d604a20175812080d42028b02b500a2c17dc028b04e300a2c100c028b027500a2c064c028b04ad00a2c0e9c028b04a700a2c12bc028b01e100a2c086c028b010d00a2c05bc028b01af01044020607ba008180578020611660081804080516015a014580fd80516013a014580508051610a2014580d780516034e014581f28051602320145824e80516095e0145825480516074e014580c980516072603a8801ac156c006b04f3001ac1bd4006b071b001ac1ba4006b0715001ac1414006b03e9001ac1b8c006b0407001ac159c006b07cd001ac0f3c006b056b001ac1574006b03e7001ac15f4006b0561001ac14e4006b0545001ac150c006b0549001ac00d4028b070f00a2c04e4028b003d00a2c0224028b04a900a2c1a8c028b06a500a2c057c028b01d100a2c0b64049d01398156804e6055e0139820d804e602be04a88044c156c011304f30044c1bd40113071b0044c1ba4011307150044c1c3c011303e90044c00f4011304a90044c057c01130253020d400f607f2003d81bb800f6053e003d8151800f604f2003d82c680dfa006b0505001ac12ac006b056b001ac1574006b04f7001ac15a4006b0567001ac1964006b06f7001ac132c006b07e3001ac1334006b0725001ac1cf4006b055b001ac13cc006b06f5001ac1c6c006b06e9001ac1f34006b057d001ac0214006b03cf001ac13e4006b06e3001ac101c006b0561001ac14e4006b06e5001ac00f4006b0045001ac083c006b00a7001ac1014006b073b001ac1cd4006b0527001ac14a4006b0525001ac150c006b0545001ac140c006b000d001ac11ec006b00350044c0acc011302b50044c106c0113015f0254400d607d20035801a802260952008980ad8022602be00898253802260836008980f68093a006b04ab001ac15ac006b055d001ac13dc006b0569001ac159c006b0659001ac1bdc006b04cb001ac1f8c006b04cd001ac1c94006b073d001ac0fa4006b03f9001ac0d9c006b00350044c106c0113024f0044c0afc0113026d0044c07b40113037f0044c112c011304a70044c0dd4011301710106400d607f2003581f4800d609f2003580ae800d6016600358330800d6094e0035826c800d604ea00358257800d606ea037e8006c01fc10a5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x167001dc1c7c007704cd001dc002c007706e3001dc196400770721001dc132c007706f7001dc16cc007704f7001dc15740077056b001dc156c007707cd001dc13cc007704c9001dc1c6c007706e9001dc1c540077070d001dc1c140077072d001dc1bfc0077056d001dc13e400770405001dc101c00770137001dc005c00770325001dc1b9c00770743001dc14440077073b001dc1f7400770725001dc1cf400770577001dc05a4007706f9001dc05ac007708d5001dc09a400770507001dc13f400770501001dc142400770573001dc15c4007701b1001dc00ec00a7017d0029c02d400a7007f0029c1bb400a702eb0029c0e8400a703fd0029c014c0127069b0049c0444012701210049c03b4012701bd0049c10b4012701c50049c0864012703930049c027c0127072b0049c2394012702090049c07b4012703eb02ee401fe01ee007f8459801fe012a069a801dc159c00770569001dc000400770167001dc1c7c007704cd001dc002c007706e3001dc196400770721001dc132c007706f7001dc16cc007704f7001dc15740077056b001dc156c007707cd001dc13cc007704c9001dc1c6c007706e9001dc1c540077070d001dc1c140077072d001dc1bfc0077056d001dc13e400770405001dc101c00770137001dc005c00770325001dc1b9c00770743001dc14440077073b001dc1f7400770583001dc15fc0077016b001dc1c94007708d5001dc05a4007706f9001dc140400770509001dc0fe40077) (ReplayFast.packedGroup 0 0x1dc159c00770569001dc00040077))))
def a15 : List (Nat × Nat) := [(0,0x3540b8056026808804001d), (6,0x6c02e00bc05a02000e806801800b), (11,0x3981aa05d02b013404401d), (26,0xfd07603ac1aa0af05302380f802e), (29,0x3540ac04d017808804001d), (30,0x7883ac1a00b0057829811c02e), (63,0x35813405e02d010007402600c), (64,0x7b03b81d00d5067022c0d605c02d814409c04d017809803a00e), (68,0x75835419c0b00530238118088028813809a02e), (156,0x35419c0b1057814409c04d), (162,0x1e20ee07503a01c80d006602c015806c), (163,0x37783b81d00d506801c00c8060)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4530005c001c001700af0005c1a3c0017008f0005c02540017019f0005c221c001708bd0005c11b400170395022f4000609e6000182ad800060de600018263800060e3200018388800060e16000182b6800060ace0001827c80006001600018371800060f9a0001820380006080a00018397800060e02000180008010607a6004180328010600c60041802d801060096004182d980106026e00418029801060b0e004182c180106064a0041834f801060dce00418049801060082008780438031e0e8600c7840b8031e0dfe00c781208031e0e5a00c783828031e0e2600c7816f80c72010f04270043c10ac010f02410043c0b7c063900418279801060ace004182ad801060016004183e6801060002004180338010609f20041837180106080a004182038010600960041809b8010607a600418031801060b660041802980106064a00418373801060102004182c1801060afe0041837980106098e0041838c801060e2200418385801060e5e004183808010600ca00418049801060076004182bb8010600b60041809480106025a0041808b801060ae6004182b6801060ad6004182b4801060ae2004182ae8010609ee004181f3801060082008782808021e02d6008782838021e02ce008783908021e0e3e008782658021e099a008782648021e0e4a0087838d8021e02fa0087846a8021e0dd2008780d68021e04d20087838a8021e037a008782ee8021e0e1a0087810c8021e07d6008783828021e0e5a008784058021e0dfe008781a68021e0e860087821a8021e0a22008781048021e0e76008781fe8021e0fba008781538021e018e05f88020c13cc008305670020c156c0083000b0020c1f34008300010020c019c008304f90020c1b8c008304050020c101c0083004b0020c04dc008303d30020c018c008305b30020c014c008303250020c1b9c008300810020c160c0083057f0020c1bcc008304c70020c1c64008307110020c1c2c0083072f0020c1c04008300650020c024c0083003b0020c15b40083069f0020c0f0c008305770020c04a40083012d0020c15a40083055d0020c13dc0083013f0020c1d0c008306ff0020c1cb4008307050020c1c34008307150020c1ba40083071b0020c1324008304cb0020c1c84008307e30020c14340083013d0020c1334008307a30020c1c94008301b10020c05f4008301570020c0654008305d30020c001c008300410043c021c0e0d013f8279804fe0ace013f82ad804fe0016013f83e6804fe0002013f8033804fe09f2013f8371804fe080a013f8203804fe0096013f809b804fe07a6013f8031804fe0b66013f8029804fe064a013f8373804fe0102013f82c1804fe0afe013f8379804fe098e013f838c804fe0e22013f8385804fe0e5e013f8380804fe00ca013f8049804fe0076013f802d804fe0252013f8096804fe022e013f82b5804fe0ad2013f82ae804fe09ee013f8287804fe0a22013f8213804fe0866013f838f804fe0e76013f80ab804fe035a013f8266804fe0fba013f8392804fe027e016980ca805a60e7a016980de805a60ba60169810c805a6000e01698214805a6018e01698134805a6037e0169846a805a60e56016980ee80ed2018f05110063c15ac018f073d0063c15cc018f05710063c1774018f03eb0063c0d34018f072b0063c0824018f03fd0063c079c018f01dd0063c10b4018f08d50063c0b740741009382b68024e081a07468040c15b40103055b0040c15a4010305670040c1be4010304310040c1f8c010307430040c132c010306ff0040c13240103072d0040c1c6c010307050040c1ba40103071503864014e0dc6005382038014e0ace005382ad8014e0f9a005382b58014e0ad2005382ae8014e09e60053827b8014e0ac20053800b8014e0e960053821f8014e0e5a0053839d8014e0e0a0053839a8014e0e1a005382668014e0e2a005383f18014e0dd2005382658014e0992071a8025c0004009700670025c016c009700630025c0194009701290025c04b4009701170025c0f4c0097000b0025c1b8c009704050025c101c009705670025c156c009707cd0025c19640097056d0025c15ac009705690025c1574009704f30025c13dc009704f90025c1bd4009704ab0025c10bc009706f70025c129c0097041b0025c10ec0097044b0025c1c6c0097073b0025c132c009706e90025c1c84009707e30025c1c54009704cd0025c1c34009707050025c1cb4009706ff0025c1d0c009700170025c15840097069f0025c217c009706e70025c161c0097057f0025c160c009705850025c0904009707dd0025c1384009704dd0025c00ec0097004b0029c122c00a702df018e4012e0952004b80ca8012e02ce004b80408012e034e004b80de8012e039a06b0801dc0aec0281001782ba8005e0ade001782a18005e0a8e02568000c002c000306e30000c1014000304070000c159c0003055b0000c1f34000306590000c15b40003056b0000c15a40003055d0000c13cc000304f70000c13e4000303e70000c0004002f0509000bc1404002f0169000bc13f4002f016b000bc141c002f0167000bc1c84002f071f000bc132c002f04cd000bc1be4002f04c9000bc1bdc002f0725000bc1c6c002f05b3000bc04dc002f08d5000bc1ba4002f0269000bc1c54002f070d000bc1c14002f072d000bc1bfc002f0017001dc15dc00770587001dc15fc00770583001dc0c940077069f001dc1b9c00770743001dc14440077073b001dc1f740077003b0025c1c3c0097004b0029c05f400a701a50029c014c012703db0049c0aa4012702810049c0d1c012702a50049c0f24012702d90049c0d140bc1005382b98014e0ae2005382ae8014e0852005382fc8014e01ee005381538014e073a0053834d8014e07fa0053809a8014e05e6005383bd8014e07b202a48025c15ac0097055b0025c159c0097055d0025c0abc009701410025c138c0097040d0025c10a4009700b90025c03dc0097069b0025c012c00a7044f0029c190400a703c70029c14ec1015) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x87838a8021e0e1a008783828021e09ae008784358021e07aa0087830e8021e0afa0087839e8021e010a008782b68021e080e008782028021e06460087834f8021e0512008780208021e07b6008782688021e09f6008780d18021e02ca008780b38021e0266008780528021e0312008780fe8021e00420087843e8218a009703cf0025c00e4009701710025c1dac0089004180b380106079e004181f3801060eba004183af80106008a0041828a8218a001705210005c15ac0017073d0005c156c001704f30005c15a4001705670005c147c0017051b0005c13dc0017055d0005c1cec001707dd0005c1334001707e30005c132c001704c90005c1c6c001706e90005c0214001701670005c13bc0017) (ReplayFast.packedGroup 2 0x21e0002008782088021e0ad6008782908021e0a36008782ae8021e09ee008782b38021e0e3a008783758021e0a3e008784068021e0ad20087839d8021e0fba008782668021e0e3e0087832c8021e0fc6008782658021e0dee008783708021e107e008782768021e10ce0087832b8021e0ab6008782798021e09920087838d8021e0dd2))))
def a16 : List (Nat × Nat) := [(0,0xd502b013404401d), (5,0x3a083ac1aa0ac02d814009a04a017808c04001d), (11,0x1aa0c7050026410e018), (29,0xf107703a01c2091), (32,0xe820f207703ac1940ad05501c80d806102d814009a04a01e008003a00c), (37,0x3680f406102e016c09403c010007c03a00c), (41,0x73035419c0a00330134044018), (64,0x15541c00d50510180090022), (67,0x9783ec1dc0d506882b412006102b014009c04d01f00c003a00c), (73,0x5802aa8354120010)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f837b8007e0dc2001f830e8007e0afa001f80428007e0ada001f82038007e080a001f81918007e0d3e001f841f8007e02ce001f82788007e09da001f82688007e09de001f826a8007e02b6001f80058007e0512001f80208007e078a001f80018007e0822001f84778007e0472001f81e68007e005a001f81e88007e10aa001f812e8007e003e0043822f8010e0142004380738038a005b022f0016c02d4005b03cf0016c1104005b00430016c042c005b01710016c09dc005b085b0016c10dc005b01870016c0634005b01850016c013c005b012f0016c00b4008d004381178010e016a004381e78010e0882004380858010e02e20043842d8010e030e004380c68010e030a004380278010e025e004380238010e0796004381f18010e005a004382ea810da008304670020c08bc0083015b0020c059c008305730020c15c4008300410021c0fdc0087058f0021c1624008705d30021c07ac0087019b01534010608ce004180ad801060a42004182b5801060e7a004182ad8010609e6004182b4801060ace0041828f801060a360041827b801060aba0041839d801060fba00418266801060fc6004182658010609920041838d801060dd2004180428010602ce004180208010e07ea004380f58010e06c6004384578010e0722004381fe8010e08be004382388010e007e0043845e8010e02de076a8010c0004004303d50010c15740043056b0010c1964004305690010c159c0043051f0010c146c004304f70010c14840043073b0010c1f74004304cd0010c1f8c004304cb0010c1bdc004306e10010c18740043057d0010c195c0043071d0010c156c004304f30010c13240043071b0010c1ba4004307150010c1c34004307050010c135c0043086b0010c1c7c004301670010c13bc004303f90010c191c004300210021c118c0087033b0021c09d4008700830021c1d04008705e10021c0d2c008704110021c0bc4008704410021c000c008702990021c00e4008703f50021c0d9c008708530229400860002002181ea800860ad6002182ae800860cb2002182b4800860ace0021828f800860a360021827b800860a420021839d800860fba00218266800860fc600218265800860dee00218323800860e3a0021837580086101a0021839e800860ab6002182798008609920021838d800860dd200218370800860c3a002182be80086010a0021826880086080a0021827d800860276002182b680086080e00218191800860d3e0021832b800860e2a00218386800860e0a0021826b8008610d60021841f800860e3e002180b3800860042004381f48010e0a0a004382818010e02ba004382088010e11de0043819a8010e0062004381b38010e047a0043824d823320063056d0018c0f54006304110018c23bc006303dd0018c13b4006304eb0018c1344006304ef0018c1354006304530018c0234006300af0018c214c006300ad0018c00e4006304410018c007c0063034f0018c0274006300a10018c028c08e1002180008008607aa002182b6800860cb2002182b4800860ace0021828f800860a360021827b800860aba002182b5800860a420021839d800860fba00218266800860fc600218265800860dee0021837080086080e002182028008606460021834f800860c3a002182be800860cae0021838e800860ab6002182798008609920021838d800860dd20021838a800860e1a002183828008609ae002184358008609da00218433800860e3e0021837580086101a002180058008607b60021814480086056a002181b3800860042003181e2800c600060031814a800c608220031813d82332004300010010c0f540043055d0010c15ac004306590010c15a4004305670010c147c0043051b0010c13dc004305210010c1cec004307dd0010c1334004307e30010c132c004306f70010c1b840043061d0010c15f40043056d0010c101c004304050010c0c8c0043069f0010c1c74004306eb0010c20340043071f0010c13b4004308670010c195c0043055b0010c13cc004304c90010c1c6c004306e90010c1c540043070d0010c1c14004304d70010c21ac0043000b0010c0a240043083f0010c191c004303670010c0d8c004303fd0010c0f6c004303f90010c0f740043073d0010c0214004304d10010c13ec004301b90010c068c004301670010c0f3c004300410010c06840043014b0010c012c004304410010c21540043024d0010c04cc0043033f0010c031c004304110010c09ac004300b30010c10dc004300870010c18c4004301b70010c05bc004308830010c0634004301830010c06140043012f0010c0084006300310021404ce0296013381ff804ce07aa013382ae804ce0ad601338370804ce0c3a013382be804ce0a3e013382b6804ce080e01338202804ce06460133834f804ce05120133841f804ce0c8e013381b3804ce06c6013381fe804ce056a013381ed804ce07f201338290804ce0ab6013381c0804ce06fe0133819a804ce07e2013381b0804ce04f6013381f5804ce08d6013381af804ce052e01338441804ce04fa01338101804ce08b6013380e9807ca018f00010063c1044018f00b30063c1964018f05690063c159c018f051f0063c146c018f04f70063c1574018f056b0063c1484018f073b0063c1f74018f04cd0063c1f8c018f04cb0063c1bdc018f03d50063c15b4018f06e10063c101c018f04050063c0c8c018f069f0063c1c7c018f01670063c13b4018f08670063c195c018f071d0063c156c018f04f30063c1324018f071b0063c1ba4018f07150063c1c34018f07050063c135c018f086b0063c1bac018f080d0063c1cf4018f061d0063c15f4018f00850063c002c018f02890063c20fc018f06470063c0d9c018f03630063c0ff4018f004b0063c1104018f024d0063c2154018f03db0063c1344018f04fb0063c068c018f03f90063c0104018f01a10063c0ffc018f03dd0063c06e4018f032b0063c021c018f06310063c06dc018f04010063c0e6c018f025d0063c081c04c5) (ReplayFast.packedGroup 4 0x4c9000fc1c6c003f06e9000fc0f54003f0659000fc1bdc003f06e1000fc1874003f057d000fc0214003f04d1000fc1014003f04fb000fc04ec003f056d000fc101c003f0323000fc1a7c003f0657000fc1c54003f070d000fc1c14003f04d7000fc21ac003f04ed000fc219c003f071f000fc059c003f056f000fc15c4003f0021000fc119c003f001f0018c118c006300410018c0fa4006305050018c140c0063015f0018c1044006300430018c07b40063003101ab4010608c60041823380106016a00418290801060ad60041839e801060ab600418279801060ad2004182b3801060a3e0041828d8010609ee004182ae801060e76004183ee80106099a004183f180106099600418264801060e360041837480106010a004180b38010609da00418277801060016004180218010600060041801680102008703d50021c15b4008704110021c23bc0087033d0021c07b4008702b30021c08f404a1004182318010602ce004182b7801060ae200418220801060696004180f780106049a004181aa801061142004181348010604ba004180f58010602f2045e8016c0f74005b03cf0016c042c005b00390016c003c005b00450016c029c0141001f82338007e016a001f81ee8007e0a42001f82b58007e0e7a001f82ad8007e09e6001f82b48007e0ace001f828f8007e0a36001f827b8007e0aba001f839d8007e0fba001f82668007e0fc6001f82658007e0992001f838d8007e0dd2001f81ea8007e0cb2))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x55d000fc13dc003f0567000fc1c74003f06eb000fc147c003f080d000fc1cf4003f055b000fc13cc003f0569000fc1cec003f07dd000fc1334003f07e3000fc132c003f) (ReplayFast.packedGroup 0 0x3f0001000fc1484003f056b000fc146c003f))))
def a17 : List (Nat × Nat) := [(15,0x1aa056027013405e01d), (22,0x2e016c07803001780a804c02000f807402200c)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3670043c1584010f00450043c150c010f05450043c061c010f02550043c09b4010f053f02204002e0016008782318021e04ea008780278021e0822008780ac8004a009f02750027c0d04009f01ed02f04004e08c6001381ee8004e09da001382778004e0166001380098013e013e004f80188013e014a004f80da8013e0142004f82388013e0216004f82208013e03de004f81a681772001706e30005c1014001704070005c04f40017055b0005c13cc001705690005c159c0017051f0005c146c001704f70005c15740017056b0005c14840017073b0005c1f74001704cd0005c1f8c001704cb0005c13240017071b0005c1ba4001701670005c13b4001703d50005c13bc0017056d0005c05540017016d0005c0104001704110005c0aec0017000b0027c0f6c009f00470027c0114009f01850027c22f4009f045f0027c0b74009f00390027c15f4009f03250027c1a7c009f023d0027c0a14052900398371800e6080e00398290800e60ad60039839e800e60ab6003982b3800e60aee00398042800e60ac2003982a2800e60a8e00388022c06a4008b08c70022c11b4008b0403044e400e6079e0039845e800e6008a0039822f800e6079a0039801c8013e0882004f81368013e040e02668005c0fe4001701670005c1484001703d50005c13bc0017056b0005c1574001704530005c002c009f00f70027c02bc009f008f0027c15f4009f03f50027c06cc009f05830027c15fc0705001b82ad8006e09e6001b82b48006e0ace001b828f8006e0a36001b827b8006e0aba001b82b58006e0a42001b839d8006e0fba001b82668006e0fc6001b82658006e0992001b838d8006e0dd2001b838a8006e0e1a001b83828006e02ce001b83758006e101a001b832b8006e09ae001b81ea8006e0ada001b84358006e0036004f82338013e02ae004f80278021e078a008782858021e0006008780038021e0822008782298021e11de008781598021e00ae008782318021e067a008780f68094200af016d02624013e0036004f82338013e035a004f805a8013e02ae004f809e8013e02ce004f82768013e09de004f80168013e08c6004f80188013e0822004f83a08013e0806004f81348013e03d605d28018c0f74006300130018c027c006300a5004e400b608ce002d80d6800b602ae002d80b3800b60a42002d82b5800b60e7a002d82b9800b60ae2002d80b6800b6045e002d842d800b6098a002d810b800b6030a002d81fa800b603d6002d80cd800b6117a002d8153800b6118a045e800dc0f540037056d000dc15ac0037055d000dc0fe400370647000dc00b40037057d000dc00c4003703c5000dc000c00370007000dc104400370453000dc23bc003702bb000dc0cfc00370253000dc126c003705f7000dc0dfc00370251000dc08dc00370741000dc0d6c0037035d000dc0dac0037026d000dc10dc00370463000dc11ac00370451000dc11b400370441000dc05b400370163000dc036c003700b1000dc03ec0037010b000dc00e40037001b0181400c60ade003182b8800c60062004f82318013e0676004f813a8013e06b2004f83a08013e07d6004f81a58013e0822004f82208013e02b2004f804f8013e00ae053e8018c0f540063056b0018c1574006306470018c0fe40063013d0018c059c006304ed0018c13bc006301550018c05b4006300410018c1044006302bb0018c0cfc006300310027c011c009f037f0027c100c009f02490027c064c009f08c70027c11b4009f04710027c085c009f01df0027c0434009f01b501044011e02aa0047809e8011e07ce004781fa8011e06d6004783af8011e0352046c8021c0cfc008702bb0021c15b4008708ef0021c15ac0087055d0021c191c0087055b0021c14e40087023d0021c094c0087049b0021c0944008703c10021c08dc008705f70021c0d740d4d003181fc800c60a4200318277800c60ad600318229800c601ee00318057800c6011e003181fa800c60366037e8016c04f4005b03d50016c15b4005b002d0018c0f14006305050018c000c0063000b0018c1044006303670018c126c1199002d8290800b60ad6002d839e800b60ab6002d8279800b60ad2002d82b3800b60a3e002d828d800b609ee002d82ae800b60e76002d83ee800b6099a002d83f1800b60996002d8264800b60e36002d8374800b6010a002d80b3800b609da002d8277800b60ade002d82b8800b60062002d8231800b60676002d813a800b60e82002d81ac800b60822002d81a5800b60166002d801681102006305770018c0fe40063013d0018c059c006304ed0018c0f54006304ef0018c15b4006301550018c05b40063000b0018c0ad4006303670018c00c40087069f0021c0104008704110021c23bc0087033f0021c04c4008708cd0021c08cc008702bf01274010607da004181ee8010601660041800980106013e004180528010603060041805080106023206828018c0d9c006303d50018c15ac0063055d0018c191c006305210018c15b4006303270018c0a24006308630018c060c0063009f0018c10440063023d0018c126c1199001f82ad8007e09e6001f82b48007e0ace001f80008007e0a3e001f828d8007e09ee001f82ae8007e0ad6001f82908007e0e76001f83ee8007e099a001f83f18007e0996001f82648007e0e36001f83748007e0e2a001f83868007e0e0a001f838f8007e02ce001f838e8007e0dd6001f84068007e0e7a001f832b8007e09da001f826b8007e07aa001f82778007e0cb2001f82b68007e07ce001f83708007e0dee001f82038007e080a001f830e8007e107e001f84338007e10d6001f81918007e0afa001f834f8007e010a001f800f800c608ae003182f6800c60d5a00318147800c600420031818d800c610620031843c800c6082200318157800c608a600318001800c608ce003180ce821b2004304f10010c13bc004305690010c0f94004302df0010c07640043020b0010c1104004304710010c117c004300390010c07a40043017b0010c1db401c5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x3e70016c00b4014304630050c021c0143009d0050c1d64014305d30050c04640c61009d81fa80276094201ea8043c13bc010f04530043c03dc010f019d00474002e0dc6000b82038002e02ce000b82908002e0ad6000b839e8002e07aa000b82ae8002e0016008781e28021e0a0a008782858021e0006008780038021e0822008782298021e0576008780278021e08c600878043802760afa009d82c1802760afe009d82c28027609c6009d80398027608da009d84638027601f6009d81018027603e2009d81fe8027603be009d80f18027608e2009d822f802760382009d80c980ea2010f04110043c013c010f04630043c05b4010f02bb0043c1b8c010f04070043c156c010f05670043c15dc010f) (ReplayFast.packedGroup 2 0x51c119c014700b50051c0f740147046d0051c03ec014701490051c06f4014701cd0051c0814014706310051c16c4014703e50051c0434014703fd0051c0ea408e100a182a1802860a8a02548016c119c005b01ad0016c02d4005b01570016c0f74005b013d0016c059c005b))))
def a18 : List (Nat × Nat) := [(5,0x1d041e20d5067016c09e04d017808c04001d), (9,0x2000d5030014009e02f011808002200c), (13,0x6ed06a833c0b604f02680bc04601d), (15,0xd502b013809a01d), (16,0xd505f82bc0b805b02500f004601d), (22,0x1d041e00d502d813c09a02f011808003a00c), (24,0xdc05002780c005e02a013008002200c), (28,0x74132404701d60d506702440b805b011808003a00c), (32,0x1840bc05c028013c05e02a013008002200c), (33,0xf1073835419e0ad0510244116010), (34,0x5801d80d505681840b805b028013c046020), (35,0x7883b41aa0ad03081700b604f026808c04000c), (39,0x7883841aa091), (43,0x1e007103601840b805b028013c05e020), (67,0x35415807102e014009a04a018008c03a00c), (78,0x1d041e00e106a82b40da04d), (80,0x31c1600a0048823010e010), (81,0x2000fc07b03c01dc0d503701b00b605002680bc04601d)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3f8371800fe080e003f8229800fe08ae003f81ea800fe0ad6003f82ae800fe012a003f8022800fe0316003f801f80236010e008d82c1802360b12057c8043c09fc010f020b0043c1b8c010f04070043c156c010f05670043c0544010f02a50043c1514010f058702b0400fe09e2003f8277800fe0ae6003f82b8800fe08be003f8076800fe007e0087806e8021e07fa008780f18021e03d2008782368021e08e20087814d8021e03aa03a08023c115c008f03d50023c15b4008f056b0023c1574008f05ed0023c1ab4008f02870023c0544008f00210023c03b408bd0023822b8008e0822002381568008e08a6002381ea8008e0ada002382b58008e0aba002380278008e08c6002380118011e0dc6004782038011e080a004780228011e06ce004781b58011e0afa004782368011e0b06004781928011e01f60047834f8011e004200478121821e2008b04530022c0114008f018b0023c00e4008f027f0023c0b74052900398278800e609de003982b9800e60ae20039822f800e601da0039801f800e601ba003981fe800e603c600398153811b2004702ad0011c15b4004706ad0011c0cfc004702870011c0b6404a1001b822b8006e027a001b82ad8006e09e6001b82b48006e0ace001b828f8006e0a36001b827b8006e0aba001b82b58006e0a42001b839d8006e0fba001b82668006e0fc6001b82658006e0992001b838d8006e0dd2001b80b38006e101a001b81ea8006e079e001b81f38006e0036002383718008e080e002380238008e08ce002380ab8008e011a0023804a8008e08c6002380438008e05520023804e8008e02f2002383ae8008e0eae0023822f8008e04160023813f8008e05ba00238011800e60072009182be802460b06009182c380a92004704570011c0aa4004703db0011c1b8c004704070011c0f540047056b0011c1574004704110011c0244004700c10011c0a54004700230051c0f1c014705c50051c0a840147058902be4021e08a60087805d8021a012b016d042d4023608ce008d822b8023602ce008d81ea802360ad6008d82ae8023607ce008d80c2802360ebe008d845e8023607ea008d80f580236033a008d822f80236115e008d8229802360416008d813f802360afa008d8154802360b06008d82c380a92008f001b0023c115c008f013d0023c059c008f04f10023c0f54008f04ef0023c0f3c008f03e70023c0fe4008f00470046c118c011b004f0046c1044011b01590046c0234012b00950051c117c014700ed0051c00fc014708bd0051c05e4014700e50051c0fd4014700dd0051c1284014701e302364025607b600958157802560dc600958203802560ad6009582ae8025604160095813f8025605ba0095804880256052a009581b3802560afa009582c1802560b0e02a48048c02440d45008d80ac80236027a008d80b38023608a6008d8046802560172009582eb802560a2a08588023c115c008f02af0023c0fe4008f001b0023c1b8c008f04050023c101c008f013d0023c156c008f04f30023c15a4008f05670023c147c008f051b0023c13dc008f055d0023c15ac008f05210023c1cec008f07dd0023c1334008f07e30023c132c008f04c90023c1c6c008f06e90023c059c008f080d0023c0f54008f03cf0023c15b4008f03e70023c0554008f016d0023c0234008f03db0023c011c012b0045004ac0614012b08bd004ac117c012b020b004ac09fc012b02dd004ac0a54012b0091004ac1a7c012b06a3004ac0c94012b003902be402460dc600918203802460ab6009182b3802460a72009182a5802460b8a05608046c059c011b051b0046c147c011b080d0046c1484011b04eb0046c13bc011b05690046c114c011b00f70046c00b4011b03f50046c067c011b08870046c11b4011b03fd0046c232c011b045f0046c00fc011b076b045e400b607ce002d83b28023200370457000dc04f400370167000dc146c0037051f000dc2034003703d5000dc15b40037056b000dc1574003705ed000dc1ab40037001b0016c119c005b01570016c00b4012304630048c0e24012304390048c1144012300bf0048c021c012301510048c027401230179022f400b602ae002d809e800b602ce002d81f3800b602da002d842d800b60ebe002d80f5800b6033a032e800dc115c003703d5000dc006c005b04630016c0e240879001b81fc8006e07aa001b822b8006e0ada001b83568006e0aba001b82b58006e0bda001b809e8006e02ce001b80aa8006e0036002d80a8800b6008e002d822f800b6008a002d80c2822f2003703d5000dc115c0037056d000dc1ab40037055d000dc15ac003705ed000dc059c00370521000dc147c003704eb000dc13bc00370453000dc03dc00370021000dc10e400370451000dc02dc00370091000dc023c00370095000dc0fd40037019f000dc22f40037046d000dc232c08bd000b809e8002e02ce000b828d8002e0aba000b827b8002e0dd6000b828f8002e101a000b81ee8002e0036000b8005800b6022e002d8096800b60252002d8032800b600ce002d8208800b608c6002d8027800b608ce002d80ab800b6035a002d8318800b6039a002d80de800b60a16002d804e8021a001706e30005c101c001701670005c14840017056b0005c1cf40017055b0005c159c0017000b0016c119c005b01570016c02d4005b01ad0016c00b4014703c50051c142c014700030051c001c014700570051c1044014704530051c118c014702b30051c07b4014700a10051c1584014705830051c15fc014705850051c028c014b04030052c09a4014b01bf0052c06f4014b046d0052c11c4014b02190052c0434014b01770052c077c041100a382318028e08ce00a380d68028e02ae00a3809e8028e02ce00a382b98028e0ade00a382b88028e0bba00a381f58028e014600a581ff80296094200a5814d80296074200a580528029e045600a781c7811aa014b03fd0052c119c014b01ad0052c02d4014b05690052c06f4014b02190052c1dc4014b08c50052c00fc08bd) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x383ee8000e099a000383f18000e0e3e000382658000e02ce000382648000e0e36000383748000e0e2a000383868000e0e0a0003800f8000e027a000380058000e08ae000380018001e07a60007808f8001e00ca000780318001e00b6000784358001e0042000782088001e086e000782208001e0dc6000781568001e048a000782038001e0b8a0007800b81582000704570001c04f4000701670001c0f540007056d0001c156c000705670001c006c000703c50001c1414000700030003c001c004704110011c114c004702ad0011c008c007f0467001fc011c007f06e3001fc101c007f003f0022c118c008b01ed0022c0284008b05610022c1a7c008b05830022c161c008b02810022c090c0545) (ReplayFast.packedGroup 2 0x781f98001e07ce000781b18001e07fa000780018001e07fe0007807c8001e033e000780a58001e0ec201f08001c15cc000705710001c2354000702ed0001c09240739000182ae8000609ee000182b3800060e3a00018375800060ad6000182ad800060ad2000182798000600020003826b8000e0a360003828f8000e0a420003832b8000e0e76))))
def a19 : List (Nat × Nat) := [(0,0x6a815809a01d), (1,0xe820f1076035413a07c), (3,0x3a083c41dc0ec07583541940aa04e81840b8050026812805a00c), (22,0x2b00d805c028013409403c01680a804800c), (28,0x4e81d80d505d016c04601d), (67,0x77035419c0bb05802bc15a02e), (74,0xb001c40c205c02d814009e020)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x2150022c084c008b03f50022c01d4008b080b0022c1d5c008b000f0439400fe0ada003f8202800fe080e003f8191800fe0d3e003f82ae800fe0ad6003f830e800fe0afa003f82e6800a2004702d90011c0b041085001b82b68006e080a001b82038006e0646001b834f8006e07d2001b80ae8006e00ea001b810a8006e047602508005c02bc001705670005c15a40017071f0005c1b84001704070005c1964001707210005c132c001706f70005c13dc001704cd0005c01bc0017056d0005c1014001703230005c1a7c001700010005c1874001700790005c1d340017086f0005c1be4001703c30005c1bfc0017055d0005c15ac0017057d0005c0fcc0017055b0005c13cc001704c90005c1c6c001706e90005c1c54001708710005c1c940017071d0005c1bac001704f90005c0f9c001700070005c01440017022f0005c0674001707570005c1d94001707590005c174c001703f70005c14940017000b000dc1cd40037024b000dc01d40037073b000dc1384003704dd000dc085400370851000dc210c0037021d02514001e0ada000783708001e080a000782038001e06460007834f8001e1092000784238001e0aba000782b58001e0c3a000782be8001e107e000784388001e09f2000781f38001e0c8e000780038006e07ea001b81b28006e0eae001b83b28006e0ebe001b846a8006e0296001b80058006e0b7e001b803a8006e07d6001b819f80cd20017056d0005c05cc001708730005c21340e85) (ReplayFast.packedGroup 3 0x580028011600fa004580758011600ea0045810a8011604a20045842180116067e004581968011605da004580288011611aa004581b680116045e004581b18011607fa004580f88011603fe00de8005c1b84001706590005c159c001705690005c1c84001704cb0005c1bdc001704f70005c1c7c001704cd0005c01bc0017056d0005c1014001704070005c0c8c0017069f0005c00040017061d0005c01e40017074d0005c21240017084b0005c008c0017003f0005c21bc001706f90005c006c0017055b0005c13cc001704c90005c1c6c001706e90005c1c540017070d0005c1c14001708470005c15ac001708710005c0f9c0017000b0022c1bb4008b02250022c08fc008b08430022c0a54008b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3eb0022c216c008b01870026400160ada0005820280016080e00058191800160d3e000584248001610960005801180016007e00058382800160aea000582b880016078a000584228001604b2000584058001602160005812d80016079a0005828580016108e000582ae800160ad60005830e800160afa000581f980016107e000581f3800160dda) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x80b0002c1bc4000b010b0002c0014001f03db0007c0894001f08430007c0a54001f02150007c0d9c001f05890007c01d4001f03430007c0144001f000f0022c0cd4008b) (ReplayFast.packedGroup 0 0x2c0f9c000b000b0002c0f14000b08450002c0f34000b02590002c096c000b))))))
def a20 : List (Nat × Nat) := [(2,0x74138b9920bf05d00e383ac1c00dc06a833c1940c805802a814409d04a023811608603501840b805a02b014009c04d017808804001c), (3,0x1d04c4057e078835419e0a204e81840b8050027013405e02d011008003800c), (13,0x71c1aa0cf058028813a08e030814409a022), (17,0xd505f827411601c), (31,0x1c706a833c17c0b0051023809a02e)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1145 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1145 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1145 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1145 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1145 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1145 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1145 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1145 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1145 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1145 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1145 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1145 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1145 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1145 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1145 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1145 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1145 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1145 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1145 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1145 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1145 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1145 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1145 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1145 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1145 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1145 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1145 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1145 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1145 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1145 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<1145 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<1145 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<1145 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<1145 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<1145 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<1145 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<1145 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<1145 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<1145 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<1145 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<1145 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<1145 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<1145 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<1145 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<1145 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<1145 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<1145 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<1145 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<1145 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<1145 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<1145 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<1145 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<1145 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<1145 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<1145 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<1145 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<1145 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<1145 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<1145 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<1145 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<1145 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 64, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<1145 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg62 : ∀ i : Fin 64, outRef (3968+i.val)%2≠0 → outRef (3968+i.val)/2<1145 ∧ newAt (outRef (3968+i.val)/2)=(3968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg63 : ∀ i : Fin 64, outRef (4032+i.val)%2≠0 → outRef (4032+i.val)/2<1145 ∧ newAt (outRef (4032+i.val)/2)=(4032+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg64 : ∀ i : Fin 64, outRef (4096+i.val)%2≠0 → outRef (4096+i.val)/2<1145 ∧ newAt (outRef (4096+i.val)/2)=(4096+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg65 : ∀ i : Fin 64, outRef (4160+i.val)%2≠0 → outRef (4160+i.val)/2<1145 ∧ newAt (outRef (4160+i.val)/2)=(4160+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg66 : ∀ i : Fin 64, outRef (4224+i.val)%2≠0 → outRef (4224+i.val)/2<1145 ∧ newAt (outRef (4224+i.val)/2)=(4224+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg67 : ∀ i : Fin 64, outRef (4288+i.val)%2≠0 → outRef (4288+i.val)/2<1145 ∧ newAt (outRef (4288+i.val)/2)=(4288+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg68 : ∀ i : Fin 64, outRef (4352+i.val)%2≠0 → outRef (4352+i.val)/2<1145 ∧ newAt (outRef (4352+i.val)/2)=(4352+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg69 : ∀ i : Fin 64, outRef (4416+i.val)%2≠0 → outRef (4416+i.val)/2<1145 ∧ newAt (outRef (4416+i.val)/2)=(4416+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg70 : ∀ i : Fin 64, outRef (4480+i.val)%2≠0 → outRef (4480+i.val)/2<1145 ∧ newAt (outRef (4480+i.val)/2)=(4480+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg71 : ∀ i : Fin 56, outRef (4544+i.val)%2≠0 → outRef (4544+i.val)/2<1145 ∧ newAt (outRef (4544+i.val)/2)=(4544+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<4600) : outRef i%2≠0 → outRef i/2<1145 ∧ newAt (outRef i/2)=i := by
  by_cases he0_36 : i<2304
  · by_cases he0_18 : i<1152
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
      · by_cases he9_13 : i<832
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
        · by_cases he13_15 : i<960
          · by_cases he13_14 : i<896
            · have h := routePg13 ⟨i-832,by omega⟩
              rw [show 832+(i-832)=i by omega] at h
              exact h
            · have h := routePg14 ⟨i-896,by omega⟩
              rw [show 896+(i-896)=i by omega] at h
              exact h
          · by_cases he15_16 : i<1024
            · have h := routePg15 ⟨i-960,by omega⟩
              rw [show 960+(i-960)=i by omega] at h
              exact h
            · by_cases he16_17 : i<1088
              · have h := routePg16 ⟨i-1024,by omega⟩
                rw [show 1024+(i-1024)=i by omega] at h
                exact h
              · have h := routePg17 ⟨i-1088,by omega⟩
                rw [show 1088+(i-1088)=i by omega] at h
                exact h
    · by_cases he18_27 : i<1728
      · by_cases he18_22 : i<1408
        · by_cases he18_20 : i<1280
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
            · by_cases he25_26 : i<1664
              · have h := routePg25 ⟨i-1600,by omega⟩
                rw [show 1600+(i-1600)=i by omega] at h
                exact h
              · have h := routePg26 ⟨i-1664,by omega⟩
                rw [show 1664+(i-1664)=i by omega] at h
                exact h
      · by_cases he27_31 : i<1984
        · by_cases he27_29 : i<1856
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
            · by_cases he34_35 : i<2240
              · have h := routePg34 ⟨i-2176,by omega⟩
                rw [show 2176+(i-2176)=i by omega] at h
                exact h
              · have h := routePg35 ⟨i-2240,by omega⟩
                rw [show 2240+(i-2240)=i by omega] at h
                exact h
  · by_cases he36_54 : i<3456
    · by_cases he36_45 : i<2880
      · by_cases he36_40 : i<2560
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
            · by_cases he43_44 : i<2816
              · have h := routePg43 ⟨i-2752,by omega⟩
                rw [show 2752+(i-2752)=i by omega] at h
                exact h
              · have h := routePg44 ⟨i-2816,by omega⟩
                rw [show 2816+(i-2816)=i by omega] at h
                exact h
      · by_cases he45_49 : i<3136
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
        · by_cases he49_51 : i<3264
          · by_cases he49_50 : i<3200
            · have h := routePg49 ⟨i-3136,by omega⟩
              rw [show 3136+(i-3136)=i by omega] at h
              exact h
            · have h := routePg50 ⟨i-3200,by omega⟩
              rw [show 3200+(i-3200)=i by omega] at h
              exact h
          · by_cases he51_52 : i<3328
            · have h := routePg51 ⟨i-3264,by omega⟩
              rw [show 3264+(i-3264)=i by omega] at h
              exact h
            · by_cases he52_53 : i<3392
              · have h := routePg52 ⟨i-3328,by omega⟩
                rw [show 3328+(i-3328)=i by omega] at h
                exact h
              · have h := routePg53 ⟨i-3392,by omega⟩
                rw [show 3392+(i-3392)=i by omega] at h
                exact h
    · by_cases he54_63 : i<4032
      · by_cases he54_58 : i<3712
        · by_cases he54_56 : i<3584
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
            · have h := routePg57 ⟨i-3648,by omega⟩
              rw [show 3648+(i-3648)=i by omega] at h
              exact h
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
      · by_cases he63_67 : i<4288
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
            · have h := routePg66 ⟨i-4224,by omega⟩
              rw [show 4224+(i-4224)=i by omega] at h
              exact h
        · by_cases he67_69 : i<4416
          · by_cases he67_68 : i<4352
            · have h := routePg67 ⟨i-4288,by omega⟩
              rw [show 4288+(i-4288)=i by omega] at h
              exact h
            · have h := routePg68 ⟨i-4352,by omega⟩
              rw [show 4352+(i-4352)=i by omega] at h
              exact h
          · by_cases he69_70 : i<4480
            · have h := routePg69 ⟨i-4416,by omega⟩
              rw [show 4416+(i-4416)=i by omega] at h
              exact h
            · by_cases he70_71 : i<4544
              · have h := routePg70 ⟨i-4480,by omega⟩
                rw [show 4480+(i-4480)=i by omega] at h
                exact h
              · have h := routePg71 ⟨i-4544,by omega⟩
                rw [show 4544+(i-4544)=i by omega] at h
                exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<4600 → wantedMask (newAt (0+i.val))=get4 s21 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<4600 → wantedMask (newAt (64+i.val))=get4 s21 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<4600 → wantedMask (newAt (128+i.val))=get4 s21 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<4600 → wantedMask (newAt (192+i.val))=get4 s21 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<4600 → wantedMask (newAt (256+i.val))=get4 s21 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<4600 → wantedMask (newAt (320+i.val))=get4 s21 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<4600 → wantedMask (newAt (384+i.val))=get4 s21 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<4600 → wantedMask (newAt (448+i.val))=get4 s21 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<4600 → wantedMask (newAt (512+i.val))=get4 s21 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<4600 → wantedMask (newAt (576+i.val))=get4 s21 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<4600 → wantedMask (newAt (640+i.val))=get4 s21 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<4600 → wantedMask (newAt (704+i.val))=get4 s21 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<4600 → wantedMask (newAt (768+i.val))=get4 s21 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<4600 → wantedMask (newAt (832+i.val))=get4 s21 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<4600 → wantedMask (newAt (896+i.val))=get4 s21 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<4600 → wantedMask (newAt (960+i.val))=get4 s21 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<4600 → wantedMask (newAt (1024+i.val))=get4 s21 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 57, newAt (1088+i.val)<4600 → wantedMask (newAt (1088+i.val))=get4 s21 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1145) : newAt i<4600 → wantedMask (newAt i)=get4 s21 i := by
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
  · by_cases he9_13 : i<832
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
        · have h := newPg12 ⟨i-768,by omega⟩
          rw [show 768+(i-768)=i by omega] at h
          exact h
    · by_cases he13_15 : i<960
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

end C6NextNew
open Replay ReplayFast C6NextNew
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
