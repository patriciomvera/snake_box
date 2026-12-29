import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
  let v : Nat := (if page < 6 then (if page < 3 then (if page < 1 then 0x1f601961f5d06204f41231cf01221cdc120047c7351c8c31a137431516c031719e831813705ae413d0314024fe3076c1da0f941ae13fc191064018e13e84f906343e404ec4160468119103c40e04583f206a0135044c11106281880438185071c1be06f017f05ec17a05e0150040c102 else (if page < 2 then 0x4a0a8529dca7541a06891a688fd1a5869723e88fb1a648fc28d867e239467b26c467c289067d26c05b52188955288c5b4218106740dc4ec1f384ef13887c6254c9af13850ac100472d10109050c7c7c20c6c85e0c707bf237c31d1f0085c419100c07801df077871b000019b1f6c199 else 0x1f3c7cc2ac0aae311c72e3f2511542d106e416d03c405868f1a4c6921a4468219fcb3c1a00b3b2cf45b82ba0ae716e4bbc2b9906d13c44e42aac4e82aa84e62e78aa941b04060c983252ce0aa42a8cae02b7d06b2d001e12a28a7f2a10ace2b24ac7068419d2af412b2a3812a2a24a86)) else (if page < 4 then 0x44650e6436d0d242e90744070bd52908a4128fca3e28f515542e4bc628cca3131b8a292f04a2a28b0bc3319114041c8baa27009bd26f0cc526d49b726d09b82e98c4d3f3491725610e3433d0b7429d08d4064b5923dc8f623d48ff2d9c8e72d108e82d18b473128c6121a0aed2bacc5f else (if page < 5 then 0x373067119d067319c8df91694d983898d7a35e4e1f35d84d21358d503538d3337f4d3134c0df434b4de80c2c30c0c4030f3534d4536e0d2a34a0d7335c4db03498d2535b8d6d3644d64358c17705101453520d1b34680ff2958a59295ca5c2960a5d2978ca0456515845591504535142 else 0x298ca6829aca6d3910e48392cebb3918ed63924eb93b98e4a3ae8ed538e8e373ab0ee438e4ead3b40a1e384ce8e3840ece3a30ed43848e8d3b349a9254094b3b28dcd3738e88373ce893a988d623688d92360e7a21688561f507d23608d7f3a547bc1ed87b81cc473234e474434d8e72))) else (if page < 9 then (if page < 7 then 0x3ba8ee93e04cdd3370cd93300cc13b68edd3dbcc733afce563050c18305cc163944e4c3d1ce533934f493938e503d18e523d20bc83904e4038fcf7a2ee4f732eb8bab2eb0e183da0b5d3760dad2d50f2d2d2cb562d54b522b60d892a54a942a68d3e3954a6929b0a6629b8a6729a8a6f else (if page < 8 then 0xa2427908cc0ea037c0d203b8a50456d15a3d08b363c94aba3c0ca743be0a4f3424d0633e0ce7337ccc731e0c1e2f80bd42edcb6b2930a3b28b49cc242890023c08691f8c7cd1d1469d1a2050b108c3ff0ca01d505a4efa3becf003bf0f013c08d0033fccfe3bb8cf633d4cf2338cce1 else 0x5d915f458129c03f915e004ccec334cccd32dccb232acc943238c873200c032fccb892e04b212860a0b27f09db2684994262096c251093824b88d323188b6226084420e07b21e947971c4070a1c0c6f11ae066d198065018c45a2165458712cccd60f50cb8325c3cd2e5c7180bec2ec)) else (if page < 11 then (if page < 10 then 0x4ba92e92cd51d547512e7474d2e62b791cc472d2e24b84aa14b612d746dd2d34b48a2246b92ce4b349ae46ad2c94b2095146792c44b0c8de466d2bf4af885b46512ba4ae47bd46251884ad469f45fd2b24ac46784ab52ac45d92a84a9c4da45b516c4a8c32e4a8129f458929e459129d else 0x46c105069c12e0d90195063011e045410b019002d0058014341530f33dd30e3379213328920f4c2520e4c20c9f480d202480530331751fd47f130047ed2fe31112fd4bf12fb47d92fa4be52f830711e94bd91e84bd52f42ee92f247892f14bc0b9c47811df4bb91de4bb4b6d4bad1d7) else (if page < 12 then 0x3788f6a2ad8a71345cf603cf8f2135ecd693598d343488d203474d7534b0d2332b0ca4328c69e1bf06fb3130c4914285071420bbd108841f2a3ca8d1080b9f2a30b842dc4b6f2f143b62f083b52e94ba00ed0b832dc0b6e2b88ac229e8a7831040bf2b94aa82a8819c0650192060011d else 0x1310294ca402950b5a3e38a652898ce61f04b48255cc1a2b84b423e549564885220487121434280050034ba93e8cab1363915d4b752dc39c0f943e48f90398cf933e44f8f38cce313decf2e3c44e083da4f10376cde3))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 6 then (if page < 3 then (if page < 1 then 0x4d453514d453514d4535100293514d44a754d44fd54d44ca137ad35129853514d453514d453514d453514d453514d4535134985004d453514d44b5d4d4535137b1351045cd2e4d4535133144f64d44f174d453513794198082820237901fa0000a7613dc69a4d44cc413e0cc64d44001 else (if page < 2 then 0x4d453512f053514d45351099040c4d453514d44cea4d44c7700413510fb93514d4535121f13514d4535134dcc914d453514d4535124142d322113514d453514d453514d4535134fce214d453513f50cce4d4491a4d44b7e36a93514d453514d453514d453510794fd1292d3514d45351 else 0x4d453514d44d4d4d453511a853514d453514d453514d453514d453514d44f184d453514d453514d44bc01f40a734d453514d453514d453514d453514d453511978a5a4d453511a306a2385865c1aa8fd32d6d3512db93514d44a5b4d447302dfcb644d446a33854fd22d60b802da8b61)) else (if page < 4 then 0x4d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d4486c21ad19c4d447d525b93514d45351244d3514d4535124493513f413513650fcf4d45351297d351 else (if page < 5 then 0x4d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d45351 else 0x4d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d45351))) else (if page < 9 then (if page < 7 then 0x4d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d45351 else (if page < 8 then 0x4d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d45351 else 0x4d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d45351)) else (if page < 11 then (if page < 10 then 0x4d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d45351 else 0x4d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d45351) else (if page < 12 then 0x4d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d45351 else 0x13514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d45351))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 6 then (if page < 3 then (if page < 1 then (0x6b01780b4057780b405600bec05e02d015ca423f2805400e006002901300900119c05e027003e701b80bc04fb80bc04e007ce037014809f7014809c00f780a404e007dc05e029013ea02d014809708104042011c2041010806608084032011c204101080760808403a011c2041010807e0808403e0118202100f80660808403e01d8f84763e1198f84463e10b8f02780bc03e010007c03400e8f02780bc03e010007c02c00e8e02700b803c01000740340148e02700b803c010007403400cb603b00f806ed807c03600bec03e01b005f601d00d802ed807c03a01bec03e01d00dfc03a01b005c6013005801c008003201600a46013005801c00800320160045701b807c02f5c03e017003ee01f00b801eb807c032017dc03e01900bfc032017003ea01d00c80562009002800c004001100700322009002800c00400110070022780bc01e0079e01f007801e780bc01e00b9e01f007802e7804401e0079e011007802e680b403a00d9a02d0088036d00e804401b3403a00d005da011006802fa011006802e1408a02500a803400e006002e900c804401348044012007c8044012007,0xd0b0cdd0cb00c830c6d0c090bdb0bad0b800b520b250af80acb0a9e0a700a420a1409e609b8098a095c092e090008ea08d408be08a8084407e0077c071806ea06bc068f06620634060705db0577051304e504b7048a045c042f040303d60372030e02e002b202840256022801fa01cc019e01710143011600ea00860059002c0000) else (if page < 2 then (0xae04f023801f3815c09e047c7027812408f5c09e049023d0423f40040010407c03c01c00c004182081020808704102041018e08104062021c102080e40438204101c80c70408203d018e0810407e021c102080fc0638204101f80f7f810407e01ffe04101f80be080fc05e01ffe04101f80de080fc06e01ffe04101f80ee080fc07601f8203f01d80dfe810407a01dfa04101e80b7e810407a035fa04101e80ee080f407601d8203d01d80b67611f9d8466740ba01f00f0076032015006a740ba03d00f807803b01900aa740ba03d00f807803b015006bc8104072019f204101c80a7c8104072035f204101c80de080e406e0199b84be6c0b601f00e006e032013005a6c0b603b00f8070037019009a6c0b603b00f8070037013005bb01b80d4067c4082031008f102080c405304062029008f102080c405b0406202d008c101880b4053c4082031017c101880bc0230406202f014c101880bc05b2f08fcbc2232e05701b807c03001780a801d2e05701b807c030017809801d2e05701b807c02f015009801d2c05601b007803001680a80492c05601b00780300168090019ac07602b005eb01d80bc057d80bc05600b,0xd800d520d240cf50cc70cb10c4d0c1e0bef0bc00b910b620b330b040ad50aa60a780a4a0a1c09ee09c0099209640936090808da08ac087e08500822080c07f60792072e06ca069c066e0640061205e405ce056a050604a204750447041903eb03bd038f03610333030502d702a90293027d021901b5015100ed0089005b002d0000) else (0x16a07501e80dc06c0358128055e40e2069014f903881a4093c40d2067024f903881a40cf6607301d80dc068033811804d63081d8429f61097d8423f6108ed8423361088d801c006102f01700b00500105801c008003081780b80580105801c008003081780b80500105801c008003081780b00500107f02f813c03f7c0ae04f00fff02f815c09f7c0b604f00fe102f815c09f840be05b027fd02e813403bf40c205d026fd02e816c09b840ba05b00efd03081740b7840ba05b026d6c23f5a06d01e80bc05c02d8128035840b204900cf90308164093b205902b8067c81640ae049c205902b8067c81840b2057c205902b8126ae11fab03580ec05e02c015c08c016e205102780470814409e011e2061028813f8814409e049c205102781278814409e04dc205102781369e11ffe06f02f813e9c06e02f014009e04a023003b3c0de04f023df027812c08f9e051027811f2c0d605b025e581ac09e04bcb02d813c0976c09e04b005cf026812c017ac09e04d025e3815c08e007c7033815c08f8e04f023801f1c0ce04f023e3815c09e047,0xc810c1d0bef0bc10b930b650b010aeb0ad50abf0aa90a930a7d0a670a03099f093b08d708a9087b084d081f07f107c3079507670739070b06dd06af06990635060705d905aa057c054e052004f204dc0478044a041c03ee03c0039203640336032002f2028e025f0231020201d301a401750147011900eb00bc008d005e002f0000))) else (if page < 4 then (0x17f0a7dfc2837f09ddfc26f7f097dfc23f7f088df81fc08003f81e80ec06e02f5f81fc08003f81e80ec06e01f5f81fc08003f81e80ec05e01f5f81fc08003f81e80dc05e01f5f81fc08003f81d80dc05e01f5f81fc07f03d01d80dc05e01f5f42e37d097df01f808003e81e80e806c02e5f01f808003e81e80e806c01e5f01f808003e81e80d805c01e7d03d81d40dbfc0f605b01dff03d81ac0b7f40f606b01dff03e81ec077fc0fa07b02dff03e81ec0d7790b0de423f7807c02000f207603a01a00b17807c02000f207603a01a00717807c02000f207603a01600717807c02000f207603401600710207f03c81dff81dc0ae037fe07703380dfc81dc0ae037fe07903b80dff81e40ee057fe07903b819eea103ba03d00f007503901900a8034fa07903a80d6e2141b884dee212fb884b6e2129b88446e00f004001c40dc06c0340142e00f004001c40dc06c03400c2e00f004001c40dc06c02800c2e00f004001c40dc06802800c3881b40d2031e206d03481477819c09e02ffe06f033813f781ac09e02ffe06f035813ff81c40de04ffe071037819ff81c40de06bfa07103680b7e81c40da04de206d0358137e81c40da06b,0xd9d0d870d710d5b0d450d2f0d190d030c9f0c3b0bd70b730b0f0aab0a950a7f0a1b09b70953092508f708c9089b086d083f081107fb07e50781071d06b90655062605f805ca059c056e0540051204fc0498046a0454043e0428041203fc03e60382031e02ba0256022801fa01cc019e01700142011400e600b8008a005c002e0000) else (if page < 5 then (0x708304142091de050027c134096047007b7817c0a004f826811c01ede05f028013e096047007b7817c09f04d025811c01ebf04f826c12f780a004e826812808c00e4e826c12a08ddb05d827c137b609f04d822eec13e09b045ed827c13a09b9f04e826c117700a004c825812808800c6c02e014009904b0220031b209904a82266412e095044eb82dc12e087d705b827c12fae09f04b821edc13e097043eb827c1320979f04c825c10f6a09d04c8256c01400910470230110010d0050024411c08c0440043401600a00488238118010d0058028012208e044004344162091044e8824411a089cf057827c11f9e0af047821f3c13e08f043e782bc11e08bcf04f823c1179e0af048823f3c12208f043d7824411e087cf048823c1175e091047822eb413a091046d6824411a08b9d0488234117940aa04d023811808b0056402a01200890430210011900a804c022410c084004548264122089a9048822410f32091044821f1814c096047022010e0068103c8184083020790388106040fa061020c081f40f20418103f81840830207f03c8106040fe07d020c081fc0fa071bf85f6fe179bf85c6fe16bbf859efe161,0xd730d440cee0c980c420bec0bbd0b670b380b090ada0aab0a7c0a4d09f709a109720943091408e508b608870858082907fa07a4074e06f806a206730644061505e605b705880559052a04fb04cc049d046e043f041003e1038b033502df02b00281025201fc01cd019e016f0140011100e200b30084006e00580042002c00160000) else (0x6082fc142041c105f82c4083820bf05c81070417e0bd020df82dc15e09fbf05d82dc13ffe0c105f827ffc1820bf057e082fc15e09fff06082fc16f820bf05b827f0417e0b7057ff830417e0bbc105f82ec13f820bf05d82bf0417e0bb05bfe830417a09dc105e82b413b820bd05a82b7f41820bd05de082f417609dc105e82ec15b820bd05d82d7e817c0bc05d82a813403af906082e4133f20c105c82a7041720a904cfc83041720b5c105c82d4153f20c105c82df041720b704ce082e416e0a9c105c82dc16bec0be05c02dc14c09601b7a02f01700b50590290069e80bc05c02d414809401a5d82dc16a0b3c105882a4123820b10568247041620ad054e082c415e091c105882bc153820b105782b6f81600af055029811c02eee05f02c015e0aa04700bbb817c0b0057829811c02eee05f02bc1540a604700bafc15e0ab053f602f01600ad0550290059d80bc05802b414808c0167502e815c0ac0558288055d40ba05602ac14408a0155d82bc15608baf05682ac117760af05682afa01700b00548298148028e805802a414c0a404400a3a01700b00548290110028e605b02a014e0a2043009b9816c0ae053828810c026b7057829c10f520a7043809ebc1520a7043db82bc1520a7,0xe570e280df90dca0d9b0d6c0d3d0d0e0cdf0cb00c810c520c230bf40bc50b960b670b380b090ada0aab0a7c0a4d0a1e09c80999096a093b090c08dd08ae087f0850082107cb0775071f06f006c1069206630634060505d60580052a04d4047e044f03f903a3034d02f702c80299026a021401be0168011200bc008d005e002f0000)))) else (if page < 9 then (if page < 7 then (0x3fc1f60db05dfe83ec1b60bbff07e83ec1b70007c83d81e80e806c01e2000f907b03d01d00b803c4001f20f40740360170078f807b83c81cc0d605b01dbf81ee0f2073035816c076ff07b835c16ffe0f907b82dffc1f20f706bff03c01de0ea07302b80ddfe0ef06782be000e106f03701b00d00507083781b80d806802800c10007083781b80d80500182000e106f03701a00a00304001c20de06c0340140060ff06f835c13fbe0d7067827ffc1be0d7067ff837c1b609fdf06d833c13ffe0df06d833f841be0cf04ff0837c1ae09fe106f835c19fc20df06d827f841be0db067fe03741b40d406602700b9fa0e106e8277f41ba0db04ef083741b609dfd07083741b7f40de06e036c19409a02d4041f20e106cfc03801b20d606a03200b1c00d906b035019009802c7c03641ac0d406402600b1c20d906b8267e41c20d906bf803801a20cc06402400a1c20d10678247b81bc0d0067832818c08eef067832c09fde0df067832f4419e08f027f7834419e04fdf068833c09fa20cf065813f6c19e0cb025ed833c19608bd7063821c08f9e0c7043811f5c19e0c7023eb833c18e08780030417c0bc05c02c01410106082c40830106082e4083820b90588106020c105e81070417a0b1020e082f417204180830417e041,0xeb20e830e540e250dce0d770d200cca0c740c450c160be70b910b620b0b0ab50a5e0a0709b009810952092308f408c5089608670838080907da07ab0755072606f706c806990643061305bd0567051104e204b3045d042e03d803a9037a034b031c02ed02be028f02600231020201d301a4014d011d00ed00be008e005f00300000) else (if page < 8 then (0x39415809001600439415009001400439413009000c0043f81ca07e002fc03940f0005f007281c000bca093002e5831c18204b0238107941c70e0718381cf06773c09dcb06572c095c706371c08dc106070408101040ff81fff40fbf607bf903cfb81dfbc0dfc2061df02fee8177640b3a2051bf01fde80f6ec07772039b3019d880c6bc05f5a02dab015d480a69c04f420219f00fcd806e5c02f2a01591008c68036240130107c83841830107e83841830107e83e41830107f83841830107f83e41830107f83f41830007f83e81ec0de05f01fa000ff07d03b81bc0be03f4001fe0f6077037817c07e8003f41f40f407603701790007e83e81e80ec06e01f2000fd07d03d01d80bc03e4001fa0f4076037017807cfe07e03ec1e40ea05d01ebf81f60f2075036817407a,0x94e091208d6089a086b083c080d07eb07a2077f07690753073d0727071106fb06e506cf06b906a3068e06790664064f063a0625061005fb05e605d105bc05a70592057d05680553053e0529051404ff04ea04d504c004ab04960481046c04570442042d03fd03cd039d036d033d030d02b6025f020801b1015a010300ac00560000) else (0x41408a005540295881e9f081e9f14ae06043001a950816040420013f81f80e503f01f3f81f00e503f01e3f01f00e503e01e3f81ca07e039fe03940f8073f807281e00e7fc0f007281f80e1f80f007281f00e1f00f007281e00e1e00e503981c3e01ca0e003c0183c01ca0e00380183e01ca07802af803940e0055f807283380f004efe07282e80fc03af807282e80f003af007282e80e003ae505d0154075fc0e505b01f806df00e505b01e006de00e505b01c006dca0b602a80dbf81ca0b403f00d3e01ca0b403c00d3c01ca0b403800d3f81ca0ae03f00bbe01ca0ae03c00bbc01ca0ae03800bb9415c0550177c03941580780167803941580700167f039415007e0147c03941500780147803941500700147e03940f8023f807281e0047e00e5038008f940aa023e505600b0047fc0e504f01f803df00e504f01e003de00e504f01c003dca09e02a807bf81ca09c03f0073e01ca09c03c0073c01ca09c0380073c01ca0980380063e01ca09303c7c03940f0013e504981cfc01ca0930387803940e0013e5049815794126023f807282400f0010f007282400e0010,0xce30cbf0c9a0c820c6a0c460c2e0c0a0bce0b920b560b270af80ac90a8d0a510a1509e609aa096e093f091008d40898085c082007f107b50779073d070e06d20696065a061e05e205a60577053b04ff04c30487044b041c03ed03be039c036d033102f502b9028a024e021201d6019a016b013c011a00eb00bc009a0078003c0000))) else (if page < 11 then (if page < 10 then (0x3581a77571a6e4e067013b4f1a2449ba70d0e24dd38689d34685126e9a343c980cc02668833989274319c4493a18ce7a10ce3240320091970c93968c8f920c6623bc90635c8c6338e817403ac6861f11be34310e3230fc6c0b601b62030588d71018370f182e3405a00d30617dc45f830bf3828bef1702b805d7e0bc622dbf05e5bec5e38b015802cbc85cf114de42e8de22e7c500a80145d02dd888ee716e4447738b771102880456e8b4a21fb745a7b705a587813c01eb4c593b48591b2457d10cd922bfd902bec3009800c57e2b4884ebe159c4275f0ad30902480255a0aab598aa7550a7e20baa8541aa420baa453f,0x786076e07560732070d06e806d006ab0693066f064a0625060d05f505d105b905a1057c0564054c0528050304eb04d304af048a0472045a0436041103f903e103bd0398038003680344031f030702ef02cb02a60281026902450220020801f001cc01b4019c0177015f0147012300fe00d900c1009d0085006d0048003000180000) else (0x2700b801ee009003c5802e1c00f1804e3005cc0171801e6007b003c600598016c00bc00b3f03f80fde48eff3e03f00f9df8ed73c03e00f1da8eaa2739c81e4072eac741138f563a1f5439f89c7aa1d067007801c3a11cb44d7d00e5626be7c729135f3e395cd40ea03572e38c899f961c5c4cfcb0e33ca8e2a267e507159981cc066e30705e2c703e28701e086ef130f04378f02377f00376cc00e00306f036d896f781b77771b644b7bb8db7bb0db32d03680b5b70d93b68d8a257db46c7db06c59581ac056d906b312aec63588957631acf621abc4abb10d632a03500a9ac8d3fac0d3624f,0x72e070e06ef06da06c506b2069f068d067a06680657064406320621061105ed05d505b1059905750550052c050704ef04ca04b2048e04690444041f040703e303be03990381035c03440320030802f002d802b3029b0283026b02470222020a01e501cd01b5019101790154013c0124010000db00b6009e00790061003d00250000)) else (if page < 12 then (0x6b824f6c1afd40da066032c11404ae606b032018e086023728217941abca0cde5064d5826c1175608d045cd82341178e097043e3822410f4e089043cb822410f2608b93043c5821fd81cfb81cfa81cec407203501980c8022d6023ce023e6067d6067f605b00ddb025806ee816c037ec0ba05bee05700bd7023805fb815c08f7c0ae047b205700bf702c815ec815c08fd40ab740ab640abb605bb6013e605bae013e6057b6057aa013e6055b6055ae055ba051026dd026812ec812408f44092047e5032d5002d5026d5024cd024cb015802e5806c0175806c017580340171c02e007,0x70f06fa06e5069c0653063e0629061405ff05dd05bb0599057705550533051104fc04e704d204be04aa0496044c04380424041003fc03db03ba0399037803570336031502f402d302b20291027d026902550240022c0218020401f001dc01c801b401a0018c016b014a0129010800f300df00cb00b700a300820061004100210000) else (0x8d02580f405e02ec1700b705602900d803c01800b405200ce8025a12b09342fc12808803f81f00ea07303941820b103e81e00e206e02f0140083d00e2a25a12b05f81fc0ea07302000fe07d037017807dd004b42560bf03f81f00ea07303941820b103e81e00e206e0368178083a702e00f807803941820b104001f40f006e0287f03f01f00f207803a81cc0e4f406082fc16a0b20520106f80fc04001fc0fa07402e0104077cb41e40ea03f81f40f77107c02e014009904001e40d006702080ec06e030014f4038a83a81cc071037813ef80fc04001f40f4079036010406bc107083781b00d00588182e00f004001f40e206e034013c09b2d09580fe05f027f4038b83a81cd7807c02000fa07903b0160082035f2627fefe27ded6279eae273a2049022810c08481008802400a0030012c60cb06381c80c8054025811c04401200249c2480e3815f9783c81d5d08e2e1c707c03c01d40e604001fc0fa07903b01d00e2049ec05802b41540a404673838d9c8cbb9c0cb7ca0a5f5072f68397a41cbca0a3f3072f583979c1cbf60db04dee836c137f60dd06dee836c197be0d7063ec835c12fee0d906bec835c18fe40da06b0350125b6093,0xdc00d000bf10b3d0a5509bb09580902089108450793073a06c90672060105c305910520050804f004d804c00484043a03af037e03590298024f02390221020901f401df01ca01b501a0018b01760161013f011d00fb00d900b700950073005100150000)))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<817 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<4880 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank) i else 0x1000000000000000000000000000000000000000000000000000000000000000001000000000000010000000000000198010100000000000001000000000001001220000001000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<4881 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<4881 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<4881 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<4881 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<4881 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<4881 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<4881 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<4881 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<4881 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<4881 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<4881 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<4881 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 49, refAt (768+i.val)<4881 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<817) : refAt i<4881 ∧ rawSeed i=rootMask (refAt i) := by
  by_cases he0_6 : i<384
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
theorem seedOk (f : Nat → Bool) (h : ∀ j<4881, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<817) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<4881, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<817
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5170008c14540023050d0008c1404002304ff0008c11840023046d0008c11bc0023020d0008c1884002305f30008c17c4002305930008c0044010f003d0043c0fa4010f04fb0043c18a4010f03e10043c0f8c010f05950043c0c4c010f03150043c1394010f05110043c18dc010f04eb0043c16fc010f01090043c041c010f057b0043c13dc010f06350043c13bc010f01730043c06cc010f01850043c166c010f05d50043c073c010f01f10043c082c010f01dd0043c0784010f00cd00d8400f60be6003d82f8800f6024a003d8094800f609de003d8272800f609ee04ea8008c195c002305f50008c1164002305050008c156c0023063b0008c119c002305570008c15640023054f0008c190c002305330008c14ac0023051f0008c14540023050d0008c13fc002304f50008c17dc002303f70008c11cc002304750008c186c002304290008c12a4002304110008c103c0023048d0008c17c400230011001ec0fac007b0455001ec18a4007b03e1001ec0f8c007b0105001ec0404007b00fb001ec1444007b04e5001ec0c5c007b04ed001ec11dc007b0627001ec11f4007b04e3001ec1214007b04dd001ec122c007b04d5001ec124c007b04cd001ec1264007b04c5001ec127c007b04bd001ec1294007b04b50257400460cae00118236800460ab60011831d8004608ce001182ab800460ab2001182a7800460022003d82fa800f608b2003d8282800f60c36003d8214800f60952003d8208800f6081e003d8246800f60bee003d81fb800f608e6003d823a800f608f2003d8240800f60912003d8248800f6092e003d824e800f60946003d8256800f60966003d825d800f60986003d8265800f609a6003d826d800f609c2003d8312800f60112003d827e800f60a12003d8289800f60a3a003d8294800f60a62003d8321800f60a66003d8295800f60a3e003d828a800f60a1a003d827f800f608c2003d8237800f6041a003d8311800f60c3a003d82f9800f60be2003d8043800f60cba003d80fc800f603f6003d8103800f60416003d806b800f6086a003d806f800f60136003d8052800f6014e003d8074800f601d6003d821d800f6085e003d8201800f60526003d811c800f608a2003d80e9800f601c6003d80ee800f601ca003d8277800f609ee003d8274800f60c4e003d8271800f609ba003d826a800f6099a003d8262800f6097a003d825a800f6095e003d8252800f6093e003d824c800f60926003d8245800f6090e003d801e80546045a0151831b8054604420151814180a3a007b0293001ec1144007b0435001ec188c007b061f001ec18ac007b029d001ec0ecc007b0295001ec0b74007b00bd001ec11fc007b003d020b40396080600e580a78039602a200e5822e80396082e00e5813f80396065600e581178092a01c704510071c074c01c7042f0071c10ec01c705f50071c116401c705050071c186c01c704290071c12a401c704110071c103c01c7048d0071c17dc01c703f70071c11cc01c704750071c11e401c704810071c122401c704910071c125c01c7049d0071c128c01c704ad0071c12cc01c704bb0071c130c01c704cb0071c134c01c704db0071c138401c706250071c022401c704fd0071c142401c705130071c147401c705290071c14c401c706430071c14cc01c7052b0071c147c01c705150071c143401c704ff0071c188c01c706210071c17cc01c701810071c061401c705430071c13bc01c705490071c13dc01c7053b0071c13a401c705370071c189c01c704e30071c137401c704d50071c133401c704c50071c12f401c704b70071c069401c704490071c06f401c700bf0071c0eec01c700a90071c110401c702db0071c0b1c057500bf805f8038e015a00e381d98038e075e02a8806fc067401bf019b006fc060401bf0185006fc150c01bf04ef006fc152401bf04f7006fc14ec01bf04eb006fc14dc01bf017902724035e014200d780c380672010f04610043c0834010f00d70043c037c010f00e50043c021c01c704510071c10ec01c701a70071c0a4c01c7018700ce4022609ce008982f9802260be2008982788022609e6008982758022609de008982c581392010f04110043c188c010f061d0043c035c010f00db0043c037c010f00e10043c038c010f00e50043c1144010f04490043c10ec010f041f0043c0a4c010f01870043c021c011300890121c019c0487042f0121c0a04048702c10148402260c46008983108022608820089815b8022605a60089815f80aea010f03b50043c090c010f061b0043c17dc010f05f50043c0224010f0087013bc0ecc04ef0583013bc0e8404ef02a9013bc0a9c04ef0287013bc18dc04ef026b013bc08a404ef0319013bc0c9404ef0603013bc096c04ed0293831180a4e0c3e0293821a80a4e05aa0293814980a7a034b062300d2c1874034b04b100d2c0a04034b02c101484068e0c4601a383108068e099201a3815b8068e05a601a3815f80aea0023061b0008c10a4002304a90008c10440023040f0008c1234002305f70008c0fdc002304730008c11d4002304790008c1204002304890008c1244002304970008c1274002304a30008c12b4002304b30008c12ec002304c30008c132c002304d30008c136c002304e10008c1894002305f50008c1164002305050008c190c002305330008c14ac0023051f0008c14540023050d0008c13fc002304f50008c11840023046f0008c0834002306230008c1884002305f30008c17c4002303b90008c0c14002303090008c1964002301a30008c0694002301a70008c081c0023065b0008c197c002304ef0008c162c002304e50008c13ac002304ed0008c13c4002306270008c13f4002304e30008c1424002304dd0008c137c002305130008c1354002304d70008c1474002304cd0008c133c002305290008c131c002305310008c1974002300d70008c036c002300df0008c038c002304d90008c1344002304c10008c0aac002302ad0008c0abc002304350008c10bc002304030008c00440cc1) (ReplayFast.packedGroup 3 0x11826d8004609c2001183128004601120011827e800460a120011828b800460a2a00118286800460a0200118237800460022008783228021e07d20087827d8021e0c52008781f08021e07c6008782de8021e062605108008c156c0023063b0008c195c002304670008c155c002305590008c153c002306430008c14cc0023052b0008c147c002305f50008c1164002305050008c186c002304290008c12a4002304110008c103c0023048d0008c17dc002303f70008c11cc002304750008c11e4002304810008c1224002304910008c125c0023049d0008c128c002304ad0008c12cc002304bb0008c130c002304cb0008c134c002304db0008c1384002306250008c0224002304fd0008c14240023))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1182ac800460a9e00118321800460a6600118295800460a3e001182fa8004608b200118282800460c36001182148004609520011820880046081e00118246800460bee001181fb8004608e60011823a8004608f2001182408004609120011824880046092e0011824e800460946001182568004609660011825d800460986001182658004609a6) (ReplayFast.packedGroup 0 0x460ab60011831d800460cae00118233800460aae))))
def a0 : List (Nat × Nat) := [(8,0x25a07f03f01f00f207803a81cc0c105f01e00dc041), (30,0xd3867107281c40a204f), (68,0x1a68ce20e5), (95,0x13a09b02f81740b605802bc11c07a03b00f807803b01c00dc06402e), (107,0x17007802000fa071037014008202d), (111,0x3a01c54d386710b803c01d40e6066032010007d03881b80a0030), (209,0x4680e506082ec16e034), (210,0x8a01ca0c105b82c015e028)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xcd004ec040c013b0543004ec14dc013b0549029d401be0c9a006f8232801be031e006f80c9801be0a86006f829b801be0a92053a8034c0bf400d302fb0034c147400d305290034c14c400d302150034c0f0c00d306230034c187400d3006d0034c119400d300df0034c06a400d301ab0034c01a400df04310037c0a4400df028d0037c0ebc00df05e50037c11dc00df009d0037c10f400df009b0037402760786009d8311802760c42009d81748027605c6009d8177802760896009d8229802760842009d805a80276005a009d8057802760776009d8054802760caa04428037c10f400df001b0046401a60352006981e1801a6014a00698037801a6087a0069800d801a6011e00698046801a600d2009d8035802760896009d823b8027605c2009d82ee8027608a6009d8040811fa00df00a50037c02e400df017d0037c079400df01ad0037c0bfc00df02fb0037c0be400df02150037c0f0c00df06230037c188400df02e90037c0b8c00df02ef0037c112c00df04530037c108400df00cb0037c03d400df00550037c015c00df04190037c125400df064f0037c14dc00df053b0037c152400df05430037c060400df01d50037c192c00df04430037c09440571006d817e801b605f6006d8084801b60c4e006d8271801b609ba006d826a801b6099a006d8262801b6097a006d825b801b60a3a006d8294801b60a62006d8321801b60a66006d8295801b60a42006d810a801b60786006d8311801b60c42006d8322801b60cba006d80fb801b603f2006d80fd801b603fa006d8103801b601be006d804e801b6003e006d8174801b605c6006d8177801b6088e006d8227801b6083a006d805a801b60372006d8065801b601ea006d802b801b600b2006d824a801b60802006d80a6801b600da006f8056801be0776006f8054801be0caa043e8036c0b8c00db044f0036c0ba400db04470036c01bc00db006d008ac14dc022b0477008ac14ec022b05dd008ac1524022b047f008ac150c022b0085008a4007e0786001f83118007e0c3a001f821c8007e0036001f80468007e02a2001f81d78007e0522042c800dc006c003f001f00bcc11fc02f305dd023b405460872015181e180546011e015180468054600d20151803580546088e0151823b8054605c2015182ee80546089e01518040811fa029b062300a6c1874029b042d00a6c088c0519009d817e8027605f6009d81e1802760c46009d830e8027601d6009d80a680276012a009d804e80546013e0151821c80546085a015180d2805460802015181778054605220151814680546088e0151820e80546075e01518141805460446015180dc8054601560151823b80546004e041280a6c03a4029b02fd00a6c0bec029b02f900a6c0f0c029b062300a6c187c029b061d00a6c186c029b05f700a6c10cc029b029f00a6c0a74029b03b300a6c17b4029b063700a6c11fc029b011500a6c10e4029b009700a6c006c029b042d00a6c022c029b02850148404560786011581718045605de0115822780456083a011580e980456007e00bc806fc0bf401bf02fb006fc0be401bf04b3006fc12ec01bf04c3006fc132c01bf04d3006fc136c01bf04e1006fc189401bf0109006fc189c01bf04e3006fc137401bf04d5006fc133401bf05f3006fc17c401bf003d006fc035c01bf00df008ac026c022b00a5007d4042609ea010982f9804260be2010982748042609da0109827b8042609ca010982c5813ba01f704b3007dc12ec01f70623007dc187c01f7061d007dc131401f704c7007dc12f401f704bf007dc130401f704b7007dc12e401f704b1007dc0a7c01f702a101484021e030a008780a680772002306570008c186c002305f70008c17d4002305930008c11b40023046f0008c156c002303f70008c103c002304110008c10a4002304590008c1184002304670008c18ec002304730008c1234002304a90008c1414002305570008c11d4002305590008c11e40023054f0008c1204002306430008c1224002305330008c12440023052b0008c125c0023051f0008c1274002305150008c128c0023050d0008c12b4002304ff0008c12cc002304f50008c12ec002304c30008c132c002304d30008c136c002304e10008c1894002300890008c13f4002305010008c1424002305130008c1474002305290008c14c4002305170008c1484002300870008c038c002303df0008c041c002303dd0008c03ec0021010781f48041e09f6010783148041e07c2010781f18041e06260107818a8041e0a22010783188041e0212010782768041e08ee010783138041e08fa010782718041e090a0107826e8041e09160107826a8041e0926010782668041e0932010782628041e093e0107825e8041e094a0107825a812ba01f70593007dc0fdc01f7040f007dc10a401f70459007dc119c01f705f5007dc141401f70643007dc14cc01f7052b007dc147c01f70515007dc143401f7061b007dc12a401f70411007dc123401f705f7007dc11cc01f70475007dc11e401f70481007dc122401f70491007dc125c01f7049d007dc128c01f704ad007dc12cc01f704bb007dc130c01f704cb007dc134c01f704db007dc138401f70625007dc022401f70501007dc13f401f70509007dc145c01f70513007dc148401f700e3007dc0f7c01f702fd007dc0bec01f702f9007dc0f0c01f7046f007dc118401f7051d007dc14a401f70531007dc021c01f704ff007dc083401f70623007dc187c01f7061d007dc17cc01f705f1007dc00f401f70645007dc197401f70207007dc035c01f700df007dc10d401f7009b007dc029401f7029f007dc10ec01f7042f007dc0a84052100e581f08039607c600e5808380396062605108071c0fb401c703ef0071c0f8401c703e30071c0f9401c703e70071c18cc01c700cd0071c175401c701030071c041c01c704fb0071c0c4c0a2100cd81f38033607ca00cd808980336022a00cd827d803360636051a8043c0624010f018b0043c150c010f05370043c15240a75) (ReplayFast.packedGroup 3 0x65c8057c1204015f04830057c11e4015f04750057c11cc015f05650057c159c015f04770057c177408fd00ad8084802b60c4e00ad8271802b609ba00ad826a802b6099a00ad8262802b6097a00ad825a802b6095e00ad8252802b6093e00ad824c802b6092600ad8245802b6090a00ad828e802b60a5200ad8298802b600de00ad8321802b60a6600ad8295802b60a4200ad81e1802b60bee00ad823d802b608fa00ad8240802b608ea00ad8244802b608e600ad8248802b607ea00ad81fc802b6092e00ad8322802b60cba00ad824e802b6040e00ad8251802b601be04ac804ec1474013b0529004ec14c4013b0643004ec14cc013b052b004ec1484013b03ed004ec0fbc013b03e1004ec0f8c013b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x698294801a60a6200698037801a60c8600698299801a60a5600698290801a6042a006981e1801a60bee00698246801a6092600698245801a6015a00698057801a6091200698248801a6092e0069824d801a6093a00698251801a6095a006980348037e090e00df823c8037e08ea00df82398037e07ea00df81fc8037e01be0115832280456040e) (ReplayFast.packedGroup 1 0x698084801a60c4e00698271801a609ba0069826a801a6099a00698262801a6097a0069825a801a6095e00698252801a6093e0069824c801a60a3a))))
def a1 : List (Nat × Nat) := [(8,0x7f03f01f00f207803a81cc078), (13,0x20a103013c05e00f), (15,0x41420609703c01ca0c105f82e01600ae03801b809e030), (52,0x3a01b64d3825611183f81f80f807803a81cc0e506082fc12407d03c813c082012), (54,0xe806d934e173c4ac21810508181fc0f007503981ca0c105f82480fe07d03c81b809e041), (55,0x74038a83f81e00ea07303940de04f), (67,0x17c07e02000fa07a038816c09a03c), (78,0x1d00db224e0e003a81cc04f), (87,0x154840c084), (102,0x12d093839606b), (113,0x4b425612707000e406402a0088024004), (114,0x12b071c19e067), (125,0xc185cf07282fc1780b805800b8058028), (131,0x1a20a56256127088c42604e), (132,0x1a70ce60e5)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x14f80bb8053e0792014f82728053e0a6e014f82768053e0a82014f829f8053e0a6a014f82a58053e0a5a014f82978053e0a86014f82918053e0a32014f82878053e0a06014f827c8053e09de014f82cc8053e029e01cf80bf8073e0a4e01cf81d98073e068e01cf814f8073e06be01cf819580ffa020303e10080c040407c501bd81f6806f6035201bd81f0806f607c601bd8088806f6020201bd828d806f60bfa051080d9c02b40367054f00d9c0f0c0367018f00d9c12cc036704bb00d9c130c036704cb00d9c134c036704db00d9c13840367062500d9c17cc036705f100d9c04240367062700d9c138c036704dd00d9c1354036704cd00d9c06cc037b051b00dec17f4037b051100dec169c037b055700dec18e4037b055900dec1554037b055d00dec1534037b056100dec18f4037b021900dec00f4037b063f00dec157c037b056300dec0634037b064500dec06dc037b01e900dec081c037b00d700dec064c037b01a700dec0be4037b03df00dec0fb4037b03e100dec040407c501b38084806ce0c4e01b38271806ce09ba01b3826a806ce099a01b382a7806ce078601b380c7806ce096601b3825d806ce098601b38265806ce09a601b3826d806ce09c201b38312806ce0be601b382f8806ce0b5601b382ab806ce0c7201b382ac806ce0aaa01b382ae806ce0a9a01b382b0806ce0c7a01b3810c806ce0c7e01b382af806ce0ac601b380e8806ce031a01b38322806ce03d601b38103806ce022201b380d4806ce07be01b3817c806ce05f601b3817e806ce014201b3801e8064a031f018900c7c125c031f049d00c7c128c031f061b00c7c17dc031f04ad00c7c063c036704a900d9c11d40367056b0239406c60c3601b182fb806c607c201b181f1806c6062e01b18302806c60c1601b1831b806c6035a01b180c3806c6019e01b1806b806c603ba01b181e2806c6025601b181e4806c606ca052680d6c0624035b049700d6c1274035b04a300d6c186c035b01ab00d6c12e4035b042300d6c12fc035b04a900d6c12cc095901ab8311806ae0c3e01ab814f806ae0bda029c80d4c0fbc07d9011181f280446022203e680d3c1314034f04bd00d3c12dc034f00a500d3c12c4034f04b300d3c12ec034f04c700d3c026c034f04c100d3c0ee4034f04bf00d3c12e4034f062300d3c187c034f061d00d3c186c034f05f700d3c0a7c034f00a100d3c0a84034f029500d3c0bec034f028f00d3c18dc034f03df00d3c179c034f03e301f64064e0336019380ce8064e02f6019380c28064e09ca019382778064e09ee04ea807dc167401f7059f007dc144401f705fd028d401a60bea00698321801a60a6600698295801a60a3e0069828a801a600d200fb827f803ee0a0e00fb8286803ee0a2600fb8282803ee0a4200fb82ce803ee0b3e00fb8288803ee0bfa051a8034c190c00d305330034c14ac00d3051f0034c145400d303c30034c062400d304970034c127400d304a30034c186c00d305f50034c17cc00d305f10034c042400d306270034c138c00d304dd0034c135400d304cd0034c054400d305050034c143400d301930034c12a400d304ad0034c12cc00d304bb0034c130c00d304cb0034c134c00d304db0034c138400d306250034c022400d304fd0034c140400d305090034c144c00d3051d0034c148400d30069007dc027401f70529007dc11c401f70463007dc0f7c01f70531007dc084401f7018d007dc191401f7003d007dc0be401f702fb007dc0bf401f700a1007dc060c01f70207007dc066c01f700fb00d3c05ec034f04ef00d3c1394034f04f702754060e03d6018380f48060e036a018380db8060e0a6e018382888060e0a76018382fe8060e0a920183828d8060e03ae0542807dc066c01f7019d007dc05dc01f70183007dc14dc01f70543007dc15240a7500a1804d80286014200fb8052803ea032705f500c9c05440327050500c9c17dc0327056b00c9c10ac0327047300c9c01a40327047500c9c144c0327018f00c9c1424032704b300c9c13f4032704bb00c9c0224032704c300c9c1894032704cb00c9c1384032704db0269405460c36015182128054602a204a880c7c11e4031f018900c7c125c031f049d00c7c128c031f061b00c7c12ac031f04ad00c7c1294031f04a900c7c127c031f057100c7c15d4031f057700c7c1014031f049900c7c1234031f049300c7c122c031f048500c7c121c031f047d00c7c11fc031f05dd023b406260bee018980c48063e0bba018f82ef8063e0316018f823c8063e08f6018f823a8063e015e018f82398063e0912018f82b48063e0922048c80c5c123c0317048b00c5c12040317048700c5c12240317047f00c5c1244031705730246405460be2015182c68054602a204e480c4c17dc0313017900c4c11d40313047300c4c15940313056900c4c0fcc0313047700c4c12340313047b00c4c1244031304890240405e6091e01798245805e6090a0179823c805e608fa01798240805e6090e0179823b805e60912017982b6805e60ade01798248805e608fe017982f08123202a305f700a8c17cc02a3058f00a8c164402a305a300a8c101c02a304ef00a8c11cc02a3048d00a8c13dc02a3047500a8c13ac02a3047900a8c189402a3048100a8c138402a3048900a8c136c02a3049100a8c134c02a3049700a8c132c02a3049d00a8c130c02a304a300a8c12ec02a304b302564053607ca014d81f880f9a022703ed0089c0fbc022703e10089c0f8c022703e50089c0f9c022701030089c044c029b053700a6c150c029b0549029d401a60c8600698299801a60a560069830d801a60a3a00698290801a60a5200698298801a6015a0069806f801a6022a00698254801a600d2014d81ef8053607da014d81f78053607c2014d81f18053607ca014d81f3805360202014d8088805360a22014d82fe8146a022b05d1008ac174c022b0537008ac150c022b0549029d4037e0b5200df82d68037e0a2200df82fe8146a015b05ff0056c1804015b05110056c16940a35) (ReplayFast.packedGroup 3 0x17700e7c0604039f053700e7c150c039f054b029f4053e036e014f82d38053e0aae014f831c8053e0aa6014f810a8053e01ae014f81808053e05fe014f817e8053e05f2014f82958053e0a66014f80c78053e0be6014f82f88053e0c5e014f80538053e034e014f80748053e01d6014f82668053e09aa014f826e8053e09c6014f83138053e039e014f80d08053e029e01d580bb807560ca201d5829f814da039f018100e7c0614039f019900e7c150c039f04ef00e7c070c039f054b00e7c04ec039f053d00e7c1394039f053500e7c13b4039f052d00e7c13e4039f052300e7c140c039f051902874053e0a56014f82998053e0c46014f830f8053e0be6014f82f88053e0342014f80ee8053e02f6))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4ff00a7c1434029f051500a7c147c029f052b00a7c14cc029f00ad00a7c153c029f03c300a7c17f4029f051100a7c169c029f055700a7c18e4029f055900a7c154c029f055d00a7c1584029f063f00a7c158c029f064500a7c06dc029f01e900a7c0814029f020900a7c082c029f010100a7c18a4029f03eb00a7c053c039f019b00e7c0674039f) (ReplayFast.packedGroup 1 0x29f001100a7c0854029f01bd00a7c0f7c029f065700a7c17d4029f00fb00a7c1414029f006900a7c06cc029f))))
def a2 : List (Nat × Nat) := [(52,0x74012b03f81f80f807803a81cc0e505f81e409e041), (80,0xc185cf07282fc1780b805801c4082031), (86,0x9684ac093), (111,0x9684ac013), (125,0x9684ac055), (128,0x71c0ae04f), (136,0x72c0b604f), (137,0xe807150e003a81cc04f), (138,0x74038a83a81cc023), (166,0x1cb063830408e041), (167,0x4b42560b803f81f80f807903c01d40e606d82fc0fa071037014009e041), (168,0x1a701ca055), (188,0x15f0a56086), (193,0xe8071512d09582fc0fe075039810007f03c81b80bc03e), (196,0xaf80e5), (197,0x2be14fc12408a), (199,0xb9c0e5), (201,0x69c33885c01e00cc06402000fa07903881b80a0030), (211,0xc185cf07282fc178092038810406202c), (212,0x3941c0), (213,0x1ca0bc05802b411602c), (214,0xbf00e505e02c011602c), (216,0x5f8130071c2f817008003f01e00e506b82f01600a004902000fa07a03881b809e041), (217,0x74134e09684ac0fe07e03c81e00e505f81e409e041), (222,0x12d095838004f)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x12b829f804ae0a6e012b80da804aa0217020b0085c081c021702050085c08540217018f0085c12cc021704bb0085c130c021704cb0085c134c021704db0085c1384021706250085c188c0217061f0085c17d4021705f30085c17c4021701810085c04bc021705050085c1434021704ff0085c04240217003d0085c064c021706270085c035c021701a10085c138c0217017b0085c1374021704e50085c1354021703b90085c13ac021704cd0085c13dc021704c50085c13bc021704bf0085c042c027704b9009dc0f940277017f009dc06a4027703b3009dc0f7c027702f9014f404be0b66012f82da80782025702090095c081c025702150095c063c025704b30095c12ec025704c30095c132c025704d30095c136c025704e10095c1894025705f50095c17cc025701770095c191c025704ef0095c040c025703ed0095c0f7c0257012b0097c00f4025f04ff0097c1434025f05050097c16c4025f05b500e4404ae0412012b8103804ae042a012b806b804ae0336012b8094804ae01d601c28081c0f840207010301f1404a6031e01298259804a6097601298261804a6099601298269804a609b601298270804a60c4a012982fa804a60be2012982d8804a60a0a01298286804a609fe01298084804a609ee01298313804a609d601298271804a609ca0129826e804a60276012982cb804a609aa01298288804a607c201298266804a60bfe012981f6804a6034e0129817c80f7a024b02090092c081c024b02150092c063c024b04b30092c12ec024b04c30092c132c024b04d30092c136c024b04e10092c1894024b05f50092c17cc024b05f10092c1944024b053f0092c14dc024b01770092c06d4024b06470092c13bc024b01250094c0724025301c70094c16c4025305050094c1434025304ff0094c00f4025304f70094c064c025304eb0094c03ac025304e50094c0f7c0253062d01f640496031e0125825980496097601258261804960996012582698049609b601258270804960c4a012582fa804960b6a012580ed804960a0a012580d0804960a1a0125827f800f2014b06570052c0044014b00690052c153c014b00e90052c155c014b06390052c1564014b05550052c1574014b05610052c18f4014b063f0052c158c014b054d0052c0634014b055f0052c0044014b02150052c195c014b00690052c03a4014b05570052c18e4014b05550052c1534014b054f0052c1564014b055d0052c1584014b063f0052c158c014b06450052c17d4014b00fb0052c1414014b01b30052c13fc014b050d0052c1454014b051f0052c14ac014b05330052c0f0c014b00cf0052c081c014900cf80f58033e03d200cf83288033e036a00cf829f814da014b00110052c0854014b06570052c01a4014b054f0052c03a4014b05570052c1564014b055d0052c1584014b063f0052c158c014b06450052c18e4014b05530052c17d4014b00fb0052c1414014b00a70052c14d4014b052d0052c148c014b05190052c143c014b05030052c06cc014b04ff0052c1434014b05150052c147c014b052f0052c06f4014b03df0052c0c04014b02ff0052c0bf4014b02fb0052c0be4014b052b0052c14cc014b00ad0052c0f0c014b018f0052c12cc014b04bb0052c130c014b06230052c1874014b061b0052c17dc014b05f30052c17c4014b00a50067c0f14019f01250067c04a4019f012b0067c04bc019f04ef0067c1394019f05270067c13e4019f04ed0067c189c019f04e30067c1374019f04d50067c1334019f04cf0067c1314019f00a10067c12f4019f04bf0067c12dc019f01750067c180c019f051b0067c0744019f01eb0067c0824019f020b0067c06c4019f06290067c0fac019f034b0067c0d74019f035f0067c0f1c019f03310067c0f24019f03450067c061c019f017d0067c065c019f04b10067c053c019f01dd0067c0a44019f00cf00cec1794033b01ad031b4061e042a018783118061e0c3e018780cf8061e0302018780c3806760a86019d825c806760a96019d814e806760a7e019d8117806760a6e019d81fd80676036a019d805d8070a02eb021500bac188c02eb062100bac17d402eb05f100bac17f402eb051100bac040402eb01b700bac18a402eb01e900bac0fac02eb020900bac0d1c02eb035d00bac0f1c02eb033300bac190402eb04c900bac0ae402eb026100bac053c02eb017d00bac02e40385014f83118053e0c3a014f8146812c201d305a70074c16ac01d305110074c17f40a3500a783178029e0a7a00a782a08029e0a6e00a782e68029e0b9e00a782a18029e0aae00a782a58029e0c7205528052c0044014b02150052c06f4014b03df0052c0c04014b02ff0052c0bf4014b02fb0052c0be4014b06570052c17d4014b00fb0052c1414014b00690052c06cc014b04ff0052c1434014b05150052c147c014b052b0052c14cc014b00ad0052c153c014b03c30052c063c014b05f30052c17c4014b062f0052c035c014b014f0052c180c014b051b0052c16ac014b05570052c18e4014b05590052c154c014b055d0052c1584014b063f0052c158c014b06450052c0744014b01eb0052c080c014b02090052c082c014b019b0052c0294014f00a70074c069c01d300e900bac03ac02eb04cd00bac021c02eb04d500bac13bc02eb04dd00bac138c02eb062700bac05d4033b01a100cec05ec033b017700cec1394033b053700cec13b4033b054100cec13e4033b053500cec140c033b052d00cec143c033b0523028c405d60a5601758299805d60c460175830e805d60be2017580c0805d60332017582a1805d60a960175829e805d60a7e0175829a805d60a6e01758296805d60a5e017580da805d60a46017580e1805d60a32017581e3805d60a1e01758281805d609f201758276805d609ca017582cb805d6027e017581f0805d602ea019d8293806760c52019d81d78067607d6019d8148806760696019d81fe806760656035c80cdc066c033b019d00e7c05dc039f018100e7c14dc039f054300e7c152c0a7d) (ReplayFast.packedGroup 3 0x4cd004dc1314013704bd004dc12d4013704af004dc12940137049f004dc126401370493004dc122c01370485004dc121c0137047d004dc026c025701ef0095c074c025706510095c13640257053f0095c0b94025705370095c0f7c0257010301f64026e0b6a009b82d98026e042a009b81e18026e036a009b80dc8026e0a6e009b82228026e0a7e009b817b8026e05ea009b82a58026e086e009b82268026e0a86009b804d804ae0036012b8041804ae0ca6012b80f18023a024b018f0092c12cc024b04bb0092c130c024b04cb0092c134c024b04db0092c1384024b06250092c0224024b04fd0092c17d4024b05070092c1424024b04ff0092c05440a09010b80928042e0216012b82a1804ae0a96))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xcf004dc05740137018f004dc12cc013704bb004dc130c013704cb004dc134c0137061b004dc17dc013705f3004dc17c40137058d004dc163c01370591004dc168c01370425004dc106c013704e5004dc13bc01370473004dc1234013704a9004dc13e401370475004dc13b401370479004dc189c013704e3004dc1374013704df004dc13540137) (ReplayFast.packedGroup 0 0x13703c3004dc08540137))))
def a3 : List (Nat × Nat) := [(77,0x3a11c5cd3c17e07f03f01e40ea073039417e09203f81f40f2071037015409e041), (82,0x12d09581fc0fc07c03c81e00ea07302fc09e041), (83,0x38c83c81d40e6), (103,0x7170bf03f81e40ea07302000fe07d03c81b80bc03e), (116,0x9684ac073), (129,0x71c0ce04f), (133,0x3a11c5cd8c2560bf83f01f00f207803a81cc0e505f81fc0fa07903881b809e041), (146,0xd880e5), (148,0x1b184ac24d07282fc0f207102c810406202c), (167,0x4500e505c02c0110028), (205,0x74238b85c01e00ea07302000fa07903881b80a0030)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x12f8084804be0c4e012f8271804be09ba012f826a804be099a012f8262804be097a012f825a804be095e012f8252804be093e012f824c804be0926012f8245804be090a012f823e804be08f2012f8243804be0a42012f822f804be0aae012f828e804be0a52012f8298804be00d2012f82a6804be0aa2012f82ac804be0aba012f831e804be0c42012f830f804be0276012f8232804be023e012f8322804be02b2012f822d804be0216012f80978057605f2015d817d805760602015d817780576003e015d80fb8057603d6015d832e8057607aa015d81c38157a02b3061500acc185c02b3040900acc102c02b3048d00acc186c02b3042700acc12a402b305f700acc0fd402b3047300acc11d402b305f500acc115c02b3050500acc186402b300a500acc190c02b3053300acc14ac02b3051f00acc145402b3050d00acc13fc02b304f500acc049402b3051700acc063c02b304b300acc12ec02b304c300acc132c02b304d300acc136c02b304e100acc189402b3008900acc140402b3010700acc144c02b3009d00acc0f7402b3005f00acc018c02b3041500acc104c02b3022b00acc087c0c6d013b820e804ee0c2a013b830b804ee0812013b8205804ee091a013b830d804ee084e013b8254804ee0bee013b81fa804ee08e6013b823a804ee0bea013b822b804ee0a0a013b830c804ee014a013b8321804ee0a66013b8295804ee0a3e013b828a804ee0a1a013b827f804ee09ea013b8092804ee0a2e013b80c7804ee0966013b825d804ee0986013b8265804ee09a6013b826d804ee09c2013b8312804ee0112013b8280804ee020e013b8289804ee013a013b81ef804ee05e6013b8097804ee06aa013b81ad8180a025f041d0097c102c025f061b0097c17dc025f02790097c04a4025f05e30097c17ac0c6d012b830a804ae0c2e012b8204804ae0816012b8246804ae0c36012b8213804ae0952012b82fb804ae07ea012b8239804ae08ea012b82fa804ae08ae012b8282804ae0c32012b8052804ae0c86012b8299804ae0a56012b828f804ae0a2a012b8286804ae09fe012b827a804ae024a012b828b804ae031e012b8259804ae0976012b8261804ae0996012b8269804ae09b6012b8270804ae0c4a012b8044804ae0a02012b8083804ae0a26012b804e804ae07ba012b802b804ae00aa012b8209804ae082a012b810f804ae045606368094c09ec08390095812581002010705f70041c0fd4010704730041c11d4010704090041c102c0107048d0041c186c010704270041c12a4010705f50041c115c010705050041c190c010705330041c14ac0107051f0041c14540107050d0041c13fc010701090041c189c010704e30041c1374010704d50041c1334010704c50041c12f4010704b50041c12bc010704a50041c127c010704990041c124c0107048b0041c12140107047d0041c11e4010704870041c13d4010701250041c145c0107018f0041c12cc010704bb0041c130c010704cb0041c134c010704db0041c1384010706250041c0224010705010041c041c010705130041c0274010703df0041c0f740107051d0041c14a4010705310041c10e40107001b0041c022c0107008f0041c023401070083004ac0204012b0543004ac11fc012b0549004ac1774012b053b004ac11dc012b0075029b4022e0872008b82058022e0c46008b830f8022e0c3a008b830d8022e0bee008b804b8022e012a008b804c8022e085a008b82198022e0802008b81608022e051a008b81488022e0442008b81d78022e0c6e008b8045804a6045a012981d9818aa00e7008f0039c023400e700830039c020400e700710039c01cc025305d50094c05cc0c69011f80928047e0a26011f828e8047e0a52011f82988047e00de011f80c680292023301ed008cc047c03dd010b81a48042e069a0602804dc188c0137061f004dc0a540137022d03154005e0c36001782fb8005e04620017811a818da002b0015000bc005c0137047f004dc177408ed0069829c801a60a8a006982a3801a60a76006982a1801a60b9a05368008c004400d306570034c01a40137054f004dc033c0137009b0085c157c021704690085c18f4021705570085c15740ab100cf82b18033e08d600cf831f8033e0aae00cf82b08033e0aba0558804dc195c01370011004dc01a4013700a5004dc0634013500a5822f802960a9a00a582ab802960c720554804dc004401370215004dc029c01370535004dc14b4013700a5004dc149401370515004dc0f0c01370657004dc063c013704b3004dc12ec013704c3004dc132c013704d3004dc136c013704e1004dc1894013705f5004dc17cc013705f1004dc026c019f05530067c18e4019f05570067c1684019f05d70067c1764019f05db0067c1034019f05050067c07bc019f050d0067c081c019f02090067c082c019f04ff0067c0424019f003d0067c189c019f01930067c035c019f04e30067c1374019f04d50067c1334019f01a70067c0f04019f01df0067c0614019f01990067c13bc019f012900e44026e0022009b810a8026e014a009b832b8026e024a009b82898026e0a42009b82958026e0a66009b80538026e0a6a009b82968026e0a4a009b828a8026e0a16009b82818026e0786009b80c78026e0966009b825d8026e0986009b82658026e09a6009b80c48026e092e009b824e8026e0c36009b82fa8026e0216009b80678026e02b2009b80ae8026e0a22009b82ff8026e013601198282804660a1a0119827f804660212011983138046609c60119826e8046609be0119826a8046609ae0119826680466098a0119825e80466096a011980958046603de011980da8046603720119829b8046609a20119829f804660a96011982a1804660ba60119825480466095e01198253804660942011981758046607be011981f6804660352011981f080466023203e48095c074c025706510095c13640257053f0095c14dc025705d10095c040c025704a90095c0fb4025704af0095c0f7c025704a70095c0b940941) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x12f8295804be0a3e012f828b804be0812012f8205804be091a012f830d804be084e012f8254804be0bee012f81fa804be08e6012f823a804be0bea012f822b804be0a0a012f828a804be0a1a012f827f804be09ea012f80c7804be0966012f825d804be0986012f8265804be09a6012f826d804be09c2012f8312804be0112012f8280804be020e012f8084804be0c4e012f8271804be09ba012f826a804be099a012f8262804be097a012f825a804be095e012f8252804be093e012f824c804be0926012f8245804be090a012f823e804be020a012f8314804be07d6012f8289804be013a012f81ef804be07ba012f8122804be063e012f8195804be08b6012f802f804be00c6012f802d804be082a012f8209804be083a012f8115804be0c6e012f8129804be04f2012f813e804be05f6012f813880992020b03e10082c0f8c020b01010082c0414025f05110097c0c5c08ed00f3820e803ce0c2a00f3830b803ce081200f38205803ce091a00f3830d803ce084e00f38254803ce0bee00f381fa803ce08e600f3823a803ce0bea00f3822b803ce0a0a00f3830c803ce014a00f38321803ce0a6600f38295803ce0a3e00f3828a803ce0a1a00f3827f803ce09ea00f38092803ce0a2e00f380c7803ce096600f3825d803ce098600f38265803ce09a600f3826d803ce09c200f38312803ce011200f38280803ce020e00f38289803ce013a00f381ef803ce07ba00f38077803ce01ce00f38079804be075a) (ReplayFast.packedGroup 0 0x12f81d6804be024a012f830a804be0c2e012f830c804be014a012f8321804be0a66))))
def a4 : List (Nat × Nat) := [(8,0x9581fc0fc07c03c81e00ea07302fc09e041), (10,0x20a103013c02200f), (11,0xe5057824812208f), (52,0x39f1c541d40e6), (57,0x25c0ae03901b80c803e01d80dc06002f011004801c004), (65,0x74009703c01d40e607282dc1600ae03801b807c03b), (69,0x12e07803941820b705802b80e006e02080f806200e), (74,0xf007283401600a004702300e0010), (77,0x1ca0b005782b412208b), (82,0x74107903c01ca070), (103,0x75507f03c81ca07e), (121,0x1e00e5058024411c08d04481c004201e), (130,0x12b081838e04f), (133,0x1e40e106f835013e092), (140,0xbf03f810007f03d01d809e03e), (143,0xfe07903c01d40e607281fc0de04f), (148,0xf0072837817c0a004d02380e001e), (149,0x78039412208d04481c004201f), (151,0x7803941a209104702340e0021)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x11700b9c004402e703d700b9c0e1402e7060f01c34045e024a0117830a8045e0c2e0117830c8045e014a011783218045e0a66011782958045e0a3e0117828b8045e0a220117822d8045e0812011782058045e091a0117830d8045e084e011782548045e0bee011781fa8045e08e60117823a8045e0bea0117822b8045e0a0a0117828a8045e0a1a0117827f8045e09ea011780c78045e09660117825d8045e0986011782658045e09a60117826d8045e09c2011783128045e0112011782808045e020e011782898045e013a011781ee8045e07be0117817d8045e06020117808d8045e02ba011782308045e026e0117810d8045e07860117802d8045e0756011780aa8045e0212011783138045e09c60117826e8045e09aa011782668045e098a0117825e8045e096a011782578045e094a0117824f8045e0932011782498045e0916011782428045e08fa011780828045e0c52011781f58045e08f2011782438045e05da011781788045e088e0117821c8045e00620117800d8045e0092011780998045e02da011780af8045e022e017380dd804c202bb062100aec187402bb03d301ba4046e0c2a011b830b8046e0812011b82058046e091a011b830d8046e084e011b82548046e0bee011b81fa8046e08e6011b823a8046e0bea011b822b8046e0a0a011b830c8046e014a011b83218046e0a66011b82958046e0a3e011b828a8046e0a1a011b827f8046e09ea011b80928046e0a2e011b80c78046e0966011b825d8046e0986011b82658046e09a6011b826d8046e09c2011b83128046e0112011b82808046e020e011b82898046e013a011b81ee8046e07be011b81808046e05f6011b81e18046e08b6011b802d8046e0756011b82888046e02aa011b80848046e0c4e011b82718046e09ba011b826a8046e099a011b82628046e097a011b825a8046e095e011b82528046e093e011b824c8046e0926011b82458046e090a011b823e8046e020a011b83148046e07d6011b823c8046e090e011b822f8046e0c42011b830e8046e0be2011b82c98046e078e011b819b8046e07a6011b81bb8046e07a2011b80ae8046e05ce011b81768046e05e2011b82278046e088e011b821c8046e0062011b800d8046e0092011b80498046e0266011b80b68046e0262011b808b8046e0236017380af805ce01e2007280aec0f4402bb061500aec185c02bb040900aec102c02bb048d00aec186c02bb042700aec12a402bb05f700aec0fd402bb047300aec11d402bb05f500aec115c02bb050500aec186402bb00a500aec190c02bb053300aec14ac02bb051f00aec145402bb050d00aec13fc02bb04f500aec049402bb051700aec063c02bb04b300aec12ec02bb04c300aec132c02bb04d300aec136c02bb04e100aec189402bb008900aec140402bb010700aec144c02bb009d00aec0f7402bb03df00aec0bf402bb03c300aec144402bb015500aec119402bb011f00aec0dc402bb021300aec0ba402bb02e100aec07a402bb044f00aec07dc01050159820e8056608160159830d805660bee0159813c805660252015981298056604da0636809dc107402770615009dc185c02770409009dc102c0277048d009dc186c02770427009dc12a4027705f7009dc0fd402770473009dc11d4027705f5009dc115c02770505009dc1864027700a5009dc190c02770533009dc14ac0277051f009dc14540277050d009dc13fc027704f5009dc049402770517009dc063c027704b3009dc12ec027704c3009dc132c027704d3009dc136c027704e1009dc189402770089009dc140402770107009dc144c0277009d009dc0f74027703df009dc0bf40277030d009dc042402770627009dc138c027704dd009dc1354027704cd009dc1314027704bd009dc12d4027704af009dc12940277049f009dc126402770493009dc122c02770485009dc11f402770105009dc18a4027703eb009dc0f340277034f009dc192402770279009dc04a40277035f009dc1824027706110301404be0c2a012f830b804be0812012f8205804be091a012f830d804be084e012f8254804be0bee012f81fa804be08e6012f823a804be0bea012f822b804be0a0a012f830c804be014a012f8321804be0a66012f8295804be0a3e012f828a804be0a1a012f827f804be09ea012f8092804be0a2e012f80c7804be0966012f825d804be0986012f8265804be09a6012f826d804be09c2012f8312804be0112012f8280804be020e012f8289804be013a012f81ee804be07be012f8186804be075a012f8084804be0c4e012f8271804be09ba012f826a804be099a012f8262804be097a012f825a804be095e012f8252804be093e012f824c804be0926012f8245804be090a012f823e804be020a012f8314804be07d6012f802d804be00ae012f802a804be08b6012f8209804be082a012f8095804be0c92012f81af804be0662012f819f8180a025706190095c17d4025703470095c0d2c0c0500f381d6803ce080200f38092803ce0c2a00f3830b803ce0c3200f38052803ce0c8600f38299803ce0a5600f3828f803ce0a2e00f38204803ce081600f38246803ce0c3600f38213803ce095200f382fb803ce07ea00f38239803ce08ea00f382fa803ce08ae00f38282803ce0a2a00f38286803ce09fe00f3827a803ce031e00f38259803ce097600f38261803ce099600f38269803ce09b600f38270803ce0c4a00f38044803ce0a0200f38083803ce021200f38313803ce09c600f3826e803ce09aa00f38266803ce098a00f3825e803ce096a00f38257803ce094a00f3824f803ce093200f38249803ce091600f38242803ce08fa00f38082803ce0c5200f381f5803ce0a2600f3804e803ce07be00f381ee803ce01e6012b804a804ae049e012b818f804ae0656012b822d804ae00be012b8031804ae00b6012b820a804ae0826012b820e804ae043e012b831b804ae04ce012b8094804ae04fa012b817c804ae04be02728079c0eb401e704010079c04bc01e702490079c04ac01e5) (ReplayFast.packedGroup 3 0x11b82f98046e0be2011b809b8046e0306011b81008046e02c6011b80af8046e0b36011b80938046e09de011b82728046e09ee04ea808bc102c022f0619008bc17d4022f0603008bc1854022f0617008bc1024022f048d008bc186c022f0427008bc12a4022f05f7008bc0fd4022f0473008bc11d4022f0457008bc1414022f00a5008bc190c022f0533008bc14ac022f051f008bc1454022f050d008bc13fc022f04f5008bc0494022f0517008bc063c022f04b3008bc12ec022f04c3008bc132c022f04d3008bc136c022f04e1008bc1894022f0089008bc1404022f0107008bc144c022f009d008bc0f7c022f03dd008bc1884022f061f008bc0be4022f02fb008bc0c04022f011b008bc0574022f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1e900b9c080402e7016300b9c057c02e7059b00b9c049c02e704ef00b9c139402e704f702754046e02aa011b80928046e0c2a011b830b8046e0c86011b82998046e0a56011b828f8046e0a2e011b82898046e0a42011b80c78046e0966011b825d8046e0986011b82658046e09a6011b826d8046e09c2011b83128046e0a3a011b82948046e0a62) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x4b300b9c12ec02e704c300b9c132c02e704d300b9c136c02e704e100b9c189402e7062100b9c187402e705f300b9c17c402e7037500b9c0ddc02e703c700b9c0f4402e7) (ReplayFast.packedGroup 0 0xb9c063c02e7))))))
def a5 : List (Nat × Nat) := [(121,0x3c01ca0b004701c0042010), (139,0x3c01ca0e006b02fc0e001f), (141,0xe8069c07f03941c008003f81e40dc06102b813c07c020), (149,0xe5070837c19e092), (151,0x3c01ca0d005881c004201f), (157,0xf007283841a00b105002380e001e), (172,0x1e00e506f036c17c0a004c82380e001e), (174,0x10007c83941b00b8), (185,0x34e04001fc0f9072838017008003f81e00dc06102f013c07c020)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x475009bc17d4026f0457009bc1414026f0619009bc0294026f0643009bc14cc026f052b009bc147c026f0515009bc1434026f04ff009bc13d4026f0125009bc145c026f018f009bc12cc026f04bb009bc130c026f04cb009bc134c026f04db009bc1384026f0625009bc0224026f0501009bc041c026f0513009bc0274026f03df009bc0f74026f0395009bc0e4c026f0461009bc190408c50135830c804d60c2e0135830a804d607b20135808f807a201e304090078c102c01e3048d0078c186c01e304270078c12a401e305f70078c0fd401e304730078c11d401e305f50078c115c01e305050078c185401e306170078c186401e300a50078c190c01e305330078c14ac01e3051f0078c145401e3050d0078c13fc01e304f50078c049401e305170078c063c01e304b30078c12ec01e304c30078c132c01e304d30078c136c01e304e10078c189401e300890078c140401e301070078c11e401e301090078c189c01e304e30078c137401e304d50078c133401e304c50078c12f401e304b50078c12bc01e304a50078c127c01e304990078c124c01e3048b0078c121c01e304850078c11f401e300190078c116c01e305130078c027401e303dd0078c016c01e303ab0078c144401e301550078c0f7c01e3045f0078c155c01e3051d0078c14a401e305310078c01a401e3054d0078c154401e305590078c18ec01e306210078c187401e300490078c07d401e300f1009ac0f1c026b05b9009ac04dc026b0139009ac156c026b0413009ac0b3c026b0375009ac0f6c026b0395009ac1194026b011f00f4403c6081200f18205803c6091a00f1830d803c6084e00f18254803c60bee00f181fa803c608e600f1823a803c60bea00f1822b803c60a0a00f1830a803c60c2e00f1830c803c6014a00f18321803c60a6600f18295803c60a3e00f1828a803c60a1a00f1827f803c609ea00f18092803c60a2e00f180c7803c6096600f1825d803c6098600f18265803c609a600f1826d803c609c200f18312803c6011200f18280803c6020e00f18288803c6021200f18313803c609c600f1826e803c609aa00f18266803c6098a00f1825e803c6096a00f18257803c6094a00f1824f803c6093200f18249803c6091600f18242803c608fa00f1823c803c6090e00f181d5803c608b600f18289803c6013a00f181ee803c600b600f1800c803c602aa00f18024803c6003a00f1823f803c60bba00f1823b803c601fe00f180b6803c6026600f1808b803c60c0600f1822f803c60aae00f1828e803c60a5200f18298803c600d200f182a6803c60aa200f182ac803c60aba00f1831e803c6021a00f18098803c607b600f1810b803c6042600f181e8803c602e600f182af803c606f60390800ec05b4003b0121000ec024c003b0409000ec102c003b048d000ec186c003b0427000ec12a4003b05f7000ec0fd4003b0473000ec11d4003b05f5000ec115c003b0505000ec1854003b0617000ec1864003b00a5000ec190c003b0533000ec14ac003b051f000ec1454003b050d000ec13fc003b04f5000ec0494003b0517000ec063c003b04b3000ec12ec003b04c3000ec132c003b04d3000ec136c003b04e1000ec1894003b0089000ec1404003b0107000ec11e4003b0109000ec189c003b04e3000ec1374003b04d5000ec1334003b04c5000ec12f4003b04b5000ec12bc003b04a5000ec127c003b0499000ec124c003b048b000ec121c003b0485000ec11f4003b0019000ec045c003b045b000ec144c003b009d000ec0f74003b005b000ec1444003b0155000ec180c003b0105000ec18a4003b03eb000ec0f7c003b045f000ec155c003b051d000ec14a4003b0531000ec01a4003b054d000ec1544003b0559000ec1574003b063d000ec1884003b061f000ec007401e3010d0078c0f6c01e300f1009ac085c026b0213009ac05cc026b055f009ac0dec026b038f009ac0e1c026b03cf009ac0d9c026b02d9009ac10e4026b008f009ac0204089d010d80c7804360966010d825d804360986010d82658043609a6010d826d8043609c2010d8312804360be6010d82f88043602c6010d80af804360b36010d80938043609de010d82728043609ee04ea800ec1024003b040b000ec1234003b061b000ec109c003b04a9000ec17dc003b03f5000ec11cc003b0475000ec17d4003b0457000ec1414003b0615000ec185c003b0619000ec0294003b0643000ec14cc003b052b000ec147c003b0515000ec1434003b04ff000ec13d4003b0125000ec145c003b018f000ec12cc003b04bb000ec130c003b04cb000ec134c003b04db000ec1384003b0625000ec0224003b0501000ec041c003b0155000ec144c003b009d000ec0f7c003b045f000ec155c003b051d000ec14a4003b0531000ec01a4003b054d000ec1544003b0559000ec18ec003b0621000ec1874003b05f3000ec17c4003b03c7000ec04d4003b0137000ec04e4003b05b7000ec1394003b055b000ec104c003b04eb000ec0b3c003b04f7000ec0dd4003b04ef000ec0e54003b010d000ec048c003b0465000ec047c02390019800c80076003a0175823f805d60bba047680b9c186402e7045f00b9c155c02e7061500b9c185c02e7012500b9c144c02e7051d00b9c14a402e7053100b9c01a402e7054d00b9c154402e7055900b9c18ec02e700a500b9c17d402e7045700b9c141402e7064300b9c14cc02e7052b00b9c147c02e7051500b9c143402e704ff00b9c102402e7040b00b9c123402e7061b00b9c109c02e704a900b9c17dc02e703f500b9c11cc02e7047500b9c13d402e7051700b9c063c02e704b300b9c12ec02e704c300b9c132c02e704d300b9c136c02e704e100b9c189402e7008900b9c140402e7010700b9c116c02e7051100b9c119402e7011f00b9c027402e703dd00b9c084c02e7011b00b9c156c02e7015500b9c0f7c02e7062100b9c187402e705f100b9c05cc02eb02c500bac0b3c02eb044700bac104c02eb01bf00bac04e402eb037100bac0cd406f1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x2b8205800ae091a002b830d800ae084e002b8254800ae0bea002b822b800ae0a0a002b830a800ae0c2e002b830c800ae014a002b8321800ae0a66002b8295800ae0a3e002b828a800ae0a1a002b827f800ae0212002b8313800ae09c6002b826e800ae09aa002b8266800ae098a002b825e800ae096a002b8257800ae094a002b824f800ae0932002b8249800ae0916002b8243800ae090a002b823e800ae024a002b828b800ae0a22002b8078800ae005e002b823b800ae0bba002b823f800ae09ea002b80c7800ae0966002b825d800ae0986002b8265800ae09a6002b826d800ae09c2002b8312800ae0112002b8280800ae020e002b822d800ae02aa002b81d5800ae0a26002b804e800ae07ba002b802d800ae0032002b800e800ae0096002b801b800ae082a002b81ef800ae09be002b801f800ae09b2002b816b800ae0062002b8223800ae099e002b80d1800ae0b0a002b8015804de082601378161804de0b76013782e1804de022e01378301804de020a01378314804de07d60137822f804de0aae0137828e804de0a5201378298804de00d2013782a6804de0aa2013782ac804de0aba013782b0804de0c7e01378086804de02de013780e6804de04020137809a804de0ac6013781bf804de026e015f81878057e071e015f81dc8057e079e015f81b38057e011e0438809bc1854026f0617009bc1024026f040b009bc1234026f061b009bc109c026f04a9009bc17dc026f03f5009bc11cc026f) (ReplayFast.packedGroup 0 0x2b82fb800ae07ea002b8239800ae08ea002b823c800ae0812))))
def a6 : List (Nat × Nat) := [(12,0x20a103013c03e00f), (14,0x23e0f007283801bc0d603800f803e00b), (21,0x1e00e507003781ac0a004001c007c01f), (120,0xf007283801bc0d603800f803e016), (134,0xd38160072838010006102f016009e020), (154,0x17e078039410007f03b017809e03e), (185,0x10007f03c01ca0e006b01c007c020)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2b8052800ae0c86002b8299800ae0a56002b828f800ae0a2e002b8204800ae0816002b8246800ae0c36002b8213800ae0952002b82fb800ae07ea002b8239800ae08ea002b82fa800ae08ae002b8282800ae0a2a002b8286800ae09fe002b827a800ae031e002b8259800ae0976002b8261800ae0996002b8269800ae09b6002b8270800ae0c4a002b8044800ae0a02002b8083800ae0212002b8313800ae09c6002b826e800ae09aa002b8266800ae098a002b825e800ae096a002b8257800ae094a002b824f800ae0932002b8249800ae0916002b8242800ae08fa002b8082800ae0c52002b81f5800ae0a26002b804e800ae07ba002b801a800ae00c6002b820e800ae005600a9806e802a6087200a9811e802a6048206368031c186c00c705f70031c08ec00c7023f031b400d608160035830c800d60bea00358301800d6022e0035820e800d6026e00358031800d6025200358136800d200c7045b0031c185400c706170031c102400c7040b0031c123400c7061b0031c109c00c704a90031c17dc00c703f50031c11cc00c704750031c17d400c704570031c141400c706190031c029400c706430031c14cc00c7052b0031c147c00c705150031c143400c704ff0031c13d400c701250031c145c00c7018f0031c12cc00c704bb0031c130c00c704cb0031c134c00c704db0031c138400c706250031c022400c705010031c041c00c705130031c027400c703df0031c0f7400c703c30031c0bcc00c702fd0031c05cc00c700650079400d60bee003581fa800d608e60035823a800d608f200358204800d6081600358246800d60c3600358213800d60952003582fa800d608ae00358282800d60c2a0035830b800d60c3200358052800d60c8600358299800d60a560035828f800d60a2a00358286800d609fe00358084800d60c4e00358271800d609ba0035826a800d6099a00358262800d6097a0035825a800d6095e00358252800d6093e0035824c800d6092600358245800d6090e0035823f800d60c6e0035809b800d6022e0035820e800d6024a0035828b800d60a2200358301800d608b60035827a800d6031e00358259800d6097600358261800d6099600358269800d609b600358270800d60c4a00358044800d60a0200358083800d6090a0035823e800d6020a00358314800d607d600358289800d6013a003581ef800d607ba003582f8800d604f200358094800d602b2003581d3800d604ae003581d4800d604d200358137800d60c2600358209800d6088e0035820a800d6089e00358031800d6027200358069800d6016600358064800d6066a003580b9800d607b2003581c7800d60722003581b3800d607a2003581b9800d60872003580ae800d6010200358164800d6087e00358012800d601520035801a80306018600c0809bc045c026f041d009bc1024026f040b009bc1234026f061b009bc109c026f04a9009bc17dc026f03f5009bc11cc026f0475009bc17d4026f0457009bc1414026f0615009bc185c026f0619009bc0294026f0643009bc14cc026f052b009bc147c026f0515009bc1434026f04ff009bc13d4026f0125009bc145c026f018f009bc12cc026f04bb009bc130c026f04cb009bc134c026f04db009bc1384026f0625009bc0224026f0501009bc041c026f045b009bc1444026f0155009bc180c026f0513009bc0274026f03df009bc0f74026f0623009bc1884026f03db009bc0c04026f0307009bc0c2c026f0279009bc04a4026f0159009bc0e9c026f0269009bc09b4026f0413009bc1054026f0637009bc018c026f0139009bc095c026f010d009bc111c026f0169009bc02cc026f0035009bc0e94026f0025009bc0ae4087d011782058045e0c32011782fa8045e0c06011780928045e0c2a0117830b8045e014a011783218045e0a66011782958045e0a3e0117828b8045e0812011782468045e0c36011782138045e0952011782fb8045e07ea011782398045e08ea0117822b8045e0a0a0117828a8045e0a1a0117827f8045e09ea011780c78045e09660117825d8045e0986011782658045e09a60117826d8045e09c2011783128045e0112011782808045e020e011780848045e0c4e011782718045e09ba0117826a8045e099a011782628045e097a0117825a8045e095e011782528045e093e0117824c8045e0926011782458045e090a0117823e8045e020a011783148045e07d60117826f8045e0a260117804e8045e07be011781ee8045e08be011782ab8045e0a3a011782948045e0a62011780348045e0a9a011782a88045e0ab2011782ae8045e0ac20117831f8045e022e01378015804de01c20137806c804de01ba0137806a804de0ac601378223804de08720137826c804de06fe013781b3804de071e01378186804de054a01378153804de050e0137814b818da005704090015c102c0057048d0015c186c005704270015c12a4005705f70015c0fd4005704730015c11d4005705f50015c115c005705050015c1854005706170015c1864005700a50015c190c005705330015c14ac0057051f0015c14540057050d0015c13fc005704f50015c0494005705170015c063c005704b30015c12ec005704c30015c132c005704d30015c136c005704e10015c1894005700890015c1404005701070015c11e4005701090015c189c005704e30015c1374005704d50015c1334005704c50015c12f4005704b50015c12bc005704a50015c127c005704990015c124c0057048b0015c121c005704850015c11f4005700190015c116c005705130015c0274005703dd0015c016c005703ab0015c1444005701550015c180c005704df0015c0f7c0057045f0015c155c0057051d0015c14a4005705310015c01a40057054d0015c1544005705590015c15740057063d0015c18840057061f0015c03c40057002f0015c11dc005705dd0015c11fc0057001d0015c012c0057003f0015c00dc005704d90015c1054005702d70015c00ac026f03db009bc085c026f055f009bc0d040709) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x4b3001ac12ec006b04c3001ac132c006b04d3001ac136c006b04e1001ac1894006b0089001ac1404006b0107001ac11e4006b0109001ac189c006b04e3001ac1374006b04d5001ac1334006b04c5001ac12f4006b04b5001ac12bc006b04a5001ac127c006b0499001ac124c006b048b001ac121c006b0485001ac11f4006b0019001ac144c006b009d001ac0f74006b005b001ac0eac006b0105001ac18a4006b03eb001ac1474006b0529001ac14c4006b0241001ac08dc006b0439001ac1004006b00dd001ac0264006b012d001ac012c006b004f001ac024c006b0023001ac160c006b008f001ac0644006b0195001ac150c006b0537001ac15240a75002b8092800ae0c2a002b830b800ae0c32) (ReplayFast.packedGroup 2 0x6b0409001ac102c006b048d001ac186c006b0427001ac12a4006b05f7001ac0fd4006b0473001ac11d4006b05f5001ac115c006b0505001ac1854006b0617001ac1864006b00a5001ac190c006b0533001ac14ac006b051f001ac1454006b050d001ac13fc006b04f5001ac0494006b0517001ac063c006b))))
def a7 : List (Nat × Nat) := [(21,0x3c01ca0e006f0358140070), (26,0x1e00e5047821c0e006102f007c03400b), (49,0xe5067827c12408f)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb82808002e020e000b82898002e013a000b81ef8002e0c46000b830f8002e0012000b8005804e6082a01398219804e605560139816e80a72026f03b7009bc1024026f040b009bc1234026f061b009bc109c026f04a9009bc17dc026f03f5009bc11cc026f0475009bc17d4026f0457009bc1414026f0615009bc185c026f0619009bc0294026f0643009bc14cc026f052b009bc147c026f0515009bc1434026f04ff009bc13d4026f0125009bc145c026f018f009bc12cc026f04bb009bc130c026f04cb009bc134c026f04db009bc1384026f0625009bc0224026f0501009bc041c026f0479009bc0424026f0627009bc138c026f04dd009bc1354026f04cd009bc1314026f04bd009bc12d4026f04af009bc1294026f049f009bc1264026f0493009bc122c026f0487009bc1214026f047d009bc0064026f0513009bc0274026f03dd009bc016c026f03b3009bc160c026f0137009cc0e8c0273012d009cc008c027303b9009cc028c027302a9009cc0a0c085901378092804de0c2a0137830b804de0c3201378052804de0c8601378299804de0a560137828f804de0a2e01378204804de081601378246804de0c3601378213804de0952013782fb804de07ea01378239804de08ea013782fa804de08ae01378282804de0a2a01378286804de09fe0137827a804de031e01378259804de097601378261804de099601378269804de09b601378270804de0c4a01378044804de0a0201378083804de021201378313804de09c60137826e804de09aa01378266804de098a0137825e804de096a01378257804de094a0137824f804de093201378249804de091601378242804de08fa01378082804de0c52013781f5804de0a260137804e804de07be01378200804de055e00c0808bc1024022f040b008bc1234022f061b008bc109c022f04a9008bc17dc022f03f5008bc11cc022f0475008bc17d4022f0457008bc1414022f0615008bc185c022f0619008bc0294022f0643008bc14cc022f052b008bc147c022f0515008bc1434022f04ff008bc13d4022f0125008bc145c022f018f008bc12cc022f04bb008bc130c022f04cb008bc134c022f04db008bc1384022f0625008bc0224022f0501008bc041c022f0153008bc144c022f009d008bc0f7c022f03dd008bc0bc4022f02e3008bc1194022f011f008bc113c022f0213008bc076403d500c181db80306054e00c1815480306064200c182f280922015301250054c144c015306150054c185c015306190054c0294015306430054c14cc0153052b0054c14840153002b0054c17f40153051b0054c17dc015303f50054c11cc015304750054c11e4015304090054c102c0153048d0054c186c015304270054c12a4015305f50054c115c015305050054c147c015305150054c1434015304ff0054c0424015306270054c138c015304dd0054c1354015304cd0054c1314015304bd0054c12d4015304af0054c12940153049f0054c1264015304930054c122c015304870054c11fc015300410054c13d4015305170054c063c015304b30054c12ec015304c30054c132c015304d30054c136c015304e10054c1894015300890054c1404015301070054c116c015301530054c0eac0153009d0054c0f740153005b0054c12140153047d0054c00640153004b0054c024c0153004f0054c0134015306370054c00d4015305f30054c043c015305fb0054c0414015306290054c0fac015303110054c137c015303df0054c188c0153061f0054c10e4015300a90060c1004018300c1008bc0ecc022f0081008bc01f4022f04d9008bc10cc022f02d5008bc0acc053d00c1830c80306014a00c1820480306081600c18246803060c3600c1821380306095200c182fb8030607ea00c182398030608ea00c182fa8030608ae00c18282803060c2a00c1830b803060c8600c18299803060a5600c1828f803060a2a00c182868030609fe00c1827a80306024a00c1828b80306031e00c1825980306097600c1826180306099600c182698030609b600c18270803060c4a00c18044803060a0200c1808380306087200c180618030608f200c18084803060c4e00c182718030609ba00c1826a80306099a00c1826280306097a00c1825a80306095e00c1825280306093e00c1824c80306092600c1824580306090e00c1823f803060c6e00c1800380306011e00c181d080302018701250061c144c0187051d0061c14a4018705310061c185c018706150061c0644018701950061c150c018705370061c15240a7500c18200803060c2a00c1830b80306081200c1820580306091a00c1830d80306084e00c18254803060bee00c181fa8030608e600c1823a803060bea00c1822b803060a0a00c1830c80306014a00c18321803060a6600c18295803060a3e00c1828a803060a1a00c1827f8030609ea00c18092803060a2e00c180c780306096600c1825d80306098600c182658030609a600c1826d8030609c200c1831280306011200c1828080306020e00c1828980306013a00c181ee80306077200c1804b80306049e00c18110810b2015304390054c10240153040b0054c12340153061b0054c109c015304a90054c17dc015303f50054c11cc015304750054c17d4015304570054c1414015306150054c185c015306190054c0294015306430054c14cc0153052b0054c147c015305150054c1434015304ff0054c13d4015301250054c145c0153018f0054c12cc015304bb0054c130c015304cb0054c134c015304db0054c1384015306250054c0224015305010054c041c015304790054c0424015306270054c138c015304dd0054c1354015304cd0054c1314015304bd0054c12d4015304af0054c12940153049f0054c1264015304930054c122c015304870054c12140153047d0054c00640153045b0054c144c0153009d0054c0f740153005b0054c0414015306290054c0fac015305f30054c17c4015303a30054c02640153012d0054c0cb4015300230054c0ca4015305830054c0f3c011d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x4a90054c17dc015303f50054c11cc015304750054c17d4015304570054c1414015306150054c185c015306190054c0294015306430054c14cc0153052b0054c147c015305150054c1434015304ff0054c13d4015301250054c145c0153018f0054c12cc015304bb0054c130c015304cb0054c134c015304db0054c1384015306250054c0224015305010054c041c015305130054c14840153002b0054c17f40153051b0054c054c015306370054c11e4015301090054c189c015304e30054c1374015304d50054c1334015304c50054c12f4015304b50054c12bc015304a50054c127c015304990054c124c0153048b0054c121c0153047f0054c0104015300350054c043c015304850054c11f4015300190054c0274015303dd0054c016c015303ab0054c0414015306290054c0fac015303df0054c012c0153004d0054c013c015301f50054c02a4022f03b7008bc045c026f0137009cc001c027303a1009cc002c02730401009cc0abc02730095009cc093c02730321009cc17940549000b81d08002e0c2a000b830b8002e0812000b82058002e091a000b830d8002e084e000b82548002e0bee000b81fa8002e08e6000b823a8002e0bea000b822b8002e0a0a000b830c8002e014a000b83218002e0a66000b82958002e0a3e000b828a8002e0a1a000b827f8002e09ea000b80928002e0a2e000b80c78002e0966000b825d8002e0986000b82658002e09a6000b826d8002e09c2000b83128002e0112) (ReplayFast.packedGroup 0 0x153045b0054c10240153040b0054c12340153061b0054c109c0153))))
def a8 : List (Nat × Nat) := [(5,0x3c01ca0af038004401a00b), (84,0xf007283801bc0a004501c007c01f), (96,0x33c17c0b005782a8140091047021c09e010), (97,0x74007281bc09e02f)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xdb80a58036e029200db820a8036e0abe00db816f8036e070a00db81ed8036e060200db81c98036e08ca00db808f8036e03d600db80708036e01b60137820e804de088e01378031804de04b602788093c1024024f040b0093c1234024f061b0093c109c024f04a90093c17dc024f03f50093c11cc024f04750093c17d4024f04570093c1414024f06150093c185c024f06190093c0294024f06430093c14cc024f052b0093c147c024f05150093c1434024f04ff0093c13d4024f01250093c145c024f018f0093c12cc024f04bb0093c130c024f04cb0093c134c024f04db0093c1384024f06250093c0224024f05010093c041c024f045b0093c144c024f05210093c17f4024f051b0093c054c024f01230093c0274024f03df0093c0f74024f045f0093c155c024f051d0093c14a4024f05310093c01a4024f054d0093c1544024f05590093c1574024f05610093c18fc024f063d0093c18ec024f06210093c187c024f05f30093c17c4024f012d0093c0f24024f014b0093c051c024f01490093c1054024f04ef0093c157c024f02df0093c13dc024f03850093c13ac024f03db0093c0e64024f04e50093c0434024f013f02304048e031e012382598048e0976012382618048e0996012382698048e09b6012382708048e0c4a012382f98048e0be2012380938048e024601378272804de09de0137827b813aa025b06210096c1874025b01650096c0584025b03c70096c0f6c025b021b0096c084c025b055b0096c158c025b036b01bc4045e024a0117830a8045e0c2e0117830c8045e014a011783218045e0a66011782958045e0a3e0117828b8045e0812011782058045e091a0117830d8045e084e011782548045e0bee011781fa8045e08e60117823a8045e0bea0117822b8045e0a0a0117828a8045e0a1a0117827f8045e09ea011780c78045e09660117825d8045e0986011782658045e09a60117826d8045e09c2011783128045e0112011782808045e020e011780848045e0c4e011782718045e09ba0117826a8045e099a011782628045e097a0117825a8045e095e011782528045e093e0117824c8045e0926011782458045e090a0117823e8045e020a011783148045e07d60117811e8045e076e011782bd8045e08b6011782898045e013a011781ee8045e00b6011780a98045e09be011781ef8045e0752011782e58045e00860117801d8045e0b8e0117826c8045e082a011781718045e052e011781538045e079e011781938045e06ce011781148045e08ca011781158045e0426011782008045e03d6011780968045e04020160806cc17dc01b303f5006cc11cc01b30475006cc102401b3040b006cc123401b3061b006cc109c01b304a9006cc17d401b30457006cc141401b30615006cc185c01b30619006cc029401b30643006cc14cc01b3052b006cc147c01b30515006cc143401b304ff006cc042401b30627006cc138c01b304dd006cc135401b304cd006cc131401b304bd006cc12d401b304af006cc129401b3049f006cc126401b30493006cc122c01b30485006cc11f401b30477006cc13d401b30125006cc145c01b3018f006cc12cc01b304bb006cc130c01b304cb006cc134c01b304db006cc138401b30625006cc022401b30501006cc041c01b30479006cc121c01b30019006cc116c01b30513006cc027401b303dd006cc016c01b303ab006cc054c01b303df006cc17c401b303b9006cc0c2401b302af006cc0ab401b30401006cc10b401b30003006cc04b401b30227006cc008401b3004f006cc059c01b30049006cc012c01b303a7006cc009c01b305c7006cc104c01b30165006cc0f1c04c500a98092802a60c2a00a9830b802a60c3200a98052802a60c8600a98299802a60a5600a9828f802a60a2e00a98204802a6081600a98246802a60c3600a98213802a6095200a982fb802a607ea00a98239802a608ea00a982fa802a608ae00a98282802a60a2a00a98286802a609fe00a9827a802a6031e00a98259802a6097600a98261802a6099600a98269802a609b600a98270802a60c4a00a98044802a60a0200a98083802a6021200a98313802a609c600a9826e802a609aa00a98266802a6098a00a9825e802a6096a00a98257802a6094a00a9824f802a6093200a98249802a6091600a98242802a608fa00a98082802a60c5200a981f5802a609be00a98289802a6013a00a981ef802a607ba00a9822f802a60aae00a9828e802a60a5200a98298802a600d200a982a6802a60aa200a982ac802a60aba00a982b0802a60c7e00a981e1802a601c200a9806c802a601ba00a9806a802a60ac600a98223802a6087200a9826c802a606ce00a981b7802a6047a00a9814b802a6071a00a9818680a9a006b0409001ac102c006b048d001ac186c006b0427001ac12a4006b05f7001ac0fd4006b0473001ac11d4006b05f5001ac115c006b0505001ac1854006b0617001ac1864006b00a5001ac190c006b0533001ac14ac006b051f001ac1454006b050d001ac13fc006b04f5001ac0494006b0517001ac063c006b04b3001ac12ec006b04c3001ac132c006b04d3001ac136c006b04e1001ac1894006b0089001ac1404006b0107001ac116c006b0513001ac1484006b002b001ac17f4006b051b001ac054c006b0109001ac189c006b04e3001ac1374006b04d5001ac1334006b04c5001ac12f4006b04b5001ac12bc006b04a5001ac127c006b0499001ac124c006b048b001ac1214006b047d001ac0414006b0629001ac0fac006b0479001ac121c006b009d001ac0f74006b045f001ac155c006b051d001ac14a4006b0531001ac01a4006b054d001ac1544006b0559001ac1574006b0561001ac18fc006b05f3001ac17c4006b0637001ac11fc006b0579001ac0c44006b0041001ac043c006b05fb001ac00d4015300a9008bc0f0c022f00e1008bc0364022f00dd008bc158c022f0447008bc10e4022f0367008bc0974022f0287008bc0ca4022f021d008bc0a94022f03c5008bc091c0659) (ReplayFast.packedGroup 4 0x475009bc17d4026f0457009bc1414026f0515009bc1434026f04ff009bc13d4026f018f009bc12cc026f04bb009bc130c026f04cb009bc134c026f04db009bc1384026f0625009bc0224026f0501009bc041c026f0109009bc189c026f04e3009bc1374026f04d5009bc1334026f04c5009bc12f4026f04b5009bc12bc026f04a5009bc127c026f0499009bc124c026f048b009bc1214026f047d009bc0414026f0629009bc0fac026f041d009bc018c026f0279009bc04a4026f0259009bc099c0c6d00db82048036e081600db82468036e0c3600db82138036e095200db82fb8036e07ea00db82398036e08ea00db82fa8036e08ae00db82828036e0c2a00db830b8036e0c3200db80528036e0c8600db82998036e0a5600db828f8036e0a2a00db82868036e09fe00db827a8036e024a00db828b8036e031e00db82598036e097600db82618036e099600db82698036e09b600db82708036e0c4a00db80448036e0a0200db80838036e0a2600db82908036e0bfa00db828d8036e02a600db80848036e0c4e00db82718036e09ba00db826a8036e099a00db82628036e097a00db825a8036e095e00db82528036e093e00db824c8036e092600db82458036e090a00db823e8036e020a00db83148036e07d600db804e8036e07be00db81ee8036e08be00db82ab8036e0a3a00db82948036e0a6200db80348036e0a9a00db82a88036e0ab200db82ae8036e0c7a00db83108036e0c3e00db81e48036e0b8a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x619009bc0294026f0643009bc14cc026f052b009bc147c026f0517009bc1024026f040b009bc1234026f061b009bc109c026f04a9009bc17dc026f03f5009bc11cc026f) (ReplayFast.packedGroup 0 0x9bc0494026f0615009bc185c026f))))
def a9 : List (Nat × Nat) := [(26,0x7803941c00de05002280e001f), (84,0x7803941bc0d704581c007e01f), (108,0x3c01ca0e005882bc140086038016c07c01f), (109,0x17e07803941bc0d705001c00c205d), (139,0x3c01ca0e005802bc11607002d80f803e01b), (145,0x69c07281840a204f), (147,0x5801e00e5070035c0e0020), (150,0x13f09e02c00e5070035c0c205e02e0140082020), (155,0xf007283781ae0be05002740e001e)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5330012c14ac004b051f0012c145c004b04090012c102c004b048d0012c186c004b04270012c12a4004b05f70012c0fd4004b04730012c11d4004b05f50012c115c004b05050012c1454004b050d0012c13fc004b04f50012c063c004b04b30012c12ec004b04c30012c132c004b04d30012c136c004b04e10012c1894004b00890012c1404004b01070012c0424004b06270012c138c004b04dd0012c1354004b04cd0012c1314004b04bd0012c12d4004b04af0012c1294004b049f0012c1264004b04930012c122c004b04850012c11f4004b01050012c18a4004b03eb0012c11e4004b04870012c144c004b009d0012c0f74004b05210012c17f4004b03570012c0d64004b051b0012c1194004b011f0012c1074004b02130012c0384004b005b0012c0064004b01270012c05b4004b02010012c012c004b05cb00f54004e08b6001380928004e0c2a0013830b8004e0c32001380528004e0c86001382998004e0a560013828f8004e0a2e001382048004e0816001382468004e0c36001382138004e0952001382fb8004e07ea001382398004e08ea001382fa8004e08ae001382828004e0a2a001382868004e09fe0013827a8004e031e001382598004e0976001382618004e0996001382698004e09b6001382708004e0c4a001380448004e0a02001380838004e0212001383138004e09c60013826e8004e09aa001382668004e098a0013825e8004e096a001382578004e094a0013824f8004e0932001382498004e0916001382428004e08fa001380828004e0c52001381f58004e0a260013804e8004e07be001381ee8004e0056001380098009600be0025802d8009600ca0025820a80096083a0025809b8009600c60025817e803ca002704090009c102c0027048d0009c186c002704270009c12a4002705f70009c0fd4002704730009c11d4002705f50009c115c002705050009c1854002706170009c1864002700a50009c190c002705330009c14ac0027051f0009c14540027050d0009c13fc002704f50009c0494002705170009c063c002704b30009c12ec002704c30009c132c002704d30009c136c002704e10009c1894002700890009c1404002701070009c116c002705130009c14840027002b0009c17f40027051b0009c054c002701230009c0424002706270009c138c002704dd0009c1354002704cd0009c1314002704bd0009c12d4002704af0009c12940027049f0009c1264002704930009c122c002704850009c11f4002704790009c121c002701270009c05a40027016b0009c05b4002701710009c0804002700130012c0eac004b00190012c00d4004b01170012c1774004b00a90012c0364004b04770012c012c004b00490012c10e4004b05c90012c1604004b00c3008e4004e01b6001382048004e0816001382468004e0c36001382138004e0952001382fb8004e07ea001382398004e08ea001382fa8004e08ae001382828004e0c2a0013830b8004e0c32001380528004e0c86001382998004e0a560013828f8004e0a2a001382868004e09fe0013827a8004e024a0013828b8004e031e001382598004e0976001382618004e0996001382698004e09b6001382708004e0c4a001380448004e0a02001380838004e0a26001382908004e0bfa0013828d8004e02a60013804e8004e07be001381ee8004e083a00138009800960786002581798009605ca0025823280096023e00258227800960426002580ec807aa0027040b0009c0494002706150009c185c002706190009c0294002706430009c14cc0027052b0009c147c002705170009c10240027048d0009c186c002704270009c12a4002705f70009c0fd4002704730009c11d4002705f50009c115c002705050009c14540027050d0009c13fc002704f50009c063c002704b30009c12ec002704c30009c132c002704d30009c136c002704e10009c1894002700890009c1404002701070009c0424002706270009c138c002704dd0009c1354002704cd0009c1314002704bd0009c12d4002704af0009c12940027049f0009c1264002704930009c122c002704850009c11f4002701050009c18a4002703eb0009c1074002700630009c144c0027009d0009c0f7c002703dd0009c188c002706210009c04dc002702790009c04a4002704150009c0e9c002702550009c096c002702590009c0ea4002704130009c111c002706370009c02cc0027026b0009c17ac002705ef0009c113c002700c90009c011c002700450009c0e94002700250009c10fc00270013009cc0c1402730309015c4004e0826001382fa8004e08ae001382828004e0c2a0013830b8004e0c32001380528004e0c86001382998004e0a560013828f8004e0a2a001382868004e09fe001380c78004e09660013825d8004e0986001382658004e09a60013826d8004e09c2001383128004e0c460013830f8004e0be6001382f88004e0c56001382198004e001e00138009804e6080201398127804e609de013981cf804e609ee01398019804e609d6013980a081392022f002b008bc049c022f0171008bc05b4022f0409008bc102c022f048d008bc186c022f0427008bc12a4022f05f7008bc0fd4022f0473008bc11d4022f05f5008bc115c022f0505008bc1854022f0617008bc1864022f00a5008bc190c022f0533008bc14ac022f051f008bc1454022f050d008bc13fc022f04f5008bc0494022f0517008bc063c022f04b3008bc12ec022f04c3008bc132c022f04d3008bc136c022f04e1008bc1894022f0089008bc1404022f0107008bc116c022f0513008bc1484022f05fd008bc146c022f0153008bc048c022f0109008bc189c022f04e3008bc1374022f04d5008bc1334022f04c5008bc12f4022f04b5008bc12bc022f04a5008bc127c022f0499008bc124c022f048b008bc1214022f047d008bc11e4022f0487008bc0eac022f0019008bc00d4022f05dd008bc02a4022f0477008bc012c022f0049008bc1724022f0117009cc160402730439009cc030c0239) (ReplayFast.packedGroup 3 0x13825e8004e096a001382578004e094a0013824f8004e0932001382498004e0916001382428004e08fa001380828004e0c52001381f58004e08f2001382438004e0a260013804e8004e07be001381ee8004e0a420013822f8004e0aae0013828e8004e0a52001382988004e00d2001382a68004e0aa2001382ac8004e0c760013822d8004e0026002581e580096004a00358301800d60a22003581a9800d606a20035820e800d608ca0035808f800d600b60035800c800d6042600358070800d602e60035808d800d60ab6003581cc800d608c60035832e800d603ea00358100800d60092003582dd80432004b03cb0012c116c004b01250012c1854004b06170012c1864004b00a50012c190c004b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1382138004e0952001382fb8004e07ea001382398004e08ea001382fa8004e08ae001382828004e0a2a001382868004e09fe0013827a8004e031e001382598004e0976001382618004e0996001382698004e09b6001382708004e0c4a001380448004e0a02001380838004e0212001383138004e09c60013826e8004e09aa001382668004e098a) (ReplayFast.packedGroup 1 0x1380928004e0c2a0013830b8004e0c32001380528004e0c86001382998004e0a560013828f8004e0a2e001382048004e0816001382468004e0c36))))
def a10 : List (Nat × Nat) := [(9,0xf00728380140070)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x378265800de09a60037826d800de09c200378312800de011200378280800de020e003780ad800de0a260037804e800de07be003781ee800de08be003782ab800de0a3a00378294800de0a6200378034800de0a9a003782a8800de0ab2003782ae800de0c7a00378310800de0c3e0037801b8017e08ca005f808f8017e00b6005f82af8017e0736005f819e8017e06fa0388802dc049400b70615002dc185c00b70643002dc14cc00b7052b002dc147c00b70517002dc144c00b70521002dc147400b70529002dc14c400b7020f032e4011e0c420047830f8011e0abe0047819e80e22006f0013001bc102c006f0619001bc17d4006f0603001bc1074006f0035001bc1024006f048d001bc186c006f0427001bc12a4006f05f7001bc0fd4006f0473001bc11d4006f0457001bc1414006f0615001bc185c006f00a5001bc190c006f0533001bc14ac006f051f001bc1454006f050d001bc13fc006f04f5001bc0494006f0517001bc063c006f04b3001bc12ec006f04c3001bc132c006f04d3001bc136c006f04e1001bc1894006f0089001bc1404006f0107001bc11e4006f0109001bc189c006f04e3001bc1374006f04d5001bc1334006f04c5001bc12f4006f04b5001bc12bc006f04a5001bc127c006f0499001bc124c006f048b001bc121c006f0485001bc11f4006f0019001bc1444006f015b001bc0414006f0629001bc0fac006f012b001bc0f34006f0513001bc0274006f03df001bc0f74006f05f3001bc17c4006f03d9001bc0e5c006f02e7001bc0dfc006f038f001bc0e44006f0321001bc0f44006f035f001bc0d74006f03c9001bc0cfc006f033d001bc0f1c006f0415001bc118c006f00d1001bc011c006f0049001bc014c006f0133001bc04c4006f00ff001bc03e4006f0477001bc1394006f05dd001bc13ac006f047f001bc13dc006f0037002dc13bc00b7000d00224011e07a2004782048011e0816004782468011e0c36004782138011e0952004782fb8011e07ea004782398011e08ea004782fa8011e08ae004782828011e0c2a0047830b8011e0c32004780528011e0c86004782998011e0a560047828f8011e0a2a004782868011e09fe0047827a8011e024a0047828b8011e031e004782598011e0976004782618011e0996004782698011e09b6004782708011e0c4a004780448011e0a02004780838011e08f2004780848011e0c4e004782718011e09ba0047826a8011e099a004782628011e097a0047825a8011e095e004782528011e093e0047824c8011e0926004782458011e090e004782428011e08fa0047820e8011e0032004780ad8011e099e004782898011e013a004781ef8011e07ba004780188011e005e004782238011e08ee004780d18011e06da004782ee8011e08c20047823f8011e035e0047805b8011e042a0047801b8011e038a004780e58012a006b040b001ac0494006b0615001ac185c006b0619001ac0294006b0643001ac14cc006b052b001ac147c006b0517001ac1024006b048d001ac186c006b0427001ac12a4006b05f7001ac0fd4006b0473001ac11d4006b05f5001ac115c006b0505001ac1454006b050d001ac13fc006b04f5001ac063c006b04b3001ac12ec006b04c3001ac132c006b04d3001ac136c006b04e1001ac1894006b0089001ac1404006b0107001ac0424006b0627001ac138c006b04dd001ac1354006b04cd001ac1314006b04bd001ac12d4006b04af001ac1294006b049f001ac1264006b0493001ac122c006b0485001ac11f4006b0105001ac18a4006b03eb001ac04ac006b04df001ac144c006b009d001ac0f7c006b03dd001ac117c006b0557001ac1474006b0529001ac14c4006b0069001ac1534006b0551001ac1564006b055d001ac1584006b063f001ac0f0c006b00e1001ac0374006b00d5001ac158c006b0439001ac1364006b0397001ac0dfc006b036701c7400960412002580ff8009603ea0025820480096081600258246800960c3600258213800960952002582fb8009607ea002582398009608ea002582fa8009608ae00258282800960c2a0025830b800960c3200258052800960c8600258299800960a560025828f800960a2a002582868009609fe0025827a80096024a0025828b80096031e0025825980096097600258261800960996002582698009609b600258270800960c4a00258044800960a02002580838009608f200258084800960c4e002582718009609ba0025826a80096099a0025826280096097a0025825a80096095e0025825280096093e0025824c8009609260025824580096090e002582428009608fa0025820e800960032002582888009602b600258301800960b5e00258082800960c52002581f58009600260025809580096099e0025826f800960a260025804e8009607be0025828e800960a520025829880096009200258025800960b860025801880096005e002582e0800960b76002581d480096088e0025823b800960bba0025823f80096006e0025801f800960b0e0025820a8009609b20025819f80096034600258012800d6078a0035818e800d6023a0035819d800d606fe006e8012c102c004b01250012c1854004b06170012c1864004b00a50012c190c004b05330012c14ac004b051f0012c145c004b04090012c1234004b061b0012c109c004b04a90012c17dc004b03f50012c11cc004b04750012c17d4004b04570012c1414004b05150012c1434004b04ff0012c13d4004b018f0012c12cc004b04bb0012c130c004b04cb0012c134c004b04db0012c1384004b06250012c0224004b05010012c041c004b01090012c189c004b04e30012c1374004b04d50012c1334004b04c50012c12f4004b04b50012c12bc004b04a50012c127c004b04990012c124c004b048b0012c1214004b047d0012c0414004b06290012c0fac004b00130012c04ac004b03cd0012c144c004b009d0012c0f7c004b03dd0012c0d8c004b035f0012c0ce4004b03db0012c0e6c004b04610012c190408c5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x6582ac801960aba006582b0801960c7e006582b18019608120065820580196091a0065830d80196084e00658254801960bee006581fa8019608e60065823a801960bea0065822b801960a0a00658052801960c8600658299801960a560065828f801960a2a006582868019609fe0065827a801960a2e006580c78019609660065825d801960986006582658019609a60065826d8019609c2006583128019601120065828080196020e0065804e8019607be006581e7801960186006581c78019605e20438802fc185400bf0617002fc102400bf040b002fc123400bf061b002fc109c00bf04a9002fc17dc00bf03f5002fc11cc00bf0475002fc17d400bf0457002fc141400bf0619002fc029400bf0643002fc14cc00bf052b002fc147c00bf0515002fc143400bf04ff002fc13d400bf0125002fc145c00bf018f002fc12cc00bf04bb002fc130c00bf04cb002fc134c00bf04db002fc138400bf0625002fc022400bf0501002fc041c00bf0513002fc027400bf03dd002fc0f6400bf011f002d400de002600378205800de0c32003782fa800de0c060037820e800de006a00378012800de024a0037830a800de0c2e00378052800de0c8600378299800de0a560037828f800de0a2e00378288800de081200378246800de0c3600378213800de0952003782fb800de07ea00378239800de08ea0037822b800de0a0a0037828a800de0a1a0037827f800de09ea003780c7800de09660037825d800de0986) (ReplayFast.packedGroup 1 0x1960c320065822f801960aae0065830a801960c2e00658092801960a260065828e801960a52006582988019600d2006582a6801960aa2))))
def a11 : List (Nat × Nat) := [(18,0x17f07803941ac0a004f01c007c020), (26,0x3c01ca0e106d81c007e01f), (27,0x7803941ac0bb05002780e0020), (35,0x9f02000fa07283841b607c), (45,0xe8017e07f03940fe07d037017808203e), (47,0xbf03c01ca07f03e81c00bc03e), (50,0x8003e81e00e506f01f80e006f)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd82a8800360ab2000d82ae800360ac2000d831f80036004a000d801b80036089e000d801c80036001a002f81ea800be0c1e002f81af800be06c2002f81e2800be0646002f8190800be078e002f802d800be0ac6002f81bd800be08c6002f8065800be007e002f8061800be0872002f8178800be071a002f81e8800be010a002f8018800be005e006f8223801be08ee006f82ee801be050e006f8152801be0546006f8155801be07660298801fc1864007f045f001fc155c007f0615001fc185c007f0125001fc144c007f051d001fc14a4007f0531001fc01a4007f054d001fc1544007f0559001fc1574007f0561001fc18fc007f0563001fc113c007f0409001fc102c007f048d001fc186c007f0427001fc12a4007f05f7001fc0fd4007f0473001fc11d4007f05f5001fc115c007f0505001fc0294007f0643001fc14cc007f052b001fc147c007f0515001fc1434007f04ff001fc13d4007f0517001fc063c007f04b3001fc12ec007f04c3001fc132c007f04d3001fc136c007f04e1001fc1894007f0089001fc1404007f0107001fc11e4007f0109001fc189c007f04e3001fc1374007f04d5001fc1334007f04c5001fc12f4007f04b5001fc12bc007f04a5001fc127c007f0499001fc124c007f048b001fc121c007f0485001fc11f4007f041d001fc0064007f0511001fc056c007f006f001fc0e34007f03d1001fc0214007f002f001fc1704007f0477001fc1774007f047f001fc00fc012f004b004bc0314012f0121004bc02f4012f0589008e40216003200858092802160c2a0085830b802160c8600858299802160a560085828f802160a2e008582888021602b600858289802160a3a00858294802160a620085802480216018a008580998021602620085807e8021601fe0085829b8021608ee0085829d802160bba008582a48021608fe008582a180216007e00858042802f200b703d5002dc185400b70617002dc102400b7040b002dc123400b7061b002dc109c00b704a9002dc17dc00b703f5002dc11cc00b70475002dc17d400b70457002dc141400b70619002dc029400b70643002dc14cc00b7052b002dc147c00b70515002dc143400b704ff002dc13d400b70125002dc145c00b7018f002dc12cc00b704bb002dc130c00b704cb002dc134c00b704db002dc138400b70625002dc022400b70501002dc041c00b70513002dc027400b703df002dc0f7400b7045f002dc155c00b7051d002dc14a400b70531002dc01a400b7054d002dc154400b70559002dc18ec00b70621002dc187c00b7061d002dc0f6400b7005f002dc047c00b70383002dc07ac00b701e7002dc0e1400b70211002dc0f4400b70303002dc0ddc0ab50039830a800e60c2e00398204800e6081600398246800e60c3600398213800e60952003982fb800e607ea00398239800e608ea003982fa800e608ae00398282800e60c3200398052800e60c8600398299800e60a560039828f800e60a2a00398286800e609fe0039827a800e6024a0039828b800e6031e00398259800e6097600398261800e6099600398269800e609b600398270800e60c4a00398044800e60a0200398083800e60a260039804e800e607be003981ee800e6072e003981cd800e608ca0039808f800e600b604628006c00dc001b044f0006c004c001b040b0006c1864001b05f50006c180c001b041d0006c00d4001b00250006c1024001b048d0006c186c001b04270006c12a4001b05f70006c0fd4001b04730006c11d4001b04570006c1414001b06150006c185c001b00a50006c190c001b05330006c14ac001b051f0006c1454001b050d0006c13fc001b04f50006c0494001b05170006c063c001b04b30006c12ec001b04c30006c132c001b04d30006c136c001b04e10006c1894001b00890006c1404001b01070006c11e4001b01090006c189c001b04e30006c1374001b04d50006c1334001b04c50006c12f4001b04b50006c12bc001b04a50006c127c001b04990006c124c001b048b0006c121c001b04850006c11f4001b00190006c1444001b015b0006c0414001b06290006c0fac001b012b0006c0f34001b05130006c0274001b03dd0006c117c001b05570006c1474001b05290006c14c4001b00690006c1534001b05510006c1564001b055d0006c1584001b063f0006c18f4001b00470006c032c001b005f0006c158c001b00650006c01bc001b03910006c0e3c001b03d10006c0c84001b03670006c0d7c001b035d0006c10e4001b03c90006c0cfc001b03c70006c1054001b00390006c012c001b00530006c024c001b01330006c0114001b000d004bc04c4012f0031004bc00bc012f0447004bc11dc012f0083004bc1774012f03b9004bc11fc012f0081004740036031e000d8259800360976000d8261800360996000d82698003609b6000d8270800360c4a000d82f9800360be2000d807f8003601f2000d823b8003609ca000d82ee8003609d6000d823f8003609ee000d8006813ba00df04090037c102c00df048d0037c186c00df04270037c12a400df05f70037c0fd400df04730037c11d400df05f50037c115c00df05050037c185400df06170037c186400df00a50037c190c00df05330037c14ac00df051f0037c145400df050d0037c13fc00df04f50037c049400df05170037c063c00df04b30037c12ec00df04c30037c132c00df04d30037c136c00df04e10037c189400df00890037c140400df01070037c11e400df01090037c189c00df04e30037c137400df04d50037c133400df04c50037c12f400df04b50037c12bc00df04a50037c127c00df04990037c124c00df048b0037c121c00df04850037c11f400df041d0037c006400df015b0037c12dc00df05130037c027400df03df0037c0f7400df06230037c187400df02fb0037c0bf400df02f10037c0bb400df04390037c111c00df00310037c012400df00930037c007c00df00970037c026400df042d0037c053c00df02910037c100400df02210037c0ebc0511) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x5150006c1434001b04ff0006c13d4001b018f0006c12cc001b04bb0006c130c001b04cb0006c134c001b04db0006c1384001b06250006c0224001b05010006c041c001b01090006c189c001b04e30006c1374001b04d50006c1334001b04c50006c12f4001b04b50006c12bc001b04a50006c127c001b04990006c124c001b048b0006c1214001b047d0006c0414001b06290006c0fac001b05130006c0274001b03dd0006c1074001b000d0012c0164004b04010012c0cac004b012f0012c03cc004b02370012c08cc0c6d000d8009800360816000d830c800360bea000d830180036083a000d801a80036024a000d830a800360c2e000d8052800360c86000d8299800360a56000d828f800360a2e000d8288800360812000d8246800360c36000d8213800360952000d82fb8003607ea000d82398003608ea000d822b800360a0a000d828a800360a1a000d827f8003609ea000d80c7800360966000d825d800360986000d82658003609a6000d826d8003609c2000d8312800360112000d828080036020e000d80ad800360212000d83138003609c6000d826e8003609aa000d826680036098a000d825e80036096a000d825780036094a000d824f800360932000d8249800360916000d82428003608fa000d8082800360c52000d81f5800360256000d81e68003608f2000d8243800360a26000d804e8003607be000d81ee8003608be000d82ab800360a3a000d8294800360a62000d8034800360a9a) (ReplayFast.packedGroup 2 0x1b00130006c0494001b06150006c185c001b06190006c0294001b06430006c14cc001b052b0006c147c001b05170006c1024001b040b0006c1234001b061b0006c109c001b04a90006c17dc001b03f50006c11cc001b04750006c17d4001b04570006c1414001b))))
def a12 : List (Nat × Nat) := [(6,0x1e00e506b028013c070), (28,0xbf04041e00e507081c00bc03e)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x40b001bc1234006f061b001bc109c006f04a9001bc17dc006f03f5001bc11cc006f0475001bc17d4006f0457001bc1414006f0615001bc185c006f0619001bc0294006f0643001bc14cc006f052b001bc147c006f0515001bc1434006f04ff001bc13d4006f0125001bc145c006f018f001bc12cc006f04bb001bc130c006f04cb001bc134c006f04db001bc1384006f0625001bc0224006f0501001bc041c006f0479001bc0424006f0627001bc138c006f04dd001bc1354006f04cd001bc1314006f04bd001bc12d4006f04af001bc1294006f049f001bc1264006f0493001bc122c006f0487001bc1214006f047d001bc0414006f0629001bc0fac006f032b001bc1004006f0015001bc0f14006f04b7001bc144c006f009d001bc0f7c006f03dd001bc0c2c006f0039001bc053c006f01f3001bc028c004500358092800d60c2a0035830b800d60c3200358052800d60c8600358299800d60a560035828f800d60a2e00358204800d6081600358246800d60c3600358213800d60952003582fb800d607ea00358239800d608ea003582fa800d608ae00358282800d60a2a00358286800d609fe0035827a800d6031e00358259800d6097600358261800d6099600358269800d609b600358270800d60c4a00358044800d60a0200358083800d60a2600358290800d60c8a0035823c800d6021200358313800d609c60035826e800d609aa00358266800d6098a0035825e800d6096a00358257800d6094a0035824f800d6093200358249800d6091600358243800d6090a0035823e800d6002600358082800d60c52003581f5800d6065600358200800d6002a003581e2800d6004a00358301800d60256003581e6800d6013a003581ef800d607ba0035822f800d60aae0035828e800d60a5200358298800d600d2003582a6800d60aa2003582ac800d60aba0035831e800d60c420035830e800d60be2003581b0800d6008e003581e3800d606660035802f800d607a6003581bb800d603e600358166800d6004600358051810b2006305630018c0e5c071d002f8205800be024a002f830a800be0c2e002f830c800be014a002f8321800be0a66002f8295800be0a3e002f828b800be0812002f8246800be0c36002f8213800be0952002f82fb800be07ea002f8239800be08ea002f82fa800be08ae002f8282800be0a2a002f8286800be09fe002f827a800be031e002f8259800be0976002f8261800be0996002f8269800be09b6002f8270800be0c4a002f8044800be0a02002f8083800be0212002f8313800be09c6002f826e800be09aa002f8266800be098a002f825e800be096a002f8257800be094a002f824f800be0932002f8249800be0916002f8242800be08fa002f8082800be0c52002f81f5800be001a002f8031800be0756002f8288800be0c06002f8009800be0256002f81e6800be0a26002f804e800be07be002f81ee800be0c42002f830e800be0be2002f8186800be05fa002f8184800be0276002f813c800be0252002f80ac800be0642002f8308800be04da002f8309800be0826002f81b0800be0c6e002f809e800be0666002f812b800be07a6002f81bb800be07a2002f81b8800be07b2038e8012c102c004b01250012c1854004b06170012c1864004b00a50012c190c004b05330012c14ac004b051f0012c145c004b04090012c1234004b061b0012c109c004b04a90012c17dc004b03f50012c11cc004b04750012c17d4004b04570012c1414004b05150012c1434004b04ff0012c13d4004b018f0012c12cc004b04bb0012c130c004b04cb0012c134c004b04db0012c1384004b06250012c0224004b05010012c041c004b01090012c189c004b04e30012c1374004b04d50012c1334004b04c50012c12f4004b04b50012c12bc004b04a50012c127c004b04990012c124c004b048b0012c1214004b047d0012c0414004b06290012c0fac004b000d0012c018c004b03ab0012c004c004b00250017c1004005f00f30017c0cac027500258012800be0816002f8092800be0c2a002f830b800be0c32002f8052800be0c86002f8299800be0a56002f828f800be0a2e002f8204800be091a002f830d800be084e002f8254800be0bee002f81fa800be08e6002f823a800be0bea002f822b800be0a0a002f828a800be0a1a002f827f800be09ea002f80c7800be0966002f825d800be0986002f8265800be09a6002f826d800be09c2002f8312800be0112002f8280800be020e002f8084800be0c4e002f8271800be09ba002f826a800be099a002f8262800be097a002f825a800be095e002f8252800be093e002f824c800be0926002f8245800be090a002f823e800be020a002f8314800be07d6002f8006800be00c6002f81d5800be0c06002f8009800be0256002f8289800be013a002f81ee800be00ba002f8030800be082a002f8209800be04d2002f8129809f2004b06150012c185c004b04090012c102c004b048d0012c186c004b04270012c12a4004b05f70012c0fd4004b04730012c11d4004b05f50012c115c004b05050012c1864004b00a50012c190c004b05330012c14ac004b051f0012c1454004b050d0012c13fc004b04f50012c0494004b05170012c063c004b04b30012c12ec004b04c30012c132c004b04d30012c136c004b04e10012c1894004b00890012c1404004b01070012c144c004b009d0012c0f7c004b03dd0012c03bc004b00ed0012c039c004b01090012c189c004b04e30012c1374004b04d50012c1334004b04c50012c12f4004b04b50012c12bc004b04a50012c127c004b04990012c124c004b048b0012c1214004b047d0012c0414004b06290012c0fac004b000d0012c018c004b03ab0012c1444004b06030012c004c004b012b0012c11e4004b04870012c18dc004b04770012c09b4004b01290012c09f4004b02f30012c0bec004b02fd0012c0bbc004b02eb0012c0e9c004b04650012c047c004b04390012c007c004b04470012c02c4004b01bf0012c01c40155) (ReplayFast.packedGroup 3 0x980c78002609660009825d800260986000982658002609a60009826d8002609c2000983128002601120009828080026020e000982428002608fa00098082800260c52000981f580026065600098200800260c06000980068002604d20009820a80026001200358137800d6089e00358309800d60c2200358190800d6005e00358012800d60a2200358095800d60a260035804e800d607be003581ee800d608be003582ab800d60a3a00358294800d60a6200358034800d60a9a003582a8800d60ab2003582ae800d60ac20035831f800d60a420035813a800d604a6003582f1800d604ae00358223800d601a600358018800d607b200358322800d6006e003580df800d606e20034801bc1024006f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x9830b800260c3200098052800260c8600098299800260a560009828f800260a2a000982868002609fe00098084800260c4e000982718002609ba0009826a80026099a0009826280026097a0009825a80026095e0009825280026093e0009824c8002609260009824580026090e000982ee8002608fe0009800980026024a0009828b8002609ea) (ReplayFast.packedGroup 1 0x260bee000981fa8002608e60009823a8002608f20009820480026081600098246800260c3600098213800260952000982fa8002608ae00098282800260c2a))))
def a13 : List (Nat × Nat) := [(4,0xf007283581a20a004d825c10e070), (18,0x1e00e506b02800e0021), (23,0x1e00e506b02c4140070), (24,0x13f03e81dc0e106f030417c07e)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x25826680096098a0025825e80096096a0025825780096094a0025824f80096093200258249800960916002582428009608fa00258082800960c52002581f580096001a00258031800960756002583018009600260025809580096079a0025828980096013a002581ef8009607ba002582f88009606be002581b180096073a0025818080096078e002580ac80cca001300090012c185c004b06150012c1024004b040b0012c1234004b061b0012c109c004b04a90012c17dc004b03f50012c11cc004b04750012c17d4004b04570012c1414004b06190012c0294004b06430012c14cc004b052b0012c147c004b05150012c1434004b04ff0012c13d4004b01250012c145c004b018f0012c12cc004b04bb0012c130c004b04cb0012c134c004b04db0012c1384004b06250012c0224004b05010012c041c004b03d90012c047c004b00050012c0424004b06270012c138c004b04dd0012c1354004b04cd0012c1314004b04bd0012c12d4004b04af0012c1294004b049f0012c1264004b04930012c122c004b04850012c11f4004b01050012c18a4004b03eb0012c0034004b00630012c0eac004b06030012c004c004b012b0012c0f34004b05130012c0274004b03df0012c0f74004b01290012c09f4004b03010012c0bbc004b05e90012c0d7c004b03690012c183406510009830b800260c2a0009820480026081600098246800260c3600098213800260952000982fb8002607ea000982398002608ea000982fa8002608ae00098282800260c3200098052800260c8600098299800260a560009828f800260a2a000982868002609fe0009827a80026024a0009828b80026031e0009825980026097600098261800260996000982698002609b600098270800260c4a00098044800260a02000980838002607b20009808f80026000a00098084800260c4e000982718002609ba0009826a80026099a0009826280026097a0009825a80026095e0009825280026093e0009824c8002609260009824580026090a0009823e80026020a000983148002607d6000980068002600c6000981d5800260a220009830180026002600098095800260a260009804e8002607be000982f8800260c6e0009823b8002604da0009818c8002601fe00098094800260bf2000981778002606d203288002c00bc000b00250002c102c000b01250002c1854000b06170002c1864000b00a50002c190c000b05330002c14ac000b051f0002c145c000b04090002c1234000b061b0002c109c000b04a90002c17dc000b03f50002c11cc000b04750002c17d4000b04570002c1414000b05150002c1434000b04ff0002c13d4000b018f0002c12cc000b04bb0002c130c000b04cb0002c134c000b04db0002c1384000b06250002c0224000b05010002c041c000b01090002c189c000b04e30002c1374000b04d50002c1334000b04c50002c12f4000b04b50002c12bc000b04a50002c127c000b04990002c124c000b048b0002c1214000b047d0002c0414000b06290002c0fac000b000d0002c018c000b03ab0002c180c000b00130002c04ac000b04790002c121c000b05130002c0274000b03df0002c0f74000b045f0002c164c000b03c50002c0cac000b031d0002c1004000b00150002c0014001306370004c15ec0013026d0004c04a4001303c30004c0bcc001302f90004c0bbc001302eb0004c0b94001304650004c047c001301ad0004c10e4001304470004c113c001303b50004c01ec0013009f0004c01cc0013029b0004c0244001302290004c0e8400450005820480016081600058246800160c3600058213800160952000582fb8001607ea000582398001608ea000582fa8001608ae00058282800160c2a0005830b800160c3200058052800160c8600058299800160a560005828f800160a2a000582868001609fe0005827a80016024a0005828b80016031e0005825980016097600058261800160996000582698001609b600058270800160c4a00058044800160a02000580838001608f200058084800160c4e000582718001609ba0005826a80016099a0005826280016097a0005825a80016095e0005825280016093e0005824c8001609260005824580016090e000582428001608fa0005800980016020a000583148001607d6000581958001608020005800a80016078a0005801780016004a000580068001600c6000581d58001602560005825b800160a260005804e8001607be000581ee8001608be000582c9800160012000580948001604fa000581e18001605e60005817d8001605de000581758001605ca00058129800160bc60005823280016023e0005821c80016088e00058227800160826000580a78001601320005803980016000a00358048800820013040b0004c0494001306150004c185c001306190004c0294001306430004c14cc0013052b0004c147c001305170004c10240013048d0004c186c001304270004c12a4001305f70004c0fd4001304730004c11d4001305f50004c115c001305050004c14540013050d0004c13fc001304f50004c063c001304b30004c12ec001304c30004c132c001304d30004c136c001304e10004c1894001300890004c1404001301070004c0424001306270004c138c001304dd0004c1354001304cd0004c1314001304bd0004c12d4001304af0004c12940013049f0004c1264001304930004c122c001304850004c11f4001301050004c18a4001303eb0004c0034001300630004c0eac001305110004c180c001300130004c04ac001304790004c121c001301890004c126c001305130004c0274001303df0004c0f740013045f0004c155c0013051d0004c14a4001305310004c01a40013054d0004c1544001305590004c15740013063d0004c18840013061f0004c1874001306110004c184c00130009001ac09e4006b02f3001ac0be4006b02fb001ac0c04006b02eb001ac1194006b011f001ac0e2c006b0047001ac111c006b01bf001ac0044006b006d001ac0dc406ed) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x6150002c185c000b06190002c0294000b06430002c14cc000b052b0002c147c000b05170002c1024000b048d0002c186c000b04270002c12a4000b05f70002c0fd4000b04730002c11d4000b05f50002c115c000b05050002c1454000b050d0002c13fc000b04f50002c063c000b04b30002c12ec000b04c30002c132c000b04d30002c136c000b04e10002c1894000b00890002c1404000b01070002c0424000b06270002c138c000b04dd0002c1354000b04cd0002c1314000b04bd0002c12d4000b04af0002c1294000b049f0002c1264000b04930002c122c000b04850002c11f4000b01050002c18a4000b03eb0002c004c000b012b0002c144c000b009d0002c0f7c000b045f0002c155c000b051d0002c14a4000b05310002c01a4000b054d0002c1544000b05590002c1574000b05610002c18fc000b06030002c0034000b03ab0002c018c000b00050004c1844001301290004c0024004b02f302b140016000a0025820580096024a0025830a800960c2e0025830c80096014a00258321800960a6600258295800960a3e0025828b80096081200258246800960c3600258213800960952002582fb8009607ea002582398009608ea002582fa8009608ae00258282800960a2a002582868009609fe0025827a80096031e0025825980096097600258261800960996002582698009609b600258270800960c4a00258044800960a0200258083800960212002583138009609c60025826e8009609aa) (ReplayFast.packedGroup 0 0xb040b0002c0494000b))))
def a14 : List (Nat × Nat) := [(2,0xf00728358140070)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x298061800a60a2600298290800a6000a002982fe800a60a36002980ab800a608f200298084800a60c4e00298271800a609ba0029826a800a6099a00298262800a6097a0029825a800a6095e00298252800a6093e0029824c800a6092600298245800a6090e00298242800a608fa0029800c800a6075600298082800a60c52002981f5800a6002600298095800a6079a0029804e800a607be002981ee800a608be002982c9800a6080200298195800a6003e00298079800a6009600298049800a603ea00298041800a6007200298223800a606ba00298039800a6078e00298198800a601d600298209800a60052002e800fc186c003f05f7000fc08dc003f0233031b40026024a00098289800260c2a0009830b800260c3200098052800260c8600098299800260a560009829080026000a000982fe800260a3600098205800260a3e0009828b80026081200098246800260c3600098213800260952000982fb8002607ea000982398002608ea000982fa8002608ae00098282800260a2a000982868002609fe0009827a80026031e0009825980026097600098261800260996000982698002609b600098270800260c4a00098044800260a0200098083800260212000983138002609c60009826e8002609aa0009826680026098a0009825e80026096a0009825780026094a0009824f80026093200098249800260916000982428002608fa00098082800260c52000981f58002600260009809580026079a0009804e8002607be000981ee8002608be000982ab800260a3a00098294800260a6200098034800260a9a000982a8800260ab2000982ae800260ac20009831f8002607860009817d8002605fa00098180800260012001f80ab8007e004a001f82308007e001a001f82b18007e05ce001f81788007e05da001f82278007e088e001f80218007e016a001f800f800d6080200358195800d606ba003581e3800d6066200358209800d6005200358017800d6046e00358119818da005f04130017c004c005f01250017c1854005f06170017c1864005f00a50017c190c005f05330017c14ac005f051f0017c145c005f04090017c102c005f048d0017c186c005f04270017c12a4005f05f70017c0fd4005f04730017c11d4005f05f50017c115c005f05050017c1454005f050d0017c13fc005f04f50017c063c005f04b30017c12ec005f04c30017c132c005f04d30017c136c005f04e10017c1894005f00890017c1404005f01070017c0424005f06270017c138c005f04dd0017c1354005f04cd0017c1314005f04bd0017c12d4005f04af0017c1294005f049f0017c1264005f04930017c122c005f04850017c11f4005f01050017c18a4005f03eb0017c1004005f032b0017c144c005f05210017c0014005f05fd0017c146c005f01570017c11e4005f04870017c0064005f03ab0017c03cc005f02490017c012c005f039f0017c01440065001f830c8007e014a001f82048007e0816001f82468007e0c36001f82138007e0952001f82fb8007e07ea001f82398007e08ea001f82fa8007e08ae001f82828007e0c2a001f830b8007e0c86001f82998007e0a56001f828f8007e0a2a001f82868007e09fe001f827a8007e024a001f828b8007e031e001f82598007e0976001f82618007e0996001f82698007e09b6001f82708007e0c4a001f80448007e0a02001f80838007e0872001f80618007e08f2001f80848007e0c4e001f82718007e09ba001f826a8007e099a001f82628007e097a001f825a8007e095e001f82528007e093e001f824c8007e0926001f82458007e090e001f82428007e08fa001f800c8007e0756001f82898007e013a001f81ee8007e07be001f817e8007e05f6001f81e18007e00b2001f804c8007e0096001f80498007a004b032f00ae400360c2e000d830a800360812000d820580036091a000d830d80036084e000d8254800360bee000d81fa8003608e6000d823a800360bea000d822b800360a0a000d830c80036014a000d8321800360a66000d8295800360a3e000d828a800360a1a000d827f8003609ea000d8092800360a2e000d80c7800360966000d825d800360986000d82658003609a6000d826d8003609c2000d8312800360112000d828080036020e000d81ec80036023e000d8289800360a42000d8002800360bfa000d828d8003602ae000d823c800360212000d83138003609c6000d826e8003609aa000d826680036098a000d825e80036096a000d825780036094a000d824f800360932000d8249800360916000d824380036090a000d823e800360032000d81d580036013a000d81ee8003607be000d81808003605f2000d81e1800360026000d80c4800360936000d828e800360a52000d8298800360c42000d830f8003608c2000d8008800360422000d80c18003600da000d80fa80036070a000d81a180036082a000d802a800360076004a8004c1854001306170004c10240013040b0004c12340013061b0004c109c001304a90004c17dc001303f50004c11cc001304750004c17d4001304570004c1414001306190004c0294001306430004c14cc0013052b0004c147c001305150004c1434001304ff0004c13d4001301250004c145c0013018f0004c12cc001304bb0004c130c001304cb0004c134c001304db0004c1384001306250004c0224001305010004c041c001305130004c0274001303dd0004c0f7c001303010004c0bec001302f90004c1484001300050004c17f40013051b0004c0424001306270004c138c001304dd0004c1354001304cd0004c1314001304bd0004c12d4001304af0004c12940013049f0004c1264001304930004c122c001304850004c11f4001301050004c18a4001303eb0004c004c0013012b0004c11e4001304870004c06240013049b0004c18840013061f0004c1074001300630004c0bcc001302e50004c09f4001304650004c047c0013044f0004c1824001301d90004c0574001303810004c1184001300110004c01b4070d) (ReplayFast.packedGroup 3 0x4bd0014c12d4005304af0014c12940053049f0014c1264005304930014c122c005304870014c12140053047d0014c0064005303ab0014c0274005303dd0014c117c005305930014c00a4006b0059001ac0264006b004b001ac024c006b0083001ac01cc088d0029830c800a6014a00298204800a6081600298246800a60c3600298213800a60952002982fb800a607ea00298239800a608ea002982fa800a608ae00298282800a60c2a0029830b800a60c8600298299800a60a560029828f800a60a2a00298286800a609fe0029827a800a6024a0029828b800a6031e00298259800a6097600298261800a6099600298269800a609b600298270800a60c4a00298044800a60a0200298083800a60872))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4ff0014c13d4005301250014c145c0053018f0014c12cc005304bb0014c130c005304cb0014c134c005304db0014c1384005306250014c0224005305010014c041c005304390014c030c005305130014c1484005300050014c17f40053051b0014c055c005304790014c0424005306270014c138c005304dd0014c1354005304cd0014c13140053) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x4a90014c17dc005303f50014c11cc005304750014c17d4005304570014c1414005306150014c185c005306430014c14cc0053052b0014c147c005305150014c14340053) (ReplayFast.packedGroup 0 0x14c1864005300a50014c10240053040b0014c12340053061b0014c109c0053))))))
def a15 : List (Nat × Nat) := [(4,0x1e00e505f8280134070), (6,0x7c03c01ca0bf05001fc0e001f), (15,0xe5067824812208f), (18,0x2000f907283841ae0b8), (20,0x1e00e505802b814007001f00ec03e01a), (23,0x1e00e5058028013008e038016007c03800f806802c010)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x50007c17f4001f051b0007c1024001f040b0007c1234001f061b0007c109c001f04a90007c17dc001f03f50007c11cc001f04750007c17d4001f04570007c1414001f051f0007c1454001f050d0007c13fc001f04f50007c145c001f018f0007c12cc001f04bb0007c130c001f04cb0007c134c001f04db0007c1384001f06250007c0224001f05010007c041c001f01570007c11e4001f01090007c189c001f04e30007c1374001f04d50007c1334001f04c50007c12f4001f04b50007c12bc001f04a50007c127c001f04990007c124c001f048b0007c121c001f04850007c11f4001f00190007c0eac001f009d0007c0f74001f00290007c003c006b0035001bc012c006f0059001bc03cc006f00170200400d6000a00358205800d6024a0035830a800d60c2e0035830c800d6014a00358321800d60a6600358295800d60a3e0035828b800d6081200358246800d60c3600358213800d60952003582fb800d607ea00358239800d608ea003582fa800d608ae00358282800d60a2a00358286800d609fe0035827a800d6031e00358259800d6097600358261800d6099600358269800d609b600358270800d60c4a00358044800d60a0200358083800d6021200358313800d609c60035826e800d609aa00358266800d6098a0035825e800d6096a00358257800d6094a0035824f800d6093200358249800d6091600358242800d608fa00358082800d60c52003581f5800d6002600358095800d60a260035804e800d607be003581ee800d608be003582ab800d60a3a00358294800d60a6200358034800d60a9a003582a8800d60ab2003582ae800d60ac20035831f800d60c7a00358310800d60c3e00358062800d603ea0035801c800d6006e0035801a800fe0782003f8065800fe0192003f82af800fe082a003f81a180e12006f0013001bc00e4006f03bf001bc0494006f0513001bc1854006f0617001bc1864006f00a5001bc190c006f0533001bc14ac006f0521001bc0014006f05fd001bc146c006f0409001bc102c006f048d001bc186c006f0427001bc12a4006f05f7001bc0fd4006f0473001bc11d4006f05f5001bc115c006f0505001bc147c006f0515001bc1434006f04ff001bc13d4006f0517001bc063c006f04b3001bc12ec006f04c3001bc132c006f04d3001bc136c006f04e1001bc1894006f0089001bc1404006f0107001bc0274006f03df001bc0f74006f045f001bc155c006f051d001bc14a4006f0531001bc01a4006f054d001bc1544006f0559001bc1574006f063d001bc18ec006f0621001bc187c006f03d9001bc0764006f005f001bc047c006f0381001bc157c006f01e7001bc0e1c006f0303001bc07ac006f01c1001bc00940ab5003581db800d6077e003581e6800d60ac6003581b3800d60062003581c6800d607aa00358303800d6017a003581ae800d607660035819180a9a001f00290007c0494001f05130007c1854001f06170007c1864001f00a50007c190c001f05330007c14ac001f05210007c0014001f05fd0007c146c001f04090007c102c001f048d0007c186c001f04270007c12a4001f05f70007c0fd4001f04730007c11d4001f05f50007c115c001f05050007c147c001f05150007c1434001f04ff0007c13d4001f05170007c063c001f04b30007c12ec001f04c30007c132c001f04d30007c136c001f04e10007c1894001f00890007c1404001f01070007c055c001f04790007c0424001f06270007c138c001f04dd0007c1354001f04cd0007c1314001f04bd0007c12d4001f04af0007c1294001f049f0007c1264001f04930007c122c001f04870007c1214001f047d0007c0064001f03ab0007c004c001f009d0007c0f7c001f03dd0007c117c001f05570007c1474001f05290007c14c4001f00690007c1534001f05510007c1564001f055d0007c18f4001f06210007c187c001f03b90007c0c34001f03050007c0c24001f02af0007c0aac001f02ad0007c0094001f04010007c10cc001f042d0007c1184001f00590007c031c001f00b90007c012c001f00530007c03dc001f00f50007c0854001f055f0007c0e14001f03430007c0f24001f04150007c003c008900298092800a60a260029830a800a60c2e0029830c800a6014a00298321800a60a6600298295800a60a4200298002800a60bfa0029828d800a6081200298205800a6091a0029830d800a6084e00298254800a60bee002981fa800a608e60029823a800a60bea0029822b800a60a0a0029828f800a60a2a00298286800a609fe0029827a800a60a2e002980c7800a609660029825d800a6098600298265800a609a60029826d800a609c200298312800a6011200298280800a6020e002980ab800a608f200298084800a60c4e00298271800a609ba0029826a800a6099a00298262800a6097a0029825a800a6095e00298252800a6093e0029824c800a6092600298245800a6090e00298242800a608fa0029800c800a6075600298009800a6020a00298314800a607d60029804e800a607ba00298014800d6006a00378049800de00960037802c800de025e0037819581002006b03b9001ac1864006b00a5001ac1024006b040b001ac1234006b061b001ac109c006b04a9001ac17dc006b03f5001ac11cc006b0475001ac17d4006b0457001ac1414006b0615001ac185c006b0643001ac14cc006b052b001ac147c006b0515001ac1434006b04ff001ac13d4006b0125001ac145c006b018f001ac12cc006b04bb001ac130c006b04cb001ac134c006b04db001ac1384006b0625001ac0224006b0501001ac041c006b0439001ac030c006b0109001ac189c006b04e3001ac1374006b04d5001ac1334006b04c5001ac12f4006b04b5001ac12bc006b04a5001ac127c006b0499001ac124c006b048b001ac1214006b047d001ac11e4006b0487001ac144c006b009d001ac0f7c006b008f001ac0234006b0081001ac01ec006b047f001ac10cc006b05dd001ac0ac4006b0477001ac01ac0859) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x3f828f800fe0a2e003f8204800fe091a003f830d800fe084e003f8254800fe0bee003f81fa800fe08e6003f823a800fe0bea003f822b800fe0a0a003f828a800fe0a1a003f827f800fe09ea003f80c7800fe0966003f825d800fe0986003f8265800fe09a6003f826d800fe09c2003f8312800fe0112003f8280800fe020e003f8084800fe0c4e003f8271800fe09ba003f826a800fe099a003f8262800fe097a003f825a800fe095e003f8252800fe093e003f824c800fe0926003f8245800fe090a003f823e800fe020a003f8314800fe07d6003f8095800fe079a003f8289800fe013a003f81ee800fe0a42003f828e800fe0a52003f8298800fe079e003f8190800fe06ce003f81ae800fe08ca003f8197800fe08c2003f81088060a006f061b001bc17dc006f0241001bc08f40c6d0035830a800d60c2e00358204800d6081600358246800d60c3600358213800d60952003582fb800d607ea00358239800d608ea003582fa800d608ae00358282800d60c3200358052800d60c8600358299800d60a560035828f800d60a2a00358286800d609fe0035827a800d6024a0035828b800d6031e00358259800d6097600358261800d6099600358269800d609b600358270800d60c4a00358044800d60a0200358083800d60a260035804e800d607ba0035802c800d601e60035800b81002001f01250007c144c001f06150007c185c001f06190007c0294001f06430007c14cc001f052b0007c1484001f) (ReplayFast.packedGroup 1 0x3f8009800fe0072003f8002800fe0816003f8092800fe0c2a003f830b800fe0c32003f8052800fe0c86003f8299800fe0a56))))
def a16 : List (Nat × Nat) := [(7,0xf007282f814007001f00ec03e01a), (20,0xf007282b814007001f00ec03e01a), (26,0x3c01ca0b005781c004201f), (27,0xe506782bc12408f), (31,0x17e07803bc1ca0af05001c00bc03e)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4d90017c0494005f05130017c1484005f00050017c17f4005f051b0017c1024005f040b0017c1234005f061b0017c109c005f04a90017c17dc005f03f50017c11cc005f04750017c13d4005f05170017c136c005f04e10017c1894005f00890017c1404005f01070017c055c005f04790017c1374005f04d50017c1334005f04c50017c12f4005f04b50017c12bc005f04a50017c127c005f04990017c124c005f048b0017c121c005f04850017c11f4005f00190017c0eac005f01050017c18a4005f03eb0017c004c005f012b0017c0f34005f009d0017c0f7c005f03dd0017c188c005f061f0017c001c005f04390017c030c005f002f0026c0c8c009b001f0026c1004009b00590026c0264009b004b0026c0144009b00930026c07d4009b008f0026c00e4009b03b30026c0d74009b03c70026c0cc4009b032f0026c104c009b04610026c02ec009b00330026c11dc009b05dd0026c11fc009b007d0026c10cc009b02d5014f400ce004e00338000800ca005f01250017c144c005f06150017c185c005f06190017c0294005f06430017c14cc005f052b0017c1484005f00050017c17f4005f051b0017c1024005f040b0017c1234005f061b0017c109c005f04a90017c17dc005f03f50017c11cc005f04750017c17d4005f04570017c1414005f051f0017c1454005f050d0017c13fc005f04f50017c145c005f018f0017c12cc005f04bb0017c130c005f04cb0017c134c005f04db0017c1384005f06250017c0224005f05010017c041c005f01570017c11e4005f01090017c189c005f04e30017c1374005f04d50017c1334005f04c50017c12f4005f04b50017c12bc005f04a50017c127c005f04990017c124c005f048b0017c121c005f04850017c11f4005f00190017c0eac005f009d0017c0f74005f002f0026c012c009b00590079400be0012002f8003800be024a002f8289800be0c2a002f830b800be0c32002f8052800be0c86002f8299800be0a56002f8290800be000a002f82fe800be0a36002f8204800be0816002f8246800be0c36002f8213800be0952002f82fb800be07ea002f8239800be08ea002f82fa800be08ae002f8282800be0a3e002f828a800be0a1a002f827f800be09ea002f828b800be031e002f8259800be0976002f8261800be0996002f8269800be09b6002f8270800be0c4a002f8044800be0a02002f8083800be02ae002f8084800be0c4e002f8271800be09ba002f826a800be099a002f8262800be097a002f825a800be095e002f8252800be093e002f824c800be0926002f8245800be090a002f823e800be020a002f8314800be07d6002f8009800be0256002f81e6800be013a002f81ee800be00a2002f80a2800be03ea002f801c800be006a002f81ae800be078e002f8198800be065e002f8209800be08c2002f802b800be0176002f8022800be0bba002f823b800be004e002f801780136000200328022c0014008b040b0022c0494008b06150022c185c008b06190022c0294008b06430022c14cc008b052b0022c147c008b05170022c1024008b048d0022c186c008b04270022c12a4008b05f70022c0fd4008b04730022c11d4008b05f50022c115c008b05050022c1454008b050d0022c13fc008b04f50022c063c008b04b30022c12ec008b04c30022c132c008b04d30022c136c008b04e10022c1894008b00890022c1404008b01070022c0424008b06270022c138c008b04dd0022c1354008b04cd0022c1314008b04bd0022c12d4008b04af0022c1294008b049f0022c1264008b04930022c122c008b04850022c11f4008b01050022c18a4008b03eb0022c004c008b012b0022c0f34008b035d0022c181c008b06050022c0d7c008b03c90022c10e4008b00c30022c144c008b05210022c17f4008b051b0022c11e4008b04870022c17cc008b047f0022c043c008b05fb0022c050c008b03290022c0f54008b03690022c0f64072100358049800d6009e0035830c800d6014a00358204800d6081600358246800d60c3600358213800d60952003582fb800d607ea00358239800d608ea003582fa800d608ae00358282800d60c2a0035830b800d60c8600358299800d60a560035828f800d60a2a00358286800d609fe0035827a800d6024a0035828b800d6031e00358259800d6097600358261800d6099600358269800d609b600358270800d60c4a00358044800d60a0200358083800d6087200358061800d608f200358084800d60c4e00358271800d609ba0035826a800d6099a00358262800d6097a0035825a800d6095e00358252800d6093e0035824c800d6092600358245800d6090e00358242800d608fa0035800c800d6020a00358314800d607d600358289800d6013a003581ee800d6078a00358195800d6063a00358200800d600b20035804c800d6004600358047800d60742003582c1800d6076600358114811fa000f018f0003c12cc000f04bb0003c130c000f04cb0003c134c000f05f50003c115c000f05050003c1854000f06170003c1864000f00a50003c190c000f05330003c14ac000f051f0003c1454000f050d0003c13fc000f01090003c189c000f04e30003c137c000f000f0003c1364000f01250003c144c000f05210003c0014000f05fd0003c146c000f04090003c102c000f048d0003c186c000f04270003c12a4000f05f70003c0fd4000f04730003c11d4000f04f50003c145c000f04db0003c1384000f06250003c0224000f05010003c041c000f01570003c11e4000f04dd0003c1354000f04cd0003c1314000f04bd0003c12d4000f04af0003c1294000f049f0003c1264000f04930003c122c000f04870003c1214000f047d0003c0064000f03ab0003c0414000f06290003c0fac000f00130003c04ac000f05f30003c0edc000f00350003c012c000f004d0003c07d4000f00370003c00fc000f02a70003c0ecc000f02970003c18dc000f047f0003c0c44000f010f0003c17ec000f00070022c0ca4008b000b0022c0cac0801) (ReplayFast.packedGroup 4 0x4d8092801360a26004d830a801360c2e004d830c80136014a004d8321801360a66004d8295801360a42004d8002801360bfa004d828d801360812004d820580136091a004d830d80136084e004d8254801360bee004d81fa8013608e6004d823a801360bea004d822b801360a0a004d828f801360a2a004d82868013609fe004d827a801360a2e004d80c7801360966004d825d801360986004d82658013609a6004d826d8013609c2004d8312801360112004d828080136020e004d823c801360212004d83138013609c6004d826e8013609aa004d826680136098a004d825e80136096a004d825780136094a004d824f801360932004d8249801360916004d8243801360bba004d823f80136021e004d80a2801360126004d804e8013607ba004d81ef80136005e004d818280136061a004d81dc8013609be004d800480136001e004d826c8013602ae004d82428013608fa004d800c80136020a004d83148013607d6004d8009801360256004d81e6801360646004d81208013606be004d821c801360792004d806180136011e004d80a1801360766004d81ea80b42005f018f0017c12cc005f04bb0017c130c005f04cb0017c134c005f05f50017c115c005f05050017c1854005f06170017c1864005f00a50017c190c005f05330017c14ac005f051f0017c1454005f050d0017c13fc005f01090017c189c005f04e30017c137c005f00090017c003c005f))
def a17 : List (Nat × Nat) := [(3,0x1e00e505f02c015e0a003800f803e01a), (23,0xf007282c014009a03800f803e01a), (25,0x11804c016007002000f8064022007), (26,0x47c1e00e5070834415c09a04701c007c01f), (34,0x15a08003c01ca0d005f02b814008e04501c00bc01a), (38,0x47c1e00e5050026811e08703800f803e01a)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4b50005c12bc001704a50005c127c001704990005c124c0017048b0005c121c001704850005c11f4001700190005c0eac001700130005c0414001706290005c0fac0017009d0005c0f740017002f0005c002c0047004b0011c01640047012f0011c0cac0801000b80178002e0772000b82048002e0816000b82468002e0c36000b82138002e0952000b82fb8002e07ea000b82398002e08ea000b82fa8002e08ae000b82828002e0c2a000b830b8002e0c32000b80528002e0c86000b82998002e0a56000b828f8002e0a2a000b82868002e09fe000b827a8002e024a000b828b8002e031e000b82598002e0976000b82618002e0996000b82698002e09b6000b82708002e0c4a000b80448002e0a02000b80838002e08f2000b80848002e0c4e000b82718002e09ba000b826a8002e099a000b82628002e097a000b825a8002e095e000b82528002e093e000b824c8002e0926000b82458002e090e000b82428002e08fa000b800c8002e0a26000b804e8002e07be000b80498002e0016002382008008e055e0023815a8008e0872002380298008e085a002380618008e011a00238035811da001700510005c004c001700050005c1854001706170005c10240017040b0005c12340017061b0005c109c001704a90005c17dc001703f50005c11cc001704750005c17d4001704570005c1414001706190005c0294001706430005c14cc0017052b0005c147c001705150005c1434001704ff0005c13d4001701250005c145c0017018f0005c12cc001704bb0005c130c001704cb0005c134c001704db0005c1384001706250005c0224001705010005c041c001705130005c0274001703dd0005c0f7c0017002f0005c0c34001703090005c0094001704610005c0424001706270005c138c001704dd0005c1354001704cd0005c1314001704bd0005c12d4001704af0005c12940017049f0005c1264001704930005c122c001704850005c11f4001701050005c18a4001703eb0005c04ac001703cd0005c01640017000b0011c11dc00470023001ac0c8c006b0649001ac0f1c006b0331001ac104c006b00bb00194008e0bee002381fa8008e08e60023823a8008e0812002382058008e091a0023830d8008e084e002382548008e0bea0023822b8008e0a0a0023830a8008e0c2e0023830c8008e014a002383218008e0a66002382958008e0a3e0023828a8008e0a1a0023827f8008e0212002383138008e09c60023826e8008e09aa002382668008e098a0023825e8008e096a002382578008e094a0023824f8008e0932002382498008e0916002382428008e08fa002380058008e08ee002380498008e09ea002380928008e0a2e002380c78008e09660023825d8008e0986002382658008e09a60023826d8008e09c2002383128008e0112002382808008e020e002382898008e013a002381ee8008e07be002380178008e0612002381dc8008e09be002380048008e001e0023826c8008e0a42002380028008e0bfa0023828d8008e02ae0023823c8008e090e0023800c8008e020a002383148008e07d6002380098008e0256002381e68008e00460035821c800d6006a003f8061800fe011a003f8324800fe075e003f8038800fe0c12003f8303800fe057a04468011c17dc004703f50011c11cc004704750011c10240047040b0011c12340047061b0011c109c004704a90011c17d4004704570011c1414004706150011c185c004706190011c0294004706430011c14cc0047052b0011c147c004705150011c1434004704ff0011c0424004706270011c138c004704dd0011c1354004704cd0011c1314004704bd0011c12d4004704af0011c12940047049f0011c1264004704930011c122c004704850011c11f4004704770011c18dc004701f50011c01e4004700130011c0014004704f50011c0494004705170011c063c004704b30011c12ec004704c30011c132c004704d30011c136c004704e10011c1894004700890011c1404004701070011c144c0047009d0011c0f74004703df0011c0c34004703090011c0094004704610011c0ee4004704cf0011c0edc004702ab0011c0ab40047003f0011c0a5c004704330011c10b4004702a30011c000c004700b90011c0ebc004700770011c0a2c0047006700d14002e0c2a000b830b8002e0812000b82058002e091a000b830d8002e084e000b82548002e0bee000b81fa8002e08e6000b823a8002e0bea000b822b8002e0a0a000b830c8002e014a000b83218002e0a66000b82958002e0a3e000b828a8002e0a1a000b827f8002e09ea000b80928002e0a2e000b80c78002e0966000b825d8002e0986000b82658002e09a6000b826d8002e09c2000b83128002e0112000b82808002e020e000b82898002e013a000b81ee8002e00b2000b81d18002e03ea000b80278002e005e000b81dc8002e0a42000b80028002e0bfa000b828d8002e02ae000b823c8002e0212000b83138002e09c6000b826e8002e09aa000b82668002e098a000b825e8002e096a000b82578002e094a000b824f8002e0932000b82498002e0916000b82438002e090a000b823e8002e0032000b80828002e0c52000b81f58002e0026000b80958002e0be6000b82ee8002e0622000b823f8002e021e000b82fd8002e009a000b80298002e007e000b80058008e0652002381e28008a00a7004d0029c177400a701450029c185400a706170029c102400a7040b0029c123400a7061b0029c109c00a704a90029c17dc00a703f50029c11cc00a704750029c17d400a704570029c141400a706190029c029400a706430029c14cc00a7052b0029c147c00a705150029c143400a704ff0029c13d400a701250029c145c00a7018f0029c12cc00a704bb0029c130c00a704cb0029c134c00a704db0029c138400a706250029c022400a705010029c041c00a705130029c027400a703dd0029c0f7c00a7002f0029c0c3400a705210029c001400a705fd0029c146c00a701570029c002400a700130029c00d40089) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x23830c8008e014a002383218008e0a66002382958008e0a3e0023828b8008e0812002382468008e0c36002382138008e0952002382fb8008e07ea002382398008e08ea002382fa8008e08ae002382828008e0a2a002382868008e09fe0023827a8008e031e002382598008e0976002382618008e0996002382698008e09b6002382708008e0c4a002380448008e0a02002380838008e0212002383138008e09c60023826e8008e09aa002382668008e098a0023825e8008e096a002382578008e094a0023824f8008e0932002382498008e0916002382428008e08fa002380828008e0c52002381f58008e0026002380958008e079a002382898008e013a002381ef8008e0be2002382008008e06560023800f8008e04560023804a8008e049a002381398008e056a002383248008e073e0023813080892001701250005c144c001706150005c185c001706190005c0294001706430005c14cc0017052b0005c1484001700050005c17f40017051b0005c10240017040b0005c12340017061b0005c109c001704a90005c17dc001703f50005c11cc001704750005c17d4001704570005c14140017051f0005c14540017050d0005c13fc001704f50005c145c0017018f0005c12cc001704bb0005c130c001704cb0005c134c001704db0005c1384001706250005c0224001705010005c041c001701570005c11e4001701090005c189c001704e30005c1374001704d50005c1334001704c50005c12f40017) (ReplayFast.packedGroup 0 0x2382ee8008e082a002382058008e024a0023830a8008e0c2e))))
def a18 : List (Nat × Nat) := [(5,0x78039414009a03800f803e01a), (17,0xf007282f014009a04581c0038010)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x2d8000800b60662002d8165800b606ba002d8216800b6078a002d800180082000306150000c185c000304090000c102c0003048d0000c186c000304270000c12a4000305f70000c0fd4000304730000c11d4000305f50000c115c000305050000c1864000300a50000c190c000305330000c14ac0003051f0000c14540003050d0000c13fc000304f50000c0494000305170000c063c000304b30000c12ec000304c30000c132c000304d30000c136c000304e10000c1894000300890000c1404000301070000c144c0003009d0000c0f74000300590000c0e8c000304790000c0424000306270000c138c000304dd0000c1354000304cd0000c1314000304bd0000c12d4000304af0000c12940003049f0000c1264000304930000c122c000304870000c12140003047d0000c0064000301050000c18a4000303eb0000c004c0003012b0000c0f34000304130000c0004005b00330016c0084005b03c70016c0f1406b90027830a8009e0c2e002782048009e0816002782468009e0c36002782138009e0952002782fb8009e07ea002782398009e08ea002782fa8009e08ae002782828009e0c32002780528009e0c86002782998009e0a560027828f8009e0a2a002782868009e09fe0027827a8009e024a0027828b8009e031e002782598009e0976002782618009e0996002782698009e09b6002782708009e0c4a002780448009e0a02002780838009e0a260027804e8009e07ba0027802c8009e0746002780848009e0c4e002782718009e09ba0027826a8009e099a002782628009e097a0027825a8009e095e002782528009e093e0027824c8009e0926002782458009e090a0027823e8009e0bba0027823b8009e0a42002780028009e0bfa0027828d8009e02ae0027823c8009e090e0027800c8009e00260027825b8009e07be002782f88009e074e00278013800b6005a002f82bf800be0afa002f8209800be088e002f8198800be0586002f8131800be044e002f81d8800be005e003580d6800d6061e003580d2800d6013e003581cb800d600720035821c800d608ca0035808f800d603ee008c8017c0e8c005f040b0017c0494005f06150017c185c005f06190017c0294005f06430017c14cc005f052b0017c147c005f05170017c1024005f048d0017c186c005f04270017c12a4005f05f70017c0fd4005f04730017c11d4005f05f50017c115c005f05050017c1454005f050d0017c13fc005f04f50017c063c005f04b30017c12ec005f04c30017c132c005f04d30017c136c005f04e10017c1894005f00890017c1404005f01070017c0424005f06270017c138c005f04dd0017c1354005f04cd0017c1314005f04bd0017c12d4005f04af0017c1294005f049f0017c1264005f04930017c122c005f04850017c11f4005f01050017c18a4005f03eb0017c04ac005f03cd0017c144c005f009d0017c0f7c005f03b90017c1924005f02ad0017c0f14005f04390017c0084005f00c30017c02440119) (ReplayFast.packedGroup 4 0x18f0000c12cc000304bb0000c130c000304cb0000c134c000304db0000c1384000306250000c0224000305010000c041c000305130000c0274000303dd0000c0164000303a30000c11e4000301090000c189c000304e30000c1374000304d50000c1334000304c50000c12f4000304b50000c12bc000304a50000c127c000304990000c124c0003048b0000c121c000304850000c11f4000300190000c0014000301050000c18a4000303eb0000c004c0003012b0000c0f34000300030000c02e4000300210000c0004005f03c50017c0cc406b9002d830a800b60c2e002d8204800b60816002d8246800b60c36002d8213800b60952002d82fb800b607ea002d8239800b608ea002d82fa800b608ae002d8282800b60c32002d8052800b60c86002d8299800b60a56002d828f800b60a2a002d8286800b609fe002d827a800b6024a002d828b800b6031e002d8259800b60976002d8261800b60996002d8269800b609b6002d8270800b60c4a002d8044800b60a02002d8083800b60a26002d804e800b607ba002d802c800b60746002d8084800b60c4e002d8271800b609ba002d826a800b6099a002d8262800b6097a002d825a800b6095e002d8252800b6093e002d824c800b60926002d8245800b6090a002d823e800b60bba002d823b800b608f2002d8243800b60032002d8002800b6020a002d8314800b607d6002d8009800b60256002d81e6800b607be002d80d6800b6061e002d804f800b6077a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x180208000600760001826c8000608fe0001820a800060bba0001816b8000608ee000180118000600b200018013800060092000180278000600a2000180498000603ea0001801c80006005a000181dc800060612000180128000608c2000180008000e085a000381588000e055a000382198000e0872000380618000e011a000380478000e00ea0003803f8000e0a6e000382a18000e0a92053a8000c1854000306170000c10240003040b0000c12340003061b0000c109c000304a90000c17dc000303f50000c11cc000304750000c17d4000304570000c1414000306190000c0294000306430000c14cc0003052b0000c147c000305150000c1434000304ff0000c13d4000301250000c145c0003) (ReplayFast.packedGroup 1 0x609be0001804e8000607be000181ee800060a3a00018294800060a6200018005800060086))))
def a19 : List (Nat × Nat) := [(0,0x3a01b64c90633127082840c0f007503981ca0e106b82f814009e04d01c00bc05b02780f803e00e)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<817 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<817 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<817 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<817 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<817 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<817 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<817 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<817 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<817 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<817 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<817 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<817 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<817 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<817 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<817 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<817 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<817 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<817 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<817 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<817 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<817 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<817 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<817 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<817 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<817 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<817 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<817 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<817 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<817 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<817 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<817 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<817 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<817 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<817 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<817 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<817 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<817 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<817 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<817 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<817 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<817 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<817 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<817 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<817 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<817 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<817 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<817 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<817 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<817 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<817 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<817 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<817 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<817 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<817 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<817 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<817 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<817 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<817 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<817 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<817 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<817 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 64, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<817 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg62 : ∀ i : Fin 64, outRef (3968+i.val)%2≠0 → outRef (3968+i.val)/2<817 ∧ newAt (outRef (3968+i.val)/2)=(3968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg63 : ∀ i : Fin 64, outRef (4032+i.val)%2≠0 → outRef (4032+i.val)/2<817 ∧ newAt (outRef (4032+i.val)/2)=(4032+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg64 : ∀ i : Fin 64, outRef (4096+i.val)%2≠0 → outRef (4096+i.val)/2<817 ∧ newAt (outRef (4096+i.val)/2)=(4096+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg65 : ∀ i : Fin 64, outRef (4160+i.val)%2≠0 → outRef (4160+i.val)/2<817 ∧ newAt (outRef (4160+i.val)/2)=(4160+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg66 : ∀ i : Fin 64, outRef (4224+i.val)%2≠0 → outRef (4224+i.val)/2<817 ∧ newAt (outRef (4224+i.val)/2)=(4224+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg67 : ∀ i : Fin 64, outRef (4288+i.val)%2≠0 → outRef (4288+i.val)/2<817 ∧ newAt (outRef (4288+i.val)/2)=(4288+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg68 : ∀ i : Fin 64, outRef (4352+i.val)%2≠0 → outRef (4352+i.val)/2<817 ∧ newAt (outRef (4352+i.val)/2)=(4352+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg69 : ∀ i : Fin 64, outRef (4416+i.val)%2≠0 → outRef (4416+i.val)/2<817 ∧ newAt (outRef (4416+i.val)/2)=(4416+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg70 : ∀ i : Fin 64, outRef (4480+i.val)%2≠0 → outRef (4480+i.val)/2<817 ∧ newAt (outRef (4480+i.val)/2)=(4480+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg71 : ∀ i : Fin 64, outRef (4544+i.val)%2≠0 → outRef (4544+i.val)/2<817 ∧ newAt (outRef (4544+i.val)/2)=(4544+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg72 : ∀ i : Fin 64, outRef (4608+i.val)%2≠0 → outRef (4608+i.val)/2<817 ∧ newAt (outRef (4608+i.val)/2)=(4608+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg73 : ∀ i : Fin 64, outRef (4672+i.val)%2≠0 → outRef (4672+i.val)/2<817 ∧ newAt (outRef (4672+i.val)/2)=(4672+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg74 : ∀ i : Fin 64, outRef (4736+i.val)%2≠0 → outRef (4736+i.val)/2<817 ∧ newAt (outRef (4736+i.val)/2)=(4736+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg75 : ∀ i : Fin 64, outRef (4800+i.val)%2≠0 → outRef (4800+i.val)/2<817 ∧ newAt (outRef (4800+i.val)/2)=(4800+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg76 : ∀ i : Fin 64, outRef (4864+i.val)%2≠0 → outRef (4864+i.val)/2<817 ∧ newAt (outRef (4864+i.val)/2)=(4864+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg77 : ∀ i : Fin 17, outRef (4928+i.val)%2≠0 → outRef (4928+i.val)/2<817 ∧ newAt (outRef (4928+i.val)/2)=(4928+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<4945) : outRef i%2≠0 → outRef i/2<817 ∧ newAt (outRef i/2)=i := by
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
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<4945 → wantedMask (newAt (0+i.val))=get4 s20 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<4945 → wantedMask (newAt (64+i.val))=get4 s20 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<4945 → wantedMask (newAt (128+i.val))=get4 s20 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<4945 → wantedMask (newAt (192+i.val))=get4 s20 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<4945 → wantedMask (newAt (256+i.val))=get4 s20 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<4945 → wantedMask (newAt (320+i.val))=get4 s20 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<4945 → wantedMask (newAt (384+i.val))=get4 s20 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<4945 → wantedMask (newAt (448+i.val))=get4 s20 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<4945 → wantedMask (newAt (512+i.val))=get4 s20 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<4945 → wantedMask (newAt (576+i.val))=get4 s20 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<4945 → wantedMask (newAt (640+i.val))=get4 s20 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<4945 → wantedMask (newAt (704+i.val))=get4 s20 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 49, newAt (768+i.val)<4945 → wantedMask (newAt (768+i.val))=get4 s20 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<817) : newAt i<4945 → wantedMask (newAt i)=get4 s20 i := by
  by_cases he0_6 : i<384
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

end C6NextNew
open Replay ReplayFast C6NextNew
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
