import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
  let v : Nat := (if page < 9 then (if page < 4 then (if page < 2 then (if page < 1 then 0x17610b0425507441502030810208081820541cd05307581d7103c1da07601d906fc52806f41bc14941bb06e852314881b941c816505a0149110014610e8439050c41c414815e074c163089413f04f41b606d021f08741b106c01af07cc1ea07a41e806b41ab06a81a8069c1a6069017d else 0x1fc9108431c42b10bc42e42d1098104474c10509420d247ef0d1488d0d187ed246c3471fb888b43dd0c542cd077415c2091d7020d08310c442c907641581db1d2c1df07741de071c1c620201c420181c320141c2201016a05b076c05347661d947530d1033f176834114146a80d08506) else (if page < 3 then 0x7381cd2c101cb2bfcafc0724afb432816e056015705541542ae8ab82ad8ab540c86cc1b209ff1b24a731b2893827f4a821b2c93929c86ac24846a91aa891d297c6ab247c9ea1778890176c5dc177488f449511e44250fa43210b641e90581fec51914605161fcc50914287f127a450b else 0x1ab86af2df86b02e00b7d17845e41780b25178c5df1788bf82c8d16d44c10ff433851a2fbc50d2ba50cd10c114540d834e0d34b200d4034f2dd4ae30d30b1d2c7116444350fd43310b941f905b083c2142b18b062b002322dd0ac32b08b0344310fc42e107d41681e040d01d1073cb07)) else (if page < 6 then (if page < 5 then 0x27b8be027c8be3469119545c1168444d10343b10d242fd084417c93424bc93224c49302e989232e109242e1c92524acb882e0c9292e18894224c8922258b292254b28327516744c911244090be41787fc1fd47f91fdcaed321517940e916644010cf42f10811afc6c51b0c6c11b006b1 else 0x14044fd3890e1d0cd43360ce83390ce0e0c08582170860d773800dff37f8d7336ec1e33790de137801703680d983654d94359ca902a50a922a54a972a4ca962a6510643bca7b306918945a9135445510543050863008a6e29b4a6b29b0c0c4538a192988a64298ca652ff0bff44509f6) else (if page < 7 then 0x27849e23cb8983261c9853ca4e23387cf043884ee23c4ce223b8cf01246490d244c90f2438e112204882220c7fd1ff87ff2000ef83bc0d8e1fa87e41f98da21d84ed93618ecf3878e693868e91386ce9e3870e8f1a6c69c1a906a217385cf17505d1146c51e3a08e7b39e8d8d13ec4fc else (if page < 8 then 0x39c8f872e84b9d2e78e2d38acf803e70dfb2e30e182e2cb962b6cada2b64ad82b58f6d3ab0aa02a94a9c2aa0a9d2a88aaa2a78aa32a98aab2a7caa42a9caa93c58ea03cd4ea23d20ea33c54f343a54f0a3a48f303a4cf073d18e943c20f2f2958a592960a5739bcee83cccee727809e7 else 0x3d68d433508d4134fcd3e34f4d333fc0f4d3d3cf4c3d38f504068d1d3470d1a3f58f323374cdc3364cdb3368fc03ef8f1a3ed4fb73ed0f1d3ed901732a8ca73c34f113ea0f104054c9a3bb0f8a401cc593158c54314cc523ef0eaa3a98fb23aa4fe5301ce9c3a60fa33f8cbf539cce76)))) else (if page < 13 then (if page < 11 then (if page < 10 then 0xf640920e2431a0c283020bdc2ef0a5026e091d1b03ea4b733e34af83dacab33d7ca8b3524d4634e0d27341ccff3380cb732b8c993170c1b303cbf32ea0a8829dca6828189f3265094724f492c22608101dd075b1b386b71794534113435208d82010658f613d88f633d98f643d9cf6a else 0x32ec0f231e0c733194c323080bc72f44bbb2ec8b662d80b572d3cb472cf4b3228e8a282848a09271899e2588957254c8ec236c0a6231c8bd219c09602540821ef47ac1e947251c807171c3067f196064d169059d165058d153405c13444c012e0044101410a100010303dc3f40fb83e5) else (if page < 12 then 0x4c2488a47a53064c147eb47791dd4c086d047552ff4bf86a647492fb4be85d747312f74bd8504470d2f447083584bc91bf4bc52f00cf91b946e92ee06891b546d812a46d001634a4d1033ccccd34e8c79311cbcd2d9ca4f276097c24008791f747421a505c813d432f33b41093330cc1 else 0x4d04c5d492933f4cf933d316923d4ced23c4ce923b2fd92374cdd2364cd92354cd53342f6523448cd33348c93322ea922c4cc122b4cbd32e2dc922948a132c489d32b2c6d220487d3274c98ae04c7931d483131a4c64a5c480d3164c549e848013124c4498c47cd30e4c3491a47c130a)) else (if page < 15 then (if page < 14 then 0x654abb2bc4015039c0d92edc0cb2c9cb220328ae72b843b80da835a0d641be06d41b206b81ac06a41a5052813604d013101f4036006801810301110e381c106e014b050813701f0d454d4cd374d492654d40ce1498534d4d30cdf49553494951348326d250493d3454d10c82493524c else 0x357cd5d356cd5938d8dc335e4d5e3570d5a356094633acce22030b102034b0e1dc8acf1d68c6b3184c5f3290c8e1b3c7341cb0ca1321c72a318053314c0b0d14c44492b38acc2b2c4282f00bae2eb0c010d5c3f80f7cbe22f743de2efcbad2eac20007fcb2607f8b212c7c1fd2bf41a0) else (if page < 16 then 0x14fc4003cfcf3b10fe13f08e7846cd3224c84f2b40910233bfd0164050edd3b80f7d3df0ede3ded0083ae4ec240310093a38e8d3a30fe23988f7a3de4f7838c8e3d38e8fe938e4fd73f4ce3837d4dad2bc8af32bd0daa3590d55358cd623584fa53580f893df8e3738d4e3438ccd6d else (if page < 17 then 0x3ab8910242808601f808b35509163ac0f22012c8b6045804d03080f303f0c4d353004601280a502d8b99045005e04700c5043490724480e41a786c4046c00622110253fdc16140048890750d3c38b8b8533e8b7c46c4b7f2f54dac359440d38f8ca53498fc32de527349c92664988d4a else 0x13542e38f6001e000000e00393934077013804c354407b01d0d4f313007537dc20e37e0e2001d804901e411801e811a045cead006c0dc3c00f233930e2f3ae0d560964d520cec05a)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 9 then (if page < 4 then (if page < 2 then (if page < 1 then 0x255539201d93921b0063a35a93924e493923d70ac222f436439c894e066c1c228093924e486b9067c9a5227d3924e48dc320ecd994e48a041afc1ab4e493924e4939224bc01b4e49392084814200001b608d08ae3574d8822c0d962d54e780068bb804e0019199c1aa1b041d70700017 else 0x4e493924e493924e493924e493924e493924e4939200e939236393924e493924e493924e4820d4e493922860e6e3fcd3924e493924e493924e4939208802184e493924e484df4e481cb22ad39222786cb4e493924e48feb28193924e4939239d076f06749ab309ca0325213924e49392) else (if page < 3 then 0x4e493924e493924e493924e493924e493924e493924e48d914e488b74e493924e493924e4939239413924e493924e493924e493924e493924e49392043d3924e493924e493924e493924e48b4b07193924e48d6d4e493924e49392067139222748b94e493924e493924e481db4e49392 else 0x4e493924e493924e493924e493924e493924e493924e493924e493924e493922ee539207693924e493924e493924e493924e493924e493924e493924e493924e493924e493924e481b54e493924e493924e493924e493924e493924e493924e493924e493924e493924e493924e49392)) else (if page < 6 then (if page < 5 then 0x4e493920d5403b4e493924e493924e493924e493924e493924e493924e4939208693924e4939201353924e493924e493924e493924e493924e493924e493924e493924e493924e493924e493924e493924e493924e493924e493924e493924e493924e493921ff93924e493924e49392 else 0x4e493924e485df4e493924e493924e493924e493924e493924e493924e48209001d3924e4851c39453924e4939225013924e493924e493924e493924e493924e480613bd0ef34e493924e493924e493924e493924e493924e493924e493924e493924e493924e493924e493924e49392) else (if page < 7 then 0x4e493924e493924e493924e493924e493924e493924e493924e493924e493924e493924e493924e493924e493924e493924e493924e493924e493924e493924e49392366d3924e493924e493924e493924e493924e493924e493924e493924e493924e493924e485e04e493924e49392 else (if page < 8 then 0x4e493924e493924e4939207593924e48d9c4e48d9a4e493924e493921d913924e48d844e493924e493924e493924e493924e493924e493924e493924e493924e493924e493924e493924e493924e493924e493924e493924e493924e485de4e493924e493924e493924e493924e49392 else 0x4e493924e493924e493924e493924e493924e493924e493924e493924e493924e493924e493924e493924e493924e493924e493924e493924e493924e493924e493924e493924e493924e493924e493924e493924e493924e493924e493924e493924e493924e493924e493924e49392)))) else (if page < 13 then (if page < 11 then (if page < 10 then 0x4e493924e493924e493924e493924e493924e493924e493924e493924e493924e493924e493924e493924e493924e493924e493924e493924e493924e493924e493924e493924e493924e493924e493924e493924e493924e493924e493924e493924e493924e493924e493924e49392 else 0x4e493924e493924e493924e493924e493924e493924e493924e493924e493924e493924e493924e493924e493924e493924e493924e493924e493924e493924e493924e493924e493924e493924e493924e493924e493924e493924e493924e493924e493924e493924e493924e49392) else (if page < 12 then 0x4e493924e493924e493924e493924e493924e493924e493924e493924e493924e493924e493924e493924e493924e493924e493924e493924e493924e493924e493924e493924e493924e493924e493924e493924e493924e493924e493924e493924e493924e493924e493924e49392 else 0x4e493924e493924e493924e493924e493924e493924e493924e493924e493924e493924e493924e493924e493924e493924e493924e493924e493924e493924e493924e493924e493924e493924e493924e493924e493924e493924e493924e493924e493924e493924e493924e49392)) else (if page < 15 then (if page < 14 then 0x4e493924e493924e493924e493924e493924e493924e493924e493924e493924e493924e493924e493924e493924e493924e493924e493924e493924e493924e493924e493924e493924e493924e493924e493924e493924e493924e493924e493924e493924e493924e493924e49392 else 0x4e493924e493924e493924e493924e493924e493924e493924e493924e493924e493924e493924e493924e493924e493924e493924e493924e493924e493924e493924e493924e493924e493924e493924e493924e493924e493924e493924e493924e493924e493924e493924e49392) else (if page < 16 then 0x4e493924e493924e493924e493924e493924e493924e493924e493924e493924e493924e493924e493924e493924e493924e493924e493924e493924e493924e493924e493924e493924e493924e493924e493924e493924e493924e493924e493924e493924e493924e493924e49392 else (if page < 17 then 0x4e493924e493924e493924e493924e493924e493924e493924e493924e493924e493924e493924e493924e493924e493924e493924e493924e493924e493924e493924e493924e493924e493924e493924e493924e493924e493924e493924e493924e493924e493924e493924e49392 else 0x4e493924e493924e493924e493924e493924e493924e493924e493924e493924e493924e493924e493924e493924e493924e493924e493924e493924e493924e493924e493924e49392)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 9 then (if page < 4 then (if page < 2 then (if page < 1 then (0x41010807c03b1f08ec7c2331f088c7c2171e04f00f804001f00d005801d1e04f017804001f00d005801d1e04f017807c02000f806801d1e04f017807c02000f805801d1e04f017807c01f00d005801d1d088c742171c04e00f004001d00d00500191c04e017004001d00d00500191c04e017007802000e80680291c04e017007802000e80680191c04e017007801d00d00500191c04e017007802000e80500196c07601b005db01d807c0376c03e01b005f601f00d802ed80ec03a01bb601d00d802fb00e806c0176c03e01d00df601f00e806fe01d00d802e321118c026007002000c80580280088c02600b0038010006402c008ae03700b801eb80dc03e017dc03e017003d700f806402fb807c032017f806402e007d403a01900ac442171004800c00400110070030011100480140060020008803801910048014006002000880380113c05e01f007cf017803c00f3c03e00f003cf017803c0173c03e00f005cf017804401f3c03e011007cf008803c0177804401e00bf804401e00b9a02d00e8036680b402200d9a01d0088036d00e804401b3405a00d005cd00e80340176807401a00b9a011006802ed0088034017d00880340170a045012805401a007003001748064022009,0xe430e150dff0de90dd30dbd0d590cf50c910c2d0bc90bb30b9d0b390ad50a710a0d09a90945091708e908bb088e08600832080507d707aa077e0768070406a006720644061705e905bc05900563054d04e90485042103f303c503970369033b030d02df02b102840258022a01fc01ce01a101730145011800ea00bd0091002d0000) else (0x4101c80dc05337097cdc23f3605b00f8070037019009802d3605b01d807c03801b80c802d3605b01d807c03801b809802d3508ecd42333405a00f007003501900900293405a01d007803801a80c80493405a01d007803801a8090029d80dc06a033e20410188047881040620298203101480478810406202d820310168046080c405a029e204101880be080c405e0118203101780a6080c405e02d9784b65e11f9784765e11197842e5c0ae01f00c005e02a013003a5c0ae03700f806002f015009a5c0ae03700f806002f015003a5c0ae03700f806002f013003a5a11f9684765a11196842e580ac01e00c005a02a0120032580ac03600f006002d0150092580ac03600f006002d0150032580ac03600f005a02a0120032580ac03600f006002d0120033580ec05600bd602f015802f580ec05e02bd602d015802f580ec05a02bec05a02b005eb01780b4057780b405600bec05e02d015ca015003801800a404c0240044a015006801c00c00520240046701b80bc04fb80a404e007ce02f014809f701780a404fa80b4052025c2041010804608084032011c204101080760808403a0118202100e80670810404201f8202100f80460808403e019,0xdd70da90d930d7d0d190cb50c510c3b0c250bc10b5d0af90acc0a9e0a700a420a1409e609b8098a095c092e090008ea08d408be08a80892082e07ca0766070206ec06d606c006aa064605e2057e051a04b60488045a042c03fe03d003a303750348031b02b70253022501f801ca019d01700142011400e600b8008a005c002e0000)) else (if page < 3 then (0x35813c09600bb604f025802f5816c09e04bd604d025802f2c0b604d025e5813c09a04b9e04d025802f5813c09a04ba4847e900c803401600a004902300231c0ae047003e3813c08e007ae04f023801f1c092047003e3819c092047c702b812408f8e04f024811f3813c092047a2840f04102041010e08104062021c104081040738204101c80870410204101ee0810407a021c102080f40638204101e80e70410204101fe0810407e021c102080fc0638204101f80f7f810407e01ffe04101f80be080fc05e01f8203f01b807e080fc06e02ffe04101f80ee080fc07601f8203f01d80be080fc076037fa04101e8077e810407a02d8203d0168076080f406a01d8203d01d8076080f407602d9d84de761359d84be7612d9d847e7611d9d84467610b9d02e80f403e01e00ec06402a9d02e80f403e01e00ec06401a9d02e80f403e01e00ec05401a9d02e80f403c01d80c805401af204101c80a6080e40520198203901a8066080e406a029f204101c80de080e406e019,0xbb20b840b560b280afa0acb0a9c0a6e0a400a2a09c609970968093a090b08dc08ad087e0850083a080b07dc07ad077e074f072006f106c2069306640635060605d805aa057c054e052004f204c404960468043a040c03de03b003820354033e0328031202fc02e602d002ba02a4024001dc0178011400e600b8008a005c002e0000) else (0x5f02b813c03f7c0b604f00fff02f816c09f840be04f00fff030817c09f840be05b027fd02e813403bf40c205d00ee102e813403bf40c205d026fd02e816c03b740b604d00ee102e816c03bf40c205d02de102e816c09b5b0a7d6c2775b096d6c23f5a06d01e80bc05c02d8128035020790308166c815c092019f205902b8126ae11fab03580ec05e02c015c08c016a98516a6103e205102680470814409a011e206102881378814409e011c20510278047881840a204fe205102781268813c09a011e205102781370814409e04da785369e12fa784b69e11fa784769e111a7842e9c06e02f014009e04a023003a9c0ce03701780a004f025003b7817c09e047cf02f813c0979e04f025811f3c0a204f007e7817c0a204fde051027811ef814409e047cf028813c0974d097d3425b4d08ed342234d085d3019806c02e014009a04a00652c2079606b025802f2c09e04b005e581ac09e04b,0xab70a890a5b0a2d09ff09d109a309750947091908eb08bd088f08610833080507ef07d907c307ad0749071a06ec06be06a80644062e061805ea05bc058e05600532050404d604a8047a044c04360420040a03f403de03c803b2034e02ea02bc028d025e022f020001d201a40175015f01490133011d010700a3008d005e002f0000))) else (if page < 6 then (if page < 5 then (0x7903b815c06fe40ee06702bff03c81dc06ffc0f207702bdc42d7710b0dc429f710a6dc425f71096dc42537108fdc423b71088dc42177007802000e206e03601a00617007801c40dc06c03401400617007802000e206e03601400617007802000e206e03401400617007802000e206c03401400610207103481477819c09e02ffe06f033813f781ac09e02ffe06f035813f881bc09e02ffe07103780bff81c40de04fe206f033813f881bc0d602fe206f035813fe81b409a02de206d02680b7681ac09a02dfa06d03580b7e81b40d604de206d03580b7881b40d604dfa07103681aed614db584eed612fb584b6d611db5842ed40ea03d01b80d806b02500ab881a4092029f207103480a7881a40ce029e20690338127c81c40d2067b1854ec6103b08536c212db0847ec211db08446c00e003081780b80580280082c00e004001840bc05c02c0082c00e004001840bc05c0280082c00e004001840bc0580280082c00e004001840b80580280083f817c09e01f,0xb930b650b370b090adb0ac50aaf0a990a830a6d0a570a410a2b0a1509ff09e90985092108bd085907f507c60798076a073c070e06e006b206840656062805fa05cc059e05700542051404e604b8048a0474045e04480432041c040603a203740346031802ea02bc02a60290027a0264024e0238022201be015a00f60092002e0000) else (0x3601700a004c8258128018d805c026412c0940440063c41a20b1048e082c4142091b0050024411c08c0440043401400910470230110010d0058028012208e0460043401600a00488238110010d0058028012208c04400437c19e09f047e7027812008f045021801d9c0ae048023c1140860076702b813c08f045021801d9e0af047821f3c15e091047e7827c12208faf04f824411f9e091047821f3c12208f045e602b012008d04502100199a0ad04882373413a091046d6827412208dc804c0240112086042002324152099044e482a4122089c904c824411352099048822664122089043c081c40c20418103c81c40830207d0308106040fa071020c081f40f20418103f81840830207f0388106040fe07d020dfc25b7f094df81fc08003f81d80dc05e01f4081fc0f605fbe856efa14dbe84eefa12fbe84b6fa11dbe8446f80fc04001f40f40740360172f80fc04001f40f407402e00f2f80fc04001f40f406c02e00f2f80fc03e81e80e806c02e00f2f80fc04001f40e806c02e00f3e81ec0da05dbd8516f40fa03f01f00f607202d00ebd81ac0b603bfe07b02d80efe81ec0b603bfa07b03580efe81ec0d605bfe07d03d816ef212fbc03e010007903b01a00b0038,0xe220dcc0d760d470d180cc20c6c0c160bc00b6a0b3b0ae50a8f0a390a0a09db09ac097d094e091f08c9089a086b083c07e607b707880759072a06fb06cc069d066e063f061005e105b20583056d055704f304c404ae04980482046c04560440042a03c6036202fe029a0236020801f2018e01600132010400d600a8007a00640000)) else (if page < 7 then (0x1ec0b805b82c814c09601b7b02f816e0b2053025806df20f505c82d6f01700b50590290128034f405e02e016a0b204a00d3d01780b50590290128034bb05b82d4167e20c10588247041620a9048f883041620adc105882b4123820b105682a7c41820b1057e082c415e091c105882bc153820b105782b7b817c0b005782a814c02eee05802bc1540a604700bbb817c0b005782a811c02eee05f02c015e0a604700bbb817c0af055029811c02eb105782ac11f780b005682a814808c0167602f015a0aa0520230059d80bc05802b414808c0165d02b81580ab0510228055d40ae05602ac14408a0157502e81580ab0510228055d40ba05702ac14408a0157582ec15e0abbb05782b4157d00b805802a414c0a40447402e01600a90530290051d00b005482981480880147402e01600a90520220051520a705282279816c0a8053828810c026e705b82bc14f6e0af053821f9c15e0a9053f08304142091e10608284133820a104c8247841820a104ee0828413a091e1060828413f820a104f82470414209f04edf028013e09a04b023803dbc0a004f826812c08e00f6f02f814009f04d025803dbc0be050027c13408e00f5e028013a09a04a0230039b80a004e826812808c00e6e02f014009d04d0250039b80bc050027412808c00e5d027813809b0490228035b40ba04f026c12408a00d6d82ec13e09bdb04f82741377609f04e826f601700a004c8258128088b8050026412c09404400636014009904b0250110018,0x111510bf1069103a0fe40f8e0f380f090eda0eab0e7c0e4d0e1e0def0dc00d910d620d0c0cb60c600c0a0bb40b850b2f0ad90a830a2d09d70981092b08fc08cd0877082107cb0775074606f006c1069206630634060505d605a705780549051a04eb0495043f03e90393033d02e70291023b01e5018f01600131010200ac00560000) else (if page < 8 then (0x708364192099f90708364193e00e006883381980c802870034419c0cc06402400a1e00d106703301900900287883841a2091e1068833c123e20d10678327c41a20cf066f703781a00cf065031811dbe0cf047813f7c19e0c7047e8833c11e04fdf068833c09fce0d7063811f9c19e0c7023eb833c18e047e7064831c08f9e0c9063811f9c19e0c9063c001820be05e02e01600a0808304142041808304162041c105882840830106082e4083820b90508107041720b1020c041820bd020e082f4142041c105e82c4083820bd05c8106020c105f81070417e0a1020e082fc162041c105f82e4083820bf05e8107fc1820bf057e082fc15e09fff06082fc16f820bf05b827ffc1820bf05de082fc17609fc105f82ec15f820bf05d82dff41820bd04efe830417a0adc105e82b413bfa0c105e82d70417a0b504ee082f416a0adfd06082f4177820bd05d82770417a0bb056e082f41760b5be05e02ec1640aa04d00ebe817c0bc05d82c813403afa05f02f01760aa04d00ebe81780bb05902a813403af906082e4133f20c105c82a7e41820b905be082e416e0a9be05c02dc1640a604b00dbd817c0b805b82c814c036,0xd730d440d150cbf0c690c130be40bb50b860b570b010ad20aa30a740a450a1609e709b80989095a092b08d408a408740845081507e607b707870758072906fa06ca069b066c063d060e05df05b005810552052304f404c5049604670438040903da03ab037c034d031e02ef02c0026a021401be01680139010a00db00ac00560000) else (0x4001fe0fa07b03b81bc0be8003fc1f40f607703780fd0007f83e81ec0ee05f01fa000ff07d03d81bc0be03f4001fe0fa077037817c07e8003fc1ec0ee06f02f80fdfe0fa07b03b81bc0be03f4001fa0fa076037017807cfd07d83d41bbfe0fb06d82effc1f60eb05dfe83ec1b60bbfd07d83ac177fe0fd07d82effc1fa0fb075c001f20f607a03a01b00788003e41ec0f407402e00f10007c83d81d00d805c01e3fc1ee0e706bfe83e41ea0b58003c41dc0ec07403400e10007883b81d80e805801c3c41dc0ec07403401600708003c41dc0ec06802c00e10007883b81d00d005801c2020f10768347c41de0e9068ff83bc19e0afff077839c19ffe0ef075833fc41de0e7067f883bc1d60aff107783ac19ffe0f107783aff01e00ed075039019806cfc07683a81c80cc05601b3c41da0cd056fe83c41da0adfd07883b419bfa0ed07582b7f41e20ed075fd03b81d80eb06502a80d5e20e907382a7c41d20e7064fc83c41d20e78003841bc0dc06c03400c10007083781b80d80500182000e106f03701a00a00304001c20de06c03401400608003841b80d806802800c10107083741a3fe0df06d827f841be0cf04fff83841be0cfe106f836c13ffe0e106f836ff01c00dd06d035019805cfd070837413bc20dd0668277f41c20dd066fe83841ba0dbfa06f03701b60ca04d016be41b20c904cfc83841b2099,0xfcb0f740f1d0ec60e6f0e180dc10d6b0d140ce50cb60c870c580c290bfa0bcb0b740b1d0ac60a970a680a1109ba0964090d08b608860857082807f907ca079b076c073d070e06b806620633060405d505a60577052104f204c30494043d03e6038f033802e102b102820253022401f501c601700141011200e300b4005e002f0000))))) else (if page < 13 then (if page < 11 then (if page < 10 then (0xce04281380275809301600167810a01e009c802140e6010900428194021c009004281800212008502a80433812008502700424010a0230084e024010a01c008480214026010e307039e0cee7813b960cae5812b8e0c6e3811b820c0e0810202081ff03ffe81f7ec0f7ee077f503af881c7bc0dfda06de9034f081877c0bfba05dd902ce88146fc07f7a03dbb01ddc80e6dc06f6a035b3019d880c6bc05f5a02dab015d3809e9404b420219f00fce80766c0372e01791008c7803e3401b120098083c41c20c18083e41c20c18083f41c20c18083f41e20c18083fc1c20c18083fc1e20c18083fc1fa0c1,0x74c071d06ee06bf06900661062505f605ba058b054f0520050a04f404de04c804b2049c04860470045a0444042f041a040503f003db03c603b1039c03870372035d03480333031e030902f402df02ca02b502a0028b02760261024c02370222020d01f801e301ce01b901a4018f017a01650150012000f000c00090006000300000) else (0x3c010a0730387983c00e0005fe04281f80cbf808503e0197c010a070032f002140e6060e004281940c1f808503e0157cc10a055f004281c00abc00850300157f819c08503f013bf019c08503e013b3810a07302778033810a0700276702140ca04ee006702140c004ece042815409d7408503980eae810a06501d5d02140aa03ace05d021409c03ab604281cc06d9c0b6042813806d6808503280d2d010a05501a6702d010a04e01a5702140e602eae042819405dca0ae0170016b810a0550176702b810a04e0175602140e602cf305600b000bca0ac0160017c01500700140016a010a0650145402140aa028ce054021409c028e004281800470a055011e7021409c023ba04280e80473c085039807a7810a05500f67027810a04e00f4e02140ca01ce004e02140c001c9c04281540399c09c04281380393808501180728c13801c002cc02140ca0189804281540319c09804281380314609800c0017f810a07e009ff024c0fc005fc04281f0027f809303e00164c0e6005f004281c00270a065009f002140c0013,0xc420c130be40bb50b860b570b280af90aca0aa80a790a4a0a0e09d209a30967093808fc08cd089e086f0840080407d50799076a073b06ff06d006a106720643060705d805a9057a053e050f04e004a404750453042403f503c60397035b032c02f002c102850256022701f801c9018d015e012f010000d100a200800051002f0000)) else (if page < 12 then (0xbec5e38b015802cbc85cf114de42e8de22e7c500a80145d02dd888ee716e4447738b771102880456e8b4a21fb745a7b705a587813c01eb4c59110eda62c9da42c8c3809c00e5922be8866c915fec815f61804c0062bf15a44275f8ad75f0ace213848124012ad4557ad0553108d682aad662a9c200900085562a0882ea9082ea914fe0a045002aa014ac40f4f840f03021800d4a840b020210009fc0fc04981f80f9fc0f804981f80f1fc09303f01cff81e009303f01c3f81ca09303f7f024c0fc065fe070024c0fc060fe04981f80abfc0ce04981f809dfc0ba04981f8075fc0b604981f806dfc0b404981f8069fc0ae04981f805dfc0ac04981f8059fc0a804981f8051fc09303f008ff813c09303f007bf813809303f0073f813009303f0063f812609003f0043f010a07c039fe03cc0f8005fe07802140fc070f807802140f0070,0xa180a0009dc09b7099f09870963093e0919090108dd08b808a008880864083f0827080f07eb07c607ae07960772074d0735071006ec06d406af0697067f065b0636061e060605e205bd05a5058105690545050904cd049e04620433040403c80399035d032102e502a9026d023101f501c6018a014e011200d600a70078003c0000) else (0x38b1c0e640720193821bbc4c3c10de3c08ddfc00ddb3003800c1bc0db625bde06ddddc6d912deee36deec36b896e5a06d016b6e1b1c4afb70d93b68d8a257db46c7db06c312bed8362ed6361cac0d602b6c83598957631ac44abb18d67b10d5e255d886b19501a8054d6469d127eb234feb034d893f581a77571a6e4e067013b4f1a2449ba70d0e24dd38689d34685126e9a343c980cc02668833989274319c4493a18ce7a10ce3240320091970c93968c8f920c6623bc90635c8c6338e817403ac6861f11be34310e3230fc6c0b601b62030588d71018370f182e3405a00d30617dc45f830bf3828bef1702b805d7e0bc622dbf05e5,0x7ae07960772074d0735071d070506e106bc06a4067f06670642061e05f905e105bc05a4057f0567054f052b050604e104c904a4048c04680443042b040603ee03d603b2038d03680350032b031302ef02ca02a5028d027502510239022101fc01e401cc01a80183016b0153012f010a00f200da00b6009100790061003d00180000))) else (if page < 15 then (if page < 14 then (0x348124013a4092047c9024d100c805402601200099400b5400b940ab3400b9409b5409b2400b54093340939804f6013b804ea013ac03600bac01e00bd803c0172c01a00bac01a00bd8034017e00d005c700b801e3802400f3802400f7004801e5002d400ba0059002c9804e1400b1804e3005cc0171801e6007b003c60059f81fc07ef2477f9f01f807cefc76bed4755139f6a3abce40f20397563a089c7ab1d0faa1d067007801c3a11cb44d7d08e5fd00e5626be8072d9a81d406ae5c719133f2c38b899f961c67951c5e66073019b8c1c0c4cbc58e02265,0x6c606a50684066f0625061105fd05e905d505c105ad059905850571055e054c053a0528050804e804c904a804880469044b042a040903e903ca03b703a503940383036e0359034603330321030e02fc02eb02d802b4029c02780260023b022301ff01da01c201aa0186016101490124010c00e800c3009e0086006e004a00250000) else (0x5282165410b1a08589042d1824e4c11726087a3042c982162c10b0e085e6033f6073ea073d604b015fb035812f681ac057b40d604bde067013e9033811f28097a81976819748197ac0d7ce067b101c80d4066032008b9808f5808f981af5819f2808f58197d816c0376c09601bf605b025dd02d806eb811c02fdc0ae047be057023d902b811ea8057a8156e8156c81576c0b75203901680ac05400973009d7009f302bdb02bd5009f302adb02ad702aed0268036e813401bb40ba04da204d006ed0288136e814409b3409600da204d025d2819406a02d013009600a,0x6db06c606b1069c06870672065d06480633061e060905f405e005cc05b80597057605550534051304f204de04ca04b604a2048d0478042e041a040603f203de03ca03b60395037403530332031102f002cf02ae029a02860272025e024901ff01eb01d701c301af019b01870173015f013e011d00fc00db00ba0099007800570000)) else (if page < 16 then (0x10201100480140060026c23388352c60cb06381c80c8054025811c0440120026d8338895438e0d6afc0a3fe07e03ec1e40ea06d7e03e01ea0f20720353e817c0bb05902a8135ce0e367232ee7032df982cfec1e7ee0f3fb07582afec1da0ebef07683af9c18e0a7f7073829fdc1ce0c7ef073831fa41ce0a7e9073831fdc1d20e7f207503981c80a2eb051f9839fac1cff60db04def836c137ba0db04def83741b7ae0c704bfb835c18fbe0d7063ec835c18fe40da06b0350125e6093db049f9836f5c127e60d7db06bea824f7419a08dea06d03381980cb0456d03381980cb045012ba819c0cc0658228095d40da066032c11404ad90648227981ac0ce064031c10dc80d40660320109ca085d5042e682179419b92085e5064e68326cc1273609397049ca824e9c112087,0x955090b08e6085b081c080407bb07720729071306fb06e306ce06b906a406820660063e061c05fa05d805b6059405720550051404ff04ea04d504b30491046f044d042b040903e703c503890374035f034a03350320030b02f602d4028b024201f901b0018e0145010900f400df00ca00b500a0008b00760061004c003700220000) else (if page < 17 then (0x4001c20d506802822e07702f81600a604700ba2e073831c1820b004f823805db40d60540248050005f606d035817c0b805900bc052027002fd03681ac0be05e02c805e02d0158016000e407083781b80d406782801091703c41ce0c706082f811c02e8003841bc0d80680282000f107603a01a00b08e01840b602000e806800bfe0f3077030417c0bb057828811c08604201f808202eff07903981b40d606a02f81760af002fd03681ac0c105f02c80b601f00d8017fc1e40e606d03581a80be05e0268074005e0626707903681ac0d40390016000f307082e0132078002c001c80e106f03701a80cf05002100c1d60cf06583201440860426d0358130018002c7008203b0100074034005da06b02b805c005da06b02d806c00599838e0d7027ed0358146005da06b0270038005d38673002ed035817403a002ff03681ac07e002f3833c17c0b0057823810e02eee073830417c0af054823805dc00da06b018000bc20cf060827c134096047007ac008003081780b805001069a3388016aa002800c0048b01d60bc058029011802c9684ac0f3e0a0e488024009e0300100044018008d660e58b01ca0bc05802a80591002800c004001100700327e07d03b81c20de06082f80fde40e106f835013e092e3819c09f2d09580e7c702b813f941c0e5816c09f2d09580ab5f0a7e09204557c295821a5a12b004e5a12b024e5a127072c0d7cb41e40ea03f81f40f7c58ce225707203524c12401c40a204ff2627fefe27deae273e86271a2049022810c084,0x1177113a10e2107d10340fb70f3a0ec90e640e1a0dd00d790cc80c4b0bce0b440ade0a870a0909b30977092008e408a808770848080c07e707ab076f070c06a9066d060a05b3058e055c050404e004c80464044c040103aa034502fc02d902b50292027c02590235020301de01ba01960165011900da009c0084006c0054003c0000) else (0x7303681ac0cf05002740bc03e010007c00b0007f83cc19e0be027c041fe0dd06d03501980c18c03fc1b40d606a033c17e0a004e824404001f002ff03681ac0cf050017807c02000f8017981b40d606a033c17c0bb05002440ae01f00b80179c1b40d606082f816409602b807c02e005f305f02e016e0968a02300da06b035019e0b0050027412208e02b808003e005f306d03581820be02d807c0360058b023810007303681ac0d405e02700bc04101f008003e01a002f2035019e0bc05c02c01440a004e82641220848c04001bc0da06b03501a00cf05002740c0020002c781b40d606782fc14005e01f008003e005e406a033c1600a004e826412208e0424001c80e106f03501a00cf05002741320840306d03581aa0cf050017807c02000f8017401820ad050027412208e9702b80dc06b02080f805e02d00777030417c0af053024411ddc0cf06082f815e0aa048ed035819e0a002f013804001f002ce01780b803e010007c03a01a002f083681ac0d506782800bc04e00f8017941b40d6002f203681ac0cf05002400bc01f002d7c002f001b40cf002f083781aa0d005078016dc83681ac05a02b0017c01da0ea07203301590007883b81d00d00587b02f81700b7059025bc81740b40598288125e40ef072033c15e0a2e407083501a20cf04272033c1700b0050026412208e0440210030010e406a034419e0910426783341600a004e824411c010da06b03541780a0048822c038005,0x10c7103d0ff30f9c0ef70e7a0dd60d4c0d100c500be00b130a7c09d7094c08cf083707ba076406f3069d064705d7056704ea04bb044b0433040303c703b6036a032102d7028e024501fc01b3011c00d300700000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1129 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<4948 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank) i else 0x4004408000000000012000000000000000400000004000000180000020
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<4949 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<4949 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<4949 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<4949 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<4949 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<4949 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<4949 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<4949 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<4949 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<4949 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<4949 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<4949 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<4949 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<4949 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<4949 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<4949 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<4949 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 41, refAt (1088+i.val)<4949 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1129) : refAt i<4949 ∧ rawSeed i=rootMask (refAt i) := by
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
theorem seedOk (f : Nat → Bool) (h : ∀ j<4949, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1129) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<4949, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1129
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4d9013dc1b1c04f706c3013dc0b1c04f707b7013dc1f9c04f707e9013dc0b2c04f708af013dc22d404f7053d013dc0f4c04f703cb013dc0d9404f70371013dc217c04f708c3013dc215404f7057d013dc214c04f70875013dc092c04f7027b015ac02e4056b02b5015840b2e05b602cb816e82002058f07830163c1e1c058f03130163c102c058f07990163c0b2c058f03ff0180407c609b601f1826c807c6077201f181dd807c6077a08ba80edc228403b7089f00edc226c03b704d900edc04ec03b7007b00edc021403b7084100edc0fcc03b7008100edc216403b7007f00edc125403b7084f00edc136c03b706bd00edc1ea403b708a300edc226403b7087f00edc0fac03b703c900edc0f3c03b703d300edc221c03b7088100edc0b1c1001013b8450804ee109e013b844d804ee09b6013b826c804ee0d7a013b825c804ee027a013b809a804ee0282013b809d8076e10aa01db84248076e108e01db84298076e06ca01db82248076e05c601db81ad8076e115601db81a28076e066a01db81998076e10d207ce803dc228400f7089b003dc136c00f704d9003dc1b1400f706c3003dc1af400f708b1003dc232400f70585003dc1f2c00f707b7003dc1e1c00f70789003dc01ec03b7084d00edc076c03e3007d00f8c215c03e3084900f8c0ebc03e302d500f8c017403e304bf00f8c0f6403e3084100f8c07c407db050901f6c119407db039b01c840f66090a03d9820a821ca05ab0789016ac1e1c05ab04b7016ac04bc05ab0391016ac11940a1101db803d8076e109a01db84588076e0b0a01db83e58076e0f6e01db83c48076e0f0a01db844d8076e09b601db824e8076e113a01db82eb8076e0bbe01db82f38076e112e01db80388076e00de01db845b8076e009a01db84628225200f70585003dc1f2c00f708b1003dc1edc00f70507003dc1a8400f70805003dc1a7400f70789003dc1e1c00f70783003dc1f2400f708c9003dc227400f705d7003dc177c00f705e7003dc1abc00f7084f003dc17b400f705f1003dc17dc00f705ff003dc181c00f7060f003dc185c00f7061f003dc189400f707eb003dc20ec00f70641003dc1bd400f7064b003dc193c00f706bd003dc228400f7089f003dc221400f708a7003dc226c00f704db003dc126c00f703d9003dc01ec03b700d100edc046c03b701db016ac232c05ab02d3016ac13f405ab06f7016ac0fb405ab0059016ac1cdc05ab0865016ac212405ab0465016ac0e6405ab0317016ac0c4c05ab02d5038dc103c0e3708cd038dc130c0e370415045c41bde113a06f782eb81bde0bbe06f782f381bde0d5e06f7842781bde0bda06f782f881bde0bee06f782ff81bde0c0e06f7830781bde0c2e06f7830f81bde0c4a06f783f581bde107606f7832081bde0dea06f7832581bde0c9e06f7832d81bde0dee071b845081c6e0cfa071b844d81c6e09b2071b844b81c6e0cce071b838d81c760cda071d842a81c760cee071d834181c760d12071d834b81c760d1e071d8128822b205a7049b0169c1e1c05a707830169c0b4c0e3b03a3018b41c6e113a071b82eb81c6e0bbe071b82f381c6e0d5e071b842781c6e0bda071b82f881c6e0dea071b832581c6e1142071b841981c6e0cf2071b833381c6e0ce2071b832f81c6e0ca6071b832181c6e1096071b83f681c6e0c4e071b831081c6e0c32071b830881c6e0c12071b830081c6e0bf6071b844a81c6e1136071b826d81c6e06ca071b81718230207db06f701f6c228407db067d01f6c1c6c07db065701f6c198407db066b01f6c19dc07db068301f6c1a2407db069701f6c1a3c07db017b01f6c0fb40e3b04b7038ec0e8c0e3b0399038ec13f40e3b0849038ec0a3c0e3b00a7008740fb6093603ed83c480fb60f0e03ed83c180fb6062603ed825f80fb603b203ed826880fb6051e03ed81c88212207b3049b01ecc22c407b3058501ecc1f2c07b307b701ecc1e2407b3078701ecc1e1407b3078301ecc1dd407b308c901ecc111c07b307c901ecc1af407b308a101ecc227c07b3088501ecc213c07b3089b01ecc136c07b3049d01ecc227407b305d701ecc177c07b305e701ecc225c07b3007101ecc01bc07b308b701ecc231407b3089501ecc016407b3073b01ecc1cdc07b3086501ecc212407b3046501ecc0e6407b3031701ecc0e4c07b3031301ecc0b5407b302d301ecc129407b3040f01ecc1e6407b3079f01ecc0d2c07b3041501ecc0f6407db02e301f64161611920585844e816160bae058582ef816160bce0585835781616109e058582f6816160be2058582fb816160bfe05858303816160c1e0585830b816160c3e05858312816160fd60585841d816160c820585837a81616116205858325816160c9e0585832d81616114e058584508161610660585833c8161611360585826d8161609b20585846881616109a058584638161600fa058580688161610ae0585842481616075e05858435816160cce0585844a816160ce205858336816160e3a0585832f816160cee05858329816160c8605858425816160fda05858313816160c420585830c816160c2205858304816160c06058582c2821860932086184308218e0fce086383f48218e119e086381e480e4210c308490430c0ebc10c308a10430c213c10c308970430c1edc10c307cf0430c218c10c308670430c2184114b07890452c11ac114b03970452c2154114b06850452c1fc4114b05fd0452c0954114b04a50452c0354018905858426816160d8a058583618161600ce0585825b81616025e0585845e81616090205858284816160b0a07b68435c231c10d7007d0435c234410d7084d0435c232410d708b10435c228410d7089b0435c136c10d706bd0435c013410d708a50435c21ac11a704bf0469c210411a704850469c105410e5085780258215a118f08d10463c2134118f08b10463c2284118f089f0463c1274118f089d0463c175c118f05df0463c179c118f08970463c01c4118f006f0463c22dc118f004d0463c012c118f08950463c231c1091) (ReplayFast.packedGroup 3 0x9d8423802760d7a009d844d80276109e009d845080276113e009d826c802760276009d803d802760102009d842c8027600fe009d84268027603b6009d80f880276010a009d84208027609b6009d80ab8027602a6009d80ac80276093a009d844e802760bae009d82ef802760bce009d844b802760d8e009d8360802760f0a009d824b802760f6e009d81658027600da009d83f2802760fd2009d845f80276116a009d844a8027607a6009d81e58027606ca009d81b88027606de009d842f8027610aa009d82be8027610f2009d813c802760496009d843b80276013a02b1815980ac204f70847013dc1af404f7089b013dc213c04f708a1013dc216404f7084d013dc07c404f703f3013dc136c04f7))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x9d826d8027602ae009d80a78027602b2009d8363802760d86009d813d802760f0a009d804e809e60f6e02798165809e60182027983f3809e60fd202798457809e6116a0279829e809e606ca0279805c809e610ea08548125c0fcc049704db0125c1364049703c90125c0f14049708b30125c22d402a703eb00a9c0fa402a704e500a9c137c0fdd) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x9d845080276113e009d826c802760276009d803d80276010a009d8420802760102009d842c8027600fe009d84268027603b6009d812580276109e009d80f88027607e6) (ReplayFast.packedGroup 0 0x9d835e802761136))))))
def a0 : List (Nat × Nat) := [(61,0xda06b033c14005e01f008003e005), (78,0x7f03681ac0cf050017803e005), (157,0x3681ac0cf04880fc03e005), (169,0x37c19e08f), (237,0x6d03581aa0cf050017803e005), (248,0x7041c80d406782fc1440a004e8264122084), (293,0xe083901c20d406782f414009d04c8244108060), (355,0xe407083501780a004e826412c0930488210038018), (361,0x1820ad0500274126091), (492,0xff07203841b80d40678304140084)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x39582f880e5605ae039582f680e560b8e0395835c820e20397035b00e5c139c039707ef00e5c137c039704dd00e5c13fc0397052d00e5c15940397056100e5c157c039704f100e5c0b6c0397032f00e5c136c0397081f00e5c1384039706d700e5c1ffc0397015b00e5c072c072b06f901cac05840e45035b827380d6e0fde035b838280d6e09c2035b840f80d6e09b6035b81ad80e560abe03958197813c206b7070501adc138406b7081f01adc136c06b704df01adc137406b7082101adc05a406b7035b01cac15d4072b050101cac14c4072b04f501cac1c8c072b032701cac072c072b052101cac00340ffd035b838280d6e09c2035b840f80d6e09b6035b819780d6e0652035b827580d6e09da035b827780d6e09f2035b839180d6e001a035b80e581ffa05bb07ab016ec139c05bb07ef016ec137c05bb04dd016ec1e5c05bb0833016ec19e405bb066f016ec1e5405bb0793016ec1e3c05bb0771016ec1dbc05bb076d016ec1dac05bb02dd01adc1acc06b706b701adc1aec06b7071901adc1c7c06b704ff01adc140406b705b501adc20e406b705ed01adc192c06b7065701adc057c06b705b701adc171c06b7066501adc18a406b7081901adc0ccc06b7065301adc175c06b7063101adc190c06b705df01adc1fb406b705e701adc189c06b702d701adc188406b705f701adc186406b705ff01adc184406b7060701adc182406b7060f01adc180406b7061701adc17e406b7061f01adc17cc06b7062501adc17a406b707eb01adc178c06b7062f01adc18ec06b7063301adc1c1406b7001301adc138406b705dd01adc207c06b70329026d40b760e4a02dd827380b760fde02dd826f80b7609ba02dd816e80d6e0e82035b83a480d6e0a5a035b829780d6e0a62035b841080d6e02be035b839180d6e039a035b837c80d6e0e0a035b800980d6e09c2035b828d80d6e103e035b81948136a05bb076f016ec173405bb07ab016ec139c05bb07ef016ec137c05bb04dd016ec1e5c05bb0833016ec19e405bb066f016ec1e5405bb0793016ec1e3c05bb0771016ec1db405bb076b016ec17b405bb02dd01adc208406b7015f01adc05a406b7065701adc18a406b705b501adc199406b705b701adc206406b705d701adc177c06b705e701adc17c406b705f701adc17fc06b7060701adc183c06b7061701adc187c06b7062501adc1fac06b7062f01adc0ccc06b7063101adc1fb406b7062701adc188406b7061901adc184406b7060901adc180406b705f901adc17cc06b705e901adc178406b705e301adc176406b705d301adc171c06b7083901adc1b5c06b7000501adc002406b704e101adc177406b7063301adc207c06b7063b01adc136c06b7064301adc0ca406b7065301adc15ac0c950333832880cce0c8e033383ca80cce0f260333831c80cce0c7a0333832180cce0c660333832980cce0dda064a816ec1dc405bb05ed016ec1dbc05bb05cd016ec1eac05bb0725016ec139c05bb07ef016ec137c05bb04dd016ec1e5405bb076d016ec157405bb0565016ec18fc05bb0561016ec157c05bb064b016ec0b74066705bb0199c16fc066705c50199c173c066705d70199c177c066705e70199c17c4066705f70199c17fc066706070199c183c066706170199c187c066706250199c1fac066701650199c1ffc0667015b0199c072c066707230199c0584066706f90199c1c14066700130199c13840667051d0199c207c06670329026d4059609be0165826e805960f2e01658419805960cf201658337805960f1e016580b58059602ca0333832b80cce0c520333833280cce0c5e0333832980cce0c8a0634816ec1b5c05bb0005016ec138405bb051d016ec207c05bb0329026d40b6e09be02db826e80b6e02d602db80b280b6e0e4602db80e681be2030304df00c0c13740303079700c0c20cc0303067900c0c19bc0303079500c0c1e3c0303076f00c0c1db40303076b00c0c20840303015f00c0c05a403030181016dc195c05b70629016dc16d405b70839016dc199405b705b7016dc171c05b70819016dc175c05b705df016dc179c05b702d7016dc17dc05b705ff016dc181c05b7060f016dc185c05b7061f016dc189405b707eb016dc18bc05b7063b016dc190c05b70653016dc192c05b706f3016dc1c5c05b70719016dc14bc05b7074b016dc085c0ffd02d783b880b5e0ede02d782f780b5e0be202d782f480b5e0bda02d782f080b5e0d7602d782ec80b5e0ba605cc816ac136c05ab04d9016ac12cc05ab0107016ac0f5c05ab0395030640b2e01ae02cb806a80b2e0bea02cb82fe80b2e059a02cb816b81e62056b089d015ac175c056b06af015ac1774056b0519015ac178c056b05ed015ac17cc0bd1025b812d80ad6048e02b5812180ad60d0a02b583e481a3a04b7025d012dc096c056b01a7015ac08cc056b0759015ac1a3c056b07c9034240ace088e02b3822281f3a056304d50158c1eb4056304750158c11dc0563045b0158c11ac0f9d027b826d809ee09b2027b806c809ee01be027b8302809ee0bfa027b81a1809ee0756027b81cb80e3a04f3013b013cc17dc04f306eb013cc1e3404f30629013cc20bc04f30647013cc1bc404f30791013cc18cc04f3063d013cc18c404f307ed013cc189c04f30621013cc186404f30611013cc182404f30603013cc12ac04f300d9013cc037c04f30545013cc14ec04f3034304164094e113a025383578094e0a22025382ea8094e0bda025382ed8094e0be6025382f48178203b7025300edc093c03b7068500edc1f240d1d00e7844b8039e0d8600e783608039e006200e780718039e01ce0538809dc2274027705d7009dc177c027705e7009dc1abc027705ef009dc17c4027705e9009dc17b4027705e1009dc17640fed009d826e8027607be04de803dc228400f7089b003dc136c00f704d9003dc1af400f7089f003dc04ec00f7007b004ec0214013b0081004ec01fc013b0841004ec2164013b084d004ec0fcc013b01db004ec027404f30485013cc10541165) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x76b00e5c1eac0397079b00e5c1d340397079300e5c0b74039701cb01adc1bb406b7056b01adc157406b704f301adc18cc06b7032f01adc136c06b7081f01adc138406b704e301adc1b5c030101cb816e8072e0f5601cb83928072e09ce01cb83f78072e09be01cb826e8072e0f2e01cb84198072e0cf201cb83378072e0f2a01cb83c98072e0f1e01cb83b88072e0ede01cb83b68072e0ed601cb83258072e06b601cb83198072e03960395841080e5602be039580b480e560cae0395831480e560b6a0395833280e560b6e0395832980e5610320395832180e560bae0395831d80e560bbe0395831780e560bce039583f580e560c4a0395830f80e560c2e0395830780e560c0e039582ff80e560bee) (ReplayFast.packedGroup 2 0x1adc0f5406b703d101adc1cb406b7072901adc1c9c06b704c301adc127c06b7032301adc0c9c06b7052701adc147c06b701f901adc0b7406b7020901adc082c06b702c501adc12ec06b7044f02b640b76041e02dd810880b7600c602dd80a1801c2039704e700e5c1fbc039704df00e5c1e3c0397))))
def a1 : List (Nat × Nat) := [(61,0x3681ac0cf050017803e005), (78,0x71c1ae0cf), (115,0x8803c01500900208080022005), (157,0xb9c005), (178,0x19c44aa24f0e3835810a007), (192,0x49a1c706b032c10a066027812c014004), (229,0x36c19c0a1042818001a004), (237,0x26a13301fc0de04f), (297,0x2e80260030005), (301,0x4d42660b805381e008003e81c40bc050027812806000e), (316,0x3941780bb02080c4022005), (317,0x22e11607041f40bb04d00e8062011), (344,0x10007f83b81c80de06b82f81760a2), (345,0x1fe0f2077839019e0a2), (346,0x2e80270038005), (357,0x8b04500e406a024411a089042010406202f), (362,0x2340e0840017c0bb0580280072019), (363,0x2e716e4ad2085), (365,0x1c703901900b4054026004800e004), (366,0x161060827813805e02e010404001f00e806802800e), (409,0x1b18d12085), (429,0x7703a01820a104882140c2055027810403400e)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x80501adc1a2406b7069d01adc1a5c06b7068f01adc204406b7081f01adc136406b704db01adc0f3406b703d101adc0d0406b7053501adc0d6c07ff04f301ffc007407ff00e301ffc0ffc082b0329020ac0c84082b0673020ac149c082b01c1020ac07e4082b002f020ac0834041503ff827980ffe01c603ff800e80ffe0e5a03ff839480ffe0e4e03ff824f80ffe0a3e03ff81f980ffe0ad603ff819680ffe064a03ff828a80ffe0a4e03ff800080ffe009203ff841880ffe00d6006481f9c130c07e701c101f9c00bc07e7006b01f9c083407e7005d01f9c05440405035b819780d6e0646035b819380d6e0ce6035b829380d6e0a3e035b801180d6e0092035a81f6c1e5c07db083301f6c19e407db066f01f6c198c07db079501f6c194407db065501f6c197c07db066501f6c192c07db0671040d409d609ce027583f7809d609be0275826e809d60f2e02758419809d60cf202758337809d60f2a02758374809d602c2027580af809d60c960275832b809d60c7e02758332809d60ca6064480e5c1eac039704e700e5c1fbc039704df00e5c13740397079700e5c20cc0397067900e5c19bc0397066300e5c1e540397079300e5c1e3c0397077100e5c1dbc0397076b00e5c09d40397064b00e5c1954039701cb01f6c13fc07db052d01f6c18fc07db05cd01f6c17b407db064901f6c0fa407db07ed01f6c189c07db062101f6c186407db061101f6c182407db060101f6c17e407db05f301f6c17a407db05e101f6c176407db03eb01f6c174c07db05d701f6c171c07db05df01f6c179c07db05f101f6c17dc07db05ff01f6c181c07db060f01f6c185c07db061f01f6c189407db07eb01f6c18ac07db016501f6c16d407db083901f6c16dc07db05bd01f6c002407db062901f6c058407db065701f6c199407db06e701f6c194c07db063301f6c19140c6d03eb83b780fae0eda03eb83b580fae0b9e03eb840c80fae0b8a03eb82db80fae0b7e03eb82da80fae0d6205ba81f4c18e407d3079301f4c1e3c07d3062d01f4c18c407d3063b01f4c18a407d306e703194072e0f2a01cb813a8072e0c9601cb80e580fa6098603e9824f80fa609ce03e983f780fa609be03e983c780fa60ed603e983d580fa60f3603e983eb80fa60fa603e983ee80fa60f9203e983d880fa609ba03e983cb80fa6106603e9833c80fa60cde03e983c980fa60efe03e983bc80fa60ee203e983b780fa60eda03e9841080fa602be03e980b480fa60cae03e9831480fa60b6a03e9833280fa60b6e03e9819980fa60ca603e982de80fa6103203e9831880fa60c8603e982eb80fa60fda03e982ef80fa60c4e03e982f380fa60c4203e9830c80fa60c2203e9830480fa60c0203e982fc80fa6001203e9841c80fa60b8e03e9816b80fa60bee03e982fd80fa60bfe03e9830380fa60c1603e9830780fa60c2e03e9830f80fa60c4a03e983f580fa60c5e03e9831a80fa60c7603e9832080fa60c6603e9832780fa60dde03e9838580fa60e0a03e9838780fa60e2203e9833080fa60cfa03e9827080fa60cd603e9840f80fa60cee03e9826c80fa609b603e9834180fa6079a03e981e880fa607aa03e9834480fa6068203e982fa80fa607be03e982f680fa60be603e982f480fa60bd603e982f080fa60bc603e982ec80fa60ba603e982e680fa60dc203e9837180fa60e4203e9835080fa6100a03e9834e80fa60d2e03e9834780fa6079e03e9827580fa607f203e9807180fa6002603e9844880fa60bba03e9828280fa6064203e9816280fa6048603e982f280fa604ba03e9800f80fa603f203e98134801ca079f03d101e7c0efc079f05df01e7c127c079f076f01e7c0c8c079f032701e7c0f3c072903df83a380f7e0e9203df834780f7e0d4203df834b80f7e100a069c81e7c17a4079f05eb01e7c1784079f05e501e7c1764079f01f901e7c174c079f05cd01e7c1b7c079f06e101e7c1b8c079f03cf01efc124c07bf002b043e40f3e05ba03cf803980f3e107a03cf803e80f3e02a2006281cac1dc4072b051b01cac1774072b05ed01cac178c072b05f302f4400260bbe000982f3800260f26000983b8800260ede0009835b800260d720009836b800260b9a000982f68002609c2000982f8800260be60009840f800260bee000982f48002609b6000982ff800260bc2000982f1800260c0e000982ec800260c1e000982e9800260c2e000982e4800260c3e00098312800260fd600098317800260c76000983198002600120395800680e560b86039581938177204eb01cb013ac130c04eb049f013ac139c04eb07ef013ac137c04eb078f013ac1dac04eb07ab013ac1e6c04eb07d7013ac1f4c04eb07dd013ac1f2404eb07b1013ac137404eb0797013ac20cc04eb0679013ac19bc04eb0793013ac1dfc04eb077b013ac1de404eb0771013ac1dbc04eb076d013ac1ba404eb06ed013ac1bcc04eb0713013ac1c5c04eb0719013ac1c9c04eb0729013ac14bc04eb055d013ac18a404eb0633013ac19f404eb0657013ac1a8404eb05cd013ac17b404eb0169013ac199404eb0805013ac16d404eb0333013ac1a7404eb05b7013ac18c404eb0819013ac1fb404eb05d7013ac189c04eb05df013ac188404eb05e7013ac186404eb05f1013ac184404eb05f7013ac182404eb05ff013ac180c04eb0601013ac181c04eb05f9013ac183c04eb05f3013ac185c04eb05e9013ac187c04eb05e1013ac178c04eb0625013ac176404eb07eb013ac174c04eb062f013ac171c04eb063b013ac20e404eb0643013ac1b5c04eb06d3013ac1b4404eb064d013ac138404eb0661013ac207c04eb066b013ac136404eb04db013ac19dc04eb03c7013ac0f3404eb03d1013ac0f5404eb0683013ac0d0404eb0689013ac14d404eb0697013ac1a3c04eb035b013ac13cc04eb01c1013ac001c04eb0005013ac038c04eb03f9013ac17f404eb05dd013ac224404eb034f013ac0c8404eb056d013ac131c04eb0527013ac0b1404eb0243013ac07e404eb0209013ac09d404b9) (ReplayFast.packedGroup 3 0x3ff83ee80ffe0f9203ff83c980ffe0f1e03ff83b680ffe0ed603ff819480ffe064203ff833980ffe07f203ff82f280ffe05d603ff844880ffe03f203ff843e80ffe034a03ff812680ffe04a203ff834c80ffe0d1e03ff840181a5a06b7049f01adc139c06b707ef01adc137c06b7078f01adc1dac06b707ab01adc1e6c06b707d701adc1f4c06b707dd01adc1f2406b707b101adc0fb406b7079701adc20cc06b7067901adc19bc06b7079501adc1dfc06b7077901adc190c06b7064d01adc192406b7063f01adc208406b7065701adc199406b7066101adc194c06b7066b01adc19c406b7064b01adc19dc06b7067b01adc1bcc06b7071701adc1c9c06b7072901adc19f406b706a101adc1a0c06b7))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1d780f78075e07f201d780c48075e112201d782638075e03ae041582608105603ee0415823a810560b060415811f81056069e05fc80ebc130c03af020b00ebc20f403af04bd00ebc075c082b02c5020ac11740b0103ff827080ffe103e03ff826d80ffe09b203ff81ea80ffe07a203ff81df80ffe09ce03ff83f780ffe09be03ff83eb80ffe0fa6) (ReplayFast.packedGroup 1 0x1d782708075e103e01d7826c8075e09ce01d783f78075e09be01d783ec8075e0fae01d783e98075e0f2601d783c78075e0efe01d783bd8075e0986))))
def a2 : List (Nat × Nat) := [(4,0x69c2e81644aa6249050821401a00b), (229,0x1b60ce050821401a004), (235,0x1160580298100073833817c0bc05c02c0120085030814009e04d025008003a00c), (314,0x69b06b033810a049), (429,0x1a741b60ce050821401800b), (458,0x5d02c8827010a01c), (487,0x2e816e8b2256911703b81820a6050824410a06102e014009e041), (495,0x39683c81d4023), (500,0x1a70ce6085), (501,0x15f0426085), (502,0xd66085), (505,0x30413809003081700b004f02080c004001d00a004401c00c), (511,0x1cb44c022e10f05381ce0ce0508274120085028013c09400e)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5e900b2c180402cb05f902f9400ce0f5600338273800ce0fde003381f6800ce0f2e00338419800ce0cf200338337800ce0f1e00338373800ce0c5200338019805960bf201658300805960c1201658308805960c3201658310805960c4e016583f6805960c62016581f480596066601658324805960cca0165831f8059610420656806cc1dc401b305f1006cc0b5c01b305ed006cc171c01b306b5041c400ce0f2e00338377800ce0cfa003383ca800ce0dda00338325800ce0f1e00338373800ce0c5200338273800ce0fde0033826f800ce0ed6003383d5800ce0f36003383e4800ce0f620033826e800ce0ee200338317800ce0c6a00338320800ce0c9e0033801980366104200d980b4803660cae00d9841c803660cc200d982e3803660cd600d982e9803660cee00d982ec803660d0600d982f0803660d1200d982f48036607be00d982f9817b2006704e70019c1fbc006707710019c14b40067063f0019c17b4006701650019c17cc006708390019c17a4006705c70019c1784006705d902e9400c60bbe003182f3800c609ce003183f7800c609be003183c7800c60ed6003183d5800c60f36003183e4800c60f62003183cb800c60f2a003183c9800c60ee200318358800c60d72003182da800c60bda003182db800c60be2003182de800c60bee003182ff800c60c0e00318307800c60c2e0031830f800c60c4a003183f5800c606b6003181f4800c60fda00318313800c60c420031830c800c60c2200318304800c60c1600318300800c60bf2003182f9800c60bd2003182f0800c60bb2003182e9800c60b9200318019800c60aba003182b2800c60c7e003182b0800c60c9600318350800c60cfa00318402800c60d3a00318106800c60c6600318373800c60c5200318317800c60c6a00318322800c60ca60031832f800c60cd60031833b800c60d0600318344800c60d2e00318347800c602f200318270800c6103e0031826d800c609ce003183f7800c609be003183c7800c60ed6003183cd800c60f92003183cb800c60ac20031833e800c60f2a003182ae800c60c960031831f800c60dce00318314800c60c5e0031831a800c60c8a00318329800c60cbe00318335800c60cee00318341800c60d120031834b800c60d1e003180bc800c609c20031840f800c609b20031826e800c610660031833c800c60cde00318332800c60cae0031839a800c60e620031824f800c60fa6003183ee800c60efe003183bc800c6079a003181e8800c6068200318299800c601b2003182af800c6065e00318194800c6065a00318192800c609e20031828e800c60a2600318292800c601c600318000800c6003200318024800c60062020b803c801ca01b304e7006cc1fbc01b304df006cc1e3c01b3076b006cc1e6c01b307c9006cc1e5c01b30561006cc19f401b30795006cc157401b3064b006cc18fc01b306e7006cc18a401b3062f006cc18d401b30645006cc194c01b3065f006cc19ac01b30677006cc1a0c01b30689006cc1a5c01b3068f006cc05e401b304e1006cc207c01b304d9006cc0f4401b303bf006cc137401b30833006cc19e401b3066f006cc199401b30657006cc1cd401b30731006cc127c01b307d7006cc1f7401b3076d006cc0be401b3020b006cc147401b30327006cc0c8401b304f1006cc149401b30019006cc0bac01b3087d006cc036407ff013d01ffc20ac07ff0079003740be609ce02f983f780be609be02f983eb80be60fa602f9825d80be6038e02f9838180be6038a02f9827880be609c202f982b180be605f203ff840f80ffe112203ff81ea81362041b062b0106c1e3c041b06370106c18ec041b02750106c18bc0c51020b82618082e0f2e020b82b08082e0cfa020b83ca8082e0aba020b83258082e0c7e020b824f8082e09ce020b83f78082e09be020b83c78082e0ed6020b83cd8082e0fae020b83e98082e0f92020b826e8082e1066020b833c8082e0cde020b83c98082e0dce020b80f78082e0c52020b83178082e0c6a020b83228082e0ca6020b832f8082e0cca020b83358082e0cae020b833b8082e0e62020b83978082e0d06020b8105808360d12020d810a808360d2e020d83478083602f2020d8270808360312020d840f80836098e020d811a8083609b2020d82b18083607a2020d81ea81152006705df0019c1dc4006706b90019c17b4006703e90019c1fb4006706270019c1884006706190019c1844006706090019c1804006705f90019c17cc006705eb0019c179c006705f10019c17ec006705f70019c180c006705ff0019c182c006706070019c183c006706170019c187c006706250019c1fac0067049f0019c139c006707ef0019c137c0067078f0019c1dac0067079b0019c1f4c006707dd0019c1374006707970019c20cc006707950019c1e4c0067077f0019c1de4006708210019c057c006706570019c18a40067062f0019c18d40067063b0019c1904006706330019c1bb4006706ef0019c05cc0067064b0019c19f4006704e10019c193c0067081f0019c1984006704d90019c136c0067066b0019c0f34006703d10019c19dc0067067b0019c0d04006706830019c17d4006706890019c00cc041b032f0106c0c8c041b03270106c19cc041b05e50106c0e54041b01ef0106c06dc041b01f90106c008c041b00490106c075c041b02070106c083c041b02110106c0184041b014300384075e029201d780a88075e00e201d7803e80182006701730019c13840067081f0019c136c006704d90019c0f54006703d10019c0f34006703c70019c0efc006705df0019c1dc4006706b90019c17b4006705f30019c17ac0067049f0019c139c006707ef0019c137c006707d70019c1f740067077f0019c1dec0067076d0019c1dac006705c30019c0074006700e30019c06ec0067002f0019c00cc03af018d00ebc06ac03af020d00ebc0ffc03af039500ebc075c082b0673020ac0c94082b05e5020ac0bac082b0049020ac21f4082b0003020ac1294082b00a1020ac0d4c0bf9) (ReplayFast.packedGroup 3 0x45808480116003e0045841580116008e00448018c177c006305e70018c072c006307ab0018c139c006307ef0018c137c006304dd0018c0fb4006306470018c1e5c006308330018c19e40063066f0018c1e54006307930018c1e3c006307710018c00c402cb00d900b2c17dc02cb05ff00b2c181c02cb060f00b2c185c02cb061f00b2c189402cb07eb00b2c00cc02cb062b00b2c18cc02cb063700b2c18f402cb020d00b2c09d402cb064300b2c192402cb062900b2c18fc02cb063100b2c208402cb016900b2c1fb402cb065700b2c20e402cb062700b2c199402cb05c700b2c188402cb065300b2c174c02cb061900b2c192c02cb05d900b2c184402cb052f00b2c178402cb060900b2c17b402cb))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x7ef0023c137c008f07d70023c1f4c008f07dd0023c1e4c008f078f0023c13ac008f03f90023c038c008f08910023c1414008f02c50023c090c008f02350023c0974008f02650023c00bc008f04930023c008410f900458370801160dbe0045824f80116065e0045819680116064a00458275801160baa004582f280116037600458071801160002) (ReplayFast.packedGroup 0 0x23c13fc008f01b70023c139c008f))))
def a3 : List (Nat × Nat) := [(24,0x16444260db067028410a004), (25,0x338884c1b60ce0428134014004), (34,0x10f08601c20c1050821409e04d02080a402600c), (35,0x22e080039c1c00ce05f02c0120085035818409a041014808002600c), (108,0x5ce2dc8214014004), (235,0xc104f027010205e02e010404001f00e806801c00c), (262,0xd38671126835819c085)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2d783b580b5e0f5602d783cd80b5e0fb202d783eb80b5e0fba02d780e5804220417077f0105c1de40417033d02fa4072e057201cb827f8072e048601cb82658072e04ba01cb81328072e04de01cb81398072e036e01cb82758072e011201cb84158072e092601cb8010821f2036f04ff00dbc1dfc036f077b00dbc1de4036f049500dbc0bdc036f049300dbc0694036f020100dbc13ec036f02df00dbc1814036f013f00dbc22b4036f00c500dbc17f4036f04a501a94023e09fe008f82738023e0fde008f826f8023e0f1e008f83b58023e0f56008f83cd8023e0fb2008f83eb8023e0f62008f82558023e07a6008f81de8023e0212008f8047806de049e01b781b2806de06e201b781b5806de0c0a01b78282806de0bfa01b78051806de037201b7811a806de057201b78095806de016a01b7813680972011f03d30047c12ac011f049b0047c13fc011f06e30047c1b7c011f07950047c1e4c011f078f0047c1dbc011f04eb0047c06ec011f00890047c023c036f03f700dbc1414036f024300dbc08d4036f02b900dbc0974036f026500dbc099c036f002f00dbc0194036f001f00dbc12fc036f04fb00dbc209c08410109828780426082204748047c12ac011f049b0047c0db4011f03670047c17f4011f06050047c08f4011f012b0047c028c011f00670047c02fc01690047827f8011e02e2004780228011e0bae004783b88011e0d76004782f68011e0f2e004784198011e0cf2004783378011e0f560047838f8011e0cae004783328011e0666004783c78011e09ce004783f78011e09ba0047826f8011e02be004783148011e0c62004783f68011e0c4e004783108011e0c32004783088011e0c12004783008011e0bf2004782f98011e0bd2004782f18011e0dc60047836f8011e0ed6004783cd8011e0fae004783e98011e0f92004783c98011e0986004780db8011e0396004780238023e07a6008f81e28023e05ae008f81848023e09d6008f81fc8023e0112008f80848023e046a008f822b81412008f04e70023c1fbc008f04df0023c1e3c008f076b0023c1eac008f079b0023c1f24008f00450023c175c008f07710023c1aec008f05ed0023c1e5c008f08330023c19e4008f066f0023c1c7c008f06570023c1994008f03330023c1374008f04ff0023c057c008f06290023c18c4008f07ed0023c189c008f06210023c1864008f06110023c1824008f06010023c17e4008f05f30023c17a4008f05e30023c05c4008f01b70023c072c008f04c30023c1b8c008f06df0023c1f5c008f07d30023c1e4c008f020b0023c13ac008f03f90023c023c008f004701a0c0c240683010901a0c08d406830453028240c2605f205dc8023c13ac008f008f0023c130c008f04e70023c1fbc008f04df0023c1f4c008f07dd0023c1dfc008f07790023c0ee4008f03c30023c0f24008f03410023c011c0be902f983be80be60ef602f9818b80be60f86031080e5c1b8c039706df00e5c1df40397077b00e5c072c05f30085017cc022c05f304fb017cc177405f30165017cc0c24062d020b82618082e0f26020b83c78082e09fe020b80db8082e092a020b83bd8082e0ef2020b81778082e07f6020b82658082e008a020b82eb8082e0ee2020b835d8082e0bda020b83cb8082e1066020b833c8082e0cde020b83d58082e0e3e020b832b8082e0cca020b81998082e09ce020b83f78082e09ba020b826f8082e02be020b83148082e0c62020b83f68082e0c4e020b83108082e0c32020b83088082e0c12020b83008082e0bf2020b82f98082e0bd2020b82f18082e0ed6020b83cd8082e0fae020b83e98082e0efa020b810580be608aa02f9804280be6011602f981e480be609f602f982ee80be606120316816bc125405af04ff016bc06dc05af04c3016bc1e4c05af078f016bc1dec05af0779016bc12ac05af0365016bc0dc405af036b016bc181405af03fb016bc141405af05fd016bc094405af02f5016bc0b1405af0235016bc028c05af025d016bc124c05af026d016bc09bc05af08ad016bc050c0169020b824a8082e09fe020b80db8082e0986020b80b88082e0f26020b83c78082e0ef6020b83bc8082e05de020b81fd8082e0996020b822a8082e09ae020b82438082e0906020b83548082e0a1e020b80f68082e0472020b80fb8082e0312020b810a8081a0397079300e5c1df40397077b00e5c131c0397010900e5c17740397016500e5c0c5c039707c3018840596098e016583cb805960f26016581d180596074e04388084c126c021301ef0084c01940213018f00c4401160ede004583b6801160ed60045840c8011607d6004582db801160b9a00458359816d2006301cb0018c127c006304e70018c1fbc006304df0018c1e3c0063076b0018c1eac0063079b0018c1f5c006307d30018c1f74006307c90018c1ec4006304dd0018c1e5c006308330018c19e40063066f0018c1e54006307930018c1dfc006307790018c1dc40063076f0018c1db4006305df0018c179c006300310022c1734008b06b30022c1adc008b06bb0022c1c64008b071f0022c1c84008b04ff0022c140c008b05b50022c20e4008b00d90022c17b4008b064b0022c195c008b06a10022c057c008b067d0022c16dc008b05c70022c17dc008b06650022c2014008b06290022c2064008b05ff0022c0ccc008b06530022c1a74008b06310022c181c008b06430022c1fb4008b060f0022c189c008b06170022c1884008b061f0022c1864008b06250022c1844008b07eb0022c1824008b060b0022c18bc008b020d0022c1804008b06350022c18cc008b05f90022c17ec008b06410022c1914008b05f30022c193c008b05e90022c17ac008b06610022c1784008b066b0022c19c4008b05db0022c19dc008b067b0022c1a0c008b06890022c1a5c008b068f0022c2044008b081f0022c1364008b04db0022c0efc008b03cd0022c0f44008b03d50022c0d04008b05f50022c0114021306730084c06dc021300470084c0c9c021303cf0084c07bc0729) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x123827f8048e0372012380478048e02e2012383728048e0dc6012383708048e09ce012383f78048e09be012383c78048e0ed6012383d58048e0f36012383ec8048e0fae0123816b8048e0972012381388048e0a1e012382088048e076e012381d98048e075e0123823e8048e0c0a0123830a8048e0c3a012382688048e01fe012380498048e01f2012380558048e024e012380918043204e302350138c13fc04e302430138c06e404e304cb0138c05c404e307930138c1e3c04e302b90138c097404e302650138c09bc04e30271019ec09cc067b0189019ec06dc067b04bf019ec13ac067b03f7019ec0224067b082b019ec1084067b001f019ec104c09f502d7827380b5e0fde02d7826f80b5e0f1e) (ReplayFast.packedGroup 2 0x1cb80958072e025e01cb82fe8072e086a050a8091c023c024704ff0091c05c4024704e70091c1fbc024704df0091c1e3c0247076b0091c1eac0247079b0091c1f5c024707dd0091c06e4024702350091c03940247012300e5c1214039703c100e5c072c0a1d012380728048e046a))))
def a4 : List (Nat × Nat) := [(24,0xb220db067028410a004), (34,0xaf8085), (35,0x9f045c22c114036c19c0c105002140d6061026810402600c), (71,0x11708b01c20db06703041620a004281ac0c004d020807402600c), (132,0x10007b03b81c20db05f02140fc013), (145,0x11d08d845c22c070836c19c0c105e028010a071035818009a041014807402600c), (178,0x1da0ea06082f413a085), (219,0x45c22c0a704b819c0bc058028012208503f81b80d60500250104060013), (229,0x11603c41da08502080f403a013), (261,0x4500e8058029810a028), (380,0x1b60bc050027410a01c), (388,0x4380db05e028010a01c)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x629000fc18fc003f0631000fc2084003f0169000fc1fb4003f0657000fc189c003f0665000fc1884003f0653000fc1864003f064b000fc1844003f0729000fc1824003f0065000fc1804003f0069000fc01ac003f05f9000fc17cc003f05e9000fc1784003f05d9000fc174c003f05c7000fc20e4003f017f000fc007c008f03530023c0dac008f036d0023c13cc008f056d0023c0074008f01c304154007e0eda001f82528007e0686001f80018007e004a0542800bc0114002f05d7000bc177c002f05e7000bc1dc4002f0747000bc17b4002f05f1000bc17dc002f05ff000bc181c002f060f000bc185c002f061f000bc1894002f07eb000bc18ac002f076f000bc004c002f05cd000bc00c4002f07ab000bc139c002f07ef000bc137c002f04dd000bc0fb4002f0647000bc1e5c002f0833000bc19e4002f066f000bc1e54002f0793000bc1e3c002f077f000bc1dec002f0779000bc005c003f0633000fc18dc003f063d000fc0834003f0275000fc190c003f0649000fc18a4003f063f000fc18c4003f0821000fc05a4003f07ed000fc195c003f0627000fc1994003f0621000fc194c003f0619000fc192c003f0611000fc1824003f0601000fc17e4003f05f3000fc17a4003f05e1000fc1764003f05d3000fc171c003f0839000fc1b54003f06d1000fc0014003f04f3000fc0dac003f02ef000fc0d3c003f0353000fc12ec003f04c7000fc10d4003f0343000fc15b4003f0543000fc090c003f00c5000fc09bc04b9001783b78005e0026001782e68005e001a00328009c0114002705d70009c00c4002704e70009c1fbc002704df0009c1e3c0027076b0009c1eac0027079b0009c1f64002707d70009c1f4c002707dd0009c1f24002707b10009c1374002705df0009c179c002707970009c20cc002706790009c19bc002707950009c1e4c0027077f0009c1dec002707790009c1dc4002706b70009c1aec002706df0009c1b8c002706e50009c1c640027071f0009c1c84002704ff0009c140c002700d90009c17b40027064b0009c195c002706a10009c057c0027067d0009c17dc002706650009c2014002706290009c17fc002703330009c194c0027069d0009c18c4002706070009c190c002707ed0009c183c002706270009c185c002706210009c188c0027061f0009c18640027061b0009c1894002706110009c184c002707eb0009c18240027060b0009c18bc0027020d0009c1804002706030009c18d4002706330009c17e4002705fb0009c1904002706450009c17cc0027064f0009c17a4002706610009c178c0027066b0009c19c4002706770009c19ec002706830009c1a24002706910009c1a5c0027069b0009c1a3c002706a50009c2044002701710009c1a9c0027081f0009c201c002704d90009c136c0027001f0009c1c2c0027070f0009c1c44002700470009c004c002f00170047c13ac011f05fd0047c0dac011f020b0047c0bbc011f02f70047c124c011f008f0053c12dc014f014d0053c0544014f01430053c049c014f034f0053c0d4c014f061d0053c072c014f04a50053c0d0c014f05050053c1814014f02430053c0314014f026f012e4023e0926008f82fe8023e06d6008f824d8023e09fe008f83728023e0dc6008f836f8023e0f26008f83c78023e0efe008f83bd8023e011e00a781a78029e06a600a782528029e014e00ef821a803be07f600ef8282803be091200ef8121803be01ca00ef8082803be00c600ef8114803be01de0109826880892020b05050082c124c020b01590082c051c020b007f0082c0974020b04fb0082c09bc020b02df0082c03140c0900ef827f803be019e00ef80d6803be034a00ef80db803be098200ef823e8143a014f049b0053c1b8c014f06df0053c1e5c014f07930053c1aa4014f043b0053c0fd4014f044d0053c19cc014f02c10053c022c014f00630053c083c014f02a30053c081c014f029b0053c1304014f01f70053c1344014f047d02874023e0772008f81cb8023e074a008f830e8023e0d52008f81448023e011e00a780888029e021a00a780998029e094a00a781af81812011f049b0047c0464011f02a90047c018c011f0159014d4011e0bba004781848011e096e004781d18011e078a004781cc8011e073e004781d38011e0bfa004781058011e0c3a004783068011e0d52004781448011e014e004780828011e0122004780868011e024200ee800fc13fc003f0171000fc0114003f05d7000fc1dc4003f06bb000fc17b4003f0797000fc20cc003f0679000fc19bc003f07ab000fc1c7c003f0657000fc1994003f0333000fc1e3c003f04e7000fc1fbc003f04dd000fc137c003f015f000fc18a4003f0631000fc1fb4003f0627000fc1884003f0619000fc1844003f0609000fc1804003f05f9000fc17cc003f05e9000fc178c003f06e5000fc1dac003f079b000fc1f64003f07d7000fc1f24003f0047000fc19cc003f001f0047c1774011f03090047c12dc011f03b90047c0e8c011f03c90047c0e64011f03a70047c0424011f05fd0047c1874011f06a90047c093c011f023d0047c04dc011f02890047c029c011f01130047c08bc0449001f827f8007e0dc6001f836f8007e09ce001f83f78007e09be001f83c78007e0ed6001f83d58007e0f36001f83ec8007e0fae001f83e98007e0fba001f83bd8007e0ef2001f824d8007e011e001f81058007e003e012382658048e0372012381218048e046a012380728048e02460267825b8099e0772026781e48099e02120267815c8099e04ba02678133809c604de02718033809c600be027180a3809c601120271803f809c603e602718275809c609f602718285809c605ee0271816f809c6074a02718249809c60c0a02718456817f2003f049b000fc1b8c003f06df000fc1f5c003f07d3000fc1414003f048d000fc2244003f0455000fc12ec003f03f5000fc13ac003f0089000fc038c003f01cb000fc019c003f006b000fc20ac003f0493000fc007c04e304fb0138c008410f5) (ReplayFast.packedGroup 3 0x4783188011e0cee004783f68011e0d06004783138011e0d12004783108011e0d220047830c8011e0d3e004783088011e0d32004783058011e0372004781218011e046a004783028011e04ba004780128011e015a004781318000a003f0045000fc175c003f05df000fc179c003f0771000fc1d1c003f05ed000fc17c4003f05f7000fc17fc003f0607000fc183c003f0617000fc187c003f0625000fc1fac003f062b000fc126c003f076f000fc004c003f05cd000fc1eac003f04e7000fc1fbc003f04df000fc1374003f03ed000fc191c003f0797000fc20cc003f0679000fc19bc003f0795000fc1e3c003f077f000fc1dec003f0637000fc18f4003f020d000fc09d4003f0643000fc1924003f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4783a38011e0bda004782f88011e0bee004782ff8011e0c0e004783078011e0c2e0047830f8011e0c4a004783f58011e0f1e004783738011e0c52004783178011e0c6a004783208011e0c9e004780bc8011e0f2e0047839f8011e0cfa004784198011e0cf2004783378011e0eda004784108011e0cae004783328011e0cc2004781998011e0cd6) (ReplayFast.packedGroup 0 0x4783ca8011e0dda004783258011e008a004782eb8011e0bbe004782f38011e0ee2))))
def a5 : List (Nat × Nat) := [(9,0xdb0670214026004), (11,0x7e836c19c0c105e02ec15a08504001ac07c030016007401a004), (15,0x24d06d83381820bc05d82b410a06b01800b004001d00d0050018004), (35,0xeac1c7078035815c08504001ac09e04d018006801800b)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x12380228048e0bae012382ef8048e0bce012383ca8048e0f26012383b88048e0dde012383798048e0e82012383198048e0c96012382f68048e0ca6012382f88048e0c86012382fb8048e041a012382ff8048e0fd6012383038048e0c4a012383078048e0c3e06168090c15240243054700774044e0efe011383bd8044e06c2011381a180d4a0213077f0084c1dec021304a90084c00940213024d0084c0414021300c50084c1294021303530084c0d440213036b0084c131c021305c30084c0974021302650415404160efe010583bd80416019a010581378041610560105812e804160b86010582638041606d6034e8077c1e5c01df067d0077c1eac01df04e70077c1fbc01df08210077c195c01df04dd0077c137c01df015f0077c1e3c01df076b0077c1e6c01df07c90077c1a3c01df076f0077c004c01df05cd0077c1ec401df07250077c011401df05d70077c177c01df05e70077c1a8401df08050077c1a7401df06970077c1a2401df06830077c19dc01df066b0077c198401df064d0077c190c01df00cb0077c1ae401df052f0077c036401df07230077c17dc01df01cd0077c17fc01df06f90077c181c01df00330077c183c01df07eb0077c185c01df0625030f4032e09ce00cb83f78032e09be00cb83c78032e0ed600cb83cd8032e0e9a00cb80228032e0bae00cb82ef8032e0bce00cb83c98032e0ee200cb82f68032e0e9600cb82f88032e043200cb82fb8032e0e4600cb82ff8032e0dda00cb83038032e0c6600cb83078032e041a00cb830b8032e0fd600cb83128187a00cb052b0032c155c00cb05590032c156c00cb07230032c08640e95001783d88005e0f56001782738005e0fde0017826f8005e09ba001780228005e0bae001782ef8005e0bce001783cb8005e10660017833c8005e0cde001783c78005e0ee20017839f8005e0e8a001783a38005e0cfa001783508005e0bda001782f88005e0bee001782ff8005e0c0e001783078005e0c2e0017830f8005e0c4a001783f58005e003e0017800b801960aaa0065830e801961042006580af801960c460065832b801960c5200658313801960cca006583f68019606660630800fc139c003f07ef000fc137c003f04dd000fc1e54003f078f000fc159c003f06a9000fc15c4003f0821000fc057c003f0807000fc192c003f0657000fc18a4003f06a7000fc18bc003f06a5000fc18d4003f069b000fc1904003f0691000fc193c003f0689000fc1984003f0683000fc19dc0cd5001780228005e0bae001782ef8005e0bce001783b88005e0e8e001782f68005e0be2001782fb8005e0bfe001783038005e0c1e0017830b8005e0c3e001783128005e0fd6001783d88005e0e8a001783508005e100a001783b78005e0026001782e68005e0062001783d58005e0e4a001782738005e0fde0017826e8005e07da001783cb8005e10660017833c8005e0cde001783ca8005e0f26001783c78005e08d20017800b8007e003e0065824c80196014e006580328032e0aba00cb831f8032e0a9600cb82b18032e0c9600cb83248032e07d200cb81068032e0fda00cb83198032e0c4e00cb83738032e006600cb83108032e0c5200cb836c8032e009200cb836e8032e0c3200cb83178032e0a4a00cb83088032e0c6a00cb81d68032e0c1600cb83228032e071e00cb81c88032e0ca600cb81a18032e06e600cb83328032e0c0a00cb82a88032e0cae00cb81228032e0e6a00cb83998032e018a00cb807e8032e095a00f68032c126400cb00450032c175c00cb05df0032c179c00cb07710032c1d1c00cb05ed0032c17c400cb05f70032c17fc00cb06070032c183c00cb06170032c187c00cb06250032c1fac00cb07970032c1cfc00cb067d0032c1d1400cb076f0032c173400cb04df0032c137400cb08330032c19e400cb066f0032c1e5400cb078f0032c208400cb015f0032c05a400cb06570032c18a400cb06650032c18bc00cb03330032c18d400cb06310032c190400cb07ed0032c189c00cb06210032c186400cb06110032c182400cb060b0032c180400cb05f90032c17cc00cb05e90032c17ac00cb05e10032c176400cb05d30032c171c00cb08390032c1b6400cb00490032c1b7400cb05e50032c0eb400cb038f0032c0d0c00cb06050032c094400cb00c50032c033400cb026f0032c01940197064b0065c1c8c0197064f0065c0734019706610065c1be40197066b0065c19dc019706830065c1a24019706910065c1a7c019706990065c06e401970235012e4019600ca056c8053c1dfc014f077b0053c0db4014f043501a740196008e006581b58019609e6006580e1820aa008f04cb0023c1dfc008f077b0023c1de4008f034f0023c131c008f025d0023c12ec008f01c30023c0bbc09e5001f800b8007e008a001f82eb8007e0bbe001f82f38007e0ee2001f83a38007e0bda001f82f88007e0bee001f82ff8007e0c0e001f83078007e0c2e001f830f8007e0c4a001f83f58007e0c56001f83a28007e0e7e001f80098007e0f56001f83928007e09ce001f83f78007e07da001f83c98007e008e001f83198007e0c6e001f81068007e003e0065813a801960c9200658396801960c7e0065837c801961042006580e681c8a008f00450023c175c008f05df0023c179c008f07710023c1d1c008f05ed0023c17c4008f05f70023c17fc008f06070023c183c008f06170023c187c008f06250023c1fac008f07b10023c1d14008f06a10023c2014008f076f0023c004c008f05cd0023c00c4008f07ab0023c139c008f07ef0023c1dfc008f077b0023c1de4008f076d0023c00cc008f01790023c0194008f034f0023c0d4c008f04350023c1294008f03430023c011c014f05630053c1504014f02450053c023c014f04930053c006c014f02f702784023e0006008f80658031200cb04e70032c1fbc00cb036b0032c0db400cb03610032c011c00cb04f10032c158c00cb05410032c072400cb02350032c091400cb001b0032c02b400cb025d0032c09bc0189) (ReplayFast.packedGroup 4 0x32e09ce00cb83f78032e09be00cb83c78032e0ed600cb83cd8032e0f9200cb83478032e09ba00cb80228032e0bae00cb82ef8032e0bce00cb81f68032e0f2e00cb83ca8032e0ee200cb82968032e0aba00cb82b28032e0c7e00cb82b08032e0bda00cb83258032e0d4200cb83248032e0cfa00cb82f88032e100a00cb8065805860bee0161834e8058602c201ad82ff806b60d2e01ad8314806b60c0e01ad8344806b60c1e01ad8341806b60c2e01ad833b806b60c3e01ad8335806b60c4a01ad832f806b60fd601ad8329806b60c5e01ad8322818d20213076f0084c004c021305cd0084c139c021307ef0084c137c0213078f0084c1dac021307ab0084c1e6c0213074d0084c1c94021304dd0084c0114021305d70084c177c021305e70084c1e5c021308330084c19e40213066f0084c1e54021307930084c1dc4021308210084c057c021301690084c195c021306290084c16d4021306650084c16dc021303330084c16f4021306310084c1fb4021306270084c1884021306190084c1844021306090084c1804021305f90084c0194021301130084c0484021301230084c03bc021307170084c1d240213057f0084c192c021305ed0084c194c021305f10084c17cc021306430084c17dc021305e90084c17fc021305e10084c181c021305d90084c183c021305d30084c185c021305c70084c17240213061f0084c20e4021306250084c1fac0213020d0084c18cc0213000d0084c06e40211))
def a6 : List (Nat × Nat) := [(11,0x1b60ce06082f015a08504001f00d603e01d00e0068030016008003a004), (15,0x33889cc4ca0fc06b033810a07c), (35,0x17005e02c015a0a004282000e206e02a813c06002c), (50,0x5d02140d406602d0158074012), (71,0x5702280dc04a01f00c005e02a00d003801800b), (83,0x3f41e20c105e02b410a02c), (101,0x79035819c085035016809c012), (119,0x6d833810a072035019009e004), (130,0x10804bc1e00c105e02b410a08003881b80a0030016008001c00c), (132,0xf006d83381820bc056821410006a02780f8074030016008003a004), (137,0x3041780bb05782b410a02c), (144,0x6d833815c085035013c05c004), (145,0x6c606b033810a065)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x10982eb804260bbe010982f3804260ee2010983cb8042610660109833c804260cde01098273804260fde01098410804260cae0109833280426024601098077804260e92010982f6804260be2010982fb804260bfe01098303804260c1e0109830b804260c3e01098312804260fd6010983c9804260f2a0109838b804260c9601098329804260c8601098106804260c66010980198042602e601098006804260ed60109826e8042609be010980b4804260b6a010982db804260b7a010983c78042602be0109831480426066601098318804260fda01098313804260c420109830c804260c2201098304804260c02010982fc804260be6010982f4804260bc2010982ec804260ba6010982e4804260bf601098305804260ed2010983b3804260062010983cd804260fa6010983ee804260efe010983bd804260212010d825a80436009e010d809380436022a010d808880436021a011780998045e094a011783028045e06c20352808ac05cc022b000d008ac0454022f01170097c04a4025f036b0097c170c025f001d0097c06ec025f00890415404a6094e012983bf804a60ef6012983bc804a60eda012981a9804a6094a01298001804a609260129800e804a605ee05c28093c12d4024f04a70093c1dfc024f077b0093c1de4024f076d0093c12ac024f01450093c0d4c024f020b0093c0444024f04a50093c038c024f01150093c170c024f00030093c124c05ed010982538042609ce010983f78042609be010983c7804260ed6010983d5804260f36010983e4804260d1e010983cb8042610660109833c804260cde01098392804260f620109800980426019601098410804260cae010983328042602460109833e804260f2a01098077804260e2e010983258042609ba010980af804260c5201098022804260bae010982ef804260bce010983b8804260e92010982f6804260be2010982fb804260bfe01098303804260c1e0109830b804260c3e01098312804260fd601098317804260c6a01098320804260c9e01098330804260cd60109833b804260d0601098344804260d2e0109834e804260d4601098353804260d560109840480426100e01098401804260cf6010983c9804260eda010983b7804260b9a01098329804260c8601098106804260c66010980198042602e6010983d08042602d2010982da804260b6e010982de80426066601098318804260fda01098313804260c420109830c804260c2201098304804260c02010982fc804260be6010982f4804260bc2010982ec804260ba6010982e4804260bf601098018804260fb2010983eb804260fa6010983ee804260e9a010980328042602260109809080426024e0109809480426025e010980848058609560161806b8082a025f012f00b0c11b402c3046900b0c1ab402c302b70354404be09ae012f8273804be0fde012f826f804be0f1e012f83b5804be0f56012f83cd804be0fae012f83ec804be024e012f8012804be0f2e012f8419804be1042012f832b804be0f2a012f838b804be0c96012f826e804be02be012f8314804be008a012f82eb804be0bbe012f82f3804be0ee2012f83a4804be0bda012f82f8804be0bee012f82ff804be0c0e012f8307804be0c2e012f830f804be0c4a012f83f5804be0c5e012f831a804be0c82012f8327804be0cc2012f8335804be0cf6012f83c9804be0cf2012f8337804be0cca012f8329804be0c86012f8106804be0c66012f80b9804be001a012f8199804be0c62012f83f6804be0c4e012f8310804be0c32012f8308804be0c12012f8300804be0bf2012f82f9804be0bd6012f8097805860bca016180248058602c201ad8260806b6040201ad823e81ab202c304a700b0c126c02c3007100b0c075c02c301af00b0c07cc02c3070700b0c161c02c301a500b0c029c02c3024d02bf404be094e012f8089804be09ce012f83f7804be09be012f83c7804be0ed6012f83d5804be0f36012f83ec804be0fae012f81d6804be0616012f80978058608260161820c805860ce60161815d81ab2025f049d0097c135c025f04a70097c1dfc025f077b0097c1db4025f076b0097c0c64025f047f0097c0ba4025f06ad0097c0dac025f02b70097c0ae4025f034f0097c161c025f0435034c404a6094e012983d8804a60e4a012983cb804a60f2a012983c9804a60efe012983bd804a60ef2012983b7804a601120129803f804a60116012982e1804a60a5201298339804a606d601298177804a60616012981fa804a6104e012981a7804a6098e0129821d804a608d20129820381012024f04b90093c04fc024f013d0093c1ab4024f05290093c11b4024f04190239404260ede01098009804260b9a01098022804260bae010982ef804260bce010983b8804260e4a010983d5804260f6201098065804260f2e01098419804260cf2010983378042609ce010983f78042610420109832b804260cca010980918042601de010983a4804260bda010982f8804260bee010982ff804260c0e01098307804260c2e0109830f804260c4a010983f5804260f26010983ca804260e2e01098325804260ca60109832180426041a01098319804260066010982538042609be010983c7804260ed6010983cd804260e9a010980328042602260109809080426004a010983e4804260d1e0109833e8042609ba010980af804260c5201098317804260c6a01098320804260c9e01098330804260cd60109833b804260d0601098344804260d2e0109834e804260d460109835380426100e010980b980426001a010983b3804260eca010983bf804260ef6010980848049e06da012780538049e069e012781a98049e0d52012782638049e094a012780f98049e053e012781538049e0556012780628049e03320188800bc004c002f07b1000bc1eac002f0725000bc12dc002f014b000bc0534002f014f000bc0544002f0143000bc04ac002f0127000bc04bc002f0129000bc17f4002f001700b0c032c02c3010900b0c029c02c3057900b0c161c01dd) (ReplayFast.packedGroup 3 0x10983f5804260c5e0109831a804260c8201098327804260cc201098335804260cee01098341804260d120109834b804260d3a01098351804260d4e01098403804260ede010982e6804260f2601098329804260c8601098106804260c660109801980426001a01098199804260c62010983f6804260c4e01098311804260ed2010983b3804260eca0109824d804260fb2010983ee804260212010d81dc804360786010d81cb80436074a010d81ce804360c3a010d835480436111a010d80278043603e6010d8086804460262011180888045e0232011781548045e00c2011780ac80a72021b038102a940426094e01098392804260f56010983d880426002601098065804260ede010982e680426008a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1098337804260e4a010983d8804260026010980658042610420109832b804260cca01098091804260cfa010983ca8042601de0109838b804260c960109826e8042602be0109831480426008a010982eb804260bbe010982f3804260ee2010983a4804260bda010982f8804260bee010982ff804260c0e01098307804260c2e0109830f804260c4a) (ReplayFast.packedGroup 1 0x1098273804260fde0109826f804260f1e010983b5804260f56010983cd804260f9201098347804260f2e01098419804260cf2))))
def a7 : List (Nat × Nat) := [(11,0x22c06d833818208502080f403a004), (132,0x1b60ce06082b410a06a02080f003a004), (138,0x42013b06082f015a0a0042813c09a041018007403400b), (148,0x10804281780b0056828010a04f025006801800b)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x10d82fb804360bfe010d8303804360c1e010d830b804360c3e010d8312804360fd6010d83c7804360dce010d8314804360c5e010d831a804360c82010d832780436100a010d83cb804360e7e010d833e8043609ce010d83f780436046a010d811c80436047a010d800f804360bfa010d81d280436014e010d834c804360ac6010d834f804361042010d8348804360cae010d8344804360cc2010d8341804360cee066a8084c126c0213076f0084c004c021305cd0084c0114021305d70084c00c4021304e70084c1fbc021304df0084c1e3c0213076b0084c1eac0213079b0084c1f5c021307d30084c1f74021307c90084c1d34021307b10084c1c94021304dd0084c177c021305e70084c1e5c021308330084c19e40213066f0084c1e54021307930084c1dc40213068f0084c032c021308210084c057c021301690084c195c021306290084c16d4021306650084c16dc021303330084c048c021305bd0084c18c40213067d0084c03bc021307ed0084c1c5c021307490084c1d94021307670084c189c0213064b0084c17b4021306210084c194c021305f10084c1864021306430084c17dc021306110084c17fc021306090084c182c021306070084c18040213060f0084c17e4021305fb0084c185c021305f30084c187c021305e90084c1894021305e10084c1fac021305d90084c18bc0213020d0084c174c021306350084c18cc021305c90084c1904021300330084c00340213064f0084c19840213066b0084c19dc021306830084c1a24021306970084c1a74021308030084c1a8c021306a70084c201c021301090086c14fc021b012f0086c0434024304ab0090c0f4c024303bd0090c0094024301310090c131c0243070d0090c1c24024302410090c08fc024305870090c1a64024304570090c0d9c024302fb0090c0484036f05c300dbc0284036f008900dbc072c036f002f00dbc01ac00c101318392804c60f56013183d8804c6019601318022804c60bae013182ef804c60bce013183b8804c60e92013182f6804c60be2013182fb804c60bfe013183c7804c609ce013183f7804c609ba0131826f804c602be01318314804c60f2e01318419804c60cf201318337804c610420131832b804c60cca01318199804c60c62013183f6804c60c4e01318310804c60c3201318308804c60c16013183b5804c602d2013182da804c60b6e013182de804c60ede013182e6804c60c1201318300804c60bf2013182f9804c60bd2013182f0804c60bb2013182e9804c60b92013183cd804c60e9a013183e4804c60fba013183e9804c60fae013182fd804c60f26013183ca804c60e2e01318325804c60ca601318321804c60c0e01318307804c60c2e0131830f804c60c4a013183f5804c6041a01318319804c60d1e01318091804c60cfa01318317804c60c6a01318320804c60c9e01318330804c60cd60131833b804c60d0601318344804c60d2e01318401804c60d3a01318351804c60d4e01318403804c6021a01318012804c6077a013181e9804c60956013183b2804c60ece0131829f804c6025e013180b9804c6001a013183b6804c6036e0131805a804c6022e01318152804c6039601308012c0074004b002500fbc170c03ef036503024072e09a601cb83928072e0f2e01cb83c98072e0ee201cb83b68072e093201cb80278072e009201cb80328072e0a5201cb82348072e071e01cb81a58072e06ce01cb81aa8072e112601cb818c8072e0f82047080dbc0ef4036f04ab00dbc139c036f07ef00dbc137c036f078f00dbc1dac036f07ab00dbc1e6c036f07c900dbc1a3c036f079700dbc20cc036f067900dbc19bc036f072500dbc1ec4036f00cb00dbc2084036f065700dbc1994036f012300dbc19f4036f079500dbc1c5c036f064b00dbc1374036f015f00dbc18a4036f004500dbc175c036f05df00dbc179c036f077100dbc1d24036f05ed00dbc17c4036f05f700dbc17fc036f060700dbc183c036f061700dbc187c036f062500dbc1fac036f062f00dbc18d4036f064100dbc193c036f066100dbc19ac036f067700dbc1a0c036f068900dbc1a5c036f069d00dbc1a8c036f06a700dbc201c036f079300dbc194c036f064300dbc0834036f063300dbc0034036f016900dbc16d4036f05b700dbc16f4036f076f00dbc1734036f033300dbc18c4036f07ed00dbc189c036f062100dbc1864036f061100dbc1824036f060100dbc17e4036f05f300dbc17a4036f05e100dbc1764036f05d300dbc1724036f060b00dbc1d9c036f076500dbc1f5c036f07dd00dbc1d34036f076d00dbc1294036f06db00dbc0284036f00a500dbc1814036f006500dbc0d9c036f035700dbc0d94036f057f00dbc0bac036f05c300dbc06e4036f030b00dbc0224036f038f00dbc00bc036f046900dbc0a840261010d8392804360eca010d83b3804360a7e010d8097804360416010d806e80436035a010d80b080436021a01b78050806de014a01b78093806de0c0a01b781d58019202c3024100b0c08fc02c3011100b0c161c02c30487034c404360a7e010d80b980436001a010d83b3804360eca010d8392804360eda010d805a80436022e010d81528043602c2010d8086804c2035b077b00d6c1de4035b049300d6c0074035b02f702e140586009e016180248058600ca016181d6814a2021b000d0086c14fc021b00b50086c02f4021b01730086c1c94021b07710086c1db4021b010d00b0c045c02c3049900b0c013c02c3004900b0c019402c3052900b0c11a402c3038f00b0c0d2c02c304a900b0c0d6402c302df00b0c170c02c301bb00b0c0224105501318354804c603e602988097c05cc025f000d0097c1db4025f03b90097c0f24025f03c50097c082c025f00dd0097c0434025f01110097c049c025f00b50097c045c025f02a50097c013c025f00650097c0e6c025f06a90097c07cc0531012782528049e0142012781af81812022f0003008bc02ec01690111826380446047e0111822a81a62021b04930086c009410f9) (ReplayFast.packedGroup 4 0x13182ff804c60c0e01318307804c60c2e0131830f804c60c4a013183f5804c60f1e01318373804c60c5201318317804c60c6a01318320804c60c9e013183d5804c609ce013183f7804c610420131832b804c60cc201318335804c60cee01318341804c60d1201318348804c60d3601318352804c60d4e01318355804c6101201318419804c60cf201318337804c60cca01318199804c60c62013183f6804c60c4e01318310804c60c3201318308804c60c1201318300804c60bf601318305804c6100a0131834f804c60c4601318253804c6001a013180bc804c609be013183b5804c60f36013183ec804c60fae013183e9804c60fba013183e4804c60efe013183bd804c6014e0131834c804c60486013180dc804c6019a013181a9804c60416013180d6804c6094a01318072804c6025e013181a1804c60c3a01318027804c60252013180d4804c6044e01318131804c6034a01318112804c604ba01318260804c609a201318157804c609ae0131823e81ab2025f04a50097c1dc4025f076d0097c1814025f03470097c11a4025f01210097c04fc025f02b90097c0314025f026f012e404860d5a012181d7804860902047a8066c090c019b04ab0066c0dac019b03610066c0094019b05c30066c1814019b00890066c02b4019b002f0066c0334024302650090c031402430149012e404360f2a010d8376804360c96010d8022804360bae010d82ef804360bce010d83b8804360e8e010d82f6804360be2))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x1318350804c60f2e0131839f804c60cfa013183ca804c60dda01318325804c6008a013182eb804c60bbe013182f3804c60ee2013183a3804c60bda013182f8804c60bee) (ReplayFast.packedGroup 0 0x13183d8804c60e8a))))
def a8 : List (Nat × Nat) := [(18,0x8b84200c1058813c01e00b), (102,0x8b84200f006082c415a07103601ac0a004f020807401800b), (132,0xdb067030410a06a02080f003a004), (134,0x273116035819c0c104281b40d604d), (136,0x13804001dc0e805801b409a02d), (139,0x5602280d804a01e00c005a02a00d003801800b), (144,0x13f03f41f40f6077030417607e), (147,0x11703b817c0b005300b405600b), (151,0x9f845c0fd07b03c01dc0ea06d830415c0ab04281c40dc06c028010406000e), (152,0x10803f41b60ce06082f015a0a004281b00d604f026810403a00b), (176,0x4e00ee074030416008503981b409a02d), (214,0x8401600a0042813c01e00b)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5670071c063401c701f300c4401ce0f62007383a2801ce0d42007383cb801ce0e7e0073833e801ce0f2a00738376801ce0c9600738022801ce0bae007382ef801ce0bce007383b8801ce0e8e007382f6801ce0be2007382fb801ce0bfe00738303801ce0c1e0073830b801ce0c3e00738312801ce0fd6007383c7801ce0dce00738314801ce0c5e0073831a801ce0c7e00738322801ce0ca60073832f801ce0cd60073833b801ce0d0600738344801ce0d220073834d801ce0d4a00738353801ce0d5600738404801ce07da00738324801ce07d2007383f6801ce0c4e00738310801ce0c3200738308801ce0c1200738300801ce0bf600738402801ce0d3e00738273801ce0fde0073826e801ce0f5600738419801ce0cf200738337801ce0cca0073832b801ce0e5e0073839a801ce0e6200738311801ce094e007383c9801ce0eda0073826f801ce0ed6007383cd801ce0f92007380bc801ce0f4200738006801ce0fae007383e9801ce0fba007383bf801ce0ef6007383bc801ce04160073808a801ce069e007381a9801ce094a00738071801ce003e00738053801ce0d3200738072801ce027e0073824a801ce05de0073817b801ce0976007381fd801ce0926007380a0801ce00060073803b801ce03160073816f801ce0a4a0073803f801ca0317004500c5c175c031705df00c5c179c0317077100c5c1d1c031705ed00c5c17c4031705f700c5c17fc031703ed00c5c18fc0317064900c5c0fa4031707ed00c5c189c0317062100c5c18640317061100c5c182c031704e700c5c1fbc031704df00c5c1e3c0317076b00c5c1eac0317079b00c5c1f64031707d700c5c1f240317054100c5c0914025d01418203805060f6201418392805060f2a014183b7805060932014180278050600920141830e805060a4a0141823480506104e0404809fc0034027f0793009fc1e3c027f04f1009fc0224027f01c9009fc0fdc027f013f00a0c157c028301ef00a0c0b140283020500a0c08540311013f8044804fe0986013f8203804fe0912013f8210804fe0826013f8208804fe0a4a013f82b4804fe0092013f80a0804fe0032013f8036804fe00f2082a8071c003401c7049b0071c1e5c01c707930071c134c01c701f30071c10ec01c701290071c062401c7018d0071c063c01c702150071c04c401c7048d0071c224401c703f50071c13c401c700890071c038c027f082b009fc1b6400c1013182af804c6058201318045808220253077b0094c1de4025304bb0094c22440253048d0094c157c025301c70094c0bbc09e1011580068045602f2011583c9804560ef6011583bc804560792011581cb80456074a011582aa804560ace0115814480456009e011580f980456022a012980c4804a6097601298448804a60d32012980e4804a605de04f0808ac126c022b018f008ac0aac022b0061008ac0564053500cd83ca803360dda00cd832580336008a00cd82eb803360bbe00cd82f3803360ee200cd83a3803360bda00cd82f8803360bee00cd82ff803360c0e00cd8307803360c2e00cd830f803360c4a00cd83f5803360f1e00cd8373803360c5200cd8317803360c6a00cd8320803360c9e00cd83b5803360d6200cd82da803360b6e00cd82de80336001a00cd80bc803360f6200cd83a2803360d4200cd8402803360f2e00cd839f803360cfa00cd83d58033609ce00cd83f780336106600cd833c803360cde00cd83c9803360eda00cd8410803360cae00cd8332803360cc200cd8199803360cd600cd8318803360cee00cd83f6803360d0600cd8313803360d1200cd8310803360c4600cd8348803360c3200cd834d803360d3e00cd8308803360d4a00cd8304803360c1600cd8353803360c0200cd8403803360bf200cd82f9803360bd200cd82f0803360bb200cd82e9803360b9200cd806680456035a011580db80456022a012981cb804a6074a0129830e804a60d5201298057804a6009e012980f9804a60006012980c580622022b07b1008ac1d14022b06a1008ac2014022b0797008ac1cfc022b067d008ac1e54022b06ed008ac192c022b0045008ac175c022b05df008ac179c022b0771008ac1d1c022b05ed008ac17c4022b05f7008ac17fc022b0607008ac183c022b0617008ac187c022b0625008ac1fac022b078f008ac1b9c022b0629008ac18bc022b0635008ac1904022b064f008ac1eac022b04e7008ac1fbc022b0821008ac195c022b0661008ac19ac022b0677008ac1a0c022b0689008ac1a44022b069f008ac20cc022b0679008ac19bc022b0665008ac0ccc022b0631008ac1fb4022b0627008ac1884022b0619008ac1844022b060b008ac0334022b0609008ac1804022b05f9008ac17cc022b05eb008ac1a6c022b06a5008ac1a9c022b06ab008ac2024022b05fb008ac201c022b0623008ac137c022b076b008ac1e6c022b07d9008ac1f5c022b07d3008ac1f74022b07c9008ac04c4022b0115035440336001a00cd81b58033606da00cd82e1803360d3200cd80dd80332022b01f3008ac129c022b000d008ac05e4022b0793008ac1dfc022b077b008ac0d4c022b020b008ac06dc022b0189008ac062c022b01150094c04a4027f00d7009fc013c027f0605009fc0d0c0c3901158006804560f26011580bc8045603e6011580db8045603120115811880456036a011580c9804560ef601158253804560efe011581a980456094a011580d680456022a013f8089804fe0c0a013f8128804fe0352013f8024804fe0bca013f81d6804fe018a013f80d2804fe044a013f809f8072e098201cb82688072e08e606ac80dbc1dec036f077900dbc12ec036f01bb00dbc0bbc0b8501a983bd806a6094e01a983bf806a606a601a98252806a6035a01a9824d806a60eda01a98094806a6011e01a98034806a6028e0060808ac1dec022b04a7008ac1dfc022b0353008ac1294022b01f3008ac0034022b0179008ac126c022b061d008ac0a24022b004f008ac04a4022b011500d4c01a40353010f00d4c051c00c1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0xcd82fb803360bfe00cd8303803360c1e00cd830b803360c3e00cd8312803360fd600cd83c7803360dce00cd8314803360c5e00cd831a803360c7e00cd8322803360ca600cd832f803360cd600cd833b803360d0600cd83448033609ce00cd83f78033609ba00cd83d580336106600cd833c803360cde00cd8332803360cae00cd8397803360e6200cd81f6803360c9200cd81f4803360fda00cd8313803360c4600cd826f803360ed600cd83cd803360fb200cd83eb803360f9200cd83d88033609a600cd80f980336057e00cd809880336053600cd826880336101e00cd8144803360ad200cd830e80336075e00cd8208811ca00e700450039c175c00e705df0039c179c00e707710039c1d1c00e705ed0039c17c400e705f70039c17fc00e706070039c183c00e706170039c187c00e706250039c1fac00e7078f0039c1b9c00e706290039c18bc00e706350039c1e5400e706ed0039c192c00e7000d0039c05e400e707b10039c1d1400e706a10039c201400e707970039c1cfc00e7067d0039c1eac00e704e70039c1fbc00e704dd0039c20cc00e706790039c19bc00e707930039c033400e7063f0039c191400e706530039c197c00e706650039c19ac00e706570039c19dc00e707310039c1cd400e7072f0039c1a0c00e706890039c1a4400e7069f0039c01cc01c704ab0071c0dac01c7036d0071c0d8401c704f10071c1a6401c705410071c022401c701c90071c04fc01c7001b0071c00bc01c7) (ReplayFast.packedGroup 1 0xcd83cb803360e7e00cd833e803360f2a00cd8376803360c9600cd8022803360bae00cd82ef803360bce00cd83b8803360e8e00cd82f6803360be2))))
def a9 : List (Nat × Nat) := [(57,0x4260db067030415a0a004281b00d604d02080f003a00b), (102,0x5f02c00db067030410a07d03881b00d604e026810407801d), (148,0x3c41dc0e806703041600a0042814409c04d), (152,0x5801c00ce04281f40bc05c02c013808201d), (159,0x7e83c01b60ce060828012008503881b00bc0580270134094041018007402c00b), (160,0x8e81fa0e106d8338194085027007403600b), (219,0x8401600a0042814409e04d)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xcd8031803360d5200cd815180336058202968012c0094035900af8056802be094e00af80bf802be09ce00af83f7802be09be00af83c7802be0ed600af83d5802be0f3600af83e9802be0fba00af83b6802be00be00af8027802be019a00af830e802be095600af81cb802be022600af8105802be01ae0604802fc126c00bf005f0057c01a4000500ad8253802b6015e00ad80568033e0c3a00cf83028033e072e01128066c129c019b049b0066c139c019b07ef0066c1374019b04990066c013c019b00490066c1b74019b061d0066c1794019b03970066c044c019b03ad0066c1814019b02510066c01cc019b06730066c022c019b005d0066c033c019b020f0066c0314019b01490066c0824019b01970101401ce094e00738273801ce0fde0073826f801ce0f1e007383b5801ce0f56007383cd801ce0fb2007383eb801ce0f92007383d8801ce0f2e007383ca801ce0f26007383bf801ce0ef6007383bc801ce0ede007383b6801ce104e0073818c801ce05d20073824a801ce06d6007381a7801ce05de007381a9801ce0976007381fa801ce0d3200738097810ea0033072d000cc1ca40033049b000cc1e540033076f000cc17f4003300a9000cc002c0033001b000cc02d4003300bf000cc034c0033005d000cc017c00330147000cc02240033007f000cc022c00330499000cc013c003306d9000cc13cc003305e5000cc15ac0033061d000cc209c003303ad000cc0c64003302df000cc181400330251045640036008a000d82eb800360bbe000d82f3800360ee2000d800b800360212000d83a3800360bda000d82f8800360bee000d82ff800360c0e000d8307800360c2e000d830f800360c4a000d83f5800360f62000d83a2800360d42000d8402800360f2e000d839f800360cfa000d83b7800360026000d82e6800360062000d8273800360fde000d826f800360f1e000d83b5800360f56000d83cd800360fa6000d83ee800360f92000d8419800360cf2000d8337800360f2a000d83c9800360eda000d8373800360dda000d80198003602f2000d8006800660c5200198325800660d62001983d0800660c5e001982da800660c6a001982db800660c82001982de800660c9e001980868006600e6001982fe8006601520019800c80336104200cd832b803360cca00cd833080336066600cd8335803360c6200cd833b803360cf600cd83f6803360d0600cd8313803360d1200cd8310803360c4600cd8348803360c3200cd834f803360c2200cd8304803360c1600cd8300803360bf200cd82fd803360be600cd800d803360bd200cd82f580336016a00cd82f080336032200cd82ec803360ba600cd82e480336019a00e580c480396097e00e580f98039603de00e5800f803960ce600e5807280456022e01158012806b201cb07b10072c1c9401cb07950072c1dbc01cb04990072c013c01cb00490072c187401cb05e50072c11a401cb0827020240336037600cd80dc80336036e00cd82e18033606e20698800cc02a400330045000cc175c003305df000cc179c00330771000cc1d1c003305ed000cc17c4003305f7000cc17fc00330607000cc183c00330617000cc187c00330625000cc1fac0033078f000cc1b9c00330629000cc18bc00330635000cc1e4c0033076d000cc139c003307ef000cc137c0033076b000cc1eac0033079b000cc1f2400330179000cc1e8400330795000cc1bb40033064b000cc0034003307b1000cc1d14003306a1000cc1e5c0033073f000cc19f4003307d7000cc1f4c003307dd000cc1374003303ed000cc20cc00330679000cc19bc0033063f000cc192400330645000cc0fa400330653000cc1fb40033065f000cc199400330627000cc19ac00330657000cc188400330623000cc19dc00330731000cc1cbc00330619000cc1a0c00330611000cc1a2400330609000cc182c00330691000cc18040033069b000cc17ec003306a5000cc1a9c003306ab000cc2024003300cd000cc132c003300190072c006c01cb00b50072c045c01cb01910072c084c01cb00e5008ac159c022b0439008ac07cc022b0189008ac04c4022b04bb008ac123408ad00e58027803960c3a00e58273803960fde00e5826f803960f1e00e583b5803960f5600e583cd803960fb200e583eb80396028200e582af8039608d200e5809080396011600e580f78039605760208800dc12ac003700dd01054006609ce001983f78006609be001982498006601c6001982788006600360019800c803960a8200e5843880396076a05248071c1dec01c707790071c125401c70371017b403360f6200cd83a2803360d4200cd8402803360f2e00cd839f803360cfa00cd83ca803360dda00cd832580336008a00cd82eb803360bbe00cd82f3803360ee200cd83a3803360bda00cd82f8803360bee00cd82ff803360c0e00cd8307803360c2e00cd830f803360c4a00cd83f5803360f1e00cd8373803360c5200cd8317803360c6a00cd831f803360c8a00cd8329803360cbe00cd8335803360cee00cd8341803360d1200cd8348803360d3e00cd8273803360fde00cd826e803360f5600cd8419803360cf200cd8337803360cca00cd832b803360e5e00cd839a803360e6200cd81f6803360c9200cd81f4803360fda00cd8313803360c4600cd8054803360f2600cd83b68033609be00cd83b5803360f3600cd83e48033602f200cd83d080336001a00cd83bd803360ef200cd834c80336112600cd807080336016a00cd80c880336042600cd811580336054a00cd80668038e003e00e3809f8038e092a00e3807180396031200e5825f8039603de00e582af80396091200e580a080396022e00e582498039605ee00e581e28039606ca00e58238803960a8200e5826880396048a02248071c125401c707930071c1db401c704e70071c1fbc01c704df0071c1e3c01c7076b0071c1eac01c7079b0071c1f2401c707a10071c003401c7077b0071c1de401c704bb0071c071401c702f50071c157c01c704930071c0504022d) (ReplayFast.packedGroup 3 0x738002801ce09e6007381b5801ce05de0073817b801ce0416007380398022e0c3a008b80458033605be00cd829380336061e00cd803f80336026a00cd80318033600fa00cd808c8033600e200cd808780336098200cd80fc8033609a200cd814480336080a00cd82b580336080e001e8045c129c0117077f0045c1dec011707710045c1db4011706050045c0d1c011702510045c035c011701330045c0d4c011700c50045c0e940117011f0045c1aa4011702890087401ce097600738253801ce0936007383c9801ce0f1e007383b6801ce0ed6007381cb801ce022600738302801ce05ce00738128801ce01ae0073824e801ce075a00738185801ce00e6008b83398022e07f6008b804580336014e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1982eb800660bbe001982f3800660ee2001983a3800660bda001982f8800660bee001982ff800660c0e00198307800660c2e0019830f800660c4a001983f5800660f62001983a2800660d42001983cb800660e7e0019833e800660936001983e9800660fba00198392800660ef6001983bc800660ede0019800c801ce015a00738057801ce0da6) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x1983b68006609ce001983f78006609be001983c7800660ed6001983d5800660f36001983e48006602fe001983d0800660e5a00198395800660e520019839380066008a) (ReplayFast.packedGroup 0 0x660f26))))))
def a10 : List (Nat × Nat) := [(6,0x22c06d8338182085026810403a004), (12,0x9f84f827013008e845c22c11408781b60ce060828010a06c035815409e04101e007401c00b), (13,0x8a01d00a6042810406202d), (18,0x11708401820a0042813c01e00b), (47,0x2280b804a01e00a803a01a00a003801800b), (86,0x11d08b81820ad04281ac05600b), (113,0x1e20c1050024411c085)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8050024c1e5c009305610024c19f4009307d70024c1374009308330024c19e40093066f0024c1df40093077b0024c197c009306650024c19ac009306570024c19dc0093016b0024c1a0c009306890024c20e4009301270024c1a44009300b70024c1a6c0093069f0024c0474009301910024c0a94009306a50024c1a9c009306ab0024c003c009301790024c2024009300490027c12fc009f01ed0027c0c54009f055f0027c1264009f07c50027c1f1c009f08290027c04dc021d004982b3801260f26004980c48012605360049809480126057e06988019c1eac006700190019c1fb4006706270019c1884006706190019c1844006706090019c1804006705f90019c1dbc006700130019c1734006704e70019c1fbc006704df0019c1374006707970019c20cc006706790019c19bc006707710019c2084006701690019c195c006706650019c048c006700330024c20e4009305c70024c174c009305d90024c1784009305e90024c17cc009305ed0024c1d1c009307490077400ce006600498321801260ed600498273801260fde0049826e8012609be004980b4801260b6a004982db801260b7a004983d5801260f2e00498419801260cf2004983378012610420049832b801260cca00498091801260032004983f6801260c4e00498310801260c3200498308801260c1200498300801260bf20049800b80126103e0049826d801260ede00498009801260b9a00498022801260bae00498018801260f1e004983cd801260fae004983e9801260fba004982ef801260bce004983c9801260efa004983bd801260ee2004983b6801260d72004982f6801260be2004982f9801260bee004982fd801260bd2004982ff801260c06004982f0801260bc600498303801260c1600498006801260bb200498307801260c26004982ee801260612004982e9801260c2e0049825b801260772004981d180126078a004981cf80126074e004982e4801260c3e004982fe801260416004980d6801260c1a0049831280126003600498093801260122004983f580126041a004983198012602e6004980db80126001e0049805c801260176004980c88012600060049824c80126062a0049825f8012603120049811e801260482004982c3803ba006707970019c1eac006708330019c19e40067066f0019c139c006707ef0019c2084006706570019c1994006701230019c19f4006704dd0019c137c006701690019c0064006707ed0019c189c006706210019c1864006706110019c1824006706010019c17e4006700170019c207c006704db0019c1dbc006700130019c1734006700450019c175c006700310019c1e3c0067076b0019c1e6c006707d30019c1f74006707b10019c177c006705e70019c1e54006707710019c1934006706530019c19840067064b0019c19ac006707170019c1ca40067072b0019c14bc006706770019c1a84006700ef0019c17b4006706830019c17c4006705f30019c1a24006705f70019c17ec006705e90019c1a44006705ff0019c180c006705e10019c178c0067069b0019c181c0067000d0019c1764006706a50019c183c006705dd0019c0c24006705d30019c1a9c006706170019c12dc006703a30019c0f14006703990019c0e7c006703a70019c171c006708070019c188c006705fd0019c082c0067061d0019c1534006706a90019c20e4006700a90019c006c006700910019c08ec006702890019c02dc006702a5014c4006609ce001983f78006607da001983cb8006610660019833c800660cde001983c7800660c5a001981f4800660c6a001983248006604ea0019831f800660c5200198410800660c620019832b800660cca0332800bc1dbc002f0013000bc1734002f04e7000bc1fbc002f04df000bc1e3c002f076b000bc1eac002f079b000bc1d34002f07b1000bc1c94002f0045000bc175c002f05df000bc179c002f03ed000bc1e4c002f04e1000bc138c002f0017000cc0364003305f7000cc17fc00330607000cc183c00330617000cc187c00330625000cc1fac00330033000cc18cc0033020d000cc060400330649031f4005e09c6001782708005e0306001780c28032a001b076f0006c004c001b05cd0006c0114001b05d70006c00c4001b04e70006c1fbc001b04df0006c1e3c001b076b0006c1eac001b079b0006c1f5c001b07d30006c1f24001b07b10006c1374001b05df0006c179c001b03ed0006c191c001b07970006c20cc001b06790006c19bc001b07950006c1e4c001b07710006c1db4001b00170006c0424001b073f0006c1d14001b07470006c19f4001b06a10006c17b4001b08050006c17c4001b05f70006c17fc001b06070006c183c001b06170006c187c001b06250006c1fac001b062b0006c003400330633000cc18dc0033063d000cc083400330275000cc190c00330649000cc18a40033064d000cc18fc00330631000cc208400330169000cc1fb400330657000cc16d400330627000cc199400330661000cc16dc00330621000cc188c00330653000cc19ac003305bd000cc18640033064b000cc19dc0033067b000cc184400330729000cc1cb400330683000cc18240033060b000cc1a2400330601000cc1a44003305f9000cc17ec0033069b000cc1a7c003305f3000cc1a94003305e9000cc17ac003306a7000cc1784003306ab000cc201c003305d9000cc2024003305d3000cc171c003305c9000cc20e40033017f000cc0094003300190024c131c0093075f0024c0174009305fd0024c002c009302370024c08ec0093005f0024c15b40093001f0024c12640093004f0024c012400d704870035c187400d705e50035c115400d7039b0035c11a400d703ad0035c0d9c00d7034b01c7401760e5a005d8394801760936005d8039801760956005d81b58017606da005d8279801760d32005d8002801760112005d80e18017600ba006b8035800ba00e704a70039c131c00e7077f0039c1dec00e7034f0039c0f2400e703a50039c1aa400e702330039c11540ad9) (ReplayFast.packedGroup 3 0x6170006c187c001b06250006c1fac001b020d0006c18cc001b00170006c207c001b04db0006c0064001b07ed0006c189c001b06210006c1864001b06110006c1824001b06030006c0034002706010009c17e4002705f30009c17a4002705e30009c1774002700310009c0c24002703990009c1554002707250009c1ec4002700130024c032c009303a70024c159c009302890024c0e8c009305fd0024c08ec009304e70024c1fbc009304df0024c1e3c0093076b0024c1e6c009307dd0024c1f4c009305fb0024c0f140093020b0024c0e7c0093054b0024c02440093001b0024c1dbc009305cd0024c1784009305d90024c174c009305c70024c0ee4009304b70024c182c009305650024c1a840093))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xd8307800360c2e000d830f800360c4a000d83f580036041a000d831980036001a001383738004e0ca6001383148004e0c8a0013831a818ba001b07930006c1eac001b03ed0006c00cc001b063f0006c1924001b00450006c175c001b05df0006c179c001b07710006c14b4001b05ed0006c17c4001b05f70006c17fc001b06070006c183c001b) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xd81f6800360f2a000d83c9800360f1e000d83b8800360066000d8296800360aba000d831f800360bda000d8325800360c92000d82f8800360bee000d82ff800360c0e) (ReplayFast.packedGroup 0 0xd800b80036103e000d826c800360f56000d8022800360bae000d82ef800360bce))))))
def a11 : List (Nat × Nat) := [(6,0x6d833810a004), (12,0x339835819c085)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x76d0034c018400d30069005fc02fc019702a30065c000c019700330065c1294019703a10065c014c019705fd0065c10c406a100b183be802c60ef200b181808145a00e704a70039c009400e707930039c1db400e7017d0039c1e8c00e707570039c1d4c00e707510039c1d3c00e7077d0039c1dec00e707790039c148c00e700730058c0e9c0163040d0058c0c5c016305730058c1264016301f50058c02bc0163042f0058c02c4019706d50065c001c019705c30065c0bbc019702f70065c112c019700b90065c10b4019704d10065c119c019704630065c0764019705590065c15ec019701df0065c04dc021d00b9824c802e60ede00b983b6802e6017200cb81a28032e05be030c805cc1dc40173076d005cc1dac0173034d005cc0c1c05cd00b18217802c60eda00b18029802c6017600b1805c802c6000600b18220802c6014206048029c129c00a707570029c1d4c00a700b10029c02cc00a700530065c02940ab100b983a7802e6017600b980ee802e6000600b980ec802e6094a00b98268810b2015f06990057c0384015f01bf0057c0b14015f005d0057c09b404b1008b826d8022e09b2008b83be8022e0ef6008b825f8022e011600af82bc802be03d600af80f2802be0a4600af8188802be0ce600af81e48108a011704bf0045c01cc011701e70045c19cc011704890211401ce0efa007383bd801ce0a46007381d380c4200b704db002dc009400b70793002dc1db400b7017d002dc1e8c00b70757002dc1d4c00b70751002dc136400b704e7002dc1fbc00b704dd002dc1e3c00b7077d002dc1dec00b70779002dc012400b7004f002dc129c00b70073002dc156400b7005b0045c02940117008b0057c01ac015f06990057c0384015f005d0057c045c015f01dd0057c09b4015f000b0057c001c015f00890057c148c015f05c30057c068c015f01990057c0924015f03a70057c0bbc015f01d90057c15ec015f03110057c0fec015f041b0057c134408f9008b802d8022e02fa008b83ab8022e0ea6008b83a88022e0992008b8045802be0d3200af8070802be00ba00af813680222011707df0045c1324011704870045c10f40117086d0045c15ec011704bb0045c07ec0117028d0045c0694011701e100ec401ce02fa007383ab801ce0ea6007383a8801ce09b60073826c801ce00a60073802e801ce036200738136801ce00e6008b82648022e0fbe008b80448022e090e008b821e8022e10da008b82bd8022e0976008b80fd80692011306990044c09840113025f0044c135c011302c50044c12ec0113086f0339401ce08ce0073826d801ce09b200738090801ce00d60073834c801ce04920073815c8098200d704cb0035c121c00d7042f022a40176094e005d8058801760daa00b68029c119c00a7074f0029c038400a700d50029c15dc00a706050029c10bc00a704410029c0d140859004f83bf8013e0ef6004f841b8013e074a05fc8024c0114009307710024c1d04009305ed0024c17cc009305e90024c1784009305db0024c136c009304d90024c175c0093077f0024c1df40093077b0024c1de4009300330024c0a8c009302a50024c0aa4009302ad0024c0124009f08370027c17f4009f03c30027c0e5c009f039d0027c0e8c009f03050027c1564009f054f0027c0e54009f05d50027c014c009f00870027c00d400c5004982bc8012602fa00498022801260bae004982ef801260ee2004983a0801260bda004982f9801260bd6004983ab801260ea60049826d8012609b20049825380126009e0049802480176072a005d8028801760016005d80308017602ae00b08027c129c009f07570027c1d4c009f04db0027c1364009f05590027c0a2c009f00a50027c016c009f010f0027c0514016d0049824d801260af2004983ca801260f26004983be801260ef6004981cc80126062e004981888012609320049818380126081e004982f28012603fa004980ec8012609a200498142801260af6004981d780126090a04788019c15e4006707550019c1d4c006702990019c0a5c006704d10019c0a140067028b0019c135c0067057b0019c1874006703af023c400c6008a003182eb800c60bbe003182f3800c60ee2003182f8800c601b20031835c817b2002f078f000bc1374002f04df000bc057c002f0629000bc0114002f05d7000bc177c002f05e7000bc1e5c002f0795000bc1dc4002f076f000bc1bcc002f0715000bc1c5c002f056f000bc14bc002f067d000bc199c002f06a1000bc1edc002f05ed000bc2014002f0851000bc17c4002f069d000bc17dc002f0695000bc17fc002f068d000bc181c002f0683000bc183c002f0677000bc185c002f066d000bc187c002f065b000bc1894002f064d000bc1fac002f0643000bc18ec0c5d001380068004e09ce001383f78004e09be0013826e8004e008a001382eb8004e0bbe001382f38004e0f2e001384198004e0cf2001383ca8004e0f26001383c78004e0eda001382708004e09c6001383d28004e0e9e001380098005e103a001784128005e02be001780b48005e0306001780ba8005e0cce001783148005e01b2001783198005e0ce2001782fb8005e0cbe001782ff8005e0c0e001783078005e0c2e0017830f8005e0c4a001783f58005e0c5e0017831d8005e0c86001783298005e0c96001783798005e0e2e0017838c8005e0a5e001783a58005e042e07fe8009c0034002707930009c1db4002704e30009c1e940027074f0009c1384002704e70009c1fbc002704df0009c1374002700450009c175c002705df0009c179c002703ed0009c1e5c002708330009c19e4002707950009c1e3c002707710009c13fc0027052d0009c1574002705650009c18fc002705610009c17b40027064b0009c1924002707fb0009c17c40027074b0009c17dc002701630009c17fc002706290009c181c0027060f0009c185c0027061f0009c1894002707eb0009c18bc002706350009c18ec002706450009c18cc002706530009c05dc0027065f0009c19c40ccd) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x5b802e8016e097e005b805e8016e084a005b825d800ba00a307570028c1d4c00a307510028c136c00a304d90028c001c00a300490028c170c00a304ab0028c0dc400a303650028c017400a306990028c181400a3026d0028c09340111004980be801260f26004983b6801260f460049826d80126004a00498045801260162004980028012609b2004980248014600e6005a8002c1d5c000b07550002c1364000b049b0002c0144000b00870002c001400c7054f0031c041c00c700350031c018c00d300f300754001609b6000583bf800160ef60005803480016001600058002802fe0bfa00bf82e1802fe073a00bf81b5820da00d300510034c126c00d304db0034c136400d3077f0034c1dec00d3) (ReplayFast.packedGroup 2 0x5b826d8016e09b2005b81e88016e0ef6005b83bf8016e078e005b841b8016e07aa005b824f8016e02fa005b80228016e0ee2005b83a08016e0bda005b82f98016e0bd2005b82f08016e0bb6005b83ab8016e0ea6005b82eb8016e0ce6005b81978016e0652005b81968016e09ee005b81ca8016e0baa005b800e8016e000e005b806f8016e000a))))
def a12 : List (Nat × Nat) := [(2,0x8e845c22c10807041ec0eb06f032810a06502e016c09403c00e806401c00b), (9,0xe5833810a004), (11,0x49a1c706d02140aa04f), (24,0x173810a004), (25,0x8e82f80fc07b037818208503281700b603c), (36,0x5d013f09c04c023a11708b04201c107b03ac1bc0da06c03381600a004b02140ca05b02780f005a00b), (39,0x8b01fa0eb06082c010a02c), (40,0x5d013f09c04c023a11708b04201c107b03ac1bc0da06c033814009604281940b604f01e00b401a00b), (41,0x11704b01fa0eb06502140ca04101e00b401800b), (45,0x2e8098047422e11608403820f607583781b00ca05082140ca06002d813c07800b), (46,0x4b00d803c01800b404800b), (53,0x3f41e20ee07583a01820b0), (68,0x13809802e00f006f036014006e03601a0082030), (69,0x2600e083781b00a004281940ba05b), (87,0x9c01e006c034018409e04101e00b404800b), (88,0x1b00a004b02140ca018), (92,0x75836819c0ac0558274136091047821405400e)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xaf8048802be016e00af8263802be046e00af82d4802be003a00af822181142012307890048c1e0c012304a10048c0244015f037902cc4026e0b36009b83c48026e0f0a009b802d8026e0fb6088e8020c166c008304db0020c1364008307890020c1e14008303bd0020c0f2c0083005b0020c1f6c111d00298258800a60052004180208026e0186009b807e803d2012707a90049c1ff4012706590049c1a040127080d0049c19d4012706690409402360f6a008d83d4802360f12008d83c18023606f2008d81ba8023606f607f28044c1e24011307850044c0df40b350087806e8021e0216008783d48021e0ffa0087832c8021e0d22008783448021e0d060087833b8021e0f5e0087809c8021e0126008780438022610260089832b802260cda008983348022604fe0089832d802260cea00898327802260d0200898320802260d0e0089831a802260d2600898317802260d1e008983148022604a2008980518022603a60089806380226050602808043c1ea4010f07fd0043c1ecc010f065d0043c2034010f066d0043c1a1c010f06670043c1a4c010f068f0043c05ec010f02510043c028c010f02870043c0894010f022d0063401a60b5200698039801a60886006982d3801a60f52006983b7801a6003a0069826b801a608a2006980348113a00e707770039c164400e705ed0039c1dcc00e7076f0039c143400e705b10039c16cc00e708170039c175c00e705df0039c179c00e705f10039c17dc00e705ff0039c181c00e7060f0039c185c00e7061f0039c189400e707eb0039c169c00e705a50039c19f400e707b50039c16ac00e706a10039c1ab400e708090039c1aac00e706a70039c1a9400e7069b0039c1a4400e706890039c1a0c00e706770039c19ac00e707a90039c168400e7064b0039c1ebc00e704e70039c167c00e707ef0039c137400e704df0039c208400e708250039c057c00e706570039c198400e7080d0039c193c00e7068b0039c190400e706850039c18d400e703dd0039c18bc0c51006982d3801a60f52006983b7801a6084e00698214801a60b5a006983cc801a6057a00698219816ba00c707b50031c1ecc00c707a90031c1ddc00c7076f0031c1f8400c707cf0031c1fd400c704290031c10cc0f31005b83c48016e0f0a005b81c18166a00a307890028c1e0c00a305990028c116406ed004982548012605ca08448019c1254006707cd0019c1f240067035d0019c128c006702f10019c1e0400670339019b4007607e2001d81f781e62002f0045000bc175c002f01e9000bc078c002f0395000bc0ca40ce5000580dd8001601be0005841580016031a01888000c1e3c000304e70000c1fbc000304dd0000c137c0003015f0000c18a4000300310000c17dc000305ff0000c181c0003060f0000c185c0003061f0000c1894000307eb0000c18bc0003076b0000c05a4000305b50000c16dc000305bd0000c2084000300130000c207c000304db0000c13640003000d0000c0114000305d70000c177c000303ed0000c191c000307970000c20cc000306790000c19bc000307950000c1e4c0003077f0000c1dec000307710000c1dbc0003076d0000c18f4000306310000c1fb4000306270000c1884000306190000c1844000306090000c1804000305f90000c005c0003064b0000c180c0003060b0000c188c0003063b0000c190c000306530000c197c000306650000c19ac000306710000c208c000306570000c19dc0003067b0000c2054000308350000c199c000306a10000c1eec000307bf0000c1ef4000303e30000c1ee4000308510000c19fc000305cd0000c2014000307cf0000c1a2c0003069d0000c1a44000306950000c1a6c0003069f0000c1a34000306a50000c1a0c000306a70000c19f4000306ab0000c201c000307410000c1d4c000307570000c2024000305ed0000c17cc000305e90000c17ac000305e10000c1764000305db0000c174c000305c70000c1724000308390000c05f4000307a30000c0074000300010002c127c000b03c70002c0f44000b005b0002c20dc000b00630002c170c000b03230002c0c9c000b032b0002c1794000b03950002c1754000b00230002c079c0009000183c9800060eda000180be800060f46000183ab800060ea6000183a88000609b60001826c800060efa000183bd80006004a0001804580006016200018002800060a4600018000800ce009200338028800ce0956003381e2800ce00ba0033818b800ce06220033805d800ce054a0033824c800ce000600338019801a6014200698206801a60c0a006982b9801a606ce00ae8000c1d4c000307510000c136c000304d90000c1dfc0003077b0000c17f4000303a30000c20dc000304ab0000c0dac0003036d0000c0da4000303610000c13dc000306990000c14dc000306050000c0234000301c30000c000400d3024d0034c00b400d302650044400760eae001d83a9800760ea2001d826d8007609b2001d83bf800760ef6001d825b800760296001d80a68007602a2001d800e801a6004a00698045801a6016200698034801ce0bfa0073841b801ce06d6007381b6801ce06d20073827b801ce0d320073829b801ce038600738000801ce04b2007381358026a00d301430034c054400d3014f0034c053400d304b70034c1d4c00d307510034c1df400d3077b0034c1de400d3012b0034c049400d3012d0034c148c00d303170034c0c4400d3061d0034c1aa400d304990034c0c1c00d3040d0034c179400d305730034c07f400d300710034c084400d302690034c20f400d304bb0034c066400d301c10034c022400d305c30034c0dc405dd001d826d8007609b2001d80a180076029e001d80a680076096e001d83bf800760ef6001d81e880076106e001d8095800760a46001d8193800760652001d81908007609ee001d82b9800760bca001d800e801a6000e006980e0801a603ea0069802b801a600e20069803c820aa00c7001d0031c001c00c700df0031c070400c7005d0031c02f41055) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x5f1005dc17dc017705ff005dc181c0177060f005dc185c0177061f005dc1894017707eb005dc024c01770687005dc1a4c017707c9005dc1a3c01770073005dc131c0177075d005dc069c017704bb005dc202c017705a9005dc110c08a100af83da802be0b5600af8350802be0d5a00af8404802be0d5600af8353802be0d4a00af834d802be0b4e00af82d2802be0cfa00af83bb802be0b2200af82f6802be0ee600af83b7802be0a1a00af82d8802be0b6600af840b802be0bae00af82ef802be0bce00af82f8802be0bee00af82ff802be0c0e00af8307802be0c2e00af830f802be0c4a00af83f5802be012600af8343802be0d2600af83e4802be0d1e00af8039802be0f5200af8253802be024a) (ReplayFast.packedGroup 2 0x17707b5005dc16ac017706a1005dc1ab401770809005dc1aac017706a7005dc1a940177069b005dc169c017705a5005dc19f401770777005dc1644017705ed005dc1dcc0177076f005dc1434017705b1005dc16cc01770817005dc175c017705df005dc179c0177))))
def a13 : List (Nat × Nat) := [(0,0x24d067021409e004), (2,0x6601b00b804f026812808202d010004401c00c), (11,0x2e809801820a104281740b604d), (14,0x1e20e406a034419e084), (20,0x5701d80dc05702780f807003701800bc04c007), (25,0x7703ac1a00b605802bc1540a5050024411c02e), (32,0x7041fc0e7058824c0fc036), (36,0x1ce0cf05f02c015e087), (40,0x7f03f41f20bc05c024c0fc034), (45,0x3f817c0b8053024c0fc036), (49,0x3f81f60f107683a41c8093), (52,0x7f039c16009304081f80e0041), (57,0x7f033812607e), (67,0x74033889944aa0f807503901900ae04982000fa07903601a009e04101b80bc05a029), (68,0x3f81ec0be053024c0fc036), (70,0x3f01c80bc05a8290126034), (72,0x7f02f017009303f00b4052025), (73,0x71633889941c8093), (77,0x3f81ce0be05c024c0fc036), (87,0x4b02000fe07382f01700b004981f808203b01800b4054029), (93,0x93049014e08003f81ce0b004981f80dc06d02f013c08c00e)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x68f001ac19b4006b07c9001ac196c006b065d001ac1a14006b064f001ac195c006b0641001ac18d4006b0637001ac18bc006b0633001ac1e2c006b0629001ac00d40167058b0059c0c0c016702ff0059c123c016704bd0059c05b4016704c50059c0874016705a90059c00740167043f0448400d60b4e003582d2800d60cfa003583da800d60b5600358350800d60d5a00358404800d60d5600358353800d60d4a0035834d800d60d2200358344800d60d060035833b800d60f52003583bb800d60b22003582f6800d60ee6003583b7800d60a1a003582d8800d60b660035840b800d60bae003582ef800d60bce003582f8800d60bee003582ff800d60c0e00358307800d60c2e0035830f800d60c4a003583f5800d60ffa00358039800d60b4200358325800d6012600358345800d6019a003583f7800d609ca00358052800d6094e003583d7800d60f12003583c1800d603aa0035801a802ce007600b382cc802ce039e00b381bc802ce04fa00b38250802ce0b5a00b380598035e00a200d7814a816ba014b07b30052c1ebc014b01fd0052c07fc014b06670052c195c014b066d032e401d600e6007583d4801d60b4200758325801d60b4e007582d2801d60cfa007583da801d60b5600758350801d60d5a00758404801d60d5600758353801d60d4a0075834d801d60d2200758344801d60d060075833b801d60eee007582c8801d60bda007583b9801d60ede00758286801d60b62007582d9801d6102e007582eb801d60bbe007582f3801d60be2007582fb801d60bfe00758303801d60c1e0075830b801d60c3e00758312801d60fd600758049801d60d1600758066801d60fde00758272801d600460075802a801d6093a00758274801d609b2007581df801d6097200758092801d6014200758253801d60ffa00758315801d60f66007583d7801d60f0e007583c1801d60eea007582c6801d606260075818b801d60922007583d3801d605b2007580f8801d60b1600758040801d6014a0075803a8035e00e200d7801d8035e03fa00d7832b8035e0cce00d7833681972014b00230052c0154014b04b90052c12d4014b07b30052c01dc014b011b0052c043c014b00a5006bc1ce401af0173006bc199c01af0633006bc19b401af0637006bc196c01af064f032040336019a04dc8052c1e1c014b07830052c1dd4014b04e10052c000c014b081f0052c1244014b04d90052c0efc062d00a183c4802860f0e00a1825280286014200a580528035e0b2e00d782ce8035e075603928042c162c010b04d90042c01cc010b05a70042c1ea4010b07850042c1dbc010b049f0042c01fc010b0085006bc020c01af058d006bc168c01af0589006bc092c058d00d5824e8035600da00d5807d803d2019f07850067c1e0c019f04b30067c0404019f01030067c03fc019f058b0067c16b4019f05930067c100c019f02cf017e403360cd600cd83d78033609be00cd83fc80336019600cd81ed803360cda00cd834280336102600cd80b1803360cc200cd8314803360c9e00cd8317803360c820634801cc127400730785001cc1e0c00730159001cc0b0c007302c5001cc01bc007305ad001cc168c007300390066c162c019b0401017f4032e09ba00cb81f08137a017b0245005ec036c017b04cb005ec1274017b026f005ec0344017b07b3005ec1ebc017b002b005ec0654017b017b005ec0684017b025d005ec199c017b0159005ec19b4017b006f005ec1974017b003f032b402ae0f6a00ab82d5802ae0d4200ab8356802ae101200ab8355802ae0d4e00ab8352802ae0d3600ab82d3802ae0b4a00ab833e802ae0eee00ab82c8802ae0bda00ab83b9802ae0ede00ab8286802ae0b6200ab82d9802ae102e00ab82eb802ae0bbe00ab82f3802ae0be200ab82fb802ae0bfe00ab8303802ae0c1e00ab830b802ae0c3e00ab8312802ae0fd600ab8049802ae0d0e00ab8349802ae0d1e00ab8122802ae01b600ab8265802ae04de00ab8116802ae077200ab81df802ae097200ab8348802ae0d1200ab8341802ae0cee00ab83d4802ae0b4200ab8325802ae00e600ab81d4802ae076200ab82ce802ae0b1e00ab8055802f6005600bd805f802f6044a00bd80ca802f604ba00bd815f802f602a200bd805e816ba017f04cb005fc09bc017f01b3005fc0344017f07a9005fc1ff4017f062b005fc1ecc017f07af005fc1d84017f028f005fc199c017f066d005fc196c017f065d005fc193c017f0657005fc1904017f01ff005fc18d4017f0637005fc18bc017f080b005fc069c017f025d005fc1cd4017f01590037402f60b3a00bd8265802f604de00bd8116802f6023e00bd83da802f60b5600bd8350802f60d5a00bd8404802f60d5600bd8353802f60d4a00bd834d802f60b4e00bd82d2802f60cfa00bd83bb802f60b2200bd82f6802f60ee600bd83b7802f60a1a00bd82d8802f60b6600bd840b802f60bae00bd82ef802f60bce00bd82f8802f60bee00bd82ff802f60c0e00bd8307802f60c2e00bd830f802f60c4a00bd83f5802f6012600bd8343802f60d2600bd8347802f600e600bd83c3802f60f0600bd8112802f6021e00bd80ca802f6009600bd812e802f60b1a00bd8162802f6062600bd82068168a010f04a90043c1f24010f07770043c1644010f05ed0043c1dcc010f076f0043c1434010f05b10043c16cc010f08170043c175c010f05df0043c179c010f05f10043c17dc010f05ff0043c181c010f060f0043c185c010f061f0043c1894010f07eb0043c1ed4010f05ab0043c1a84010f06ad0043c2024010f06ab0043c1a9c010f06a50043c1a6c010f05a70043c1694010f067d0043c1ea4010f05a10043c192c010f00730043c1e24010f07850043c16a4010f00690043c0074010f04430043c2244010f04510043c1314010f07d30043c10ac010f07d50043c1f44010f04270043c10a4010f04df0043c164c010f05ad0043c1e64010f07ef0043c10dc010f04330043c1394010f05950043c16bc010f0087005ec0dfc0b35) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x5b10001c16cc000708170001c175c000705df0001c179c000705f10001c17dc000705ff0001c181c0007060f0001c185c0007061f0001c1894000707eb0001c024c0007068b0001c0334000704e90001c1364000703c10001c0ef4000703bb0001c0efc000704b90001c0494000704b50001c0284000707ef0001c1394000706870001c1a4c000707fd0001c18ac000707b30001c1ebc000707850001c1e0c000707750001c1274000700550001c008c000700750001c126c0007007f0001c002c000700a50001c01c4000700770001c01f4000700c10001c046c0007016f0001c074400070003001ac0184006b0067001ac043c006b0739001ac1d84006b0173001ac067c006b0195001ac199c006b) (ReplayFast.packedGroup 2 0x700730001c1ea4000705a10001c192c000705a70001c16940007067d0001c1ed4000705ab0001c1a84000706ad0001c2024000706ab0001c1a9c000706a50001c1a6c000706910001c1a24000706830001c19dc000707770001c1644000705ed0001c1dcc0007076f0001c14340007))))
def a14 : List (Nat × Nat) := [(1,0x1fc0c105f82f012607e01d80b403e00b), (28,0x4781fc0c105c028012608103f01c40bc04101f00dc03e00e), (66,0x7041fc09303f008403e018), (67,0x4001fc0e705c02c012607e03801b008202f), (82,0xddc6c3049817c09e01f), (85,0x12f07f03a81820bf05b824c0fc071036013c08202f), (94,0x3771b0c25e0cf060824c0e206c035813c09604101f00dc05e01f), (95,0x1bb8ce2255097830413c09303d81c40dc06c035813c08203e01d80c003e00e), (101,0x71c1ce0cf), (102,0x1bb8ce226612a871c19e093), (103,0x3f819209303f0104072037), (106,0x2d80ec05e01f00e006e02600f806802c00e)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5f7003ac17fc00eb0607003ac183c00eb0617003ac187c00eb0625003ac1fac00eb0093003ac1a2c00eb0743003ac1a1400eb074f003ac09bc00eb00d3003ac01cc00eb07a9003ac168400eb064b003ac1a2400eb0683003ac19dc00eb00cd003ac13a400eb04d9003ac038400eb04cb003ac129c00eb07ef003ac139400eb04db003ac18ac00eb07b3003ac1e1c00eb0785003ac0ee400eb03bf003ac0eec00eb03bd003ac0f0400eb03ad003ac002c00eb0075003ec167400fb04c5003ec049400fb00af003ec0a3c00fb00b7003ec164c00fb0667003ec128400fb033b003ec0cfc00fb066d003ec123c00fb07db003ec196c00fb064f003ec190400fb0635003ec18dc00fb062f003ec202c00fb025d003ec0b0c00fb02c5003ec16b400fb045d003ec168c00fb079d003ec100400fb083f003ec0b8405a1007783a7801de045a007783da801de0b5600778350801de0d5a00778404801de0d5600778353801de0d4a0077834d801de0d22007782d3801de0b4a0077833e801de0eee007782c8801de0bda007783b9801de0ede00778286801de0b62007782d9801de102e007782eb801de0bbe007782f3801de0be2007782fb801de0bfe00778303801de0c1e0077830b801de0c3e00778312801de0fd600778049801de0d1600778343801de0d2600778039801de0f52007782d0801de0c9600778344801de0d060077833b801de019a007783f7801de09ca00778030801de09d20077826d801de09b2007783c4801de0f0e0077824e801de027a00778015801de00ee007d8112801f609a2007d805f801f60b3a007d83f8801f60772038c803bc01cc00ef07a9003bc168400ef064b003bc169c00ef05a5003bc19f400ef07b5003bc16ac00ef06a1003bc1ab400ef0809003bc1aac00ef06a7003bc1a9400ef069b003bc1a4400ef0689003bc1a0c00ef0677003bc1ddc00ef0591003bc17b400ef0773003bc1dbc00ef050d003bc16c400ef05b3003bc205c00ef05d7003bc177c00ef05e7003bc17c400ef05f7003bc17fc00ef0607003bc183c00ef0617003bc187c00ef0625003bc1fac00ef0093003bc1a2c00ef00cd003bc13a400ef04d9003bc04f400ef0743003bc1a1400ef026f003bc1a1c00ef0693003bc1fbc00ef04e5003bc018400ef04cb003bc136c00ef07fd003bc065400ef00bd003bc097400ef0077003ec0b0c0b59007783e4801de00e6007783d4801de0b4200778325801de0b4e007782d2801de0cfa007783da801de0b5600778350801de0d5a00778404801de0d5600778353801de0d4a0077834d801de0d2200778344801de0d060077833b801de0eee007782c8801de0bda007783b9801de0ede00778286801de0b62007782d9801de102e007782eb801de0bbe007782f3801de0be2007782fb801de0bfe00778303801de0c1e0077830b801de0c3e00778312801de0fd600778049801de0d1600778066801de0fde00778272801de09d20077826d801de09b2007782cd801de0156007781c38026a00eb026f003ac08b400eb00d3003ac034400eb07b5003ac16ac00eb06a1003ac1ab400eb0809003ac1aac00eb06a7003ac1a9400eb069b003ac169c00eb05a5003ac19f400eb0777003ac164400eb05ed003ac1dcc00eb076f003ac143400eb05b1003ac16cc00eb0817003ac175c00eb05df003ac179c00eb05f1003ac17dc00eb05ff003ac181c00eb060f003ac185c00eb061f003ac189400eb07eb003ac024c00eb0687003ac1a4c00eb068f003ac08dc00eb0073003ac1ea400eb05a1003ac192c00eb0691003ac1a2400eb0683003ac19dc00eb068b003ac033400eb07ef003ac139400eb0243003ac132c00eb04a7003ac13a400eb04db003ac136400eb025f003ac098400eb019d003ac066c00eb0195003ac06e400eb01bd003ac06fc00eb01c3003ac0afc00eb0159003ac052400eb0151003ac089400eb06f9003ac168c00eb0589003ac02d400eb04d1003ac0a4c00eb032f003ac124400eb02f3003ac0b8400eb058f003ac02fc00eb0071003ac1cf40521006783da8019e0b56006783508019e0d5a006784048019e0d56006783538019e0d4a0067834d8019e0b4e006782d28019e0cfa006783bb8019e0b22006782f68019e0ee6006783b78019e0a1a006782d88019e0b660067840b8019e0bae006782ef8019e0bce006782f88019e0bee006782ff8019e0c0e006783078019e0c2e0067830f8019e0c4a006783f58019e0126006783438019e0d26006783e48019e0d1e006780398019e098e0067811b8019e0b52006782218114200c302550030c094400c306850030c1f240d1d00358039800d60f52003582d0800d60c96003582d3800d60b4a0035833e800d60f6a003582d5800d60d4200358356800d6101200358355800d60d4e00358352800d60d3600358348800d60d1200358341800d60cee003583bb800d60b22003582f6800d60ee6003583b7800d60a1a003582d8800d60b660035840b800d60bae003582ef800d60bce003582f8800d60bee003582ff800d60c0e00358307800d60c2e0035830f800d60c4a003583f5800d6012600358345800d6019a00358274800d609b6003581da800d60b2e0035825c800d60fde00358272800d60d0e00358349800d6006a00618064801860eb600618128801860d0a006183e481a3a00ab0787002ac1e1400ab031b002ac0bb4063d00358039800d60f52003582d0800d60c96003582d3800d60b4a0035833e800d60f6a003582d5800d60d4200358356800d6101200358355800d60d4e00358352800d60d3600358348800d60d1200358341800d60cee003583bb800d60b22003582f6800d60ee6003583b7800d60a1a003582d8800d60b660035840b800d60bae003582ef800d60bce003582f8800d60bee003582ff800d60c0e00358307800d60c2e0035830f800d60c4a003583f5800d6012600358345800d6019a00358274800d609b60035825c800d6076a003580628165a001707870005c1e14001703e50005c0f9c0639) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x7582d8801d60b660075840b801d60bae007582ef801d60bce007582f8801d60bee007582ff801d60c0e00758307801d60c2e0075830f801d60c4a007583f5801d6012600758345801d6019a00758274801d609b200758070801d6094e0075826d801d60f12007583c3801d609a20075803a801f600aa007d83f8801f60642007d8191801f60b3a007d82c6801f60b12007d8092801f6002200b4803ac163c00eb07b5003ac16ac00eb06a1003ac1ab400eb0809003ac1aac00eb06a7003ac1a9400eb069b003ac1a4400eb05a7003ac169400eb067d003ac1ddc00eb0591003ac17b400eb0773003ac1dbc00eb050d003ac16c400eb05b3003ac205c00eb05d7003ac177c00eb05e7003ac17c400eb) (ReplayFast.packedGroup 2 0x7582c7801d601a600758039801d60f52007582d0801d60c96007582d3801d60b4a0075833e801d60f6a007582d5801d60d4200758356801d6101200758355801d60d4e00758352801d60d3600758348801d60d1200758341801d60cee007583bb801d60b22007582f6801d60ee6007583b7801d60a1a))))
def a15 : List (Nat × Nat) := [(5,0x34419e0a004f824c09e01e), (26,0x12e07f02fc13e09303f00c005400e), (42,0x19e0be050027c12601e), (48,0x26a13301bc09e02f), (51,0x10007f039c1a00b004981f80da02d), (58,0x12f07f02a812607e03d81c40dc06c03580b405401e), (59,0x9783f815409303f01c40d806b01800bc05401f)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2c50026c16bc009b00710026c01bc009b05a30026c0284009b025f0026c06e4009b01bd0026c070c009b06f90026c1624009b01cd0026c0cbc009b003f0026c1c8c009b00590026c01340157059d0055c16340157039b0055c10340625003f8039800fe0f52003f82d0800fe0c96003f82d3800fe0b4a003f833e800fe0f6a003f82d5800fe0d42003f8356800fe1012003f8355800fe0d4e003f8352800fe0d36003f8348800fe0d12003f8341800fe0cee003f83bb800fe0b22003f82f6800fe0ee6003f83b7800fe0a1a003f82d8800fe0b66003f840b800fe0bae003f82ef800fe0bce003f82f8800fe0bee003f82ff800fe0c0e003f8307800fe0c2e003f830f800fe0c4a003f83f5800fe0126003f8345800fe019a003f8274800fe09b6003f83c2800fe0f06003f801f802ae007600ab82cd802ae0b1600ab81c3802ae080202fe8050c01cc014307a90050c16840143064b0050c169c014305a50050c19f4014307b50050c16ac014306a10050c1ab4014308090050c1aac014306a70050c1a940143069b0050c1a44014306890050c1a0c014306770050c1ddc014305910050c17b4014307730050c1dbc0143050d0050c16c4014305b30050c205c014305d70050c177c014305e70050c17c4014305f70050c17fc014306070050c183c014306170050c187c014306250050c1fac014300930050c1a2c014300cd0050c13a4014304d90050c0b14014305a30050c1ff4014307ef0050c1394014300a50050c136c014307b30050c1ebc014307850050c1e0c014307590050c087c014302570050c164c014301a70050c0e240143073b0050c199c0143066d0050c1974014306570050c00ec0143058b0050c0cb401430401017f401f600e6007d83d4801f60b42007d8325801f60b4e007d82d2801f60cfa007d83da801f60b56007d8350801f60d5a007d8404801f60d56007d8353801f60d4a007d834d801f60d22007d8344801f60d06007d833b801f60eee007d82c8801f60bda007d83b9801f60ede007d8286801f60b62007d82d9801f6102e007d82eb801f60bbe007d82f3801f60be2007d82fb801f60bfe007d8303801f60c1e007d830b801f60c3e007d8312801f60fd6007d8049801f60d16007d8066801f609d2007d826c801f600fe007d82d6801f60ffa007d83f7801f609ca007d803b801f6014a007d824e801f60996007d826d801f60d7e007d812e801f604c2007d825d801f60372007d80de801f6037e007d80e1801f6043e007d837c801f60b46007d82c4801f60b26007d80e6801f6065e007d81b7801f600fa00a180a98028605e200a1816680286059200a183cc802860b1600a1844180286010200a182c68028600e200a1803780286009a00a1801d81c8a00ff04cb003fc086c00ff02c30130401f60b46007d82d3801f60b4a007d833e801f60f6a007d82d5801f60d42007d8356801f61012007d8355801f60d4e007d8352801f60d36007d8348801f60d12007d8341801f60cee007d83d4801f60eee007d82c8801f60bda007d83b9801f60ede007d8286801f60b62007d82d9801f6102e007d82eb801f60bbe007d82f3801f60be2007d82fb801f60bfe007d8303801f60c1e007d830b801f60c3e007d8312801f60fd6007d83fe801f600e6007d82d0801f60c96007d8049801f60d16007d8066801f60fde007d8272801f6014a007d824e801f609d2007d826d801f609b2007d835f801f60916007d842e801f6083e007d81fe801f60802007d83cc801f60b16007d8205801f60102007d82c6801f600e2007d8037801f6009a007d801d81c8a00ef0073003bc1ea400ef05a1003bc192c00ef05a7003bc169400ef067d003bc1ed400ef05ab003bc1a8400ef06ad003bc202400ef06ab003bc1a9c00ef06a5003bc1a6c00ef0691003bc1a2400ef0683003bc19dc00ef0777003bc164400ef05ed003bc1dcc00ef076f003bc143400ef05b1003bc16cc00ef0817003bc175c00ef05df003bc179c00ef05f1003bc17dc00ef05ff003bc181c00ef060f003bc185c00ef061f003bc189400ef07eb003bc024c00ef068b003bc033400ef07ef003bc139400ef04e9003bc136c00ef0787003bc1e1400ef058f003bc01dc00fb01bf003ec070c00fb05a3003ec162400fb02e1041f401de099600778039801de0f52007782d0801de0c96007782d3801de0b4a0077833e801de0f6a007782d5801de0d4200778356801de101200778355801de0d4e00778352801de0d3600778348801de0d1200778341801de0cee007783bb801de0b22007782f6801de0ee6007783b7801de0a1a007782d8801de0b660077840b801de0bae007782ef801de0bce007782f8801de0bee007782ff801de0c0e00778307801de0c2e0077830f801de0c4a007783f5801de012600778345801de019a00778274801de09b60077826c801de04be0077812e801de04360077826b801de057e00778162801de0b5a007782d7801de0b4600778444801de064a0077820b801de10ba0077820f801de0812007781fe81e6200eb026f003ac08b400eb07b5003ac16ac00eb06a1003ac1ab400eb0809003ac1aac00eb06a7003ac1a9400eb069b003ac1a4400eb05a7003ac169400eb067d003ac1ddc00eb0591003ac17b400eb0773003ac1dbc00eb050d003ac16c400eb05b3003ac205c00eb05d7003ac177c00eb05e7003ac17c400eb05f7003ac17fc00eb0607003ac183c00eb0617003ac187c00eb0625003ac1fac00eb0093003ac1a2c00eb0687003ac1a4c00eb0073003ac1ea400eb05a1003ac192c00eb0689003ac1a0c00eb0677003ac033400eb07ef003ac139400eb0061003ac12a400eb04e9003ac136400eb00e1003ac132c00eb04a7003ac136c00eb0775003ac1d3c00eb00a3003ac0d2c00eb0077003ac163c00eb0075003ec089400fb0195003ec097400fb04d7003ec0afc00fb02c3003ec0b1400fb05af003ec16b400fb05a3003ec222400fb0325003ec105c00fb085d003ec107c00fb0409003ec0ff40f31) (ReplayFast.packedGroup 4 0x758286801d60b62007582d9801d6102e007582eb801d60bbe007582f3801d60be2007582fb801d60bfe00758303801d60c1e0075830b801d60c3e00758312801d60fd600758049801d60d1600758343801d60d2600758039801d60f52007582d0801d60c9600758344801d60d060075833b801d6019a007583f7801d609ca00758030801d6095200758274801d609b200758070801d609b6007583c4801d60f0a0075803b801d600fe0075809e801d60056007582d6801d6018600758062801d609460075804c801d6013e007582cd801d60b3a007581c3801d6075203828026c1ed4009b05ab0026c1a84009b06ad0026c2024009b06ab0026c1a9c009b06a50026c1a6c009b06910026c169c009b05a50026c19f4009b07770026c1644009b05ed0026c1dcc009b076f0026c1434009b05b10026c16cc009b08170026c175c009b05df0026c179c009b05f10026c17dc009b05ff0026c181c009b060f0026c185c009b061f0026c1894009b07eb0026c024c009b068b0026c1a1c009b06930026c01cc009b07a90026c1684009b064b0026c1a24009b06830026c19dc009b00cd0026c1fbc009b04e50026c0184009b04e90026c1364009b00e10026c132c009b04db0026c1ff4009b07870026c1e0c009b06bf0026c0344009b01b30026c09bc009b00750026c1a3c009b07c90026c1a14009b00770026c1274009b00a50026c04f4009b002b0026c01fc009b05ad0026c01f4009b02bf0026c0564009b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x758350801d60d5a00758404801d60d5600758353801d60d4a0075834d801d60d22007582d3801d60b4a0075833e801d60eee007582c8801d60bda007583b9801d60ede) (ReplayFast.packedGroup 0 0x1d6009a007583da801d60b56))))
def a16 : List (Nat × Nat) := [(31,0xfe07c838414009303f015c03e017), (38,0x9783f812607e03881b005e02d), (58,0x17007f024c0fc071036019c05e02d), (62,0x17008f03f812608003f01c40dc06c03380f806000e), (63,0xb801e40e206e036019c082030), (80,0x29c0fe07c824c10207e03881b80d206700f806c02e00e)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x60f0015c185c0057061f0015c1894005707eb0015c024c0057068b0015c0334005707ef0015c1394005706850015c091c005707cf0015c0084005705970015c222c005704e90015c1364005700e10015c132c005704db0015c1e24005707870015c1674005703450015c22a4005707f10015c0e4c005705890015c119c005703990015c020c005701c30015c16bc0057058d0015c0afc005700110015c09740057026500174008600e6002183d4800860b4200218325800860b4e002182d2800860cfa002183da800860b5600218350800860d5a00218404800860d5600218353800860d4a0021834d800860d2200218344800860d060021833b800860eee002182c8800860bda002183b9800860ede00218286800860b62002182d980086102e002182eb800860bbe002182f3800860be2002182fb800860bfe00218303800860c1e0021830b800860c3e00218312800860fd600218049800860d16002180668008609d20021826c8008601c2002183f78008609ca0021826d800860d0e00218349800860f12002183c28008609520021803080086009a00218010800ae027a002b8015800d600ee00358062800d6018600358347800d6013e00358251800d60f92003582ce800d60d0a0035804c800d6012a003582cd800d60b26003581d4800d6070a03828010c00d40043026d0010c09940043004d0010c01cc004307a90010c16840043064b0010c169c004305a50010c19f4004307b50010c16ac004306a10010c1ab4004308090010c1aac004306a70010c1a940043069b0010c1a44004306890010c1a0c004306770010c1ddc004305910010c17b4004307730010c1dbc0043050d0010c16c4004305b30010c205c004305d70010c177c004305e70010c17c4004305f70010c17fc004306070010c183c004306170010c187c004306250010c1fac004300930010c1a2c004300cd0010c13a4004304d90010c0384004307ef0010c1394004304db0010c1a1c004306930010c163c004300750010c028c0043068f0010c1f24004306850010c02ac004300550010c127c004303210010c0c8c0043058d0010c1624004300210057c0044015f01c30017402ae0f6a00ab82d5802ae0d4200ab8356802ae101200ab8355802ae0d4e00ab8352802ae0d3600ab8348802ae0b4e00ab82d2802ae0cfa00ab83bb802ae0b2200ab82f6802ae0ee600ab83b7802ae0a1a00ab82d8802ae0b6600ab840b802ae0bae00ab82ef802ae0bce00ab82f8802ae0bee00ab82ff802ae0c0e00ab8307802ae0c2e00ab830f802ae0c4a00ab83f5802ae012600ab8345802ae0d0e00ab8349802ae00e600ab83d4802ae0b4200ab8325802ae0d1200ab8341802ae0cee00ab8066802ae0fde00ab8272802ae00c200ab8254802ae09d200ab826d802ae076200ab81d6802ae0b3600ab82ce802ae013200ab804f8031a014700750051c163c014707b50051c16ac014706a10051c1ab4014708090051c1aac014706a70051c1a940147069b0051c1a44014705a70051c16940147067d0051c1ddc014705910051c17b4014707730051c1dbc0147050d0051c16c4014705b30051c205c014705d70051c177c014705e70051c17c4014705f70051c17fc014706070051c183c014706170051c187c014706250051c1fac014700930051c1a2c014706870051c1a4c014700730051c1ea4014705a10051c192c014706890051c1a0c014706770051c0334014707ef0051c1394014700610051c12a4014704a70051c13a4014704db0051c1364014700a30055c22b4015704930055c0084015705890055c2214015703230055c0154015703bd0055c0eb4015702f30055c1674015704910055c04940169007582c7801d600e6007583d4801d60b4200758325801d60b4e007582d2801d60cfa007583da801d60b5600758350801d60d5a00758404801d60d5600758353801d60d4a0075834d801d60d2200758344801d60d060075833b801d60eee007582c8801d60bda007583b9801d60ede00758286801d60b62007582d9801d6102e007582eb801d60bbe007582f3801d60be2007582fb801d60bfe00758303801d60c1e0075830b801d60c3e00758312801d60fd600758049801d60d1600758066801d609d20075826d801d609b2007583c4801d60f0e0075825c801d602660075809c801d600aa007582ce801d6078e007581e6801d60726007581c8801d60136007583f181f3a006b004d001ac1ed4006b05ab001ac1a84006b06ad001ac2024006b06ab001ac1a9c006b06a5001ac1a6c006b0691001ac169c006b05a5001ac19f4006b0777001ac1644006b05ed001ac1dcc006b076f001ac1434006b05b1001ac16cc006b0817001ac175c006b05df001ac179c006b05f1001ac17dc006b05ff001ac181c006b060f001ac185c006b061f001ac1894006b07eb001ac024c006b068b001ac1a1c006b0693001ac01cc006b07a9001ac1684006b064b001ac1a24006b0683001ac19dc006b00cd001ac1fbc006b04e5001ac0184006b04a9001ac13a4006b04d9001ac0384006b04db001ac01d4006b0685001ac1f24006b068f001ac028c006b0077001ac163c006b00ab001ac22b4006b00350057c04e4015f00550057c0f34013500ab82c7802ae099600ab8039802ae0f5200ab82d0802ae0c9600ab82d3802ae0b4a00ab833e802ae0f6a00ab82d5802ae0d4200ab8356802ae101200ab8355802ae0d4e00ab8352802ae0d3600ab8348802ae0d1200ab8341802ae0cee00ab83bb802ae0b2200ab82f6802ae0ee600ab83b7802ae0a1a00ab82d8802ae0b6600ab840b802ae0bae00ab82ef802ae0bce00ab82f8802ae0bee00ab82ff802ae0c0e00ab8307802ae0c2e00ab830f802ae0c4a00ab83f5802ae012600ab8345802ae019a00ab83f7802ae09ca00ab8274802ae09b600ab826c802ae0f0e00ab83c2802ae092600ab80ce802ae107e00ab812e802ae058a05a2803bc12a400ef07ef003bc139400ef04e9003bc136400ef013d003bc00ac1159) (ReplayFast.packedGroup 3 0x35830b800d60c3e00358312800d60fd600358049800d60d1600358066800d60fde00358272800d6038600358274800d609b200358041800d6048e003583fe800d6014a0035824e800d609960035803c800d6035600358132800d600e200358037800d600fe0035803e800d604be00358050816b2005700730015c1ea4005705a10015c192c005705a70015c16940057067d0015c1ed4005705ab0015c1a84005706ad0015c2024005706ab0015c1a9c005706a50015c1a6c005706910015c1a24005706830015c19dc005707770015c1644005705ed0015c1dcc0057076f0015c1434005705b10015c16cc005708170015c175c005705df0015c179c005705f10015c17dc005705ff0015c181c0057))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3582d2800d60cfa003583da800d60b5600358350800d60d5a00358404800d60d5600358353800d60d4a0035834d800d60d2200358344800d60d060035833b800d60eee003582c8800d60bda003583b9800d60ede00358286800d60b62003582d9800d6102e003582eb800d60bbe003582f3800d60be2003582fb800d60bfe00358303800d60c1e) (ReplayFast.packedGroup 0 0xd600e6003583d4800d60b4200358325800d60b4e))))
def a17 : List (Nat × Nat) := [(16,0x3f812607e03881b005e02d), (21,0x3f81cc0be04981f80e206c01d00b403e00e), (26,0x8883f812607e03881b00ce03e018007c02200e), (58,0x1fc09303f00fc05e01e), (59,0x71825c06e03580bc05a01f), (85,0x4b81fc0bf04f824c0fc06701f00c005e02d)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5f9001ac17cc006b05e9001ac1784006b05d9001ac1744006b05cb001ac008c006b07fd001ac0294006b049d001ac165c006b088b001ac13a4006b04db001ac1dd4006b02e3001ac22a4006b08ab001ac210c006b04a5001ac0d24006b0335001ac1f6c006b07d5001ac164c006b059b001ac00f4006b0027001ac09a4006b0277001ac01b4006b073d01124009e096a002780398009e0ede002782d38009e0f52002784428009e0b42002783258009e0b4a0027833e8009e0f6a002782d58009e0d42002783568009e1012002783558009e0d4e002783528009e0d36002783488009e0d12002783418009e0cee002783bb8009e0b22002782f68009e0ee6002782868009e0b62002782d98009e102e002782eb8009e0bbe002782f38009e0be2002782fb8009e0bfe002783038009e0c1e0027830b8009e0c3e002783128009e0fd6002780498009e0d16002780668009e0fde002782728009e0c560027800a8009e0c9e002783208009e0c6e0027831a8009e0c5e002784058009e0996002782748009e09b60027826c8009e0f12002783c38009e04be0027812e8009e0442002781118009e09ae0027815f8009e058a002782d68009e0c52002782d78009e0b46002781fe8009e0736002781978009e08c20027820e8009e08de03908011c1dd4004707730011c008c004f0027001ac16ec006b05b5001ac17040b7100158335800560cb600158330800560cda08128008c01cc002307a90008c16840023064b0008c169c002305a50008c19f4002307b50008c16ac002306a10008c1ab4002308090008c1aac002306a70008c1a940023069b0008c1a44002306890008c1a0c002306770008c1ddc002305910008c17b4002307730008c1dbc0023050d0008c16c4002305b30008c205c002305d70008c177c002305e70008c17c4002305f70008c17fc002306070008c183c002306170008c187c002306250008c1fac002300930008c1a2c002300cd0008c1fbc002304e50008c1a14002302470008c1ff4002300a50008c1274002300210008c165c0023088b0008c13a4002304d90008c0384002304a70008c136c002306bf0008c00ac002301250008c0044002b0495000ac2214002b0365000ac0b8c002b08a9000ac1294002b0015001ac01fc006b05ad001ac00d4007f01b9001fc06f4007f01bf001fc1be4007f05a3001fc0734007f032f001fc0bcc007f0491001fc02d4007f00c1001fc01f4007f0159001fc01c4007f006f001fc0164007f003f0391400d600e6003583d4800d60b4200358325800d60b4e003582d2800d60cfa003583da800d60b5600358350800d60d5a00358404800d60d5600358353800d60d4a0035834d800d60d2200358344800d60d060035833b800d60eee003582c8800d60bda003583b9800d60ede00358286800d60b62003582d9800d6102e003582eb800d60bbe003582f3800d60be2003582fb800d60bfe00358303800d60c1e0035830b800d60c3e00358312800d60fd600358049800d60d1600358066800d609d20035826c800d601c200358010800d60b2e0035826d800d606ca00358171800d6111600358454800d6094a0035800a800d6110a0035824a800d6024a003583f7800d609ca00358123800d60ffa00358052800d6093a00358265800d6094e0035812e800d6009a003580ac800d6058a003582c6800d60b4600358025800d6065e00358038800d605e600358060800d6092200b4800ac01cc002b076f000ac169c002b07a9000ac2214002b0495000ac1684002b064b000ac1694002b067d000ac1ed4002b05ab000ac1a84002b06ad000ac2024002b06ab000ac1a9c002b06a5000ac1a6c002b0691000ac1a24002b0683000ac19dc002b0777000ac1644002b05ed000ac1dcc002b050d000ac16c4002b05b3000ac205c002b05d7000ac177c002b05e7000ac17c4002b05f7000ac17fc002b0607000ac183c002b0617000ac187c002b0625000ac1fac002b0093000ac1a2c002b00cd000ac13a4002b04d9000ac0494002b07fd000ac1fbc002b04e5000ac0294002b049d000ac129c002b04db000ac09a4002b026d000ac02d4002b0491000ac0bcc002b049f000ac0c9c002b0071000ac012c0b19001180158004600e6001183d4800460b4200118325800460b4e001182d2800460cfa001183da800460b5600118350800460d5a00118404800460d5600118353800460d4a0011834d800460d2200118344800460d060011833b800460eee001182c8800460bda001183b9800460ede00118286800460b62001182d980046102e001182eb800460bbe001182f3800460be2001182fb800460bfe00118303800460c1e0011830b800460c3e00118312800460fd600118049800460d1600118066800460fde00118272800460d0a00118123800460f9e001183a7800460ffa0011805280046093a00118010800460b2e001182748004609b200118070800460d7e001182c4800460106001180e180046006a0011801680046005e0011800880056000e0015800a802560b1a009580268025604d2009581398025600e2009580378025600b200958364802560ffe009580ad80256030e0095837c802560df6009580ae8025610b6009583808069a009b00730026c1ea4009b05a10026c192c009b05a70026c1694009b067d0026c1ed4009b05ab0026c1a84009b06ad0026c2024009b06ab0026c1a9c009b06a50026c1a6c009b06910026c1a24009b06830026c19dc009b07770026c1644009b05ed0026c1dcc009b076f0026c1434009b05b10026c16cc009b08170026c175c009b05df0026c179c009b05f10026c17dc009b05ff0026c181c009b060f0026c185c009b061f0026c1894009b07eb0026c024c009b068b0026c0334009b07ef0026c1394009b02470026c132c009b04e90026c136c009b04d90026c01fc009b025f0026c0974009b05ad0026c087c009b04d70026c0afc009b02c50026c164c009b05af0026c168c009b03630026c0e24009b03a70026c0ca407ad) (ReplayFast.packedGroup 4 0x5f1001ac17dc006b05ff001ac181c006b060f001ac185c006b061f001ac1894006b07eb001ac024c006b068b001ac0334006b07ef001ac1394006b0687001ac1a4c006b07c9001ac1a3c006b017b001ac090c006b0015001ac193c006b0641001ac18d4006b062d001ac1fb4006b0627001ac1884006b0619001ac1844006b0609001ac1804006b05f9001ac17cc006b05e9001ac1784006b05d9001ac1744006b05cb001ac008c006b07fd001ac0294006b049d001ac18ac006b0637001ac18bc006b080b001ac13a4006b04d9001ac00d4007b0589001ec020c007b003d001fc00b4007f0079001fc06ac007f006f001fc1b3c034d003d824e800f60d9a003d8364800f6034e003d80d7801ba006b0073001ac1ea4006b05a1001ac192c006b05a7001ac1694006b067d001ac1ed4006b05ab001ac1a84006b06ad001ac2024006b06ab001ac1a9c006b06a5001ac1a6c006b0691001ac1a24006b0683001ac19dc006b0777001ac1644006b05ed001ac1dcc006b076f001ac1434006b05b1001ac16cc006b0817001ac175c006b05df001ac179c006b05f1001ac17dc006b05ff001ac181c006b060f001ac185c006b061f001ac1894006b07eb001ac024c006b068b001ac0334006b07ef001ac1394006b0687001ac1a4c006b07c9001ac1a3c006b017b001ac090c006b0015001ac193c006b0641001ac18d4006b062d001ac1fb4006b0627001ac1884006b0619001ac1844006b0609001ac1804006b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x73001ac1ea4006b05a1001ac192c006b05a7001ac1694006b067d001ac1ed4006b05ab001ac1a84006b06ad001ac2024006b06ab001ac1a9c006b06a5001ac1a6c006b0691001ac1a24006b0683001ac19dc006b0777001ac1644006b05ed001ac1dcc006b076f001ac1434006b05b1001ac16cc006b0817001ac175c006b05df001ac179c006b) (ReplayFast.packedGroup 0 0x6b))))
def a18 : List (Nat × Nat) := [(8,0x3f81cc0be04981f80e206c01f00b403e00e), (10,0x1bb8d8a093), (17,0xaac52b049813c03e00f), (19,0x2e00fe07b03a017c0bb04982440fc07103701b0060029), (26,0x1fc0e705f02b012607e03881b00b603e01800b803e007)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x783488001e0d12000783418001e0cee000783bb8001e0b22000782f68001e0ee60007840b8001e0bae000782ef8001e0bce000782f88001e0bee000782ff8001e0c0e000783078001e0c2e0007830f8001e0c4a000783f58001e0126000783458001e019a000783f78001e09ca0007800a8001e0c9e000783208001e0c6a000783168001e0fda000783138001e0c420007830c8001e0c22000783048001e0c02000782fc8001e0be6000782f48001e0bc2000782ec8001e0ba2000782e58001e0046000783fe8001e014a000780108001e0b2e000783158001e0c6e000783178001e1016000782748001e09b2000780708001e0996000782538001e09b6000783438001e0d26000783d98001e0f5e000783ba8001e0022000783e48001e0d1e000781218001e000e000f80608003e035e000f81348003e04be000f812e8003e098a000f80a88003e0586000f82d68003e001e002782dd8009e0b82002782dc8009e0b6a0027801a8009e0cce002783368009e0cba0027832b8009e02ce002780d38009e0ec6002780b88009e016e002783198009e0942002783c58009e0c52002781118009e0b26002781988009e06c6002781c480cfa001f04a70007c05fc001f00a90007c069c001f00b50007c1bf4001f000f0013c18a4004f078b03194001e007e000783b78001e0a1a000782d88001e0b66000780398001e0f52000782d08001e0c96000782d38001e0b4a0007833e8001e0f6a000782d58001e0d42000783568001e1012000783558001e0d4e000783528001e0d36000783488001e0d12000783418001e0cee000783bb8001e0b22000782f68001e0ee60007840b8001e0bae000782ef8001e0bce000782f88001e0bee000782ff8001e0c0e000783078001e0c2e0007830f8001e0c4a000783f58001e0126000783458001e019a000783f78001e09ca0007800a8001e0c9e000783208001e0c6a000783168001e0fda000783138001e0c420007830c8001e0c22000783048001e0c02000782fc8001e0be6000782f48001e0bc2000782ec8001e0ba2000782e58001e0046000783fe8001e014a0007824e8001e0f66000783d78001e0eea000780388001e00de000780038009e0b160027801d8009e006e0027832b8009e0b6a0027832e8009e0b72002783368009e0b82002783338009e00ae05ba8003c00fc000f05a70003c1694000f067d0003c1ed4000f05ab0003c1a84000f06ad0003c2024000f06ab0003c1a9c000f06a50003c1a6c000f06910003c1a24000f06830003c19dc000f07a90003c1ddc000f05910003c17b4000f07730003c1dbc000f050d0003c16c4000f05b30003c205c000f05d70003c177c000f05e70003c17c4000f05f70003c17fc000f06070003c183c000f06170003c187c000f06250003c1fac000f07fd0003c01cc000f05a10003c192c000f00930003c1a2c000f00cd0003c1fbc000f04e50003c0294000f049d0003c0054000f064f0003c1904000f06350003c18b4000f07ed0003c189c000f06210003c1864000f06110003c1824000f06010003c17e4000f05f30003c17a4000f05e10003c1764000f05d10003c172c000f00230003c01bc000f06870003c1a4c000f00110003c1f24000f068f0003c090c000f062b0003c18dc000f062f0003c202c000f04e90003c1364000f00e10003c132c000f07750003c009c000f04950003c00e4000f025d0003c0994000f002d0003c00bc000f06c90003c001c009705b50025c16ec009705c102dc400e60ede00398286800e60b62003982d9800e600e6003983d4800e60b4200398325800e60b4e003982d2800e60cfa003983da800e60b5600398350800e60d5a00398404800e60d5600398353800e60d4a0039834d800e60d2200398344800e60d060039833b800e60eee003982c8800e60bda003983b9800e6102e003982eb800e60bbe003982f3800e60be2003982fb800e60bfe00398303800e60c1e0039830b800e60c3e00398312800e60fd600398049800e60d1600398066800e60fde00398272800e6002a00398327800e60c820039831a800e60c5a003983f6800e60c4e00398310800e60c3200398308800e60c1200398300800e60bf2003982f9800e60bd2003982f0800e60bb2003982e8800e60b9600398011800e60ffa00398052800e609d20039826d800e609b200398161800e6058a003982d6800e60b46003981c5800e6065a0039801c8026a004f00730013c1ea4004f05a10013c192c004f05a70013c1694004f067d0013c1ed4004f05ab0013c1a84004f06ad0013c2024004f06ab0013c1a9c004f06a50013c1a6c004f06910013c1a24004f06830013c19dc004f07770013c1644004f05ed0013c1dcc004f076f0013c1434004f05b10013c16cc004f08170013c175c004f05df0013c179c004f05f10013c17dc004f05ff0013c181c004f060f0013c185c004f061f0013c1894004f07eb0013c024c004f068b0013c0334004f07ef0013c1394004f06870013c1a4c004f07c90013c1a3c004f02430013c0084004f05970013c222c004f04e90013c1364004f00e10013c129c004f04db0013c1dd4004f05890013c2214004f03650013c0b8c004f08a90013c22ac004f032b0013c210c004f04a50013c0d24004f07db0013c1f54004f02f30013c22d4004f05930013c1244004f058d0013c009c0097012b0025c09b40169003f8039800fe0f52003f82d0800fe0c96003f82d3800fe0b4a003f833e800fe0f6a003f82d5800fe0d42003f8356800fe1012003f8355800fe0d4e003f8352800fe0d36003f8348800fe0d12003f8341800fe0cee003f83bb800fe0b22003f82f6800fe0ee6003f83b7800fe0a1a003f82d8800fe0b66003f840b800fe0bae003f82ef800fe0bce003f82f8800fe0bee003f82ff800fe0c0e003f8307800fe0c2e003f830f800fe0c4a003f83f5800fe0126003f8345800fe019a003f8274800fe09b2003f804080212007b049d001ec1254007b0083001ec001c007b0071001ec01e4005d) (ReplayFast.packedGroup 3 0x5ff0007c181c001f060f0007c185c001f061f0007c1894001f07eb0007c024c001f068b0007c0334001f07ef0007c1394001f062b0007c0054001f064f0007c1904001f06370007c18d4001f062f0007c202c001f04cb0007c13a4001f04db0007c1364001f025f0007c0974001f04c50007c0afc001f01550007c0b0c001f02c50007c16bc001f05ad0007c168c001f00510007c03a4001f00f70007c03e4001f04cf0007c1b2c001f045d0007c12f4001f04010007c010c0b15000783b78001e0a1a000782d88001e0b66000780398001e0f52000782d08001e0c96000782d38001e0b4a0007833e8001e0f6a000782d58001e0d42000783568001e1012000783558001e0d4e000783528001e0d36))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5a10007c192c001f05a70007c1694001f067d0007c1ed4001f05ab0007c1a84001f06ad0007c2024001f06ab0007c1a9c001f06a50007c1a6c001f06910007c1a24001f06830007c19dc001f07770007c1644001f05ed0007c1dcc001f076f0007c1434001f05b10007c16cc001f08170007c175c001f05df0007c179c001f05f10007c17dc001f) (ReplayFast.packedGroup 0 0x7c166c001f00730007c1ea4001f))))
def a19 : List (Nat × Nat) := [(3,0xfe05f024c0fc07103600f805a01f), (7,0x5c026c11808003f81780b805b024c0fc07103701b007c03b018008002c007), (30,0x1780a004101f00c005a01f00d004401c00b), (31,0xfe04981f804201f)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xf82ef8003e0bce000f82f88003e0bee000f82ff8003e0c0e000f83078003e0c2e000f830f8003e0c4a000f83f58003e0126000f83458003e019a000f82748003e09b2000f83f78003e09ca000f83158003e002a000f83278003e0c82000f831b8003e0c6a000f83178003e1016000f83438003e0d26000f80088003e0996000f812e8003e0586000f82d68003e057e000f82d78003e00a2000f80748003e095e000f826d8003e02aa000f80a88003e0292000f80ac8003e09ae000f812f8003e098a000f80078009e01ee0027807c8009e01e2002782678009e09460027804b8009e08be002782c98009e099a002781b18009e067e00278250803b2002302430008c091c0023068f0008c1f240d09) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x6ff00214003e0b36000f80398003e0f52000f82d08003e0c96000f82d38003e0b4a000f833e8003e0f6a000f82d58003e0d42000f83568003e1012000f83558003e0d4e000f83528003e0d36000f83488003e0d12000f83418003e0cee000f83bb8003e0b22000f82f68003e0ee6000f83b78003e0a1a000f82d88003e0b66000f840b8003e0bae) (ReplayFast.packedGroup 0 0x13c1004004f06290013c162c004f))))
def a20 : List (Nat × Nat) := [(7,0x5c026c0fe05e02e016c0af04981f80e206c01d80c002c007), (8,0x26a13301c40de04f), (19,0x49011807f03e41c20d9064024c0fc06902c00e0040016)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1130 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1130 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1130 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1130 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1130 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1130 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1130 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1130 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1130 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1130 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1130 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1130 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1130 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1130 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1130 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1130 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1130 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1130 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1130 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1130 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1130 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1130 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1130 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1130 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1130 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1130 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1130 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1130 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1130 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1130 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<1130 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<1130 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<1130 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<1130 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<1130 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<1130 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<1130 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<1130 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<1130 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<1130 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<1130 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<1130 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<1130 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<1130 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<1130 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<1130 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<1130 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<1130 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<1130 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<1130 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<1130 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<1130 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<1130 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<1130 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<1130 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<1130 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<1130 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<1130 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<1130 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<1130 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<1130 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 64, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<1130 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg62 : ∀ i : Fin 64, outRef (3968+i.val)%2≠0 → outRef (3968+i.val)/2<1130 ∧ newAt (outRef (3968+i.val)/2)=(3968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg63 : ∀ i : Fin 64, outRef (4032+i.val)%2≠0 → outRef (4032+i.val)/2<1130 ∧ newAt (outRef (4032+i.val)/2)=(4032+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg64 : ∀ i : Fin 64, outRef (4096+i.val)%2≠0 → outRef (4096+i.val)/2<1130 ∧ newAt (outRef (4096+i.val)/2)=(4096+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg65 : ∀ i : Fin 64, outRef (4160+i.val)%2≠0 → outRef (4160+i.val)/2<1130 ∧ newAt (outRef (4160+i.val)/2)=(4160+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg66 : ∀ i : Fin 64, outRef (4224+i.val)%2≠0 → outRef (4224+i.val)/2<1130 ∧ newAt (outRef (4224+i.val)/2)=(4224+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg67 : ∀ i : Fin 64, outRef (4288+i.val)%2≠0 → outRef (4288+i.val)/2<1130 ∧ newAt (outRef (4288+i.val)/2)=(4288+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg68 : ∀ i : Fin 64, outRef (4352+i.val)%2≠0 → outRef (4352+i.val)/2<1130 ∧ newAt (outRef (4352+i.val)/2)=(4352+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg69 : ∀ i : Fin 64, outRef (4416+i.val)%2≠0 → outRef (4416+i.val)/2<1130 ∧ newAt (outRef (4416+i.val)/2)=(4416+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg70 : ∀ i : Fin 64, outRef (4480+i.val)%2≠0 → outRef (4480+i.val)/2<1130 ∧ newAt (outRef (4480+i.val)/2)=(4480+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg71 : ∀ i : Fin 64, outRef (4544+i.val)%2≠0 → outRef (4544+i.val)/2<1130 ∧ newAt (outRef (4544+i.val)/2)=(4544+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg72 : ∀ i : Fin 64, outRef (4608+i.val)%2≠0 → outRef (4608+i.val)/2<1130 ∧ newAt (outRef (4608+i.val)/2)=(4608+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg73 : ∀ i : Fin 64, outRef (4672+i.val)%2≠0 → outRef (4672+i.val)/2<1130 ∧ newAt (outRef (4672+i.val)/2)=(4672+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg74 : ∀ i : Fin 64, outRef (4736+i.val)%2≠0 → outRef (4736+i.val)/2<1130 ∧ newAt (outRef (4736+i.val)/2)=(4736+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg75 : ∀ i : Fin 64, outRef (4800+i.val)%2≠0 → outRef (4800+i.val)/2<1130 ∧ newAt (outRef (4800+i.val)/2)=(4800+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg76 : ∀ i : Fin 64, outRef (4864+i.val)%2≠0 → outRef (4864+i.val)/2<1130 ∧ newAt (outRef (4864+i.val)/2)=(4864+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg77 : ∀ i : Fin 64, outRef (4928+i.val)%2≠0 → outRef (4928+i.val)/2<1130 ∧ newAt (outRef (4928+i.val)/2)=(4928+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg78 : ∀ i : Fin 18, outRef (4992+i.val)%2≠0 → outRef (4992+i.val)/2<1130 ∧ newAt (outRef (4992+i.val)/2)=(4992+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<5010) : outRef i%2≠0 → outRef i/2<1130 ∧ newAt (outRef i/2)=i := by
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
  · by_cases he39_59 : i<3776
    · by_cases he39_49 : i<3136
      · by_cases he39_44 : i<2816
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
            · by_cases he47_48 : i<3072
              · have h := routePg47 ⟨i-3008,by omega⟩
                rw [show 3008+(i-3008)=i by omega] at h
                exact h
              · have h := routePg48 ⟨i-3072,by omega⟩
                rw [show 3072+(i-3072)=i by omega] at h
                exact h
      · by_cases he49_54 : i<3456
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
            · by_cases he57_58 : i<3712
              · have h := routePg57 ⟨i-3648,by omega⟩
                rw [show 3648+(i-3648)=i by omega] at h
                exact h
              · have h := routePg58 ⟨i-3712,by omega⟩
                rw [show 3712+(i-3712)=i by omega] at h
                exact h
    · by_cases he59_69 : i<4416
      · by_cases he59_64 : i<4096
        · by_cases he59_61 : i<3904
          · by_cases he59_60 : i<3840
            · have h := routePg59 ⟨i-3776,by omega⟩
              rw [show 3776+(i-3776)=i by omega] at h
              exact h
            · have h := routePg60 ⟨i-3840,by omega⟩
              rw [show 3840+(i-3840)=i by omega] at h
              exact h
          · by_cases he61_62 : i<3968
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
        · by_cases he64_66 : i<4224
          · by_cases he64_65 : i<4160
            · have h := routePg64 ⟨i-4096,by omega⟩
              rw [show 4096+(i-4096)=i by omega] at h
              exact h
            · have h := routePg65 ⟨i-4160,by omega⟩
              rw [show 4160+(i-4160)=i by omega] at h
              exact h
          · by_cases he66_67 : i<4288
            · have h := routePg66 ⟨i-4224,by omega⟩
              rw [show 4224+(i-4224)=i by omega] at h
              exact h
            · by_cases he67_68 : i<4352
              · have h := routePg67 ⟨i-4288,by omega⟩
                rw [show 4288+(i-4288)=i by omega] at h
                exact h
              · have h := routePg68 ⟨i-4352,by omega⟩
                rw [show 4352+(i-4352)=i by omega] at h
                exact h
      · by_cases he69_74 : i<4736
        · by_cases he69_71 : i<4544
          · by_cases he69_70 : i<4480
            · have h := routePg69 ⟨i-4416,by omega⟩
              rw [show 4416+(i-4416)=i by omega] at h
              exact h
            · have h := routePg70 ⟨i-4480,by omega⟩
              rw [show 4480+(i-4480)=i by omega] at h
              exact h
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
        · by_cases he74_76 : i<4864
          · by_cases he74_75 : i<4800
            · have h := routePg74 ⟨i-4736,by omega⟩
              rw [show 4736+(i-4736)=i by omega] at h
              exact h
            · have h := routePg75 ⟨i-4800,by omega⟩
              rw [show 4800+(i-4800)=i by omega] at h
              exact h
          · by_cases he76_77 : i<4928
            · have h := routePg76 ⟨i-4864,by omega⟩
              rw [show 4864+(i-4864)=i by omega] at h
              exact h
            · by_cases he77_78 : i<4992
              · have h := routePg77 ⟨i-4928,by omega⟩
                rw [show 4928+(i-4928)=i by omega] at h
                exact h
              · have h := routePg78 ⟨i-4992,by omega⟩
                rw [show 4992+(i-4992)=i by omega] at h
                exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<5010 → wantedMask (newAt (0+i.val))=get4 s21 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<5010 → wantedMask (newAt (64+i.val))=get4 s21 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<5010 → wantedMask (newAt (128+i.val))=get4 s21 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<5010 → wantedMask (newAt (192+i.val))=get4 s21 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<5010 → wantedMask (newAt (256+i.val))=get4 s21 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<5010 → wantedMask (newAt (320+i.val))=get4 s21 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<5010 → wantedMask (newAt (384+i.val))=get4 s21 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<5010 → wantedMask (newAt (448+i.val))=get4 s21 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<5010 → wantedMask (newAt (512+i.val))=get4 s21 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<5010 → wantedMask (newAt (576+i.val))=get4 s21 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<5010 → wantedMask (newAt (640+i.val))=get4 s21 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<5010 → wantedMask (newAt (704+i.val))=get4 s21 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<5010 → wantedMask (newAt (768+i.val))=get4 s21 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<5010 → wantedMask (newAt (832+i.val))=get4 s21 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<5010 → wantedMask (newAt (896+i.val))=get4 s21 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<5010 → wantedMask (newAt (960+i.val))=get4 s21 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<5010 → wantedMask (newAt (1024+i.val))=get4 s21 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 42, newAt (1088+i.val)<5010 → wantedMask (newAt (1088+i.val))=get4 s21 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1130) : newAt i<5010 → wantedMask (newAt i)=get4 s21 i := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
