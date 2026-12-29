import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
  let v : Nat := (if page < 10 then (if page < 5 then (if page < 2 then (if page < 1 then 0x41980fa03ec0fd1d4c74c0c9031f0c844e70c7832213a109041281df07781fd07f01fb41c504906b41ae06c41b0143106505b416e05c0194142c5091420190412013b04f441e40f441c03dc0f803e411d107441b106811904d01ab04e013707e01f903d41f707d41f4070017d054c104 else 0x1f6c4ed1f7096f429d09541dd04f1d10410109842510a0423431909441383f10fc83f5434906840f83330cd0335248c3290c943260c9c875429509341d504d1d0c1e4078c2050820207080d0c4424904c06cc1b406d906705c41721fc819b06687ee4245073412c13f05001410509083) else (if page < 3 then 0x834210082d135421d06a40fcab02a9d11444310ef42a509741e50511a706b1246c9e21ab891729546af24609e0299c6b024649e1295069023fc68d273868e23eca411a3c8fd27345c421ec5c11708a40170c879437d0a842590501f944fe13f44fb13f050f14407f413b87dd13ac4ec else (if page < 4 then 0x43d50af427107d415c6a91aa06a72e2cb8d2f68b891a446922d8cb652d7cbe72d8916d458513943610c02bf057017285c91720be542b905613fd1604571138435d0bf41b90432b0049713d04f2456d14544dd0ff43590be422506d4109136435506c4104abf0cc432f084c212083c20e else 0x464518e460d175449d11c444d10a43ed0eb43450b542890814174a5c2ff8a632988a602978a5d2fed1682f84a442918a482fa8bec460505b27749d92f78bdd27509d543a10ce416891424449102e48b692424c8b457d13c2bf482122010591f9916f2b047e11d1516e458d13b423106f))) else (if page < 7 then (if page < 6 then 0x3ab0d6b3aac7343a886ab3818e4a39cce483a00e043924e711a046821a106833990e6116d05ba16e05b73738e62140cdb2398cdb036bcdae36b4e5c396cdac13784e41388e3a3598e310fdc3f838941b906f4d9d367017a051814729dca7829eca7929f0a7e29e8a7d29fca804669197 else 0x2a34a8f3a18ef43a08e843bc8f213a14ef339dcee83b94f1f28e4a3e28ece6839b0e503b1cf073c34e4f3b18f06270c9c727189c538fceb725909683c0cef13824ec23b7c8f023c48f423cc8f221b487321bcea636e4ed636e0ed23b3cdb53b387d31f3cea136287481d24d6f3ad8d6e) else (if page < 8 then 0x2f50e573954fa22f10b862e14f553dc4e123df8f533d48f6f3db8de32d4cb732df4b772dd8f4a2de4f463d14b7c2decf483d1cafe2bd0dc02be4dbf36f8af636f0f623d84ab82adcabe2ad8abd2af0d733d24aba2ae4f3f3a38a862a2ca822a38a832a20a902a10a892a30a912a14a8a else (if page < 9 then 0x3444f253c98f283eecfeb3434d0b3428d0933c0f133e9cf123c50fa63ea4fde33b0f0c3330cc8332ccca3be0ef53bd8efc3e24ef73bf4ef93e18efb3e20fe83bbceee3bb4f793b34ecb31b0c3d3104c4030fcc033008e8a3a1cf813a20f833a34e893e10f803a2cbf02fccbf139e8fb4 else 0x3d80adb3cf8a963ccca7034f0d3934a4d17343ccf733bccd03290c9a323cc85311cc092ff4be02e4ca6d2964a4a27a49d625d8928247890b220c7fa1f9075b1ad069b172c51a13d442f0cc82143cd0f353ce0f363ce4f3b3cdcf3a3cf4d3334c8d3134c0d2f3ca4d253490d233484d22)))) else (if page < 15 then (if page < 12 then (if page < 11 then 0x2f40b0029009001cc060017c05e019405d0170064016c06301680590160057015805501500620138053013404c014804b014404a01240460110050010c04200ec03a010404000e003500fc03203a40e403780d903440f0031c0bc02bc0a3026008f0200072018404f00f919b3df0b57 else 0x3240bb02e80b903000b802dc0bf02d80be02b80ac02cc0ab02a80b202a40b102a00a2029c0a1029809f029409e025c09c0258095023808d0230093022c08a02480890244088021c086021407f01f808401f407b020807a01dc07601bc06e01b407401b006b01a40ea03680d203200f1) else (if page < 13 then 0x49f927b49e5276473d2721cdd27149bd26e46f050649ad1b20fe926646981be468814a3300cba32cccac3070ba928649a5234484f1eb4719198459612fcce7330c3d72ef872e0bd80dd03b40d803a00d703880d6033c0ce03540cd03b00e703840dc03500cb030c0c203280eb03980db else (if page < 14 then 0x46b91ad4b903384b852e0468d2df4b7817946811a14b74100467c01534ed2dc4b6d2d94930ca04b492d14b352cc4b212c748cd2c230112bd4ae12b248752ac2e212124844ad948252082a5529c4a6d2974808a6547f92934a44a5347d91f547d09df4a2528847a492247952834788916 else 0x4ccd2234cc93312f15221488132f487d32e2e55219486132b4ca8b56485532848513272bfd20d48313234c88ac34c6531847e13144c4ca3f47bd30f4c389cb4c29309477d3054c108f847713004bfc87447552fb4be87d447291c91ad91c04bcd2f21a251bd4bb92ed16f11b74ba52e8))) else (if page < 17 then (if page < 16 then 0x33a4bee2f443372facbce2f2417403f8c6a03300c102d40b4060c06700c0019005c3ed03bc06600bc0180058d384d40d284d3cd0e495134d33452504d2924f4d24ccf49113464d14c8748f93424d04c6d48ed23a4cf933d4cf0c4848dd33b4ce9339311522a4cdd2294cd93352f8d224 else 0x3e90e1d3e6cf983e58ddf3ddcf723dc0d3e352cf9a3de0f733d70f573d44e9b3a64e983870e1a3860dbb36ccdb1366cd713554e1b36acd583508d40249ccdb334ccd21fe0c8c1d5cab41d64ab31d60ab23240c791ad4c8d31d4c723154c4b312451914585182fa05172f9842b10b442c) else (if page < 18 then 0x491523f498d24d34f4fe40cd919e4c7931d3c14ff53fd0ff33b78edd3fa4edc3f94ebc3afcf503af8f4f3af4f4e3aa4fce3f30fca3a58e9f3a78fea3f74fda3a70fcd3f2cfc939c0e6d3da8e6f3edce6e3ecce473d34fa53d30e453e8cf4b3e84e2d3e70f99385ce20387cfba3878fa8 else (if page < 19 then 0x13dc4f63794cc43c5c69a3318ca12984d26000065e1aa86a22414deb10301981a8c2021a84f181a30e160990b8019701e50028b6e296ce1507e8fd529d8cce3f4cb6a3f50b613f4086c4670bc1297cfcf3884d3f2df8a753f48b5831dc0102210fd134d49742d9cfd649892614975255 else 0x4d4450013e0dec)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 10 then (if page < 5 then (if page < 2 then (if page < 1 then 0x1c80d80140bf21c5c12436a80f60128d2f0374b732374006364906740e409404a404700880e001bc7b33a3c10b02340430450127007c01900e8042410cb192ae001800f406a0150969058403902b0e9000f00210430f6c06c016723880000074065014c109016c01e089096134e86d1 else 0x3381064ec00521bcc125022c04f01a071901b4e844ec0100258811a01d407303880d001dc16a039c09901140e34ec13b04ec011104ec28a008c7b4047c12204a0dac01300da043457d054c09201ad3b04ec004b0428041124808c1bd01690448b2501b8162049809b4ec00cc0118070) else (if page < 3 then 0x4ec13b04ec095e01253b004540fb01a409301200bc09613b002753b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec00bd4ec008e04080714ec005c25b05bf011062b04c80f9177cda931b53b04ec0152059090f25900e14ec096001d014b059807605953b04ec0087 else (if page < 4 then 0x4ec13b04ec13b04ec13b04ec13b04ec13b04ec13b01bdd3b04ec01684ec13b002680404ec015a4ec003e02f93b04ec003f4ec13b000813b04ec13b01bd808a4ec09634ec006c4ec13b04ec13b04ec01104ec0efb057d3b004f53b04ec13b025a93b002453b04ec009e4ec13b000ed3b0 else 0x4ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b0))) else (if page < 7 then (if page < 6 then 0x4ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec0f924ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b0 else 0x4ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b0) else (if page < 8 then 0x4ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b0 else (if page < 9 then 0x4ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b0 else 0x4ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b0)))) else (if page < 15 then (if page < 12 then (if page < 11 then 0x4ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b0 else 0x4ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b0) else (if page < 13 then 0x4ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b0 else (if page < 14 then 0x4ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b0 else 0x4ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b0))) else (if page < 17 then (if page < 16 then 0x4ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b0 else 0x4ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b0) else (if page < 18 then 0x4ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b0 else (if page < 19 then 0x4ec13b04ec0db94ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b034b93b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b04ec13b0 else 0x13b04ec13b04ec13b0)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 10 then (if page < 5 then (if page < 2 then (if page < 1 then (0x12708bc9814c03601700a004e02200349814c06601700a004e02200349814c06601b00b804e0220036701b80bc04fb80bc052027c20410108046080840320118202100e80460808403a0198403a019008c1010807c0230404201f00cc7c23b1f088c7813c05e01f008003e01a00747813c05e01f008003e0160075f00f805c01ff807c02e00ff806c02e00f8e84663a1118e027007802000e806802800c8e02700b802000e806802800c8e02700b803c010007403400c8e02700b803c010007402800cba03d00e806e361178d026807401e00e006c02400a8d02680b401e00e006c02400a8d02680b403a00f006c02400ab601f00d802ed80ec03a01bb601f00e806fb00f8074037f00e806c01719088c60130058010006402c01400446013005801c00800320140045901c806402f17087f203700c805e2c09602b0078030017009001a2c09602b00d8030017009001a2c09602b00d803c017009001ab807c02e007ae03700c805eb807c032017dc03e01900bfc032017003c40120030010004401c00c004440120050018008002200e006440120050018008002200e004440120050018008002200c00451018804401f4409e011007c3811c04e017007801e00a0034f017804401f3c03e011007de01f008803ed00e804401bd008803401748064022009c8044012007,0xf510f3b0ed70e730e0f0de10db40d860d580d2a0cfc0ccf0ca10c730c5d0c470be30b7f0b510b240af80ae20acc0a680a0409a0093c090e08f80894083007cc079e07700742071506e906d3066f060b05dd05c7059a053604d2046e0440041203e403b7038b032702c3025f01fb01cd019f013b010d00df00b200850059002c0000) else (0x8203901a80a6080e406e0198203901b80a6080e406e0359b847e6e11d9b84666e1119b02d80ec03e01c00dc0640269b02d80ec03e01c00dc04c016ee037013805ff01b809c02fdc06e03300bee033013805e6a1299a84766a1119a01d007803801a80c80480149a02d007803801a80c80480149a02d00e803c01c00d40480149984ae6611799843e640b203900d8068033011004a640b203900e8068033011004a640b203900e806c033011004bb01b80d4067c4082031008c101880a40230406202d008c101880bc0230406202f016cbc23f2f08ecbc2332f088cb815c06e01f00c005e02a0134b815c06e01f00c005e02a0074b815c06e01f00c005e0260076f017809c01fbc05e02b007fe02f015803ef015809c01f2d094cb423b2d088cb015803c01800b40540240064b015806c01800b40540240064b015806c01e00c005a0240064ac22f2a05501a805c02c01580880152a05501a807402c0158088015ac07602f015f602d015802ef01680ac017d80bc05a02b948476521199484465006801c00c00520260120022500a801c00c00520260120022500a803400c00520260120022500a803400e006002901200224e11b,0xda00d720d440d160ce80cd20cbc0ca60c900c2c0bc80b9a0b6d0b3f0b120afc0ae60ad00a6c0a0809a4098e0978096208fe089a0836080907db07ad077f07510723070d06f706e106cb06670603059f05710543051604e904d304bd04a7044303df037b03650301029d026f0242021501e801d201bc01a6014200de007a00160000)) else (if page < 3 then (0x17c09e047007e7813c09600f9e04b023803e96147a3846e8e117a3843f1c0ce057023e702b813c08f4109dd0426f41097d0423f4108ed0423341088d0010004101f00f0070030010608204082021c104081040638208102080e704082039010e08104072031c1040810407b8204101e80870408203d018e0810407a039c1040810407f8204101f80870408203f018e0810407e039c102080fc07bfc08203f00fff02080fc05f0407e02f00fff02080fc06f0407e03700fc101f80dc05ffc08203f01dc101f80ec03f0407e03b017c101f80ec06ff408203d00efd02080f405b0407a02d00ec101e80d403bf408203d01dc101e80ec03b0407a03b016cec25b3b08fcec23b3b088ce817407a01f00f00760320154e817407a01f00f007603200d4e817407a01f00f007602a00d4e817407a01e00ec06402a00d4e817407a01f00ec06402a00d76033015806fd01d80ac037e80ec06602bf204101c8067c8104072029820390148066080e406a019,0xb690b3b0b0c0ade0ac80ab20a9c0a860a570a290a1309fd09e709d109bb09a5098f092b08fc08cd089e086f0840081107e207b307840755072606f706c80699066b063d060f05e105b305850557052904fb04cd049f04710443041503e703b9038b0375035f0349033302cf026b020701a3013f011200e500b8008a005c002e0000) else (if page < 4 then (0xb084bec211fb08476c2119b08446c00e004001840bc05c02c0082c00e004001840bc05c0280082c00e004001840bc0580280082040c2059028c081840ba0518103081740b3840ba059028df02b813c03f7c0b604f00fff02f816c09ffc0c205f027e102f815c09ffc0c205f02de102f816c09f5d0acd742a75d0a3d742575d093d701b807c03001740b40540265701b807c02e81680a804c00e7d030817403bf40ba05b00ee102e816c03bf40c205d02dd6c23f5b088d681b407a02f01700b604a00d5642a7590a8d6428f59095d6424f5908bd6421f5806c01e00c005902b01500915806c01e00b205602a0120031e40c205900ce102c815c033530a8d4c297530a3d4c26753095d4c24f5308dd4c22f53087d4428f51095d4422f51087d401a0070030014409c04c024710308144023840a204f008e781bc09e00fcf02f813c01f9e04f023803f7813c08e00f,0xa6c0a560a400a2a0a1409fe099a093608d208a308740845081707e907bb078d075f0731070306d506bf06a90693067d06670603059f05710543051504e704d104bb04570441042b041503ff03e903d303bd035902f502c702990283026d02570241022b021501ff01e901d301bd01a70191017b011700e900bb008c005d002e0000) else (0x2fe16bbf859efe161bf856efe141bf84eefe137bf84d6fe12fbf84b6fe129bf847efe11dbf8466fe111bf02000fe07a03b01b80bc03ebf03f810007f03d01d80dc05ebf03f810007f03d01d80dc03ebf03f810007f03d01d80bc03ebf03f810007f03d01b80bc03ebf03f810007f03b01b80bc03ebf03f80fe07a03b01b80bc03efa07b03a8176f6153bd03e80fc07c03d81c80d405af606b02d80eff81ec0b603bfe07b03580eff81ec0d605bfe07d03d816ef2161bc8446f00f804001e40ec07403400e2f00f804001e40ec06802c00e2040f206902cf903b81a40b3fc0ee06701bff03c81dc06f71096dc425371088dc01e008003881b80d80680185c01e008003881b80d80500185c01e008003881b80d00500184081c40da051fe06f033813ff81bc0d602ffe07103781aeda151b6851ed80ec03e01c00da06a0320132d80ec03e01c00da06402600b3881b40d602db58446d40ea03d01b80d806b02500aad2159b403a00f007003481980c8048e206903380a6cc0e603b01b80d0067023009ac6159b1854ec6147b1846ec6117,0xc7e0c680c520c3c0c260c100bfa0be40bce0bb80ba20b8c0b760b600b4a0b340ad00a6c0a0809a4094008dc0878084a083407d007a207740746071806ea06d406be065a05f605c70599056b053d0527051104fb0497043303cf03a0037203440316030002ea0286022201f401de017a0164010000d2006e00580042002c00160000)))) else (if page < 7 then (if page < 6 then (0x1ce0af054829ebc1520a7043db82bc1520a7e405602a014a0a20420092d415a0a9052f0028413c09c04c0240041c20c10508247841820a104cf0830414209dc10508274133c20c1050827f0414209f048e0828413e099c1050827c13b7c0a004f826812c08e00f6f028013e09a04b023803dbc0be050027c12c08e00f6f02f813e09a04b023803dbe0bf04f826f7c14209f04dde028013a09a04a0230039b80bc050027413409400e6e02f014009d04d0230039b80bc050027412808c00e4e826c12a08dbf05d827c137b40ba04e026c12408a00d6d82ec13608bdb05d827c137b609f04d822eec13e09b045ed827413608bbb04e826c117b609f04e826eec13e09d04dcf827413608bb8050026412c0940440063601700a004c8258128018d805c028013209604400635c16e09f04beb827c12e087d704f826412fa809c04c025412408400a6a02d013009504902100296a09d04c8256b0138090046822810800ccc056027012008d04200333413a08d045d6827411a08bca055026811c08c045802b201300900448218108008c805402401120860420022040e2061020c081e40c20418103c81c40830207d0308106040fa071020c081f40f20418103f81840830207f0388106040fe079020c081fc0fa041bf85f6fe171,0xec10e920e630e340dde0daf0d590d2a0cfb0ccc0c9d0c6e0c3f0c100be10b8b0b350adf0a890a5a0a2b09d5097f092908d308a40875081f07f007c1079207630734070506d606a70678062205cc05760547051804e90493043d040e03b803620333030402ae0258020201d301a401750146011700e800b9008a005b002c00160000) else (0x6082fc172041c105f82f4083fe0c105f827ffc1820bf057e082fc15e09fc105f82dc13f820bf05b82bffc1820bf05de082fc17609fc105f82ec15ffa0c105e8277f41820bd056e082f416a0adfd06082f41777c0bc05d82c815409a01d7d02f81780bb05902a8075f40be05e02ec15409a01d7d82ec15609bfb05e82ec137f20c105c8267e41820b9054fc83041720b5f906082e416f820b905b8267041720b7054e082e416e0b5be05c02dc1640a604b00dbd817c0b805b82c812c036f605f02e016e0a604b00dbd817c0b7059029812c036f705b829c12f720b7059829ef01700b50590290128034f405e02e016a0b204a00d2ec16e0b5059f883041620afc105882bc123820b105782a7041620af056df02c015e0aa053023805ddc0b005782a814c08e0177702f81600af055023805ddc0be05802bc14c08e0177702f815e0aa053023805d780b005682a814808c0167602f01600ad0550290059d80bc05802b414808c0167682b41560a5eb05782ac117d60bb05782aeec15e0ab045f582ec15a0abeb05782b41575e0ad055822eec15e0ad055f402e01600a90530290051d00b805802a414c0880147482a414e0a5a90538294113cc0b6054029c1440860137302d815c0a7051021804dce0af053821f9c16e0af053db82bc14e087,0xef30ec40e950e660e370e080dd90daa0d7b0d4c0d1d0cee0cbf0c900c610c0b0bb50b5f0b300b010ad20aa30a740a450a1609e709b80962090c08b608600831080207ac0756072706f806c9069a066b061505bf0569051304bd0467041103bb038c035d032e02ff02d002a10272024301ed01970168013900e3008d005e002f0000)) else (if page < 8 then (0x3801b20d606a0320130058f90708364133c20d906b8267e41c20d906bfb03781b00d706302580ade00e006883381900900287803801a20cc06402400a1e20e10688327c41c20d1066f0834419e091f1070834419fe20d10678327841a20cf064f8834419e0cde1068833c19bdc0de068033c1940c60477703781a00cf065023809dde0cf047813fbc1be0cf027f7833c18e04fdf067831c09fde0df067831f7c19e0cb027f7833c1960c7df067832c18fde0d1067813f7c1a20cf027f7834419e0c7df068833c18fd80dc068033419408c02667832c11604beb067832c117b60cf065812f6c19e0cb045f5833419608bcf066832c0979e0cd065822fac19e0cd065ed833c19a0cbe7063821c08fae0c7043811f9c1ae0c7023e7831c10e047e7067831c08fae0cf063811f5c19e0c7043f3835c19e0c7d7064831c08f9e0c9063811f5c19e0c9063c001820be05e02e01600a0808304142041808304162041c105882840830106082e4083820b90508107041720b1020c041820bd020e082f4142041c105e82c4083820bd05c8106020c105f81070417e0a1020e082fc162041,0xcfe0ca80c790c4a0c1b0bc50b6f0b190aea0abb0a8c0a5d0a2e09ff09d009a1094b08f508c6089708680839080a07db07ac077d074e071f06f006c1066b063c060d05de05af05800551052204f304c4049504660437040803d903aa037b034c031d02ee02bf02680238020801d901a9017a014b011b00ec00bd008e005e002f0000) else (if page < 9 then (0x1fc0fb07903a81b40ba03d7f83ec1b60bbfd07d83ac177fe0fd07d82effc1fa0fb06dff83f41f60eb8003e41ec0f407403600f10007c83d81e80d805c01e2000f907b03a01b00b803c4001f20f40740360170078f807b83c81cc0d605b01dbfc1ee0d705bff83dc1ce0d7f907b835c16ff20f707382dfe41ee0e706bff83e41ee0d7ff07c83dc1cff80f507903901a80b403a7e83e41ea0b58003c41dc0ec07402c00e1e20ee07603a01a00b00384001e20ee07603401600708003c41dc0e806802c00e1fe0ef06782bfbc1ce0cf057f783ac19e0afff07783ac15ffe0ef075833fc41de0cf057ff83c41de0aff1077839c15fe20ef073833fc41de0eb057f883bc1d60cfff07883bc1d7fa0f107682b7f41da0eb056f883b41d60adf107683ac19bf20f107482a7c41d20e7054fb03b81d00e706302980cdc20de06e03601a00a00304001c20de06e03601400608003841bc0dc06802800c10007083781b00d00500183f81c00df06d035819c05efe070037c1b40d604f017bfc1be0cf04fef835c19e09fff06f835c19fbe0db067827ffc1be0db067ff83841be09fe106f833c13ffe0e106f833f841be0d7067f0837c1b609fe006e83681a80cc04e0173f01c00dd06d035013805cfc06e83681a80cc04e0173841ba0cd04efe83841ba0db,0xefd0ea70e780e490e1a0deb0dbc0d650d0e0cb70c600c0a0bdb0bac0b7d0b4e0b1f0af00ac10a6b0a3c09e5098f093808e108b208830854082507f607c707980769073a070b06dc06ad067e064f062005f105c20593053d04e70490043903e2038c0336030702d802a9027a024b021c01ed01be018f0160010a00b4005e002f0000) else (0x3960cae5812b8e0c6e3811b820c0e0810202081ff03ffe81f7ec0f7f2079f703bfa81d7c40e3de06fed036f581afa40d3c2061df02fee8177640b3a2051bf01fde80f6ec07772039b701bda80d6cc06762031af017d680b6ac05752029a7013d080867c03f3a01d9b00dcc80665c02f220118f007c041e20e1060c041f20e1060c041f20f1060c041fa0e1060c041fa0f1060c041fa0f9060c041fe0e1060c041fe0f1060c041fe0fd060c001fe0fa07b03b817c07e8003fc1f40f606f02f80fd0007f83e81dc0de05f01fa000ff07b03b81bc0be03f7f83e81ec0ee06f02f80fd0007e83e81e80ec06e02f2000fd07d03d01d80bc03e4001fa0fa07a037017807c8003f41f40ec06e02f00f9fa0fa07a03b01b80bc03e4001fa0f4076037017807c,0x90e08f808e208cc08b608a0088a0874085f084a08350820080b07f607e107cc07b707a2078d07780763074e07390724070f06fa06e506d006bb06a60691067c06670652063d0628061305fe05e905d405bf05aa05950580056b053b050b04db04ab047b044b041b03eb03bb0364030d02b6025f020901b2015b010400ad00570000))))) else (if page < 15 then (if page < 12 then (if page < 11 then (0x67028c09c005ba05180e800b6c0a301b0016b814602e002d4028c050005fe04f01f803c005fc04f01f003c005f804f01e003c005f304f007800b3c07300f0017c013c07000f00179413c01e002f002780c001e002ea827803c005ce04f013803c005ba04f00e803c005b604f00d803c005b404f00d003c005ae04f00b803c005ac04f00b003c005a804f00a003c005a304f007800bfc09c03f007000be609c00e0016700e601c002f802700e001c002f28270038005e004e0180038005d504e007000b9c09c027007000b7409c01d007000b5c09c017007000b5009c014007000b4609c00e00167813801e00e0017cc130018002cc01cc030005f004c01c0030005e504c006000baa09800c00173813004e00c0016b813002e00c00168c130018002cf026003c018002ff024c0fc005fc04981f000bf009303c00164c0e6005f004981c000bca093002f0024c0c0005ce049813800b7409301d0016d8126036002da024c068005ae04980b800b580930160016a0126028002cf024c03c0059c049807000b3009300c00178c1c0e7833b9e04e,0xc930c640c350c060bd70ba80b6c0b300af40ac50a960a5a0a2b09ef09c009840948090c08d008940858081c07ed07b107820753071706e806ac067d0641060505c9058d055e052204f304c404880459042a03ee03b203830347031802e902ba029802690247021801e901ba018b015c012d00fe00cf00a000710042002c00160000) else (0xe006a818000bfc0ce03f013800bf80ce03e013800bf00ce03c013800be60ce0270017380e604e002f803380e004e002f2833809c005e0067018009c005d5067013800bfc0ba03f00e800bf00ba03c00e800be60ba01d0016e80e603a002f802e80e003a002f282e8074005e005d0180074005d505d00e800b9c0ba02700e800bfc0b603f00d800be60b601b0016d80e6036002f282d806c005e005b018006c005d505b00d800b9c0b602700d800bfc0b403f00d000be60b401a0016d00e6034002e702d009c034002ff02b80fc02e002fe02b80f802e002fc02b80f002e002f982b805c005ae03980b800be00ae03800b800bca0ae01700178015c06001700175415c02e002e702b809c02e002dd02b807402e002db02b806c02e002da02b806802e002ff02b00fc02c002fe02b00f802c002f982b0058005ac03980b000bc00ac03000b000baa0ac01600173815804e0160016b815802e0160017cc150028002d401cc050005f005401c0050005e00540180050005d505400a000b9c0a802700a000b740a801d00a000b5c0a801700a000bfc0a303f00168c0e6005f005181c000bc00a3030001754146005,0xd600d310cf50cb90c7d0c4e0c1f0be30bb40b780b490b0d0ad10aa20a730a370a0809cc099d0961092508f608c70898085c082d07f107b507860757071b06df06a306670638060905cd059e0562053304f704bb047f0443040703cb039c036d0331030202c6028a025b022c01f001b401850149010d00d100a20080005100220000)) else (if page < 13 then (0xd906a3af0d2f5019ee94337cf064e225cd8647120290049930c4f22187e242ffc384370d02680357f0baeea16a88561404a0052d4160d802ab106c1808c006554209820110008fe07803940fc070fc07803940f8070f807803940f0070f007281cc0e1e00e507001c00c1e00e50380157c01ca0ba03800ebc01ca0b603800dbc01ca0ae03800bbc01ca0ac03800b3c01ca0a803800a3c01ca070011f8039413c07000f78039413807000e78039413007000c72824c0e7e00e504981c3c01ca070009f2824c0abca093011f803941200700087f03e00fc078002ff03cc0fc005fe03f01cc00bf80f303e0017f00f8073002fc03cc0f0005f803c01cc00bf80f003e01c000bf00f003c01c000be60f00380017c00e6070002ff03940fc005fc07281f000bf00e503c0017940e6005f007281c000be60e00300017800e6060002f803800e0060002f283800c0005fe06a81f800bf80d503e0017540e6005,0xae40acd0ab60a9f0a880a640a4d0a290a1209fb09e409cd09a90992096e094a0933090f08eb08d408b00874083807fc07cd07910762072606ea06ae06720636060705cb058f05530531050204d304b1048f0453041703e803b9038a035b032c02fd02c102850256022701f801c9019a01780149011a00eb00af0080005100220000) else (if page < 14 then (0x15f8ad2213af8567109d7c2b4c240920095682aad662a9d5429f882eaa1506a914fe0a045002aa014ac40f4f840f4f8a5703021800d4a840b0202100094004001013f89d73a89af35898730895a26f9b81dc06e95c49b95849993448793048590c4739084718e445d12fc7022ecbc0de02f45c224c4821ac34210c202058946101036500680142060fdc4970287ea24b92819404afd87c2247fd07be24791818c046f8079bef0f2fcc1dcf943b511fc7c0be01f7703a311ef703a5ed07431e02f0079d20e3c473d10e34473d00e2c4731c02e0071c70def8c1bcf14375119c640b20196f4365118ef0365dd06be2318c0160030,0x7990774074f0737071306fb06e306be06a6068e066a0645062d061505f105d905b505910579056105490524050004e804d004b804a004880470044b0433040f03f703df03c703a2038a03660341031c02f802d402b0028c0275025e0247022301ff01db01c401ad018901650141011d00f900e200cb00a70083005f004800240000) else (0xdb86c9db46c512beda363ed8362cac0d602b6c83598957631ac44abb18d67b10d5e255d886b19501a8054d6469d127eb034d893f581a77571a6e4e067013b4e1a1c49ba70d13a68d0a24dd3468793019804cd10673124e8633889274319cf4219c64806401232e19272d191f2418cc477920c6b918c671d02e80758d0c3e237c68621c6461f8d816c036c4060dc3c60bc185f7117e0c2fce0a2fbc5c0ae0175f82f188b6fc1796fb178e2c05600b2f2173c453790ba3788b9f1402a0051740b76223b9c5b9111c440a20115ba2d2887edd169edc16961e04f007ad3164443b698b27690b230e0270039648afa219b2457fb2057d,0x7a007880763074b0733070f06ea06c506ad06880670064c0627060205ea05d205ae05890571054c0534051004eb04c604ae04960472045a0442041d040503ed03c903a4038c037403500338032002fb02e302cb02a70282026a0252022e020901f101d901b50190016b01470122010a00f200ce00a9009100790055003000180000)))) else (if page < 17 then (if page < 16 then (0x3cc0e7b605bd702bd480e405a02b0150025cc0b7cc0af6c0af4a035016809c04c025802a8c06602b013809004700372819728016a80166801648016b006802e5002d400ba0059002c9804e1400b180166005b002f002cfc0fe03f7923bfcf80fc03e77e3b5cf00f803c76a3aa89cfb51d5e7207901cbab1d044e3d58e87d50e7e271ea87419c01e0070e8472d135f42397f40396cd40ea03572e38c899f971c6f961c6666073019b8d1c144cbc60e06265e30705e2c703e287019901c8064e086ef130f04378f02377f00376cc00e00306f036d896f781b77771b644b7bb8db7bb0db32d03680b5b70d8e257,0x75e07490734071f06d506c106ad0699064205eb05d605c205ae059a05860566055305410530051f050a04f504e204d004bf04af048b0473044f0437041303ee03d603b2038d037503500338031402ef02d702bf029b0276025e0246022201fd01d801c001a80190016c0147012f011700ff00db00b6009e00790061004900250000) else (0xdb06bea824fcc1abb60d5d706aee833411bda0dd066f6834419bba0d1066f203501980c8042728217941abca0cdd5066f28327541939a0c9b3051d5828e9c147660939b049ca824f2c15608bcb04d822eac13608b9b046822f1c14e087a7044821e8c1272608b8b043c582161c10bcc067ec0e7dc0e7d40e7bc0d602bf606f035e7023809fb819c08fbc0ce027de067023e9033809f4819c08fd606be7033d880e406a0330190045cc0d7cc0cfac0cfcc0cbac0cb9c0cbec0b601bb604b00ddf02d806fd817c0b7740b601bf605d02dd7023805ef815c02f640ae017,0x6e006cb06b606a1068c067706550633061105ef05b3059e05890574055f054a05350520050b04f604e104cc04b704a20480045e043c041a03f803d603c103ac03970382036d035903450331031d02fc02db02ba02990278025702360215020001eb01a1018d017901650151013d0129010800e700c600a500840063004200210000)) else (if page < 18 then (0xe5e26be362679fe28195e26fa2049022810c084e5e0f20755882a407f03d81980c805602a0088025ce0e367232ee7032df982cfec1e7ee0f3f5079fd83ac157de0eb055fd83bc1d7da0eb055f783b41d7ce0c7053fb839c14fee0e7063f7839c14fde0e7063f4839c14fd20e7063f28297d41cbda0e5e9072f903a81cc0e405179828fac147e60ebf3073f5839f94147e60e5eb072f38397ec1b609bdb065826fec1b60cbdf06d826fec1be0dbdd06d826f7c1ba0dbf706b825fdc1ae0c7f706f835f7c1ae0c7d906b825fdc1b20d7d906b831f7c1b20d7d504afa8357741abe40da06b0350125e6093db049f9836f5c127e60d7,0x7a00788077007580740070406df0661064b0633061b060605f105dc05c705a505830561053f051d04fb04d904b7049504730451042f041a040503f003db039f038a03750360034b03360321030c02f702e202c0029e027c025a0238021601f401d201b0018e016c014a0128010600e400cf00ba00a500690054003f002a00150000) else (if page < 19 then (0xf007282f814007001f00ec03e01af007282b814007001f00ec03e01ae5067824812208ff007282fc14009a0384001f20e5070835c171f00f007282fc14007f038007fc01ca0d605001c2000fa07803941bc07e03801befc0f007281fc0fa07002f00fa7c08003e81ca0e106d81f3c01ca0e005001c3c01ca0de06b82f814009d038007ac00f007283801ae0700104fc2780b003941c00d703081780b80500208083a003940de04f017f2833c13e092047f803941c00de06b01c007c01f00b47c1e00e507003781ac07001f007c017a702c00e507002000c205e02c013c04105081809e01f007c001fc0f007283801ac07001f0082000f90728360171e00e506802c40e002100ff283841be0cf04978039416008e03800840212b081838e04ff0072837817c0a004d02380e001e9703c01ca0c105b82c015c070037010407c0310074b815c072037019007c03b01b80c005e0220090038009fc0f207803a81cc0e503f81bc09f7e07f02000fe07a03b013c07de40e106f835013e09282840c04f008803f9f1c541d40e69581fc0fc07c03c81e00ea07302fc09e041e820f207803940e1b101cbc7033813f8c83c81d40e6e3815c09f7381cb7e01ca0bc058022c059ca0e04b425602af4038a89684ac17e07f03a81cc08003f81e40dc05e01f57c072cb4256049d521030213a01b6449c1c0075039809fd00db269c2e7895843020a10303f81e00ea07303941820bf04901fc0fa079037013c083a70ce60e5d1052b12b09384462130274ac1c7067819e5a12b093838007203201500440120024e826c0be05d02d81600af04701e80ec03e01e00ec07003701900bb4d19c41cb2b83f81e40ea07303900fd7c07e02000fa07a03c81b00820359684ac07f02f813fa01c5c1d40e6f2627fefe27ded6279eae273,0x1494142413b41378132f12e51282124611e2117e112610ea107a10230f8a0f4b0f0f0e9f0e210da10d630cf20cb50c5f0c230bcd0b9c0b2c0a8709d50965090108b8087a084807bc077d07650742071006ed06d506890673064f059b0583055f053a04e103c503a003470316029701be0199014100d0009200600048003000180000) else (0x74036c9920c6624e10508181e00ea07303941ae0be050027813407002f016c09e03e00f803ab410007803941a00be057028011c08a0380178035e00e505f02c015e0a003800f803e01ae506782bc12408f,0x287015e00b9003c0000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1220 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<4945 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank) i else 0x100000000000000000000000002000000000000000000000000000000000001000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000044000000000000000000000000000000000000000000000000000000000000000000001046000800000400000014400000000010000480080004000000080004000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<4946 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<4946 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<4946 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<4946 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<4946 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<4946 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<4946 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<4946 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<4946 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<4946 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<4946 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<4946 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<4946 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<4946 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<4946 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<4946 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<4946 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<4946 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<4946 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 4, refAt (1216+i.val)<4946 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1220) : refAt i<4946 ∧ rawSeed i=rootMask (refAt i) := by
  by_cases he0_10 : i<640
  · by_cases he0_5 : i<320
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
        · by_cases he3_4 : i<256
          · have h := seedPg3 ⟨i-192,by omega⟩
            rw [show 192+(i-192)=i by omega] at h
            exact h
          · have h := seedPg4 ⟨i-256,by omega⟩
            rw [show 256+(i-256)=i by omega] at h
            exact h
    · by_cases he5_7 : i<448
      · by_cases he5_6 : i<384
        · have h := seedPg5 ⟨i-320,by omega⟩
          rw [show 320+(i-320)=i by omega] at h
          exact h
        · have h := seedPg6 ⟨i-384,by omega⟩
          rw [show 384+(i-384)=i by omega] at h
          exact h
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
  · by_cases he10_15 : i<960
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
        · by_cases he13_14 : i<896
          · have h := seedPg13 ⟨i-832,by omega⟩
            rw [show 832+(i-832)=i by omega] at h
            exact h
          · have h := seedPg14 ⟨i-896,by omega⟩
            rw [show 896+(i-896)=i by omega] at h
            exact h
    · by_cases he15_17 : i<1088
      · by_cases he15_16 : i<1024
        · have h := seedPg15 ⟨i-960,by omega⟩
          rw [show 960+(i-960)=i by omega] at h
          exact h
        · have h := seedPg16 ⟨i-1024,by omega⟩
          rw [show 1024+(i-1024)=i by omega] at h
          exact h
      · by_cases he17_18 : i<1152
        · have h := seedPg17 ⟨i-1088,by omega⟩
          rw [show 1088+(i-1088)=i by omega] at h
          exact h
        · by_cases he18_19 : i<1216
          · have h := seedPg18 ⟨i-1152,by omega⟩
            rw [show 1152+(i-1152)=i by omega] at h
            exact h
          · have h := seedPg19 ⟨i-1216,by omega⟩
            rw [show 1216+(i-1216)=i by omega] at h
            exact h
theorem seedOk (f : Nat → Bool) (h : ∀ j<4946, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1220) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<4946, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1220
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6d83df801b60f0a006d83c8801b60f36006d849e801b60f6a006d83dc801b60f86006d83e3801b60f96006d8483801b609a2006d81bf801b6070a006d84bb801b612ea006d83e6801b606e2006d81bc801b612fa064a8000c252c000309370000c1de4000308b10000c22cc000308b50000c24e4000309090000c1e74000307930000c1e24000309730000c21fc000307830000c25ac0003086b0000c183c000306e10000c1b8c000306350000c18dc000306f90000c22dc000306410000c1c5c000308690000c19340003076b0000c1e1c0003077b0000c1dcc000307650000c246c000308ef0000c1d2c000307450000c1cf4000307370000c1cc4000307290000c1c840003071b0000c1c4c0003070b0000c1c0c000306ff0000c1bdc000306f10000c1bac000306e70000c1bcc000309250000c1c140003075d0000c1df40003092f0000c1c7c000307270000c1cbc000307350000c1cec000307430000c1d24000308ed0000c2444000307670000c24640003091f0000c13dc000304f50000c2324000308c70000c18fc000300010036c0df400db037f0036c0e1400db02cd0036c0dec00db09770036c192c00db06570036c251400db06530036c24ec00db024b0036c247400db047f0244400060c6e0001849b8000611620001845980006116a0001849c800061212000183ce800060f26000183c3800060efa0001831a800060df20001845b800060c820001838b8000610d600018307800060dc2000183718000610d200018326800060ed6000183bd800060ee6000183b2800060eba00018497800060e3e00018393800060e5e0001839a800060e76000183a1800060e9200018476800061222000183b38000612320001848d8000611de000183a5800060e8a0001839e800060e6e00018398800060e5200018390800060e3600018389800060e1600018381800060dfe0001837b800060de20001837580006129a00018478800060a060001831f8000612c2000184a58000612e60001843f8000612d6000184a88000609b6000183bc80006123e0001827b8000609ea000184338000612d20001816f800060c7a000181568000611320001815880006055e0001831d8000611ee0001803680006058600018426800060c9600018000802e6084600b98214802e6094200b9826b81012000306490000c22c4000308b30000c18d4000306370000c1be4000308b70000c1904000307170000c21ac0003060f0000c1b84000306e30000c21a40003064d0000c1dac000308b50000c24e4000309090000c1e74000307930000c1e1c0003077b0000c1dcc000307650000c1d74000309370000c1df40003092f0000c1c7c000307270000c1cbc000307350000c1cec000307430000c1d24000308ed0000c2444000307670000c2464000307790000c247c000304f50000c04bc0003091b0000c23bc0003074b0000c1d140003073d0000c1cdc000307310000c1ca4000307210000c1c6c000307130000c1c2c000307030000c1bfc000306f70000c1bc4000306eb0000c1b940003094d0000c23c4000305030000c1b9c000306f30000c13dc000306510000c1fb4000304d30000c0f34000303ed0000c18bc0003093f0000c000401730979005cc191c01730963005cc030c01730947005cc02e4002d0979845b825e6116209798260825e6065209798196825e609720979819a80c221297063704a5c24dc129708b104a5c22cc129708b504a5c24e41297090904a5c1e741297079304a5c1e1c1297077d04a5c18d4129706f904a5c22dc1297064104a5c1c5c1297086b04a5c183c129706e104a5c1b8c1297086904a5c19341297076b04a5c1dec1297077304a5c1d941297075d04a5c24bc1297071f04a5c1c9c1297072f04a5c1cd41297073b04a5c1d0c1297074904a5c23b41297091104a5c1d9c1297091904a5c246c129708ef04a5c1d2c1297074504a5c1cf41297073704a5c1cc41297072904a5c1c841297071b04a5c1c4c1297070b04a5c1c0c129706ff04a5c1bdc129706f104a5c1bac1297094d04a5c23c41297050304a5c25ac1297095104a5c25e41297098704a5c18fc1297096104a54261e12f2098784b98261e0c6e0987849b8261e1162098784598261e116a0987849c8261e1212098783ce8261e0f26098783c38261e0efa0987831a8261e0df20987845b8261e0c820987838b8261e10d6098783078261e0dc2098783718261e10d2098783268261e0ed6098783bd8261e0ee6098783b28261e0eba098784978261e0e3e098783938261e0e5e0987839a8261e0e76098783a18261e0e92098784768261e1222098783b38261e12320987848d8261e11de098783a58261e0e8a0987839e8261e0e6e098783988261e0e52098783908261e0e36098783898261e0e16098783818261e0dfe0987837b8261e0de2098783758261e129a098784788261e0a06098784b58261e12a2098783bc8261e123e0987827b8261e09ea098783288261e0f7e098783c28261e0f22098783cd8261e127a098783da8261e0f72098783e18261e0f8e098783e58261e120e098784c38262602820989809c82626027a098983e6826260c9209898323826260936098982278262608d2048e84c3c24dc130f077904c3c22c4130f08b304c3c22d4130f093904c3c2424130f079d04c3c1e4c130f078904c3c25cc130f087f04c3c1e0c130f063504c3c18dc130f06f904c3c22dc130f064104c3c1c5c130f086b04c3c183c130f06e104c3c1b8c130f086904c3c1934130f076b04c3c1e1c130f077b04c3c1dcc130f076504c3c1d74130f077d04c3c24bc130f071f04c3c1c9c130f072f04c3c1cd4130f073b04c3c1d0c130f074904c3c23b4130f091104c3c1d9c130f091904c3c0794130f06e704c3c246c130f08ef04c3c1d2c130f074504c3c1cf4130f073704c3c1cc4130f072904c3c1c84130f071b04c3c1c4c130f070b04c3c1c0c130f06ff04c3c1bdc130f06f304c3c1bc4130f06eb04c3c2564130f04b504c3c25e4130d) (ReplayFast.packedGroup 3 0x71f005cc1c9c0173072f005cc1cd40173073b005cc1d0c01730749005cc23b401730911005cc1d9c01730919005cc1de40173091f005cc13d40173013304bf401b60002006d84a5801b60962006d84b9801b612d6006d8458801b61166006d831a801b60c6e006d837c801b6116e006d8320801b60e2e006d8435801b60c1e006d8370801b60dc6006d8434801b60c9a006d83b5801b6116a006d849c801b61212006d83ce801b60f26006d83c3801b60ef6006d83b9801b60eca006d83ae801b6126e006d83be801b6125e006d838f801b60e4e006d8397801b60e6a006d839d801b60e86006d83a4801b611da006d8488801b60ece006d848c801b60ef2006d848f801b609ee006d827a801b60ca2))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x6d005cc00040173094b005cc12c4017308b1005cc22cc01730635005cc18dc017306f9005cc22dc01730641005cc1c5c0173086b005cc183c017306e1005cc1b8c01730869005cc19340173076b005cc22d401730939005cc24240173079d005cc1e4c01730787005cc1dec01730773005cc1d940173075d005cc24dc0173077d005cc24bc0173) (ReplayFast.packedGroup 0 0x173))))
def a0 : List (Nat × Nat) := [(0,0xf007282800e001e), (54,0xf007282fc140070), (92,0xf007282800e003b), (1189,0xf00728280134070), (1212,0xee072830417c0b605782a811c086)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x384b58000e12a20003826d8000e123e0003827b8000e09ea000381fc8000e12ee000381ac8000e06ae000382118000e071e0003831d8000e0c86000382698000e07da000384c18000e00ce000383178000e0c8e000380308000e0186000380018005e00c60016805cc25cc0173096b005cc22d401730651005cc1efc017308b1005cc22cc01730937005cc1de401730785005cc1e440173079b005cc24f4017307b5005cc1ee4017307c3005cc1f1c017307cb005cc241c01730903005cc2324017308c5005cc1f34017300b90060c1f14018303f90060c117c08e500b984a5802e6125e00b9838f802e60e4e00b98397802e60e6a00b9839d802e610d200b98326802e60ed600b98458802e6116600b9845a802e6127200b98484802e60f3a00b983c9802e60f0e00b983bd802e60ee600b983b2802e6123600b98477802e60e9600b983a3802e6017200c183a0803060c6a00c1831b803060df200c1845b803060c8200c1838b8030610d600c18307803060dc200c18371803060eba00c1849b803060efa00c183a1803060e9200c1847680306122200c183b380306123200c183a2803060e7a00c1839b803060e6200c18394803060e4200c1838d803060e2600c18385803060e0600c1837f803060dee00c18378803060dd600c184a68030611e200c182818030612d600c184a88030612e600c18036803060ca200c183df803060ef200c183c2803060f2200c183cd80306127a00c183da803060f7200c183e1803060f8e00c183e580306120e00c183e680306055e00c181ad8030606ba00c1848f8030609ee00c18156803060caa00c183c48030610fe00c183c180306000200c180f2803060dce00c183798030612b200c182588030609ea00c1814680306038600c184c180306073600c1832380306099600c18158803060182012b809580cde02ce0337803480cde0c5e033784bd8253a02cf04b500b3c018402cf016700af40ac6119602b1846380ac6064a064480e1c22c4038708b300e1c18d40387063700e1c1be4038708b700e1c19040387071700e1c21ac0387060f00e1c1b84038706e300e1c21a40387064d00e1c1dac038708b500e1c24e40387090900e1c1e740387079300e1c1e1c0387077b00e1c1dcc0387076500e1c1d740387093700e1c1df40387092f00e1c1c7c0387072700e1c1cbc0387073500e1c1cec0387074300e1c1d24038708ed00e1c24440387076700e1c24640387077900e1c247c038704f500e1c13dc0387091b00e1c23bc0387074b00e1c1d1c038700b900e1c1d040387065100e1c1efc0387078500e1c1e440387079b00e1c24f4038707b500e1c1ee4038707c300e1c1f1c038707cb00e1c241c038707cd00e1c0ab40387065500e1c0a340387078900e1c25cc0387087f00e1c1e0c0387000100e1c0794038706e700e1c1d140387073d00e1c1cdc0387073100e1c1ca40387072100e1c1c6c0387071300e1c1c2c0387070300e1c1bfc038706f700e1c1bcc038706f100e1c1bac0387095900e1c12d40387094b00e1c12c4038704c300e1c070c056303370158c0ccc056303350158c18bc056306450158c190c056300690158c04ac056301050158c01840563016700af4070e116a01c3849c8070e0c6a01c3831b8070e0df201c3845b8070e0c8201c3838b8070e10d601c383078070e0dc201c383718070e10d201c383268070e0ed601c384588070e116601c384848070e0f3a01c383c98070e0f0e01c383bd8070e0ee601c383b28070e0eba01c3849b8070e0efa01c384978070e0e3e01c383938070e0e5e01c3839a8070e0e7601c383a18070e0e9201c384768070e122201c383b38070e123201c383238070e12c601c383bc8070e123e01c3827b8070e123601c384778070e0e9601c383a38070e017201c383a08070e0ca201c383df8070e0f0a01c383c88070e0f3601c3849e8070e0f6a01c383dc8070e0f8601c383e38070e0f9601c384838070e0f9a01c381568070e00da01c383c48070e12e601c3843f8070e0f0601c380008070e03ca01c383738070e0e8a01c3839e8070e0e6e01c383988070e0e5201c383908070e0e3601c383898070e0e1601c383818070e0dfe01c3837b8070e0de601c383788070e0dd601c384ac8070e096a01c384a58070e096201c384a68070e11e201c382818070e12d601c384a88070e09b601c3827a8070e10ce01c382618070e038602b1826980ac6079a02b181f680ac6091e02b1831780ac6112e02b1803480ac6084e02b1803080ac609ae02b1820280ac600c602b1805f80ac6057e02b1800c80ac6016a02b183f181bb2038708b100e1c22cc0387063500e1c18dc038706f900e1c22dc0387064100e1c1c5c0387086b00e1c183c038706e100e1c1b8c0387086900e1c19340387076b00e1c22d40387093900e1c24240387079d00e1c1e4c0387078700e1c1dec0387077300e1c1d940387075d00e1c24dc0387077d00e1c24bc0387071f00e1c1c9c0387072f00e1c1cd40387073b00e1c1d0c0387074900e1c23b40387091100e1c1d9c0387091900e1c1de40387091f00e1c13dc0387091b00e1c23bc0387074b00e1c1d1c038700b900e1c1d040387065100e1c1efc0387078500e1c1e440387079b00e1c24f4038707b500e1c1ee4038707c300e1c1f1c038707cb00e1c241c038707cd00e1c0ab40387006d00e1c1e240387097300e1c21fc0387078300e1c0004038701e500e1c1b9c0387074500e1c1cf40387073700e1c1cc40387072900e1c1c840387071b00e1c1c4c0387070b00e1c1c0c038706ff00e1c1bdc038706f300e1c1bc4038706eb00e1c2564038704b500e1c252c038704b100e1c2534038708f100e1c140c0387096b00e1c2544038704db00e1c219c0387042300e1c10940387095300e1c225c038704d700e1c10140387006100e1c123c038702bf00e1c070c056303dd04c240abe09b602af824880abe092602af81e680abe112e04228156c2324055b08c70156c13bc055b03650156c11e40911) (ReplayFast.packedGroup 4 0x86b000bc183c002f06e1000bc1b8c002f0869000bc1934002f076b000bc1dec002f0773000bc1d94002f075d000bc24bc002f071f000bc1c9c002f072f000bc1cd4002f073b000bc1d0c002f0749000bc23b4002f0911000bc1d9c002f0919000bc246c002f08ef000bc1d2c002f0745000bc1cf4002f0737000bc1cc4002f0729000bc1c84002f071b000bc1c4c002f070b000bc1c0c002f06ff000bc1bdc002f06f1000bc1bac002f094d000bc23c4002f0503000bc25ac002f0951000bc136c002f0779000bc247c002f04f5000bc01a4002f0067000bc18bc002f063b000bc0fb4002f03fb02114000e00da0003849b8000e0ef2000384588000e11660003845a8000e1272000384848000e0f3a000383c98000e0f12000384b98000e10fe000383c18000e0c6a0003831b8000e0df20003845b8000e0c820003838b8000e10d6000383078000e0dc2000383718000e10d2000383268000e0ed6000383c38000e0ef6000383b98000e0eca000383ae8000e0efa000384978000e0e3e000383938000e0e5e0003839a8000e0e76000383a18000e0e92000384768000e1222000383b38000e1232000380008000e03ca000383738000e1236000384778000e0e96000383a28000e0e7a0003839b8000e0e62000383948000e0e420003838d8000e0e26000383858000e0e060003837f8000e0dee000383798000e0de2000383758000e12b20003825a8000e1296000382588000e129a000384788000e0a06))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x637000bc24dc002f08b1000bc22cc002f08b5000bc24e4002f0909000bc1e74002f0793000bc1e1c002f077d000bc18d4002f06f9000bc22dc002f0641000bc1c5c002f) (ReplayFast.packedGroup 0 0x2f0001000bc25cc002f))))
def a1 : List (Nat × Nat) := [(1,0x4001f20f007282800e003e), (11,0x2000f007282800e0021), (92,0x4001e00e505001f80e003e), (179,0x2000bc04101f00f0070030010007c03400e), (342,0x2000ff07e83941820bb), (344,0x3c01ca0bc05802a80e002c)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6780038019e0c8e006783768019e0546006784c080a7200c707c90031c11dc12d90017831a8005e0c6e0017837c8005e116e001783208005e0e2e001784358005e0c1e001783708005e0dc6001784348005e0c9a001783b58005e1162001784598005e116a0017849c8005e1212001783ce8005e0f26001783c38005e0ef6001783b98005e0eca001783ae8005e126e001783be8005e125e0017838f8005e0e4e001783978005e0e6a0017839d8005e0e86001783a48005e11da001784888005e0ece0017848c8005e0dce0017848d8005e11de001783a58005e0e8a0017839e8005e0e6e001783988005e0e52001783908005e0e36001783898005e0e16001783818005e0dfe0017837b8005e0de6001783788005e0dd6001784ac8005e096a001783bc8005e123e0017827a8005e09ee001780018005e0716001781cc8005e096e001783c48005e0ca2001783df8005e0f0a001783c88005e0f360017849e8005e0f6a001783dc8005e0f86001783e38005e120a001784648005e118e001782788005e12160017800b8018e1116006383bb8018e12ae006381788018e0c76006380108018e00be006381348018e12de006383e48018e08020480800bc24dc002f08b1000bc22cc002f08b5000bc24e4002f0909000bc1e74002f0793000bc1e1c002f077d000bc18d4002f0637000bc1be4002f08b7000bc1904002f0717000bc21ac002f060f000bc1b84002f06e3000bc21a4002f064d000bc1dac002f077b000bc1dcc002f0765000bc1d74002f092f000bc1c7c002f0727000bc1cbc002f0735000bc1cec002f0743000bc1d24002f08ed000bc2444002f0767000bc2464002f0779000bc1e24002f090b000bc1b9c002f091b000bc23bc002f074b000bc1d14002f073d000bc1cdc002f0731000bc1ca4002f0721000bc1c6c002f0713000bc1c2c002f0703000bc1bfc002f06f7000bc1bcc002f06f1000bc1bac002f0959000bc12d4002f0003000bc12dc002f091f000bc13dc002f087f000bc1e0c002f00170031c018400c7005f0031c010400c7003d0031c1bb400c7063d0031c210400c702ed0031c1b9400c7001d031d4005e1166001784588005e0c6a0017831b8005e0df20017845b8005e0c820017838b8005e10d6001783078005e0dc2001783718005e10d2001783268005e0ed60017845a8005e1272001784848005e0f3a001783c98005e0f0e001783bd8005e0ee6001783b28005e0eba0017849b8005e0efa001784978005e0e3e001783938005e0e5e0017839a8005e0e76001783a18005e0e92001784768005e1222001783b38005e1232001782788005e128a001783bc8005e0f12001784858005e123e0017827a8005e09ee001780018005e0722001781cc8005e096e001783c28005e0f22001783cd8005e03fa001781348005e12ce001784bb8005e0ca6001781438249a000709370001c22c4000708b30001c22d4000709390001c24240007079d0001c1e4c000707870001c1df4000706350001c18dc000706f90001c22dc000706410001c1c5c0007086b0001c183c000706e10001c1b8c000708690001c19340007076b0001c1dec000707730001c1d940007075d0001c24bc0007071f0001c1c9c0007072f0001c1cd40007073b0001c1d0c000707490001c23b4000709110001c1d9c000709190001c246c000708ef0001c1d2c000707450001c1cf4000707370001c1cc4000707290001c1c840007071b0001c1c4c0007070b0001c1c0c000706ff0001c1bdc000706f10001c1bac0007094d0001c23c4000705030001c1b9c000706f30001c1de40007091f0001c13dc000704f50001c1e24000707850001c1e440007079b0001c25ac000709730001c21fc000707830001c252c000704b10001c0004000704b50001c2564000701e50001c000c002f04f3000bc126c002f04a5000bc0e5c002f0657000bc2514002f0653000bc0504002f0927000bc09a4002f0061000bc01a4002f062f000bc25ec129d000380368000e0002000384b98000e0c6e0003849b8000e1162000384598000e116a0003849c8000e1212000383ce8000e0f26000383c38000e0efa0003831a8000e0df20003845b8000e0c820003838b8000e10d6000383078000e0dc2000383718000e10d2000383268000e0ed6000383bd8000e0ee6000383b28000e0eba000384978000e0e3e000383938000e0e5e0003839a8000e0e76000383a18000e0e92000384768000e1222000383b38000e12320003848d8000e11de000383a58000e0e8a0003839e8000e0e6e000383988000e0e52000383908000e0e36000383898000e0e16000383818000e0dfe0003837b8000e0de2000383758000e129a000384788000e0a06000384b58000e12a2000383bc8000e123e0003827a8000e0ca2000383df8000e0f0a000383c88000e0f360003849e8000e0f6a000383dc8000e0f86000383e38000e0f96000384838000e0006001780a08005e02720017809e8005e0f9a001783248005e0c8e001782348005e089e048e8001c005c000709370001c1de4000708b10001c22cc000708b50001c24e4000709090001c1e74000707930001c1e24000709730001c21fc000707830001c18d4000706370001c1be4000708b70001c1904000707170001c21ac0007060f0001c1b84000706e30001c21a40007064d0001c1dac000707870001c1dec000707730001c1d940007075d0001c1df40007092f0001c1c7c000707270001c1cbc000707350001c1cec000707430001c1d24000708ed0001c2444000707670001c2464000700010001c0794000706e70001c246c000708ef0001c1d2c000707450001c1cf4000707370001c1cc4000707290001c1c840007071b0001c1c4c0007070b0001c1c0c000706ff0001c1bdc000706f30001c1bc4000706eb0001c2564000704b50001c252c000704b10001c247c000704f50001c1e14000707910001c1e6c000700b90001c000c00c700610031c13c400c706530031c09a400c709450031c0a1c124d) (ReplayFast.packedGroup 3 0x3b848c800ee0ef2003b848f800ee09ee003b8177800ee0c7a003b827a800ee0ca2003b83df800ee0f0a003b83c8800ee0f36003b849e800ee0f6a003b83dc800ee0f86003b83e3800ee120a003b81cc800ee0f96003b8483800ee002e003b83e6800ee00c6003b8096800ee05e6003b8317800ee072a003b81c5800ee1236003b8477800ee0e96003b83a2800ee0e7a003b839b800ee0e62003b8394800ee0e42003b838d800ee0e26003b8385800ee0e06003b837f800ee0dee003b8378800ee0dd6003b84a6800ee11e2003b8281800ee0dce003b8379800ee10ce003b8276800ee08fa003b8455800ee115e003b8325800ee0076006780898019e097a006781588019e097e006780488019e012a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3b8320800ee0e2e003b8435800ee0c1e003b8370800ee0dc6003b8434800ee0c9a003b83b5800ee116a003b849c800ee1212003b83ce800ee0f26003b83c3800ee0ef6003b83b9800ee0eca003b83ae800ee126e003b83be800ee125e003b838f800ee0e4e003b8397800ee0e6a003b839d800ee0e86003b83a4800ee11da003b8488800ee0ece) (ReplayFast.packedGroup 0 0xee0006003b8458800ee1166003b831a800ee0c6e003b837c800ee116e))))
def a2 : List (Nat × Nat) := [(1,0x780394140070), (11,0x1e00e503f81c007c01f), (29,0x13a07d83c01ca0e106d81c007c01f), (49,0x9f02000ff07283841b607c)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3983a2800e60e7a0039839b800e60e6200398394800e60e420039838d800e60e2600398385800e60e060039837f800e60dee00398379800e60de200398375800e612b2003980f2800e6003a0039802f800e603fa003984b3800e605de0039831e800e6007a00398179800e60c5e0039805f800e600ca00398328800e60f7e003983c2800e60f22003983cd800e6127a003983da800e60f72003983e1800e60f8e003983e5800e6120e0039800b800e60f9a0039827a800e6072a003981c5800e60732003983a3800e60982003984b1800e601860039805a800e6097a00398158800e6012200398003800e60252003983a0800e6009e00398156800e603920654800ec18d4003b0637000ec1be4003b08b7000ec1904003b0717000ec21ac003b060f000ec1b84003b06e3000ec21a4003b064d000ec1dac003b08b1000ec22cc003b08b5000ec24e4003b0909000ec1e74003b0793000ec1e1c003b077b000ec1dcc003b0765000ec1d74003b0937000ec1df4003b092f000ec1c7c003b0727000ec1cbc003b0735000ec1cec003b0743000ec1d24003b08ed000ec2444003b0767000ec2464003b0779000ec1e24003b0025000ec21fc003b0783000ec0794003b0651000ec1efc003b0785000ec1e44003b079b000ec24f4003b07b5000ec1ee4003b07c3000ec1f1c003b07cb000ec241c003b0017000ec1f34003b091b000ec23bc003b074b000ec1d14003b073d000ec1cdc003b0731000ec1ca4003b0721000ec1c6c003b0713000ec1c2c003b0703000ec1bfc003b06f7000ec1bc4003b06eb000ec2534003b08f1000ec140c003b0419000ec1b9c003b06f3000ec2564003b04b5000ec247c003b04f5000ec13dc003b0003000ec0e54003b0391000ec0e0c003b0399000ec12dc003b04ad000ec007400730061001cc02fc007301fd001cc259c007302f1001cc18ec0073001f001cc192400730469001cc123c00730347001cc138c0073044f001cc12e400730949001cc02cc0c8d001d80018007610d6001d8307800760dc2001d8371800760c6a001d831b800760df2001d845b800760c82001d838b8007610d2001d8326800760ed6001d8458800761166001d845a800761272001d8484800760f3a001d83c9800760f0e001d83bd800760ee6001d83b2800761236001d8477800760e96001d83a2800760e7a001d839b800760e62001d8394800760e42001d838d800760e26001d8385800760e06001d837f800760dee001d8378800760dd6001d8373800760de6001d83ae80076126e001d83be80076125e001d838f800760e4e001d8397800760e6a001d839d800760e86001d83a48007611da001d8488800760ece001d848c800760ef2001d848f8007609ee001d802080076007a001d8376800760c7a001d84208007605da001d837280076003a063a8012c18d4004b06370012c1be4004b08b70012c1904004b07170012c21ac004b060f0012c1b84004b06e30012c21a4004b064d0012c1dac004b08b10012c22cc004b08b50012c24e4004b09090012c1e74004b07930012c1e1c004b077b0012c1dcc004b07650012c1d74004b09370012c1df4004b092f0012c1c7c004b07270012c1cbc004b07350012c1cec004b07430012c1d24004b08ed0012c2444004b07670012c2464004b06e70012c246c004b08ef0012c1d2c004b07450012c1cf4004b07370012c1cc4004b07290012c1c84004b071b0012c1c4c004b070b0012c1c0c004b06ff0012c1bdc004b06f30012c1bc4004b06eb0012c2564004b04b50012c000c004b04b70012c1de4004b091f0012c13dc004b07770012c079c004b003b0012c0184004b005f0012c009400730021001cc1b940073063b001cc2104007302ed001cc1bb400730039031e400ee126e003b8458800ee1166003b845a800ee1272003b8484800ee0f3a003b83c9800ee0f0e003b83be800ee0c6a003b831b800ee0df2003b845b800ee0c82003b838b800ee10d6003b8307800ee0dc2003b8371800ee10d2003b8326800ee0ed6003b83bd800ee0ee6003b83b2800ee0eba003b8497800ee0e3e003b8393800ee0e5e003b839a800ee0e76003b83a1800ee0e92003b8476800ee1222003b83b3800ee1232003b848d800ee11de003b83a5800ee0e8a003b839e800ee0e6e003b8398800ee0e52003b8390800ee0e36003b8389800ee0e16003b8381800ee0dfe003b837b800ee0de2003b8375800ee129a003b8478800ee0a06003b8328800ee0f7e003b83bc800ee0f0a003b83c8800ee0f36003b849e800ee0f6a003b83dc800ee0f86003b83e3800ee0f96003b8483800ee002e003b83e6800ee1116003b820a800ee0eee003b8373800ee0de6003b801d8019e12be006784ae8019e004a006783768019e108206e4801dc0474007700bf001dc24dc007708b1001dc22cc007708b5001dc24e400770909001dc1e7400770793001dc1e1c0077077d001dc18d400770637001dc1be4007708b7001dc190400770717001dc21ac0077060f001dc1b84007706e3001dc21a40077064d001dc1dac0077077b001dc1dcc00770765001dc1d740077092f001dc1c7c00770727001dc1cbc00770735001dc1cec00770743001dc1d24007708ed001dc244400770767001dc24640077091b001dc23bc0077074b001dc1d140077073d001dc1cdc00770731001dc1ca400770721001dc1c6c00770713001dc1c2c00770703001dc1bfc007706f7001dc1bc4007706eb001dc2534007708f1001dc140c00770651001dc1efc00770779001dc1e1400770791001dc1e6c0077093d001dc1ed4007707b9001dc1f0c007707c7001dc1f2c00770907001dc005c007707cd001dc1054007706e7001dc1bcc00770959001dc247c007704f5001dc13dc00770003001dc0e540077038b001dc0e0c00770399001dc1d1c007702f3001dc18bc0077003b0033c25c400cf04910033c113c00cf06470033c030c00cf00b50033c12f400cf02b10033c024400cf00930033c1d0400cf035f0033c0b240dd9) (ReplayFast.packedGroup 4 0x919000bc1de4002f091f000bc13d4002f04f7000bc000c002f0395000bc0e44002f0383000bc0e64002f04b7000bc246c002f08ef000bc1d2c002f0745000bc1cf4002f0737000bc1cc4002f0729000bc1c84002f071b000bc1c4c002f070b000bc1c0c002f06ff000bc1bdc002f06f1000bc1bac002f094d000bc23c4002f0503000bc1b9c002f06f3000bc1944002f07bf000bc1e14002f0791000bc1e6c002f093d000bc1ed4002f07b9000bc1f0c002f07c7000bc1f2c002f0907000bc1e24002f04b5000bc2564002f0017000ec1f34003b0025000ec21fc003b0419000ec1e0c003b01e5000ec00740073005f001cc03dc007301fd001cc259c007302f1001cc25dc0073063b001cc194c00730107001cc00e400770647001dc26040077044f001dc0cac0077048f001dc12e4007704e9001dc11a4007700ed0324400e6126e003983bc800e6116200398459800e6116a0039849c800e61212003983ce800e60f26003983c4800e6004a0039843f800e60f0600398001800e60c6a0039831b800e60df20039845b800e60c820039838b800e610d600398307800e60dc200398371800e610d200398326800e60ed6003983c3800e60ef6003983b9800e60eca003983ae800e60efa00398497800e60e3e00398393800e60e5e0039839a800e60e76003983a1800e60e9200398476800e61222003983b3800e612320039848f800e609ee0039825b800e6096a00398373800e6123600398477800e60e96))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x641000bc1c5c002f086b000bc183c002f06e1000bc1b8c002f0869000bc1934002f076b000bc22d4002f0939000bc2424002f079d000bc1e4c002f0787000bc1dec002f0773000bc1d94002f075d000bc24dc002f077d000bc24bc002f071f000bc1c9c002f072f000bc1cd4002f073b000bc1d0c002f0749000bc23b4002f0911000bc1d9c002f) (ReplayFast.packedGroup 0 0x2f08b1000bc22cc002f0635000bc18dc002f06f9000bc22dc002f))))
def a3 : List (Nat × Nat) := [(11,0xf007281c007c01f)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9070001c1dec0007077d0001c1dcc000707650001c1d9c0007075d0001c246c000709190001c247c000708ef0001c13d4000704f70001c1d2c000707450001c1d1c0007073d0001c1cdc000707310001c1ca4000707210001c1c6c000707130001c1c2c000707030001c1bfc000706f70001c1bc4000706eb0001c2534000708f10001c140c000700030002c0e0c000b03950002c005c000b00050003c18fc000f01410003c04e4000f013d0003c04cc000f07cd0003c1924000f06470003c1d04000f09810003c113c000f032d0003c0cac000f031b0003c0c0411ed000584588001611660005831a800160c6e0005837c80016116e00058320800160e2e00058435800160c1e00058370800160dc600058434800160c9a000583b580016116a0005849c800161212000583ce800160f26000583c3800160ef6000583b9800160eca000583ae80016126e000583be80016125e0005838f800160e4e00058397800160e6a0005839d800160e86000583a48001611da00058488800160ece0005848c800160ef20005848f8001609ee0005827a80016002e000580a580016028e0005800180016072a000581c580016096e0005848d8001611de000583a5800160e8a0005839e800160e6e00058398800160e5200058390800160e3600058389800160e1600058381800160dfe0005837b800160de200058375800160dce000583798001605d2000581728001605ce00058175800160c5e0005831e800160c760005832780016127e000580c480016000a0007800c8001e03ee000784b38001e0eee000780d48001e03be095a8002c0014000f0007000ec24b40dd9001784588005e11660017831a8005e0c6e0017837c8005e116e001783208005e0e2e001784358005e0c1e001783708005e0dc6001784348005e0c9a001783b58005e116a0017849c8005e1212001783ce8005e0f26001783c38005e0ef6001783b98005e0eca001783ae8005e126e001783be8005e125e0017838f8005e0e4e001783978005e0e6a0017839d8005e0e86001783a48005e11da001784888005e0ece0017848c8005e0ef20017848f8005e09ea0017827b8005e0006001781ca8005e0722001781c18005e07320017825b8005e1236001784778005e0e96001783a28005e0e7a0017839b8005e0e62001783948005e0e420017838d8005e0e26001783858005e0e060017837f8005e0dee001783788005e0dd6001784a68005e11e2001782818005e0f12001784318005e002e001d831f8007612c2001d81738007605d6001d831d800760c9e001d800e800960f060025843f80096082e002583bb8009612ae002580d48009603be002582788009607fe002584aa800960ca60025814a8009612b600258012800e60c8e00398227800e6065600398248800e6091e00398457800e609d200398235800e6068602dc800ec000c003b08b1000ec22cc003b0635000ec18dc003b06f9000ec22dc003b0641000ec1c5c003b086b000ec183c003b06e1000ec1b8c003b0869000ec1934003b076b000ec22d4003b0939000ec2424003b079d000ec1e4c003b0787000ec1dec003b0773000ec1d94003b075d000ec24dc003b077d000ec24bc003b071f000ec1c9c003b072f000ec1cd4003b073b000ec1d0c003b0749000ec23b4003b0911000ec1d9c003b0919000ec1de4003b091f000ec13dc003b0017000ec18fc003b02eb000ec193c003b02e9000ec18bc003b0189000ec0b94003b063d000ec13d4003b038b000ec0e64003b04b7000ec1944003b07bf000ec1e14003b0791000ec1e6c003b093d000ec1ed4003b07b9000ec1f0c003b07c7000ec1f2c003b0907000ec2414003b0903000ec2324003b08c7000ec219c003b07f3000ec1ff4003b01c7000ec076c003b0777000ec2594003b0409000ec09ec003b0025000ec007400730657001cc25bc0073048103e44009603fe002580fb800960006002584588009611660025831a800960c6e0025837c80096116e00258320800960e2e00258435800960c1e00258370800960dc600258434800960c9a002583b580096116a0025849c800961212002583ce800960f26002583c3800960ef6002583b9800960eca002583ae80096126e002583be80096125e0025838f800960e4e00258397800960e6a0025839d800960e86002583a48009611da00258488800960ece0025848c800960ef20025848f8009609ee0025800b800960c7e00258175800960c9e00258174800960c5e002580c4800960dce0025848d8009611de002583a5800960e8a0025839e800960e6e00258398800960e5200258390800960e3600258389800960e1600258381800960dfe0025837b800960de600258378800960dd60025849f8009605ca0025831e8009609ea002581ca8009607160025825b800960982002584b18009601860025805a8009600320025825e80096000e02b0800ec13c4003b063f000ec24dc003b08b1000ec22cc003b08b5000ec24e4003b0909000ec1e74003b0793000ec1e1c003b077d000ec18d4003b0637000ec1be4003b08b7000ec1904003b0717000ec21ac003b060f000ec1b84003b06e3000ec21a4003b064d000ec1dac003b077b000ec1dcc003b0765000ec1d74003b092f000ec1c7c003b0727000ec1cbc003b0735000ec1cec003b0743000ec1d24003b08ed000ec2444003b0767000ec2464003b091b000ec23bc003b074b000ec1d14003b073d000ec1cdc003b0731000ec1ca4003b0721000ec1c6c003b0713000ec1c2c003b0703000ec1bfc003b06f7000ec1bc4003b06eb000ec2534003b08f1000ec140c003b07f3000ec1ddc003b041b000ec1ff4003b0779000ec247c003b04f7000ec000c003b02e9000ec219c003b02eb000ec218c003b064f000ec18bc003b0189000ec0fcc003b02e5000ec2584003b04f5000ec0e54003b0383000ec0e64003b0647000ec113c003b032d000ec1244003b048f000ec227c003b08a1000ec0f84003b02dd000ec2144003b04b1000ec0d740595) (ReplayFast.packedGroup 3 0x749000cc23b400330867000cc218c003307e5000cc1f9c0033074d000cc1d5c0033075f03a94005e1196001784638005e064a07248003c12ac00310005845b8001610d60005847b8001613020005818080caa0007092f0001c1c7c000707270001c1cbc000707350001c1cec000707430001c1d24000708ed0001c2444000708b10001c22cc000709370001c1de4000707850001c1e440007079b0001c24f4000708b70001c22d40007086b0001c21a4000706510001c1ed40007060f0001c18d4000706370001c19040007064d0001c24e4000707bf0001c1ee4000706e10001c1be4000707170001c1dac000709090001c1f0c000706e30001c1e74000707c70001c1e4c000707cb0001c1e1c0007))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x8b30012c22d4004b09330012c1e7c004b07950012c1e2c004b077f0012c21a4004b07ed0012c1f64004b051d0012c18c4004b06330012c18e4004b076b0012c1dd4004b07730012c1da4004b077b0012c1e04004b078d048a40076118e001d84628007609ca0454800cc24bc0033071f000cc1c9c0033072f000cc1cd40033073b000cc1d0c0033) (ReplayFast.packedGroup 0 0x4b07650012c22c4004b))))
def a4 : List (Nat × Nat) := [(1,0x3c01ca070), (2,0x1dc0e506782f816e0b0057824811402e), (3,0x4400a0030010004401c00c), (11,0x4580e505e02c015402c), (12,0x1a701ca005), (14,0xf107703941a00b0), (18,0x34e87001ca093)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17182be805c60bc2017182ed805c6075208c280b7c135402df016100b7c015402df04b300b7c1fa402df07e700b7c1f9402df07df00b7c1f7402df004d00b7c057c02df04d700b7c202402df01eb00b7c073c02df028d00d7402060102016f8280805be017e016f8478805be105e04f88040c098c010302410040c07dc010301190040c0154010304b90040c12cc010304a90040c1fa4010307df0040c1f74010307d50040c1f4c010307cf0040c0044010301330040c01340103016f0040c2024010304c30040c03140103015b0040c020402e3007b00b8c206402e3081b00b8c20ac02e3082700b8c24d402e3013900b8c1fe402e308f100b8c133402e3019f00b8c06f402e301d700b8c094402e3050300b8c061402e3009b00b8c045c02e304ed00b8c05c402e701cb00b9c093c02e704f1012b405c609ae0171826a805c60fd2017183f3805c60fca017180e7805c6035e01718129805c609d6023e804dc1f54013707d1004dc12f401350081826480206023200818078802060962008183f4802060fa6008183e8802060102017180ce805c60086017183fc805c6099a0171841c805c60b76017182b6805c606ee09128099c12c4026701530099c048c0267004b0099c04a40267013300b8c050402e3013900b8c076c01d9016f826a805be02c2016f802a805be0972016f8259805be0fd2016f83f3805be0fca016f83ef805be0fba016f83ea805be0fa6016f83e7805be009a016f80af805be09ae016f8404805be03d6016f80b7805c600f60171840d805c60ff2017180de805c603ae017180d7805c6051a01ce80b7c07ac02df04d700b7c135402df07e900b7c1f9c02df07e500b7c06d402df01d100b7c06bc02df028d00e7401d600d60075802c801d60956007583ee801d60fb60075805c801d600ea016f8060805be09ea016f8063805be02de001a803ac140400eb08f1003ac13e400eb082f003ac01e400eb0075005f405be0206016f8063805be00d6016f805c805be0976016f802c805be095e016f83f0805be0fbe016f83ed805be006e016f802a805be0116016f80b0805be03ee016f8019805be0106016f8413805be00f2016f803a805be02de0171805f805c609ee00c0803cc12e400f304ad003cc1f9400f307d5003cc1f4c00f307cf003cc009c00f3007f003cc05d400f3007900b8c003402e3050100b8c1fbc02e304f90478405be104e016f8063805be0972016f802c805be0962016f8256805be0952016f803a805be01d2016f805f805be0022016f8095805be02a6016f8091805be0096016f8094805be0266016f809c805be101a016f8076805060282016f82ad805be0ac2016f82ac805be06da016f8189805be0666033080a0c04f40283036f00a0c0b8c0283039500a0c0bac028305a100a0c16d4028303130198404f60bba013d82f3804f60a2e013d82d7804f60bbe013d84a0804f606ee013d817580b7a027304b1009cc1fa4027307d3009cc1f4402730043009cc066c0ff1013382f2804ce0b76013382b6804ce0b46013381b7804ce06260133819980cc2025704dd0095c1354025704b30095c1fac025707e90095c1f9c025707e50095c1f7c025707dd0095c01340257015f0095c135c025708090095c08ec025701eb0095c06bc025701d90095c0844025701cf0095c0a3c041d00b98402802e60172012b827c804ae018e012b827a81412023b02eb008ec0b8c023b037b008ec0dbc0bd500f78175803de082202e08076c136c03e500c1828280306125600c1827c8030602f604fc805fc12a4017f07e5005fc1f44017f07cf005fc1404017f000f005fc23c4017f0173005fc1fbc09f100b98257802e6095600b983ef802e60fba00b983ed802e6100a00b98400802e609f200b98282802e611e200b9827a802e60a0200b98081802e6003600b9801b800ca016b06ef005ac1ba4124100b38269802ce031600b382f9802ce086200b38229802ce087200b3821e802ce0f9a00b382d8802ce051600b3809f802ce03ba0256801ec12dc007b07df001ec1f74007b02f1001ec0bb4007b02e7001ec17bc007b0545001ec158c007b01c7001ec00f400a1009583a7802560fce009583f2802560eb2009583ad802560ea6009583ab8025610be074c8049c17d4012705ed0049c17dc012705190049c1404012708f10049c13ec012704f90049c1fa4012707e50049c1f4c012707cf0049c2084012703ad0049c1fbc0127088b0049c068c012707fd03fc400d60fbe0035801a814ba00cb06f10032c0194012706e10049c1b8c012706e70049c1bac012706f30049c1b940127084103764024602de009180b8802460a020091827d823c200cf07250033c0c8c00cf08dd019340196107a0065841f801960dca00658376801960de606e88030c220400c308850030c1ddc00c307f303c14017e0f3e005f802f8018611760061845e8018600c2006583d1801960f320065840980196102a006583d2801960f5a0065847f81eaa00c308bd0030c22ec00c307a90030c23f400c308ff0030c1e9400c3081903d64017e0f3e005f802f80186117200618030801960f32006583d1801960f520065847e801960f62006583d2801960f760065840d80196120207be8030c204c00c308170030c1e9400c307bf0030c1eac00c309010030c1eec0f61005f83cf8017e0f4e005f847a8017e0f52005f83d18017e0f32005f840a8017e102e005f83d68017e0f7e005f83d98017e120207ba8027c220c009f08890027c248c009f07770027c1e34009f07f50027c1e54009f07bf0027c1e7c009f09010027c1e9c009f07bb0027c1ecc009f07b10027c1ea4009f07ab0027c1e8c009f07990027c204c009f08150027c1e94009f08b903d64006e002a001b80088006a008307df0020c00d40a65003b8458800ee1166003b845a800ee1266003b83cf800ee0f2a003b83c5800ee0efe003b8434800ee0ee2003b83ba800ee0ef6003b83c0800ee0ed6003b83c6824a2007308b5001cc21a4007303a7001cc0efc1115) (ReplayFast.packedGroup 3 0xe50025c00b4009700e90025c00cc009700810025c0034009700c30025c02c4009700ab0025c01dc009705010025c23c4009704f90025c1fbc009701770025c06e4009701d50025c08140097021d0025c05bc009701530025c04b4009701230025c012c033f012900cfc010c033f07f700cfc203c033f081100cfc2034033f081f00cfc0984033f082300cfc084c033f04e100cfc0864033f018900cfc0474033f017300cfc062c01d9018982808062611e20189827d8062609f2018982b7806260ac6018982b4806260aaa018981d48230a02e7050100b9c23c402e704fb00b9c13e402e7060d00b9c17bc02e7058300b9c181c02e703a90461405c60a0201718478805c609f60171827c805c60bce))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x7d83e9801f60f9e007d8013801f600f2007d803f801f6105e007d803e8020609f200818006802060a0208f08025c098c009702150025c07dc009700370025c01d40097006b0025c0164009704b10025c12bc009704ad0025c12a4009707eb0025c1f9c009707e50025c1f7c009707db0025c1f54009707d30025c1f44009707cf0025c03ac0097) (ReplayFast.packedGroup 0 0x1f60972007d8256801f60faa))))
def a5 : List (Nat × Nat) := [(13,0x88024009e0300100044018008), (26,0x11806702600b004e0100058010005), (28,0x39419e0cb0638248096047), (29,0xd660e5), (30,0x8e03381820a104c816c09c005), (32,0x8c03941300580100058010005), (37,0x1110608158082037013807403601900b804401e005), (39,0x36d89581c8093), (47,0xe0a0e4), (48,0x9684ac0f3), (50,0x2aa002800c004), (51,0x8b01d60bc058029011802c), (58,0x29013807403601900b804401e005), (60,0x6602b00d804e01e00b804401e005), (62,0x5601b00a004e01e00b804401e005), (72,0x19c0ae047), (73,0xe7067015809c005), (74,0x1a68ce2005), (77,0x25406a01700b0056005), (89,0x13f05f82000eb067033416007603701840b60510270104022005), (90,0xaa4084), (92,0x15c05202000c805c022005), (95,0x1980ac04e017007801e005), (96,0x70009e00f), (118,0x58010006102f01700a0020), (123,0x70833c18209f04d025811c01e), (142,0x1c20c104f826812c08e03f00e803c005), (149,0x50023806903301640ac04101f00f00700300100074036005), (153,0xb0030414c09604701580a004f02080f405c02000f0074036005), (156,0x1c80b405601d0078036005), (158,0x1820ba04f825811c06001d00b803c005), (160,0x608298134096047018008203a01700b003c005), (183,0x2b815808881640ac04101f00f00700300100074036005), (184,0xea05d0138074005), (185,0xea070018009c005), (196,0xea04f013803c005)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xab8264802ae098200ab8280802ae11e200ab827d802ae09f200ab80b8802ae06de00ab816e802ae083a00ab80f3802ae04aa00ab8137802ae04e600ab805b802ae01de00ab825e802ae098a0362803fc134c00ff0501003fc23c400ff04f9003fc201400ff04b1003fc12b400ff07eb003fc1fa400ff07e7003fc1f9400ff07d5003fc1f4c00ff07cf003fc1fbc00ff0175003fc065400ff01a3003fc081400ff0027003fc076c00ff0137003fc01fc0157018d0055c0674015701df0055c0764015707f90055c207c015700750055c13c4015702470055c08840157080d0055c057c01570277012c401fe0966007f8257801fe0fbe007f83ee801fe0fb6007f803f802ae02a600ab80f7802ae03da00ab8019802ae00ae004c803fc12cc00ff04af003fc1f7c00ff07dd003fc1f6c00ff0075003fc057c00ff0163003fc059400ff0033003fc07a40099007583f2801d60a0200758478801d609f2007583e7801d60fde00758102801d603b6007580bb801d609f600758258801d60fd6007583ea801d60fa6007583e8801d6099e00758091801d60086007583fb801d60ffa00758408801d6101a0075840f801d61046007580b8801d606de0075816e801d61136007583bb801d600ea007f82f8801fe0afe007f82fb801fe012608c2803ac13ec00eb089b003ac208c00eb04c1003ac13e400eb03a9003ac107400eb01e7003ac088c00eb0259003ac09bc00eb00b7003ac12f400eb035f003ac0d8c00eb08e9003ac215c00eb085d003ac222c00eb086904614012e00ea004b827a8012e009604f6803ac1fa400eb07e7003ac1f9400eb07d3003ac1f4400eb07cf003ac141400eb092b003ac030400eb04f9003ac13f400eb082f003ac201400eb07ef003ac203c00eb0179003ac068c00eb07f1003ac20740ff1004b803a8012e0972004b80358012e00b2004b82588012e095e004b82568012e0956004b82548012e0fbe004b83ee8012e0fb6004b8025801fe1006007f8402801fe1002007f8011801fe09f2007f8478801fe0a02007f8281801fe0022007f8006801fe00f6007f800d801fe006e007f80fb801fe0066007f8265801fe02b2007f8083801fe00ee007f803e801fe0ade007f82b4801fe0abe007f82aa801fe0ab6007f82ab801fe0ae2007f81b9801fe066a007f81a3801fe0662007f8195801fe08c6007f84708230a00fb00f7003ec16d400fb0593003ec0cd403a1007b8257801ee0fbe007b83ed801ee0986007b8062801ee0192007b80ad801ee02aa007b8019801ee03f2007b803b801ee033e007b82ad801ee0aae007b82b3801ee0ad6007b80d4801ee089a007b8253801ee07d6007b82168114200ef04db00f84012e00ea004b80358012e00b2004b82588012e095a004b82558012e0952004b83f58012e0fca004b83ee8012e0fb6004b83ea8012e0fa6004b83e88012e0f9e004b803e8012e01d6004b80728012e005a004b80748012e00960077803d801de001a00778061801de016200778055801de00ee007f8280801fe002a007f8478801fe09f2007f827d801fe0fde007f80bb801fe0346007f8102801fe043a007f803f805b603b6016d80b68079602a601e5809680796024601e58021807960fee01e5840780796102201e5840680796103e01e584118079602e201e581b78079605ba01e5817180796113601e58175807960eee01e580b980796031601e580f2807f6042601fd813f807f604c201fd80f3807f60be201fd82bf807f60bee01fd80498230a03cf03a900f3c107403cf061700f3c18ac121d01e583f5807960fce01e582708086202db07e500b6c1f3c02db050100b6c23c402db04f900b6c1fbc02db01a300b6c05dc02db04b300b6c12bc02db07df00b6c1f7402db07db00b6c05b403cb015f00f2c077c03cb01ef00f2c07b403cb003300f2c015c009901df83f28077e0f9e01df82808077e11e201df827c8077e0fde01df81028077e03b601df80ca8077e09a601df83f38077e031a01df81448076203b707eb00edc1f5403b7056d00edc062403b704df040f407660fca01d983e7807660a0201d984788076609f201d983f780766040a01d980d180766096201d983f5807660fd201d983ea807660fa601d980ce80766103e01d983fc80766104601d9801f80766023a017280cec17d4033b00f70305405b60966016d8258805b60fd2016d83ef805b60fba016d83e9805b60fa2016d80b2805b602da019d8026806761012019d83fc806760086019d841c80676099a0116803fc12cc00ff04b1003fc1fa400ff07e1003fc1f7c00ff07dd003fc1f4c00ff07d1003fc12fc00ff0129003fc028c00ff00a7003fc047c00ff004d003fc202400ff07f9003fc010c00ff0839003fc1334022d007b803d801fe0a02007f805f801fe11e2007f8417813e200f704b9003dc01ac00f704b1003dc12ac00f704a9003dc1fa400f707dd003dc1f6c00f707d5003dc1f4c00f707cf003dc004400f7001b003dc130c00f700c5003dc032400f7015b003dc053c00f7007f003dc020400f707f9003dc067400f7007b00ecc208403b3082700ecc24d403b308f100ecc140c03b3018500ecc06a403b300f700ecc067c03b301d100ecc16f403b3057900ecc16dc03b308c300ecc072403b304eb00ecc06ac03b3023d00ecc090c03e101d181bb8074605ba01d181ed80caa039301b500e4c166c039305b900e4c16fc0393058b00e4c10ec0393043300e4c128c0393042f022b4070e0b8601c381bd8070e08ea01c3824b8070e088e01c3820e81242036b037700dac112c065501a982b7806a60ad201a982aa806a60ab601a982ac806a60ad601a98461806a6088a01a9818b80cba033f00f700cfc1824033f05b500cfc1114033f0377019540206096600818258802060fbe008183ee8020610120081801f80206101a00818026802060282008180fd803b200ff07ff003fc161c00ff0611003fc16ec00ff056d003fc168c00ff0619003fc0ddc00ff0331003fc0cac00ff0317003fc11041185) (ReplayFast.packedGroup 3 0xab8091802ae024e00ab8094802ae027200ab83fe802ae102200ab8406802ae016200ab8130802ae0156010782b78041e0a16010782b18041e0aca010781d38222a015705010055c23c4015704fb0055c0394015702dd0055c02ac020f089b0083c1464020f05f70083c17b4111500ab8072802ae05ba00ab8280802ae11e200ab827c802ae105a00ab8414802ae09f600ab848b802ae074e00ab80558041e117a0107806b8041e083a0107842b8041e0c0a088a8072c0dec01cb036f02f54035e05ba00d7820e8035e0bd600d782d48035e063203628058c1324016304c10058c1f54016307d30058c1f440163026f0058c09cc016300b70058c03bc016304bd0058c1314016300990058c035c019d))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x8f10055c13e40157082d0055c20a40157081b0055c1304015704b30055c1f7c015707dd0055c1324015701370055c02ac0163015f0058c0594016301690058c05ac0163004d0058c02dc016300ef0058c20240163010d009c402ae026e00ab8280802ae11e200ab827c802ae105a00ab8414802ae103600ab840c802ae09f600ab8258802ae099e) (ReplayFast.packedGroup 0 0x55c14040157))))
def a6 : List (Nat × Nat) := [(37,0x13807403601900b804401e005), (58,0xc104b023810006602b013808203e01e80c005e02600f0074036005), (59,0x58010006102f01600a0020), (61,0x19e0c1053026812c08e02f01600a004101880b805002000f0064022005), (62,0xcf060829813e09a04b02380c004f01700a003c005), (63,0xc104701980a204e02080e006002f013008003c01d00d806402e005), (64,0x60829812c08e040016c0a004101e00b805802000f0074036005), (85,0x18209604702000ce056027010407003701800bc04c02000f0074036005), (107,0x1d60cf05f02f016409f04d025811c07e01d00b003c005), (114,0x1820bf04f81f8074005), (212,0x39819e0b0053027811c07001700b003c005), (218,0xeb06783041600af053027c11c02e), (225,0xfd075833c1820ae04f81f805c005), (228,0xeb06783041600a604f82380f007001700b0050005), (232,0x6783041600af053027c134096047013c05c01e), (237,0x2c409e033013803c005), (243,0x257075037c19e0c704f81f808e005)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4b30058c12c4016307df0058c1f74016300550058c07dc0163004d0058c03b4016304cf0058c04b4016301270058c04a4016301330058c2164016308d90058c2124016303070058c0c24016303350058c02640163056f0058c15cc016305690058c1574016305590058c230c016302f70058c0c5c0163043501924026606ee0099816e8026605c60099844d8026605d600998306802660bfe0099828d8222a00eb004b003ac01ac00eb04b3003ac016400eb04b1003ac12b400eb04a9003ac1fa400eb07df003ac1f7400eb07d3003ac1f4400eb07cf003ac140400eb08f1003ac13e400eb04fb003ac201400eb0099003ac01d4016300bf0058c003c0163081b0058c2084016308290058c20b40163002f0058c034c0163018f0058c065c016301b10058c009c016307f90058c1324016307fd0058c20240163003f0058c20440163080d0058c058c016300ab0058c02c4019f00c50067c004c019f015b0067c053c019f00810067c0134019f08590067c2124019f00f50067c07ec019f02670067c0c1c019f00bd0067c03b4019f02610067c0ddc019f04c50067c0474019f02e30067c05cc019f05ef0067c0e2c01ad00b18055802c600d600b18259802c6095e00b18255802c60fd200b183f3802c60fca00b183ef802c60fba00b183ed802c6016200cf80a98033e009a00cf802a8033e00ae00cf800a8033e006600cf82698033e03de00cf826a8033e035e00cf814980632015701630055c1404015708f10055c13ec015704f90055c13440157013b0055c0b74015702e30055c226c015700ab0067c0e54019f07770067c02ec019f03d50067c079c019f041d0067c0cb4019f031d02f5402ee0a3200bb82fb802ee0bda088a8058c12cc016307df0058c1f74016300b1005dc01340177016500af402c602c600b18280802c611e200b1827d802c609f200b18093802c6025200b1803f802c6017a00b18139802c604c200b18072802c605ba00b18171802c6113600b181ca802c60eee00b18055802c6016200bb828c802ee0bee00bb82f68222a016303d50058c079c0163041d0058c0cb4016305eb0058c0c640b5100ab82d8802ae083a05c2803fc1f5400ff07d3003fc1314019d00758254801d600b200758035801d6013200758280801d611e20075827c801d6100a00758025801d6096600758257801d60956007583f4801d60fbe007583ee801d60fb6007583e9801d601860075803f801d6002a0075801b801d600aa00758019801d600ea00ab840d802ae015600b180a5802c602a600b18026802c6101200b183fc802c6037a00b180eb805ba00eb0501003ac23c400eb04f9003ac201400eb04ad003ac1f9400eb07d3003ac1f3c00eb07ef003ac05d400eb01b9003ac075400eb0027003ac04dc00eb016f003ac054c00e9009982808026611e20099827c80266100a0099827d8026609660099825880266095a009983f4802660fca009983ef802660fba009983e9802660f9e009980ac80266028a009980a68026601fa0099801880266004e009980ba802660332009983f78026610360099841480266105a009983fc802660ffa0099840480266007e0099840880266101a009980b180266009a009980fd8026604ce0099813080266023a009980728026603ea0099816e802660c1a009982ff802660a360099844d8222a00ff04c1003fc140400ff08f1003fc13e400ff0805003fc016400ff04ad003fc12a400ff07e9003fc1f4c00ff07cf003fc01fc01330819004cc206c01330829004cc20b4013300ab004cc052c01330153004cc0264016307f90058c04e4016301990058c069c016301d70058c02c4017700b7005dc0434017700bb0077c009c017b04c90077402ee09a600bb8259802ee095e00bb83f4802ee0fce00bb83f2802ee0fbe00bb83ee802ee0fb600bb8079802ee01ea00bb8019802ee009a00bb80f7802ee09ae00bb80c6802ee051e01ce8058c134c016304b30058c12bc016307e90058c1f9c016307e50058c1f7c016307dd0058c1f6c016300bb0058c02f4016300330058c0134016301ef0058c135c0163018d0058c0a3c039d00ad8264802b6098200ad8137802b604e600ad805b802b6021a00ee804fc134c013f07e7004fc1f94013f0289004fc0a2c0319009982698026609820099825980266095e009983f5802660fd2009983f3802660fca009983f0802660fbe009983ee802660fb6009983ea802660fa20099840480266007e009980268026600ae0099805380266017a0099801980266016e0099826a8026603de0099825e80266015a0099804c8027e097e009f804f802c609c200b18113802c6031a00b180dd802c6043e00b180d7802c6051a021a8056c07bc015b04d50056c134c015b07e90056c1f9c015b07e50056c064c015b01b70056c0634015b029300d7402ae103600ab8280802ae11e200ab827c802ae100a00ab8259802ae00b200ab8258802ae095a00ab8254802ae0fd200ab83f0802ae0fbe00ab83ee802ae0fa600ab83e7802ae015600ad8013802b6013a00ad806a802b6033200ad83fc802b60ffa00ad8404802b6007e00ad8408802b6101a00ad80b1802b6016200ad8026802b6014e00ad8070802b602ca00ad80af802b609a200ad809f802b6015a010781718041e0716010780668041e01b601078083805a6097e00a2806dc1f8401b707df006dc131c01b500cd83ea803360fa600cd826280332016301630058c1404016308f10058c13e40163082d0058c20a4016308190058c1304016304cf0058c050c016301270058c04a4016300b100b4c041c02d300b700b4c09bc04c1016382808058e11e20163827d8058e09f2016382b78058e0a16016382b18058e0aca016381d38222a020f05010083c23c4020f04fb0083c0394020f02dd0083c226c020f07770083c041c02c7051900b1c17dc02c705ed04454041e05ba0107827d8041e09f20107820e8041e03ce010782f58041e0b96010782ec8041e067600d68058c1f54016307d10058c12f40131) (ReplayFast.packedGroup 3 0x99006bc0bec0aad00cf80408033e101a00cf84048033e0ffa00cf82588033e095600cf83f08033e0fba00cf83ed8033e029e00cf800d8033e011600cf80fb8033e01da00cf80998033e10b200cf846c8033e016200cf804c8033e05f600cf80438155a016305bd0058c16dc11850081840680206007e00818404802060ffa0081825980206096200818255802060fbe008183ee802060fb6008180588020600360081826180206018a0081806480206029e0081802680206010200cf80fd8033e10b200cf846c8033e109200cf80768033e060e00cf804c8033e0ade00cf82b48033e0ac200cf82ac8033e0ad600cf84618033e06da00cf818b8033e087a032c8058c2034016308090058c1ff40163))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x8090040c1ff4010307f70040c12cc010304b10040c12b4010304ab0040c1fac010307df0040c1f74010307db0040c1f54010307d30040c1f3c01030081004cc132401330027004cc08040133081f004cc208c013300cf004cc013401330055004cc07ec0133001b004cc03b4013300c7004cc031401330141004cc2164013308d9004cc02c40133) (ReplayFast.packedGroup 0 0x103080d0040c00fc0103))))
def a7 : List (Nat × Nat) := [(58,0x18204e020807403601900b804401e005), (63,0x26407201d00d0066005), (64,0x63830411c080033016c0ac050027810407002e013008003c01d00d805c022005), (79,0x54010207f0288138082005), (85,0x1b40c104d025811c056027010407e03a01b80b803c005), (86,0x5fc0ec06e01f00ec07003701800bc04c01b), (88,0x1d40e6057028805c005), (93,0xda06b033809c005), (94,0x4d80ec03e01c00dc064026), (102,0x26407201d00d8066005), (109,0x26803c01c00d4064005), (177,0xda04f013803c005)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3f8281800fe1042003f840d800fe00d6003f8258800fe095a003f83f4800fe0fa6003f83e7800fe007e0043806b8010e0ff200438021805ae0332016b8261805ae018e016b8062805ae0192016b8013805ae02d6018f82b78063e0ad2018f82aa8063e0ab6018f82ab8063e0ab2018f82b58063e0352018f84618063e088a018f82198063e062e018f81968063e06fa018f81c28063e064a018f81868115a02d7082100b5c03dc02d7009900b5c0ddc02d702dd00b5c0b8c02d7011700b5c105c02d7041b00b5c0e6402d7038b00b5c04ac02d700f300b5c135c02d701cb00b5c05a402d7011d00b5c230c02d708e500b5c23a402d704870313404ae0c1a012b82ff804ae0a36088a804cc208401330579004cc16d4013300b1004cc166c013305b9004cc03cc0133043b004cc10cc013304d7004cc072c013305c1004cc0da4013301c3004cc127c01330485004cc13c401330237004cc115c013304ed004cc0954013304dd004cc09f40415003f849a800fe11e2003f8281800fe1042003f8258800fe0956003f83ee800fe0fb6003f83fe800fe1012003f801f802660132012b82b7804ae0ad2012b82aa804ae0ab6012b82b0804ae1186012b81b6804ae063a012b8225804ae065a012b8261804ae0672012b819a804ae0036012b82b5804ae0aae012b8117804ae041a0228804cc12ac013307dd004cc1f6c013300f7004cc0264025700f30095c07cc0257014f0095c07dc0035008180358020609660081825880206095e00818256802060956008183f4802060fc2008183ef802060fba008183ed802060fa600818040804ae01ae012b80b5804ae02b2012b80ad804ae0036012b801b804ae00aa012b8045804ae02c2012b8019804ae009a012b80958063e03d6018f80448063e031e019382b68064e0ff2019380de8064e03ae016e80c7c135c031f07e900c7c1f9c031f07d300c7c05b4031f037700c7c0b8c031f039500c7c0bac031f00f100c7c182c031f028f00c7c1fe4031f01d700e7405b60b66016d82de805b60a22016d8024816d202d7006b00b5c12c402d704ad00b5c1fac02d707e900b5c1f5402d707d300b5c010c02d704c300b5c031c02d700c500b5c032402d7015500b5c03bc02d7056f00b5c15b402d7056900b5c155402d7055b00b5c156402d7055700b5c15ac02d707f900b5c081c02d7081f00b5c208c02d708c300b5c10b402d702ff00b5c110402d7032f00b5c0cac02d7037f00b5c0e1402d7031100b5c0c8408ad00ef8077805ae06ee016b816e805ae05c6016b826c805ae0732016b81c5805ae05d6016b8078805ae01e6016b826b805ae0396016b808b805ae023a016b809e805ae02d2016b8461805ae11ca016b8474805ae090e062680b4c05a402d7032d00b5c0c5c02d708dd00b5c238c02d7048502d3405a611b60169846f805a6087a016982428187a0283011700a0c1f5c0283032d00a0c0cac0283031700a0c0c7c0283084900a0c143c11ed013d81bb804f605ba013d8099804f609f6013d8478804f60a06013d80e8804f607b6013d81e5804f605fe013d8467804f608a205948099c2364026708d1019540476118e011d84648047609020614808bc2164022f085b01984043612aa06128083c2114020f05810445403ce096600f383ef803ce0fba00f38026803ce03f601f28078c1fac01e307e90078c1f5401e307d30078c182c01e3060d0078c181c01e305830078c164c01e306090078c1fe401e302070078c207c01e308230078c230c01e304410078c0bfc065500ef83f5803be0fd200ef83ea803be0fa600ef82d9803be0b7a00ef8288803be0b7600ef82bc803be0b6e00ef82cd803be0b1600ef82dc803be0ff200ef8103803be103e00ef8411803be118600ef8216803be009200ef82da803be01de00f180e5803c60b8200f1824f803c6086e00f1822b803c611a200f1821f803c609f600f18281823c201df042d0077c12cc01df04af0077c1f7c01df07dd0077c1f6c01df004d0077c015c01df01fb0077c00cc01df04d50077c06ac01df00ed0077c16fc01df01e10077c0d5c01df04a30077c11bc01df045d02e14012605d6004984a080b82008704b10021c12b4008704ab0021c1fa4008707dd0021c1f6c008707d30021c1f44008707cf0021c006c008701190021c05840087015f0021c03f4008701030021c009c008700490021c0664008700430077c1fe401df04cd0077c20e401df083b0077c16ec01df056d0077c175401df05970077c045c01df03770077c0cd401df02fb0077c12f4066100d782588035e095a00d782558035e0fba00d783ed8035e0fa600d783e88035e0f9e00d780a68035e029e00d780918035e003600d7809c8035e008600d780788035e106e00d7841d8035e009200d7805e8009a0103006b0040c12cc010304ab0040c1f7c010307dd0040c1f6c010308090040c033c01030081006bc054c01af015b006bc013401af0055000d4033e096600cf82558033e0fbe00cf83ee8033e0fb600cf80aa8033e029a00cf800d8033e00aa004c8040c20340103003f0040c2024010307fd0040c01ac010304b30040c12c4010304ad0040c12ac010307df0040c1f74010307db0040c0204019f04fb0067c23c4019f05030067c033c01af004d006bc015401af01fb006bc006c01af00ed006bc130c01af00c5006bc032401af0099006bc15ac01af055b006bc158401af0559006bc111401af036d006bc0c4c065900cf827d8033e11e200cf82818033e00d600cf82578033e095600cf83ef8033e0fba00cf83ed8033e099e00cf80a78033e024e00cf80948033e003600cf801b8033e01e200cf80fb8033e006600cf80768033e09aa00cf804c8033e0ade00cf82858033e0ab600cf82b28033e0ac200cf82ac8033e0ace00cf82ae8033e06da00cf84458033e062600cf82068033e07ee00cf81b18033e09d200cf82628033e017a00cf819d8157a0133013d004cc03dc0133036f004cc1834013305ff004cc146c013302dd004cc106c1115) (ReplayFast.packedGroup 3 0x4ab0021c1f74008707db0021c03dc008700430025c006c009701f70025c01dc0097007d0025c05b4009705930025c0bec0ba10043807b8010e095e004383ef8010e0fb6004380aa8010e00f6004380198010e03f20043803b8010e02da004382c98010e05f605d0801fc01d4007f000d001fc0044007f004b001fc01ac007f04b3001fc0164007f04af001fc12ac007f04a9001fc1fa4007f07df001fc1f74007f07db001fc1f4c007f0081001fc206c007f0935001fc23c4007f0503001fc0614007f0187001fc060c007f003f0021c054c008701590021c056c0087001b0021c00dc008700550021c00cc0087004d0021c2024008707f90021c06f4008701d700b7400fe0102003f849a800fe11e2))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4ad0021c12ac008707df0021c1f74008707db0021c200c008708010021c008c008700b90021c24c4008708f10021c140c0087004b0021c010c00f70159003dc056c00f70033003dc00dc0035004b82b78012e0ad2004b82aa8012e0ab6004b82ab8012e0abe004b819a8012e06e6004b817d8012e0662004b81958012e11c2004b82268230a0087) (ReplayFast.packedGroup 0 0x21c12bc0087))))
def a8 : List (Nat × Nat) := [(31,0x3040ac04101f007403601900b804401e005), (33,0x18209a047015c0a004f02080b804001e00c805c022005), (36,0x1e40e106a030413e09a04b024811c01e), (37,0xcf060827811c03601700a003c005), (76,0x1c00cf06082c015c09f04001c00dc06702f014008c03e01e00dc05c02c013008003a005), (103,0xc102e013c0820390100074022005), (119,0x6082c013e09a04b023810007003301680ac050027810407803801700b005002000f0074032005), (120,0xe005f02c015e08e03801980c005a02b00b8050005), (121,0x1c008003081780b805001e008003a005), (131,0xf206d0358146005), (134,0x2000e506c02e00f0005), (139,0x17c0b0057828c11c02e), (142,0x2000e506e02f00f8005), (149,0xe006d03580c0005), (153,0x39c18e0be05802bc11c02e), (158,0x4001ce0c105802bc13e09a04b02380e004f01700a003c005), (160,0x1dc0eb06382f81600af04700b8058005), (180,0x100075837017c0bc05802bc11c07c03800b8058005), (182,0x1820ae04f826812c08e03000b803c005)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1b18145806c6054201b180bb806c605a601b180c5806c610e601b182298186a021705010085c23c4021704fb0085c13e4021700bb0085c0eac021704ab0085c12bc021707db0085c1f5c0217039f0085c0a6c0217012b0085c0ea4021700c30085c2014021700710085c041c0217014b0085c0a2c021701770085c062c0217019b0085c230c021708230085c0694021708290085c042c0363025900d8c00c40363027b00fa406960a0201a584788069609f201a583f5806960fca01a583ea806960f9e01a583f780696040a081e80cdc00740c1d010b81458042e0982010b82578042e0fc2010b83ef8042e0fb6010b84178042e104a010b84148042e105a010b81838042e04ae010b81328042e04d6010b81378042e04ee010b80198042e0112010b805b8042e02be010b80d58042e0216019b82c68066e0bc6019b82f48066e085e030e80bbc12ac02ef07dd00bbc1f6c02ef001500bbc07dc03e5014b83028052e0a4e088a8022c1404008b08f10022c13e4008b04b10022c1f94008b07d30022c1f44008b07cf0022c01140297008100a5c05dc0297081b03f7401d609620075803a8052e0102014b83fe8052e01ba01628023c01ac008f04f50023c01c4008f04f70023c00fc008f00590023c12c4008f04af0023c12b4008f04ab0023c12a4008f07df0023c1f74008f07db0023c0044008f000d0023c010c008f00750023c0204008f07fd0023c2024008f08110023c2034008f00dd0023c15bc008f050b0023c15a4008f05550023c156c008f05650023c14ec008f088b0023c067c008f08f10023c140c008f01870023c05bc008f019b0023c1344008f01470023c052c008f001b0023c00dc008f008b0023c0294008f01f70023c098c008f00330023c011c034b00ed00d2c1354034b08c300d2c159c034b03a300d2c1034034b03f700d2c13a4034b046700d2c097c0ae9019f83eb8067e0fa2019f827c8067e09f6019f81d68067e075e019f81d08067e1186019f847b8067e10da019f818f8067e0776019f815080a720337005900cdc01ac033704f700cdc13d40337003f00cdc12a4033704b100cdc01c40337001100cdc00340337004300cdc12b40337007500cdc0204033707fd00cdc03740337050b00cdc15bc0337056500cdc222c0337055b00cdc20340337081100cdc2024033704af00cdc12ac033707df00cdc1f74033707db00cdc061c0337016f00cdc066c033f038300cfc0e14033f037900cfc15d4033f019d00cfc006c033f003700cfc098c033f003300cfc0964033f04d500cfc0a24033f028b00cfc15ac033f056700cfc1034033f03eb0211406760aea019d803880676095e019d83ef806760fb6019d80648067602b6019d82b58067604b2019d81328067604f6019d80198067601da019d826a806760ace019d82068067607d6042280cdc061c0337005900cdc12a4033704ad00cdc12c40337006b00cdc13dc0337000d00cdc01d40337008100cdc1ff4033704f500cdc03740337050b00cdc15bc0337056500cdc222c0337055b00cdc15540337056900cdc20340337081100cdc12ac033707e100cdc1f74033707db00cdc05ac0337001b00cdc022c033700a500cdc098c0337018f00cdc011c033708c300cdc1134033703a300cdc064c0337055700cdc020c0337008700cdc1374033704b900cdc01e40337042b00cdc03ac0337046700cdc09540ae90193819a8064e05fe032a8023c063c008f055b0023c1554008f050b0023c12c4008f07eb0023c1f84008f07dd0023c1f6c008f07d70023c1f54008f07d30023c1f44008f08230023c112c008f081f0023c05e4008f02030023c155c008f004700c9c021c032704b900c9c0cac0327032900c9c0ccc032704bd00c9c15640327012100514063e0ab6018f82aa8063e0ad2018f82858063e0ade018f83f08063e0fb6018f83eb8063e1042018f84618063e0896018f80bc8063e0aae018f80418063e104e008680bcc0cd402f3032b00bcc0cb402f302fd00bcc0c7c11ed016b82ad805ae0aaa016b82b4805ae0ade016b8261805ae018e016b8064805ae0aae016b82b5805ae088a016b80b5805e606560179817f8230a02df00fd00b7c040c0095016b82ad805ae0986016b8062805ae065a016b818b8156201bb00dd00b5c140c02d708f100b5c13ec02d700df00b5c0e0c02d7037700b5c0b8402d705b300b5c16f402d7051100b5c226c111500df816e8037e05c600df844d8037e05ca00df82a38037e0aa200df82848222a01bb00d7006ec0e0c01bb0377006ec0b8401bb05b3006ec16f401bb0511006ec106c111500d7816e8035e05c600d7820d8035e05ca00d782a38035e0aa200d782848222a010304b10040c1fa4010307d30040c1f44010300450040c066c0ff1007582dd801d60ada007582a7801d606ee0075817280b8a00d707e90035c1f9c00d707e50035c1f4c00d707d10035c1f3c00d705050035c24ac00d700c10035c13e400d704fd0035c201400d7080f0035c01ac00eb07ef003ac05e400eb01a3003ac1fc400eb081d03fc401ae0fd2006b83f3801ae0fa6006b83e8801ae1032006b840d801ae0fe2006b80d281fe2009b07e90026c1f94009b07d30026c1f3c009b01750026c0664009b07ef0026c206c0ff1003f8035800fe0966003f802c800fe0962003f8257800fe095a003f8255800fe0952003f83f0800fe0fbe003f83ee800fe0fb6003f803a800fe0022003f8006800fe0086003f801f8013609a2004d80a180136028a004d80a3801360036004d801b8013600aa004d806f801360066004d80268020610120081803d80206106a0081841d8020601ba008182e3801f60ada007d8290801f60c02007d83ff801f609ae007d826a801f605ba007d8171801f60732007d81c5801f60722007d8175801f60c16007d80d5801f60396007d8310801f60c4a007d822c801f608e2007d8243801f6113a007d84538222a00f704ad003dc1fa400f707d3003dc1f3c00f707f9003dc04e400f70199003dc04bc004d) (ReplayFast.packedGroup 4 0x4783668011e0d92004783628011e0d820047835f8011e0d7a0047835d8011e0d66004783568011e0d4e004780228011e0036004783408011e02ee0047802a8011e04c6004783418011e09ae004780e58011e00a6004780a68011e0286004780918011e024e004783488011e0d420047812c8011e0d460047841c8011e09da0047834d8011e0ff2004783498011e0342004783458011e00fe004783448011e10ae004784458011e111e004782438180a008b04ad0022c0b8c008b03950022c0b74008b04d90022c01c4008b00430022c12cc008b07e90022c1f7c008b07dd0022c1f4c008b07cf0022c031c008b00c50022c0324008b01470022c0554008b014f0022c03bc008b00530022c206c008b02670022c1fe4008b02570022c0664008b02370013400fe0952003f802c800fe00d6003f827a800fe09ee003f801f80116008e004582808011611e20045827c80116100a00458022801d60ffa007580b1801d60a0200758478801d609f200758402801d6008a00758406801d6102200758404801d60ffa007583fb801d6095a0075803a8042e0186010b827d8042e00e2010b82588042e0fae010b806f8042e09a2010b81be8042e06fe010b81c08042e0706010b81c28042e06f6010b81ba8042e06de010b81708042e1136010b805d8042e01ee010b81d58042e073e010b81ea8042e078e010b80958042e021601b1843d806c6111201b1845a806c6118201b18315806c60aa201b18436806c611ee))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4781758011e0256004781ca8011e0722004781c58011e07320047816e8011e09b2004783348011e0cd6004783378011e0cea0047833c8011e0cfa004780388011e0086004782598011e0956004783f48011e0fbe004783ee8011e0fb6004783e98011e0296004781458011e0dbe0047847d8011e0dba0047836d8011e0db20047836b8011e0da2) (ReplayFast.packedGroup 0 0x4782568011e05c6))))
def a9 : List (Nat × Nat) := [(31,0x3601900b804401e005), (34,0x1fc0c105f027c13408e04001fc0dc05a028013c082031017007803a01a00c805c022005), (35,0x4de251125891c1fc0f206d03581820be04f826811c06e02d014009e041017007803a01a00c805c022005), (38,0x22e05a02b013808e005), (61,0x7202d015808203f00f006c02e005), (62,0x1820be05a826812c08e03981740b204100f0074032005), (64,0x1c80b405600f0070036005), (107,0x36819e0c105f027c1340960470078038005), (110,0x36818209f04d025811c0410170078038005), (111,0x36818e0c105f027c1340960470078038005), (165,0x1fc0f206d03580fc005), (181,0x19e0be04f02380820310170078022005), (183,0x19e0c104f02380820390170078032005), (187,0x1c008003081780b80500180080022005), (188,0x3b81d60c105f02bc1520a2049023810802e), (199,0x94033c1820be04f02380ce03801800b803c005), (201,0x77039c1820be05782a411c02e), (205,0x1dc0e506802c00e0005), (206,0x8003f81ae0cf060828013c07a03701780b805002080f807003100f0064022005), (207,0xe383c81c80d706a02bc14409d04d024811c005), (210,0xe406a033015809c005)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6f90023c1bf4008f07010023c1c24008f07110023c0034008f00710023c00fc008f04ad0023c12a4008f07e90023c1f54008f00450023c21dc008f01a10023c1dac008f02df0023c0e54008f02eb0023c01f4008f07170023c1c64008f071f0023c1c9c008f072f0023c1cd4008f073b0023c1d0c008f07490023c23b4008f00950023c1d8c008f076f0023c1de4008f07890023c011c036f050300dbc23c4036f04f900dbc13ec036f093500dbc05fc036f018100dbc0eb4036f03af00dbc23dc036f02c300dbc2134036f01b100dbc230c036f093300dbc0064036f079f00dbc1d94036f079500dbc1dcc036f078d03bd406c6096601b183ef806c60fba01b18411806c600ea01b1841b806c6107201b182dd806c60c1601b182f2806c6065a01b18091806c6087a01b18224806c600a601b1830c806c60c5201b18133806c6052e025e8023c1e4c008f04a90023c0034008f04ad0023c0684008f02df0023c0e54008f007d0023c0bac008f038b0023c0e64008f00430023c2154008f00110023c12cc008f00710023c00fc008f04af0023c12ac008f07eb0023c1f84008f07df0023c1f74008f07db0023c1f5c008f01850023c061c008f01830023c011c0363001b00d8c00dc0363005500d8c022c0363026300d8c01440363005300d8c135c0363014d00d8c054c0363014300d8c04b40363012300d8c049c0363012900d8c00cc0363011d00d8c13540363005f00d8c1e640363079700d8c1e840363078f00d8c1e9c036301ab00d8c1ebc036307b700d8c03c4036308c300d8c01ac0363081b00d8c1efc036307c300d8c1f1c0363090300d8c2414036307c500d8c1f24036301b100dbc112c036f01b500dbc0cb4036f017900dbc12e4036f031d00dbc021c0b1901b182cd806c60b5601b1821a806c608b204808078c0e8c01e303f70078c13a401e304610078c119c01e302570316401ae1046006b803a801ae0b76006b82d1801ae0896006b818b80cb2008f04ad0023c0684008f02df0023c0e54008f007d0023c0bac008f038b0023c0e64008f04b30023c01c4008f04af0023c1f7c008f07dd0023c1f6c008f00c70023c0314008f00c90023c056c008f01470023c0554008f014f0023c011c00d700530035c03cc00d700570035c099c00d704d70035c072c00d700330035c047400d704d50035c06ac00d7006b0078c03c4036308c300d8c0e8c036303f700d8c13a40363046100d8c119c036302570316403c6104600f180b4803c60b7600748035c047400d7007d0035c12b400d707e90035c1f4c00d707cf0035c206c00d708210035c1fe400d708c30035c066400d7006b0013401f6022e05788035c072400d701690035c12e40131004783eb8011e0b6a004783038011e0b06004782c98011e0c12004780788011e088a004784108011e02f208c28022c1f5c008b00b50022c1bd4008b07d30022c1be4008b06fd0022c1c04008b07090022c1c44008b07e70022c1f94008b07d50022c1ddc008b088b0022c041c008b08610022c2194008b08690022c1c5c008b074d0022c1d5c008b005f0022c1c64008b07950022c1c7c008b078d0022c1c9c008b077d0022c1cbc008b076d0022c1cd4008b07650022c1cec008b075f0022c1d0c008b07530022c23b40e91004380068010e0022004380388010e007e004382568010e095200438021801160ffa004580228011e0706004781bb8011e05c2004782d98011e0b7a004782888011e0342088a8022c1ff4008b04b30022c12ac008b07df0022c1f74008b07db0022c0b74008b02e30022c1364008b01a10022c0bac008b012b0022c071c008b00510022c0154008b01fb0022c006c008b015b00764010e0952004380068010e00e2004380088010e00860045825980116007e00458256801160956004583ef801160fba004583ed80116008a004780358011e0702004781c18011e06ee004781b78011e05c2004782d78011e082e004780918011e0a06004780298011e11e20047802a8011e126a004780238006a00d708850035c12cc00d700710035c12bc00d704ab0035c1fa400d707e70035c1f7c00d707dd0035c1f6c00d707d30035c0b7400d702e30035c228c00d704170035c0e6400d7038b0035c0e4400d703950035c140c00d708f10035c13ec00d709350035c011c00d7001b0035c00dc00d700550035c014400d700530035c053400d7012d0035c049c00d700330035c047400d704d50035c01f400d707f90035c01d400d701d70035c208c00d701cf0035c06ac00d7006b00d8c230c0363011702bc40116001a0045825680116095200458022806c6070601b181bb806c605c201b182d9806c60b7a01b18288806c6111601a1820d80686113601a182818068609f608f08022c12a4008b000d0022c01c4008b00110022c010c008b04b30022c00fc008b04af0022c12b4008b04ab0022c1f7c008b07dd0022c1f6c008b02dd0022c0b8c008b03990022c0e2c008b03910022c0e54008b02eb0022c01140343050300d0c23c4034304fb00d0c24d40343089b00d0c04ac0343004700d0c006c0343003700d0c01540343005100d0c014c034304d700d0c072c0343014d00d0c049c0343011d00d0c00cc034304d500d0c06ac0343006b00d0c01f40343007500d0c208c0343010b00d0c2394034308e900d0c121c0c4d010b80838230a00fb007d02e3401d60fd6007583f4801d60faa007583e9801d60ff2007581038207a00d708cd0035c04cc00d708d50035c11bc0b7d004780388011e018e004780628011e0192004780ad8011e02aa004780a7803ba008b04ad0022c12a4008b02e30022c0bac008b038b0022c0e64008b02dd0022c1364008b000d0022c0044008b00710022c00fc008b01870022c05f4008b01830022c0f5c008b03d30022c0f6c008b03cb0022c106c008b041d0022c1b54008b06ab0022c1ac4008b06b70022c04ac008b00470022c2394008b08e90022c18ac008b028b0022c011400d701770035c135c00d701cb0035c121c0c4d) (ReplayFast.packedGroup 3 0x7e90023c1f54008f07830023c011c036f087b00dbc2204036f08b500dbc2304036f08e700dbc23ac036f076b00dbc017c036f071700dbc1e54036f071900dbc1e34036f071f00dbc1c9c036f072f00dbc1cd4036f073b00dbc1d0c036f074900dbc23b4036f009500dbc1d8c036f076f00dbc1df4036f077700dbc008c036f00b900dbc175c036f059900dbc0d3c0691004780218011e10aa004780068011e00e2004782548011e008e01b783fd806de004601b7805c806de126201b78445806de0b9e01b782c8806de11e201b78434806de0b6601b7819a806de05f601b78281806de036a01b78195806de089a010a8023c1e0c008f07d70023c02d4008f06f50023c1f4c008f00430023c2154008f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x9983ef802660fba009983ed802660b5e0099809180266025e009980298026600aa0099802b8026600360099801980266018e00998062802660192009980ad802660356009980e480266097200988023c1f5c008f00b50023c1bd4008f07d30023c010c008f08550023c1be4008f06fd0023c1c04008f07090023c1c44008f00710023c12b4008f) (ReplayFast.packedGroup 0 0x9982598026600e200998257802660956))))
def a10 : List (Nat × Nat) := [(33,0x60827c13404f020807803a01900b804401e005), (34,0x96c1e40da06b02480ac005), (35,0x1b40c105f027c0b404f020807803a01900b804401e005), (53,0x3ac19e0be05802380cc05a02b00b8058005), (58,0xe406a03301680ac005), (62,0x17c0b0051823805c005), (76,0xeb070033c1820ba05802b813e08e037019c0c205e028013c08c04101c00dc05c01d00d0064022005), (120,0x2fc0e706f03601ae0cf04b02000f006e02f015807c005), (133,0x3c81d40e607203681ac005), (208,0x37c1ae09f), (216,0x1d60e005f02e81600aa04701b80cc05e02d015808202e0100074034005)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4ad0023c12ac008f04a90023c1f7c008f07dd0023c1f6c008f004700efc1ff403bf01c300efc140c03bf08f100efc13e403bf04fb00efc24d403bf017f00efc060403bf01df00f2c074403cb04c300f2c0e5403cb001b00f2c0b7c03cb005500f2c068403cb005100f2c071c025501df83fe8077e0fee01df84008077e09aa01df82598077e095a01df82558077e0fd601df83f48077e0fca01df83ef8077e0fba01df83ed8077e0faa01df83e98077e0f9e01df826d8077e05d601df816f8077e034201df82098077e03aa01df80ec8077e00a601df802a8077e04ce01df800d8077e02b601df80a38077e04b201df812b8077e048e01df840f8077e040201df81048077e004e01df811a806ba03b304b300ecc12ac03b307df00ecc1f7403b307db00ecc053c03b3015300ecc050c03b3001b00ecc015403b3026300ecc014403b30807012c407560c56014a80e8c01f403a304b300e8c12ac03a307df00e8c1f7403a307db00e8c072403a3005300e8c015403a3001b00e8c031403a300c900e8c056c03a301b900e8c16d403a3060900e8c073c03a3060d00e8c181c03a3013304614073e087a014080e4c1ff40393085500e4c12cc039304ab00e4c1f7c039307dd00e4c1f6c039307d700e4c053c0393012300e4c006c0393005500e4c0144039301c700e4c04ac039305df00e4c0ebc039302c3047b4070e0ffa01c380068070e002201c382598070e095601c382548070e0fbe01c383ee8070e0fb601c380c28070e037601c380db8070e098601c381ca8070e003601c3816f8070e00aa01c380d08070e00a201c380e3804aa036f01bb00dbc1ff4036f04b300dbc12ac036f07df00dbc1f74036f07db00dbc01f4036f01b700e1c07240387014f00e1c070c039f001b00e7c0b7c039f005500e7c0684039f005100e7c071c025501c9825980726095601c983ef807260fba01c983ed8072600a601c9802a80726003601c9806380726019201c980ad80726037201c982da807260c1a01c98303807260b2601c9830480726118601c982228064a0387038b00e1c0e640387007d00e1c12cc038704ab00e1c1f7c038707dd00e1c1f6c0387014f00e1c04b40387012300e1c04a40387001b00e1c01540387005100e1c135c038701c700e1c0474038705b500e1c1834038705df00e1c1684038708c300e1c1134038703130196406ee05d601bb820880b7a036f007d00dbc12cc036f04ab00dbc1f7c036f07dd00dbc1f6c036f07d700dbc06dc0377005300ddc01540377001b00ddc031c0377015b00ddc06e4037705b500ddc164c0377044b00bc406e6038e00f280dbc12cc036f04ab00dbc1f7c036f07dd00dbc1f6c036f014f00dbc04a4036f001b00dbc0154036f005100dbc071c036f05b500dbc1684036f044b00dbc0c5c0659018382598060e00e2018382578060e0956018383ef8060e0fba018383ed8060e00d6018380298060e00aa0183802b8060e0036018380aa800ca00d700710035c12bc00d704ab0035c1f7c00d707dd0035c1f6c00d7014d0035c053c00d700330035c00dc0035004780218011e10aa00478023801ae058a006b83eb801ae0952006b8006801ae095a006b8454801ae05be006b81ca801ae00fa006b847b801ae05d6006b81c5801ae0732006b8163801ae114a006b8442801ae0022006b8038801ae007e006b80358060e0a06018384788060e09f20183827d8060e126a018380bf8060e0302018384248060e07620183804c8060e1186018384118060e03620183803a8060e11c201838195816ea00d707e90035c011c00d708790035c1dac00d707d70035c02d400d706f50035c1f4c00d700430035c215400d706f90035c1bf400d707010035c1c2400d707110035c1f5400d704a90035c003400d704ad0035c22a400d702df0035c0e5400d7007d0035c1c5c00d707190035c1c7c00d707270035c1cbc00d707350035c1cec00d707430035c1d2400d708ed0035c025400d707630035c1dbc00d7087f0035c1ddc00d7077d0035c1e1c00d707930035c0b1400d708f70035c0bac00d703910035c0e2c00d703990035c1f7c00d704af0035c12cc00d702ab0035c198c00d702c70035c22b400d708a50035c221400d700110035c01c400d7003f0035c12ac00d707eb0035c1f9400d707dd0035c1f6c00d701850035c061c00d7017d0035c060c00d706c30035c1ac400d7006b00dbc0264036f005f00dbc1e64036f08c300dbc1e54036f07a100dbc1e2c036f07a700dbc1e04036f07af00dbc1dcc036f076500dbc1d74036f011100dbc1cb4036f05bb00dbc16bc036f073300dbc1efc036f012300dbc1cdc036f090100dbc014c036f073d00dbc1ef4036f005500dbc1d14036f001b00dbc1d2c036f00c700dbc0324036f08ef00dbc162c036f07b500dbc1d54036f043f00dbc10b4036f045100dbc0fa40e990111822680446060a032a804cc178401330607004cc047401330123004cc0a44013301cb0079401ae00e2006b83f0801ae0fba006b8411801ae1166006b802f801ae0f2e006b83c7801ae0132006b803a801ae00d6011180d88044610720111841d804460bca0111825f8044602520111806280446097a01118088806de023e00a2804cc22cc013307d7004cc01f4013308f7004cc12cc013304ad004cc12ac013307e9004cc1f84013307dd004cc1f6c013307d3004cc1f3c0133081b004cc1fe401330199004cc009c0133002d004cc1a440133009900dbc112c036f01b500dbc1b54036f032d00dbc05e4036f084900dbc211c036f08f900dbc0c5c036f06ab00dbc1964036f06d300dbc0be4036f02a500dbc196c036f06cf00dbc19cc036f065d00dbc1b2c036f065f00dbc1b1c036f066100dbc1b04036f066500dbc1afc036f066700dbc1af4036f066d00dbc1ae4036f067100dbc1ad4036f067700dbc1abc036f067b00dbc1aa4036f067f00dbc1a94036f068500dbc1a74036f068d00dbc1a5c036f069500dbc1a3c036f069f00dbc1a1c036f069900dbc053c0d01) (ReplayFast.packedGroup 3 0x310021c13540087000d0021c0044008704b30021c01c4008704ab0021c1f7c008707dd0021c1f6c008707d70021c010c008f004700efc0dfc03bf038300efc0e1403bf02db00efc0b3403bf037b00efc0ddc03bf05b300efc16dc03bf05af00efc170c03bf012300efc014c03bf005500efc038403bf001b00efc031c03bf00c900efc056c03bf058b00efc16e403bf01df00f2c136c03cb042300f2c0fbc03cb03f104364077e09aa01df83f08077e0fbe01df82da8077e035601df80f08077e0b7e01df80798077e085e01df80e58077e08da01df82e08077e09ce01df822c8077e01b205aa8023c010c008f08550023c00fc008f01830023c2004008f000d0023c0044008f04b30023c01c4008f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4700efc015403bf001b00efc031c03bf00c500efc032403bf055700efc156403bf056b00efc0d5c03bf042f00efc128c03bf046d00efc0e6c03bf04e700efc0da403bf0367022d4011e0966004783ef8011e0fba004780288011e00a6004780e58011e099e004780938011e0ae6004782ae8011e093a004781aa80e6a0087003f0021c060c0087) (ReplayFast.packedGroup 0 0x23c15c4008f05650023c15a4008f056f0023c12ac008f07dd0023c1f6c008f))))
def a11 : List (Nat × Nat) := [(33,0x30413e04f020807803a01900b804401e005), (35,0x6c030417c0b005002780f0061027810404001e00e8068022005), (53,0x60816009e04101e8064022005), (76,0x8003941c00dc05e02e80bc050020808003a005), (136,0x73833c17c0b0057823810e02e), (193,0xc102c013c08201d00d0064022005), (219,0x67830417c0b004f825812408e02f016c0a004f02080b804001e00e8068022005), (220,0x1c008003081780b605001e008003a005), (221,0x70833c1820be04f825811c01e), (225,0x67830417c09f04b02480b604f020808003c01d00d004401e005), (228,0x70031c1820a204f826c0b604f023810407a02000e8068022005), (231,0x1e20eb06382f81600af04700b8058005), (232,0x70031c1820be058027c13608e02f016c0a004f023810405c02000e8068022005), (234,0xfe06d03580fc005), (236,0x1fc0c103f81b80bc05b027810407a02000e8068022005)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7d3009bc1f3c026f004d009bc009c026f002d009bc04dc02750089817580226011201cb820580b7a02770501009dc23c4027704fb009dc13e4027707d7009dc04ec0397058300e5c011c0397051b00e5c17bc0397041700e5c0eac039702dd00e5c0b1411ed013b8280804ee11e2013b827d804ee09f2013b8259804ee00e2013b8257804ee0956013b83ef804ee0fba013b83ed804ee0396013b802a804ee00ae013b80b2804ee002a013b8019804ee03de013b826a804ee03d2013b80d5804ee02be013b8267804ee025a013b8091804ee024e013b8094804ee027601e584468079603ce01e582038079603ca01eb82e2807ae0bf201eb805d807ae093a01eb822c807ae06aa01eb844f811c203cb07cf00f2c0eac03cb03a700f2c1b9403cb077700f2c1ba403cb01e500f5c078403d7071100f5c1c240e0101e784528079e114602dc80f2c1fa403cb088d00f2c1dac03cb07d500f2c1e0c03cb040900f2c219c03cb005f00f2c1e5403cb078d00f2c1df403cb076f00f2c1d8c03cb009500f2c23b403cb074900f2c1d0c03cb073b00f2c1cd403cb072f00f2c1c9c03cb071f00f2c1c6403cb071700f2c2304020d01e183eb80786016a01e1837a807860fa601e183e8807860df601e1837e807860dee01e1837c807860de601e1842181bb20397050100e5c23c4039704fb00e5c13e4039704b300e5c01c4039704af00e5c12ac039707df00e5c1f74039707db00e5c01440397005300e5c135c039701cb00f0c133c03c3012300f0c049c03c3012900f0c04ec03c301ab00f0c00cc03c3003700f0c005403c3018b00f0c078403cb05f100f2c15fc03cb05f700f2c024c03cb05fb00f2c176c03cb059d00f2c17cc03cb08c300f2c10d403cb047b00f2c127c090901e183eb80786075601e181d380786075201e180f080796110e01e5820b8079605ba01e5816380796058a01e582be823da03c307df00f0c1f5c03c301e100f2c0e4c03cb039900f2c0b8c03cb085500f2c03d403cb087b00f2c239403cb08eb00f2c172403cb02ab019e40786023a01e180558078601ea01e180858078610aa01e1842b807860a1e01e1828b8078606320362809dc1404027708f1009dc13ec027704f9009dc06f40277013b00f0c17c403c3057f00f0c024c03c305fb00f0c176c03c305c500f0c167403c305f900f0c230c03c3049d00f0c116403c3043500f0c11ec0915013b80de804ee0756013b81d3804ee027601e181718078605be01e1842a80786115200f480dec189c037b062300dec12740155013b83eb804ee0732013b81c8804ee0156013b8069804ee01ea013b820b804ee05ba013b8163804ee058a013b82be823da01eb004503c14034e10a600d3842b8034e0a4600d382898034e0a4a00d3822c80cf2015708e50055c23a4015704870313401fe0086007f8280801fe11e2007f827c801fe100a007f827d801fe007e007f8256801fe0952007f83f4801fe0fa6007f83e8801fe0f9e007f805f801fe001e007f840d801fe1042007f8416801fe105e007f8412801fe005e007f8069801fe032e007f8013801fe0ff2007f8016801fe0ffa007f8044801fe008e007f803f802ae118200ab82bf802ae074e01068044c0bac011301bb0044c0b7c011301a1005d401fe0ffa007f8259801fe00e2007f8257801fe0956007f83f0801fe0fbe007f83ee801fe0fb6007f80e3801fe00a2007f802a801fe00ae007f8047801fe01ea007f80b2801fe002a007f8019801fe0112007f8269801fe03de007f80c5801fe09aa007f80d5801fe00fe00ab80af802ae025e00ab809d802ae015601bd80d7806f605be01bd80d0806f6017601bd820e80752035f085500d7c0364035f07d700d7c0e64035f039100d7c0b64035f010d00d7c0384035f05f700d7c17f4035f058f00d7c17cc035f08c300d7c10e402f100e1842a803860a0200e184788038609f600e1827c803860fae00e181d580386074e00e1847b8038603aa00e1842780386089e03de806cc140401b308f1006cc13ec01b304f9006cc16c401b305b3006cc16f401b303a70445401fe0286007f8091801fe024e007f803f802f2008f05010023c23c4008f04fb0023c13e4008f05ef0023c0e9c0255004382598010e00e20043801f8010e0956004382548010e0fbe004383ee8010e0fb6004380088010e001a004380c18010e1002004380188010e0086004782b68011e0ab6004780238036609a200d981bf80366070a00d981bc8036606da00d981b9803660aea00d982b0803660abe00d980918036600a600d9802a8036601c200d9808d8036603f600d9813380366003600d9806380366019200d980ad803660aae00d982b58036601b201af80d7806f6049601bd80f1806f6022a01bd80738096a035f04d500d7c1fa4035f07e500d7c1f4c035f07f900d7c06f4035f01af00f0c08d403c3094300f0c092403c3007500f0c24d403c3022500f0c23c403c3025700f0c06140a0500d9826a803660fc200d983ef80366035600d980f0803660ae200d9807680366085e00d980e58036608da00d982b98036609ce00d9822c8036601b2055c8023c01c4008f055b0023c077c008f04b30023c12ac008f07df0023c1f74008f07db0023c011c03cb01e700f2c006c03cb005500f2c014c03cb04cf00f2c04b403cb01e500f5c12840ae501e782ad8079e0aaa01e782b48079e0ade01e780628079e019201e780b58079e0ad601e782818079e11e201e7827d8079e026601e780e78230a03cb055b00f2c155403cb056900f2c15bc03cb04b300f2c1f7c03cb07dd00f2c014403cb005300f2c135c03cb012d00f2c048c03cb012900f2c15cc03cb056100f2c156403cb031300f2c0cb403cb033100f2c234c03cb08c300f2c10d403cb047b02424011e03060047826a8011e0966004780388011e095e004782558011e0ace0047817a8011e0356004680efc12cc03bf04ab00efc1f7c03bf07dd00efc1f6c03bf04c300efc0ccc03bf001b00efc156403bf005500efc04a400a5) (ReplayFast.packedGroup 3 0x14d8018807d2025b04b30096c12bc025b07df0096c1f6c025b04cf0096c0534025b012d00dec048c037b012700dec04a4037b003300dec06ac037b01bd00e5c22340397040900e5c21cc0397013b00e5c0b74039702e300e5c0f540397039900e5c0e440397039500e5c114c039700d300e5c186c1115013b83eb804ee10aa013b809d8072e118201cb82f38072e058608f680dec06f40397013b00e5c0b74039702e300e5c0f540397039900e5c0e440397039500e5c066c039700d300e5c042c0397088b00e5c223c0397060300e5c167c039704350240404ee020e013b83eb804ee10aa013b8445804ee11ee013b816181772026f04ad009bc0224026f0501009bc23c4026f04f9009bc2014026f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xd183ea803460fa600d183e780346075600d181d380346075200d1809680346027e00d1816e80346027600d1826680346026200d1801880346006600d180ac8034601fa00d180808034603ea00d1801380346101600d1806a80346022a00d18262803420063003100a6c07bc02bd013f826c804fe083a013f80ea804fe027e014d81458053602be) (ReplayFast.packedGroup 1 0xd1826980346096600d183ef803460fba00d180e38034600a200d180fd8034602ca00d1808d8034600ae00d183fe803460fee00d1840280346095e00d18256803460fb6))))
def a12 : List (Nat × Nat) := [(24,0x5000c2059028810407c03c0180080032017), (33,0x18204f020807803a01900b804401e005), (35,0xe006d018009c005), (63,0xc105f027c082030017007803a01900b804401e005), (68,0xe106082f813e096047013803c005), (85,0x2000f306e02f00f8005), (104,0x1c00cf063830417c09f04701c00c205b028811c082030017808003c01d00d006402e005), (105,0x2f017009303e01e0068005), (108,0x1b40ae049013805c005), (112,0x3781b40d006782bc14409b04701f809c005), (122,0x3c81b40d604901680ac005), (155,0x6082f813e08e02d0138082030017807803a01a00c805c022005), (157,0x3681ac09f04d8218074005), (215,0x3981b40d8068030417c0a2050827c13608e03f01e00e004e02080b8050005), (239,0x6082c415e09e027810404001e00e8068022005), (240,0x15f0a7e005), (243,0x3741b60be04f825811c01e)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x12f003fc075400ff028b00af401ae01ba006b842a801ae1102006b80d0801ae05be006b81ca801ae05ca006b803e801ae0a96006b82a0801ae0596006b8426801ae065a006b8225801ae089a08c2802bc037400af0855002bc010c00af00fd002bc011400af02bb02a84010e10aa004383eb8010e1102004380d08010e05be004381ca8010e05ca0043803e8010e0a96004382a08010e0a86004381618010e11ee004380888010e1186004382258010e063a032c8018c1e0c006304ad0018c06ec006300710018c12ac006307e90018c1f9c006307dd0018c1f6c006307d30018c053c006301530018c050c0063006b0018c006c006301770018c1354006308010018c06ac006301190018c098c006304d70018c00c4008704cd0021c0484008701250021c0734008701d30021c075c008707f90021c2074008708390021c20ec0087009b0087400c601ba0031842a800c600620043807e8010e008a0043815d81542006308810018c0684006300f10018c0b7c006303990018c0e44006303950018c0b940063010d0018c01f4006305410018c150c006308c30018c112c0063031d01964004e00e20013801f8004e0956001382548004e0fbe001383ee8004e0fb6001382598004e0086001382808004e11e20013827c8004e09f6001384028004e01a20013803f8004e09a2001381c18004e070a001381bd8004e06ee001381b78004e01aa001383fe8004e0062001382d88004e0bfa001382ed8004e0176001380618004e0246001380d08004e112a001380298004e00260057802a8015e0bde0057800a8015e09a604228018c12a40063003f0018c010c006305010018c23c4006304f90018c2014006300d10018c01fc006304d10018c0e0c006303850018c0dec006303770018c0dbc006300d50018c1ff4006307f70018c13ec006304b30018c01c4006304af0018c12b4006304ab0018c1f7c006307dd0018c1f6c006303a70018c0754006300fd0018c048c0063024b0018c014c006300550018c015c0063011b0018c099c006301130018c004c006300470018c03dc006304110018c2154006300d90018c030c006300af0018c025c006300150018c0694006304d30018c20b4006304230018c0974006304d50018c05640065001383ee8004e0966001383ef8004e007e001380388004e00a6001380fd8004e02ca0013826d8004e038e001381458004e03ba001380dc8004e03ea00138009800c201fb0517007ec177401fb05e70445403560a0200d584788035609f200d5840280356096600d5803880356095a00d58255803560fd200d583ef803560fba00d583ed803560fa600d583e780356009a00d5801380356005a00d5806a803f60bea00fd82d8803f60bfa00fd82ed803f60ff200fd8061803f6024600fd80d3803f600a600fd802a803f602ca00fd800a803f6013e015e806ac034401ab0501006ac23c401ab04fb006ac13e401ab07d7006ac0eac01ab039f006ac03f401ab00d50080c21e4020308870080c105c020302e10080c2294020302c50080c23dc020308b70080c160c0203086d0080c0f8c084900d582808035611e200d5827c8035609f600d581d38035601a200d5825980356095600d583f4803560fbe00d583ee803560fb600d583e980356008e00d580ea8035601aa0101807b8040602460101842a8040600a60101806c8040601ea0101802a8040602ca01018061804060ffe0101800a8040602be010183fc80406034e009e807ec140401fb08f1007ec13e401fb04fb007ec0e9c01fb03ab007ec034401fb04b3007ec1f7c01fb07dd007ec1f5c01fb00fd0080c221c020304170080c0b84020302c50080c23dc020305790080c15f4020305890080c030c020301230080c0a2c0203015f0080c059400a500fd8259803f60fbe00fd83ee803f603aa00fd8145803f601aa00fd8091803f600a600fd80b2803f602be00fd8061803f60a2200d8806ac145c01ab05e7007a403460a0200d184788034609f600d1827c803460fae00d1805a803460dea00d183f4803460fca00d183ea803460fa600d18285803460ac600d182b4803460aaa00d18387803460aca00d1837c80346074e00d181cf8034600be00d1838b803460ed600d1837e803460eee00d183a6803460f2a00d18380803460f1600d18384803460f0200d1838a803460ee600d1838d803460eca00d18390803460eba00d18394803460eaa00d183988034611de00d1839b803460e9600d183a281cf200ff0043003fc140400ff08f1003fc13e400ff0805003fc13ec00ff04b3003fc01c400ff003f003fc12bc00ff04ad003fc12a400ff07e9003fc1f7c00ff07dd003fc1f6c00ff07d7003fc1f4c00ff07d1003fc1f3c00ff0089003fc01fc01a304c30068c030c01a300c70068c031401a300130068c032401a3015b0068c055401a3014f0068c01f401a300bf0068c003c01a300530068c206c01a308210068c065c01a300570068c1fe401a300330068c1ff401a304d50068c011c01a301c70068c03cc01a301ab0068c136401a301dd0068c0b7401a302df0068c215401a303990068c0e4401a301af0068c036401a3010d0068c034401ab05f7006ac17cc01ab01cf04614034610aa00d1827d8034609f200d181d580346079200d1847b80346109a032c803fc12a400ff04ad003fc010c00ff0089003fc140400ff08f1003fc13e400ff0805003fc13ec00ff04b3003fc01c400ff003f003fc12ac00ff07df003fc1f7400ff07db003fc1f5c00ff007f0068c04dc01a307f70068c1ff401a300470068c071c01a300510068c015401a302670068c005401a304d30068c062c01a300d1006ac17c401ab057f006ac146401ab05f7006ac17b401ab0093006ac02ec01ab05f3006ac230c01ab01a1006ac0ebc01ab03a1006ac208c01ab02dd006ac0b7c01ab08f7006ac21b401ab01a5006ac0e6401ab0395006ac0b0c01ab0431006ac20b401ab0829006ac176c01ab0453006ac04c401ab0439006ac17f401ab01dd006ac0a2c04ad) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x57839a8015e0e76005783a18015e0e92005784768015e012a005783b18015e00ae009784008025e0066009780fc807c200af00dd002bc215400af07e9002bc015c012f04cd004bc01ac012f0777004bc0114012f087b004bc22d4012f076b004bc017c012f076f004bc1e54012f078d03be401fe095a007f80dd801fe00e2007f8257801fe0956007f83ef801fe0fba007f83ed801fe0036007f801b801fe02c2007f80fb801fe00fe009784008025e0066009780ac807c200ff04ad003fc037400ff0855003fc1e0c00ff07e9003fc1f4c00ff07cf003fc015c00ff04cd003fc01ac00ff0045003fc1ffc00ff0551003fc1fe400ff02e5003fc066400ff02df003fc009c00ff041d003fc00b400ff) (ReplayFast.packedGroup 2 0x3183eb800c6016a0031837a800c60fa600318256800c601ba0031842a800c60df20031837e800c60e0200318384800c60e22003183c1800c6037600318038800c6095e003183ef800c60fb6003183ea800c600620057803f8015e0986005780ad8015e02aa0057803e8015e0e2e0057838c8015e0e3e005783938015e0e5e))))
def a13 : List (Nat × Nat) := [(9,0xc1020807803a01900b804401e005), (24,0xda067830417c09f04701b80c205e02d014009e041017007803801a00c805c022005), (33,0x1ae0cf06082f813e09b04b023808203a0170078038005), (53,0x3681ae0cf06082f817409f04b023808202e00f0070034005), (104,0x9e02b013803c005), (126,0xda06b02e8074005)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4130084c0754021301350084c0964021304f30084c0a14021300ab0084c0dac0c4d00b7826b802de11d200b78472802de0ffa00b7826d802de038a00b78210802de0c4e00b7824b802de06d604868057c1fcc015f07770057c1f5c015f00b50057c1bd4015f07d30057c1be4015f06fd0057c1c04015f07090057c1c44015f07fd0057c1fdc015f07eb0057c1f9c015f07e50057c1f54015f01070057c222c015f07bf0057c1c5c015f08f70057c2184015f08650057c21a4015f09010057c1c64015f03b10057c1d34015f07570057c1e64015f07bb0057c1c7c015f07a50057c1ec4015f07270057c1eac015f072f0057c1e84015f07350057c1e4c015f073b0057c1e1c015f07430057c1df4015f07490057c1db4015f08ed0057c1d94015f075f03a9401ae0b66006b82de8222a009305030024c23c4009304fb0024c13e4009300dd0024c2154009304ab0024c1f9c009307d70024c14f4009305470024c152c009305510024c1504009301010024c0684009303ad0024c0ebc009303a10024c0b7c009308c30024c23dc0093086d0024c0e54009302eb0024c213c0093084d0024c212c009305490024c0cb4009304490024c236c0093043d0024c154c0093054d0024c0fd40093028b0024c0324009303c50024c135c02ed004382548010e0ffa004380068010e01ba0043842a8010e0956004383ee8010e0fb6004380c28010e030e004380dd8010e0062004380808010e0256004381728010e05760043816f8010e01fa0043820e8010e07b6004380ea8010e026a004381458010e04960043812c8010e04c60043813a8010e0036004382618010e029e004380898010e097a004381968010e0b66004382de8222a006300dd0018c010c006304cd00354009e0026002780388009e095a002782548009e0fa6002783e78009e0062002782688009e06fa002781c18009e06f6002781bb8009e06ea002781b78009e01e2002780068009e0186002782808009e11e20027827c8009e09f6002784028009e009a0027801380126005a004980578012610f20049844280126110e00498087801260be2004982bf801260bea00498049801260a8a004982fe801260bb60049846180126057a004984118012605c200498024802de034a00b7826c802de0bde00b78416802de105e00b78414802de051600b7812b802de04de00b78139802de04ee00b7805b80426017a010980848057a021f08870087c1f5c021f03ab0087c105c021f02e10087c0af4021f02c50087c14f411ed00af8280802be11e200af827d802be09f200af83eb802be015e010f82bf8043e0a32010f82a28043e0176010f80d08043e075e010f81708043e057208f68057c1e0c015f05010057c23c4015f04fb0057c13e4015f07d70057c0eac015f03a70057c0e7c015f00af0087c0754021f02e10087c03dc021f04d90087c0f3c021f00470087c0a2c021f01010087c043c02370853008dc21f40237051d008dc0b5c023702d5008dc21d410d9010f80ea8043e0f06010f82808043e11e2010f827c8043e0fd2010f83f28043e0fae010f83e98043e0fa2010f83e78043e008a010f83ff8043e10f6010f845a8043e1182010f83fc8043e10da010f847b8043e0346010f81508043e053a010f83f78043e097a010f84168043e105e010f84148043e016e010f81378095a020305470080c1544020305090445403c60fae00f1805a803c60dea00f183f4803c60faa00f183e9803c60b6600f18288803c60e5a00f182bc803c60b6e00f182d6803c60ed600f1837c803c60e2e00f1802f803c6004600f1837e803c60f2a00f18380803c60f1600f18384803c60e2200f1838c803c60e3e00f18393803c60e6600f1839b803c60e7a00f183a2803c60e9600f18477803c601aa00f183b2803c60ee600f183bd803c60f0200f183c6803c60eee00f1843f81e0a01ab0751006ac1f9c01ab07e5006ac1d7401ab075f006ac1d5401ab0757006ac217c0e9900318009800c6095a00318254800c60fae00318018803560a0200d584788035609f200d5827d80356100a00d5806a803c6110e00f1804b803c60a7a00f182a2803c6075600f1820b803c611ee00f1816280b7201ab0501006ac23c401ab04fb006ac13e401ab0783006ac037c01ab00af006ac151401ab00bb006ac0b9401ab01a1016f402be10aa00af83eb802be075600af81d3802be008a00af8460802be0aa200af815c823da00af04a9002bc1fa400af07d3002bc1f4400af07cf002bc02fc00af000f002bc206c00af019703fc400c6002600318256800c60952003183eb800c6001a003180188015e0a06005784788015e09f20057827d8015e12620057849a8015e00ae00af803f802be110a00af8443802be012e00af829e802be0a9600af82a7802be0a8200af803a802be104600af8461802be076200af8099802be11ee00af81ca802be058a02e2804bc0b94012f02bd0171401fe0eee007f83eb801fe016a007f837a801fe0fd2007f83ea801fe0fa6007f83c1801fe01ba007f842a801fe0df2007f837e801fe0e02007f8384801fe0e22007f8022801fe10f6007f845a801fe1182007f83b5801fe00be007f838b801fe0f2a007f838c801fe0f1a007f838f801fe0efa007f8393801fe0ede007f8397801fe0ec6007f839a801fe012a007f839d801fe11da007f83a481d0a00af0881002bc068400af03ad002bc0b7c00af0395002bc0b9400af007d002bc152c00af054f002bc230c00af04df003a400c6001a00318008800c6002600318038800c6007e00318256800c6095600318254800c60fc2003183ee800c60fb6003183eb800c6030a003180c3800c60062005784428015e110e0057820b8015e05ba0057816f8015e057a005781628015e072a0057829e8015e0a96005782a08015e11ee005780888015e1186005780da8015e09720057817e8015e0a7e005780638015e0206005780438015e0116001a8018c12b4006301bb0018c037400630031002bc152400af012b002bc0aec00d5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x10981728042605760109815c8042605be010980d0804260eee0109807e8042600d6010980578042610f60109845a8042611760109845e804261182010983b5804260f32010983d2804260e2e0109847b804260e3201098424804260e3e01098393804260e5e0109839a804260e76010983a1804260e920109847680426012a010983b1804260ede010983be804260f0e010983c9804260f42010983d58042611fe010983d680426049a010980848046e0036011b82618046e0192011b80ad8046e028e011b80a78046e0662011b81958046e0c36011b825e8046e0886011b80898046e03aa011b813a80962021301a10084c1ff4021301c10084c098c021301bf0084c135c021300b70084c04ac0213) (ReplayFast.packedGroup 2 0x4383fe8010e0fe6004382558010e0952004383eb8010e016a0043837a8010e0fd6004383f48010e0fba004383ed8010e0faa004383e98010e0022004380068010e01ba0043842a8010e0df20043837e8010e0e02004383848010e0e2200438021804260a06010984788042609f20109827d80426126a010980bf804260302010980bd804260092))))
def a14 : List (Nat × Nat) := [(19,0x18209f02d010403c01900b804401e005), (24,0x1b40d7067830417c09f04b023808202e00f0070034005), (33,0x1820be04f82580b604f020808003c01c00d004401e005), (36,0xda067030417c09f04e025811c05e028010405c02000f0070022005), (43,0x1680ac04e017007801e005), (53,0x1b40d6057024805c005), (63,0xda06b030413e09604701680ac0410170078038005), (75,0x6d830417c09f04e825811c01e), (87,0xf206b031c12408a033016c08e005), (91,0x3cc1be0d6067030413a06102f01740b6005), (106,0x1a70ce6005), (120,0x2d815c05a017006402e005), (128,0xda06b0270038005), (135,0x36c19e0c7050027c12c08e0238078038005)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x33b0011c0bec004705c50011c163c004700ff0011c049c004700c70011c021c004700e3006d4004e00e20013801f8004e095a001382558004e0952001383eb8004e016a0013837a8004e0fd6001383f48004e0fba001383ed8004e0faa001383e98004e0026002380138008e0ade002382b68008e0a16002382b48008e0aaa002383878008e0aca002383df8008e0df20023802f8008e0f320023838b8008e0ed6002384808008e0dfa002383ca8008e0f76002383808008e0f16002383d88008e0e120023838a8008e0e36002383908008e0e52002383988008e0e6e0023839e8008e0e8a002383a58008e11de0023806a8008e0eca002383b98008e0ef6002383c08008e0f0e002383c68008e0f26002383d08008e0f5600238011800b601a2002d83bb800b60022002d8006800b610fe002d82ad800b60f06002d803c800b611e2002d8281800b6030a002d80c3800b602de002d8016800de09a2003781be800de0702003781c1800de070a003781bc800de06da003781b9800de0aea003782b0800de0abe00378125800de01720037800d800de04c60037801b803a604aa00e981d1803a6046e07a4805cc15a40173005f005cc1e54017307e9005cc15940173076b005cc1f5401730555005cc1c5c0173070f005cc1f5c017300b5005cc1bd4017307d3005cc142c017306f9005cc1bf401730701005cc1c2401730715005cc1c6c01730721005cc1ca401730731005cc1cdc0173073d005cc1d140173074b005cc23bc017300d5005cc1d9401730773005cc1dec0173078d005cc21fc01730783005cc158401730575005cc092c0173016f005cc156c0173053b005cc031c017300c5005cc03240173015b005cc053c01730557005cc15640173056b005cc096401730445005cc09d401730113005cc12f4017300b90074c0cbc01d3029f0074c0bf411ed003782ba800de0ada003782b7800de0f7e00378480800de0f76003783d8800de0fd6003782b4800de0f32003783f4800de0aca003783b5800de0faa003782aa800de0e2e00378387800de0fae0037805a800de0dea003783e9800de0a160037837c800de0dfa00378380800de0e120037838a800de0e3600378390800de0e5200378398800de0e6e0037839e800de0e8a003783a5800de11de0037806a800de0eca003783b9800de0ef6003783c3800de0f26003783d0800de0f5600378068800de00be003783ca800de0f16003783c0800de0eee0037803c800de11e200378281800de04c60037801b803a604b200e98206803a605160566805cc14ec01730565005cc142c017304af005cc1f7c017307d7005cc031c017300c5005cc067401730557005cc1564017304d7005cc0c9c017302d1005cc0bdc05510079827c801e609f60079849a801e6075a07a48016c009c005b00710016c008c005b00d10016c0034005b055b0016c15a4005b005f0016c1e54005b078b0016c1fa4005b05650016c1dac005b07d50016c1554005b07170016c1c3c005b07d70016c02d4005b06f50016c1f4c005b050b0016c1be4005b06fd0016c1c04005b07090016c1c54005b071b0016c1c84005b07290016c1cc4005b07370016c1cf4005b07450016c1d2c005b08ef0016c0354005b07650016c1dcc005b07810016c1ddc005b056d0016c15bc005b07bf0016c2404005b07bb0016c1ec4005b07eb0016c1e64005b077b0016c1e1c005b07930016c1e84005b07ab0016c12ac005b04a90016c1f84005b07dd0016c1f6c005b01850016c061c005b016f0016c05ac005b001b0016c022c005b02630016c063c005b07a50016c0e8c005b044d0016c064c005b05570016c021c005b00830016c12e4005b00790016c03ac005b04dd0016c0cac005b00e90016c10ac005b03390016c119c005b056b0016c15d4005b0289012b4008e0952002384028008e0046002d805c800b609f2002d8478800b60a02002d8281800b6001a004a8013c004c004f00710013c00fc004f04ad0013c12a4004f07d70013c009c005b07fd0016c010c005b037d0016c0e04005b03830016c0e14005b037b0016c00b4026305010098c23c4026304f90098c13ec026300df0098c02ec026301010098c0754026303ab0098c0e7c0263011b0098c0494026302e10098c03dc026300dd0098c1364026303c70098c0f54026300470098c030c0263028b0098c04b40263012f0098c214c0263051d0098c0b5c026302d50098c21d410d9012f8080804be025a012f808d804be0fae012f847b804be1116012f845a804be10da012f8150804be05a6012f826b804be10e6012f80bb804be0316012f82298186a025b088d0096c224405a90125842a80496057208f6808dc2304020d00df82808037e11e200df827d8037e09f200df83eb8037e110600df80d08037e074e00df81d78037e05c200df82bf8037e0a8a00df815c823da005b04ad0016c00fc005b00710016c004c005b00270016c010c005b036f0016c0dd4005b03770016c0dec005b03810016c0dfc005b037d0016c1344005b07fd0016c1fcc005b04a90016c1f5c005b000d0016c0374005b05c30016c1504005b05110016c15e4005b05af0016c01ac005b05ad0016c0b6c005b01e30016c092c005b02b90016c00b401bf08f7006fc037c02370503008dc23c4023704f9008dc0ebc09f500df80068037e0b5e00df82e18037e00e200df82558037e0fba00df83ed8037e030e00df81d28037e006e00df800d8037e018e00df80628037e02b600df80a78037e0b1600df82cd8037e04b200df813a8037e022a00df80898037e098a00df80658037e097a00df82d58037e05ee00df819f8037e059e0326801bc12bc006f07df001bc1f6c006f0037006fc098c01bf0033006fc095401bf04d5006fc13a407ed004383fe8010e0952004383eb8010e008600df82808037e11e200df827c8037e09f600df806f8046e10aa011b80848046e0756011b81d38046e0202011b815c8046e11ee011b84608041a021305450084c02ec021302e50084c068405bd) (ReplayFast.packedGroup 4 0x4705010011c23c4004704fb0011c13e4004700710011c1f5c004700b50011c1bd4004707eb0011c1fa4004707e10011c1f6c004707d50011c1f4c004708770011c21fc004708810011c220c0047089b0011c0e9c0047089f0011c0eb4004703af0011c1dac004706f90011c0364004707610011c17c40047057f0011c17d4004705cd0011c230c004708f70011c1bf40047005f0011c1e64004707170011c1efc004703730011c208c0047031f0011c1c04004707950011c0694004707090011c20b40047082f0011c20a4004707110011c1c640047071f0011c1c9c0047072f0011c1cd40047073b0011c1d0c004707490011c23b4004700950011c1d9c004707730011c1dec004707870011c1e34004707930011c1e0c004707a10011c1e9c004707af0011c1edc004707c30011c1f1c004707cb0011c241c0047002d0011c163c004700c70011c040c004700870011c023c0047026b0011c008c01730545005cc067c017302bf005cc176c01730037005cc13c401730449005cc123c017303970196400de0f9a0037812580952004707df0011c1f74004704b30011c008c006f0053001bc048c0bb5002d81b9800b6066a002d817d80cc2004f07e10013c1f6c004f008502c74008e0b9a002381b98008e099a002380118009e071e002781c38009e065a002781988009e11be002781a080d82004705cd0011c1f84004707db0011c0d24004703470011c13140047))
def a15 : List (Nat × Nat) := [(9,0x60810403c01900b804401e005), (17,0x35c18209604701780ac04e02080f806c02e00d0064022005), (19,0x94033815006802700c004c005), (22,0x30416e0af05502a411c02e), (27,0x27e0bf03f80ec06e02f016c07c03b), (33,0xc105f027c12c05b020808003c01c00d004401e005), (60,0x133071c1ae04f), (111,0xd7050027c12c08e0270078038005), (132,0x36819c0c105f027c12c08e0270078038005), (141,0x6d0358146005), (146,0x14409f04e826c10c084), (150,0x1aa0bc050027413401c), (151,0x10007703801b40d606803201780b0050026812408604001840bc0300100070022005)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb90010c0eac0043039f0010c0ee4004303bf0010c0f0c0043011b0010c23dc0043087d0010c147410d9001f83eb8007e10ee001f84408007e1106001f81d38007e075a001f81d78007e0742001f82f88007e0afe001f84368007e1186001f81dd823da0027003f0009c12b4002704a90009c1fa4002707d50009c1f3c00270013000fc002c003f0009000fc0084003f005b000fc0174003f001f009ac1404026b08f1009ac13e4026b04fb009ac008c026b0777009ac02e4026b03ab009ac1b94026b06e9009ac0784026b0701009ac1c24026b0711009ac00cc026b00ff009ac21e4026b076b009ac04a4026b0373009ac1cb4026b0579009ac16dc026b0717009ac017c026b0719009ac1e54026b071f009ac1e2c026b0727009ac1e04026b0733009ac1dcc026b0737009ac1d94026b073d009ac0354026b0745009ac23bc0e95012983ea804a60af6012982e9804a60e720129838b804a600be0129838c804a60f2a0129838f804a60f1601298393804a60f0201298397804a60ee60129839a804a60eca0129839f804a601aa012983a2804a611de074a807fc01c401ff03730035c144400d50071828a801c60bae007182e78222a006707cf0019c1404006708f10019c13ec006704f90019c1ddc006700b90019c0eac006706e50019c1ba4006701e10019c1c04006707090019c1c44006703a90019c0e7c006700710019c1fa4006707d70019c1f54006707d10019c00cc01ff0879007fc221c01ff076b007fc040c01ff0717007fc23dc01ff008d007fc1c6401ff03bd007fc22cc01ff071f007fc017c01ff086d007fc1c9c01ff0795007fc1e2c01ff0781007fc1dcc01ff0765007fc035401ff08ef007fc1d2c01ff0745007fc1cf401ff0737007fc1cc401ff0733007fc1ca401ff072d007fc1c8401ff00ff0094c0c7c0253071b0094c1c4c0253070d0094c1c1c025302c10094c0a8405390103842c8040e10ba0103803e8040e0af6010381c780d2a01ff04b3007fc1fa401ff0879007fc1dac01ff0887007fc1f3c01ff06e5007fc1ba401ff01e1007fc1c0401ff0709007fc1c4401ff07e1007fc1f7c01ff07dd007fc1f6c01ff07d7007fc1f5401ff0717007fc23dc01ff0719007fc1c7c01ff008d007fc22cc01ff044b007fc0c7c01ff00e3007fc017c01ff0179007fc0ca401ff0333007fc1e5401ff04b9007fc1e2c01ff0781007fc1dcc01ff0765007fc035401ff08ef007fc1d2c01ff0745007fc1cf401ff0737007fc1cc401ff0729007fc1cac01ff0723007fc1c9401ff071d007fc04a401ff0103007fc014c01ff008f007fc130c010d008d83f48023610f2008d83b580236110a008d8461802361266008d800c802360f3e008d83b2802360f2a008d83b9802360f1607808019c1404006708f10019c13e4006704fb0019c1ddc006700b90019c0ea40067039f0019c1f5c0067011b0019c03fc006701010019c00cc011b08530046c2154011b087d0046c2224011b051d0046c1484011b05110046c1454011b086d0046c230c011b08230046c112c011b01a50046c20bc011b01270046c0504011b00c500464049e072a012781c48049e05ae0127843a80b52011b05110046c1f84011b07dd0046c1f6c011b032b0046c0cb4011b01410046c0bec011b04bd0046c0c74011b03170046c1434011b00fd0046c040c011b00870046c0484011b00a90051400ce02020033808d800ce0a0200338478800ce09f20033827d800ce0752003381cf800ce075600338038800ce095e003383f0800ce0fbe003383ed800ce0fae0033806c800ce11ee00338093800ce02620033843d800ce116a00338473800ce11d6003382eb800ce10da003381a2800ce069200338150800ce09720033817d800ce0996003381c3800ce0722003381a9800ce069a003382cc800ce0c4600338154800ce010e00338168800ce011a00338201800ce0066013580d58011a0263088b0098c03a40263088d0098c2244026300e30098c0e54026303890098c04b40263084b0168403fe023600ff8280803fe11e200ff827c803fe09f600ff83bb803fe017200ff81d4803fe00e200ff807f804c611120131828e804c60a4201318288804c6118601318411804c60896013180d2804c6105e01318098804d609860135806280502026305110098c12cc026307e10098c1f7c026307dd0098c1f6c026300a70098c0ccc026303350098c143c0263050d0098c04a4026301030098c021c0263008f00294029e096600a783f08029e0fbe00a783ee8029e065a00a780a08029e097a00a7818b8029e025200a780518029e014e0052807fc046c01ff0501007fc23c401ff04f9007fc13ec01ff0777007fc02e401ff03a9007fc0eac01ff0071007fc1f5c01ff00d9007fc23dc01ff0127007fc03ac01ff00ff0098c1fdc01e90127808d8049e0986012780638049e01c6012780748049e11ce012784758049e0bae012782cc8049e05f60344807fc046c01ff0501007fc23c401ff04fb007fc13e401ff0777007fc02e401ff03ab007fc1f5c01ff08f7007fc036401ff04b3007fc0ea401ff07e1007fc1f7c01ff07dd007fc1f6c01ff00eb007fc222c01ff00e9007fc208c01ff044b007fc038c01ff01a5007fc05e401ff0333007fc20bc01ff0591007fc167c01ff0103007fc021c01ff0129007fc023c00a500eb8259803ae0fc200eb83ef803ae0fba00eb83ed803ae11ce00eb8475803ae0bae00eb81a4803ae068a00eb8265803ae069e00eb81a6803ae097200eb82cc803ae0b9200eb8043803ae024e00eb80478014a01d3088b0074c21a4118500e382258038e063e032c805cc1f5c017300b5005cc1bd4017307e9005cc1f54017307d3005cc1d84017305f1005cc15fc01730519005cc17b40173005f005cc1c5c017306f9005cc1dac01730795005cc1bf40173078b005cc1c0401730781005cc1c2401730773005cc1c4401730767005cc1c6401730095005cc1c7c017308ed005cc1c9c01730749005cc1cbc01730743005cc1cec0e69) (ReplayFast.packedGroup 4 0x3a10004c21b4001300210004c13dc001304f50004c004c0013052f0004c007c001308950004c226c001304ad0004c12ac001304a90004c1f6c00130009002cc01a400b3005b002cc017400b30059007cc036401f3031f007cc00fc01f305cd007cc00f401f30051007cc0df401f3037f007cc0e0401f30383007cc0de401f3036d007cc0acc01f302b5007cc0cbc01f305db007cc0a6401f3030b007cc00dc01f30267007cc09c401f3008f007cc151401f302a1007cc0a9c01f30067007cc171401f30121007cc03e4024700cb006d4023e0fbe008f83ee8023e0966008f80918014a007b04f5001ec12ac007b07e7001ec1f74007b07db001ec1124007b08db001ec10f4007b05fd001ec17cc007b00c9001ec0a24007b003d0047c095c011f05450047c098c011f02a10047c0054011f04d30047c062c011f03c50047c100c0bdd0051847b80146063e005180bc8014606120328801ec12cc007b04f7001ec13d4007b04ab001ec1f7c007b07dd001ec1f6c007b0449001ec10f4007b05fd001ec17cc007b0289001ec095c007b0263001ec099c007b0015001ec0144007b003d0047c134c011f018b0047c135c011f042902f7400fe0a5e003f8255800fe0fc2003f83ed800fe0fae003f81a8800fe005a003f82c7800fe0532003f8063800fe010a003f8159800fe011e003c8010c1f5c004305050010c24ac004300c10010c13e4004304fb0010c13f4004304ff0010c20140043001f0010c1ddc0043))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x7d70004c02d4001306f50004c1f4c001308830004c1be4001306fd0004c1c04001307090004c1c44001307d50004c15fc001307170004c1c640013071f0004c1c9c0013072f0004c1cd40013073b0004c1d0c001307490004c23b4001300950004c1d9c001307730004c1dec001307870004c1e4c001307a10004c1e9c001307af0004c1edc001307c30004c1f1c001307cb0004c241c0013087f0004c017c001307950004c1e34001307830004c1e2c0013077f0004c1dd4001307690004c0354001308ef0004c1d2c001307450004c1cf4001307370004c1cc40013072b0004c1fec001303ad0004c230c001308230004c0694001308290004c20940013082f0004c20b4001303af0004c23dc0013) (ReplayFast.packedGroup 1 0x4c2204001305010004c23c4001304f90004c13ec001303a70004c17d4001307bf0004c1fac001305f10004c1e64001307e90004c21dc0013076b0004c1d840013))))
def a16 : List (Nat × Nat) := [(4,0x35c09c01f00b804401e005), (9,0x30408201900b804401e005), (15,0x1ae0cb063813808e005), (16,0xe0005c01e005), (25,0x1ac0c105f025811c056027010406c02e00d0064022005), (30,0x1c107783ac1bc0d806703341940af04c822c0ec06e02f016c09c03e0100068022005), (31,0x36019c0c806082dc15e0aa04b023810c06802d813808202e0130060022005), (40,0x1dc0eb073030417c0b6057828812408e043021005c026), (53,0xda06b02b805c005), (56,0xda06b02d806c005), (70,0x4ae0ea073036c144005), (71,0x47008203b0100074034005), (83,0x1dc0eb06382f81600af047010406002e0100074034005), (92,0x12b833809c005), (113,0x75833c17c0b0057823811602e), (116,0x3c81d40e606d0358144092), (117,0x3cc1820be04b010406c0300100074034005), (127,0x3681ac0c105f80d805c005), (129,0xc105f028c12c08e02080d805c005), (147,0x66830416209d04d025008201c), (148,0xb7225712a82d806c005), (152,0x7903981b40d6067830417c0af051027412408e045810405c01c)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1180c380046030a001180d9800460332001180088016600b600588041c156c010701a1007c4016e1042005b80348016e11e2005b82818016e0ff6005b82558016e0fd6005b83f48016e0fca005b83f08016e0fba005b83ed8016e0faa005b83e98016e089a005b80c98016e00b6008380d08020e081a0083820c8020e1126008380b58020e0aae008382b38020e0aea008380398020e0516008384798020e0036008380458020e03ee008381318020e03e20083812c8020e04be008380d68020e028a0083811c8020a00b70069002dc23c400b70503002dc220c00b7087f002dc1fec00b707e9002dc1f4c00b7000f002dc1fe400b7005b0050c0b74014302df0050c12c4014304b70050c0e54014301b700184016e0fd6005b83ea8016e1042005b80078016e103e005b80348016e11e2005b82818016e089a005b82558016e0186005b84418016e0fc2005b83ee8016e0fb6005b83eb8016e0a52005b80b58016e00b600a1847b80286022200a1818280286067200a1819980286065200a182b5802860ab200a1825e80286042e00a1805080416014a01058119804160036010580ae808aa00b70193002dc208400b707fb002dc12ac00b707eb002dc1fa400b707dd002dc1f6c00b707d5002dc1f4c00b700a9002dc006c00b7015d002dc052400b70073002dc159c00b703fb002dc0fdc00b704e9002dc119c00b708d7002dc15d400b70329002dc23cc00b70261002dc09b400b500a982ab802a60fc200a983ed802a6011600a98052802a600b600a98194802a6097200a98181802a6010e00a9807d8157a00b707e1002dc1f7400b704bd002dc0c5400b7031b002dc156400b70561002dc0484014500598004801660952005982568016600420059827b8016609ea0059800980166001a00598005801660f9e005983fd801660fa600598015801660402005980348016611e20059828180166030e005980c2801660332005980088016611020059802d80166005e005984618016600b200f8802dc220400b707fb002dc13dc00b704f5002dc12ac00b707e9002dc1f7400b707db002dc1f4c00b701a1002dc103400b70419002dc15b400b7005b0054c05ac015305670054c15d4015307f90054c01cc0153028b0054c006c015301770054c022c015302630054c201c0153018f0054c051404b1005983eb801660952005980108016609ee0059800480166001a0059844180166095a0059827a80166002600598005801660f9e005983fd801660fa600598015801660402005980348016611e200598281801660896005980bc80166030e0059800880166110200598255801660fba005983ed8016600b200a98091802a611ee00a9809a802a6096200a9816e802a60a5200a980b5802a60aae00a98082802a6031e00a98045802a60152013f800d804fe096e013f80a8804fe00e6013f809b804fe0ace013f8194804fe065a013f81fd804fe108e013f81c780aca026b07cf009ac1fec026b0021009ac13dc026b04f5009ac004c026b04ad009ac1f4c026b0009009ac002c026b002b009ac0664026b07e9009ac12a4026b000f009ac1fe4026b000d009ac0804026b0069009ac23c4026b0503009ac220c026b087f009ac04d4027f02df009fc00c4027f04b700e1404d608960135827b804d609ea01358255804d60fba013583ed804d60a52013580b5804d60aae0135809a804fe0a76013f8082804fe031e013f8045804fe0152013f800d804fe02a2013f8039804fe0ace013f81fd804fe026e013f8194804fe065a013f8423804fe071e013f817680aca026f07e1009bc1f74026f04bd009bc0c5c026f00a302ac4041609960105807d80416020a013782af804de0ae201378180804de08ca0346809ac13dc026b04f5009ac12ac026b07dd009ac1f6c026b006f009ac077c026b001b009ac0cb4026b0055009ac0c74026b008f02b04048e0896012382558048e0fc2012383ee8048e0fb6012380718048e063e012382618048e072a0123819c8048e06520123816f8048e0ad60123825c8048e0aae012381068048e010a012380458048e04620123800d8048e02ba02288061c220c018708810061c226c018703a30061c0e74018708950061c0e94018703d90061c03e4018700c30091c21640247085b01944030e01f200c380178030e018608c2807cc156c01f3052d007cc0b9c05bd00c383eb8030e11ee00c383ed8030e01c600c380bc8030e072a00c381c78030e053200c3816f8030e056605288034c220400d304f90034c13ec00d309350034c226c00d303ad0034c016400bb005d0034c155400d3037702bc401760fd6005d83ea8017600b6005d81bb801760b76005d80588017609be081e802dc1fac00b707d5002dc15b400b70569002dc207c00b704df0461401660fd6005983ea80166001e0059840f80166104600598017801661186005982aa801660a560059817380b7a005f05690017c14cc005f02e7016f4003e0ada000f829b8003e05ce02de8004c1f5c001300b50004c1bd4001307d30004c220c001306f90004c1bf4001307010004c1c24001307110004c1fa4001308770004c1dac001308810004c21fc001307fb0004c0084001304f70004c13d4001300130004c12b4001304ab0004c12a4001307dd0004c1f6c001307d50004c1f44001307cf0004c1404001308f10004c13e4001304fb0004c226c001303a70004c0eb4001307610004c17c40013057f0004c17d40013052f0004c017c001307170004c230c001307950004c1c64001308230004c1c7c001301a50004c1c9c0013082d0004c20a40013072f0004c1cd40013073b0004c1d0c001307490004c23b4001300950004c1d9c001307730004c1dec0013078d0004c1e0c001300090007c00ac001f05630007c00bc001f01910007c0b9c001f02e10007c003c00b302df002cc037c00b304b1002cc0b3400b300c3002cc134400b3037b002cc01bc00b305db002cc17f400b3024b002cc023c00b30055002cc099c00b30015002cc027c04b9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x255002dc098c00b7026d002dc09cc00b70059002dc006c00b70151002dc055c00b70073002dc01bc00b70137002dc159c00b7053b002dc0cbc00b703fb002dc12e400b702b5002dc02f400b702a7002dc032c0ab90059822580166018e00598062801660192005982ab801660ab2005982b58016603520059821980166062e0059819280166061a04568008c00240023000b0008c0034002300210008c13dc002304f50008c12b4002304a90008c004400b30555002cc01f400b301a1002cc0e5405bd0011825480046095a001180108004609ee0011827a8004600260011800480046001a00118005800460106001183e7800460ff6001183e9800460056001181008004600d200118478800460a06) (ReplayFast.packedGroup 2 0xb70377002dc0dcc00b7055f002dc0db400b70561002dc0de400b70575002dc14a400b70569002dc0e1400b70383002dc0e0400b7037f002dc0df400b704d1002dc01a400b708f1002dc140c00b70881002dc12ac00b707dd002dc1f6c00b7005d002dc230c00b70237002dc112c00b7))))
def a17 : List (Nat × Nat) := [(4,0x1ae04e00b804401e005), (7,0xde06082f812c08e0398078030005), (8,0x1ae0be00b804401e005), (23,0xe506f030417c0960470078030005), (44,0x4001d60e606782f01600af04f02380820310170078022005), (45,0x5881cc0d706082fc15e0a204b02380f406e02f013c08202e00f0060022005), (46,0x16207903981820bf03300b803c005), (52,0x71c2c40d7060825811c04f0170078030005), (84,0x2220ee07382f815e0a804f023811604101800b803c005), (124,0x1bc0c105f02b812c08e0170078030005)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x86d0065c0f94019703e30065c147c019700470065c0a5c0451008583f0802160fb6008583eb802161116008580bc80216010a05908063c1404018f08f10063c13e4018f04fb0063c1ddc018f00b90063c0ea4018f07e50063c1f3c018f04450063c112c018f044f0063c0234018f01d50063c030c018f02890063c08a4018f000d0063c2094018f01a303f7401be0a02006f8478801be09f2006f827d801be100a006f83bb801be0172006f81d4801be0756006f8256801be0fca006f83eb801be0fa6006f83e7801be00de00c780cc8031e034600c780148031e0fde00c782648031e105a00c784178031e104a00c7804e8031e110e00c780468031e08960050804ec134c013b0501004ec23c4013b04f9004ec13ec013b03a9004ec0e7c013b03ab004ec1f5c013b009d0063c0f7c018f00730063c00ac018f087b0063c2224018f08b50063c21b4018f03b7047b4027609a6009d82808027611e2009d827c8027609f6009d81d480276073e009d81d5802760fce009d83eb80276088a009d822580276089e009d81e8802760186009d80158027603aa009d8144802760316009d843d802761112009d845a8027604ae009d80238027610da009d847b8027604ce009d81408027600a6009d81168027609c200688037c134c00df05010037c23c400df04f90037c13ec00df07770037c02e400df03a90037c0eac00df07d70037c027400df07fd0037c01bc018f00110063c0e54018f02f10063c0bb4018f00470063c0404018f018b0063c030c018f03df0063c0cb4018f00a70063c2144018f002b0063c222411ed00c382228030e089600c3830d800aa013b0501004ec23c4013b04f9004ec13ec013b0777004ec02e4013b03a9004ec0e7c013b07e9004ec1f5c013b07d3004ec1fe4013b07ff004ec1804013b0611004ec1484013b00f5004ec21b4013b08c3004ec0ecc013b044b01ef401be09a6006f8280801be11e2006f827c801be09f6006f83bb801be0172006f81d4801be073e006f81d5801be0fae006f83fe801be00de009d81ef8027600e6009d80158027610f6009d844480276116a009d843680276076e08f68039c22cc00e703c10039c0ed400e708f70039c21f410d9006f83fe801be0022006f8269801be0a02006f8478801be09f2006f827d801be0eee006f805c801be0752006f81cf801be0756006f83f3801be0fae006f8222801be0896006f8227801be07a2006f80ea801be0016006f8006801be04ce006f8141801be0056006f843d801be1112006f845a801be0c36006f847b801be10da006f80c5801be008e006f802d801be00a6006f8259801be0806006f8150801be00d2006f8212801be09c2006f8250801be094a006f81c6801be0c4e006f8311801be05a2006f8486801be054e05c88029c23a400a708eb0029c1f7c00a707dd0029c154400a7008f0029c014c00df00fd0037c133c00df031b01b0401a608060069815080f1200b708eb002dc1ff400b704ed002dc091400b7024b002dc03f400b70627002dc0d9400b7031b01b0400ae01d2002b828e8230a002305310008c14e4002305070445400360fd6000d83f4800360faa000d83e98003604b2000d812b80036105a08f28005c13cc0017028b0005c0a1c001702890005c011c001704230005c1874001703fd029a4002600420009827b8002609ea0009800980026095a00098254800260fa6000983e7800260ff6000980048002e001a000b8005800460056001181008004600d200118478800460a06001180c280046030e001180be800460022005b802d801be0aaa006f81bb815e200b704f5002dc13dc00b70385002dc0e0c00b70381002dc134400b704ad002dc1f3c00b707fb002dc1f4c00b7002b002dc080400b70069002dc23c400b70503002dc066400b7009d002dc1f5c00b700b5002dc1bd400b70883002dc1be400b706fd002dc1c0400b70709002dc1c4400b707e9002dc21dc00b7076b002dc220400b7087f002dc12ac00b707eb002dc1f7400b707db002dc1f5400b70717002dc1c6400b7071f002dc1c9c00b7005b0037c156c00df05bb0037c1cb400df05b70037c14b400df01a10037c0dec00df03750037c0dbc00df02e10037c1efc00df07f90037c1ccc00df07990037c170c00df05ad0037c16bc00df04b10037c240400df07370037c092c00df07bb0037c1cf400df07b10037c1d1400df074b0037c23bc00df00d50037c1d9400df07730037c1dec00df07870037c1e4c00df07a10037c1eac00df006f0039c1e9400e7009b0039c028400e7001b0039c057400e700730061c0964018705b50061c09e4018703fb0061c06fc018704d70213402860b6e00a183eb80286018e00a18064802860b1600a182dc80286087e00a182168028608a200a181f28028607d2086c804dc046401370263004dc096401370255004dc054c013700e7008a401be0b5e006f82e1801be0496006f843f801be09ea006f8255801be0fba006f83ed801be1032006f811b801be04aa006f8131801be04ea006f813c801be037e006f826b801be00de009b800d8026e00e6009b82da8026e07f604268037c13dc00df04f50037c031400df014f0037c026c0225005b81c28016e0706005b81c08016e06fe005b82688016e00d2005b84788016e0a06005b83fd8016e0956005b83f48016e0fba005b83ed8016e0fa6005b81bb8016e06f2005b81b68016e0ada005b82948016e0aea005b82b08016e0ff2005b81258016e00b6006f81d1801be089a006f8041801be00de00a18206802860ace00a1803980286051600a1800d8028604c602588037c15a400df08770037c12ac00df07dd0037c1f6c00df07d70037c01bc014302630050c006c014300730050c159c014303fb0050c108c014303e30050c0f9c10d9008380638020e018a008380648020e0aae008382ac8020e0ad60083817f8020e085a008381978020e08ae0083819080c4200df05750037c1fec00df02590037c095400df028b0037c13a400df05670037c0fec07ed) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x4f9002ac201400ab0777002ac02e400ab03ab002ac1b9400ab06e9002ac078400ab0701002ac1c2400ab0711002ac1f5400ab0717002ac1c6400ab071f002ac1c9c00ab072f002ac1cd400ab073b002ac1d0c00ab0749002ac23b400ab0095002ac1d8c00ab03a9002ac12b400ab04ab002ac1f7400ab07db002ac1f5c00ab07d3002ac01bc00ab0015002ac08bc00ab0263002ac031c00ab00550065c0134019700290065c13240197008b0065c221c0197008d0065c23dc019700510065c0c7c019704b901944022e0eee008b83f48022e0f06008b80458032e008a00cb843d8032e116a00cb83b58032e00be00cb83b78032e0f2a00cb83c681df2011707e90045c21f40117051d0045c1dac0117005f0045c1dbc011707950045c1e340ef9005583ee801560fb60055825580156002a005581178015601160055802a8032e0a0200cb84788032e09f200cb827d8032e073e00cb81d58032e0fae00cb83fe8032e010a00cb843d8032e111200cb845a8032e11ca00cb84748032e10da00cb847b8032e00a600cb81db8032e07be00cb81f28032e07c600cb84378032e10e200cb830d8032e008e00cb814b8032e02ee00cb80e28032e0c4e00cb81b58120a010b07fd0042c1fdc010b05010042c23c4010b04f90042c13ec010b03a90042c0e7c010b03ab0042c1fac010b07d70042c1f54010b002b0042c208c010b08b30042c01cc010b081f0042c0f7c010b082f0042c2094010b00850065c21f40197) (ReplayFast.packedGroup 0 0xab07cf002ac140400ab08f1002ac13ec00ab))))
def a18 : List (Nat × Nat) := [(4,0xd700b804401e005), (5,0x3c01bc0da068028010207f0270104030005), (6,0xbf05882a40fe04001fc0dc05e02b011c07c005), (8,0xda06b0260030005), (21,0x3c81d40e606d0358144005), (41,0x8e03cc1b40d605f02bc13808b0208080034005), (42,0x16206f03581820be057828811c06e02f013808203e01800b804001a00c005c022005), (45,0x1e60d606082f815e08b03f81ec0b6005), (52,0x7603841a00cd065027411604c), (57,0x3ac19e0cb064028810c084), (65,0x2000ee07382e01600af04f02380820310170078022005), (66,0x1700b104a01e40ee06f035819e0c105f02bc14408e037016c0a004e02080c005c005), (69,0xd5e0da06b01680ac005), (77,0x2220fe06082e80fe07a037017808203e01d80dc034017), (78,0xde06d035819e0be057828811c07603701a00bc051027010407c0300100068022005), (80,0x4001ce0d406782c015c04101880b8022005), (97,0xef07303681ac0cf05782880e0005)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa5838c802960e3e00a58393802960e5e00a5839a802960e7600a583a1802960e9200a5847680296012a00a583b180296073e00a58255802960fd600a583f4802960fba00a583ed802960fae00a5847b80296018e00a5806580296005600a580528039e04da00e7843d8039e116a00e7800a8039e0ed600e783cc8039e01ce010583b7804160f4e010583be804160f42010583c981e1a00ab0501002ac23c400ab04f9002ac13ec00ab03a9002ac0e7c00ab03ab002ac12ac00ab07dd002ac1f6c00ab07d7002ac027400ab0015002ac029400ab022f002ac0154020b00cb0082c21f4020b08890082c1474020b002b0082c21b4020b00730082c0f7c020b03e50082c0f8c020b051f0082c011c020b029701144032e0fae00cb847b8032e018e00cb80158032e022a0118802ac111400ab044f002ac030c00ab01d5002ac0a24045100298280800a611e20029827d800a609f200298402800a60eee0029805c800a60756002981d4800a600de002983e7800a60dca00298374800a603c200298380800a60e1200298388800a60faa0029838b800a60e320029838f800a60e4e00298397800a60e6a0029839d800a60e86002983a4800a611da0029804a800a60ec600298256800a60fae0029802a800a607aa002980148032e011600cb8065804160fee0105841480416034a0105841180416106201058419804160056010584448041602320105847b80416062a0105818d80416022a010582d28041601fa0105808f80416024201128014c1404005308f10014c13e4005304fb0014c02e4005303a90014c0eac005308050014c12b4005307d70014c1f4c005307cf0014c1ff4005308870014c02340053004d0014c23dc005301790014c0c7c005300290082c0ca4020b04c90082c12e4061100cb82808032e11e200cb827d8032e0eee00cb805c8032e07aa00cb81e38032e09f200cb81d58032e075200cb80378032e0f9e00cb83728032e0dd200cb80f08032e0e0200cb83848032e0e2200cb83ea8032e0e2e00cb838c8032e0e3e00cb83938032e0e5e00cb839a8032e0e7600cb83a18032e0e9200cb84768032e012a00cb83b18032e073e00cb82558032e0fd600cb83f48032e0fba00cb83ed8032e0fae00cb80458032e0fee00cb80828032e10a600cb843e8032e111200cb828e8032e0ed600cb84368032e005600cb83df8032e0f3200cb83b78032e104600cb84808032e0efa00cb840f8032e0f0e00cb84168032e104a00cb83c98032e0f4200cb83d38032e0f5e00cb83de8032e024600cb82728032e014600cb800a8032e045e00cb81148032e052e00cb81448032e008e00cb82078052a014700110051c1404014708f10051c13ec014703d50051c13e40147039f0051c0eac014704ab0051c1f84014707dd0051c062c014700cb0051c011c0147026d0051c0bc4014701350051c0cb4014701410051c12f40147031d0051c0c5c014700a3009bc048401f9013583ed804d60fae013581c7804d6066a0135814c80ada024707b50091c0ce4024704310091c114c024704a70091c1264083d010583e7804160a02010584788041609f60105827c804160eee0105805c80416075601058372804160dd2010580f0804160e0201058384804160e22010583ea804160e2e0105838c804160e3e01058393804160e5e0105839a804160e76010583a1804160e920105847680416012a010583b1804160116010581ea8041607520105803780416073e01058255804160fd6010583f4804160fba010583ed804160fae0105847b80416018e010580158041610f60105845a804160ed6010583cc804160ede010583be804160f0e010583c9804160f42010583d38041602320105808a80416014a0105813680416020a0014808cc23ac023308e7008cc0ca40233032d008cc12e40233038f008cc0cd402330309008cc13240691011583f0804560fba0115825e80456062a0115818d804560b4a0115807e80456024200a28082c23a4020b08e70082c1404020b08f10082c13ec020b07770082c02e4020b03d50082c0f1c020b04f90082c1f9c020b07e50082c1f3c020b00e70082c1fbc020b01950082c068c020b0105008ac186c022b018d008ac136c022b041f008ac13c4022b0499024a404160eee0105805c804160a02010584788041609f2010580c580416008e010582078041603aa010581448003201cf08e90073c239c01cf05010073c23c401cf04fb0073c0f5401cf04f90073c206401cf082d0073c1eb401cf07b30073c1eec01cf07c10073c1f1c01cf07cb0073c241c01cf00cb0073c186c01cf03390073c0cb401cf031b0073c03f401cf00370073c13c401cf0499024a4032e031600cb80238032e081e00cb80ea8032e051202568063c1f5c018f08f70063c0044018f07db0063c22f4018f01790063c038c018f088b0063c0a64018f03950063c0e3c018f0891015b401560a02005584788015609f60055827c80156100a005583bb801560172005581d58015607520055803780156095a005583f2801560fae005583e9801560f9e0055802a8031e09c600c784148031e0fde00c780ba8031e005200c782648031e018a00c784438031e011a00c7847b8031e00a200c7818f8031e097203288062c1404018b08f10062c13e4018b08290062c138c018b07cf0062c13ec018b07770062c02e4018b03ab0062c1b94018b06e90062c0784018b07010062c1c24018b07110062c1f54018b07170062c1c64018b071f0062c1c9c018b072f0062c1cd4018b073b0062c1d0c018b07490062c23b4018b00950062c1d8c018b03a90062c0e7c018b07d70062c022c018b07f70062c0694018b08230062c00ac018b087b0062c2224018b08b50062c239c018b08e90062c23dc018b086d0062c0edc018b03df0062c0f94018b061b0062c0884018b048d00ea401be0fae006f8261801be018a006f8064801be00de00c781968031e028200c780468031e005600c784448031e0b4a00c7818a823da00df044b0037c02340185) (ReplayFast.packedGroup 3 0x7630014c01bc00530029002ac081400ab0207002ac1fbc00ab081b002ac20b400ab0825002ac20a400ab07f9002ac1ff400ab00550051c0f1c014703d50051c0294014708530051c21f4014708890051c14740147076b0051c00ac014707bf0051c1e640147086d0051c1dbc014709010051c1df4014707870051c1e4c014707a10051c1e9c014707af0051c1ef4014701230051c1394014700a30063c0054018f022f0063c08a4018f02970063c0a24018f00470063c103c029500a582808029611e200a5827d80296017200a581ea802960ffa00a5827c80296105200a581d580296075200a58037802960f9e00a58372802960dd200a580f0802960e0200a58384802960e2200a583ea802960e2e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x7770014c02e4005303ab0014c1b94005306e90014c0784005307010014c1c24005307110014c0ea40053039f0014c12b4005304ab0014c1fac005307e90014c1f94005307dd0014c1f6c005307d70014c1f54005307d30014c1c5c005307190014c1c7c005307270014c1cbc005307350014c1cec005307430014c1d24005308ed0014c02540053) (ReplayFast.packedGroup 0 0x5307cf0014c1404005308f10014c13ec005304f90014c20140053))))
def a19 : List (Nat × Nat) := [(20,0x1ac0c105f02bc14409e047017809c04101f00b804001a00c005c022005), (55,0x95c1cc0d6067831c17c0af051023810c04101880b8022005), (98,0x1bc0da06b02f814408e037815809c005), (138,0x2580f306d035815e0ab0458104060005), (140,0xf307703981820be05782a8144096047021808202e), (145,0x27007703ac1be0da06b034019a0c105782780e005e), (154,0xc806082c415e0a004c82581280900430104030005)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x5582bc801560b6e005583b5801560e2e0055802f801560e32005583ca801560e3e005583c5801560e4e005583c0801560e66005583b9801560e6e005583b2801560e7a0055806a801560e8a0055847781d2a005305010014c23c4005304f90014c13ec005308050014c1ddc005300b90014c0ea4005304ad0014c1fa4005307e50014c1f84005307db0014c1f4c005307cf0014c00a400ab0859002ac216c00ab08b7002ac22fc00ab08c1002ac161c00ab007d002ac046c00ab0103002ac0ca400ab04c3002ac0ce400ab0335002ac1ff400ab04e3002ac113c00ab0585002ac15dc00ab07f9002ac243c00ab00fb002ac068c00ab0289002ac1fbc00ab082d002ac20bc00ab0257002ac09ac010d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xc9000ac21ec002b08b5000ac0964002b00150043c21b4010f02670043c062c010f008f0043c011c010f01010043c100c0849005583f4801560faa005582d9801560e5a) (ReplayFast.packedGroup 0 0xac0f54002b03c9000ac030c002b002b000ac002c002b))))
def a20 : List (Nat × Nat) := [(10,0x8804001fc0f007783a81cc0da06b033c1900c7057828814009004201fc0f406e02f013808203e01d80800340180088030010005), (20,0xd606082f815e09e047017809c04101f00b804001a00c005c022005), (42,0x5b912b82b805c005)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1221 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1221 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1221 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1221 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1221 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1221 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1221 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1221 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1221 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1221 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1221 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1221 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1221 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1221 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1221 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1221 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1221 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1221 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1221 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1221 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1221 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1221 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1221 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1221 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1221 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1221 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1221 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1221 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1221 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1221 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<1221 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<1221 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<1221 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<1221 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<1221 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<1221 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<1221 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<1221 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<1221 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<1221 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<1221 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<1221 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<1221 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<1221 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<1221 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<1221 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<1221 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<1221 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<1221 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<1221 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<1221 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<1221 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<1221 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<1221 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<1221 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<1221 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<1221 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<1221 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<1221 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<1221 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<1221 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 64, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<1221 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg62 : ∀ i : Fin 64, outRef (3968+i.val)%2≠0 → outRef (3968+i.val)/2<1221 ∧ newAt (outRef (3968+i.val)/2)=(3968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg63 : ∀ i : Fin 64, outRef (4032+i.val)%2≠0 → outRef (4032+i.val)/2<1221 ∧ newAt (outRef (4032+i.val)/2)=(4032+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg64 : ∀ i : Fin 64, outRef (4096+i.val)%2≠0 → outRef (4096+i.val)/2<1221 ∧ newAt (outRef (4096+i.val)/2)=(4096+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg65 : ∀ i : Fin 64, outRef (4160+i.val)%2≠0 → outRef (4160+i.val)/2<1221 ∧ newAt (outRef (4160+i.val)/2)=(4160+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg66 : ∀ i : Fin 64, outRef (4224+i.val)%2≠0 → outRef (4224+i.val)/2<1221 ∧ newAt (outRef (4224+i.val)/2)=(4224+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg67 : ∀ i : Fin 64, outRef (4288+i.val)%2≠0 → outRef (4288+i.val)/2<1221 ∧ newAt (outRef (4288+i.val)/2)=(4288+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg68 : ∀ i : Fin 64, outRef (4352+i.val)%2≠0 → outRef (4352+i.val)/2<1221 ∧ newAt (outRef (4352+i.val)/2)=(4352+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg69 : ∀ i : Fin 64, outRef (4416+i.val)%2≠0 → outRef (4416+i.val)/2<1221 ∧ newAt (outRef (4416+i.val)/2)=(4416+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg70 : ∀ i : Fin 64, outRef (4480+i.val)%2≠0 → outRef (4480+i.val)/2<1221 ∧ newAt (outRef (4480+i.val)/2)=(4480+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg71 : ∀ i : Fin 64, outRef (4544+i.val)%2≠0 → outRef (4544+i.val)/2<1221 ∧ newAt (outRef (4544+i.val)/2)=(4544+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg72 : ∀ i : Fin 64, outRef (4608+i.val)%2≠0 → outRef (4608+i.val)/2<1221 ∧ newAt (outRef (4608+i.val)/2)=(4608+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg73 : ∀ i : Fin 64, outRef (4672+i.val)%2≠0 → outRef (4672+i.val)/2<1221 ∧ newAt (outRef (4672+i.val)/2)=(4672+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg74 : ∀ i : Fin 64, outRef (4736+i.val)%2≠0 → outRef (4736+i.val)/2<1221 ∧ newAt (outRef (4736+i.val)/2)=(4736+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg75 : ∀ i : Fin 64, outRef (4800+i.val)%2≠0 → outRef (4800+i.val)/2<1221 ∧ newAt (outRef (4800+i.val)/2)=(4800+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg76 : ∀ i : Fin 64, outRef (4864+i.val)%2≠0 → outRef (4864+i.val)/2<1221 ∧ newAt (outRef (4864+i.val)/2)=(4864+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg77 : ∀ i : Fin 64, outRef (4928+i.val)%2≠0 → outRef (4928+i.val)/2<1221 ∧ newAt (outRef (4928+i.val)/2)=(4928+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg78 : ∀ i : Fin 48, outRef (4992+i.val)%2≠0 → outRef (4992+i.val)/2<1221 ∧ newAt (outRef (4992+i.val)/2)=(4992+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<5040) : outRef i%2≠0 → outRef i/2<1221 ∧ newAt (outRef i/2)=i := by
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
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<5040 → wantedMask (newAt (0+i.val))=get4 s21 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<5040 → wantedMask (newAt (64+i.val))=get4 s21 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<5040 → wantedMask (newAt (128+i.val))=get4 s21 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<5040 → wantedMask (newAt (192+i.val))=get4 s21 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<5040 → wantedMask (newAt (256+i.val))=get4 s21 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<5040 → wantedMask (newAt (320+i.val))=get4 s21 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<5040 → wantedMask (newAt (384+i.val))=get4 s21 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<5040 → wantedMask (newAt (448+i.val))=get4 s21 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<5040 → wantedMask (newAt (512+i.val))=get4 s21 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<5040 → wantedMask (newAt (576+i.val))=get4 s21 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<5040 → wantedMask (newAt (640+i.val))=get4 s21 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<5040 → wantedMask (newAt (704+i.val))=get4 s21 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<5040 → wantedMask (newAt (768+i.val))=get4 s21 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<5040 → wantedMask (newAt (832+i.val))=get4 s21 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<5040 → wantedMask (newAt (896+i.val))=get4 s21 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<5040 → wantedMask (newAt (960+i.val))=get4 s21 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<5040 → wantedMask (newAt (1024+i.val))=get4 s21 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<5040 → wantedMask (newAt (1088+i.val))=get4 s21 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<5040 → wantedMask (newAt (1152+i.val))=get4 s21 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 5, newAt (1216+i.val)<5040 → wantedMask (newAt (1216+i.val))=get4 s21 (1216+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1221) : newAt i<5040 → wantedMask (newAt i)=get4 s21 i := by
  by_cases he0_10 : i<640
  · by_cases he0_5 : i<320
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
        · by_cases he3_4 : i<256
          · have h := newPg3 ⟨i-192,by omega⟩
            rw [show 192+(i-192)=i by omega] at h
            exact h
          · have h := newPg4 ⟨i-256,by omega⟩
            rw [show 256+(i-256)=i by omega] at h
            exact h
    · by_cases he5_7 : i<448
      · by_cases he5_6 : i<384
        · have h := newPg5 ⟨i-320,by omega⟩
          rw [show 320+(i-320)=i by omega] at h
          exact h
        · have h := newPg6 ⟨i-384,by omega⟩
          rw [show 384+(i-384)=i by omega] at h
          exact h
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
  · by_cases he10_15 : i<960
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
        · by_cases he13_14 : i<896
          · have h := newPg13 ⟨i-832,by omega⟩
            rw [show 832+(i-832)=i by omega] at h
            exact h
          · have h := newPg14 ⟨i-896,by omega⟩
            rw [show 896+(i-896)=i by omega] at h
            exact h
    · by_cases he15_17 : i<1088
      · by_cases he15_16 : i<1024
        · have h := newPg15 ⟨i-960,by omega⟩
          rw [show 960+(i-960)=i by omega] at h
          exact h
        · have h := newPg16 ⟨i-1024,by omega⟩
          rw [show 1024+(i-1024)=i by omega] at h
          exact h
      · by_cases he17_18 : i<1152
        · have h := newPg17 ⟨i-1088,by omega⟩
          rw [show 1088+(i-1088)=i by omega] at h
          exact h
        · by_cases he18_19 : i<1216
          · have h := newPg18 ⟨i-1152,by omega⟩
            rw [show 1152+(i-1152)=i by omega] at h
            exact h
          · have h := newPg19 ⟨i-1216,by omega⟩
            rw [show 1216+(i-1216)=i by omega] at h
            exact h

end C6NextNew
open Replay ReplayFast C6NextNew
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
