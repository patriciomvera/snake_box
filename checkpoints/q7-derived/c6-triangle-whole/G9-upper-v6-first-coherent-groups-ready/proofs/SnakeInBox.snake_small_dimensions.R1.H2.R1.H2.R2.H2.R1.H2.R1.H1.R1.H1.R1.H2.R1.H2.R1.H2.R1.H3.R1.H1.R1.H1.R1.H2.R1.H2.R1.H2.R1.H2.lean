import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
  let v : Nat := (if page < 10 then (if page < 5 then (if page < 2 then (if page < 1 then 0xd586d10c343130c645c618a062740850033fc427909e8ff0152c1401524548151c13e151854504085fb04045f603f85f515040b4150057a01bc57215c45440e282d80f442df0e200fc0edc0fa0ec00f701983530d28062029c05803c805203b013504c813103940df03780ab02a8042 else 0xe608560e6c91d2148327214032a220484c0cb08a5213884d21fc87e4171056413104440f50324024ff73fd8882220010c218c10a2180108217c85e214480d01d807501d0073207881d40bd0244018ff41d2c3d818f83d30f5c76a0f586390f005fe0eec6d50e505d30e3872c174457e) else (if page < 3 then 0x24e07711dd493a26c106d41a904f403075524b89a4268ca22289873b1cf473f248873c1cf8740249099b4045063417904e411903f40d1029232c6b21ab46af1ab86bf1a70643192864226805d721685d52164858418905d415d04d3fe04ef13c04ee23343e00f6c889222088724b039d else (if page < 4 then 0x385cebf3318bdd3760b69373cb683734b67372cdc83718dc52c7855e3418cc22c58cb82c50cb62c4cbcb2f48bd02f38b822e00b5d2d6cb5c2d60af72bd900f1f847e225a47f11fc907241c506f41b10664185051412504140dd02c4038a2741b90501e249b72500a2428f87701dc8774 else 0x2790e8139fcf8a3e2cf8d3f50fe139d4f833944e553decf7a3f64fd63878e233d84e213d80d303ea4cf333c4f5c32a4ca33288f5a3298ca53dccca032a0ca73df0ca13d60ca43dc0bad3d90b712ca0b253d08d603588d5e3590d5f3584ec134b4e4e349cee83b9cd0e33b0e1a3394ec0))) else (if page < 7 then (if page < 6 then 0x28fca3d28a49c526e09b1269899c25d8953251892f24948e5231888f21ac85c20bc78a1dd87561d046c51934603178458513d84660f843c60e783630cdc293052810d02f40793ef8f283f90fbf3f94fe63c08f033ec4f053ed0fe03c10fdf3bd4ed93b70edf3eb0fd73e8c9e9279c9e3 else 0x164057011508d4220a4028c095e257495b2440898225c896224887321b886c210083a20dc8351d887601d7875a1d647581c907211c747151c507131c3066a19a4668198c660196c658195c6511940618184860f183860d18185b516bc5ab165c2b80acc2a83a186c9370c5372988a49) else (if page < 8 then 0x2f58bd33408ced3388ce02d84cba2d78cb73370b9d2e6cb932e24b862e0cb7f2c88b192c40b0d2c28ad92bfc60121a49ae26a85832664582265855a0f148670f1086624d093220ac361248091f247090d2420906143c3d20f4013a0ebc38b0e240af02b83490f7439a03cc0f10374065 else (if page < 9 then 0x19d8ab42a306102b0ca0c2b3c26e1c6108f35a8a9021ecd6935a0aac2a88ea6096471e00a0aa320d0c2936b07423834db236bce53201c1260044d7d0ddc9161b6cdb11bdc07830d8a6312e8ec43accf2b38e0f6c3f70fd83800e023d3cfd23f34de33788fd03f1cfc43d30f9b36d0bd9 else 0x1ca47674214766421064e1b8c5ba42045bc187908041f096325908fa227889f212072a1b942d4241507900c00d02884fe73814e87211c89d3cc8f372e48b0f040c4251aac7d92a6cabe3a8cea52ec464509a4c64064000f24504291d94b343a805bd17003783b4908a0a04a8f0a5cdae)))) else (if page < 15 then (if page < 12 then (if page < 11 then 0x3354e583a2caea3af4f953d48cd9336cb7b34fcae73368ade3968d1e2bacc3b0d94012140800d23d000a0da4025008c01817a45ed17ac56715ac56a0d0c346045c115022808703640db2840a0f284497a26a4978264ca312948980143050b0f303cd0e11090246d08b212487c4219087 else 0x2040991e6879d1e804bf23204c612f84bb049012004404bc0cf47b12ff0bfd2fb4b422c00b292c047ce32c8b4a3894bf633e0cae2cb4e5631707cf3cb453b2d18b2a2bc8f512d20bc22f1cb2c36485f0390412c37ace3f3c38bf732c0b3f2cccd7f3600efb2ee4cf634e8cf71f40f1a) else (if page < 13 then 0x57c9c802182d504181f912b01e90fdcaa029c817e29d44080b300a229e8a7b2ac8ae50e04e9f0e4c647179009b03d0a9e2a7c107351855b338caa82c08ce63b3c8440fd8746124029a0a6037f1b7c494127c6a81dec33e12341fc0870561047820108f481a1e8423c090479907f83a1 else (if page < 14 then 0x604da731d06250f885c305b421818984dc087c67d06f8c7e32644140580c07058c8b825304172d2c213164058908145920a8c8dd06a41de22bc4e3084420c122499107247921398fea138817b288c4e411d47e71a7819b1e4422506c0222286821e13944e7245ca4728e458a155c2c2 else 0x89c1cf18a845709e058f093c588251c72e18c463d1668c6d354c854092842c110097d23e44a6072c4b219204b831cc47b11a08f83508a2b17b84ab07a06212460bf307209621104e9808bc7c11a0098b304864c104059e06e4c9e08d89ec19846bc089048006bc208168c4642d109ea))) else (if page < 17 then (if page < 16 then 0x25d09041e5085519c02041338c1912601c53f3023420906642fa8283161820b18f04c23038596161cc0a0758beb18882f92d304b707c828e0a3cc06162c48b164449a3574a5b32748de19e476b20cc5c525bc5df0a5427e1590169030c47131bcc771694655337c599072824e09ec239 else 0x5f01e2103422319f0691129479727289d92760ab908a06233a84790178832110985dd41cc3a80eb093123fcd123450b9a340c93b341cf913dd8d133e40cfd2ddcd1f2df4f632eb8f693470f94170879326e88e3295c28208189661e6078d13c878c1e38291090c26729309b91ce8237) else (if page < 18 then 0x221800111bc1a5220c50a0b406fe30fc6971fd07db27584a8320cc82071847c31c07111348da010f81df12844a9078c47431e429406b468c07844fe23087ef2ad870813849d222b4f2e35c88aa0ac070f1c404970c7470413d0c052fb84aa2a94c6c0dc849b13eca87294423e2a14bd1 else (if page < 19 then 0x7b0e7a07441f61ebc2e312d82f305d8c78292c1db134c7f51f1418035487f3352479523984850a4848607ac48408c0284121c96e079c22c355cbef304ca541fb81a83260f1f283416f25a818a3f2c23208c425009481ff059466f19d466e076878f06b89d51c2401019c44f82514877 else 0x10930bd42f20c7846e0ce003e093069425943003c70903089865e0c0416625f033602b033135282140ce463317782d2252447239dc45c255c14d092c65f09085e308fc64124c021939d838c270076816903c7253895113cc4b513041d5075017d0cc049c1ac4b3025cc1d2)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 10 then (if page < 5 then (if page < 2 then (if page < 1 then 0x407d01f407d01f407d01f21f501f301901f407c88f407d01f407d01f11d42e83dc101f0baccfd20fc2e918e82250a1845108dc0e9407c182175802727a81cc07442f510d8ceb01c8c14340c3222da802c0830c08061c1e31e48af7073501f407c2da407cd423de82dc12289eb0004915 else 0x407d01f407d01f407d01f407d01f407cc37407d01f086901f224101f407d01f407d01f407d01f407d01f407c91a407d01f407d01f407d01f407d01f104101f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f) else (if page < 3 then 0x407d01f407d01f407d01f407d01f304501f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f1f8101f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f else (if page < 4 then 0x407d01f407d01f407d01f155d01f407d01f407cc39407d01f407d01f407d01f407d01f407d01f407d01f184d01f407d01f407c283407d01f407d01f407d01f407d01f407c8b113181fe407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f else 0x407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407cacb407d01f099901f049501f407d01f2b9101f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f))) else (if page < 7 then (if page < 6 then 0x407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f else 0x407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f) else (if page < 8 then 0x407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f else (if page < 9 then 0x407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f else 0x407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f)))) else (if page < 15 then (if page < 12 then (if page < 11 then 0x407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f else 0x407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f) else (if page < 13 then 0x407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f else (if page < 14 then 0x407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f else 0x407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f))) else (if page < 17 then (if page < 16 then 0x407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f else 0x407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f) else (if page < 18 then 0x407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f else (if page < 19 then 0x407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f else 0x407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f407d01f)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 10 then (if page < 5 then (if page < 2 then (if page < 1 then (0xdc06602700bf701c80dc06704062029008c101880b40230406202f008c101880bc053c406202f016c101880bc05b2f096cbc23f2f088de02b013803f1017809c01f2d088ed01e80b404be80b404a00dda0310168097d01880b404bb405a02b012da02b0128037d01680ac04b880b4056025d602f015802f580ec05e02bec05e02b005eb01780b4057780b405600bec05e02d015e901880a404b880a404a009e4062029012e701b80bc04fb80bc04e007ce02f014809f701780a404f4a0650148097081040420198202100c80470810404201d8202100e80470808403e019b603b00d802ed80ec03e01bb601f00d802ed80ec03a01bec03a01b005d701b805c00f5c06e01f00bd701b806402fb806402e007a20110068026780bc01e0079e02f007802ef008803c00f7804401e00b9a02d00880366807402200db403a011006cd01680340176804401a00be804401a00b92029008802648064022009c8044012007,0xb080adb0aad0a7f0a510a2309f509c709990983096d0957092a08fd08e708b9088c085e0831080307d607a9077c074e072006f306c50698066b063d061005e305b50588055a052d04fe04d004a204740446041803ea03bc038e03600333030502d702a9027c024e022001f201c50198016a013c010f00e100b40088005a002c0000) else (0xc20590248067c81840b2049c205902b8067c81840b2057c205902b812708144092011e206102881270814409a011e206102881378814409a049c20510278047881840a204fe205102781270814409e049e205102781370814409e04da785369e149a785069e13ba784de9e12fa7847e9e111a68447881b40a204dc205d02881375813c09600bd605b027812f5813409600bd605b026812e7813409600bd604f026812ed813c09a04be206902881274812408e045ae04f023801f3812408e007ae049023801e7812408e007ce04f024811eb813c092047a084be8212da0847e821118102080f4073f408203d00efd02080f405b0407a02d00efd01e80ec03bf408203d01dc101e80ec03b0407a03b016fb01d80cc037ec076033015f6033015806fd80f4076033f204101c8067c8104072029820390148067c81040720378203901b80a7b80dc066027,0xa480a1a09ec09be099009620934090608d808aa087c084e082007f207c4079607680752073c0726071006fa06e406ce06b806a206740646061805ea05bc058e05600532050404d604a8047a044c041e03f003c20394037e03680352033c030d02df02b102830255022701f901cb019d016f0142011400e600b8008a005c002e0000)) else (if page < 3 then (0x7f03d81ac0b7f40f605b01dff03e81ec077fc0fa07b02dff03e81ec0d7790b8de42c3790a0de423f0207903a80e6040f207502cc081e40ea069f207703a81a6040f207703ac081fc0f2077ee06702b80dff81dc0ae037fe07703380dff81dc0ce057f207702b80dfc81dc0ce037fe07903b80dff81e40ee057fe07903b819eea125b8853ee214db88506e213bb884dee212fb884b6e00f004001c40dc06c0340142e00f004001c40dc06c03400c2e00f003881b80d806802800c2e00f004001c40dc06c02800c2e00f004001c40dc06802800c3881b40d2031fe06f03580bf881b409a02dfa07103680b7681ac09a02d8103c81c40d3e40d2049014f903881a4093a40ce049014f9034819c093c40d2067024d8429f610a6d84293610a0d842230206102c8086040c205d010e102e8164043840ba059028fd030817403b840ba04d00efd030817409bf40ba05b026e102e816c09b020790308167c81840b2019,0xaff0ad10aa30a750a470a190a0309ed09d709c1099209630934090608d708a8087a084c081e07f007c2079407660738070a06f406de06c806b2069c06860670065a05f60592052e04ca04660438040a03dc03ae03800351032302f502c70299026b0255023f0229021301fd01ce019f01710143011500e700b9008b005d002e0000) else (if page < 4 then (0x1820b905b82a70417e0b905bdf82dc14e097ed056829411bda0bd0568297a41520a5044f482e41520a5b90548294113d20b10548296c41520a5044dc82c41520a5e9054829c14b720a90538296c41520a7052db82a414e087e5054829404b7e0bb04f826efc16e09f04beb827c12e087d705b826412f6e09904b821f5c13e09904bcf826412e087d1048823c11ba20cd04882373415a091046e6827412208dcd04882341173a091046822f44192091044d882a4122089c9054824411352099048822724122089043d48244112087c08486040f2061020c081f40c20418103f81c40c30207f03c8106040fe07d020dfc2fb7f0bcdfc2e37f0b0dfc29f7f0a6dfc2837f09ddfc26f7f097dfc25b7f08fc081fc0f6077be85c6fa1418103e81d407b0207d03a81b7e81ec0ea05d8103e81ec0eb0207f03e81efd81ac0b603bfe07b02d80eff81ec0d603b,0xa450a1609e709b80989095a092b08fc08cd089e086f0840081107e207b307840755072606f706c80699066a063b060c05dd05ae057f0550052104f204c3049404650436040703d803c2039303640335030602d702c102ab0295027f02690253023d0227021101fb01e501cf01a0018a01740145011600e800b9008a005c002e0000) else (0x8003c41d80e806802c00e1010788344163e20ed06882c7c41da0e9068f883bc1d20d1f107783b41a3e20ef07683a6020ff07883bffc1e20ef057ff83c41de0cff1076833415bfa0f107682b7f41e20ed066f883b41d60cdfd07883b41d70107c83c41d3e20e906482a7e41e20e9054fc83c41d20c9f1074839c153e20e90738327841ba0cd04ec041f20e106cfc83841b2099e106c835c133c20d906b8327c41c20d1048f88344192091e10688324123e20e10688327c41a20cd048f0834419a091f1070834419ba20cd0648247c41a20cf048f0834419e091f1070834419fa20cf0648247c41a20cf064e8833c19a091f1068833c19bd60cf065822fac19e0cd065f4832418e089e706b831c10fce0c9063821f5c19e0c9063ff82fc16e09fff05f82ec13f7e0bb05b827ffc1820bf04fe082fc16e09fc105f82ec13f820bf05d82dff41820bd04efe830417a0adc105e82b413bfa0c105e82ef0417e0bd05dfd82ec16609bf906082e4133f20c105c82a7041720a904cfc83041720b7,0xbec0b950b650b360b070ad80aa90a7a0a4a0a1b09ec09bd098e095f0930090108d108a208730844081507e607b707870758072906fa06cb069c066d063e060f05e005b105820553052404f504c6049704680439040a03db03ac037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000)))) else (if page < 7 then (if page < 6 then (0x1f607bf903cfb81dfbc0dfda06deb035f481a79c0cfc2061df02fee8177640b3ae057d1028e7813f3409b9604bc9024e3811ef407b7603bb901cdb80dec40635a02dab015d480a69c04f420219f00fce80766c037320199700bc880463c01f1a00d8b005c480261c00f0107e83c41c30107e83e41830107e83e41e30107f83c41c30107f83e41e30107f83f41e3fa0f506e82f7f41ea0ed05efe83d41da0dd8083f41ea0bd8083f41ea0dd8083f41ea0edfd07d83d417bfa0fb07a83b7f41f60eb05dfc83d41b20b9f907a83a41730107c83d4173f20f707a8367e41ee0f5074ff83e41ee0d78003c41dc0ec07403400e10007883b81d80e805801c3c41dc0ec0740340160070,0x831081c080707f207dd07c807b3079e07890774075f074a07350720070b06f606e106cc06b706a2068d06780663064e06390624060f05fa05e505d005bb05a60591057c05670552053d0528051304fe04e904b904890459042903f903c9039a036b033c030c02dc02ac027d024e021f01f001c1019101620133010400ad00560000) else (0x47007801e7007801ee009003f02377eb034eff03f00fc07cfe07c01f80f1fc0e003f0183f01c007c0307c03800f0060fe03f0157f819c07e0277e03380f804ef806701e009dc00ce030013bf819807e0267003300c004cce0660138099fc0c803f01238019006002467032009c048cc0640130091fc0ba03f00ebe017407801d7002e80c003ace05d0138075980ba02600eb2017404801d7f02d80fc036f805b01e006dc00b603000db3816c04e01b6602d8098036c805b012006d740b601d00dbf815c07e0177e02b80f802ef805701e005dc00ae03000bab80aa02ece057013805d980ae02600bb2015c0480175d02b807402eb605700d805dfc0ac03f00b3801580600166702b009c02ccc0560130059900ac02400b2d81580360167f02a00fc028e005401800519c0a802700a2b815002e0144801540219c0900270042b812002e0086cc165b3019694149a5012404103fa07d,0xaa70a860a660a470a2f0a1709e809b9098a095b092c090a08db08ac087d084e081f07f007c1079207630734070506d606a706780649061a05eb05bc058d055e052f050004d104a204730444041503e603c4039503660337030802d902aa027b024c021d01ee01bf019001610132010300e100b20083006d00570041002b00150000)) else (if page < 8 then (0x28413a08d9d04d82368413a09bd905c826764142099b9050826684132089d904c825e6412e089a104c825e741339609b045d5826c1179608f045e582341175608d045cd82341171e08d045e3829c10f8e097043e3823c10f4e08f043cb823c10f4a0858b043ef03580af781ac097ec0de06bde06d035ef033809fb81bc0cfa40ce027ee069033f50328097d816c037ec0b604bbe05b00ddf02d812fd81740b77c0ba05bee057023df02b805fb817c0afdc0b2057be05902bf502adb02ad702aca023ba02100efa02100ec201d006c201d00dd9010806790108066100c80272017004c201900bd500ed500ccb007802eb007802fc01a00b9c02e007,0x7d607b407920770074e072c070a06e806c606a40682066d064b0629060705e505c305a1057f055d053b051904f704d504c004ab048a046904480427040603e503c403a3038203610340031f02fe02dd02bc029b027a025902380217020301ef01db01c801a70187016701470126010600e600c700a70093007f005e003e00200000) else (if page < 9 then (0x15fc15c02e8003841a00c105f02d013e084a204f824411e084b002b010007d03081780b00500166941e20e906482b0144084d283c40e3c20dd06c8334168084aa804f00f803ed80b405601b740381ff837c13f5e0a204f823c1095fc19804ce106f827f7c19e09fb404e0260109820b40508244109f80f807a839016955005e011007e9416c06a03300daaa002800dc20b40508244109e20d10488130091dc0d0067832818c08ef107503a41920a2bc02000f20760340184092038d282b4153fe0f10778390145e20ef072033c145a507282b74a0c1020d300f606c02d814009e04d0067203501980c8022005001a000e106e035c1a00a0b5057f00e0062bf8157f81800bf05982b813c033ea0730390145a501ad380dc05e028013c094007d604f026012e08fa204502181096004001840b60580280083660bb05be9416bd00d8068032418c0c4ef07582afbc1d60cbfb07783afbc1da0ebe7063829fbc1ce0a7ef073831fdc1de0e7ef074839fb41ca0a5e90728297ac1cfd60e5e7072ef835c18fee0d906bd2828f7413a08d,0xc690c440be00ba40b330adc0ab90a700a3e0a0f09f709d50999097409520930090108c508890857081a07f507b9077d073406f806940671063505f905d605b3054f04fa04b0047e0466041003e103cb03740338030902b2028f02790230020e01ec01ca01a8018601640142012000fe00dc00ba00a50090007b0059003700220000) else (0x65e31082d806d88c17403acbc623cbc62105d00eb391886fc82d015c0340176222fc82d00697e8ba20a80145fa2e9df805400a2fd174415802cbf05d1b4c57fe046ed07001837783800c1ac41ac05602a6b034d833809da7419c04ecbe0c802462305b00db1002d00695f8120010d8869b02a57e2aad54043021000d5501140840056c834a074d906941e95fc34a0ac0545d02d81680b3afe0c802457f067013b901900c5e40660317e81780bb059023c117ec0b805b82c811e087ba05600bc05600bb5057f020808403f7007803901920c60440210100071037014409a048018600103401680b0054828813e0910424001ea0e407083781a00b40500212020f507883901c20b48083fc1ea0f107202d3401520a5050024411c08cb803c010007103701a00a002daa802f00f803f6016e0a9050026412c0918f017807c01f00d005801d680ac022005001b4a0ac0540156d3018404201fafe0ba01d7c83841700a004c82581110107a83901c20c105a62205400a34a02d014da600e0062000f907b03a01b00b8ddc6b1aa804f017803f3c14409104782130015006802100f0070030010f1076839819a0a2,0xd570d250d000ce80cb60c9e0c5f0c2d0bfb0be30bbe0b8c0b740b5c0b2a0b050ad30aa10a7c0a570a320a0d09e809c309ab097909470924090108cf08a0087b08560834081207c90780074407050653063e05db056a052004d60480041c03ea0394033d030202d202a0027b022501db01b60193016e0124010c00da009e003c0000))))) else (if page < 15 then (if page < 12 then (if page < 11 then (0x7c02e416c0b40540263f81de0e506702bbfc1820bf05a02cf9815c0a8053821bf81f00f706b02dbf81f00f7073035be01c00d906b0323e01b20d60640263e01c00d906b0263a819c0cc065822bf81c00df067027ad813c09804b821be01c00d9064026320150098044821bf81e00ef06702bbf01c00dd06602739816c0ae053821b7413c09b047f203501980c805401a0088038018e406a033019004400a0035640e406a0330190045c80b405602a0088014006ba81c80b405602a5401a0088038018005001a4205401a007003175011002800d5f011002800d25011002800d4f07501e80dc06c03581280557f07501e80dc06c03581280557107501e80dc06c03581280554f07301d80dc068033811804d7f07301d80dc068033811804d7907301d80dc068033811804d4f06b01d80bc05802b811802d7f06b01d80bc05802b811802d4104e017007802000e80680191104e017007802000e80680194104c016007002000c80580111104c016007002000c80580114f045012805401a00700300177f045012805401a0070030017da8e82072ed073f03974303974238183a81c806a03274038b83a80d5d08e060e607201980c9d00e2e0e603376907f03e00fc078ed60fe03f71637683900c9748b520a20115d02d382880456a0afe09c00e5a604e0072d30260031cf8e2fbb8d8a0d602b6ec362e9c339832009197c19804cd3865fd34673,0x102f0fe60faa0f6e0f320ef60eba0e7e0e420e060dca0d8e0d520d160cda0c9e0c620c260bf70b880b330ae90a940a570a0209c509950965093508d1086d080907a5074106dd0679061505b1054d04e90485042103bd03980373035b030f02dd0291025f022001fb01c9019701650133010e00e900d1009f00870055003000180000) else (0x4400a0030010004401c008a401a00b005002481180117e04001fc0ec06e02f00fafc08003f81e80dc05e01f5f810007f03d01d80bc03eb002000c205e02e01400416004001840bc05c02c0142c008003081780b805801058010006102f01600a0020b001840bc05c02c01400414c03601700a004d02500329806c02801340940440064400a0030010004401c00cb002000c205c02c01400413603b00f8070037013005b0008103e01e00e00600206f036413e09a04c823b7816e0a004f826811de20c9054828012208eef07382e01600a90446082a413e091046021f401600a0048822c111a00b005002441180878002f016e0b00500103d81bc0d806b831812dd00d8068032418c088fa07703b01d60ca0556f028013e09a04b023be817c0bc05d82a8135ec0b805b82c814c096d0058028012208c0447f030017e0ba05b02bb001620ae05602a01217c0bc05c02c0140040ec06e034019a0ca0624900c803401600a004bd00d00648318188088b0050024411c08c04463029812c08e044021fc01c00d10670330191d00d80680324188088dc06803341940c40467603701a00cd0650233401600910470230111c80b405602a014a0a2ea05702b015608a0157e03c01da0e406602b33015809c0468228019ec0ee074039c18c0a6fc07683a81c80cc0564001fe0f6077037817dbc0be04f826812c08ef605f02e016e0a604b7402e01600a90530223601700a004c8258111c20de06e03601a00a08003841b80d80680282000fd07d03b01b80bcdc05e028013a09a0467d02f01760b2055026bf817e0ba05b02b813df40be05d82c815409a8002f01700b00500102020fe07e03e01e00c0,0x132712d01279122211cb1174111d10c6106f10180fc10f6a0f130ebc0e650e0e0db70d6e0d250cdc0c930c4a0c010bb80b6e0b250adc0a930a4a0a0109b8096f092608dd0894084b080107b8076f072606dd0694064b060205b90570052704de0495044c040303b90370032702de0295024c020201b8016f012600dd0094004a0000)) else (if page < 13 then (0x48014007c03901800bc054029012808002200e8003c41a00cd06482a41440a004882100e1800980400160078038018008003201600460026010005801f00e005202000c80580233a09702b80f406e01f00f0076030017802e9c0ce03901b80bc054027813409202200776b0b004041fe0f1030814009a0490104001fc0dc06102b814009e03e010003bb81a00cf05f028813e08e042013803de20d006483101600a90510280122084f106782d015a0a2050024411c084b4c5540880140092030010004401dc80d005a02c014a0a004882381099e0b7054828813e09d048821003db20d006602c0158099048823402155025c06e01f00c005e00e00680274a0de05f028814009f0470213b81a00cf051028013e08e0427883b81c20cf05a028813e084de06b028013e09a04c023810df20d706082801320910438063661a507e83e81d80dc05e02d2f008003f81e40d005701c0067a11c0c1680a504201a80cc02d9701c40ce03e01b80c005e02aa401e40d0057028013c092008a601b00b8050026803c017a507082f814409f0488213b81c20cf051027c122084a701b80bc05002781180170007f83b81c80b7051027fd416c0b405982940ea025f106482e01600a90530267c41c80b40588294122084cf064829812c091047021e000f907b03a01ae0a904cc001f20f607883841920b8e806783241880910438122bc07e02f81680ac04e00f5e010007903b01a00b0038a0030010003e01c00c004120030010004201e00c00424004001080780380180085601b007803001640ac018ba01f00f0075039019006940060020007c03c0180082800c004000f807803801050018008001f00f0070030be02000fa07a03601700793603b00f8070037019005a800c001f00f00700300104b807c03001780a804c00e9701b807c03001780a801d2e03700f806002f015009a5806c01e00c005a02a0064b80dc03e01800bc04c00ea701b80bc050027811801d4e03701780a004f025011afc08003f81e80ec06e01f5380dc05e027812808c00ea701b80bc050027812801d7e03f81e80ec06e02f00fa5c06e01f00bc0540260074e80f403e01e00ec05401a,0x18b3181c17911707167d15f2156714e7146a13ed13701300128d121d11ad113d10ca106610030fa00f3d0eda0e760e120dac0d480ce40c8d0c360be00b890b320adc0a860a3009da0983092c08d6087f082807d1077a072306cc0675061e05c70570051904c2046b041403bd0366030f02b80261020a01b3015c010500ae00570000) else (if page < 14 then (0x3110694220050018008002200e8003fc1fa0ee072037817c0a2d2837817c09f048f40376869425c0e402780f806002f016de02c008003f01e40e406102f81500a004e02480e005202000f74038b869425c0e405d013c07c03001780a6d304400a0030014808002200ee807172aa04b825804d01f00f006e03001780b405400ee807172aa04b809e03e01800bc05b6980c2041010f4038b955025c04f01f00c005e02d0076220d2810406202fddc6c52d3047809e03e010007c01da5072038419e0b005002474a0e406082c4123d00e2e5540a704b80dc05e028013c07c02f010007eaa047c0dc03e01780a404a020008803b4a0e105982bc13e08eb4c140088030010003e01800b404a020008803b771b140fe05f027eee36281fc0c205fddc6c52aa02000fe06e030814009e03e010007fa01c80d80648318111b30d284b81c806e01f00c005e0290075d10d280b0051a502a80b005155034a14e03701900bc054028013c0580280076220d280b0051a504800b0050010d3a0e006701c40a3a506002b810007f03700c005c029010007c01d69818009004001b807c03001780a404a0200076b1030817c0a804fb505550480104043d08e0655409703900dc06401f00c005e0290075540d984b815806e01f00c005e02c014803ad306942800c004001f40f205401f00cc060020e80717035019b58850410007f037015007c02000f803b5885f813c08003f81d80dc04f01f57f0d28278082021d906941fa0f9d28380120041010da60a0044018008002800f8060020008803ba083d40f807803ada604801040436982800f506002b810007501f00c005c02d0107f03d410207503881078b83f80e407103780be000fe076037017807c02000f806801dac42fc08003f81d80dc05402780fba01c5caa812e03700f806002f016803ad304bc18008002f00f806002000f803b81955034a12e04201c40dc03e01800bc05a00ed281ceaa04b019c06e03601ac0a004f026812407c03c01800bc05a00ed2838013c041010dd00d28278082021b4c055e820fc03e74107c01e34a07203501980c802c0144001fc0fd07d03e01d80e607203841b80d005d02e016e0b4053029414009903e01d80c0025cf06603241680b005682881420910470220108010,0x19d61970190c18cf184f178316f6169015dc1569153714b71478140513ae137112ca124a12001166112710e8104e10050f870f550f250e8b0e590e1c0ddd0d450cab0c6c0c2d0b930b060a6c0a3a09ba0947090808d8089b080e07cf079d070306ba066e05f1057e04fe047e03e403ce030002c30284026c0247022201cb00a40000) else (0x3c01c20c105f82b813e09104081fc0dc030016803b77169834a11e03f80f804001f0076c82e00f0068824410006e030014006002dd6207f02f815003f69825811004801b00a004d02480ec06002d010003f4a0e501600a32f869429c0e106882440fe06e02a003b4a0ae01700b005188c34a17e06082fc13e08003f81b80c805ed285f810007f03a81b80c805e01f00ec06fc0c36417007802000dc05001800b6f808003f81f40d806102680ec05bc0c2fc17007802000fe06e02f014007c0300146941b00cf05f82dc15209f048df82d01660af04feee36296980c205d02c8127a01c5cd8a5540a701b80da05e028013c01dd00e2e1a50a7030412206e03481780a004f014007f81988c34a17e07202000fe07b03b81b80c805b01f007fc01c80ae03f81bc0c9d08e066b107703901be0d0067833411c07f03d81900ac054d6217e0b002000fe06e030814007c020d6216104001fc0dc05401f008003e00ed625a60b002000fa06102e81640a805002780832f83f01e00e407003701a20ce065032015809103480b75896a0afe16004001f40c205e02a0140041a506782f813e091b4c14006002000fe03701800b404197834a14006002e810007f01800a0041ac40b405602a6941bc0cf05f028013fd042020c103e01e2e206e03601ac0ba05b0155a60b002000c205e0280134092020d6208003f81b80c2054028013c07c0200076cc34a0ae03f81ec0ee05701700b7771b140b4056d283901a00c1048823b5884bc10007f037015007c02000f803b4a0e005602a00c17e04001fc0fa06e02d80f803fb20d282e8167d00e2e1a50a704b80dc05002780f806002f00769417c0bb05b82c015209f04881031103c015c031017e220d28197b81c80de068033c14a08ee060f007503900da02dddc1a5060024010007f01800a004001fc440f005700c4051bb834a08003f81b80c805e02a014009e03e010007c01da5072038419e0c1048e9429c0ce066032017406e02f00e801dd041ea08103f81d40e3a505701680ac02ef00570104063d00dda1a509703900dc03e01800bc05a00ed285001800ae054020007c03001700834a14105702000fe06e02f00f806002000f803b819888aa812e07802b80dc03e01800a001d97834a0ba02080f4051a507f03380be01fd283f41c20df06e82e0111e0070,0x1a7a19d6196318d8189917f217c217421705167815ed157a1509146f140b13cf137612e91242118e1145108410040f840eea0e360da90d6c0cf90c790c470bfd0bbe0b670af40a6709f609c4097a08fa08bd08590829078f071e06df06ba066406180598055904a5045b03dd0391035403250298021a018200f500a9006c00150000)))) else (if page < 17 then (if page < 16 then (0x5d007802780c3a7419c07f02f81532f85c41fc0f5066032010007503901b80c205001f6b107a81fc0f60750308164093e00e0057027805d4f07802000dc05001f00c005e02c014003bc0041b307f83b81d40e606782d01600af05602a011d88c3661a50a003fc1dc0de06002f81580a804000f8060020c465540d984780bc05401f008003e00ec441a5072f4038b9b14aa81700a703c00dc06a02f014009e0300076ee36295500d604f025811f4a0ae03280bb4a0ff059827c12208ead40ce04800bc01fa503300ec06e02f01580a34a14e07202a00dc06402f01500a004f014003af808003e81b00d606102680ec05bac4ba01a50b003d413c08003a81840a00208003fc1c80cf05f028811db20b803c015c080037014006002e01469417406b01780ac051a507f830417c09f04765e0d9869425c0e403700c005e02900f803b4a0ff05f027c12208ee0612e07801b407c03701800bc05b888aa81a5088014006002f0100046020f907a83901920c60446b12d3058010007903081780a80500106b10b005381c008003701500a004f010003ab502b812004f007d7e048013c01fa507f837817c0bb05b82b81580a904f823bc01980c803681a40c802c0145f82d306942800c004000f806e0300105f80d280b00517e034a14006002e816c08001f00c0041a508003fc1dc0e4059827fc01c80e106802fc13e081d283901a00cf06082475803c01c20d006702c015a0a0048823c0a3c0caa81a509d04b81fc0ee07603901bc0ce06002fc1740ae055028013e08e03f81f40dc06402700c005fd08e066ee36285f81c808003f81b80c805e01f00ef4e06941c80d0067827c12204c0247f03c01c80d106082fc13e09104081f809e03001780a7640fe07802040fc061fe07803901a20ce05f827c12208103f80a74a0ce057027801f9c0c802400bc01f7103f81b80d006702300dc04d8883661a507202b80dc05001f00c0052020008803b4a0ae02a0070030011007802bb486942800fe06002000fc03e01800a4041fc0f0070834019a0c906002a413e091d283901a00cf066832413e091d381a508003841a00cd06082c01520910260120051a508003841a00c105802b8152091026012005dfc0f007083781a00c906203001520a004cf030a783c010007f03701780a003e01800a358853c10007f037015007c02000f803b1186941c20c105f82c015209f04882000fe06e032015001d88cba00f007203841820bf05802b812208003f81b80d805001680a801fac034a0ce06603201740b604001fc0ea06e032017807c00e,0x1d2f1cfd1cbe1c171bb11b751aea1ad51a3d197c18fc18d7182317ca179a1750171116ba162215b1152414cd144f140513bb132e12e4127111fe11a71127109a105b10290f9e0f3b0ebb0e890e090db20d5c0d120c850b350a8e0a1b096a092008960859081d07b9071206ae062105a4054004990401037702ea026a01a900c10000) else (0x5a6097830010005001f00c00400110076232aa06cc25c0c004001b807c03001780a404000ed2827803dd08e0655409702d014a08403700f806002f016803ae88694082031017f42381974434a0e404201bc09e02fd6214104001fc0dc06102800f8041d08d625d10d285f81c808404001fc0fa06e02f015007d0007a83c41dc0e406803041680a505102100e1f80f907a83c41de0e407083401820bd05802b414a0a205001c3f41f00f507883bc1c80e106803041720b005482941440a00386941fa0f807883901c20d006082b41440a0042742358955029c0b405282100dc05e02a014009e02d00774235895501c80b4052821010007f03701900bc054028013c07c03001780b6020f507883901820b4e846b10be839010007f03701900a805002780fba11c0c34a17f07a821010007f03a81c40dc06c034818409e04d01d80b405574434a0410188046d3010404201ff0072024410006e014dfb0d2d3c1ae07a02f01700b604a00d5fc1ae07a02f01700b604a00d6ee362835c0b5ac41ae05a02a6b032c137be0d604deb027c13608bd605d8274137ac05bd605d827c137fa0e106e835bf41ba0d6066ee8358137be0dd06b7d03781b80d6065026b5c17409c04d822bf01c00dd06b8273a81ae0ce065822b5819e0cd065f5835819608bdf06b032f801ba0d70660273ec1be0d6aa81a509703900dc05a02b013c07c03001780a7a11a742e20e406702000fe06e03201500a003efe07803901c20cf05f82b815009f04881bb2f83c01c80e0067827c122051f00540278101a5057027812002f007e9425c06e01f00ec06e03001780a001de00e406082a010006e030f4238185f81c808003f81e40dc06d032017807dd08d6217e0a7039010007f03701900bc054028013c07d698120061010e942e20e4067027810007f03701900bc054028013c07dd08d6217107202000fe06e03201780a805002780fb11069415c04f007f42358955029c0e403701b40c805e02a014009e00ef003080bc03e00ffe078038013c07ef0072030417e0a804882000ddd04b4c1780b805801ea0f004001fc0ea06e03401840bc050026812406fa50bf053810007f03701900bc054028013c07c00e,0x190b188b17e417c1171a16db166815f5154114a913de1313127b11c710d210880fee0ef90eba0e880e3f0e270dc30d5f0d2d0cfb0cd90cb70c880c590c440c150be60bb70b950b730b2a0aee0ab20a760a470a1809f609ba099808fe086407da0774074506fb067d0627058d04d904a703f5034e030f0268022c01f0018d00a50000)) else (if page < 18 then (0xd620e002e815809bb20d283968010107f83f010007c01f00c0052020d6208003901b80c2054028013c07c022010007c01dc00c8038814409b5ac1680a20116220510240021a502880e806df20f506c83241700b7059029813c08fe060fe07201c80de064017eed0d906941fc0e004081074a10007a83c41a009103a81380830007a83c41dc0d005a0294122070d283c41c80d006702b812208003f81900bc04e02080834a0fd07c03b81d80e9072037c1a00cf06402f01600a80508246020f107703b41be0d006782c015a0a80528284123ac4b4c11e02f015007c02000f803ba096a0afe14007a830015808003a810407c03001680834a0e4070834019e0a904f82474a0f0072038019e0bb0488144082036d2833817608e027010406c021ff07b83d41e20ed07203341680a2c461a50bf039010007f03c81b80c805e02a00f803fa507a82b813c08003e01e00ea06e027810407c028010003b4a0f5070034019c0b705702a412208003f81f40dc05e026012008203e0106c834a0d005702b412206102f015009e0410106941fc0f5057027810007503701780a804f02080a404000edda1b20d284001a00ce05702440dc06002f010407c0290106941e20e4068027c123a507883901a00ce057024401fc0cc441a507202000dc06402f010407c02f010007c01dd08e060e4037819009e02fe847032aa03d41c80c004001fc0ea06e032017807c03001780a404000ee2e0fe07202d015c0a203901bc0c804f01171707f02b80fc072037813fa083d410207f03a8106000f507203841a00b404f82131186942000e406082c014003a01b6941ea0f106802400820218003901a00cd06483041680a5050024411e070cbe0f107203841980c105e82d014a0a0048823c0a204ffd07883841a00cd06503134a10007203041760b705802834a0f5070833419209f04881c40a204f8003841a00cd06483041680b005102801220840240043c41c80e106803341880b4051024410807002000da000d006683101680b005482941440a0048823c11808402000db11169834a14006002000fa03e018008311069406202f008ecc1fc07e01d00dae806941c80d0067828813c084010f883901a00cf052827c11da507883901a00a0048823b5896982c010107881c80c20540280134092020f1072037819e0a50510244109a00b405802a414409f048e2206000d0038018c461b3097830010007f0370178060020c4457f05100d0045e20e406f033c19a0a20470213660fe05d02d80fdac4aa814e03701780a8050027812401de20ee06f033c1920a20470213341800bd05d02d012208d,0x1dc81d891d661ce81c411c051bd31ba11b711af41a9b1a4219d1196018ae17e2173d16ca161615b2153414d0146013b912fa1207116f10b00fef0fa50f410e8d0e340d4c0cbf0c660c1a0bb60b430aec0a5409a0094a08e6086807b60712064605c60587054a04d70481042a0390032d02d70298021801d90176013900b900560000) else (if page < 19 then (0xd906941fc0e006702780a004e010003b641a508003c41dc0d00586b10d9069410007f02f014009e02000f803b5897403641a504f02000c205e028008001da501fe9d07702f814a09f04701840a201e008e5f2d305801dc0de0528238100079030816c0a80500105a62aa05e02981480a0044018008003e81e40b805802801340920290100046d3155022005002080b40400110076941e20e4066827c123fc0f007002400fdd08d625540a703900fe06402a014009e01f0076941c00b602080d8043a507202f815e09f0480107661a508003fc1c20be05882a013e040b4c1a508803940a0030010004401da5080030417c0b305802b813fa508002f81660af04f81f80830007f83c41c80bb051027f4a17e07202000fe07d03701780a203ed281a80cc05a02b01534a0ce06602440fe061028013805e020d285f819c0c105f82b810007f03701900bc00fd2838019c0cc0640300160091037014009c02f01069c2d3034419c09104001fc0dc06102780f804000ed3a5a606702000fe06102800f805e020e066222aa069425c0e4037019007c030017803b58188834a0f104f80bc01f88834a0c105f027c0fc06101780834a0ff078839015c09f04081f40c3bb8c441a507f03f019c09f04882040dc06101d80dc04000ed284b81c80ba03700f807603701800bc01da5078839017c0af04fe942020f107703901be0cf056028412208ef107703901c20cf052823ba086941f00f107203841a00c105682040ffd041fc0f504081d40e4041d8a1a507f039015c07e0370178082028010007c01da508003d41820be05802474a10007a83c41d60e806803077783f81ea0e004081d40e597cb501100788344060029010004401dd041ea08103f81d40c3c0cc441a509703f81c803e01780b402200eba21a5072f40376869425c0c105f81b809e030017803ba01b14aa81a5078030410006e02f014009e030017803b4a10107f03c419c0c104f82440fc06e030817801da50a703f81e20ce04f82440fc06e0076941fc0f106882b812207e01f00a804c00ec441a502800f805e02a013008002200ed283c419e0ae056024405da507282b805da5078833c15c0a004880bba11ac4aa814e03701900a8050027807c01dd08d6217e0a7039010007f03201780a805002780fad306941c80cc06402000c806102f014009e03e017808003e00e8003c41dc0e406682c014a09103865e0d284001c80c10580280074036e0066028810c08402e815804400a003622057028805d88815c0a2017008b8103801ae0cc05101774e033014404c,0x1d281caa1c531bc61b391b231aa319ef18fa1887183d18011767171d16c6164815d51571150d14b6143813ee137012d81233118c110c107210190fa60f350e740de90d9f0d140cbe0c310bd80b310ada0a760a1d099d095108c4089f0812075e06b9063b05b0053004d904a9045203c5031e025001df016c00ef00bd007e00320000) else (0x1ac4cbe1b20d284441fc0f106782000dc020008803b8196983641a50a003f810002f0168080023888b4c1b20d283c419e0c004001fc0dc02f0140080023b20d283f80de02f008f412d305001ea0c004001d407c0300148083641a507f03040239c06e02f013c09a04901b80bc02c00e004001f7715503641a50a703c41c00d103701800bc04f0076c834a0fe078830414006f03000bf1186c834a17e07f030417e09f03f81b80c3a507f033815c0500270080023b20d283f81e20e106803341920c1d620fe07001c80be054e065540d9069425c0fe01800bc05a00ee006702b812005101770331106941fc0ae0280080023bb83641a507f03380a0030014008002200ee060fe072033815c0720378193641a507f01f8023698aa812c036012408203001780b4022009d601a5078839013e0610288047c41c80d0067829413fd00e2e55409701b807c03001780a401db20d283f81e0011d906942e00fe07802000fc05001800b7c01c80ae04001b8053b20d283f8120010d625d10d906942fc08003f81f00dc05eafe1a50a0030010007d01800a4041b20d283f81f80f107083401820b60586b131197443641a50bf02000fe06e02f007f641a508003f41c80e106803041720b6058028814008403801834a12e04801b806002f008003b4e069429c0cc06401b80bc054027803b4a11e057027812005e02a00bb4a14e067033019006e02f01580a8050027803b641a504881fc0dc06c033013c09a04a01680ab4e069429c0f106803101600a904881fc0dc054027813409400ed3a1b20d285381e20c104881fc0dc066027813409402dd620f503f81f00ee07502d4b80e206e01f00bc05a02a0076c834a0afbc02000f20760340084033c5c1fc0f007203380e406fe8217c07f03d410007803a81c80d805c01e00ef641a507003301900a804001fc0bc0500278104051a503e01d40c205902480736283f81c00ce039017f62838019c07f02fe941fc0e006001f804397c3641a5070033019008003f81780a004f01065f0b003801980c804001780a0020d621a508f02e80bc054010007c01dac434a11e05b01780a802000f803b4a11002a014009a049018008002200ed3a0f1072029413e08e0308144023a50a003001740b604001d4060020ba21b20d285c01e008003701400610107a83a01c80e006f832418c0be050027c11c088ba01a5078039017c0af04881877786c834a0fe07002000bc050027808003e00e,0x1be11b3a1aad19f919af192218e5184e17a7173616a9164515d41588150814bf145913cc13661329129c123611ed116d113010b21069102c0fac0f390ebb0e2e0d620cfe0c7e0c1a0b820aea0a1c0968090f08ab0888083107d8073e0699064205f605b7056d04d3046003ed037a02fc0289021801a50100009a0000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1277 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<4243 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank) i else 0x200000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004002000000000000000000000000000000000000200004002000000008000000000000000000100004000000000000000000100024000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<4244 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<4244 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<4244 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<4244 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<4244 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<4244 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<4244 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<4244 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<4244 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<4244 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<4244 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<4244 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<4244 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<4244 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<4244 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<4244 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<4244 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<4244 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<4244 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 61, refAt (1216+i.val)<4244 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1277) : refAt i<4244 ∧ rawSeed i=rootMask (refAt i) := by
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
theorem seedOk (f : Nat → Bool) (h : ∀ j<4244, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1277) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<4244, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1277
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1b181e8806c60d2601b18213806c60ffa01b183bc806c613c201b18223806c60cb6087a80d7c12c4035f007700d7c0aec035f030700d7c100c035f030500d7c0e7c035f097700d7c10cc035f042700d7c13cc035f088b00d7c13a4035f04d100d7c1454035f045b03604018600b2006184f98018613de006182588018600ee006184ea80186057600618182801860996006181de8018611fa006182138018608660061826b8018609ee0061828080186074a00618269801860a120061828c80186099200618183801860806006181e880186073e006184bb801860d260061818180186126e006184758018608da006181bc801860912006181bb801860a060061827d8018609e6006184458018609d200618268801860a2a0061822d801860d4a006184e6801860dbe00618035801860efa0061837f8018610f600618172822da00b309f3002cc27bc00b304b1002cc01dc00b309d5002cc0aec00b30305002cc132c00b303bd002cc23f400b30427002cc10cc00b304d7002cc13dc00b30501002cc0e9400b304d3002cc142400b30519002cc132400b30307002cc100c00b303d1002cc0e7c00b30977002cc1a4c00b300590030c0c0c00c309370030c23ac00c301af0030c06c400c3046d0030c189c00c303790030c053c00c304890030c16e400c303770030c140c00c304fb0030c13cc00c3088b0030c13a400c304d10030c145400c3045b0030c1a9400c306990030c01b400c3006b0030c1df400c306ff0030c21ec00c302e5045b4016613e6005984f78016609620059803b8016613aa005984e5801660576005982138016608660059826b8016609ee00598280801660996005981d28016609a6005982848016609920059847e80166060a005981cf80166060e005982018016611ea005981e88016600b2006183f08018600c206b3835981c7e0e76071f83aa81c7e06ee071f826f81c7e0a06071f807581c7e09f6071f836481c7e10fe071f81bc81c7e09ca071f838f82376095608dd845b821ea10ff0307043fc100c10ff0305043fc0e7c10ff0427043fc10cc10ff04f3043fc13a410ff0515043fc23f410ff0977043fc24a410ff00ab04fb41d560e760755835981d561396075584ea81d5613de075584f981d5600b20755803081d56060a075581cf81d56060e0755820181d56084e0755847a81d560576075583f081d5609620755803b81d5611fa075584bb81d5608660755824481d5606f2075583aa821fe0a06087f827d821fe09e6087f8364821fe1252087f8274821fe00d6087f8055821fe0a2a06da83aac12240eab037903aac01840eab030503aac0e7c0eab030703aac100c0eab042703aac23d40eab02bb03aac1f840eab04b103aac01dc0eab04cb03aac0ef40eab03a503aac269c0eab04c903aac23f40eab03d103aac25dc0eab04dd03aac1ff40eab00eb03aac138c0eab04ab03aac22dc0eab087b03aac1ccc0eab070b03aac230c0eab061703aac18940eab005703aac1b3c0eab051503aac237c0eab019703aac25640eab08d3046841cee0d66073b84e581cee13aa073b84f781cee13e6073b802c81cee00c2073b818281cee073e073b818381cee0806073b821381cee11ea073b815d81cee0fc2073b825881cee00ee073b826581cee074a073b84d381cee0992073b847e81cee07a2073b84bb81cee13b2073b84f281cee06f2073b84ed81cee09f6073b828181cee06ee073b83fe81cee0e76075584bd81d5609c60755843d81d56095608b68359c272c0d6709d50359c27bc0d6709f30359c01640d6700610359c0c140d67039f0359c0c1c0d6704030359c109c0d6708f50359c0aec0d6707e10359c12c40d6700770359c132c0d6703a50359c269c0d6709770359c1a4c0d6702e50359c27640d6709e50359c0de40d6709db0359c13ec0d6705030359c0ddc0d6707fd0359c1cec0d6704e30359c08fc0d6702450359c14140d6704db0359c19d40d6700d104c64018609620061803b80186057600618182801860996006181de80186074a006182648018611fa006181cf80186060e006182018018610ae00618277801860a2e00618349801860a4e006181e88018612ee0061821980186084e006183528018611660061835e80186006a00618018801860a2a0061817280186111e006183678018609f6006182818018606ee0061826e801860ffa0864802cc27bc00b304b1002cc272c00b302bb002cc132400b300590030c22cc00c3023703554016613960059847e80166060e0059820180166088e005984f98016613de005982588016600ee005984ea801660576005984d38016609960059826480166060a005981cf8016610ae00598277801660a2e005984bb801660866005982138016610fe0059828a8016609d2005983678016609e6005981678016609f6005982818016606ee005982448016606f2005982368016600c2005982688016611ba0059808c8016603420059802c81ace057206b3840e81ace113206b3849d81ace05ca06b383aa8138a00b300ab002cc029400b304cb002cc0e9400b308fd002cc25dc00b30307002cc0c1400b306b3002cc185c00b3087b002cc016413bf09cf04efc0b940bcd006182818018606ee006182448018606f2006184f98018613de006182588018600ee006184ea8018613960061826580186074a0061847e8018612ee0061818380186060a0061822d8018613f2006184ef80186015600618399801860c4a0061843d8018600c209f584e7827d605ca05e6843fc27cc10ff09ef043fc12c410ff0077043fc275410ff09cb043fc25dc10ff04e7043fc134410ff045b043fc27d410ff04fb043fc27e410ff09fb043fc17fc10ff05e7043fc21fc0cc109fb827d827ee0a0609fb81bb827ee091209fb81bc827ee08da09fb8182827ee099609fb81de827ee074a09fb8264827ee11fa09fb84bb827ee060e09fb8172827ee139e09fb843d827ee0ef209fb846f827ee032e09fb8469827ee12b206a684fcc140c13f3037704fcc27e41395) (ReplayFast.packedGroup 4 0xc613de00318258800c613960031815d800c6060a00318265800c6077a003181d2800c609920031847e800c6073e00318183800c608060031842b800c609de0031828b800c60d2600318293800c612ee00318219800c600ee003184f9800c600b200318030800c6116600318355800c60d7a0031801a800c6006201af811f806be048a01af811b806be08b601af8447806be09f601af8281806be0a0a01af826d806be06ee01af80d8806be09ba01af833a806be091201af806a806be0d7603788030c0184035f005900d7c27cc035f09ef00d7c12c4035f007700d7c2754035f09cb00d7c0aec035f09a700d7c23f4035f030500d7c0e7c035f030700d7c100c035f042700d7c23d4035f097700d7c06bc0cb704fb032dc140c0cb70377032dc12240cb70379032dc11b40cb701b1032dc1a640cb702b9032dc20740cb707e1032dc116c0cb70447032dc22640cb704d1032dc24ec0cb702e5032dc196c0d670873027141a660912069981bc81a6608da0699818281a660996069981de81a66074a0699826481a6611fa0699834981a660a4e0699818381a660806069981e881a66073e069984bb81a660d820699828a81a66117e0699826881a660cb6069980d081a6610e209c2832dc12c40cb704cb032dc13240cb70977032dc18bc0cb709c1032dc02240d4d01b181bb806c613aa01b184e5806c6099601b181d2806c611fa01b18183806c60806))
def a0 : List (Nat × Nat) := [(24,0x1b20d283f805e011), (216,0xd3a1b20d283f80be011), (1277,0x31196983641a5078833c10007f037014404000e)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5030065c0ddc019704890065c0ce4019700310065c2714019704cb0065c0e94019704c90065c23f4019706930065c1fcc019701b10065c05bc019700cb007cc0cbc01f308c5007cc0b9401f3024b007cc092401f30243007cc24bc132900cb81838032e11fa00cb82658032e074a00cb80188032e138a00cb84d38032e067200cb82018032e120e00cb827d8032e0a0600cb83f98032e036200cb80b78032e057200cb82138032e07a200cb831e8032e08ea00cb81bb8032e091200cb81bc8032e060a00cb81cf8032e086600cb827a8032e09d200cb828a8032e077a00cb82648032e0d2600cb82938032e122a00cb848c8032e047600cb84498032e088e00cb844c8032e08aa00cb822f8032e059e00cb82258032e11ce00cb81998032e125e00cb82588032e0ee200cb84708032e050200cb81798032e04c200cb819a8032e08ba00cb80448032e053a00cb814d8032e11c600cb812b8032e089e00cb82908032e02a200cb807c8032e0fb200cb806580806039a02018115816aa019703070065c0f44019704270065c1fcc019709150065c1154019703330065c2464019704030065c0c140197039f0065c10cc019704f50065c13a4019705150065c0cb4019706810065c032c040303f30100c17c4040301010287403e6091200f981bc803e60d2600f98293803e6060e00f98201803e607a200f984bb803e6084e00f980b9803e6034e00f98318803e60bee00f9807c808060202020183ab808060a1e020181f981a020363040300d8c0f44036302ed00d8c224c0ff9016f83f9805be060e016f8201805be134e016f8483805be09f6016f8281805be06ee016f8244805be0672016f8018805be138a016f8265805be0992016f8349805be0362016f8497805be02de0201817280806049202018121808060476020184ca80cba02df069300b7c132c02df04c900b7c0c1c02df040300b7c269c02df090700b7c13ec02df050300b7c0ddc02df048900b7c06c402df092f00b7c0ccc02df08fd00b7c109c02df003100b7c271402df03d100b7c1fcc02df063d00b7c11d402df037900b7c0c1402df039f00b7c10cc02df04f500b7c13a402df051500b7c0ce402df03bd00b7c0e9402df052700b7c25dc02df08c700b7c21ec02df097900b7c237c02df016f0100c029c040301970100c0804045f07af0117c2454045f09190117c1214045f08930117c111c045f09fb0117c0b3c045f044b0117c239c045f07710117c1c34045f08e10117c010c045f00470117c0a04045f06230117c0984045f02d90117c0cd4045f045d0117c238c045f02570117c1484045f03c30117c18c4045f05f70117c03e4045f01010117c1d5c045f050f0117c0fcc0d0102018183808060806020184d380806120e0201827d808060a06020181bb808060912020181bc80806067202018182808060996020181de8080611fa0201834980806065e020184eb80182036308fd00d8c109c0363003100d8c27140363030700d8c0f44036307f300d8c18f40363047500d8c100c036309a700d8c241c036304fb00d8c140c0363037700d8c12240363037900d8c11b40363030500d8c0e7c0363043300d8c13d4036304e900d8c14540363047f00d8c13440363033900d8c132c036303bd00d8c0e94036304c900d8c1a4c0363052700d8c25dc036304ab00d8c11540363024b00d8c1b940363089700d8c231c0363032f00d8c275c0363087b00d8c237c036300d300d8c065c0363096900d8c01840363093700d8c12c4036301af00d8c0c040363018700d8c1174036309bf00d8c18140363020100d8c0b4c036305d100d8c0bec036308af00d8c18dc036304bf0452406be099201af847e806be084e01af8018806be138a01af8183806be07a201af831e806be095601af8349806be080601af84d3806be120e01af827d806be0a0601af81bb806be091201af81bc806be08da01af8265806be126e01af8258806be126601af8182806be077a01af822a806be0dca01af84eb806be049601af8463806be12fa01af8177806be08ea01af819c806be12ee01af819b806be0d4e01af8356806be02ca01af849c806be0c0a01af82d3806be05fe01af8435806be0b0601af8105806be054201af8151806be042601af82c3806be04fe01af8230806be04b201af80f481a0a00c3087b0030c13ec00c305030030c0ddc00c304890030c0de400c303050030c132c00c303bd0030c132400c308fd0030c25dc00c306b10030c17e400c309590030c1d6c135500318265800c6074a003184d3800c609920031847e800c6060e00318201800c607a200318182800c6073e003184bb800c6086600318213800c60576003184e5800c613aa003184f7800c609620031801880186120e0061827a8018608fe0061827d8018609d200618268801860a060061828a8018606ee006180d8801860d4a006182448018606f2006182368018611720061801a801860ee20061803c801860d460061808c80186014e0061805280186136a0061802c8018612de0061817280186139e006184ee80186095608b6802cc140c00b309a7002cc23f400b30305002cc0e7c00b30307002cc100c00b30427002cc23d400b302b9002cc1f0400b304dd002cc226400b3022f002cc08dc00b30233002cc0b9413250035815d800d6096200358183800d6080600358182800d6073e00358213800d6134e00358219800d609ea00358274800d60a2a00358352800d6120e0035827d800d60a0600358265800d6074a0035847e800d611ea003584bb800d605960035803d800d60e1a0035808c800d6014e00358052800d6136a0035801a801660572005983e08016609ba0059844c80166045e0059811b801660466005981728264a006b0307001ac100c006b0305001ac0e7c006b0427001ac269c006b0433001ac13d4006b04e9001ac1454006b0907001ac13ec006b02bb001ac1324006b08fd001ac215c006b04ef001ac145c006b03d1001ac24b4006b06f3001ac273c006b09dd001ac12ac116d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x16f819c805be0992016f8172805be0496016f8124805be0486016f8199805be125e016f8195805be065a016f8376805be0932016f8258805be10f6016f8431805be1266016f84f3805be034e016f80b7808060be60201807c80806021202018082826aa02df030700b7c100c02df09a700b7c241c02df04fb00b7c140c02df037700b7c0c1402df039f00b7c109c02df043300b7c13d402df04e900b7c145402df04cb00b7c0e9402df04c900b7c0e5402df011100b7c03dc02df07f900b7c123402df071300b7c138402df039700b7c02f410a500f980d3803e60be600f9847f803e6021600f98173803e6015a00f98246803e6071a05388065c0c1c019704030065c269c019709070065c13ec0197) (ReplayFast.packedGroup 2 0x5be0d26016f847e805be134e016f8182805be0996016f81de805be060e016f8201805be120e016f827d805be0a06016f81bb805be0912016f81bc805be0062016f84e2805be0196016f8163805be122a016f84eb805be065e016f8213805be07a2016f831e805be073e016f8219805be09ea016f8274805be0a2a))))
def a1 : List (Nat × Nat) := [(24,0xd906941fc011), (26,0x1b20d283c418008002f00b8052011), (44,0x197c3641a50b003c413e090040017804000f), (48,0x188c3641a50bf027810007f03701780a204f), (101,0x1b20d283f805c020), (124,0xd625a60bf838010007603081780b00500278134092021), (183,0x6c834a0fe07883440bc02e), (215,0x3641a50bf03f81e20e104081f00bc02e), (216,0x34e83c41c80a504881fc0be054)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x715002ec216400bb0771002ec0c4c00bb005d00d6c1374035b01af00d6c1fdc035b033300d6c2084035b074b00d6c1bb4035b04b100d6c1ebc035b076f00d6c085c035b023500d6c08c4035b01ad00e2c06a4038b032900e2c0cac038b032d00e2c1294038b012700e2c04c4038b07690353406be060e01af8201806be07a201af811c806be11b6089a802ec23f400bb0031002ec271400bb016f002ec269c00bb0339002ec0c1c00bb0403002ec241c00bb04fb002ec140c00bb0377002ec122400bb0379002ec11b400bb04c9002ec132c00bb0701002ec1c5400bb0305002ec0ef400bb0759002ec216400bb00cb002ec0e7c00bb0427002ec10cc00bb04f5002ec13a400bb0515002ec0e9400bb0693002ec149c00bb0977002ec0174035f04b100d7c1c44035f06ed00d7c1a34035f033300d7c06bc038b080f03ea406be01c601af8073806be065a01af845480caa00bb02e3002ec269c00bb08fd002ec00c400bb09c5002ec05bc00bb0339002ec0c1c00bb0403002ec241c00bb04fb002ec140c00bb0377002ec122400bb0379002ec11b400bb04c9002ec132c00bb0701002ec1c5400bb0305002ec0ef400bb0759002ec216400bb0771002ec032c00bb02c7002ec0e9400bb0693002ec149c00bb03d1002ec25dc00bb0427002ec06bc00bb0493002ec1b1400bb080f002ec1f5400bb04a5002ec0174038b005500e2c017c038b01c50106c0694041b069b0106c17e4041b01670106c0efc041b07410106c05dc0ca101c5838080716060e01c5820180716120e01c5827d807160a0601c581bb80716091201c581bc8071608da01c5838a80716060a01c581de807160eb201c5842c807160ee201c58349807160a4e01c584bb80716074a01c5817180716084e01c58249807160d8a01c5840780716094a01c581798071610c201c58189807160dc601c583fb80716112201c581e88071608f601c5819980716088601c5823f8071609a201c5840a80716039e01c582d880716065a01c580e28083610be020d82da808360652020d810b808360df6020d839480836130a020d83208083605b6020d8203808360c8a020d8425808361052020d82668083607c2058480e7c0c1c039f040300e7c2164039f031300e7c109c039f06e300e7c1fdc039f089100e7c0b8c039f070100e7c241c039f04fb00e7c140c039f06c500e7c1dc4039f02cf00e7c0ddc039f048900e7c0de4039f046d00e7c11fc039f04d100e7c1a4c039f052700e7c0f44039f023d00e7c073c041b032b0106c175c041b01270106c0484041b04cf0106c1a1c041b07410106c1944041b04310106c0ab4041b01770106c0b7c041b074f0106c0bac0c3d01af847e806be006201af84e2806be0dc601af8171806be134e01af80b7806be067201af8183806be080601af8483806be09f601af8281806be06ee01af8244806be06f201af8236806be099201af8265806be0e0201af838a806be060a01af81de806be0eb201af842c806be0ee201af8167806be062601af8065806be058e01af823f806be09a201af8213806be086601af827a806be09d201af81d2806be0d2601af8293806be07a201af8499806be035e020d843d808361122020d83b780836042e020d817280836035a020d80d480836034a020d8194808360faa020d82528083610ce020d802e8083600aa020d802f808360f06020d81998083610be020d819680836047a020d80e7808360656020d82eb80836024e020d8267808360d0e020d84d0808360862020d83568083605d6020d816f81d3a035f08fd00d7c1b8c035f09a700d7c0c1c035f040300d7c241c035f04fb00d7c140c035f037700d7c1224035f037900d7c11b4035f04c900d7c132c035f070100d7c1c54035f030500d7c0ef4035f075900d7c2164035f031300d7c11fc035f04d100d7c0e94035f069300d7c149c035f02c500d7c11c4035f020100d7c1fdc035f01a500d7c1dcc035f096900d7c038c035f00e703c6405be0196016f8163805be060e016f8201805be134e016f8483805be09f6016f8281805be06ee016f8182805be073e016f8213805be0866016f827a805be09d2016f828a805be08fe016f8268805be0672016f8018805be138a016f8265805be077a016f81d2805be0992016f847e805be0d26016f8293805be07a2016f823a805be0c7a016f848a805be065e016f80b7806be118e01af8462806be10f601af8346806be093201af8258806be066601af8431806be126601af80d780836034a020d84b4808360456020d8169808360b0e020d84df80836041a022f84dd8160a045704c90115c23f4045704270115c269c045704330115c13d4045704e90115c032c045700310115c2714045708c70115c1a34045704b10115c218c045703070115c100c045703050115c0e7c045705150115c21ec045704990115c0ccc045702c70115c225c045709150115c0cbc045703d10115c18f4045704750115c241c045704fb0115c0c9c045705d10115c22bc045709e30115c12fc114901af8183806be080601af81e8806be084e01af847e806be099201af84d3806be086601af827a806be09d201af8065806be006201af84e2806be02de01af8463806be0d1a01af8258806be10c601af823a806be10de01af831e806be126601af8182806be073e01af828a806be10f601af824c806be066601af8349806be099601af81de806be120e01af827d806be0a0601af81bb806be091201af81bc806be058e01af848a806be13ae01af8197806be067201af84bb806be040201af80d7808ae0602022b80c3808ae08ba022b84df808ae0c0a022b8169808ae0ba2022b80fe808ae05f6022b8436808ae0c6e022b82d3808ae097e022b812e808ae114a022b8498808ae0b3a027e8100c13ec040305030100c0ddc040304890100c0de40403046d0100c0c14040304cb0100c0ef4040303a50100c1324040308fd0100c25dc040308d30100c1a6c040305f90100c1a9c0403075b0100c05ec040307450100c057c1169) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x8fd00b7c0c1402df04cb00b7c0ef402df042700b7c10cc02df04d700b7c13dc02df050100b7c0e9402df04d300b7c142402df051900b7c032c02df09a300b7c1c0402df030700b7c100c02df03d100b7c00c402df09c500b7c192402df005d00b7c269c02df04c900b7c0ddc02df04dd00b7c122402df048700b7c0de402df046d00b7c14ac02df051b00b7c1ff402df071500b7c271c02df080500b7c124402df04b100b7c13ec02df071100b7c05bc035b00e300d6c039c035b050500d6c22a409b5016f8183805be084e016f8201805be0b4e016f8167805be12ee016f83fa81f72019703070065c23f4019704270065c100c019705a70065c0f44019700310065c2714019706490065c11ec019704550065c269c0197066b0065c191c019702f90411401760062005d84e280176060a005d826580176077a005d81d280176134e005d847e80176060e005d8201801760d26005d821980176084e005d84838017609ea005d819c8017609f6005d8274801760a06005d81bb801760196005d802e805be0ffa016f83bc805be13c2016f80d8805be10f6016f80d7805be0eb2016f841181d2a00bb00cb002ec0c1c00bb0403002ec269c00bb0907002ec13ec00bb0503002ec0ddc00bb0489002ec0de400bb046d002ec0c1400bb039f002ec109c00bb0433002ec13d400bb04e9002ec145400bb0339002ec00c400bb09c5002ec132c00bb03bd002ec132400bb08fd002ec05bc00bb0701002ec1d6400bb) (ReplayFast.packedGroup 0 0xb7c1a4c02df))))
def a2 : List (Nat × Nat) := [(46,0xd906941fc02e), (101,0x6c834a0fe070833c15009f), (183,0x69d2aa06c834a0fe078038415009f), (215,0x2e806941c80e106782a4122021), (231,0xd285f029c10107803901c00cd06082b812208003f81b80d806902f013c07802e), (256,0xc461b20d285f82000c1058028010007f037017809e01f)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x51b011bc14ac0dd5022f847e808be0062022f84e2808be02de022f8065808be0896022f8165808be060a022f8265808be077a022f8213808be0866022f826b808be09ee022f8280808be074a022f8269808be0a12022f828c808be00ba022f8349808be0e02022f834f808be060e022f8201808be07a2022f8324808be134e022f8264808be12ee022f81bb808be09ba022f8244808be090e022f81bc808be08da022f8295808be0a36022f83fe808be0e2a022f8117808de035a02378168808de0e3a02378388808de0f0a04b08117c0c74045f007301174051e11fa014780188051e138a014781838051e0806014781828051e073e0147828a8051e09ce014782688051e02de014780658051e035e014782258051e0596014782658051e077a014782138051e08660147826b8051e09ee014782808051e074a014782698051e0a120147828c8051e00ba014783498051e0e020147834f8051e07a2014783248051e08f60147822a8051e12ee014782578051e0e6a014782538051e0f62014781688051e0386014780f78051e041a0147825e8051e028e023781bb808de09ba02378244808de090e023781bc808de08da02378295808de0a36023783fe808de035a02378117808de0b5e02378126808f2045f06930117c149c045f03070117c0f44045f09770117c109c045f031d0117c0d54045f00e30432406b6091201ad81bc806b60e0201ad8073806b60f12088480a3c23f4028f030700a3c100c028f030500a3c0e7c028f051500a3c139c028f04d100a3c00c4028f09c500a3c05bc028f00cb00a3c0834028f04bd00a3c0f44028f042700a3c1154028f047b00a3c129c028f02b700a3c12bc028f01ef00a3c070c028f02d100a3c1924028f07b100a3c06bc028f02cb00a3c132c028f03bd00a3c10cc028f04d700a3c13dc028f050100a3c0e94028f04d300a3c1424028f051900a3c0174028f069300a3c1c04028f069f00a3c269c028f04c900a3c25dc028f050300a3c13ec028f06c900a3c06b4028f090100a3c04c4028f01c500a3c137c028f01470117c213c045f022b0117c141c045f00ed0117c04e4045f014b0117c06a4045f02330117c17e4045f03b90117c0ecc0bd5022b8126816ba028f042700a3c10cc028f04d700a3c13dc028f050100a3c23f4028f003100a3c2714028f030700a3c100c028f030500a3c0e7c028f051500a3c139c028f04d100a3c05bc028f00cb00a3c06bc028f04c900a3c269c028f04cb00a3c0e94028f03bd00a3c0174028f04d300a3c1424028f051900a3c1a4c028f070100a3c1a7c028f02cb00a3c0f44028f064900a3c1ec4028f04af00a3c0b44028f050300a3c13ec028f06c900a3c06b4028f020d00a3c2404028f013100a3c0714028f04df00a3c1224028f037900a3c12f4028f01ef00a3c070c028f045500a3c11ec028f04a700a3c1cd4028f023d00a3c051c045705070115c03b40ed5014780188051e138a014781838051e0806014781828051e073e0147828a8051e09ce014782688051e11fa014780b78051e0196014781e88051e084e0147822a8051e08f6014782538051e0896014781068051e056e014782328051e09920147845b8051e0e6a014782578051e0386014780f78051e097a0147811e8051e0456014782d08051e07c2014782658051e074a014782198051e09ae0147827b8051e0a02014780d78051e134e014781de8051e00ba014782698051e0a120147828c8051e0d26014783808051e0d3e014781658051e0c92014783d88051e05a2014782818051e09f6014783648051e035a014784808051e0262014780e28051e09be014782708051e108a014782448051e06f20147811b8051e0962014782b18051e12ee014780a18051e028e022f80d4808be045e023f82fd808fe02be023f84d5808fe11ae07aa811ec1194047b0307011ec0f44047b0427011ec1e2c047b05b7011ec1184047b03fd011ec1724047b03d9032c408de053205a28119c0ec4046703b502f5408be0352022f80a0808be0912022f81bc808be056e022f8349808be0a4e022f84bb808be09c2022f81d5808be0c16022f817f808be0456022f8288808be0b42022f81cd808be07c6022f81f0808be0c26022f82e5808be009a05248115c0fac045704010115c16440457025302b8407160a0601c5827d807160e0201c5821380716086601c5826b8071609ee01c582808071609a601c584bb80716090e01c580e2808ae0272022b80a1808ae029a022b80d4808ae0e12022b8400808ae06f206d88106c0c1c041b00310106c2714041b04030106c0f44041b04270106c12bc041b01eb0106c070c041b04550106c11ec041b04a70106c23f4041b07350106c1324041b08b70106c05bc041b04650106c1e4c041b01c90106c072c041b04bf0106c10b4041b04610106c074c041b05930106c1724041b04950106c11cc041b024f0106c1604041b084d0106c0a640b7501c5821380716086601c5826b8071609ee01c5818380716080601c580718071601ce01c58480807161152050680d6c00c4035b09c500d6c0c1c035b040300d6c23f4035b016f00d6c032c035b03d100d6c109c035b04af00d6c0b44035b064900d6c1ec4035b070100d6c0174035b030500d6c132c035b03bd00d6c10cc035b04d700d6c13dc035b050100d6c0e94035b04d300d6c1424035b051900d6c1324035b097700d6c1a4c035b051b00d6c0da4035b052b00d6c121c035b06eb00d6c050c035b09c900d6c038c035b00e700d6c0d84035b08a901ad405be049608c68065c032c02df030700b7c23f402df042700b7c100c02df05a700b7c0b3c02df03d100b7c00c402df09c500b7c192402df005d00b7c0c1402df04cb00b7c0ef402df043300b7c135c02df04f700b7c140402df03a500b7c134c02df050900b7c146402df09a700b7c132402df069300b7c1c0402df09a300b7c05bc035b050300d6c13ec035b072700d6c1b24035b085900d6c1a84035b07b100d6c12c4035b07a100d6c1e9406d1) (ReplayFast.packedGroup 3 0x6f80e2801be0606006f8350801be0962006f8371801be0432006f810b801be0efe006f81a3801be06a6006f828d801be1036006f8295801be00de012b80a1804ae0276012b8095808de02420237828e808de0d6a02378102808de0d220237816c8160a038b005d00e2c121c038b08fd00e2c00c4038b09c500e2c05bc038b070100e2c0c1c038b040300e2c0904038b090100e2c032c038b02cb00e2c140c038b04fb00e2c1b24038b013100e2c269c038b072700e2c0b94038b030500e2c132c038b03bd00e2c109c038b043300e2c135c038b04f700e2c1404038b03a500e2c134c038b050900e2c1464038b069300e2c1a7c038b02ef00e2c1324038b097700e2c1dec038b01c5011bc050c046f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x6f8165801be0a06006f827d801be0d92006f8098801be00ba006f84d3801be0e4e006f8213801be0866006f826b801be09ee006f8283801be05ca006f8182801be0996006f81de801be0a02006f81d2801be09a6006f8284801be0a32006f8349801be0d3e006f81e8801be0c92006f822a801be0a1a006f8294801be0992006f84bb801be090e) (ReplayFast.packedGroup 1 0x6f847e801be0062006f84e2801be02de006f8380801be060e006f8201801be0482006f8123801be045e006f8480801be0196))))
def a3 : List (Nat × Nat) := [(55,0x5540d906941fc0e1068833813e04f), (101,0x2aa06c834a0fe078038415009f), (163,0x2e806c834a0fe070834013e021), (183,0x34a0f1072038413e091), (214,0xd6255407802000fe06e02f015009e04901f00c005000e), (262,0xd906941fc0e1068033415209f), (277,0x3a01c20d70680324188088), (279,0xd3a5540d906941fc0e1067033019009f), (281,0x5300d805f02d814009a00c), (286,0xd283f81e00e807083581a00c906203001520a004f823811a088)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6a70071c060c01c7015504854032e059600cb83498032e11fa00cb81828032e099600cb81de8032e084e00cb82198032e09ae00cb827b8032e0a0200cb81d28032e09a600cb82848032e0a3200cb80188032e138a00cb838c8032e134600cb83808032e099200cb83718032e092600cb84998032e00d200cb843d8032e0e0a00cb802e8032e094600cb84d38032e019600e381068038e08da00e381bc8038e091200e381bb8038e0a0600e3827d8038e0e4e00e384928038e01aa00e380a18038e01c600e783af8039e0eba013a8071c0b9401c700e30073c039c028d020d8295808360e2a051a8065c112c019702cb0065c1a4c019708fd0065c0c14019704cb0065c0ef4019704270065c10cc019704d70065c13dc019705010065c0e94019704d30065c1424019705190065c00c4019709c50065c1c64019709a30065c1c04019700690065c21ec019707050065c1324019704930065c1b8c0197005d0065c128c019703070065c0f44019704550065c269c019705270065c100c019700cb0106c1c74041b00730106c13ec041b03250106c140c041b02010106c0ddc041b01a50106c244c041b07730106c038c041b00e70106c0c7c041b08a7018e4032e089600cb81658032e0d2600cb847e8032e060a00cb82658032e077a00cb82138032e086600cb826b8032e09ee00cb82808032e074a00cb82698032e0a1200cb828c8032e006200cb84e28032e0e3200cb84d18032e0e0200cb80348032e10f600cb83828032e099200cb82498032e0dc600cb802e8032e094600cb81838032e07a200cb822a8032e080600cb84bb8032e0196020d8192808360d92020d827d808360402020d828180836034a020d81bb808360ee6020d836580836035a020d807180836063a020d845380c7a019706930065c23f4019703050065c132c019703bd0065c109c019704330065c135c019704f70065c1404019703a50065c134c019705090065c1464019700310065c2714019707190065c268c019707010065c01a40197087b0065c1c140197005d0065c128c019709770065c032c041b00e30106c04c4041b09230106c04e4041b052b0106c20440a3500cb83498032e11fa00cb81828032e099600cb81de8032e084e00cb82198032e09ae00cb827b8032e0a0200cb81d28032e09a600cb82848032e0a3200cb80188032e138a00cb838c8032e134600cb83808032e00d200cb843d8032e0e0a00cb82648032e092600cb83718032e00ba00cb82518032e05de00cb82938032e060e00cb81e88032e12ee00cb8065808361246020d8295808360a36020d84088083610ca020d83bd808360272020d809b8083606ee020d809780836028e020d809381a9a019706930065c23f4019703050065c132c019703bd0065c109c019704330065c135c019704f70065c1404019703a50065c134c019705090065c1464019700310065c2714019707190065c268c019707010065c01a40197087b0065c1c14019704c90065c124c019706e30065c0174019704a30065c0b94019700e70065c051c019703770065c1224019700cb0106c0de4041b051b0106c14ac08d9014781658051e060e014782018051e0f1e09008065c1c04019703050065c0ef4019703a50065c1a4c019705270065c0c1c019703d10065c25dc019704270065c1224019703790065c11b4019708790065c050c0197019b0065c1a6c019709590065c1a9c019701670065c205c027900698018801a6138a0069847e801a602de00698065801a600d207f28065c0c14019704cb0065c0ef4019708fd0065c109c019704330065c135c019704f70065c1404019703a50065c134c019705090065c14640197005d0065c1a4c019700310065c27140197016f0065c1c040197069f0065c269c019704c90065c215c019704e90065c13cc019704fb0065c140c019703770065c1224019703790065c11b40197052b0065c146c019707150065c271c019706cf0065c13c4019700730065c01bc019704dd0065c032c028f02e500a3c038c028f020d02824032e084e00cb82198032e09d200cb82798032e09f600cb82818032e06ee00cb82448032e06f200cb82368032e0e0200cb82648032e099600cb838a8032e060a00cb81de8032e074a00cb847e8032e0d2600cb82938032e12ee00cb84128261a00df0239046d401a6060a00698265801a6077a0069847e801a6084e00698219801a609ae0069827b801a60a02006981d2801a609a600698284801a60a320069802e801a60d2600698018801a6138a006980b7801a60e020069834f801a608ca00698183801a60806006981e8801a60c920069823d801a6058a0069822a801a605de006984d3801a6099200698293801a6073e006984bb801a60a2a00698273801a609a200698065801a60596006980d7801a6028e00698172801a6048e00698120801a6045e00698281801a60a0e00698480801a609f600698393801a60d9200698098801a600de006981b4801a609be00698244801a606f200698236801a60e2a006983bd801a60286006980a4801a6028200698384801a6025600698258801a6038a0069846b801a603be006982e4801a6046e006981c2801a600d2023f8026808fe08ae023f8328808fe06fe023f809081e6a046f0143011bc052c046f0131011bc1a4c046f0527011bc0c1c046f03d1011bc25dc046f0427011bc1854046f064f011bc0df4046f0521011bc1944046f0457011bc133c046f040d011bc0314046f02b5011bc192c046f01db011bc150c046f056d011bc0bac046f02ff041c40716096201c5827d807160d9201c5821380716086601c5826b8071612ee01c583838071609f201c5831080716009201c581c9807160c2601c581cc8120a025701430095c04c4025706930095c149c025704270095c10cc025704d70095c0c1c025703d10095c25dc025702190095c085c025704ff0095c13e4025700490095c18540257064f0095c0df4025705210095c1944025704570095c1034025700c50095c06040a85) (ReplayFast.packedGroup 3 0x6070073c183c01cf07e703f44038e0e3200e383718038e060e00e381e88038e084e00e3822a8038e05ca00e383d68199a019706930065c23f4019703050065c132c019703bd0065c109c019704330065c135c019704f70065c1404019703a50065c134c019705090065c1464019700310065c2714019707190065c268c019707010065c01a40197087b0065c1c14019704c90065c124c019706e30065c0174019704a30065c0c1c019703d10065c1154019709770065c112c019700cb0071c0da401c704dd0071c137c01c703210071c140c01c704890071c01cc01c704fb0071c0de401c7094b0071c11b401c701430071c066c01c707150071c1dac01c705fb0071c17e401c709590071c26ac01c7))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4cb0065c0ef4019704330065c135c019704f70065c1404019703a50065c134c019705090065c1464019709a70065c0c1c019704030065c1a4c019707010065c268c019700cb0073c169c01cf081f0073c083401cf046d0073c0de401cf04890073c0ddc01cf04df0073c140c01cf04fb0073c1c9c01cf09250073c035401cf01430073c038c01cf) (ReplayFast.packedGroup 1 0x65c1324019708fd0065c00c4019709c50065c1b8c019704270065c124c019709330065c01a40197087b0065c1c64019707050065c0174019704a30065c0c140197))))
def a4 : List (Nat × Nat) := [(52,0x1b20d283f81c209f), (55,0x6941c80e106782a413e091), (101,0x15503641a507f03c01c20c1), (113,0x6b00d283c01c80e106082b4122051), (149,0xe0665e2aa06942e20e406082fc13e07f03881b80c804d01800bc05a00f), (163,0x1a7034a10007083401820b00548244098048), (226,0x32f069428012c06002e810006c030015006002f014008403c010), (262,0x1d041fc0f504081d40e4071), (283,0xe065540d285c41c80de067033013e09a04b81c40dc064028013406e03001780b405400f)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x47b0061c23f4018707f30061c0c140187039f0061c1454018706ed0061c12c4018707350061c0b94018704cb0061c0ef4018704270061c10cc018704d70061c13dc018705010061c0e94018704d30061c1424018705190061c0174018706930061c1c040187069f0061c20640187044b0061c0de40187046d0061c0694018701a70061c06ac018709a70061c271c018704e70061c1344018704c90061c149c018709e10061c04dc0187071d0061c01cc018704fb0061c16e4018705030061c053c018701f30061c13740187074b0061c08d4018702310061c0864018702170061c0c740187031f0061c1364018704fd0061c200c018701270061c0484018707df0061c04d4018706270061c1484018706850061c05ec018704790061c1034018705450061c030c045f00f703a2407ce090e06ca809bc0b94026f08fd009bc269c026f09c7009bc1c04026f0305009bc132c026f03bd009bc0e94026f0693009bc149c026f0139009bc04dc03e7076b00f9c1b2403e704fb00f9c140c03e701f30117c1374045f04870405407ce046a01f3811881eea02770305009dc132c027703bd009dc23f402770427009dc10cc027704d7009dc13dc02770501009dc0e94027704d3009dc142402770519009dc017402770693009dc1c040277069f009dc018402770031009dc2714027709a7009dc1324027704e9009dc13cc027704fb009dc140c02770377009dc1224027709e1009dc0de4027704e3009dc24bc0277046d009dc271c0277052b009dc1b3c0277051b009dc01cc027700cb009dc066c027701a9009dc261c027700e7009dc01a402770809043d4032e084e00cb82198032e09d200cb82798032e09f600cb82818032e06ee00cb82658032e074a00cb847e8032e0d2600cb82938032e060e00cb81e88032e12ee00cb84388270a00d305030034c1c0400d3082103624018600ba0061801880186138a00618182801860996006181de80186074a006184d38018609920061847e80186060e0061820180186073e00618349801860866006182138018600d20061843d8018600c200cb828a8032e09d200cb82798032e09f600cb82818032e06ee00cb82448032e06f200cb82368032e11da00cb82958032e0a3600cb83bc8032e0196013b8380804ee0fe6013b838a804ee138e013b84de804ee0d9e013b80cd804ee0352013b8039804ee130e013b8172804ee01ce013b815c804ee0946013b839a804ee09a2013b8357812c201cf07010073c01cc01cf06930073c149c01cf03070073c0f4401cf09770073c109c01cf03050073c26a401cf06110073c016c01cf004d0073c04f401cf03c103284032e00d200cb843d8032e084e00cb82198032e060e00cb82018032e060a00cb81cf8032e00c200cb828a8032e09d200cb82798032e09f600cb82818032e06ee00cb82658032e074a00cb83498032e091200cb81bc8032e08da00cb82958032e0a3600cb83bc8032e077a00cb847e8032e00ba00cb84768032e07a200cb80188032e138a00cb822a8032e05de00cb826b8032e09ee00cb82808032e09a600cb82848032e134e00cb82648032e10ae00cb82778032e0a2e00cb82938032e12ee00cb831e8032e095600cb81258032e027600cb83728032e118a00cb82d38032e09e200cb80738032e00ea00cb845c8032e119200cb84de8032e096a00cb80cd8032e09a206ba8030c01a400c3087b0030c0c1c00c303d10030c00c400c309c50030c109c00c304550030c0bbc00c3005d0030c10cc00c304d70030c13dc00c305010030c132c00c303a50030c134c00c305090030c0c1400c303bd0030c269c00c304c90030c23f400c309770030c139c00c304d10030c128c00c300cb0030c216c00c307f30030c11d400c3063d0030c12ac00c3024b0030c1b9400c308e70030c23a400c307050030c0be400c308c90030c24d400c3013b0030c124400c304fb0030c140c00c303770030c122400c308df0030c0de400c300d30030c065c00c3046d0030c1f7400c308b90030404ee060e013b81e8804ee084e013b822a804ee0992013b847e804ee0956013b8125804ee095a013b823a804ee11ce013b831e804ee0806013b8225804ee027601f38356807ce04ba01f3813f807ce083a01f382ce807ce086a01f3833e807ce082a01f3825f807ce03d201f3821e807ce0c7201f3812a8118203d3030700f4c0f4403d3042700f4c115403d3083b00f4c20b403d3058f00f4c16b403d3025100f4c072c08c1013b8225804ee060e013b81e8804ee084e013b822a804ee0956013b8125804ee095a013b823a804ee11ce013b831e804ee0806013b822e804ee027601e9813f807a608ee01e980f9807a603ea01e9812c807a6097e01e982e1807a60e0601e9821a807a6087a01e982c7807a6084201e982b8807a6115a0662809dc092c02770403009dc0f4402770267009dc0a7c027704bd009dc10f40277058f009dc19b402770571009dc198c027701bf02e14032e00d200cb81838032e07a200cb80188032e138a00cb82138032e08aa00cb84d38032e099200cb847e8032e080600cb82588032e0dc600cb82498032e126600cb8065804ee08ea013b8125804ee11ce013b8073804ee0b4e013b809d807a608ba01e98435807a60b0601e98105807a6042601e98150807a6054601e98396807a60b0e01e98230807a604fe01e9821e807a60b1e01e9812c807a603d2022f82ba808be07e205c4809dc0c1c027708fd009dc109c02770403009dc039c027705a7009dc00c4027709c5009dc092c02770475009dc1324027704b1009dc124c027706e3009dc0f44027706ad009dc0974027709bf009dc24c40277027f009dc0b4c0277059d009dc2294027709e3025f4039e084e00e7847e8039e099200e782588039e092600e780188039e138a00e781838039e08ea00e781258039e11ce00e783718039e07a200e7822a8039e080600e78073804ee08ba013b84df804ee10da05d08073c23f401cf03070073c100c01cf03d10073c1ab410d1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x131002dc016c024304e50090c2404024309a90090c1bb4024302b90090c2034024304b10090c137c02430231039a4030e11fa00c384d38030e060a00c382658030e077a00c382138030e086600c3826b8030e09ee00c382808030e074a00c382698030e0a1200c3828c8030e00ba00c383498030e0e0200c3834f8030e138e00c381838030e080600c381cf8030e027600c3828a8030e0fe600c380308030e006200c384e28030e07a200c381bc8030e09c600c383ff8030e0dda00c3823d8030e096200c3839a8030e05ca00c380618048606ee012182818048609f601218393804860ed606c88061c00c4018709c50061c0c1c018703d10061c100c0187013b0061c0184018704e30061c1ffc0187) (ReplayFast.packedGroup 2 0x2dc23f400b709a7002dc271c00b70377002dc140c00b704fb002dc1b2400b70727002dc1fcc00b70701002dc109c00b70433002dc135c00b704f7002dc140400b704cb002dc0e9400b704d3002dc142400b70307002dc100c00b70977002dc0c1400b70139002dc1dac00b7))))
def a5 : List (Nat × Nat) := [(45,0x6b02d306c834a17009703c01c009104001b80a002f), (48,0xd906941fc0e1), (52,0x197c1e00e4070027c122051), (97,0x6ef0d906942fe17007f03c010007f), (101,0x2e886c834a17e04001fc0dc05e), (115,0xe061a50b804b81e008003700bc05a00e), (157,0x5d10d906941fc0f0), (244,0x34a10007c83841be0d60680334188091), (249,0x2aa069429c06e03201780a805002780bc058028)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xef8480803be025606948076c0ddc01db05030076c0c1401db03bd0076c0e9401db04270076c10cc01db04d70076c13dc01db05010076c25dc01db00c30076c1d2c01db04df0076c121c100100c381828030e077a00c382138030e086600c3826b8030e12ee00c3810c8030e042e00c3827f8030e0eda04f8805dc016c01770193005dc050c0177014b005dc05d4017708fd005dc269c01770305005dc132c017703bd005dc109c01770433005dc135c017704f7005dc1404017703a5005dc134c01770509005dc14640177005d005dc1a4c01770701005dc1a7c017709c7005dc0c1c01770403005dc0e7c0177013b005dc1454017704e7005dc1344017707f3005dc018401770031005dc271401770977005dc146c01770807005dc0c6401770371005dc265c0177052b005dc112c017700cd005dc11b401770325005dc0de401770073005dc1c3c017706ef005dc122401770369005dc0ddc01770235005dc08c40177074b005dc140c01770507005dc0d8401770219005dc085c01770131005dc0d1c017704f9005dc012401770615005dc193c0177037d005dc1ad401770457005dc1f6c0177064b005dc0dd40177073f005dc042c01770111005dc1ab401770737005dc123401770373005dc0e4c01770127005dc05640c61005b847e8016e134e005b81828016e0996005b81de8016e084e005b82198016e09ae005b827b8016e0a02005b81d28016e09a6005b82848016e0a32005b802e8016e0d26005b83808016e0d3e005b84e38016e0276005b80308016e0062005b84e28016e00b600bb818c802ee06e200bb8225802ee019a00bb8192802ee05ca00bb80398272200b708fd002dc269c00b70305002dc132c00b703bd002dc109c00b70433002dc135c00b704f7002dc140400b703a5002dc134c00b70509002dc146400b7005d002dc1a4c00b70701002dc1a7c00b709c7002dc0c1c00b70403002dc0e7c00b7013b002dc145400b704e7002dc134400b70061002dc00c400b709c5002dc25dc00b700c3002dc02ec00b700ed002dc140c00b704fb002dc1c9c00b706c9002dc04e400b7076b002dc04c400b70379002dc139400b70901002dc122400b706d7002dc033400b70231002dc016c01df04df0077c035401df04870400403b6017600ed8061803b611fa00ed84d3803b6060a00ed8265803b6077a00ed8213803b6086600ed826b803b609ee00ed8280803b6074a00ed8269803b60a1200ed828c803b600ba00ed8349803b60e0200ed834f803b6138e00ed8183803b6080600ed81cf803b6027600ed828a803b60fe600ed8030803b6006200ed84e2803b60a4e00ed84bb803b606ee00ed8244803b613c200ed81bc803b609c600ed82fd803b60bf200ed83b3803b60ffe00ed8376803b60e3a00ed8039803b6096200ed82dc803b6103200ed84f3803b6029e00ed8225803b60e9600ed826e803b6102a00ed808f803b601da00ef8313803be08f200ef80bc803be075207448076c25dc01db05fb0076c1c0401db03050076c132c01db03bd0076c23f401db06930076c149c01db08170076c059c027d00bb809d802ee00c200bb8018802ee138a00bb847e802ee05ca00bb8066802ee09c600bb805d803b6091203768066c0c1c019b04030066c0c14019b039f0066c1454019b07f30066c0f44019b07ff0066c1bb4019b047b0066c1cd4096100bb802e802ee134e00bb8281802ee09f600bb8393802ee018600bb809d802ee060a00bb8265802ee077a00bb847e802ee084e00bb8219802ee09ae00bb827b802ee0a0200bb81d2802ee09a600bb8284802ee0a3200bb8349802ee0e0200bb834f802ee00c200bb8018802ee138a00bb8264802ee0a4e00bb84bb802ee09c600bb8272802ee08da00bb805d80336133600cd82fd8033612b200cd83d4803360d4e00cd80aa823c2017708fd005dc269c017709c7005dc140c017704fb005dc1244017706c9005dc0b94017707f3005dc0b1c01770701005dc0c1c01770403005dc0f4401770427005dc12140177089b005dc199c017704a7005dc1d2c01770463005dc070c017701ef005dc07ac017700cd005dc2404017707a7005dc0724017701cb005dc1e44017700bb0076c10b401db04610076c04f401db01d30076c164c01db05df0076c04bc01db01df0076c20dc01db036f0076c1ab40ae500cd823180336080600cd81e880336090a00cd8172803360fe600cd8163803360e0200cd81708033601da00cd847b80336097a00cd831a80336096600cd82d780336085a00cd81118033607be00cd82ef81962018708fd0061c269c018703050061c132c018703bd0061c109c018704330061c135c018704f70061c1404018703a50061c134c018705090061c14640187005d0061c1a4c018707010061c1a7c018709c70061c0c1c018704030061c0e7c0187013b0061c1454018704e70061c1344018707f30061c0b1c018700610061c00c4018709c50061c0f44018709770061c066c018701a10061c0664018700c30066c1224019b03770066c140c019b04fb0066c1c9c019b06c90066c1244019b005b0066c0b94019b00e90066c1394019b07090066c0ae4019b080d0066c128c019b07350066c199c019b04a70066c0d8c019b087b0066c070c019b01ef0066c1d2c019b04630066c03bc019b02e10066c033401e700ed0079c23dc01e704bd0079c071401e706350079c12cc01e705af0079c077c01e702230079c177c0cb100ef8172803be060e00ef81e8803be080600ef83f9803be058e00ef832e803be08c600ef839a803be096200ef8380803be12ee00ef8213803be120200ef83d3803be039200ef80e5803be0f2200ef805d803be085a00ef8230803be097e00ef809e803be03a600ef817b803be025e00ef8390803be0f9600ef82e4803be06de00ef8210803be11b200ef841b803be107e05ba8074c0b9401d303770074c1c0401d304270074c10cc01d304d70074c13dc01d305010074c1ffc01d300e90077c03cc01df00ef0090c1e9c09bd) (ReplayFast.packedGroup 3 0x46d0077c1a5401df00ef0079c137401e709530079c140c01e709330079c03cc022304ff0088c07fc022307290088c16f40223034d0088c0a740223017b0344403ce08da00f38265803ce099200f38349803ce0a4e00f38183803ce07a200f38213803ce02ba00f380aa803ce0ca200f380bb81a9a01df01a90077c00c401df09c50077c132c01df04c90077c25dc01df06930077c08d401df02310077c1d2c01df07fb0061403b6035200ed80a6803b6028600ed8213803b6086600ed826b803b609ee00ed8280803b6074a00ed8269803b6060a00ed81de803b6060e00ed8201803b607a200ed84bb803b606ee00ed8281803b601da00ef8176803be133200ef836b803be0df600ef8118803be06f2))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3a50076c134c01db05090076c146401db005d0076c1a4c01db07010076c1a7c01db08190076c033401db07ff0076c02ec01db005b0076c06a401db014d0076c050c01db04e70076c134401db02c70076c018401db09a70076c132401db05270076c0f4401db09770076c03b401df04890077c278401df09110077c0de401df05fb0077c17e401df) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x3070076c100c01db03050076c0e7c01db013b0076c145401db06ed0076c12c401db06e30076c132c01db03bd0076c109c01db04330076c135c01db04f70076c140401db) (ReplayFast.packedGroup 0 0x1db08fd0076c00c401db09c50076c1fcc01db))))))
def a6 : List (Nat × Nat) := [(45,0x3641a50b803f81e0080), (93,0x6c834a0fe07802000fc050), (97,0x197834a17e06082fc13e08003f81d40dc05e), (102,0x174034a0f00720340122061), (116,0x358174034a0f007202440c2051), (118,0x1b20d283f81e0080030814006002d)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4c9002dc1a4c00b70701002dc016c00e7020d0039c11b400e704e50039c06cc0f45005b81838016e0806005b81828016e073e005b809d8016e0a2a005b82738016e09a2005b83f98016e058e005b82658016e077a005b847e8016e084e005b82198016e09ae005b827b8016e0a02005b81d28016e09a6005b82848016e0a32005b802e8016e0d26005b83808016e0d3e005b80308016e0062005b84e28016e134e005b82648016e07a2005b84bb8016e138e005b802d801ce0286007380a4801ce0282007380d4801ce017600738172801ce019a007381b8801ce09c600738272801ce062e00738244801ce08da00738225801ce06ee00738191801ce0a0600738039803b60d2a00ed827d803b6057200ed8406803b6094600ed839a803b6094e00ed81b1803b610f600ed8258803b60e9600ed8231803b60cba00ed8076803be05a600ef83e5803be0c8200ef82e0803be03be00ef8090803be0d4e00ef80aa803be010a00ef8305803be0c4200ef817f803be05b200ef802b803be0b1200ef8211803be07c205a48076c017401db03070076c100c01db03050076c0e7c01db013b0076c145401db04e70076c134401db00610076c109c01db04330076c135c01db04f70076c140401db04cb0076c0e9401db04d30076c142401db08fd0076c00c401db09c50076c02ec01db02e50076c033401db04e50076c0f4401db07010076c269c01db03bd0076c146401db06930076c1a7c01db09c70076c0c5c01db044b0076c0c8c01db00730076c25dc01db005b0076c050c01db06950076c128c01db087b0076c1fcc01db02c70076c0ae401db04e30076c122401db03770076c140c01db04fb0076c203401db03630076c197401db04630076c1d2c01db06670076c07ac01db01e50076c1cd401db04b10076c129c01db04c90076c236401db09670076c1cb401db06650076c177401db01dd0076c1d9401db05c50076c0f7c01db08370076c105401db028b02ba402ee00b600bb80a0802ee032600bb80a4802ee028600bb80a5802ee02ea00bb847e802ee134e00bb8182802ee099600bb81de802ee084e00bb8219802ee09ae00bb827b802ee0a0200bb81d2802ee09a600bb8284802ee0a3200bb802e802ee0d2600bb8380802ee0d3e00bb84e3802ee060e00bb8201802ee073e00bb809d802ee0a2a00bb8273802ee09a200bb83f9802ee058e00bb8030802ee006200bb84e2802ee07a200bb84bb802ee017600ed8076803be09c600ef8272803be062e00ef8244803be089600ef81bb803be064600ef8281803be00e600ef834a803be09f600ef815c803be101a00ef8251803be06c600ef843d803be0e9600ef8231803be01de00f38258803ce022200f38257803ce094e00f380f2803ce056e00f380798049e12ce012783328049e0bba012780ee8049e043a012781ef8049e106e012780e28049e085a012782d08049e10620127841e8049e05ee0127831d8049e097e05ba8079c0c1c01e700610079c23f401e709a70079c0c1401e704cb0079c0ef401e704270079c10cc01e704d70079c13dc01e705010079c0e9401e704d30079c142401e705190079c017401e706930079c1c0401e7069f0079c271c01e700ed0079c0c5c01e700310079c271401e704030079c0e7c01e7013b0079c145401e704e70079c134401e704e50079c0f4401e7044b0079c0c8c01e700730079c25dc01e7005b0079c050c01e706950079c128c01e7087b0079c05d401e7014b0079c052401e701930079c050401e700bb0079c0ae401e704e30079c122401e703770079c140c01e704fb0079c203401e703630079c03bc01e701110079c12bc01e701ef0079c1fcc01e702c70079c197401e704a70079c12c401e704630079c1d2c01e7046d0079c051401e704c90079c0b4c01e707cb0079c170401e701df0079c172401e702bd0079c048401e706a70079c055401e700850079c03cc024f05e30093c0d64024f037d0093c1e44024f04cf0093c12f40c69012182738048609a2012182518048610f60121815c80486058e012182e480486056e0121825880486084e012182198048609ae0121827b804860a0201218269804860a1201218272804860d260121829380486060e012181e88048612ee0121818080486013e01218310804860c26012181c980486070a012180268048609060121828780486099a01218292804860586012180ea804860392012181f180486083e012182b0820e2022304b10088c21ec022304630088c1d2c022307010088c0c5c0223044b0088c0c8c022300730088c138c022304890088c0ddc022305030088c109c022304330088c135c022304f70088c1404022304cb0088c0e94022304d30088c1424022304e50088c11b4022307f30088c0b1c022304c90088c25dc022302350088c08c4022303590088c0d7c022301310088c07140223021d0088c077c022309670088c1724022300f30088c1a1c022306a70088c1ab40223009f0088c1884022303930088c120c0223050f0088c0b0c0223039d0088c0e64022305610088c17ac022302df0088c07540223061f0088c0bfc107100f38258803ce0fe600f38380803ce12ee00f38219803ce024e00f380aa803ce010a00f384d2803ce0c4200f381cd8120a01df03070077c0f4401df00730077c25dc01df01430077c1a5401df04a30077c21ec01df074b0077c0ae401df05030077c100c01df07350077c04ac01df02310480403b6017600ed802d803b611fa00ed84d3803b6060a00ed8265803b6077a00ed8213803b6086600ed826b803b609ee00ed8280803b6074a00ed8269803b60a1200ed828c803b600ba00ed8349803b60e0200ed834f803b6138e00ed8183803b6080600ed81cf803b6027600ed828a803b60fe600ed83ff803b60dda00ed8258803b601de00ed8393803b601da06c88077c06a401df00310077c271401df03050077c132c01df03bd0077c0e9401df08fd0077c1a4c01df05270077c25dc01df04fb0077c279c01df05030077c1d2c1049) (ReplayFast.packedGroup 3 0xed8243803b6123e00ed806e803b6023e00ed81e8803b60c7a00ed8499803b6042e00ed827c803b6043200ed81a3803b612da00ed81b0803b608da00ed84a1803b60d5a00ed81b9803b602ca00ed80b4803b6020600ed82f6803b6120600ed8085803b60a1600ed8246803b6015a00ed829d803b6071e064c805dc121c01770499005dc1b9c0177006d005dc034c0dc1007381bb801ce060e007381e8801ce084e0073822f801ce08ea00738219801ce09ae0073827b801ce0a0200738201801ce05ca0073844b801ce0f5e0073826f801ce01ca00738070801ce0a0e007384588240200b70061002dc109c00b70433002dc135c00b704f7002dc140400b704cb002dc0e9400b704d3002dc142400b7))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xed8349803b6099200ed8030803b6125e00ed81cf803b6060e00ed8201803b6091200ed81bb803b60a0600ed827d803b6111600ed8268803b609e600ed8274803b60a2a00ed81b8803b60a3600ed8295803b6060600ed8475803b6096200ed8039803b6133600ed826f803b6134e00ed845e803b6017600ed843d803b6118e00ed8124803b606b6) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xed802d803b611fa00ed84bb803b6084e00ed8219803b609ae00ed827b803b60a0200ed8265803b6074a00ed8269803b6060a00ed81de803b60a1200ed828c803b600ba) (ReplayFast.packedGroup 0 0xed8018803b6138a))))))
def a7 : List (Nat × Nat) := [(45,0xd906941fc0f0), (57,0x6b00d284001e20e406082440c2051), (93,0xe807173771b14b4c55403701840bc05002780f805e01f), (118,0x6c834a0fe06702040fc020)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3770015c140c005704fb0015c222c005704d10015c109c005704d70015c13dc005705010015c23f4005700310015c27140057005b0015c0e94005704d30015c1424005708eb0015c12c4005700ed0015c137c005704870015c0ef4005705190015c269c005708bd0015c266c005702490015c090c005709b70015c0354005709010015c141c005702e50015c0364005704f30015c13a4005705150015c0f440057063d0015c0c0c005709330015c117c005709770015c037c005704ff0015c242c005702190015c21ec005704990015c13940057046d0015c252c0057002b0077c142c01df00f30077c065401df01870077c1a9c01df01690077c05ac01dd00f38236803ce034a00f38182803ce077a00f38349803ce0a4e00f384bb803ce0c0a00f380b1803ce02b600f38353803ce0a4200f380c6803ce081a00f38292803ce017e00f380288151a005701a50015c2144005700bd0015c060c0057002b0079c181401e708550079c058c01e7010703534037e00ba00df81828037e073e00df82198037e060e00df82018037e0d2600df82658037e099200df80308037e125e00df82448037e06ee00df82818037e09f600df84458037e09a200df82138037e09ae00df827b8037e0a0200df847e8037e006200df84e28037e00b600df81d28037e09a600df82848037e11d600df82588037e01da00df826f8037e090e00df81de8037e0a3200df84d38037e117a00df84cd8037e049200df81218037e136e00df806f803ce120200f38283803ce05ca00f3806c803ce09e600f38274803ce0a2a00f381e8803ce0c7a00f38181803ce126600f380798040e10a20103805e8040e0206011181c6804460a1e011182468044607d6011181cb80446073a011181cc8044610560111842a8044608820111817f80446030e011180c18044605ee0111827c80446042e011181058044610f6011182c6804460932036e8081c109c020704330081c135c020704f70081c1404020703a50081c134c020708510081c0694020700d30081c0c1c020704030081c1224020703770081c2404020703050081c0e7c020705030081c13ec0207088b0081c1344020704df0081c121c020704f30081c13a4020705150081c25dc020701110081c1814020701630081c00a40207087b0081c085c020704f90081c040c022709030089c041c022706a70236400a6090e0029824f800a6072e002980148044e091a0113822b8044e072209ec8088c109c022304330088c135c022309770088c060c022303bb0088c13e40223049f0088c085c10f500f3802e803ce060a00f381cf803ce086600f38183803ce080600f38349803ce099600f38264803ce00c200f38497803ce091200f381bb803ce0a0600f3827d803ce111600f38268803ce084e00f3826b803ce09ee00f38280803ce11fa00f38018803ce138a00f3802d803ce074a00f38269803ce0a1200f38475803ce096200f38076803ce09be00f38243803ce077a00f3828c803ce134e00f3845e803ce133600f38124803ce048600f384db803ce034a00f38480803ce0a0e00f3806c803ce09e600f38274803ce0a2a00f381e8803ce0c7a00f38181803ce126600f3823a803ce12ee00f38285803ce015a00f380af803ce0c0a00f380c3803ce01e60111827c80446042e0111843d804460932011180108044609ca0111829d8044608da011180b581a9a01e702d30079c121c01e702d70079c161c01e702c50079c03cc0223053b0088c0e34022300230088c1234022304570088c0e5c022303990088c0ad4022300c10088c013c0a5d00f381ca803ce022a00f380b5803ce0c5a00f380dc8178201db023b03d74036611fa00d9801880366138a00d9802d80366060600d9821380366086600d9826b8036609ee00d9828080366099600d981d28036609a600d982848036600c200d9847580366096200d9834980366099200d9849780366091200d981b88036600e600d9828d803660a5600d9818380366080600d9818280366073e00d981bb803660a0600d9827d8036609e600d98274803660a2a00d984458036609a200d981e8803660c7a00d984998036600ba00d981de803660a3200d98286803660a5200d984d38036612ee00d984cd8036609be00d9845e80366090e00d9805d8036610f600d984638036612da00d9810c80366042e00d9848f80366049200d981b080366068e00d9827c8036601b200ed81ad803b601da00f38089803ce022a00f38079804460a3a011183568044606ea011180c6804460312011180c78044602060111828580446015a01118088804860a76012180b0804860d6a0121817a80486017e012180288151a0223038d0088c008c0223048d0088c115c022303970088c013c0c01010382438040e10a20103805e8040e10aa010381cb8040e005a010382468040e08ae010381c88040e071a09ec8079c0c1401e7039f0079c10cc01e703070079c100c01e704890079c0ddc01e705030079c13ec01e7088b0079c134401e704270079c135c01e704f70079c140401e704df0079c121c01e709770079c12c401e703030079c24cc01e702170079c035401e704f90079c250401e700d70079c037401e702190079c0f4401e7047b0079c13cc01e704e90079c145401e7045f0079c0ef401e703a50079c134c01e705090079c146401e702fd0079c059401e701690079c05b401e7045d0079c03bc01e708510079c03cc0207048d0081c1444020702bf0081c0e440207038d0081c084c020705fd0081c27b4020705e30081c160c020702db0081c133c020702c90081c15fc020701bb0081c076c0b6500f3805e803ce01be00f38182803ce072e00f381cc803ce10aa00f382f5803ce030a00f3802f803ce0a4600f3835a803ce0f6e00f38206803ce007a00f380578150201df02fd0077c037401df04890077c0ddc01df05030077c13ec01df050b0077c15cc01df00ad0077c14ec01df064d0077c0af401df038d0077c0acc01df00450077c143c01df04910077c080c0b25) (ReplayFast.packedGroup 4 0x249000ec090c003b0507000ec26dc003b0901000ec0374003b00d3000ec0354003b01a5000ec00ac003b077d000ec21ec003b047b000ec0864003b0217000ec13fc003b04f9000ec2504003b0025000ec0b9c003b0851000ec02f4003b0183000ec1814003b0163000ec0574003b00df000ec011c003b0045000ec00ec003b0603000ec013c003b0051000ec115c003b06b5000ec155c003b00b1000ec27b4003b092b000ec17f4003b001d0077c0ba40c5100df81828037e0d9200df83ef8037e00be09b08012c0694004b00d50012c0c14004b039f0012c10cc004b03070012c100c004b04890012c0ddc004b05030012c13ec004b088b0012c1344004b04870012c109c004b04f30012c135c004b04f70012c1404004b03a50012c134c004b09770012c142c004b00ad0012c057c004b06050012c061c004b01810012c009401bf06a7006fc148c01bf06b5006fc103401bf0041006fc180c01bf0541006fc015401bf004703db40096015a0025806e80096060e0025820180096060a002581cf80096084e002582198009609e600258274800960a2a002584458009609a2002580b48009602d600258326800960a760025815980096008a002581bd80096003e002582da800960d920025822b80096091a0025815b8009600aa0025815a80096018200258012814ba0057005d0015c0c140057039f0015c10cc005703070015c100c005706930015c132c005704c90015c01840057092f0015c12240057))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x427000ec135c003b04f7000ec1404003b08fd000ec00c4003b09c5000ec016c003b03a5000ec134c003b0509000ec23ac003b04b1000ec03b4003b04df000ec121c003b03bd000ec1464003b09a7000ec22f4003b00d9000ec266c003b04f3000ec13a4003b0515000ec0f44003b063d000ec0c0c003b0933000ec117c003b0977000ec0b94003b) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x305000ec0e7c003b0433000ec0c1c003b0403000ec1a4c003b04cb000ec1324003b0061000ec24bc003b0489000ec0ddc003b0503000ec13ec003b088b000ec1344003b) (ReplayFast.packedGroup 0 0xec0174003b))))))
def a8 : List (Nat × Nat) := [(14,0x1b20d283f81a2081), (20,0x2d3155023c0ce03701780b604f026812407c037017808403e016), (108,0x3641a507f033810207e), (118,0x34a0f1072033c182091)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xbf04d84008611fa0021801880086138a0021802d8008601da0021826480086084e002181838008607a20021831e8008610c6002184998008608be002182218008608ea0021803080086134e002182658008608060021818280086118e0021844b8008611ce002182b58008600420025835680096004a002b820e800ae0542002b8133800ae04d2002b814f800ae052a002b821a800ae0ba2002b82c1800ae097a002b82d3800ae082a002b820b800ae0c82002b82c3800ae0406002b80f8800ae0cda002b825d800ae08c2002b82b3800ae0b86002b8216800ae0ada002b81fe800ae07a6002b82e7820e2004b00210012c1324004b005b0012c23f4004b04270012c218c004b00310012c2714004b03070012c11d4004b08e70012c0f44004b045f0012c225c004b08c70012c18f4004b09330012c110c004b09a70012c132c004b04030012c0c14004b027f0012c104c004b04350012c107c004b04210012c108c004b00250015c17440057058d0015c1904005705870015c15740b11002182648008600b60021847e80086084e00218431800860062002184e280086060e0021823a8008611ce002184638008607a20021831e8008612660021822f800860886002184d38008608ba00218010800ae04fe002b8209800ae051e002b82c1800ae0416002b8396800ae005605868010c109c004304c90010c23f40043045d0010c016c004308630010c00c4004309c50010c0c1c004304750010c239c004303d10010c117c004308970010c231c0043063d0010c24cc004304430010c269c004304030010c1074004302730010c10d4004304150010c1064004304170010c0084008b05870022c082c008b05830022c0814008b02070022c0a44008b05a70022c09ac008b01f90022c12f4008b05d30022c170c008b042502b240086084e002182648008611fa0021822e800861266002181838008607a20021822f800860886002182018008605a6002180fe80086042a002182e8800860916002183968008603ee00218477800860972002182d3800860b3a0021825f80086085a002180e48228a003b08fd000ec109c003b0031000ec2714003b0307000ec0f44003b005b000ec18f4003b0475000ec0184003b0433000ec135c003b04f7000ec1404003b04cb000ec0e94003b04d3000ec1424003b09a7000ec1324003b0403000ec1a4c003b0303000ec23ac003b092f000ec12c4003b0489000ec117c003b0933000ec0ddc003b0503000ec0074004308970010c239c004300210022c13fc008b01fd0022c0854008b05d10022c1cb4008b002b0022c1034008b04150022c104c008b04b90022c09fc008b042d0022c07dc008b02a10022c1754008b03dd0022c169c008b059d0022c0704008b04bf0451400ae084e002b8183800ae07a2002b831e800ae1266002b80fe800ae08ea002b8473800ae08be002b844b800ae0806002b821a800ae1262002b8210800ae083a002b8012800ae08ba002b8144800ae04ba002b825c800ae0b4e002b8216800ae0af2002b8107800ae0baa002b82e2800ae07de04608012c0c1c004b03d10012c109c004b045f0012c18f4004b04030012c0844004b02130012c0a8c004b05a70012c11dc004b01f50012c12fc004b05c30012c1754004b05bb0012c0adc0b41002180308008611fa0021801880086138a0021802d80086084e002182198008609ae0021827b800860a020021826580086074a00218269800860a12002184758008609620021807680086003a00218463800860ad60021818180086060e002182648008608ea002184738008607a20021822f80086112e0021834980086060a002181cf800860806002181de800860a32002184d380086125e002182448008609be0021845e8008601b2002184cd800860c7a002184998008600ba00218169800860c82002182c3800860416002182c18008600420025817880096086a0025849880096083e0025821180096083a00258147800960b120025822e800960aba058c8010c0b54004302d30010c109c004304330010c135c004304f70010c1404004304cb0010c0e94004304d30010c1424004308fd0010c1324004308c70010c21ec0043002b0010c1394004303030010c0c1c004304750010c239c004303050010c0e7c004304030010c1224004303770010c140c004304fb0010c222c004304d10010c03b4004304df0010c121c004303d10010c18f4004303bd0010c1a4c004305270010c25dc004305210010c104c0043027f0010c00940043050b0010c057c004300210022c0114008f036f0023c1174008f01870023c0814008f06050023c0c5c008f019d0023c00ec0bc50045817b80116060a0045826580116077a0045847e801160d260045829380116084e004582198011609ae0045827b801160a02004581d28011609a6004582848011609ca0045829080116081a0045829280116060e004582018011604ce004581348011612020045819180116017e00458026826c2004b04750012c0c0c004b04270012c0c1c004b03d10012c18f4004b08e70012c10cc004b04d70012c13dc004b05010012c0e94004b04d30012c1424004b04e50012c1a4c004b05270012c0c14004b03bd0012c1484004b04130012c09fc004b040d0012c1494004b04150012c117c004b08970012c231c004b04890012c03b4004b04df0012c0ddc004b04030012c25dc004b08510012c0094008b00c70022c05fc008b02fd0022c0594008b045d0022c1814008b02670022c09a4008b01a50022c12f4008b09010022c26bc0b4d002b8213800ae0866002b826b800ae09ee002b8280800ae0912002b8076800ae09be002b8183800ae0806002b8182800ae073e002b81bb800ae0a06002b827d800ae09e6002b8274800ae0a2a002b8445800ae09a2002b8181800ae077a002b81d2800ae09a6002b8284800ae0a32002b84bb800ae1256002b8039802ea004b04e50012c0db4004b05210012c081c004b02910012c105c004b05cf0012c0f4c0ad1) (ReplayFast.packedGroup 3 0x39f0005c002c005708bd0015c04cc005709e90015c25fc0057002f02ad4002e060e000b81e88002e0806000b82168002e0562000b81828002e073e000b84bb8002e0d26000b82198002e0bf6000b834e8002e032e000b80d28002e093e000b84d98002e071a000b81908002e06ba000b82a88002e0ab6000b80268002e018a000b8005814b2004b00310012c2714004b005b0012c0084004b02430012c23f4004b00ed0012c0174004b03050012c132c004b03bd0012c109c004b04330012c135c004b04f70012c1404004b03a50012c134c004b05090012c1464004b09a70012c0c1c004b04030012c0e7c004b06930012c0d1c004b03410012c1164004b031b0012c0cfc004b08bd0012c0134004b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x310005c27140017005b0005c03b4001709a70005c1e7c0017087b0005c0084001702430005c0924001702e50005c1a4c001704270005c10cc001704d70005c13dc001705010005c132c001703a50005c134c001700610005c266c001703070005c0f440017045f0005c00740017005d0005c0c14001703bd0005c1424001705190005c100c0017) (ReplayFast.packedGroup 0 0x5c23f40017))))
def a9 : List (Nat × Nat) := [(5,0x1b20d283f81820ac04f02280fe076033015803801a), (14,0xd906941fc081), (16,0x1b20d283f81a00c1), (18,0x1b20d283f81820b605601b00cc036)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3d84d3800f6060e003d8201800f6073e003d84bb800f606a6003d827e800f609f2003d81a8800f6069a003d81a7800f60696003d81a4800f60676003d84ca800f609e6003d8406800f601fa003d80aa800f609d2003d83c0800f60bf6003d828a803e2005f06ad0017c23f4005f00310017c2714005f005b0017c03b4005f00470017c0084005f02430017c0924005f06930017c109c005f04330017c135c005f04f70017c1404005f04cb0017c0e94005f04d30017c0184005f099b0017c1324005f08630017c0c1c005f03d10017c117c005f04430017c0074005f063d0017c0174005f09770017c00bc007b0385001ec013c007b04b7001ec1c5c007b0353001ec0d44007b0211001ec0694007b05d1001ec17ec007b0155019d400be004a002f8180800be0886002f8182800be077a002f8183800be0806002f81cf800be10ae002f8349800be0866002f822b800be087e002f82a6800be09a2002f8178800be0c4e002f8273800be1116002f8260800be0986002f824b800be0246002f828a800be09f6002f8057800be0092002f8281800be09d6002f8367800be06ee002f8108800be007a002f8244800be0ba2002f82c1800be09c6002f826c800be05aa002f80ab800be0a7a044c8012c0144004b00530012c125c004b04d1022b4002e0d5a000b81808002e0062000b84e28002e00b6000b80108002e0492000b82648002e11fa000b82138002e060e000b81e88002e0c7a000b84318002e1266000b822f8002e0886000b80308002e00ba000b81828002e0996000b81de8002e134e000b82018002e073e000b83498002e04c6000b81508002e04d2000b814f8002e052a000b821a8002e0ba2000b82c18002e0b4e000b81788002e0596000b81018002e03e2000b82308002e0ace000b8005800960b0e0025823d800960b6a002580e380096085a0025815880096004a002f83e9800be096e05588012c0c1c004b03d10012c100c004b04270012c1324004b005b0012c23f4004b08630012c00c4004b09c50012c117c004b063d0012c110c004b02a10012c160c004b02690012c169c004b02030012c1184004b01f10012c24cc004b05d10012c269c004b03010012c098c004b029f0012c0a54004b00610012c0084004b02490012c1ab4004b05670012c002c004b05870012c11ec004b05b50012c071c004b042d0012c0adc004b02f70012c10d4004b02f10012c0094005f01e70017c0b2c005f02d50017c09e4005f02750017c03b4005f00470017c132c005f002b0017c00bc00890047802e8011e060a004782658011e077a0047847e8011e084e004782198011e09ae0047827b8011e0a02004781d28011e09a6004782848011e0a32004784d38011e060e004782018011e073e004783498011e117a004784768011e09be004781bc81222008b03070022c0f44008b04030022c10b4008b02b10022c23f4008b04350022c00c4008b09c50022c016c008b00210022c090c008b06930022c109c008b04330022c135c008b04f70022c1404008b04cb0022c0e94008b04d30022c0184008b00ed0022c266c008b001d0022c0c14008b03bd0022c149c008b09770022c17ec008b01a50022c0114008f04c10023c137c008f034d0023c0d74008f04d10023c1224008f04cd0023c0de4008f05250023c0604008f00c502a24011605e20045801880116138a0045802d8011600420045812180116049200458172801160d26004582138011608660045826b8011609ee00458280801160996004581d28011609a6004580308011611fa004580768011613360045802e80116008a004784d98011e0c1e004781738011e05b6004782bb8167a008b03050022c132c008b03bd0022c269c008b039f0022c1a4c008b04330022c2034008b00170022c13ec008b05490022c10fc008b05030022c1414008b05b90022c02fc1359002f8182800be077a002f81d2800be0d26002f8219800be05f6002f80aa800be02be002f82cf800be0c4e002f8113800be108a05528015c00c4005709c50015c016c005700210015c090c005702490015c0b94005706930015c109c005704330015c135c005704f70015c1404005704cb0015c0e94005704d30015c0184005708fd0015c03b40057099b0015c00740057005d0015c0c14005703bd0015c1424005705190015c269c005703070015c100c005703d10015c0e7c005709770015c146c005703710015c0da4005703530015c0d6c005703610015c0dcc0057052b0015c22f40057046d0015c148c005703790015c02fc005704890015c0ddc005705030015c13ec005704f30015c222c005709490015c13a4005704d10015c247c005705150015c13340057011f0015c035c005705470015c143c0057073d0015c14bc005701850015c0e34005700930015c1cdc00570159030e4002e060e000b81e88002e084e000b82648002e00b6000b847e8002e10c6000b80188002e138a000b822f8002e0c7a000b82218002e0b06000b82018002e0b4e000b81018002e08c2000b80f88002e0996000b81828002e0ba2000b83208002e086a000b81788002e134e000b8005800ae0b6a002b81fe800ae038e002b82c4800ae059a05a48005c23f4001700310005c27140017005b0005c03b4001709a70005c1324001704270005c0c1c001703d10005c18f4001708630005c24cc001702170005c1e7c001700610005c15ac0017045f0005c110c001705830005c100c001705a70005c080c001704610005c0b0c001704cb0005c0c14001705d10005c1904001700210005c090c001702490005c0b94001706930005c10cc001704d70005c13dc001705010005c0e94001704d30005c266c0017001d0005c0ef4001705090005c14640017039f0005c0744001704bb0005c162c0017042d0005c0b04001708470005c0f4c001703d70005c0b9c001705cf0005c0bec0017000b0015c146c005703710015c0da40057035b0015c14ac0057099d0015c22f4005709b30015c11b40057011f0015c240c0be5) (ReplayFast.packedGroup 3 0x38d0027c194c009f02130027c178c009f05390027c04a4009f058d0027c019c009f00b90027c1b24009f02ff0027c19dc009f006302f440136060a004d81de8013612ee004d83b680136034a004d80cd801360d26004d8293801360f02004d8301801360912004d801d801360082004d81bc801360a42004d8206801360a4a004d80c080136008a004d818a8013606ba004d822580136018a004d819080136025a05448022c03240c0d003d847e800f60062003d84e2800f600b6003d8076800f6008e003d8010800f60486003d8124800f605ca003d8349800f6084e003d8219800f609ae003d827b800f60a02003d8265800f6074a003d8269800f600c2003d84cd800f6003a003d8182800f6077a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x9770027c1db4009f01ab0027c069c009f01a30027c066c009f019d0027c067c009f004d0027c1e74009f00170027c0e1c009f03830027c0d8c009f04df0027c1374009f035d0027c2554009f00fd0027c140c009f05f30027c13ec009f02eb0027c23fc009f010b0027c13cc009f02e70027c13a4009f05150027c1234009f05110027c0e4c009f) (ReplayFast.packedGroup 1 0x9f03050027c0ef4009f04270027c10cc009f04d70027c13dc009f05010027c0c1c009f04030027c0e7c009f))))
def a10 : List (Nat × Nat) := [(5,0x3641a507f03f41da0c1), (18,0xba03580bc056006), (21,0xd906941fc0f8075030417409f04c02280fc06c01c00dc05400c), (23,0xd906941fc0fd06082e8056006), (30,0xd906941fc0f806082e816c03a), (34,0xa701b80d605e028013c01c00b), (35,0x1b20d283f819c06f), (38,0x6941c80ce06603201740b604001fc0ea06e02f014007603701780a801c00b), (39,0x6942000fd07603901c00ce06603201820ba05b02b812208003f81e40ec07503701780a003b01b80bc05400b)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3b802d800ee01da003b8023800ee0042003b8124800ee05ca003b8349800ee084e003b8219800ee09ae003b827b800ee0a02003b8265800ee074a003b8269800ee00c2003b84cd800ee003a003b84d3800ee12ee003b801d80106068e0041826c80106067a004181a28010608de004184068010602a600418056801060c1e004180d2817ea00770845001dc0ad4007706ad001dc0c0400770021001dc1a4c00770305001dc132c007703bd001dc23f400770427001dc10cc007704d7001dc13dc00770501001dc0e94007704d3001dc142400770519001dc143400770529001dc00ec008300410026c1474009b06270026c057c0aa50041802d8010600ba0041801880106138a0041826580106074a004184d380106060a004181cf8010612ee004183498010602b2004180aa8010602ae004184ab801060aaa004180288010600320041801f8247200770845001dc0f3c007706ad001dc0c04007708fd001dc00c4007709c5001dc016c007700ed001dc011c00770021001dc090c00770249001dc0b9400770693001dc109c00770433001dc135c007704f7001dc1404007704cb001dc0e94007704d3001dc01840077099b001dc00740077005d001dc0c1c00770403001dc0f4400770305001dc0e7c00770977001dc00b4007705fb001dc146c00770371001dc0d6c00770373001dc14ac007700fd001dc11b400770379001dc12240077050b001dc0ddc007700ad001dc140c007704fb001dc222c00770949001dc13440077060f001dc133c00770023029d400b6056a002d8182800b6077a002d81d2800b6073e002d8349800b60866002d80d2800b6005e002d82a6800b6005a06268017c0064005f060f0017c02dc1365002d80d2800b6079e002d815a800b6060e002d81e8800b6060a002d81cf800b60d26002d8267800b6093a002d8268800b60986002d8233800b6015a002d8306800b6017e002d821f800b605e2002d8091800b60082053e8015c1cb4005706ad0015c0c04005708fd0015c00c4005709c50015c016c005700ed0015c011c005700210015c090c005702490015c0b94005706930015c109c005704330015c135c005704f70015c1404005704cb0015c0e94005704d30015c01840057099b0015c0074005703050015c0ef4005703070015c100c005703d10015c0e7c005709770015c10b4005702b10015c00b40057003d0015c00ac005f04570017c1534005f04d10017c189c005f088b0017c1304005f04c30017c119c005f04fb0017c1364005f05030017c0ddc005f04890017c0de4005f04e30017c11b4005f00fd0017c14ac005f051b0017c1db4005f01550017c2654005f01a70017c17cc005f08ff0017c042c005f02e70017c02b4005f05510017c0e340a71002d8356800b60992002d847e800b6084e002d8018800b6138a002d8183800b607a2002d802d800b60c7a002d8431800b61266002d822f800b60886002d8201800b603fa002d82e8800b60422002d8109800b60b4e002d8230800b60376002d80f1800b603ae002d82ca800b60b8a002d8250800b604b2002d8202815d2005706ad0015c23f4005700310015c27140057005b0015c03b40057005d0015c00ec0057002b0016c005c005b03690016c0d04005b015501b2400ae0076002b8183800ae07a2002b8201800ae085a002b8158800ae005e002b8356800ae11fa002b8018800ae138a002b802d800ae01da002b8015800b6005a03408015c00f4005704c90015c23f4005704270015c00c4005709c50015c0c1c005703d10015c016c0057063d0015c218c005709330015c269c005705870015c03b4005700470015c0084005702430015c0924005702e50015c1a4c005704330015c135c005704f70015c1404005704cb0015c0e94005704d30015c01840057099b0015c00740057005d0015c01340055002d8356800b6007a002d8180800b611fa002d8018800b6138a002d802d800b601da002d8023800b60042002d8121800b60492002d8349800b6084e002d8219800b609ae002d827b800b60a02002d8265800b6074a002d8269800b600c2002d84cd800b6003a002d8182800b6077a002d8264800b6073e002d84bb800b6068e002d819f800b6067a002d81a2800b602a2002d83c0800b60cea002d8060800b602a6002d822c800b61356002d847f800b609c2002d80c0800b6005a0854801dc23f400770031001dc27140077005b001dc03b400770047001dc008400770243001dc092400770693001dc109c00770433001dc135c007704f7001dc1404007704cb001dc0e94007704d3001dc01840077099b001dc00740077005d001dc0c140077039f001dc25dc0077003b0027c0d1c009f03410027c0cfc009f033d0027c17ec009f00170027c06940ce9003b8356800ee007a003b8264800ee11fa003b8213800ee0062003b84e2800ee060e003b81e8800ee00b6003b831e800ee10c6003b8499800ee134e003b82c3800ee0806003b8216800ee0562003b8017800ee0016003b8076800ee008e003b8010800ee0486003b8124800ee05ca003b8349800ee0866003b826b800ee09ee003b8280800ee0996003b81d2800ee09a6003b8030800ee1336003b800e800ee00ba003b8015800ee009a003b8027800ee002e03648015c0c1c005703d10015c100c0057042d0015c23f4005700310015c27140057005b0015c03b4005700470015c0084005702430015c0924005706930015c109c005704330015c135c005704f70015c1404005704cb0015c0e94005704d30015c01840057099b0015c13240057063d0015c218c005709330015c0174005703050015c0ef4005705090015c1464005709a70015c0e7c005709770015c146c005703690015c0d6c005703610015c14ac005700170015c19d40057091d0015c0354005702c90015c00ec005700410015c2494005703190015c1ad40057051f0015c112c005702590015c06ec005705d70015c0bd4005703250015c1654005702b70015c017c005702d50015c080c0055) (ReplayFast.packedGroup 3 0x3b84bb800ee06d2003b81b1800ee09be003b81ab800ee0682003b81ae800ee06ca003b83b6800ee01fa003b847f800ee034e05f28011c0f3c004706ad0011c0c04004708fd0011c00c4004709c50011c016c004700ed0011c011c004700210011c0924004706930011c109c004704330011c135c004704f70011c1404004704cb0011c0e94004704d30011c01840047099b0011c0074004703050011c0ef4004704c90011c0c1c004703d10011c25dc004708450011c00ec004703690011c1304004703630011c137c004703570011c0d04004703650011c1db4004704d10011c03f4004704e10011c26ac004704cf0011c008c008300b3029c400ee108a003b8356800ee11fa003b8018800ee138a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x3b8124800ee05ca003b8349800ee084e003b8219800ee09ae003b827b800ee0a02003b8265800ee074a003b8269800ee00c2003b84cd800ee003a003b8182800ee077a) (ReplayFast.packedGroup 0 0x3b847e800ee0062003b84e2800ee00b6003b8076800ee008e003b8010800ee0486))))
def a11 : List (Nat × Nat) := [(17,0x3641a507f03f41ac0c105b027c11603b), (21,0x6c834a0fe07e830417408a), (22,0xd285fc19c0cc064022c0f807603a81b80bc05a028013c06e02f), (23,0xd2853819c0cc06401b80bc054028013c05e007), (29,0x1b20d283f81f00c105b015809c03b)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x210016c090c005b02490016c1a4c005b04330016c135c005b04f70016c1404005b04cb0016c0e94005b04d30016c0184005b099b0016c0074005b03050016c0ef4005b09770016c0dc4005b04e30016c12240f01002b8005800ae11fa002b8018800ae138a002b802d800ae01da002b8023800ae0042002b8121800ae0492002b8172800ae0d26002b8213800ae0866002b826b800ae09ee002b8280800ae0996002b81d2800ae09a6002b8030800ae1336002b8264800ae10c6002b8183800ae07a2002b822f800ae003a002b831e800ae00ba002b8284800ae060a002b81de800ae134e002b8293800ae0806002b81cf800ae12ee002b843d800ae0f3e002b8015800b609e6002d8445800b609d2002d8268800b60a2a002d8016800ee06e2003b8271800ee09ca003b84f5800ee06de003b8244800ee034a003b81bb800ee0e5e003b82fd800ee0f52003b8281800ee0e6e003b80af8242a001708fd0005c00c4001709c50005c016c001700ed0005c011c001700210005c090c001702490005c0b94001706930005c109c001704330005c135c001704f70005c1404001704cb0005c0e94001704d30005c01840017099b0005c1324001703070005c0f440017063d0005c218c001709330005c117c0017001d0005c0174001703050005c0ef4001709a70005c100c0017039f0005c25dc001706ad0005c002c00770217001dc22ac0077087b001dc1e7c00770023001dc00ac007704f3001dc222c007704e9001dc134400770515001dc00b400770371001dc138c007709eb001dc0d0c0077036d001dc0554007701a502fd400b612ee002d824c8243a005700230015c23f4005700310015c27140057005b0015c03b4005709a70015c1e7c0057087b0015c011c005700210015c090c005702490015c1a4c005704270015c10cc005704d70015c13dc005705010015c132c005703a50015c134c005700610015c266c005704c90015c218c005703070015c0f440057045f0015c00740057063d0015c0c140057039f0015c13ec005705030015c136c005705050015c0ddc005706750015c1224005701a50015c0de4005702010015c11b40057051b02954008e11fa002380188008e138a0023802d8008e01da002384d38008e0f3e0023843d8008e0042002381728008e00c2002381838008e0806002381828008e073e002382198008e084e002381b18008e12fe0023826e8008e0932002382818008e0a2a0023827d8008e09e604e88005c002c004706ad0011c23f4004700310011c27140047005b0011c03b4004700470011c0084004702430011c0b94004706930011c109c004704330011c135c004704f70011c1404004704cb0011c0e94004704d30011c01840047099b0011c1324004703070011c0f440047063d0011c218c004709330011c117c004704430011c0074004709a70011c100c004703050011c0e7c0047072d0011c00ac004700230016c07f4005b02190016c1744005b087b0016c15ac005b079f0016c0a5c005b02110016c084c005b02a30016c169c005b04610016c00ec005b02e70016c0764005b002d001ec1284007b0369001ec0d8c007b04df001ec25fc007b035d001ec0ba4007b0499001ec23fc007b0515001ec17cc007b01a70065400ee037e003b8124800ee0ae6003b8250800ee03f6003b82ca800ee04ee003b812c800ee086a003b8417800ee1072003b81f38172a005b03070016c23f4005b04270016c100c005b05a70016c0b2c005b00310016c2714005b005b0016c03b4005b09a70016c1324005b03d10016c18f4005b08630016c24cc005b02190016c1e7c005b087b0016c07f4005b00470016c0084005b02430016c0924005b02e50016c1a4c005b04330016c135c005b04f70016c1404005b04cb0016c0e94005b04d30016c0184005b099b0016c117c005b001d0016c0174005b09770016c0c14005b02e70016c0764005b09b30016c1284005b00d50016c0694005b04050016c1714005b02c90016c180c005b06110016c0154005b06c90016c08040649002380158008e0d5a0023847e8008e0062002384e28008e00b6002380768008e008e002380108008e0486002381248008e05ca002383498008e084e002382198008e09ae0023827b8008e0a02002382658008e074a002382698008e00c2002384cd8008e0992002381838008e07a20023831e8008e10c6002384998008e003a002384d38008e12ee002382c38008e007a00238011800b605ce002d801d800b6005a004181a38010609b20041823780106101a004180c1801061366004180d2817e2005b02b50016c1ab4005b03010016c23f4005b00310016c2714005b005b0016c03b4005b00470016c0084005b02430016c0924005b02e50016c1a4c005b04270016c10cc005b04d70016c13dc005b05010016c132c005b03a50016c134c005b00610016c266c005b001d0016c0174005b03050016c0ef4005b05090016c1464005b050d0016c14a4005b039f0016c25dc005b002d0020c1474008306270020c1db40083054d0020c0694005d002d847e800b60062002d84e2800b600b6002d8076800b6008e002d8010800b60486002d8124800b605ca002d8349800b6084e002d8219800b609ae002d827b800b60a02002d8265800b6074a002d8269800b600c2002d84cd800b6003a002d802e800b6134e002d8183800b60806002d8016801060a36004181b88010606b6004182958010601fa004182368010606f200418481801060912004182f98010606ee0041808f801060a06004184db8010609f6080c8016c0b9c005b03cf0016c0ad4005b03050016c132c005b03bd0016c0e94005b09a70016c0c1c005b04030016c0f44005b039f0016c25dc005b076d0016c0554005b01a70016c0694005b002d0020c00bc008309b30020c060c008304cf0020c24240083079d0020c2034008304d10020c13ec008304670020c140c008309950020c02f4008303770020c214c008304890020c0e5c008304e30020c26740be5) (ReplayFast.packedGroup 3 0x3950020c03dc0083050b0020c1cdc008300bd0020c05f4008308550020c0e5c0083054f0315400ee042e003b810c800ee0486003b8124800ee05ca003b8182800ee077a003b81d2800ee12ee003b83c0800ee0912003b81bc800ee08da003b8344800ee0076004180d280106005e004184d9801060c1e0041801e80106015a0041826181342007b02e5001ec181c007b0885001ec115c007b00c10229400ee060a003b81de800ee074a003b84bb800ee1002003b8061800ee0bf2003b808f800ee09b6003b80c5800ee0ff205f28016c1324005b08fd0016c109c005b00310016c2714005b03070016c0f44005b005b0016c18f4005b08630016c24cc005b02170016c0864005b00ed0016c011c005b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x210016c090c005b02490016c0b94005b06930016c10cc005b04d70016c13dc005b05010016c132c005b03a50016c134c005b00610016c266c005b04430016c0074005b005d0016c00b40077003b0020c146c008303750020c0d4c0083035b0020c0d840083091f0020c14ac008301090020c047c0083046d0020c17cc008305f50020c0de40083) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x8fd0016c109c005b00310016c2714005b03070016c0f44005b005b0016c18f4005b08630016c24cc005b002b0016c085c005b02c50016c002c005b00ed0016c011c005b) (ReplayFast.packedGroup 0 0x16c1324005b))))))
def a12 : List (Nat × Nat) := [(5,0x1b20d283f81fa0c1), (17,0x3641a507f030413c04e), (21,0x3641a507f030413c04f), (22,0x3641a507f030409e00e), (30,0x358955029c0f106882440dc05e02a013c01c006)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4030020c0c140083039f0020c25dc008308570020c13ac008303230020c1b24008305150020c13ec008306ed0020c25340a05002380158008e11fa002382648008e0062002384e28008e00b6002380108008e002e002380238008e0d26002382138008e08660023826b8008e09ee002382808008e0996002381d28008e09a6002380308008e1336002380058008e09620023800e8008e00ba002384d38008e10f6002383478008e0f3e0023801d8008e126a002381728008e004600418225801060082004d818f8013601c203228020c21ec008304b10020c25dc008300710020c1c2c0083062f0020c18940083009f0020c0254008308d10020c021411e1002b847e800ae0992002b8018800ae138a002b802d800ae0042002b800b800ae008e002b8349800ae084e002b8219800ae09ae002b827b800ae0a02002b8265800ae074a002b8269800ae00c2002b84cd800ae0016002b8258800ae003a002b802e800ae134e002b84bb800ae12da002b8121800ae10f6002b8347800ae0f3e002b8465800ae126a002b8011800ae0896002b80158010600760041801f8010600e200418385801060c5e0041831280106012a0041847880106013e0041804282342007f0323001fc03940639003b847e800ee084e003b8219800ee09ae003b827b800ee0a02003b8265800ee074a003b8269800ee0992003b8018800ee138a003b802d800ee0042003b84d3800ee0f3e003b843d800ee0d26003b8030800ee1336003b8023800ee0016003b8258800ee0d1e003b800e800ee002e003b8465800ee126a003b8182800ee077a003b84bb800ee1302071a8015c090c005708fd0015c25b40057068f0015c008c005704270015c0c1c005703d10015c18f4005704750015c269c005704cb0015c1324005704030015c097c005701c10015c00ac00770267001dc12040077045d001dc00ec007f06d3001fc1f1c007f0291001fc176412f9003b820b800ee0836003b8486800ee051a05948015c090c005704270015c0c1c005703d10015c18f4005701c10015c00b4005700270015c16a40057025f0015c0b740057096d0015c1e7c0057068f0015c0b84005704750015c25dc0057027f0015c0a040057002b001dc0bf40077028d001dc1f1c007708d1001dc1654007705d9001dc0f5c007708cf02af400ae08ea002b8121800ae04be002b8213800ae060e002b81e8800ae0c7a002b813f800ae005a002b822e800ae0536002a8016c0704005b025f0016c090c005b04270016c0c1c005b03d10016c18f4005b04030016c176c005b05c30016c1754005b01cb0016c10b4005b04610016c0f5c005b03d50016c1b4c005b03f902ca400ae084e002b8183800ae07a2002b831e800ae0486002b823a800ae04be002b8140800ae0382002b8201800ae004e002b82d4800ae0b56002b81f2800ae0842002b8216800ae1066002b821a800ae044a002b82ec800ae0da6002b81fa815ba004f01c10013c097c004f02430013c0c1c004f04030013c0f44004f04270013c0ffc004f01c90013c1184004f042d0013c0fd4004f03f70013c18fc004f03db02e64008e0996002381d28008e134e0023847e8008e060e002382018008e084e002382d38008e119a03168010c109c004303070010c0f440043063d0010c11d4004304030010c1214004308930010c111c0043023b0010c225c004308e70010c24f40043044b0010c2384004302810010c09840043045d0010c0a74004308e30010c113c004300190010c1a04004301cd02d4400660806001981e880066090a001980de8006604520019821680066045a0450800bc002c002f04b1000bc0074002f08fd000bc109c002f0031000bc2714002f0307000bc0f44002f005b000bc18f4002f0061000bc0174002f0433000bc135c002f04f7000bc1404002f04cb000bc0e94002f04d3000bc0c14002f03bd000bc269c002f0403000bc0e7c002f0693000bc266c002f0047000bc0da4002f0363000bc1374002f0503000bc13ec002f04f3000bc13a4002f0515000bc1bb4002f08e5000bc0b94002f0249000bc090c12a1000b800e8002e11fa000b82138002e0062000b84e28002e060e000b81e88002e00b6000b831e8002e00c2000b802e8002e0866000b826b8002e09ee000b82808002e0996000b81d28002e09a6000b81828002e077a000b82648002e0d26000b82938002e0806000b81cf8002e12ee000b822f8002e10c6000b84998002e01da000b84cd8002e0042000b81728002e0492000b81218002e008e000b80058005e08ba0017800b8006606d2001982608006606c60019826f8006609ba001981b38006606ae001981ae8006612aa001980118006609a200198084800660912001982818006604320019810b8006606f20019827d8006609f20019827f800660186001982798006602f6001980d380066033e00198274800660be60019828a8006605d2001981ca8006601ee0019828780066091a00198270800660e8a001981038006603aa0019832b80066004e0019804d800660b2600198267800660c02001980df80066007e001980288006609220019829280066081a001982908006602ba0019809280066016a053e800bc109c002f04c9000bc23f4002f000b000bc1174002f02fd000bc00c4002f09c5000bc016c002f00ed000bc011c002f0021000bc090c002f0249000bc0b94002f0693000bc10cc002f04d7000bc13dc002f0501000bc132c002f03a5000bc134c002f0061000bc266c002f0307000bc0f44002f063d000bc218c002f0933000bc0074002f005d000bc0c14002f03bd000bc269c002f039f000bc00ac002f0217000bc00b4002f079d000bc005c0033080d000cc00640077054d001dc13ec007704fd001dc189c00770503001dc141400770377001dc122400770379001dc138c0077046d001dc04240077052b001dc146c00770953001dc26540077017b001dc069c007705f3001dc0e54007700f7001dc1544007704e1001dc1d1400770027001dc02f410a5) (ReplayFast.packedGroup 3 0x5048027c109c009f04330027c135c009f04f70027c1404009f04d30027c1424009f03070027c100c009f03050027c0e7c009f09770027c1a4c009f04e30027c1394009f03590027c0d7c009f04890027c0ddc009f05030027c13ec009f088b0027c2034009f04d10027c19d4009f00d504a54013605ca004d8213801360866004d826b8013609ee004d8280801360996004d81d28013609a6004d828480136060a004d81de80136134e004d847e801360d26004d829380136060e004d82018013607a2004d81cf8013612ee004d84ca8013609f6004d8279801361116004d84068013609d2004d8268801360a2a004d84328013606ee004d84db80136129e004d806a8013610f204e48020c0c1c0083))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x41826580106077a004181d280106134e0041847e80106073e004181838010608060041842b8010609de0041828b801060d260041821980106133e00418225801060082004d803880136009a00518027801460dda0051801b8014600660051828a80146087600518447801460196005182688014609f6005180d280146090e0051826d801460cea) (ReplayFast.packedGroup 0 0x10605ca0041825880106060a))))
def a13 : List (Nat × Nat) := [(5,0xd906941fc0c1), (11,0x1b20d283f819c04e), (12,0xee07583a41a00cf0648294122089), (16,0x6941ea0f1072033c122010), (17,0x1b20d283f813c028), (19,0x1a507883341920b0054828412208d), (21,0xd906941fc0cd), (22,0xd283c41c80cd06482a4140091), (29,0x1b20d283f813c050), (31,0x1c00c8056014409e02c), (32,0xd906941c00d106703301900c004882000fe06e02f013c05e028), (39,0x6941c80e006703301900ae03701900c005e02a013c06002f)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4181bc8010608da004180538010600da004183f98010606160041818480106084e004184ac801060d1200418157801060082004781698011e02be0047803e8011e0102004782628011e09c2004783118011e0c060047821e8011e05b2004781668011e0aba05c68020c1fcc008302af0020c25dc008308f10020c13640083008d0020c060c008300910020c188c0083084f0020c180c008302d50020c2104008302c90020c163c008305970020c0fc4085d003b83f9800ee08ea003b8005800ee0d26003b8293800ee060e003b81e8800ee12ee003b8213800ee060a003b83f5800ee088a003b80f0800ee0822003b8207800ee122e003b82be800ee09f6003b8263800ee0502003b8281800ee09a2003b8168800ee06ee003b8244800ee06f2003b8236800ee0a56003b828d800ee111a003b843c800ee10fa07748015c109c005704330015c135c005704f70015c1404005704d30015c1424005704430015c1fcc0057000b0015c0c1c005704030015c0f44005703050015c0e7c005709770015c18f4005708c70015c21ec0057002b001dc24d400770031001dc00ec008303770020c140c008304fb0020c1c94008304f30020c222c008306e90020c1b24008300210020c13a4008304d10020c1c2c008307470020c0de4008304e50020c1454008302d70020c1b54008307490478400ee0fe6003b8463800ee10f6003b8213800ee060e003b81e8800ee0c7a003b8221800ee12ee003b8244800ee0ea6003b83c3800ee06f2003b83e1800ee08da003b801b800ee032e003b84ac800ee0d12003b801c800ee0e4a08c2801cc25dc00730037001cc065c007305f9001cc17ec00730489001cc138c00730753001cc1e1c007307c3001cc038400730379001cc11b4007307f3001cc11d4007304fb001cc005c00730505001cc099c00730039001dc136400770155001dc1a1c007702ab001dc096c04fd0039817f800e6084e00398169800e6085200398478800e6030600398427800e60e8a0039841f800e6075e0039832a800e60c1200398440800e605be05aa801bc263c006f042904c8400ce08ea003384bb800ce12b200338469800ce0d1200338343800ce04ce00338155800ce04b6027e8018c0c1c006304030018c25dc006307e50018c241c0063047f0018c1dc4006304fb0018c1344006305030018c1fb4006303770018c065c006304890018c17ec006305f90018c0de4006307390018c1d6c0e25002b83f9800ae08ea002b8005800ae060e002b8201800ae060a002b81cf800ae12ee002b8349800ae084e002b8165800ae0072002b82d3800ae003a002b8281800ae002e002b81bb800ae0912002b81bc800ae09c6002b8236800ae11f2002b8295800ae01c2002b828d800ae0a0a002b8399800ae04d6002b8010800ae0046002b823f800ae09a2002b83f6800ae032e002b84ac800ae11a6002b819b800ae066a002b8155800ae04b6027e8011c25dc00470075036840086060e0021820180086060a002181cf8008612ee0021846182412003b0443000ec0c1c003b0403000ec0c14003b039f000ec25dc003b0433000ec109c003b04fb000ec13cc003b0905000ec1ba4003b04e9000ec1f3c003b0515034b4005e060a001781cf8005e12ee001783498005e0a060017826d8005e06ee001782448005e09c600178072823e2001704270005c10cc001704d70005c13dc001705010005c1a4c001708fd0005c1324001704cb0005c269c001703a50005c134c001700310005c2714001700610005c016c0017001d0005c002c002f04b1000bc0084002f099b000bc011c002f00170011c008c0057002b0019c231c006708c50019c1a3c1195002b8005800ae0962002b802e800ae0046002b803a800ae00560033847e800ce099200338018800ce138a0033802d800ce00420033800b800ce008e00338349800ce084e00338219800ce09ae0033827b800ce0a0200338265800ce074a00338269800ce00c2003384cd800ce003a00338182800ce077a003384d3800ce073e00338183800ce08060033842b800ce09de0033828b800ce05ca00338124800ce009e0033801d800ce09f600338281800ce09b6003381bb800ce0912003381bc800ce08da00338295800ce0a36003384ca800ce0dda0033801b800ce00660041828a801060876004180658010609a2004180d280106090e0884801dc23f4007709a7001dc132c007703a5001dc0c14007703bd001dc017400770061001dc132400770031001dc27140077005b001dc008400770693001dc109c00770433001dc135c007704f7001dc1404007704d3001dc266c00770047001dc005c0077002b001dc002c007704b1001dc008c00770075001dc09240077004f001dc007400770509001dc146400770307001dc100c0077039f001dc25dc007704f3001dc222c0077080d001dc13a4007704d1001dc1454007706ed001dc00ec008300d50020c036c008309f104e6400ee11fa003b84d3800ee0996003b81d2800ee060a003b81de800ee00ba003b8030800ee0992003b8018800ee138a003b802d800ee0042003b8349800ee084e003b8219800ee09ae003b827b800ee0a02003b8269800ee1336003b8023800ee002e003b8015800ee0016003b8258800ee0046003b803a800ee0492003b8027800ee060e003b8201800ee073e003b8279800ee09d2003b828a800ee0dda003b8406800ee05ca003b801d80106003a004184bb80106123e00418338826ca0047002b0011c23f4004704c90011c00c4004709c50011c016c004700210011c005c004700470011c1a4c004704270011c10cc004704d70011c13dc004705010011c132c004703a50011c134c004700610011c266c0047000b0011c12c40047001d0011c0174004705090011c269c004709770011c008c008308c70020c0924008300410026c146c009b03190026c14ac009b044b0026c11b4009b03250026c0de4009b00710026c1224009b06f90026c0ddc009b00d50026c140c009b091f0026c13ec1019) (ReplayFast.packedGroup 3 0xb0018c0c2c006303090018c10dc0063087b0018c0b8c0063003b0018c1fcc006303070018c100c006309770018c1a4c006304270018c0c14006304890018c00dc006303790018c029c006300d30018c065c0063046d0018c14ac0063051b0018c17ec006305f90018c0bfc006300470018c2564006306890018c0104006307e50018c241c006300310021c1d6c008702cb0021c1b0c0087084f0021c169c008700430026c2104009b02690026c188c009b02d9032a401060912004181bc8010610f6004182218010612ee00418020801360e4a08c28023c183c008f06070023c0ebc008f03b903a24010610f60041801b80106032e004184bb801060bf20041817f801060bf60041817d801060912))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1d828080076060e001d82018007607a2001d818280076073e001d84bb8007609a6001d80158007608aa001d844b800760062001d81bb800760a06001d827d80076003a002183928008609e600218482800860dd20021849a80086004200418274801060e16004181bc801060a2a004183a3801060f720041838d8010605ae08f08018c110c0063) (ReplayFast.packedGroup 1 0x760fe6001d8171800760886001d801d80076118e001d843d800760016001d8213800760866001d826b8007609ee))))
def a14 : List (Nat × Nat) := [(5,0x6c834a0fe), (11,0x197c34a0e006402000dc054027808003e00e), (14,0x1a507f034015c09104001b80bc054027810404000e), (17,0x1b30d284b81c806e02080bc05200e), (25,0xe826230d285f81e20e406803341920b004001fc0dc06402f01500a201f), (27,0x6b10d9869423c05e02a008003e00e), (28,0x1ac4c461b30d283f41c00d006002c012208003f81b80bc054027808003e00e), (29,0xd283f81ca0d0067030015c080037017804000e), (35,0xd6214e03d81dc0dc05e02a014009e00e)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3750024c09a40093001f0024c0b64009300a30024c0124009702c30025c025c009704610025c0d4c009703ed0025c1664009708430025c08240097082b032a401260a22004982468012607d6004981fd8012601fe0049829880126057a0598800fc0294003f000b000fc0c24003f04b1000fc204c003f0977000fc0c14003f061b000fc021c003f0083000fc19fc003f048d000fc2274003f02c3000fc042c003f000f000fc023c0a69001183f9800460fd6001181838004608060011822380046060a001181cf800460866001184458004609a20011844f800460f92001180528004600d600118032800460d260011828d800460a56001180058004609620011823a8004608b60011839280046084e0011826b8004609ee001182808004609e600118274800460a2a001183458004609a600118284800460a3200118286800460a52001184bb80046063200118364800460022001f80298007e036a001f800f8012606ea0049813d8012600aa0049802580126113a004980248015e1236005783098015e078a005781e381ad2009706930025c146c0097052b0025c002c009703070025c0f44009709770025c0b4c009706f10025c221c009702cd0025c0f340097004b002bc148c00af04cd002bc0a4c00af022d02e540156060a005581cf80156086600558183801560806005584458015609a20055844f801560f9200558032801560016005581848015608b6005582138015609e600558274801560a2a005584bb801560146005580318015600ae0055804e80156012a005584e98015612360055828880156091a0055844e8015607d60055807f8015600fe05308029c002c00a704b10029c0c1c00a704030029c0c1400a7039f0029c13a400a705150029c25dc00a707b90029c189400a70095044e4007e0022001f80328007e019e001f82368007e06f2001f83f98007e0606001f80db8007e036a001f828e8007e06ea001f812e8007e0506001f817b8007e04c6001f84e98007e0a46001f81e68007e0796001f83098007e0bd6001f80518007e013a001f804a8007e020a001f83b08007e0a22001f82468007e113a001f839b8007e07d6001f800f814c200a303050028c0e7c00a304330028c0c1c00a304030028c222c00a304d10028c241400a3089f0028c1f2400a3006b0028c116c00a304270028c135c00a304f70028c140400a304f30028c13a400a305150028c1a2c00a304d30028c142400a307eb0028c25dc00a307990028c1c3c0d91004d8349801360a36004d82958013612ee004d845d81caa008707250021c1fac008704270021c10cc008704d70021c13dc008705010021c0c1c008704030021c0c140087039f0021c13cc008704e90021c14540087068b0021c134c008705090021c14640087088b0021c13440087003b0021c2414008703d10021c25dc008706930021c1f340087074b0021c002c0087051b0021c0da40087052b0021c22ec008704870021c010c009b063d0026c247c009b00d50026c013400a304b10028c1ba400a300230028c1be40d91004d8005801360616004d837d8013605da004d83a5801360076004d84908257a008706930021c146c0087052b0021c11b4008703790021c1224008703070021c100c0087003b0021c0c140087039f0021c2414008704330021c222c008704d10021c1d2c008703690021c121c008707250021c1fac008704270021c135c008704f70021c1404008704f30021c13a4008705150021c1a2c008704d30021c1424008705190021c22ec0087000b0021c0c2c008706fb0021c0bb4008702ef0021c1fcc008700e90021c1c9c008709970021c248c008706e30021c0c0c12bd003b8183800ee0806003b81e8800ee0d26003b8219800ee084e003b84d3800ee08d2003b8185800ee0dba003b83b1800ee00760043828d8010e06e2004382958010e08da004381bc8010e0912004381bb8010e0a060043827d8010e0fd6004382798010e127e004382748010e1306096a801dc109c007709a7001dc0c2c00770763001dc0c1c007703d1001dc100c00770469001dc1b74007702c5001dc0c140077039f001dc11ac00770021001dc1f440077065f001dc12c4007702c7001dc257400770965001dc1fcc00770303001dc0a9c00770271001dc1fac00770445001dc078400770927001dc13ec007704c7001dc126c00770731001dc145400770503001dc135400770377001dc25d400770489001dc0de40077046d001dc1a1c0077003b0021c1afc008707c50021c045c008707bf0020c1114008303070020c0c14008301e10020c131c008304d10020c100c0083039f0020c249c008305150020c25840083096f0020c01ec0ee9003b84d3800ee0616003b8010800ee084e003b83b1800ee060e003b81e8800ee0806003b8234800ee0fa2003b8258800ee12ca003b83f5800ee09f6003b8281800ee060a003b80f0800ee088a003b8205800ee0812003b8235800ee0cbe003b8163800ee0fe6003b8138800ee058a003b826e800ee0cde003b813e81fc2006308fd0018c0c2c006303070018c0c14006301e10018c109c006304430018c15ec0063096304af400ae11fa002b8185800ae0042002b8154800ae060e002b8207800ae0822002b8182800ae03c2002b8222800ae08ea002b81e8800ae084e002b813f800ae050a002b8137800ae0b7e002b82bd811f2004303070010c100c004303d10010c11ec0fc5001d83f98007605c6001d818380076060a001d800e800860e0a0021843d80086118e002183f580086088a002180f08008609f60021824d800860a06002183fe8008606320021824780c92003b0443000ec1fcc003b02e3000ec002c003b0307000ec100c003b0305000ec0e7c003b0977000ec10cc003b003b000ec231c003b087b000ec0074004303890010c0e2c004303a10010c0e8c004304390010c1a2c0043036b0010c0cc40043088f0010c1344004305150010c21dc0043088d0010c1c2c004306170010c209c004306250010c015c0d99) (ReplayFast.packedGroup 4 0x9700a50025c01ac009707f30025c0c1c009704030025c1fac009704490025c11ac009704b10025c1c94009704270025c10cc009704d70025c13dc009705010025c0c140097039f0025c13cc009704e90025c14540097068b0025c134c009705090025c1464009709050025c25dc009700490025c1ecc009706430025c1f5c0097095b0025c1bf40097030b0025c1ed4009704c90025c132c009709450025c06dc009706a70025c1bd406cd004983f980126060e0049820180126060a004981cf80126084e004982198012609e600498274801260a2a004984bb8012606060049815280126114208fa8002c140c000b04fb0002c0c1c000b04030002c00ec000b03050002c0e7c000b09050002c109c000b04330002c13cc000b04e90002c1454000b00430002c204c000b09470002c12c4000b088b0002c1344000b08f30002c116c000b089f0002c1fcc000b06930002c1c94000b07eb0002c135c000b04f70002c1404000b068b0002c134c000b05090002c1464000b050d0002c14a4000b02ef0002c0f44000b09770002c002c000b051b0002c0c2c000b052b0002c11b4000b03790002c1224000b09d10002c1f24000b006b0002c0294000b00d10002c0134000b03690002c111c000b09cf0002c118c000b08890002c1d0c000b08830002c2404000b05070002c0144000b00110002c0b2c000b00050024c1e54009305a70024c06d40093))
def a15 : List (Nat × Nat) := [(2,0x34e06941fc0be04f82380fc061), (8,0x31106941fc0d106783000fc06f030814009a04901780a0040011), (14,0x6941fc0d0057024410006e027810404000e), (15,0x2d306942220fe06002400fc061028013407803001780a402200e), (16,0x1a507f82cc13e091), (21,0x6941fe0f107283841a009f), (24,0xd284001fe0e5070830415c09f), (29,0xd282bc13e07e), (32,0xd284401ca050020808002200e), (33,0x311069417c09f04882380fc061), (36,0x6220d285002020ff06000c0052020), (37,0x6220d284441fe0c005f02b813e08e03080c0052020), (38,0x38b869429c12e07f02b80fc05002780c005e00e), (40,0x74031106cc34a0ae0370140040011)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1b847a8006e0892001b80068006e0d12001b80da8006e00360043826a8010e061a004382738010e0a2a0043843b8010e00960043808c8010e0156004380218017e05ca005f83918017e061e005f83f08017e10ea09b88021c1354008703110021c1224008703790021c11b4008703070021c100c008707f30021c0034008706890021c1a4c0087052b0021c0c140087039f0021c215c008704ef0021c145c00870043002fc1d3400bf06bf01874012e09aa004b82588012e12ee004b83128012e1382004b804f81b1a003707d1000dc12c400370377000dc122400370379000dc11b400370307000dc100c003703d1000dc11ac0037065f000dc0b1c003707f3000dc003400370689000dc06d400370449000dc0014003704fb000dc1f3400370305000dc0e7c00370977000dc109c0037098b000dc012c00370057000dc1454003704e7000dc1a2c003704d1000dc01740037001b002fc137400bf0173002fc045c00bf011b002fc047400bf0889002fc220c00bf07d7002fc141400bf04db002fc12a400bf02a7002fc042400bf04c9002fc1a1c00bf0309002fc03f400bf06b7002fc25c400bf0077002fc01e40ee1005d82738017609a2005d825880176036a005d818280176073e005d8183801760806005d82138017611ea005d84bb801760f82005d800380176022e005d83548017612de005d803b8017600f60770802bc1fcc00af04b1002bc0c1c00af0403002bc25dc00af085d002bc18bc00af0625002bc027c00af0099002bc1b3c00af04fd002bc022400af095b002bc0a9c0d0d004b81bb8012e0912004b81bc8012e08da004b81838012e0806004b83f98012e001a004b83448012e036a004b83498012e0a56004b81778012e0a4e004b81828012e073e004b82138012e11ea004b81e88012e12ee004b82198012e0232004b80528012e0156004b806d8012e0036004b828a8012e09d2004b842e8012e09ea004b80218012e09ba004b83f08012e10ea004b82ff8012e0bce004b83e18012e0cc2004b821c81342008707f30021c100c008704490021c0f44008708890021c220c008707d70021c141400870673026d4006e06ee001b82448006e06f2001b82368006e060e001b82018006e0fe6001b80068006e0d12001b82248006e07a2001b83498006e0d16001b80038006e09ba001b84448006e1106001b83eb8006e0a0a001b844a8136a000f068b0003c1afc000f05f50003c1d440bdd00058183800160806000581e88001608d60005832f80016058e000583f9800160fa200058258800160f9a000581bb800160912000581bc8001608da0005818280016073e000584bb80016086600058213800160fd600058279800161116000584828001611e60005837480016001a000582748001609a2000584c5800160d120005828a800160f92000580da80016014a08a08000c00ec000303070000c100c000303d10000c0c140003039f0000c25dc000304330000c109c000305030000c13ec000307eb0000c13cc0003088b0000c2414000304e90000c1344000305150000c010c000308130000c23cc000307f30000c251c0003089f0000c12c4000300050000c11ac000304490000c197c0003004b0000c1f24000302e50000c03c4000300eb0000c2744000307230000c0d74000300530000c0004000f02cb0003c169c000f026b0003c0034000f03670003c006c000f000704504006e08d6001b82588006e0fe6001b83458006e0a22001b82468006e07d6001b81fd8006e010e001b82cc8006e057a001b833c8006e0202001b807d8006e06ca001b82708006e054e001b81438166a000f03070003c100c000f03d10003c197c000f04270003c0b0c000f0007000dc1184003703ed02cc400360892000d815281bf2000f02c10003c0b0c000f02ef0003c0d9c000f00a10003c0434000f05370003c0adc000f00070006c1334001b08490006c0fa4001b083502d5400060fd6000183f980006060a000181cf80006086600018183800060806000184458000609a20001844f800060f92000184e8800060912000181bc8000601d6000182248000608d600018172800060e460001807a8000606ae000180788000606ba000181e8800060cbe000182588000608ea0001822d80006084e000182798000609d20001828a800060e4a000184bb8000609da000183648000604be0001836d80006015600018054800060322000184a58000600aa0001815380006054a000181b28000606ce0001804f800060012000181408000603da00018000800360586000d808680036001a001b829b8006e08c2001b81608006e07da05988000c0bbc000305110000c1234000303eb0000c0fec000301010000c022c000305990000c0af4000305330000c0004003704cf000dc0f64003701db000dc15bc0da50009825880026013e0009822d800260fe600098349800260a4e000984bb8002605ee00098132800260a4a000981e68002607920009830c800260c260009830f800260036000980048015e001a005780878015e08ae005782888015e091a005781c08015e07d600578045819ea00ab0307002ac100c00ab0449002ac11ac00ab0475002ac109c00ab07b3002ac166c00ab0285002ac0c2c00ab08d502644014e060e005382018014e0892005382358014e0606005384a28014e0dfa03668025c1fcc009704270025c10cc009704d70025c13dc009705010025c0c1c009704030025c0c140097039f0025c13ec009704f30025c13a4009705150025c1a2c009704d30025c1424009709050025c1fac0097006b0025c02940097004b0029c1b2400a700550029c0c0c00a707d7002940156084e005582198015609f6005582798015609da005582258015608d60055825880156060e0055820180156060a005581cf8015609d20055828a8015609ae005584bb801560f72005583128015609fe005583de81c1a00a703070029c100c00a704490029c11ac00a709770029c0c0c00a709450029c1bf400a703670029c1a240df1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x3790002c11b4000b052b0002c146c000b046b0002c1f44000b07cd0002c197c000b04b10002c0b1c000b07f30002c00140037001b0021c23f4008704450021c0784008704110021c103c008709170021c16fc008704c70021c1344008704d50021c01dc0087045b0021c010c00c300410030c01ac00c300a50030c017c00c302f90030c21e400c306b903ba4017e0fe6005f823a8017e12ee005f83f78017e060602828021c0b14008700eb0021c25d40087026d026e4006e000a001b827d8006e060e001b82018006e07a2001b82358006e0cbe001b81638006e0fe6001b83e88006e0962001b83e68006e06ee001b82448006e06f2001b82368006e0d26001b82938006e060a001b81cf8006e084e) (ReplayFast.packedGroup 2 0x5834980016084e000583f58001611fa0005827d800160616000582818001606ee000582448001606f200058236800160a560005828d8001604420005810f813120003003b0000c1a4c000305270000c0c1c000304030000c0f44000309770000c109c000303050000c0004000b03770002c1224000b))))
def a16 : List (Nat × Nat) := [(0,0x34a0be04f82380fc061), (2,0x1a507282fc13e07e), (3,0x6b12d3058010007d030814009e020), (4,0x1c0cb4c5540d285f025c12c076839019a0c004001f40f206f03201840a203001780b4040011), (6,0x3fc1fa0f1072037817c0a2), (37,0x1a50a0030012008003e80c0040010), (41,0x6941fe0f1072033817c0ae04f82040c204e), (42,0x34a10007f83c41d00e4068033417c09f), (43,0x741311974434a14007f839018009f04001f4040011), (46,0x6b12d306942800c005702400fa061028013c040011), (47,0x31186cc34a14007f83b81d80e806f030017c0b005602a0060020)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x382018000e0892000382358000e0a4e000381e88000e060a000381cf8000e0866000380428000e00060015827a8005608fe001582748005609a20015828a800560f8a001584b9800560d7e001583898005609ba001581d580056074e0015844480056110600158318800560a0a0015826d80056025200158091800560cd2001583b8800560ca20015809681dda000700010001c1a4c000703770001c1224000703790001c11b40007052b0001c146c0007021b0001c12c4000702210001c1364000700850001c087c000704270001c13140007030b0001c132c0007003b0001c0014000707f30001c13240007001b0001c2624000700ab0001c0294000701190001c05c4000703070001c262c000702bb0001c13f4000704fb0001c0c14000703bd0001c0e94000704030001c11240007046b0001c0b140007039f0001c215c000704ef0001c145c000708f50001c0f44000700430001c1f04000707e10001c116c000700150001c004c000700590001c2224000708830001c13440007054b0001c1414000704db0001c139c000700fd0001c14540007042b0001c1794000706330001c042c000703ad0001c1bdc000706cf0001c144c0007043b0001c0254000703eb0001c000c0cf5004381bb8010e0912004381bc8010e0fe6004383498010e0a4e004381838010e0806004381e88010e12ee004384a08010e11820043826e8010e1112004384418010e0a0a004384c68136a00370945000dc06dc0d4d) (ReplayFast.packedGroup 3 0x536800ac0464002b0377000ac1fcc002b02ef000ac0c1c002b0403000ac0f44002b0305000ac0e7c002b0433000ac109c002b04f5000ac13a4002b0515000ac001c002b04dd000ac2224002b0883000ac1414002b04db000ac264c002b0109000ac1794002b03a7000ac03fc002b0713000ac1234002b03b7000ac0b0c002b000f029b4000e0002000383498000e06ee000382448000e06f2000382368000e0a560003828d8000e043e0003810d8000e0442000382138000e098a000381858000e09960003801d8000e000a000383f98000e0962000382648000e0036000384c48000e0152000380528000e0232000380b88000e060e000384c58000e05760003827e8000e09b20003827d8000e074a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x381d28000e0806000382248000e08d6000381cf8000e11ea000381e88000e13120003808c8000e014a000380558000e0006000f83538003e0132000f800a8003e0086000f83f08003e0026000f802c8003e1112000f84418003e0a0a000f826d8003e0212000f82f28003e074e000f807f8003e0e8a000f83cb8003e076e000f81618003e001e) (ReplayFast.packedGroup 1 0x3810f8000e09fa000381108000e09b20003827d8000e00760003810d8000e0962000382138000e098a000381858000e0992000382658000e0036000381828000e077a))))
def a17 : List (Nat × Nat) := [(1,0x1d04d6269d31186941fe0f107202fc14a09f04802380fc06102800c0040011), (13,0x3a086941fe0f5078839015c09f04081d40c2041)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1278 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1278 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1278 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1278 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1278 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1278 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1278 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1278 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1278 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1278 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1278 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1278 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1278 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1278 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1278 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1278 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1278 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1278 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1278 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1278 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1278 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1278 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1278 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1278 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1278 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1278 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1278 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1278 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1278 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1278 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<1278 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<1278 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<1278 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<1278 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<1278 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<1278 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<1278 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<1278 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<1278 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<1278 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<1278 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<1278 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<1278 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<1278 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<1278 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<1278 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<1278 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<1278 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<1278 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<1278 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<1278 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<1278 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<1278 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<1278 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<1278 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<1278 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<1278 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<1278 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<1278 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<1278 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<1278 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 64, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<1278 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg62 : ∀ i : Fin 64, outRef (3968+i.val)%2≠0 → outRef (3968+i.val)/2<1278 ∧ newAt (outRef (3968+i.val)/2)=(3968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg63 : ∀ i : Fin 64, outRef (4032+i.val)%2≠0 → outRef (4032+i.val)/2<1278 ∧ newAt (outRef (4032+i.val)/2)=(4032+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg64 : ∀ i : Fin 31, outRef (4096+i.val)%2≠0 → outRef (4096+i.val)/2<1278 ∧ newAt (outRef (4096+i.val)/2)=(4096+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<4127) : outRef i%2≠0 → outRef i/2<1278 ∧ newAt (outRef i/2)=i := by
  by_cases he0_32 : i<2048
  · by_cases he0_16 : i<1024
    · by_cases he0_8 : i<512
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
            · have h := routePg7 ⟨i-448,by omega⟩
              rw [show 448+(i-448)=i by omega] at h
              exact h
      · by_cases he8_12 : i<768
        · by_cases he8_10 : i<640
          · by_cases he8_9 : i<576
            · have h := routePg8 ⟨i-512,by omega⟩
              rw [show 512+(i-512)=i by omega] at h
              exact h
            · have h := routePg9 ⟨i-576,by omega⟩
              rw [show 576+(i-576)=i by omega] at h
              exact h
          · by_cases he10_11 : i<704
            · have h := routePg10 ⟨i-640,by omega⟩
              rw [show 640+(i-640)=i by omega] at h
              exact h
            · have h := routePg11 ⟨i-704,by omega⟩
              rw [show 704+(i-704)=i by omega] at h
              exact h
        · by_cases he12_14 : i<896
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
            · have h := routePg15 ⟨i-960,by omega⟩
              rw [show 960+(i-960)=i by omega] at h
              exact h
    · by_cases he16_24 : i<1536
      · by_cases he16_20 : i<1280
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
        · by_cases he20_22 : i<1408
          · by_cases he20_21 : i<1344
            · have h := routePg20 ⟨i-1280,by omega⟩
              rw [show 1280+(i-1280)=i by omega] at h
              exact h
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
      · by_cases he24_28 : i<1792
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
            · have h := routePg27 ⟨i-1728,by omega⟩
              rw [show 1728+(i-1728)=i by omega] at h
              exact h
        · by_cases he28_30 : i<1920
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
            · have h := routePg31 ⟨i-1984,by omega⟩
              rw [show 1984+(i-1984)=i by omega] at h
              exact h
  · by_cases he32_48 : i<3072
    · by_cases he32_40 : i<2560
      · by_cases he32_36 : i<2304
        · by_cases he32_34 : i<2176
          · by_cases he32_33 : i<2112
            · have h := routePg32 ⟨i-2048,by omega⟩
              rw [show 2048+(i-2048)=i by omega] at h
              exact h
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
      · by_cases he40_44 : i<2816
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
    · by_cases he48_56 : i<3584
      · by_cases he48_52 : i<3328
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
        · by_cases he52_54 : i<3456
          · by_cases he52_53 : i<3392
            · have h := routePg52 ⟨i-3328,by omega⟩
              rw [show 3328+(i-3328)=i by omega] at h
              exact h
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
      · by_cases he56_60 : i<3840
        · by_cases he56_58 : i<3712
          · by_cases he56_57 : i<3648
            · have h := routePg56 ⟨i-3584,by omega⟩
              rw [show 3584+(i-3584)=i by omega] at h
              exact h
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
        · by_cases he60_62 : i<3968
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

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<4127 → wantedMask (newAt (0+i.val))=get4 s18 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<4127 → wantedMask (newAt (64+i.val))=get4 s18 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<4127 → wantedMask (newAt (128+i.val))=get4 s18 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<4127 → wantedMask (newAt (192+i.val))=get4 s18 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<4127 → wantedMask (newAt (256+i.val))=get4 s18 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<4127 → wantedMask (newAt (320+i.val))=get4 s18 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<4127 → wantedMask (newAt (384+i.val))=get4 s18 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<4127 → wantedMask (newAt (448+i.val))=get4 s18 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<4127 → wantedMask (newAt (512+i.val))=get4 s18 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<4127 → wantedMask (newAt (576+i.val))=get4 s18 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<4127 → wantedMask (newAt (640+i.val))=get4 s18 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<4127 → wantedMask (newAt (704+i.val))=get4 s18 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<4127 → wantedMask (newAt (768+i.val))=get4 s18 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<4127 → wantedMask (newAt (832+i.val))=get4 s18 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<4127 → wantedMask (newAt (896+i.val))=get4 s18 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<4127 → wantedMask (newAt (960+i.val))=get4 s18 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<4127 → wantedMask (newAt (1024+i.val))=get4 s18 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<4127 → wantedMask (newAt (1088+i.val))=get4 s18 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<4127 → wantedMask (newAt (1152+i.val))=get4 s18 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 62, newAt (1216+i.val)<4127 → wantedMask (newAt (1216+i.val))=get4 s18 (1216+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1278) : newAt i<4127 → wantedMask (newAt i)=get4 s18 i := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
