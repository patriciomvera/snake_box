import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
  let v : Nat := (if page < 12 then (if page < 6 then (if page < 3 then (if page < 1 then 0x39c4e5f13dc24439f8e7004c44cc04c04cb132856203d455e1574e5d14f84c602ac0aa12f4069019c4f213404c911982b80ce42940df029b0f1c2a80cd8379397036403b435d0d7030601742fb017024908c8224088422004a4127049012303540d4034c0a402880a10280041010003f else (if page < 2 then 0x1c406f1d087413ab4ea73a6ce9039d0e62108c463119068f1a403e617803d319e43db17643de177059c18f05961aa43811660ea63a68e8f3a04e730db05650d9c623158c344150833c19d05413a64e8e3a00e72398030e13f8309187c4fb18682d314fc5940b405d114e458b3a34e7f else 0x3ae4ea03a5460118447ee22e489f22b85e517b47d417bc7d617905f21f5c59f16905441de47783b34ec83b08eb83ac0eaa3a7ce943a18e7839984781f947ca0fd07cc0e243841e987a50e1c8430d343481dd88311dd02e40b747721e782e21ef87701e70ec73a78e7703f40fb1dfc77e)) else (if page < 4 then 0x2ec4b7727a49e8279cb6a2d3cb3c288ca262a60af92bc89e12778a622a6ca9a28b8a29273070b1c3071121b870d1c487171c387131c608721c648732464eda3b5ced13af0eb43ab0ea33a60e8a39f0e6a22eced93b586b11acc6b421288ac3b54eba1a046831a0068420e089b3b50ec9 else (if page < 5 then 0x2ef8cc5331cd212e74caf2e5cd2832a8d3f2e68d2634f8b7a347cb7c324cb7e3470c92346cd1d18a8d152d38ca73364b4533bcb043230aab31b0c6b3304a733308cbe29bccbd28ecc6a28e8c6428e0c6227ccc9027c89f1321c9f03218c711380c652cecb1e2fc8b232e3cbf12edca69 else 0x2e84ba42e80dce3734ba23820df92d78b582d5cdcb2d6cb5a3788dc82d74b5c37b0b563728b593780b0c37509fa27e4dbb305871f1c6c71c1c747291c787251c9cc2a354cc063020c043028cfb2ffcd433014cf635a0c0733e0d402f78ce034b0cdb358cbdb3370d2a2ef0cc62ee8d24))) else (if page < 9 then (if page < 7 then 0x4f010002d0d97366ce2a3670e2b3944d9d389cd7335c8d743524d4b3520d4c3844e4234c0d2f34c4e3834148d123348d0233c8ce23948ee23ac8ec37e88e823b48f43434dfd23c08f233f8d0337ccd003900ce3339cdea3398de93920cb232dcdd132d0e3332d4e3d3850be22f98be1 else (if page < 8 then 0x125839f09fc27e09f427909dc27409cc27209b826b0a38266219c7b51a8c66e14b84ab343c617317c4bc24f8934249c91d24288bf22cc8a22224878217885321008391ff07dd1e2077c1d406e41b146b51a58685190c61317e05a715a854c14144ac11fc40a0e283720d383150bb025a else 0xe0034a03980d7034805401480663be4ef83bd0ef3247890f23f88662194863209082220787b41ecc7b21eb87ac1e2c78a1e247621d7075a1d6469e1a685c117005bf16e85b716c85ae15ec57915e0576149852514884aa24844a912a04a712844a0127c49e1a9049b1268582126052f)) else (if page < 10 then 0x2984a602968a5729509f527a89e327809dd27409ce272c9c726b89a9269c9ef27489a826988fc23e85691e1c8aa22985041d3c5031d384dd136c4a5128c4a20dc436e1e1037021187830dbc8441e083140c4474c0c4c8340c4883320c081d206c81c206863d1264497125449404bc386 else (if page < 11 then 0x2afc9bd24fcd342b64d4234c8d9f25a4ccd3774ccc392cccb376ce49391cc9b3264dc031e8c7e36bcc7d36b8e3731f0dad38fce322e08dbf2e04e0b36f8b803824dbd381cd173458c523144c502f7caa72a98aa42ed8aa12e78a3628ccb6f28c09af2f689ac2e649ab2e38a7529aca63 else 0x14ec8d6312ccab25b45cc259c96f23d423b3be820725b0c0f25ac798360cdee3038c0d3068def3894985261c99725ec9060894642009497c2bb4a0c3120c322318686328cc4e3130ce530e44a4305472c1ea8c1d28c432820a8c7f35e0a322848d0e18a4c4d04581191910d2b2838c0c)))) else (if page < 18 then (if page < 15 then (if page < 13 then 0x21b086d203c7ba1eec76a18c85860a3c29036507062064ee400bc0c53274d1018507691ee4da636a463a1c1497025d4972230c8c1027c95a2b809552a4023630f4a102c749440034467127085626c8ba629fc68d20a06a529787c1236c79704685330ca4d5022389733bd48c5092c96a else (if page < 14 then 0x380cb8b2e28db22fbc9bc26cc9c02704bcf33c86150c6031912cc10704240830200081031c03300d08f723e088f21ec87a24c488012444900c983270c943770de03320cccef720bcef61dac7993bc479a3bc86713bc06a63bbc5a83bb86303bb45313bb05843baceea3ba4ee739408d5 else 0xa0a8f2860aef285ca8a04709fd2714ac72b84ada0258ca02a38a932a44a8027fc55730c05590478d4f3210cd22b74c803630d882d84ac12b0cb652844b642814c203084d5235e4c222a10d8a35f0e1c2c4ce1331784ed2fa8cb81bfc7041c04a892e24b870984cea30089be34e8d3b)) else (if page < 16 then 0x78010f078c2ef08346d8083021107843510d4018501ec07405f02ed1b446d41b5c44e113444a040c077112c94113942f012bca222680d8b2b08ba53064baa27f0adf35b09d41bf4b672bb8af02870cb92b00a873890d892ea4b622d8cb662eb0a032800c822fb4ce82f24c5d1c00c5a else (if page < 17 then 0xac02b117081f406201dd0ab81cf073839e25e403d1ec028c257499f0680062255c98a2f1c9930a2432f3494945168867e0ec00e9348cacf34789a32604913276499e17109ed3534c141c54a822cdcad02b34076153c34f20e8689109c42c10cc5fa04304b121306ba21501df07d44e3 else 0x8f05b808fc51c10202300888d6010a48d4110816d11a05d306981b40b583b92b287cf215c4062874e3007bc50c141cb3614382671fd8c4223903c1072888c1f1818f0b202e811b45f311bc5f107e4a130fe09942404995248882b0554925245c42d2c144181bb86f21bc441d16b40dd))) else (if page < 21 then (if page < 19 then 0x38ecd121d185bb0ee0659067c1c70fecad3114c445075c25d095c2470ef44220ef8e31334085b097024e092075b1398b340a741b60ff050b16384472fe827810e01b1289c4462ca88152034bf0067464d06a01cd20b0abd06b886b07a888b2b5c2352d206c608e423d2ccc1db06488a1 else (if page < 20 then 0x30484d622288a317acc3f1f483b5386cd351f6854a2408ede12744ae31507033840bad0d5884120483552768bb93614d842f1884b2ee0be42f80de42f94dd837f8e002eb8a492934dd92f34bce3818d5c383ce0235c05371f7c32409586d51b5825924a4208206045d09481ab2d18d20 else 0x35c4d4523487e7313c7942140c7b344441004f418e237c989123c28d102443a2cb825b121c7d9231c65a1d7470a1938aba300cbf5110097e19243231b0843007fc1451210088072049317c0ee831644a63694d1834d8d2e25804362534282258c3b4072c3b307e85d210dc9822308bd2)) else (if page < 22 then 0x11ec4322b8874408ac45007001bf06e47d121746e61ef0b220714bf92fdc1d933d0b4413686970ee843e107c6e9074041e08104201f382012644bfe1c1c933064493b24e8e3a31e41520c043071fe094b172c1c435ac19c05fc6c72d2c8c819542bc12b482d00385c71208852213ce12 else (if page < 23 then 0x35d47ea35a81b737ace2f00042c40d04e593654cff1f8c7de06886e711442e90b5c1a30694b4c0fdc48038e425e396044806e83c210ac1a10818b4a24ac92a1534c0b1c681d1085c1c1395c5cf2d483d2393c2450980118205887d152c26304f821c1798c1b333cb1a07c83b7216485c else 0xefe180cd6d)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 12 then (if page < 6 then (if page < 3 then (if page < 1 then 0x2af04ad2b303b51298f2017985cb1794105394c1d40ad40520808c370c7846a17a48e2111810f01b02b81c6c62311dc4c013103a5131c47c3c803d912d84b224944a909944c211acbe7099cf2010e4f2000004ac0ab4d680a584c51a282b40998a35026ce7b0b18ae712a810705c003c else (if page < 2 then 0x170c5fe06fcf203c80f200f607bf2898b723c8029e3c804b726a0f203c80f203c80f203c80f203c80f203c80f203c808733c80f203c80f203c80f2010e844e1cb824c2e1c9663c80b743c80f203c80f203c80f203c8030b263c1c22a083cc196cf203c80f202140f20183843513042db else 0x4ecab120ac5123c80f2026a8f203c803cb109082307647ef3c805fa3c80f203c80f202aa8d8a23e4a6e23f8f203c80f203c80f203c80f203c80a6a317446d3c809950cd46da3568b7b26b4f2021001993534f203c80f203c80f200e54f203c80f203c803ad3c807dc2d2c8751cb4f20)) else (if page < 4 then 0x3c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f20062cf200634af53c80f0025c8f202d9c9a90cd87231fb86b73c80a8b01acf203c80f203c80f203c80f201c107173c80f200804f2012ac8742688aa73c801c03c80f203c809a70a5413a else (if page < 5 then 0x3c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f20 else 0x3c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f20))) else (if page < 9 then (if page < 7 then 0x3c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f20 else (if page < 8 then 0x3c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f20 else 0x3c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f20)) else (if page < 10 then 0x3c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f20 else (if page < 11 then 0x3c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f20 else 0x3c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f20)))) else (if page < 18 then (if page < 15 then (if page < 13 then 0x3c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f20 else (if page < 14 then 0x3c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f20 else 0x3c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f20)) else (if page < 16 then 0x3c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f20 else (if page < 17 then 0x3c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f20 else 0x3c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f20))) else (if page < 21 then (if page < 19 then 0x3c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f20 else (if page < 20 then 0x3c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f20 else 0x3c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f20)) else (if page < 22 then 0x3c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80b663c80f203c80f203c80f203c80f20 else (if page < 23 then 0x3c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f203c80f20 else 0xf203c80f20)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 12 then (if page < 6 then (if page < 3 then (if page < 1 then (0x25e11f978447780bc056027bc056027007cb42532d08fe202d0128037d01880b404b680ac04a00df405a02b012e202d0158097580ec05e02bec05e02b005eb01780b4057d80bc05a02b948446080e4062029d20310148097101480940134809c04a009c4052027012ee02f013801ef014809c00fb80bc052027a503280b404b4a0650148096040c2041010e102080840238408202100cc101080640238408202100ec101080740238408202100fc1010807c0230404201f00cc1010807c03b1f088db01d807c037d807c03600bb601f00e806fb00f80740375c06e01f00bee01f00b801f700f806402ff00c805c00fbc09e02f007cf017807c01f3c05e011007cf00f804401f7807c02200fa204d0088036680b402200d9a01d0088036d00e804401b3402200d005da011006802fa011006802e8812402200992029008802648064022009a4032011004c9008802400f48044012007c8044012007,0xad60ac00aaa0a7c0a4f0a390a2309f609c9099c096f0942091408e708b9088c08760848081a07ed07c0079307660739070c06dd06ae067f0651062305f505c70599056b053d050f04e104cb049d04700442041503e703ba038d03610333030502d702a9027c024e022001f201c50197016a013e011000e200b400870059002c0000) else (if page < 2 then (0x33813c08e007ce049023801f3813c092047ae04f024811e8213ba084de8212fa084b68211fa084468008002080f8078038018008304082039010e0810407a021c102080f40738204101f80e7f810407e01ffe04101f80be080fc05e01ffe04101f80de080fc06e01f8203f01b80be080fc07601f8203f01d80bfe810407a02dfa04101e80d6080f406a02dfa04101e80ee080f407601d8203d01d80b6761379d84be7612d9d84a67611ff603b019806fd80ec06602bec06602b00dfb01e80ec067e80ec06602bf204101c8067c8104072029e406e02900cf902080e406f04072037014cdc25f37096cdc2533708fcdc223dc06e03300bf701b80cc04fb80cc04e017ee03901b80cf901b80cc04f6603701a80cf88104062011e204101880a78810406202de203101780478810406202f8203101780a6080c405e02d9784b65e129,0xa0609d809aa097c094e09380922090c08f608e008ca08660837080807d907aa077c074e072006f206c406960668063a060c05de05b0058205540526051004fa04e404ce04b8048a045c042f040103d403a60378034b031d02ef02d902c302ad029702810253022501f801ca019d016e0140011200e400b60088005a002c00160000) else (0x5c428371097dc425b7007802000e206e0360140061e207103780c7c40e206f028f882040e206ff103881bc0d3e207103781b7f81bc09e02ffe06f03380bff81bc0ce04ffe06f03580bff81bc0d604fe206f02780bff81c40de02ffe071037813f881b409a02dfa07103680b7881a4092029f20690338127881a40ce049b0853ec214db08526c2141b084eec2137b084bec212db084a6c211fb08447081740b2021c205d02c8147f817c0ae04fbe05b027807ff817c0b604ffa06102e80770817409a01dfa06102e8137e81740b604dc205d02d8077e81840ba05bf206102c806708164092019f206102c8127c81840b2057c205902b8127881840a2011e20510248047881840a2049e206102881378814409e011e2061028813f8814409e049e205102781369e14da784be9e11fd604d025802e7813409600bd604f026812ed813c09a04b,0xa230a0d09f709e1097d094e091f08f008c1089208640836080807da07ac077e0750072206f406c60698066a063c0626061005fa05e405ce05b805a2058c05760560054a051c04ee04c0049204640436040803da03ac037e0350032202f402c60298026a023c020e01e001b201840156012800fa00e400ce00b8008a005c002e0000))) else (if page < 4 then (0x5d827c13a09bd705b827c12fae09f04b821edc13e097043db826412e087b704f826412fe20d10588247841a20a1048e8824411a089d1048823c113a209104782374419e091047d0827c12208fcf057823c10f5e09f047821f3c15e08f045e6827412208dad04e824411b920a90488226a4132091044d48264112087810388184083020790308106040f2071020c081e40e20618103e81840830207d0388106040fa079020c081fc0c20418103f81c40830207f03c8106040fe079030c081fc0fa0418103f81f40c30207f03e81e6fe171bf8586fe14fbf8506fe13bbf84defe12fbf84b6fe129bf847efe111fe07b03b81befa171be8587f81ec0b603bfe07b03580eff81f40f603bfe07d03d816ff81f40f606bbc8586f2141fe07702b80dff81dc0ce037f207702b80dff81e40ee037fe07903b815ff81e40ee067b88586e214d,0xa0b09dc09ad097e094f092008f108c2089308640835080607d707a80779074a071b06ec06bd068e065f0630060105d205a305740545051604e704b80489045a042b03fc03cd039e03880372035c03460330031a030402ee02d802c202ac027e02680252022401f601c8019a016c01560140011200e400b60088005a002c00160000) else (if page < 5 then (0xbf05d82cc1377e0bb05982afec17a0bb055df82f41760b3f906082e4133f20c105c82a7041720a904cfc83041720b5c105c82d4153f20c105c82df041720b704ce082e416e0b5c105f82e416fee0b7053825fdc17e0b7059df82dc166097bf05b82cc14fee0b905b825fdc1720b7059dc82dc1660a7bf05c82dc1677e0bb05b82cedc16a0b3019dd82dc16a0b3f106082c4123e20c105882a7c41820b1056f882c415e091f106082c415f5e0ab053823efc15e0ab053f682b414a08ded05682ac14b7a0ad0558296fc1760af055f582bc15608beb05d82bc157d60af05682aebc15a0ab045dd82bc15a0abe90548294113d20b90548296e41520a5044f482a414e0a5a90538294113720a905382979c15e0a7043f382dc15e0a7b7057829c10f6e0a9053821f9c15e0a9053d782a414e087b705782a414fca0b50568297941520a5012da82b41520a5e10608284123820a104c8247841820a104fe0828413e091c1050827c133820bf050827efc17609f04ddd827c13608b,0xbc00b910b620b330b040ad50aa60a770a480a1909ea09bb098c095d092e08ff08d008a108720843081407e507b607870758072906fa06cb069c066d063e060f05e005b105820553052404f504c6049704680439040a03db03ac037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000) else (0x7c8364192099f90708364133c20d90648267e41c20d9064fc83641ae0c9e106c835c133f20e106c835e020f10708347c41c20d1048f88344192091e10688324123e20e10688327c41a20cd048f0834419a091f1070834419be20d10668327c41a20cf048f0834419e091f1070834419fa20cf0648247c41a20cf064e8833c19a091f1068833c19b9e0cb063823fac19e0cd065f3833c18e087d7067831c10fce0d7067831e000c105f02f01700b00504041820a1020e082c4142041c105c8284083820bd0508106020c105f81070417e0a1020e082fc172041c105f82f4083820bf05e82870417e0bd05cff82fc16e09fff05f82ec13f7e0bb05b827ffc1820bf04fff830417e0afc105f82bc13ffe0c105f82df0417e0b704fe082fc16e0afff06082fc177820bf05d827f0417e0bb057e082fc1760b7fd06082f413bfa0c105e82b7f41820bd05ae082f416a0adfd06082f4177820bd05d82770417a0bb056e082f41760b5fb05d82ac137f60bb05982aeec1660ab04dfd82fc1760b3,0xbeb0bbc0b8d0b5e0b2f0b000ad10aa20a720a430a1409e509b609870958092908fa08cb089c086d083e080f07e007b107820753072406f506c6066f063f061005e105b205820553052404f504c6049704680439040a03db03ac037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000)))) else (if page < 9 then (if page < 7 then (0x8d006c5802e240130107883841830107c83c41830107c83c41c30107e83c41830107e83c41c30107e83e41e30107f83c4183fe0fb07b837ffc1f60eb05dfe83ec1d60bbff07e83ec177fe0f706b82dffc1ee0e705bfc83dc1ae0b7ff07c83dc16ffe0f907b835ffc1f20f7073fe83d41ca0b5f907a839416bfa0f907a82d7f41f20f5072c001e20ee07603a01a00b08003c41dc0ec07402c00e1e20ee07603a01a00b00384001e20ee07603401600708003c41dc0e806802c00e10007883b01d00d005801c3c41a20b1038c041e20d1038f883a41a2071f107683440e3e20ed0748347c41de0b1038f883bc1a20718083c41de0718083c41de0b18083c41de0d1f107783a40e3e20ef07681c7c41de0cf057ff83c41de0afff07883bc19fe20ef07382bffc1e20ef073f883b419a0adfd07883b415bfa0f10768337c41da0eb056f883b41d60cdfd07883b41d7e20e906482a7e41e20e9054fc83c41d20c9f10748394153f20f10748397c41d20e7054fc83c41d20e7e106f83741b3fa0dd0668277f41c20dd04ef0837419a09d,0xc6c0c570c420c2d0bfd0bcd0b9d0b6d0b3d0b0d0add0aae0a7f0a500a2109f209c3099409650936090708d808a9087a084b07f4079d074706f006990642061305e305b405850556052704f804c8049804680439040a03db03ac037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000) else (if page < 8 then (0x2a0050023ce04f013803dfc09003f0043f012007c0087c02400f0010e004801800212005500867024009c010cc0480130021900900240042d812003600857024005c010a3048004240046010e004281833810a04eba04280ead810a036a804280a214047b30596cc065a505269404901040ff81fff40fbf607bf703bf781bfb40dbd2069e5032f081877c0bfba05dd902ceb815f440a39e04fcb025e481271c08f7e03fbd01edd80eee40736e037b501ad880c6bc05f5a02dab015d480a69c04f46023a1010cf807e7403b3601b9900ccb805e440231e00f,0x6be069c066d063e060f05e005b1058f05600531050204d304a404820460043e041c03fa03d803b603a1038b0375035f03490333031e030902f402df02ca02b502a0028b02760261024c02370222020d01f801e301ce01b901a4018f017a01650150013b0126011100fc00e700d200bd00a80093007e00690054003f002a00150000) else (0x6a01daa019ac01e00bd8034017e00d005c7007801e7007801e3003f16381f02377ec4358eb034eff03f00fc07cfe07c01f80f1fc07e039ff03800fc060fc07001f00c1f00e003c0183f80fc055f803c0157800c0055fe06701f809df80ce03e013be019c0780277003380c004ece02a813b801980600266601540999c0cc0270133f819007e0247003200c0048c802a81233819004e0247002e80c003ace05d0138075fc0ae03f00bbf015c07c0177c02b80f002ee0057018005d5c0550176702b809c02ec8057012005df00ac03c00b3801580600165601540599c0ac02700b3801500600145401540519c0a802700a3f80fc023fc05181f3f00f8023f803c008f9808f800c0023aa023ce027008f20090023ba05180eae8074023b601b008eb014602cac016008ea0146028,0x9630950093c091c08fd08df08be089e088b0873085b0843082b07fc07cd07ab077c074d071e06fc06da06b80689065a062b05fc05da05ab0589055a052b04fc04da04ab047c044d041e03ef03c00391036f0340031102e202b3029102620233021101e201c0019e017c015a01460124011000ee00cc00aa00880066004400220000))) else (if page < 10 then (0xab047822e6c11e08bcb046822eac11a08b9b046822f1c14e087a704b821f1c11e087a7047821e5c11e087c7044821e9c11208797044821e3c112087a5042c682162410b460878b043c582161c10bec0e7dc0e7ec0d602bf606b025fb03781af781b40d7dc0ce027ee067023ef033809f7819c08fd40ca025d2065012eb011e7011e5011fb02d806ed812c037ec0b604bbe05b00dfb02f816ef816c097740b601bf605d02ddd02d812fb815c02f5c08e017ee057023df02b805fb817c0af640ae017ee05902bdf02c815ee8156c8156d8156b8157a80f406b9808eb011ce023940477403a00daa01d,0x740071e06fc06da06b80696067406520630060e05ec05ca05a805860564054f053a0525051004fb04e604d104bd04a90488046704460425040403e303c203a10380035f034b03370323030202e102c0029f027e025d023c021b01fa01d901b80197017601550134011300f200de00ca00b600a20081006e005b0048003500140000) else (if page < 11 then (0x5f028013e09a04b023b5816c09804b821a881140860425a82bf82d6f81600af055029811db305d82df4a0b5e806c03401920c606257828812208f0427d83ac157f60eb065f783ac157f60ef075f683ac157da0eb065fd83b41d7de0ed075fb839c14fd20e7053f4839c18fca0c5052fa839414bea0e5062f6839414bda0e5062fa83b41cbd20e5052f4839418bd60e7e7072fb835c12fee0d7063ef835c12fee0df06bef835c18fb20d704bfb83641afb20d7063ef83641af7a0b5059dc82d4167560a3a7051d2828f7417a09ddd04e8236f413a08da104e82377413a09b9d04d823764172099d904c822684132089d904c825e6412e089b5042da82767410b6a09999042ce82672c15608bab04d822f2c11e08b,0x89f0856081a07eb07c6077d075a074406fb06bf069d067b06590637061505f305d105af058d056b05490527050504e304c1049f047d045b04390424040f03ed03cb03a9038703650343032102ff02dd02bb02990284026f025a0238021601f401d201b0018e016c014a0128010600e400cf00ba00a50090007b0066004400220000) else (0xb802000e206e0360134092030014fa83c40ea071f1076839819a0a28003f81f20f407883981700b6054e782bc14408f04257f05700ba8813e09104782137817c0a2050027c12c0910426941e2071aa804f00f803fa01c0e9c071030817809e046017803b3c14409f0478213fc1be09faf051027c11e084afe0cc0264001fe0ee06f032c18e0bee106f833f841be09fdf067827e000e106f03341920a0ff06f833ffc1c20dfb404e0260109820b4050827c109c20c105a0284109820b40508244109f80f807a82d00e955005e011007daa2bf8270130035aa800a0037082d014209104277034019e0ca063023ba01600a90530290111e20ea0748324145e20ed07302b41450007883b81a00b005682340e17804001e40ec0680308124071a505682a7fc1e20ef072028bc41de0e4067828b4a0e5056f883bc1c80af0517c02a00e2069011c001fe0c105d82e016a0b0050694182041c1058028c0e206d026c001c20dc06b8340141ac09e04b8226d415fc038018afe055f107282e016a0b0054829a000fd07a03b01b80bcbe05c02dc1640a604f0260113d00e505c02d41600a90446f835c17c0b805b82cbf81800bf05982b813c033ea07303901454c06601540a004a00653019806c02a8140019a501aecc1760b5e805c02c01520a40444001c20d8068033c18209f,0xf480ed70ea80e6c0dfb0dbf0d9a0d5e0cfb0cd80ca60c8e0c2a0bee0bcc0b900b6b0b140af20ad00aae0a640a420a2009f109b50979093d090108cf0890086b082f07e6079d0761072506c1065d063a05fe05c2059f0563052704c304a00457040d03de03ac0394033e02f40291023b01f2019c016d012300d900c300a000570000))))) else (if page < 18 then (if page < 15 then (if page < 13 then (0xe046ed07001837783800c1ac41ac05602a6b034d833809da7419c04ecbe0c802462005a00d2fc02b00595a8aaa09000857e0480043641a40606c8348040d8869b02a57e2aad54043021000d55011408400557f0d282b0151740b605a02ced81680b301957f0640122bf833809dc80c8062f2033018b6603b01ae001034017c0b6058028814009f04b8244109a00c805f02d01600af051027c122084b4050827c1220848003c41dc0e406803341600a204201c2000f107703401920b005102100e1698aa80490088034013dc0e405f02dc1600af0510238109dc0b705802bc15408ede05f02dc1680a2050027c11c084ec06e03341940c4046554017807c01f0007f83b81c80de05f02dc145f20f105b82c01520a60446c02dc1520a004c8258123b00d0066032418c0880425a02b00880140069e04801840820219b03041720a903f80f80479c07f030817ebf8216f81780bb05902a8135a00b0050024411c08cb4c0ac05401f408203d01ce941580a802ad7f05d00ebb81820bb05802bc11c08be004801c40a204ffe0700300102071d2839419804cd006602c01580a004e024411008400662205400a2d300700310007c83d81d00d805c74238b83940d4066b7050827c122084ddc6b18003f41e20ee07203401600a204201c2aa013c05e00fcf051024411e084,0xf400f0e0ee90eb70e850e600e3b0e160df10dbf0d9a0d770d540d2f0d170ce50cb30c810c520c230bfe0bd90bb70b950b730b5e0ae10a640a2809aa093908ed087d083407c4077b074906e5068f063905e305a8056c051504e604ce0485043c03e303b3038e033802fc02c00290021301ee01c9017f0140010400ec006e003c0000) else (if page < 14 then (0x1fc0f807b83981adf00d906b0320131c00d906b0320131cc0d6067032018ffc0e006f833813dac09e04c025c10d900a804c022410dac0ce064031c10dcc0d6064031c10df80e006e8330139820bf05a02cc15f740b405980cb901680ac05401a00700311702a00d0038018bf82d00e803c01c00d40640248f82700b803c010007403400cb082700b803c010007403400ca082600b0038010006402c0088882600b0038010006402c0088f82600b0038010006402c00888822809402a00d003801800b88821808c02600b00380100078f821808c02600b0038010007ed474103974303974038a83a81cc06a03374238183a81c806a03274238183981c806603276b07f01fb8b1bb41c8064ba45a9051008ae8169c144022b5457f04e0260038018b5009c04c00700315ac13809800e0062d415fc13801cb4c09c00e5a82bf8260031698130018e286edddc6c506b015b761b174e19cc190048cbe0cc02669c32fe9c3398330099a68ce7978c420b601b65e311e5e31082e80759c8c437e41680ae01a00bb1117ef1117e4168034c405f9bf45d105400a2fd174efd174415802cbf05d1ba45abba05a9b4c57fd203c348070,0xd850d490d0d0cd10c950c590c1d0be10ba50b690b2d0af10ac20a6d0a3009cc0968090408a0083c07d80774071006ac0687066f062305d7058b05660534050204d004840445040603d403af037d03580340030e02f602c4029f02870255023d020b01f301c101a9016a01520120010800d600be008c0074005c0044002c00160000) else (0x22c05600f006002e006ec06803341940c40467403601920c60620223b81bc0d0067831811dd00d00648318188088ec05e02c015a0aa04666027012008d0450032c014009104702301118c0a604b0238110087de05f028013e09a0477702f81600af055023bb81600af055029811d90098048022410c008f807483981c80c80546e034019a0ca0620233b01b80d00668328119d80dc068033418808cd0058028012208e0466802c012208e0460222e815c0ac0558228055c80b405602a014a0a2ea05d02b015608a0156602b013808d0450032000f907a03a01b00b8f607703a01ce0c60537e03b41d40e406602b3b817c0b0057829811ddc0be05802bc1540a68003fc1f40f607702fa000ff07b03b81bc0bede05f028013e09a04b6f02f813e09a04b023b7817c0a004f825811dec0be05c02dc14c096e805c02c01520a60447b02f816e0b2053025b601700a004c82581110007083701b00d00504001c20de06c03401410007c83d81e80e805c4001fa0fa07603701790007083781b80d00506e02f014009d04d0232000ff07d03d81bc0be8003f41f40f407602f2000fd07d03d01d80dce005082781380980484001f20f607a03a01b1e80ec07403941880a4e605b02a014e0860137f02fc1740b6057027be817c0bc05d82c81550005e02e01600a002040017c0bc05c02c00810005f02f01600a00207602f01600ad0520233e01800b905b02d0131800b905b02d0150098e0047818003c010fe077839419c0aec105f82d016609fe605702a014e086f807b83981ac0b6fe07b83981ac0b6,0x120211b8116f112610dd1094104b10020fb90f700f270ede0e950e4c0e030dba0d710d280cdf0c960c4d0c040bbb0b720b280adf0a960a4d0a0409ba0970092708de0895084c080307ba0771072706dd0693064905ff05b6056c052204d8048f044503fc03b3036a032102d7028d024301fa01b10168012c00f000b40078003c0000))) else (if page < 16 then (0x12e03700c005e02a013003a5806c01e00c005a02a0064b80dc03e01800bc04c00e9b00f8070037019009802d4e03701780a004f023003afc08003f81e80ec06e01f5380dc05e027812808c00ea701b80bc050027812801d2e03700f805e02a013003a7407a01f00f007602a00d4e80f403e01d80c805401a8f017807c02000f806801d1002800c0040011007002220030010004401c00c0044780bc03e010007c02c00e8f017807c02000f806802d7e04001fc0ec06e02f00fafc08003f81e80dc05e01f5f810007f03d01d80bc03eb002000c205e02e01400416004001840bc0580280082c006102f01700b00500104400a0030010004401c00c88014006002000880300116004001840b80580280083b817c0b0057829810c0849b01d807c03801b80c804d3603b00f806e032013005a5006801c00c00520260126482d014409104682279016e0af055829c109fe0f607883b81c20bed905f028013e0960477b835c17c0a004f826bfc1c20dc0680304141fe0fd06082ec15409ad0058028012208b04478839c15e0aa054823bfc1fa0f606f0304177a00b005002441180878002f016e0b00500103d81bc0d806b831812ddc0de067832818c08eee06f034019e0ca0477403601a00c90630223e81dc0ec0758328155bc0a004f826812c08eec05802b41540a40464001fe0fa07b03b81bd0007f83e81dc0de05f7d02f81780bb055026af81700b7059029812dec0b805b82c814c096f605f02e016e0b204b7d02f81780bb059026b401600a00488238111a00b00500244118088f605f02e016e0b20537f030017e0ba05b027bf81800bf05d02d815d800bd05d02d015809cf405e02e016a0b205240017c0b80580280081d00b805802a414c0a4,0x13d91382132b12d4127d122611cf1178112110ca1073101c0fc50f6e0f170ec00e690e120dbb0d640d0d0cb60c5f0c080bb10b5a0b040aad0a5609ff09b6096d092408db08920849080007b7076e072506dc06920649060005b7056e052504dc0493044903ff03b6036d032402db02920249020001b7016e012500dc009300490000) else (if page < 17 then (0xce04801fc0f2071030813c07c02f01000473812008003f81c40c204f01f00bc040011ff06b030417c0af050827c12e08e04200bb380dc050027812808c03e01800bc05400ece04001b80c205e02d814009e02000d803a9c0ce03901b80bc05402781340920220075540b082b80dc05001f00c005e020008c001fc0dc06102d814009e03e010003a000fe06e030815c0a004f01f008001ddc0d006782f814409f047021009c01ef106803241880b005482881400910424f02180bc04601b80bc04001f004001fc41c20cf05a0288122084038813b401920b4058028814009104700434a0f107202f81680af0510238109dc0be05c02dc1640b005782981097f037016c0a004f01f008003e00edc05e028013c07c027010007c00fdc0d0067828814009f0470213c41dc0e106782d014409f0424001f80e106c03401980a004e4001c20de06803241680a00426802c01440a004f8244118010f906c0304132096048821c031b30d283f41f40ec06e02f01699a0b4051028012208d0448213a11c0c1680a504201a80cc02dbc02000f207603401600820378003841a00c105f027c11c01ea601b00b8050026803c0170007e83b01b80bf05d82ce000ff07702dc16609f0474001f20f407402fc16e0b3f907083781a00c105a0213c41c80b405882941220848003e41ce0d805b82a40f1dc0c105b82c015e08e043f883901820b40588294109dc0c105d82bc15a08e0177702f816e0b0057827c10f0007c83d81e20e106482e2000c105d82dc16a0b00507883041740b405981c4083a00b005782881400910467e83c41c20d706682801230007083401820be04f823a000ff07702f814009f0474400a003000880380180089d01e807c03c01d80c80553a01f00f0076032015006af008003c81d80e806802c5e010007903b01a00b0038a0030010003e01c00c004140060020007c03c0180082800c004000f807803801050018008001f00f00700309600f006002d01500900192c03600f006002d0150092f808003e81e80e806c02e5f010007d03d01b00b803cbf02000fe07a03b01b80bd2e01f00c005e02a013003a5c06e01f00c005e02a0074b80dc03e01800bc054026,0x18f4186a17e0175616cc164215b7153714ba143d13c0134312c6125611e611751105109410250fc20f5f0efb0e970e340dd10d6d0d0a0ca40c400bdc0b850b2e0ad70a800a2a09d4097d092708d1087b082507ce0777072106cb0675061e05c70570051904c2046b041403bd0366030f02b80261020a01b3015c010500ae00570000) else (0x6941c00ce030007c01fa505701680ac02ead40ae048007c01f97834a0ba02080f4051a507f03380be01fd2833815802c00f803f3803e011007ff03ec1de0df05d6002000fe07d037017807c03b0180083c00e1bb8d8a16004001840b00500278083110694220050018008002200eb4c0610208087110694082031017eee362969823c04f01f008003e00eddc6c52d304780bc03e010007c01d88834a0410188047a01c5caa814e09701b80bc05002780f805e02000fff03b81800b605802bc14c09e0476ee36281fc0be04fddc6c503f81840bfbb8d8a07f02f807fa01c80d80648318111b30d283e01ea0e4d9869425c0e403700f806002f014803ae88694058028d28154058028d284001c20de064828012388834a02c01469412002c01400434e838019c071028c001fe0f9072033c17c0a2f006002b811e071b002000fa06102d814004001fc004001b807c03701800bc0520200076941ca0a8035019b5881840be054027d5403701780a004f01f00ac04e02000f803b81955034a12c07203781a00cf06481bc0d806601e00c005a011e006701c40a2011d28380120041010ff03380e206f017da60480104043c5c1fc07203881bc05fc0caa81a509702100e206e01f00c005e02d0076942000fd07c83d81d00bf05b82c0152088ddc6c502f813c03f0007c83841bc0d005a0280109a5039c001fa0e106f03401680a00426941f80ac05401f2d301562007102480c0052020008803ba083f00f9d041f0078d285001800b605402000fa03e0180083dc16c0ae053823f4a14007e030016c08001f00c005a0208003f41f20d805e82d01580a9051028010807c03c0102000fd07c83c41c80bf05c82d01660a505102100810007c83b017e0bc05a02cc1600ad0510244108040e004001fc0ec06102f016009e04901f00bc041fe0ee06f030417c0ba057828413608e02080ba400dc05001f00c005e02d010004401c00b,0x15f315a9156c152d14e114a4145a142b13ef1372135d12ea12841252121311a0112d10ee10470fd70f980f590f1a0ed10e940e160de40db40d5d0d2b0cee0caf0c580c1c0bb80b3b0afe0abf0a320964092808eb08af087d08310797070c06cd0669065305ef05b2059a0536051104ec046e043203b40302025d01b80121008a0000)))) else (if page < 21 then (if page < 19 then (0x6220d28396000ff07c83b81bc0be05a02cf771b14aa806b027812c08fa5057019405dbb834a0ce037014007c030017808003f88c36603a01b69429c11e03701780a805002780f804001f0076b132f869429c0ce06603200dc05400f803b5881840be05400fc001fe0e406782f814408ed621a50b003f01f00e0066032013c08002800835896982c008003c81840bc054028008358858029c0e004001b80a8050027808001dac034a0ce04f003eb502b812004f007d7024009e02e007eb12d3058010006102a014009a049010007efc169834a140060020007c0370180083811b14b4c16007002000a004d024808003fb30d283f01ea0e4f007683901980cb0566941fc0ce04f01fc0bfa506702b813c00fce05d027807400fce064012005e00fce60ce06401fc0be048b881fc0dc068033811806e026d283901a00af05002465806c01d80c005a02a00e804777169834a11e03f80f804001f0076b103f817c0a801fd28394058028d38170078034412208003701800a0030016e5f2d305801a209104001840bc0540280082fc1680b3057827f4a09003f81840be010d6217e0b002000fe06e030814007c020d6216104001fc0dc05401f008003e00ea80538284120089d625a82bf858010007d03081780a805001069419e0be04f82475881fc0c205f02a6b102d01580a9a506f033c17c0a004feb10d282000fe06e03081500a004d01f008003e00ed28154074036d285fc10006102f014007c02000f803b5882000fe06e03081500a004f01f008001dbb8d8a05a02b6941c80d0060824411dac425e08003f81b80a803e010007c01da507002b0150060f0070034415c09104001b80c003e014003b1106940cbdc0e406f034019e0a50476700bc03e00fd283b81c80be05782474a17e04001fc0dc06402f015009604701f67033009801f007e941f80ce03e007c01fa507203401600af05002465c06e02d015807c03701800bc05a02200774036286941c806e02f00f806002f016808003e00ef806402a00e2069,0x170f16ea1686162d15fd157d154b14b3142613e7139012f6127611e911aa116b112f10a210220f950f580f0f0ec50e880e4c0e100dc40d600d160cb20c3f0c000bd00b430ab60a7a0a3009b0093008f40867082a07eb07b9076f06c80698061a058d055b05110491045403ca03a5034f032002d6024b020f01c5016e00e3003c0000) else (if page < 20 then (0xd284001f20f4070830417e0b805982c015a0a0f907a83c41c80e1068030417e0b405982b414a0a205002100e0040012dd10d28197a11c0cba21a5073839010806ae8470307201fc0de064017e941fe0f1072033c1820be05174238183900fe06f032013f11027803dfe0fd07d03d01e20ec06e5a605ae9b07f02b815007e037813fc01c809104001b8053ac40e77ec34b00047550047800a3a30207f03f01f60ef06bfd03841bc0d606683281353b06b81e80bc05c02d8128035bb8d8a0d702d6b106b81680a92f06b81e80bc05c02d8128035dc0ea06f035c19e08e043c001c20d606802801370007f83d81dc0d605f4001fe0f107583781ac0befb06b026f580b7ac0bb04f826f841ba0d604eee835819a09de106e835819bfa0dd06b0277741ac0cbdf06e835bec1ba0d6fa06f03701ac0ca04d6b82e813809b04575035c1980cb0456f8358197c00dd06b8330139f80dd06b8330139fe0fd07d835bf81f60ea06b82ebf81f80fb075035fec1be0d6ff07d835817755034a12e07201b80b405602780f806002f014d8010006102f01540a1ac434a07f03d81dc0c805401d8070031a5067027812004f007f1736299783661a50bf03f01f008003f81b80bc03ee821b30d285f81f80f804001fc0dc05e01f6220d282b809e00ffe078038013c07ed285f829c08003f81b80c805e02a014009e03e00769d06701fc0be054f00105540a605200d806802e01600a004d024803f11955036611e02f015007c02000f803b4a10007c830417c0b305782474a0fd06082f41720b3,0x11c4112c104710220fbc0f630eff0ea60e810e2b0e130dba0d710d590d410d2d0d150d000ceb0caf0c590bf50bc30b910b2d0ad70a8d0a4309ec09ca09b509860957092808f908ca08a808860864081b07df07a307810745070906da069e0662064006110577052d04ad046303bc032f02f002b4020f01d001bb012e00ae004a0000) else (0x10007f83d81dc0de05dc001fe0ee06f035c1820b78003c41dc0ec07283400e19009003881840a3880145a701980a20267e03801ae0cc05101f00bbe20ee06f033c19a0c9052df82f416c0b4059e220a0030010003e01d80c0052020b0024010006e030814007c02000f804001dac410007203701840a805002780f804402000f803a000f1077033c19a0c9058028811c084038e7830417c0b705a028813e084ad60b4051008b110288120010d8a1a507f03800be01fd283c41c80d006702b812208003f81900bc04e02080834a0f1072034013e091d283c41c80d006702b812200fe2e0fe07202d015c0a203901bc0c804f01171707f02b80fc072037813e000e406803341920c105a029414009104781c3c41c80e106803341880b4051024410807002000dbc41de0d006783341920a204882100e2048fe07883b81c80d005802881080810380184083b30700180074036d283c41c80d0050024411da5067830416609f8003fc1e20e405b828813fac4b4c16004001840bc0540280134041e20e406f033c14a0a20488213660ce02700e806d88818003400e0063a084001d807b02e80f71186cc25e0c004001fc0dc05e0180082000fe06e02f00f807a03b01980c005e00e8801c409202900e804401d888afe0a201a008a5006801800a4046008f806402a012007101800a4046020007620051008b5898881e20e406803341820b405102100e006f017e202bfd54051ff02b80e206f011e6032018b0007c83d81c00d605a82cf2f18843660ba05b6901fa0bd05af883b81bc0cf064828811c084c465a60d983f81ca08003f81e40e406e03081500a003e01078833c1680a9051028012208e0426803241820b4058028812208e0420043b81c80de068033c14408e04257f04f007b11955036612e06002000dc03e01800bc05202000769413c01ee847032aa04b81680a504201b807c03001780b401d74434a04101880bf58850410007f03701840a003e0106941e20e407082bc1220848003c41c80cf06682c01440840384001f80f907a03c41c20df06c03401600ad055028814009d,0x17e9179f174816f116b5169d166b161515bf15831510148513de135312f012be128c1240118e114410e010530ffa0f620ebe0e340d9d0d600d090ccc0c750bf50b920b550b160aca0a4a09c00969092a08e00863083e0797077f0767072b070906b20673064305e0051f04af043203cf03aa030302e0023901fa0187013000bf0000))) else (if page < 22 then (0xd283f81c00c003f00874a0ec07003381980c005f82c015e0ad04882000fa05e028013806e020f707382c015e0aa0476ee362955009e04d025811f4a16108f02000fe06f03201840bc05b02680ec04001f007e5f0b003801980c804001780a0020d621a508f02e80bc054010007c01da508f02fc16c0af02f015004001f00769423c0ce05b01780a804e010007c01dc0c1fc0e403901bc0c804fd283f819c0be048817f4a03fd625540d285381fc0e405702400c805e02a014009fa506802f81600af050027c123d08d625540a703900fe06402a014009e01f0076942000c105f02cc1600ae04fc001fe0f107202ec14409fd625d00d2827810007d03701900c2050027808001da5078839019e0c105982bf4a0f1072034019a0c406082b41237c04001f40f406502e0097661a508f833813c09103f818409c04101d69419c090040017809c04101f00dc04001fd2833817e0af04001fc0dc061028013809a020d2833819809103f81840a004e0178083a086941e20e4051024410808103f8184081a70b4c0d1067024410007f037018409e03e010003b4e969819c08003f81840a003e0178083819888aa81a509703900dc06401f00c005e00ee066220d283f819e09f03f80bc041bb8d8a06102f813f4a12e07202e80dc03e01d80dc06002f0076942000e406082f81600a205002134a0f107202f815e09ff8070033810204e020f410d283e01e20e407083401820ad04081ff6286941fc0e405701f80dc05e02080a004001f0076cc34a0f106082f8160081d986941e20e506082f8160081ba21a5072c001f20e506c02e014b88834a05001f00bc054026010004401dac4b5057f0b001840bc054028013409202000f806c02fac4b5057f030817409a01f00bf00330190090028fe03b41c80d006502c01580a9051028413a09104702134a0e505700bba11ac4aa814e03701900a8050027807c01d0007e83e81e80dc06082eeaa04780bc04b02380f804001f0076b12aa069429c06e03201780a8050027807003000ee846b10bf05381c808003f81900bc054028013c07da508003901820be05d82c01230007883b81c80cd0580294122070cbc1a508003901820b005000e806d88834a0ff05f8288062022008f03075039004797c1c00cc02e815b801980a204302100ba056011002800d88815c0a2017622057028805c022e040e006b833014405dd8a0f8070035c19807802ec001fa0f907b03c41ca0d8,0x1bd01b861aa01a5719fe193f18cc185917db175d170416ba16a415fd159914ff149b1444139d134612d5127e11f3116810d010520fc50f1e0e9e0e040d910d520cc70c560c0c0bc30b360a8f0a3809d409af096508e5083107cb078f06de06ae062105ca055704b0040903a5033402c1025b022901ea016d013b00fc00b000570000) else (if page < 23 then (0xd285041fe0bbd381a507f833c0c2051d283fc17e0bbd625a608f038007c02000f803b4a11e07f833b4a0ff070e941fe081e061a509704b01fe06f01e00ec06e03001780b4023bb834a11107f833c09203b01b80672f86941ffa507f834019e0c1d283fc19e0afd3a1a50b003fc1820b004001434a0ff027e5f2d3038019808002f014009e03e010007c01dbbc34a16008003fc1c00cc05f02c010005e028013408197cb4c160070033010005e02800834a10007f83381980b002880471106941fe0cd05800c4023b14b4c14f07002000a004f01f008003e00ed625a608f013c07c02000f803b4a0ff0680304160091d8a0e002f813c03fa507f80874a0ff072e941fe00fba21a507fd800c205e02a814004174434a08003701840a004f010007c01dac42c008003081700a002000fd0018007901f00f0060020aa812f03701780a004f01f008003e00ee065d12aa069425c06e01800bc01da507f839015e091d2827c0fda5068827c0fdc0caa81a50b881b809a03c01b80c005e02d0156941820bf04fe9c0d283f81c80e006703301900ae03f01074a0fe06802b8122080037013c0820200076b10a701ec0ee06e02f01500a004f0076b10d9869423c05e02a008003e00ed906941fda5072038019c0cc06402b80dc06403001780a804f01800bf4a0f1072033c182091e807173771b14b4c55403701840bc05002780f805e01fd906941fc0f0e065540d285c41c80de067033013e09a04b81c40dc064028013406e03001780b405400fcbc1a50a004b01800ba04001b00c005401800bc05002100f00429806c02f816c0a004d0066b107f03800e405f02a70307f039019c0ae03901bc0c9e00e405702000dc029d2853c1fc0c104f024009e02000869425c09003700c005e01000769c0d285381980c803701780a804f0076941fc0e405702b00de04f017e942000e10678334141a507883901c20cf06082b34a0c105f82bc1212e03881b807c02f01680a801da508003b81c80d10660320122080030813c05c02000fec507f038019c07202fec507003380fe05f,0x17a81778172c16fc16961666164316201579150614e114a41474140e13eb1351129d122a11c6116d10e0107a10300ff10fce0fab0f880f630f190e990e330ddc0d5c0ce90cac0c890c590bbf0b8f0b020a7709f70984096108a2085807a407740658058a053304e70481043803c7036302e3027f023501de01a1013d008b003f0000) else (0x358974034a0ff06702780c205e02700e806da507f8304176030d283fc19e0bb,0xfa006d00300000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1475 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<3838 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6MidBank) i else 0x200000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000008000000000004000000000004000000000000002400040000440000000000000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<3839 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<3839 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<3839 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<3839 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<3839 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<3839 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<3839 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<3839 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<3839 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<3839 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<3839 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<3839 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<3839 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<3839 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<3839 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<3839 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<3839 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<3839 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<3839 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<3839 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<3839 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val)<3839 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val)<3839 ∧ rawSeed (1408+i.val)=rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 3, refAt (1472+i.val)<3839 ∧ rawSeed (1472+i.val)=rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1475) : refAt i<3839 ∧ rawSeed i=rootMask (refAt i) := by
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
theorem seedOk (f : Nat → Bool) (h : ∀ j<3839, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1475) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<3839, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1475
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xad82e1802b60d6e00ad8307802b6005600ad8283802b616de00ad8056803260db600c98092819f200370573000dc0f4c003704e3000dc2d3c00370b51000dc262400370059000dc20d40037036d000dc2d9400370529000dc16c4003705ef000dc0ecc0037001b0064c2dac0193064702234016611be005985b6801660ae6005982c3801660ce6005984ae801660d3a005985ba801660d3e005985a78016607a6005982948016616a2005984c4801660b62005985a68016607a20059824280166169600598360801660d0a005981e6801661676005985068016615d2005983278016614da005980778016601da005985bb8016616f2005982ea80166152200598234801660cda00598474801660766005985be8016601e2005981ca801660eae0059802c803260fca00c981bf80326003600c982258032614e200c9819080326059200c9832a80326019600c9806480b3e0ebe02cf822f80b3e060a06b6802cc03c400b303d3002cc14a400b303d1002cc121400b30b4b002cc1b0400b30685002cc2d3c00b30b51002cc262400b30a6d002cc03bc00b30b77002cc2a4400b3066d002cc2db400b3069f002cc2da400b30a89002cc03cc00b308df002cc15cc00b30587002cc19cc00b3095d002cc1a7400b30b4d002cc199400b30ae9002cc000c00b300590167c170c059f0067040240b2607a602c985a780b260ae602c9829480b2601e202c981ca80b260eae02c981e880b26090a02c985a580b260d8202c9834280b260cca02c9853680b2601e602c9857480b2616da02c9834f80b2611be02c9807780b2616ee02c985b480b26151202c9848a80b26169a02c985ba80b260b0e02c9833980b260d3602c9835180b26113202c9833380b260d5a02c981e680b26167602c9850680b2616a202c985bc80b2608d202c9807680b26131202c9854880b260cda02c9847480b2616fa02c9833f80b26158e02c982ea80b260b6202c981d980b26122602c9807b80b2612ba02c9834e80b26113e02c9836780b2609c602c9853880b26064202c9832a80b26088602c9800680b260fca02c981bf80b260efa02c9828080b26059e02c9833080b260d9602c9801980b2600ce02c9826681fb201e303d30078c14a401e303d10078c121401e30b4b0078c1b0401e306850078c199401e30a6d0078c03cc01e30ae90078c2db401e3069f0078c237c01e30b4f0078c03bc01e30b770078c2da401e30a890078c245401e30b4d0078c2dd401e305730078c161c01e306730078c1a6c01e306a30078c226401e306670078c1ab401e303cd0078c2cec01e30a0d0078c2d4401e30b790078c11a401e300ed0078c262401e30a910078c19b401e308e90078c2df401e3067f0078c2b1c01e305d50078c16c401e303b30078c244c01e300f10164c193c0593095d0164c1a740593089f0164c1b3c059304e30164c231c059306110164c23e4059300630164c2dc4059308050164c1a84059303930164c1314059306c90164c212c059303610164c0c2c059304cb0164c1d3c059307fd0164c22cc059309470164c0b44059302c903b1c0dfc0ec7065503b1c2a9c0ec706b703b1c26fc0ec50a6d8327829b611be0a6d85b6829b60ae60a6d82c3829b60ce60a6d84ae829b60d3a0a6d85b9829b60d3e0a6d85a8829b615d20a6d853682a5e11f208148548c14a4152304e30548c1754148108df85b68237e0d3e08df85a78237e07a608df82948237e07a208df82428237e169608df83608237e0d0a08df85488237e0c9e08df846f82a5e11ca0a97833682a5e167a0a868548c2db41523069f0548c2d44152309890548c2d3c152303d30548c14a4152303d10548c121415230b4b0548c1b04152306850548c2a5c152309f50548c2c9c15230a91033642a5e16a20a9784c482a5e06da0a9781ce82a5e16ea0a9785b982a5e16ca0a9785a782a5e07a60a97829482a5e0b620a9782f782a5e07a20a97824282a5e16960a97836082a5e11320a97834282a5e079a0a97859d82a5e141a0a9782b982a5e0b0e0a97833982a5e0d360a97835182a5e0cee0a97822782a5e0cf20a9785bb82a5e12de0a9780a082a5e152e0ad3833682b4e16aa0ad3854a82b4e07660ad38521829d2152f0b77054bc0504152f0573054bc161c152f0673054bc1a6c152f06a3054bc2d94152f0679054bc181c152f03d3054bc14a4152f03d1054bc1214152f0b4b054bc1b04152f0899054bc0f34152f0b3b054bc2834152f0b75054bc113c152f096f054bc19dc152f0b51054bc2624152f036d054bc1694152f039d054bc2dcc152f0b6d054bc1a7c152f0a91054bc2d6c152f0a75054bc2d7416c1095d85ba8257616e6095d85b6825760d3e095d85b28257616a2095d84c482576169e095d81e9825760a52095d81e882576090a095d85a5825760d82095d844c825760d0a095d81e6825761676095d8506825760ae6095d82c3825760ce6095d834d825760d46095d85bd825761702095d833b82576089e095d833c8257616ee095d84b7825760c0e095d80a08257612ba0a9781ce82a5e15a60a97832782a5e06da0a97854b82dfe0cda0b7f85ad82dfe14ea0b7f85ae82d8215a7095d0569c2e1415a703d30569c14a415a703d10569c121415a70b4b0569c1b0415a708990569c15cc15a705870569c19cc15a7069b0569c1a8c15a70b650569c2e0415a706790569c0f3415a70b3b0569c283415a70b750569c113c15a7096f0569c2dcc15a70b6d0569c1a7c15a70b510569c2d3c15a70ae90569c2b4c16ff08e505bfc2cf4150d095d85c28257616fe095d85b9825760ae6095d82c38257616da095d834f825760d2a095d85a88257607a6095d82948257607a2095d8242825761696095d83608257615d2095d85c182572170b03d305c2c14a4170b03d105c2c1214170b0b4b05c2c1b04170b089905c2c15cc170b058705c2c19cc170b069b05c2c1a8c170b0b6505c2c2e04170b067905c2c0f34170b0b3b05c2c2834170b0b7505c2c113c170b096f05c2c0e941709) (ReplayFast.packedGroup 3 0x665000dc227c003706cf000dc2ab400370067000dc01a400370661000dc170c003706cb000dc136c0037002b000dc151c003706d5000dc130c0d91001382b98004e07a6001382718004e169e001385a88004e13120013802c8004e106a001381b68004e11be001385b68004e0b0e001383398004e12ba0013834e8004e16ea001385b98004e0d3e001382f78004e169a001382948004e07a2001382428004e1696001383608004e0d0a001383328004e079a0013859d8004e141a0013834d8004e0036001384748004e027e0013801b8004e16ce001385bb8004e13ea001385b58004e1406001381528004e05ae0013853a8004e0d42001383558004e003200138009802b6002e00ad8321802b6118e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x573000dc20d400370b77000dc280c00370a75000dc161c00370673000dc1a6c003706a3000dc226400370667000dc04fc00370b73000dc2dac003703b3000dc0b5c003706ab000dc256c00370b6d000dc25740037069d000dc01f4003708df000dc1a7c00370b69000dc2a24003709f5000dc0a94003706a1000dc2b0400370915000dc1a140037) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x3d1000dc121400370b4b000dc1b0400370b4d000dc2d4400370b75000dc00dc00370b79000dc11a4003704e3000dc2624003705ef000dc01640037036d000dc2d3c0037) (ReplayFast.packedGroup 0 0x3703d3000dc14a400370ae9000dc0f3400370b3b000dc28340037))))))
def a0 : List (Nat × Nat) := [(9,0xd283fc02200d), (13,0x34a11107f8098022008), (44,0x6941fe0c0), (1135,0x6941fe031), (1198,0x6941fe0bb), (1352,0x1fe0f1072033c14a091)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc982e58032605da00c9855f80326166a00c985068032612a600c980568032605ce00c98234801ea015b09890056c0034015b03d30056c14a4015b04e30056c0f44015b04850056c2ba4015b089f0056c181c015b046d0056c19f4015b05eb0056c1b44015b06c70056c2b34015b0b470056c2484015b06c1044c401ee1312007b8006801ee0ae6007b82c3801ee0ce6007b834d801ee0d46007b81e9801ee0a52007b8271801ee07a2007b8242801ee15d2007b844f801ee0d4e007b834f801ee0d2a007b8345801ee0d82007b844c801ee0cce007b8588801ee0212007b85ac801ee11c6007b8236801ee0cfa007b82f5801ee0da2007b856681b1a006f03d3001bc14a4006f03f5001bc2984006f03e9001bc1a7c006f0037003dc11a40d4d006984c4801a6001a006981e8801a6090a006981e9801a60a52006982b9801a614c600698271801a6113e006982e6801a605de00698171801a605d20069855f801a607de006981f9801a612c6006981f6801a6166a0069858a821d200370013000dc2624003705ef000dc0034003703d3000dc14a4003704e3000dc0f4400370485000dc227c00370573000dc01640037001b0034c173400d302ef0034c0b8c00d302e90034c2afc00d303fb0034c0fbc00d303f30034c0fb400d30b350034c2c2400d309550034c2c5400d309970034c0fa400d3016d043a4006e07a6001b84c48006e0bde001b802c8006e0026001b82d28006e001a001b85958006e07ae001b82b98006e0b0e001b83398006e0d36001b83518006e0a52001b82718006e07a2001b82428006e15d2001b844f8006e003600698234801a60d4e0069834f801a6122a0069834a801a614c200698345801a60b9600698173801a605da00698360801a6157e0069853a801a60d560069844c801a6166a00698375801a60cce00698506801a612ca00698356801a6160600698362801a614ae0069843a801a60212006985ac801a611c600698236801a60cfa006982f5801a60da20069856681b1a003703d3000dc2624003705ef000dc01640037000d000dc227c0037046b000dc181c00370b03000dc006c0cf9005982a8801660a96034c800dc181c0037046d000dc004c00370989000dc003400370b2b000dc0f4c00370529000dc138c003703d1000dc12140037089f000dc15cc0037001b002cc0b9c00b3066d002cc00dc00b30685002cc17d400b306c1002cc2c2400b30863002cc27ec00b30abd002cc2ad400b30381002cc2bb400b30b4705064006e001a001b844f8006e0c0e001b82368006e0bd6001b83688006e0d8e001b80098006e1312001b85958006e07a6001b82948006e09c6001b81e88006e090a001b85748006e0ae6001b800d801660cda005981f78016607e600598342801660d82005984fd8016615da0059801b801660bea005985848016610c60059855e80166156a005981c080166124e0a0c801bc227c006f000d001bc181c006f046d001bc0f4c006f0529001bc0f44006f0485001bc19b4006f0685001bc1b04006f09fb001bc2bb4006f0573001bc298c006f066f001bc0fcc006f05eb001bc1b44006f06c7001bc2624006f0b2b001bc0f5c006f0ae9001bc0e6c006f0603001bc2b9c006f0921001bc2c54006f0707055a4006e001a001b844f8006e0c0e001b82368006e0bd6001b83688006e0d8e001b82d28006e1312001b85958006e07ae001b81e98006e0a52001b82718006e07a2001b82428006e15d2001b82b98006e0b96001b81768006e159a001b855f8006e166a001b83758006e141a001b84a98006e160a001b80b68006e168e001b85348006e0d8208988009c26240027000d0009c2cac002703d70009c15cc002705870009c19cc0027069b0009c1a8c002703d30009c14a4002704e30009c0f44002704850009c1154002706770009c19e4002703f10009c1a9c002706070009c0bbc002705cb0009c0b9c0027069f0009c19f40027097f0009c2b3c00270abf0009c1bac150d000d82b9800360b0e000d8339800360d36000d83518003607a6000d82948003609c6000d81e880036090a000d81e6800361676000d8506800361696000d8360800360d0a000d844c80036169e000d85a8800361312000d82f7800360b62000d85b28003616e6000d85ba8003600b2000d81b680036106a000d80068004e0cda001385aa8004e164e0013854a8004e0766001382278004e0cf2001385bb8004e088e001384b78004e02820a428006c15cc001b03d30006c138c001b0b4f0006c2d44001b09890006c0164001b08350006c0db4001b08df0006c2db4001b069f0006c2d94001b05290006c16c4001b05ef0006c2d34001b00130006c006c001b08e90006c1f94001b03b30006c0034006f0b6b001bc1914087d001b80098006e00b2001b85b68006e0ae6001b82c38006e0ce6001b84ae8006e0d3a001b85ba8006e0d3e001b85a88006e1312001b85a68006e07a6001b82948006e07a2001b82428006e1696001b83608006e079a001b859d8006e141a001b834d8006e15d2001b801b8006e16ee001b85bc8006e16d2001b85b58006e08d2001b85448006e0766001b816b8006e0d56001b80348006e155a001b800d801ee00c6007b80058231a00d303d30034c14a400d30ae90034c0f3400d30b3b0034c283400d303d10034c121400d30b4b0034c1b0400d30b4d0034c2d4400d30b750034c00dc00d30b790034c11a400d304e30034c262400d305ef0034c016400d3036d0034c2d3c00d305730034c20d400d30b770034c280c00d30a750034c161c00d306730034c1a6c00d306a30034c226400d306670034c04fc00d30b730034c2dac00d303b30034c0b5c00d306ab0034c256c00d30b6d0034c257400d3069d0034c01f400d308df0034c1a7c00d30b690034c2a2400d309f50034c0a9400d306a10034c2b0400d306850034c199400d3089f0034c1b3c00d3007b0034c131400d300510034c015400d308c70034c170c00d3084b0034c0df400d300330034c041c0dad) (ReplayFast.packedGroup 3 0x1385958004e07ae001381e98004e09c6001385748004e113e001382b98004e07a20013800d8004e078a00138009801a612fe006982d6801a6042600698384801a60d3e0069832f801a60dd600698353801a60cda00698559801a608d200698177801a60b9600698173801a605da00698575801a613060069857a801a60c0e006983c1801a60e26006980db801a608da006984c0801a60bd6006984c9801a60d8e06d08009c006c002709890009c003400270b2b0009c0f5c002703d30009c14a4002705730009c16ac002700130034c23dc00d30a0d0034c1c1c15c1001384c48004e0036001381e98004e0a52001382d58004e078a00138009801a60b4a00698271801a60ae60069803480326006e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x6984f2801a60d1e00698361801a6113e00698367801a615d2006981fd801a60cda006981f8801a614c2006981f9801a607ea006981fc801a60d0a0069834f801a6127200698360801a60d4e006984fd801a6156200698234801a61262006980a9801a6036e0a98800dc093c0037024b000dc09340037065f03364004e0b4a001384c48004e001a) (ReplayFast.packedGroup 0 0x1a6001a006981e8801a6090a006981e9801a60a52))))
def a1 : List (Nat × Nat) := [(6,0x34a0ff), (9,0x1a5080034419c0c10580140040010), (13,0x1a50788304162010), (27,0xd283901c00c105802b812005e028013c040010), (44,0x4001e20ee07282c014a070), (52,0x1a507e038019c0900400140040010), (61,0x1a7034a0e4070033019009103701780a004f020008003e00e), (86,0x35886941c80e004881b80a004f020008003e00e)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x57300b4c172c02d3052900b4c0de402d30abf00b4c296c02d3090700b4c169402d305ef00b4c003402d30b2b00b4c0f5c02d30ae900b4c0f4402d3039900b4c2ae402d308c700b4c20f402d309fd00b4c015c02d309ff00b4c1fbc02d302b300b4c099c02d3088900b4c09dc02d3039700b4c221c02d3071b00b4c174402d3024100b4c09fc02d30a0100b4c0c1c0e5500fb82b9803ee0b0e00fb833b803ee0d4e00fb834f803ee0d2a00fb81e9803ee09c600fb82e5803ee0a5200fb81e8803ee0eae00fb8338803ee00e600fb807d805a6020e016982e8805a603b206128083c0f4c020f04e30083c15cc020f05cb0083c14a4020f0abf0083c0034020f0b2b0083c0f5c020f0a6f0083c098c020f02b30083c141c020f02970083c149c020f05230083c2564020f05a10083c1cd4020f078f0083c1bf4020f022f0398403ee0ae600fb82c3803ee0ce600fb834d803ee0d4600fb833c803ee0c0e00fb8236803ee0bd600fb8006803ee08aa00fb81e9803ee09c600fb82e5803ee0a5200fb855f803ee120e00fb82d2803ee165600fb81eb803ee0f5e00fb838b803ee0e3600fb813a803ee04e600fb8115803ee050200fb8468803ee112600fb82e8803ee0f1e00fb80dd803ee0a4a00fb854f8114a015b03d30056c138c015b05730056c172c015b05290056c0de4015b0abf0056c2474015b05a50056c17bc015b000d0056c2cac015b03d70056c294c015b06550056c2b64015b0a510056c1d5c015b03a10056c29bc015b07170056c09cc015b022b0056c1744015b01df03c7401ee1312007b852d801ee141a007b852c801ee0192007b82d2801ee001a007b82b9801ee0b0e007b8339801ee0d36007b8351801ee020e007b803d802b6015a00fb822a803ee0cf200fb80d18181a015b03cf0056c2624015b0a5b0056c2834015b091d0056c0f4c015b04e30056c15cc015b05cb0056c1694015b05ef0056c161c015b06730056c1a6c015b06a30056c227c015b06cf0056c14a4015b03d10056c1214015b0ae90056c02b401f70469007dc1a9c01f7069f007dc245401f70695007dc28cc01f70a87007dc1a2c01f70665007dc1b0401f70b41007dc226401f70667007dc1ab401f706c5007dc05a401f701a3007dc238c01f70109007dc1fdc01f707f1007dc237401f70af9007dc25ec01f70acd007dc29d401f7067f007dc294c01f706cb007dc1aac01f70547007dc03ec0d9101a381e98068e0a5201a382718068e08da01a3833e8068e159a05ea80b4c15cc02d3058700b4c19cc02d3069b00b4c1a8c02d3089900b4c199c02d3000d00b4c2ba402d3089f00b4c1b1c02d3046100b4c1b4402d305eb00b4c11b41649010780068041e0ae6010782c38041e0ce60107834d8041e0d46010781e98041e0a52010781e88041e090a01078083805a602ca01698236805a60c0e01698234805a60d4e0169834f805a6150e016980b6805a6161e016982d9827aa02cb000d00b2c227c02cb046f00b2c2bb402cb0a5500b2c05b412f1010784c48041e0bde010782b98041e0b0e010783398041e0d36010783518041e07a6010782948041e09c60107833b8041e0cf2010782178041e01e2010783538041e0d3e0a2a803dc003400f70573003dc161c00f70673003dc1a6c00f706a3003dc2ba400f7007b0083c1154020f044d0083c19e4020f044f0083c24d4020f0923049b401ee001a007b82b9801ee0b0e007b8339801ee0d36007b8351801ee07a6007b8294801ee07a2007b8242801ee15d2007b844f801ee015a007b8234801ee0d4e007b834f801ee122a007b834a801ee1466007b8543801ee0d16007b8332801ee0d82007b85a0801ee1132007b8333801ee0d5a007b85ac801ee0d8a007b84b9801ee0fee007b83f8801ee11ba007b80d3801ee121a007b836381b4200d303d30034c138c00d305730034c172c00d309890034c17bc00d3000d0034c2cac00d303d70034c0f4400d303bf0034c25fc00d305ad0034c084c00d305510034c152c00d30ab10034c1a7c00d3065f0034c0d2c00d303450034c1a9c00d306650034c0f1400d307090034c0f3c00d303730034c0de400d304690034c19dc00d306eb0034c2b9400d3089b0034c246400d30a0d0034c17b415b9001384c48004e0036001380068004e1656001381e98004e0a52001381e88004e090a001385748004e113e00138009801a6079e00698178801a60662006981b9801a606ee00698034801ee00f6010784bf8041e0b5a010781098041e15620107834f8041e0c3e0107848c8041e0d82010783538041e08d20107833b8041e0c0e010782368041e0bd6010783688041e1126010783638041e1432010780b48041e02ca08b8803dc032400f705a5003dc03b400f500c980068032611ee00c9857580326166a0a0c803dc262400f702e7003dc03c400f702ed003dc003400f70b2b003dc15cc00f70587003dc19cc00f7069b003dc1a8c00f703d3003dc14a400f703d1003dc121400f70ae9003dc227c00f700c9003dc11a400f706a7003dc29d400f706ab003dc1a7c00f70915003dc1a5400f70991003dc1a2c00f706c1003dc226400f70667003dc1ab400f706c5003dc295c00f70875003dc01ec020f01b50083c2834020f0995059c403c6001a00f1822a803c6089e00f18567810ba01db000d0076c2cac01db03d70076c15cc01db06eb048740326001a00c9844f803260c0e00c98236803260bd600c98368803260d8e00c98449803260cfa00c985958032607a600c982948032607a200c982428032615d200c982c3803260ae600c98064803b60d3e00ed848a803b60d2a00ed8576803b60d1600ed84c9803b60d8200ed80db803b6113209688064c00340193089f0064c11b4019305eb0064c1b44019306c70064c2254019308930064c19f401930b2b0064c1b3c01930ae90064c0f44019306a90064c19d401930af50064c04bc019301230064c064c0193019f0064c06dc019309930064c27cc019304c10064c12fc01930ad70064c068c1035) (ReplayFast.packedGroup 3 0xb98463802e600ae00b983f7802e609a200b9805c806360d96018d851f806360a8e018d80c681b220337000d00cdc2cac033703d500cdc227c033706cf00cdc0f4c033704e300cdc2ba40337057300cdc0f440337006b00cdc1fbc0337009b00cdc132403370a9300cdc066c109500fb832b803ee0cca00fb82b9803ee0b0e00fb8339803ee0d3600fb8351803ee0cf200fb8303803ee08da00fb8574803ee0cee00fb8353803ee0d3e00fb81e9803ee09c600fb82e5803ee120e00fb8217803ee122a00fb852c803ee113e00fb8006803ee163200fb8563803ee0bd600fb822a803ee015a00fb8329803ee06f200fb852d803ee0a5200fb80b4803ee0eae00fb8435803ea02d303d300b4c138c02d3))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xb98006802e6165600b981ea802e60b0e00b98339802e60d3600b98351802e6113e00b98367802e615d200b981e8802e608aa00b9832b802e6089a00b9833b802e60cf200b98217802e60cca00b98596802e60d4e00b98303802e600fe00b980d3802e60d3e00b98236802e6122a00b9858c802e6158e00b9807d802e60fbe00b983ee802e60336) (ReplayFast.packedGroup 1 0x2e6131200b981bc802e614b600b98506802e607a600b98271802e60ae600b982e5802e6120e00b9852c802e60192))))
def a2 : List (Nat × Nat) := [(9,0x6941a20ce0608140040010), (52,0x1a5072834019c0c105802440a0020), (61,0x34a0e4070034019c0c105702440a0020), (86,0x1a507883901c20d00668304160091), (92,0x34a0e4070834019c0c1058024409c020), (100,0x1a5067030412205f), (118,0x34a0ee072030415e091), (120,0x1a507003381980ae048814009c020), (131,0xd284001c80e106803201820bd05802a413a091), (178,0xe061a507202b80de04f), (180,0xe826220d284b81e20e407083401820b0056824410207f03700c405e00e), (205,0x70332f069425c10007203041600a003f81ec0ee06e01880bc05a00e), (209,0x6ef0d283c41c80e004882040fe040)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3380d3800ce0282003381f4800ce113e00338367800ce13f600338303800ce08da003384fb800ce0bd6003382d7800ce0036003382f7800ce09c600338019800de07ea00378535800de037a003781e7800de0c0a08948019c0f4c006705290019c16bc006705ef0019c003400670b2b0019c138c00670ae90019c15cc006703790019c1734006705dd0019c2c2c006706050019c228400670ab904c9400ae1312002b800d800ae001a002b844f800ae0d9e002b81e8800ae090a002b81e9800ae0a52002b82b9800ae14c6002b8009800ae0056003381fd800ce0cda003381f8800ce14c2003381f9800ce0cde00338342800ce0d3e00338360800ce0d4e003384fd800ce156200338234800ce0c0e00338236800ce13e600338019800de141a0037858a800de132e0aa08019c26240067001b0019c004c0067002b0019c0fcc0067000d0019c0fec006703d30019c14a400670a610019c1a7c006706a70019c262c006703d10019c12140067066d0019c1a14006706c10019c2ac4006703f10019c2cac006703d70019c138c006705730019c1c1c006705cf0019c2af400670abf0019c0de4006d002b84c4800ae001a002b8595800ae07a6002b8271800ae15d2002b82b9800ae0b96002b8064800ae00d2002b8483800ae14b6002b852c800ae141a002b803d800ae06f2002b8056800ae0172002b80dd800ae01f6002b8019800ae08d2002b804c800ae0d3e002b8354800ae01fe002b8086800ae0212002b8085800ae165a002b83f1800ae0fd2002b82cd800ae0862002b8332800ae005600b782e1802de020a00b7823c8162a0057000d0015c2cac005703d50015c2ba40057085d0015c00ac016f07ef005bc02dc124900ff8056803fe0d5200ff8303803fe08da00ff81e9803fe09c600ff82b9803fe0b9600ff8483803fe037600ff852c803fe019200ff844f803fe0d9e00ff8294803fe07a200ff8242803fe0fee00ff83f8803fe020600ff8082803fe020200ff80b4803fe091e00ff844c803fe0c5e00ff8360803fe01fe01df84fd8077e13f206c880b4c003402d3089f00b4c181c02d3046d00b4c17ac02d306d100b4c1b1c02d300ad00b4c194c02d3037900b4c296c02d30a0d00b4c0f4c02d304e300b4c15cc02d305cb00b4c241c02d30a5900b4c14a402d3097100b4c274c02d308c900b4c21ac02d309b700b4c1d5c02d3073500b4c0be415710099800680266113e009983038026608da009982f5802660da200998363802660d9e009981e9802660a52009981e880266090a00998574802660b0e009982b980266122a0099834a80266146600998345802660cca00998360802661132009985ab8026602120ae28019c0f4c006704e30019c15cc006705cb0019c0324006700690019c241c006709890019c296400670a5b0019c28340067007b0019c0de4006700b90019c06ec006700fb0019c02b4006706530019c003400670b2b0019c0f54006705870019c19cc0067069b0019c1a8c006705290019c0f44006704850019c2ba40067089f0019c1a9c0067069f0019c2454006706950019c28cc00670a870019c1a2c006706650019c1b0400670b410019c2264006706670019c1ab4006706c50019c077c006706d10019c1b1c0067022b0019c11b400670ac70019c05a4006707570019c19c40067086b0019c01ac00670b110019c1fbc006701090019c2174006707e30019c1fa4006705c30019c0264006700330549408ae001a022b844f808ae15d2022b8064808ae1312022b81e9808ae09c6022b82b9808ae0b96022b8034808ae120e022b852c808ae14b6022b8506808ae00f6022b805c808ae0376022b8294808ae07a2022b8242808ae0d4e022b834f808ae150e022b82c3808ae1466022b8332808ae0d2a022b8345808ae0d82022b8339808ae0d36022b8351808ae1132022b8333808ae122a022b8356808ae0d8a022b80ef808ae0da2022b8363808ae1682022b81bc808ae01f6022b8056808ae0ca6022b84bb808ae11c6022b80b4808ae0212022b83ab808ae10d60b1080efc2d0403bf05eb00efc237403bf046d00efc042411c501bb8006806ee0ae601bb82c3806ee0ce601bb834d806ee0d4601bb81e9806ee0a5201bb81e8806ee090a01bb80b2806ee08da01bb8303806ee08d201bb8353806ee0d3e01bb8543806ee02da01bb8587806ee0b6609ea807dc0f4c01f70529007dc0f4401f70485007dc063401f70469007dc1a9c01f7069f007dc03ec150d018d800680636113e018d83678063607a6018d82948063609c6018d81e880636090a018d8574806360ae6018d83038063608da018d82f5806360da2018d8363806360176018d808480636034e018d83fb806360fe2018d83ef806360fba018d826380636099e018d8597806361096018d844c806361196018d836080636009a018d84fc81b220177000d005dc227c01770607005dc11b4017705eb005dc1b44017706c7005dc2cac01770ae9005dc2cb4017707e3005dc1fa40177059b005dc19940177009d005dc06d4017707f7005dc2a740fe1009d8006802761656009d81ea8027615d2009d83ef802760fba009d804e802ee01760924807dc003401f70573007dc161c01f70673007dc1a6c01f706a3007dc0f4c01f70529007dc0f4401f70485007dc2ba401f7089f007dc245401f70695007dc28cc01f7068b007dc199401f706c1007dc2d0401f70899007dc199c01f706ad007dc1b1401f700fb00c6c1b1c031b06d100c6c17ac031b08dd00c6c11b4031b01090471403ee07a600fb8294803ee07a200fb8242803ee0ae600fb82c3803ee0d2a00fb8345803ee0d8200fb844c803ee001a00fb8595803ee07aa00fb8574803ee01f6018d8596806360fc6018d83f48063612e6018d823480636036a018d8353806360fbe018d83ee80636013a018d805d82a4a01f703d3007dc14a401f703d1007dc121401f70573007dc161c01f70695007dc1a2c01f706c1007dc226401f70915007dc2ba401f70109007dc069c1319) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x698360801a6156200698530801a60d3e00698015801a600660069816d801a6001a006981fd801a61656006981eb801a6148e00698506801a607e600698353801a608d2006984a1801a60ae600698531801a60cde00698574801a615b60069847d801a6130a006980a0801a605a60069816b801a615ea006981fa801a60382006980de801a6079e0069855a801a607ee00698303801a608da006982f5801a6112a0069801b801a60b4a00698271801a61112006981f7801a607da006981f4801a6113e00698367801a613f6006984fb801a600fe00698589801a60b5e006982f7801a607aa006984f2801a60d1e00698361801a60eae00698346801a6062600698035801a6069a006983f7801a6062e006981c9801a60b1a0069839d801a606f60069828b801a60ece0069835a801a6059a00698092801a60e9e006983ea801a604c600698554801a607d60069804a81b62006f05a5001bc0034006f0b2b001bc0f5c006f0573001bc0f4c006f0529001bc138c006f0889001bc1c5c006f0a6f001bc0a54006f0297001bc098c006f0757001bc1744006f0313001bc2294006f05190445400ce07e6003381e8800ce090a003381e9800ce0a52003382b9800ce14c600338337800ce15d200338530800ce001a00338595800ce07ae00338015800ce148e00338506800ce07f60033834f800ce0d4e00338234800ce1286003384c4800ce0cda00338342800ce0d8200338558800ce15b60033847d800ce130a) (ReplayFast.packedGroup 0 0x6984c4801a60036006981e9801a60a52006981e8801a6090a00698336801a60d0a))))
def a3 : List (Nat × Nat) := [(21,0x34a0ce0608140040010), (25,0x6941a00c10480140040010), (27,0xd284001fa0f907883901820bf05802800f8078), (52,0x6941820ac0480140040010), (76,0x6b131106941c8050027808003e00e), (78,0x1a50bf02000fe06e02f0154036017), (93,0x1ac434a11e04001b80bc050027808003e00e), (125,0x6942000e406082c015c0a004001b80bc050027808003e00e), (180,0x358997c34a14e07883901c20d0067030416009104081b80b4054), (198,0x1ac434a0e404001b80bc050027808003e00e), (221,0x1a507202b80de04f)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5781e280d2a006703d30019c152c006705510019c2624006705ef0019c0034006705290019c138c006705730019c00cc00af00570042c0b9c010b034b0042c021c010b07090042c21341051005784bf8015e0d3e005783538015e07a6005781e88015e0426005782d68015e0c3e005780068015e113e005782348015e0c0e005782368015e0bd6005783688015e0d8e005780198015e13160057833b8015e079e0057832f8015e0cca005782948015e090a005785588015e0d82005782a58015e0aa2005784c48015e0bde005785748015e010a005780598015e141a005782f68015e012a005785b18015e00ae00b78178802de078a034a8059c00cc016703cf0059c00340167089f0059c25fc0167069f0059c1a9c016704690059c181c0167046d0059c17ac016706d10059c1b1c016703d30059c14a4016703d10059c121401670ab10059c1b04016702130059c16b4016709890059c2cac016703d70059c138c01670ae90059c15cc016708530059c17cc016702ef0059c0bb4016703310059c1dc4016709190059c2b2401670aa30059c24ec0167074b0059c1dac016704e90059c15ec016706f30059c140c0167051302bf4021612fe0085834f802160d4e008581e98021607a200858109802160b5a0085830f80216001a0085844f8021608d2008583038021608da008582f5802160da200858363802161316008581e7802160a520085824280216156200858360802161312008585958021607ae008582718021615d2008582b98021600f600858042802ce010e00b38177802ce05da00b38198802ce03d600b3848c802ce15ea00b38564802ce028200b38551802ce012a00b38506802ce127600b382bf802ce0e9600b383b5802ce09e600b3827c815ea012b097f004ac1a7c012b06a7004ac0f4c012b03d1004ac084c012b05ad004ac187c012b000d004ac227c012b0469004ac181c012b046d004ac17ac012b06d1004ac1b1c012b098b004ac19dc012b065f004ac1994012b0b2b004ac17b41659008781e98021e0a96008782a88021e0bde008780068021e0a52008782718021e0696008783c88021e0ade07088042c25fc010b069f0042c1a9c010b03d30042c0f44010b02130042c16b4010b061f0042c0034010b089f0042c11a4010b06070042c11b4010b05eb0042c1b44010b06c70042c262c010b06770042c0f3c010b065f0042c1994010b054b0042c1544010b09890042c17bc010b05290042c15cc010b01ef0042c1f14010b034b0042c0f14010b07090042c015c010b00850043c2834010f05ed005d40216001a008585958021607ae008581e9802160a5200858271802160ae60085849d8192a006703d30019c152c006705510019c0f44006702130019c16b4006709890019c17bc006705290019c138c006705730019c1804006702df0019c2194006707910019c1d740067034b0019c2134006703c50019c0cac006706150019c2a8c006700330042c2834010b05d90042c01ec010b07a30042c144c010b04e70379401ee06fe007b828e801ee09ee07528035c0f3c00d7000d0035c227c00d7097f0035c1a7c00d706a70035c11a400d706070035c11b400d705eb0035c1b4400d706c70035c0f4c00d705290035c0f4400d704850035c2ac400d706c10035c084c00d705ad0035c187c00d709890035c2cac00d70ae90035c0dc400d7036f0035c246400d70a190449401a60c9e0069802d801a612fe0069834f801a60d4e00698234801a60c0e00698236801a607a6006981e8801a60426006982d6801a60cbe00698332801a6001a00698595801a6113e00698367801a609c600698574801a60ae600698507801a614160940802dc021400b7008704a04015e079e005780068015e113e005784bf8015e0d3e005783538015e08d2005783038015e08da005782f58015e0da2005783638015e07a6005782948015e07a2005782428015e1562005783608015e1312005785958015e15d2005780a08015e034e005785af8015e06e2005781ba8264a006703cf0019c00340067089f0019c25fc0067069f0019c1a9c006704690019c181c0067046d0019c17ac006706d10019c1b1c006703d30019c0f44006702130019c16b40067065f0019c19940067061f0019c262400670b2b0019c2ba4006709430019c18e4006709850019c249c006701a70019c19f4006703710019c0dd41325002b84c4800ae0bde002b8006800ae1656002b81eb800ae0ae6002b82c3800ae0ce6002b834d800ae0d46002b81e9800ae0a52002b8271800ae0036002b8015800ce148e00338506800ce0066005785938015e0b96005783008015e05be0057850b8015e12fe005782d68015e0aa2005782a58015e142a005783c88015e0eba0057834f8015e0c3e0057832f8015e068a005781a58015e109a005783538015e0cce005783328015e079e005781bc8015e0656005782348015e14be0057857a8015e1546005780a08015e0c720b2c8019c003400670b2b0019c0f5c0067002b0019c291c00670a0d0019c26240067001b0019c17bc006703d50019c0f44006704850019c0f4c006705290019c27940067068f0019c1b0c0067089f0019c1b3c006705730019c298c00670ae90019c0fec0067066d0019c2984006703f30019c19bc006706850019c1a7c006706c10019c1a9c006709fb0019c2ac4006704690019c16bc00670adb0019c181c006709430019c0fa4006708fb0019c11b4006709850019c17ac006709f70019c05040067007f0019c2c4c00670033002bc0b6c00af02d7002bc0b4c00af03f5002bc0fb400af0af5002bc0fbc00af01c1002bc06f400af03cf002bc2ad400af03f7002bc225400af0037002bc0ad400af0069002bc0e6400af031f002bc231400af034d002bc016c00af00570035c0c2400d707ef0035c1b2400d703970035c1dd400d7037f0035c148400d707730035c1ae400d7037d0035c136c00d701310035c170c00d700fd0035c1b4c00d708690035c2aac00d709750035c02cc0dc1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x3381e8800ce090a00338558800ce0d8200338109800ce0b5a0033830f800ce0a96003382a8800ce0aaa00338015800ce0c9e003384c4800ce0bde00338595800ce07ae00338271800ce15d2003382b9800ce00660057802c8015e068a005781e28015e05be005781778015e05da005784c58015e0e120057848c8015e0ade005780e38015e00ae0085849e8021614320085850680216036e00858449802160c920085849d802160fbe008581e3802160e6200858390802160f7e0085829c802160a3606fa8019c00340067089f0019c25fc0067069f0019c1a9c006704690019c181c0067046d0019c17ac006706d10019c1b1c006703d30019c0f44006702130019c16b40067065f0019c1994006705730019c161c006706730019c1a6c006706a30019c187c006706670019c152c006705510019c00ac0067064f0019c2624006705ef0019c2cac006704e30019c0f3c006700330042c1924010b05c10042c2834010b0a5f0042c2464010b00570042c0b7c010b034b0042c0f14010b032b0042c2a8c010b005b0042c18e4010b0a3900344015e001a0057844f8015e12fe0057834f8015e0d4e005782348015e0c0e005782368015e0bd6005783688015e0d8e005781e98015e07a2005781098015e0b5a0057832f8015e0cca005782948015e090a005785588015e0d820057830f8015e0a96005782a88015e1312005782f78015e15d20057833b8015e012a005782f68015e0282005784908015e127a) (ReplayFast.packedGroup 1 0xce001a0033844f800ce12fe0033834f800ce0d4e00338234800ce0c0e00338236800ce0bd600338368800ce0d8e003381e9800ce0a52))))
def a4 : List (Nat × Nat) := [(21,0x1a50608140040010), (25,0x6941ca0b00488140040010), (45,0x1a5072810406202f), (52,0x1a5097039418008003700bc04000e), (53,0x6942020fd07281b80a0020), (61,0x6602b013608d), (74,0x34a11e072833804001f)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x10d81e280436001a010d852d80436141a010d847b8043607a2010d85988043608aa010d821280436009e0a5c807fc10e401ff01bf021b402ee07a600bb8294802ee131200bb8185802ee0b1a00bb8114802ee045e00bb82d9802ee016600bb82b9802ee09c600bb841d802ee0c9e00bb818c802ee0abe00bb82b2802ee017600ff807f804360b82010d8081804360ade07688081c262402070a5b0081c2834020705730081c0f4c020704e30081c20ec020705ef0081c0034020705290081c2ba402070a590081c03c4020701bb0081c2cc402070a4d0081c19f4020709770219403fe131200ff852d803fe141a00ff8059803fe0ae600ff81e9803fe09c600ff841d803fe0bde00ff8006803fe0a5200ff8574803fe129200ff83c7803fe0f6e00ff852c803fe06fe00ff83a9803fe0a4a00ff82d0803fe01e200ff80dd803fe166200ff8526803fe0cfa00ff84bb810ca017703d3005dc14a401770989005dc0c2c0177058d005dc159401770561005dc158c01770317005dc157c01770319005dc08b401770229005dc08bc01770313005dc16cc01770a5b005dc15cc017704e3005dc20ec0177064f005dc003401770b2b005dc0f5c017703d5005dc1bfc017700bb007fc252401ff0a49007fc1e3c01ff07b7007fc163c01ff037f007fc01ec01ff057b007fc1d4c01ff04ed007fc148c01ff073d007fc1e6c0cb900bb82d9802ee131200bb852d802ee141a00bb82b9802ee07a600bb8271802ee107600bb82f7802ee001a00bb8294802ee15d200bb82e0802ee0dee00bb805d803fe070200ff82b7803fe01e200ff80dd803fe166200ff8526803fe0cfa00ff84bb810ca01770529005dc138c0177075b005dc2a940177007b005dc1bb4136500b382b9802ce07a600b38271802ce107600b382f7802ce0a5200b38300802ce05be00b382d7802ce148200b38501802ce149200b381a4802ce068e00b38322802ce0c0a00b38059802ee0b6600bb8185802ee045e00bb83a6802ee0eb600bb82b1802ee06fe00bb8290802ee0b7e00bb83a9802ee0a7600bb826d81bba016705730059c0f4c016704e30059c20ec016702df0059c17bc016705290059c16bc016703490059c0d1c0167006b0059c1914016706010059c292401670a030059c2904016707570059c1d94016705b70059c0c6c016705590059c1d6c016705bf0059c145c016706f30059c26b4016704db04d7401ae07a6006b8294801ae0ae6006b8189801ae0612006b82dc81d5a0067002b0019c193c006709890019c003400670b2b0019c0f5c006703d30019c14a4006703d10019c121400670ae90019c227c006705450019c25fc006705ad0019c084c006705550019c152c00670ab10019c1a7c0067061f0019c197c006706c10019c1a9c006706650019c11a4006706070019c11b4006705eb0019c1b44006706c70019c00cc00d7039d0035c07cc00d702490035c2a8c00d700570035c021c00d7006b0059c02dc016700b3005dc22e4017700bb007fc2c6c01ff0919007fc28e401ff0a19007fc281c01ff0069007fc224c01ff0817007fc18e401ff03a3007fc283401ff0aaf007fc1cc401ff092f007fc098c01ff05370380402ee0c9e00bb834f802ee0d4e00bb8234802ee0c0e00bb805b802ee001a00bb844f802ee08da00bb82f5802ee0da200bb8363802ee165600bb81e9802ee09c600bb8574802ee0ae600bb82e0802ee0bba00bb8399802ee10aa00bb844e802ee114200bb81db802ee0cea00bb844d802ee112600bb8042802ee030a00bb80ab802ee032200bb80d9802ee0fea00bb8424802ee03320974805bc0034016f089f005bc11b4016f05eb005bc1b44016f06c7005bc0f4c016f04e3005bc15cc016f01c3005bc071c016f0893005bc19f4016f05c1005bc1774114100b38551802ce010e00b38006802ce113e00b384bf802ce0d3e00b38353802ce08d200b38303802ce08da00b382f5802ce0da200b38363802ce07a600b381e8802ce042600b382d6802ce0cbe00b38332802ce0c3e00b38574802ce016600b78506802de0c7200b7848d801a201670aa30059c021c016703d30059c14a4016704e30059c193c016700570059c18040167000d0059c227c0167097f0059c1a7c016706a70059c11a4016706070059c11b4016705eb0059c1b44016706c70059c0f44016704850059c2ac4016706c10059c084c016705ad0059c187c0167054b0059c1544016705550059c2cac016703d70059c2ba4016705730059c1924016705d90059c24bc016700b3005bc2254016f089d005bc2464016f0a19005bc281c016f0893005bc2054016f083f005bc0e9c016f0789005bc0a040e4d00b382ec802ce001a00b3844f802ce0c0e00b38236802ce0bd600b38368802ce0d8e00b3830f802ce15d200b381e5802ce010a00b380ca802ce036600b38503802ce0fba00b383fa802ce0cfa00b3824e802ce161a00b38399802ce0e5a00b3833d802ce135200b3829c802ce0a3e07a28035c021c00d7039d0035c262400d7033300354021e001a0087844f8021e12fe0087834f8021e0d4e008782348021e0c0e008782368021e0bd6008783688021e0d8e008781e98021e07a2008781098021e02d6008780b3822e200d703cf0035c003400d7089f0035c25fc00d7069f0035c1a9c00d704690035c181c00d7046d0035c17ac00d706d10035c1b1c00d703d30035c0f4400d702130035c16b400d7065f0035c199400d705290035c121400d70ab10035c1b0400d709890035c138c00d70ae90035c15cc00d7006b0043c226c010f00850043c03cc010f0a070043c01a4010f067d0043c18e4010f08590506402160c9e0085840b802160c420814802bc2a8c00af000d002bc227c00af097f002bc1a7c00af06a7002bc11a400af0607002bc11b400af05eb002bc1b4400af06c7002bc0f4c00af03d1002bc084c00af05ad002bc197c00af0665002bc154400af0989002bc17bc00af0677002bc1c2400af0603002bc05b400af0a7b002bc0f3c1661) (ReplayFast.packedGroup 3 0x15783398055e0d36015783518055e15d20157803f8055e0216015785968055e12e606788092c0034024b05730092c161c024b06730092c1a6c024b06a30092c116c024b0ab70333402ee0b6600bb81ca802ee001a00bb84c4802ee016600bb852d802ee141a00bb847b802ee0ae600bb81e9802ee09c600bb841d802ee0c9e00bb82f7802ee0b0e00bb8339802ee0d3600bb8351802ee0a5200bb8189802ee0176012581a480496078a012582d58049614b20125808680496024a015780e18055e08b60157855b8199a024b05730092c161c024b06730092c1a6c024b06a30092c2ba4024b04590092c224c024b04350092c10ac024b09030333404361312010d81e9804360a52010d82d58043614b2))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x16b8294805ae15d2016b82fa805ae1512016b8219805ae086e016b8332805ae0d3e016b82e0805ae063a016b84c2805ae0d4e016b8329805ae0212016b8234805ae10d6097080b3c0f4c02cf03d100b3c013c02cf089f00b3c1b3c02cf0ae900b3c25dc02cf080300b3c11b402cf006503654055e001a0157847b8055e1656015782b98055e0b0e) (ReplayFast.packedGroup 1 0x5ae1312016b852c805ae001a016b852d805ae141a016b847b805ae0ae6016b81e9805ae09c6016b841d805ae1656))))
def a5 : List (Nat × Nat) := [(25,0x34a0e50488140040010), (43,0xd283941a00ce0570244082020), (53,0x34a0f907883b41d20e4), (66,0xb4c14006002b015008003e80f8060020), (67,0xd283940de02f), (89,0x34a100078839019e091), (91,0x37786942000d00678244102041), (93,0x6942000e907203401800a90488140060020), (127,0x1fc0fc057020408202e), (129,0x1a507703901c00d0067033015c0910280104060020), (134,0x34a0ef072034019c0ac0488200082020), (146,0x6941c80ae03f01b80bc041014008003e00e), (171,0x1a509783380dc054028008003e00e), (179,0x1a509703a81c80ce037014006002f016808003e00e), (181,0x34a0ed072034019c0ae05482440f806e030015005c020)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x10381738040e05de010382c38040e0ce60103834d8040e0d46010385748040e020601dd823080776085201dd822b807760cfa01dd822780776089601dd821e807760cce01dd84ea80776018e01dd80ce80776020201dd801a8077613ae07ec8081c0034020709890081c02cc020705730081c2cac020703d70081c243c0207093b0081c2834020708f70081c0e6c020702ed0081c0b9c020702ef0081c161c020706730081c1a6c020706a30081c0f4c020703d10081c06f402070b050081c1f64020704550081c1134020706790081c1094020704470081c040c03bb043b00eec050403bb09d300eec013c03bb0af70579404360ae6010d8006804361656010d81eb80436121e010d849d8043607a6010d8271804360a52010d82b7804361312010d805d8043605ce010d8177804361076010d82f7804360eae010d808680776063e01dd81a680776038201dd82c680776061201dd82ad8077611a201dd846d807760ed201dd812a80776047a01dd82cb807760e4e01dd84d2826d2038303d300e0c138c0383052900e0c15bc0383000d00e0c2cac038303d700e0c15cc0383023500e0c18fc0383019100e0c1974038301dd00e0c0a040383084300e0c1e94038309ab04dc405b6001a016d847b805b60ae6016d82c3805b60ce6016d834d805b60d46016d81e9805b60a52016d81e8805b6090a016d8574805b6113e016d8230805b611fe016d8211805b608ae016d833e805b6089e016d8221805b60896016d8026805b60cce016d8303805b60d5a016d8234805b60cfe016d8353805b615da016d834f805b610ea016d834a805b60212016d8345805b60d8209448086c0034021b09890086c02cc021b05730086c2cac021b03d70086c243c021b093b0086c2834021b08f70086c0f4c021b04e30086c14a4021b056f0086c02ec021b02e70086c0bbc021b083b0086c193c021b0ae90086c05b4021b063f0086c04340383019500e0c11840383045700e0c117c03830af100e0c06fc038300ef0448406560ae601958006806561656019581eb80656121e0195849d80656141a019581cd806561312019581768065605ce019580598065602ce0195858280656038e019580e68119a02db057300b6c262402db03d300b6c138c02db083b00b6c17bc02db016d00cac0d34032b052900cac1d5c032b000d00cac02cc032b0b2b00cac0f5c032b090f00cac24ec032b0a0d00cac23dc032b039b00cac02ec032b02ed00cac0b9c032b02ef00cac193c032b058700cac19cc032b069b00cac1a8c032b0ae900cac08ec032b023500cac1e2c032b058d00cac0e84032b030900cac0654038301bd00e0c2c140383067900e0c107c0383045100e0c25ac038300af00e0c0534102d01bd80e3806f603a6046480cac193c032b000d00cac2cac032b057300cac161c032b067300cac1a6c032b06a300cac2ba4032b089f00cac0f4c032b03d100cac1184032b042300cac1174032b045700cac117c032b044f00cac292c032b004d00cac070c032b066700cac23bc032b0aed00cac19fc0d5901918006806461656019181eb806460ae60191831f8064614de077480b6c003402db0b2b00b6c256402db03d300b6c15cc02db052900b6c1d5c02db03d700b6c243c02db093b00b6c138c02db056f00b6c262402db00bb00b6c0b9c02db02ef00b6c02cc02db083b00b6c0cec02db05b900b6c08fc02db063f00b6c2bec02db010d00b6c05b40323073100c8c1c840323051b0386405b6001a016d84c4805b60166016d82b9805b61656016d81eb805b6121e016d849d805b6141a016d847b805b605de016d8327805b615d2016d80b68064608c20191822e8064608ae0191822f806460386019185788064601de089080b6c15cc02db000d00b6c2cac02db03d700b6c243c02db093b00b6c283402db039b00b6c262402db02ed00b6c0b9c02db00b300b6c059c02db0b0500b6c071c02db01d302324059e001a016785958059e07ae016782b98059e0cba016781d28059e141a0167847b8059e08aa016782268059e15aa0aee8086c2834021b064f0086c2ba4021b09650086c242c021b08ff0086c2424021b012f0086c0734021b0b450086c05341121010380068040e08aa010382278040e1576010385688111a01770989005dc02cc01770573005dc0f4c017704e3005dc20ec0177064f005dc17bc01770529005dc02ec020707570081c0434020703490081c0d1c020706450081c191c020706050081c16dc020705b90081c08fc0207055b0081c055c0207010300b3c15bc0ed1015781e98055e09c6015782b98055e0b82015783d88055e0f1e015783798055e0a0e0157828c8215a021b000d0086c2624021b0a5b0086c2834021b08f70086c2cac021b089f0086c1b3c021b03d30086c14a4021b0ae90086c0f14021b05ab0086c2964021b010d00abc055c02cf016700b6c17d402db042f00b6c25e402db0a8900b6c199402db069f00b6c261402db06a700b6c042402db0aa102344059e001a0167847b8059e1656016781e98059e0a52016781e88059e090a016785748059e13ca016783fd8059e1006016784678059e0d220167820f8059e0d820167845a8059e0d0a06648086c0034021b08f70086c2ba4021b048f0086c1244021b059b0086c1134021b04310086c1084021b06650086c2d04133900bb8006802ee131200bb8059802ee14b600bb8506802ee11ee00bb82b9802ee07a600bb8271802ee107600bb8327802ee0bde00bb8294802ee15d200bb81ca802ee0b6600bb805d80436068a010d81a380436078a010d82d5804360abe010d80868059e14b2016780928059e037e016780e38059e02da016782cd8059e089a016782188059e084e016783328059e1682016680b6c262402db0a5900b6c16cc02db000d00b6c296c02db0a0d00b6c23dc02db03d300b6c14a402db03d100b6c121402db0ae900b6c279402db015700b6c05ac02db07fb00b6c200c02db016700b6c109402db068d00b6c22d402db06c100b6c1a140cc9) (ReplayFast.packedGroup 3 0x3950013c2624004f00b30013c2834004f08f70013c02ec004f02ed0013c0b9c004f02ef0013c0f4c004f04e30013c20ec004f064f0013c161c004f06730013c1a6c004f06a30013c14a4004f03d10013c1214004f0ae90013c151c004f030b0013c1d54004f073b0013c1d3c004f037d0013c136c004f037b0013c0764004f06f10013c1744004f03b50013c14d4004f038b0013c1834004f01030013c1254004f0a8d0013c2a2c004f06670013c1a7c004f08f90013c2a0c004f0a3d0013c2d0c004f002700eec02c403bb00ef00eec1b7403bb07e300eec049c11fd010384878040e0476010381cb8040e001a010384c48040e0166010382b98040e1656010381eb8040e1276010385068040e11ee))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1dd827180776107601dd82f780776001a01dd8595807760a5201dd811d80776004e01dd82c680776062e01dd82b680776069a01dd81898077611a201dd8393807760e4a01dd829381e1a004f090f0013c0034004f0b2b0013c0f5c004f05730013c24ec004f023b0013c1e2c004f02630013c095c004f02430013c0e5c004f010d0013c16cc004f) (ReplayFast.packedGroup 0 0x1dd8086807760b6601dd8487807760ae601dd84c48077607a6))))
def a6 : List (Nat × Nat) := [(19,0xd284001dc0e7072030015e0ab0488140060020), (93,0x1a508003901a00c00488140060020), (129,0x6942000f807703901ae0d105782b015609102e0140082020), (134,0x6942000ee072030015e0a80488140060020), (171,0x6942000fc07083401980c805802a012208c), (179,0x34a0ce05b0278122061027010404000e), (182,0x34a0e407003381980c8054018004001f), (200,0x34a0ee07602fc1600af05682a811c08c), (202,0x1a508003f01dc0e406882d815e091030810404000e), (222,0xfe07c02040c2041), (224,0x1a508003f41dc0ec07583801980bf05802bc15a091), (238,0xd284001fa0ee072030015e0ab0488140060020)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x71834d801c60d46007184c4801c60166007181e9801c609c60071841d801c60bde00718294801c60b560071854a801c6001a00718595801c607ae00718487801c6127600718506801c6073600718502801c605da007180b6801c6070600718015801c60c9e007183ab801c6009e00718582801c60cf200718303801c608da007182f5801c60cee00718353801c611ee007182b7801c6067600718184801c60b1a0071811a801c603820071831f801c6112a0071857e81a82009f05730027c0f4c009f04e30027c20ec009f05ef0027c14a4009f05ab0027c2a54009f0a050027c243c009f000d0027c071c009f01cd0027c06f4009f04670027c0c7c009f034d0027c0704009f030902c6400be1312002f8176800be0ae6002f8006800be1656002f81eb800be07a6002f8294800be0b56002f8487800be1276002f8506800be09c6002f841d800be0bde002f854a800be140a002f82b7800be0736002f8059800be0706002f8015800be0c9e002f82d9800be009e002f8017801c608aa00718582801c603a6007180e6801c6037a00718233801c60626007181a6801c6062e007182c6801c604360071846d801c604ae00718131801c61072007180e1801c60a6a074e8027c0034009f08f70027c15cc009f05870027c19cc009f069b0027c1a8c009f03d30027c14a4009f03d10027c1214009f0ae90027c227c009f08ff0027c10a4009f04570027c19f4009f044f0027c110c009f044b0027c013c00e306670038c181c00e306ad0038c11a400e3067f0038c1a9c00e30aed0038c1a7c00e308750038c1a5400e301090038c1a2c00e306c10470400be0b66002f84c4800be05da002f8006800be0166002f82b9800be1656002f81eb800be07a6002f8294800be0b56002f8487800be1276002f8506800be11ee002f8271800be1076002f82f7800be152a002f8502800be0ade002f81cd800be0706002f8015800be0c9e002f82c3800be0ce6002f834d800be0d46002f81e8800be090a002f8574800be038e002f8582800be089a002f833b800be0cf2002f8212800be087e002f8223800be0d4e002f8303800be009e002f8038800be00e6002f8568800be0d3e002f8236800be0d2a002f82f5800be0d16002f8360800be12be002f80a0800be029a002f85bc800be1026002f81d1800be037e002f81d2800be15ee002f832e800be13a6002f812f800be04c6002f80e1800be1126002f8058800be0d66002f8307800be0a0e002f8098800be005e06de80e1c0c4c0387063500e1c1834038701d9037d406fe074601bf82b9806fe001a01bf8595806fe07ae01bf849d806fe07a601bf8294806fe0b5601bf8327806fe0bde01bf84a8806fe147e01bf82ba806fe04fa01bf8055806fe11b601bf83da806fe08a201bf8114806fe0b1a01bf82fc806fe069a01bf818b82562030b098900c2c02cc030b038300c2c00ac030b03d300c2c14a4030b00bb00c2c0bbc030b019500c2c0614037f05ab001340656001a019582b9806560b0e01958339806560d360195835180656113e0195847b80656160601958506806560cce0195859c806560c52045680c2c2624030b02ef00c2c0b9c030b00f100c2c06ec030b02ed00c2c16cc030b039500c2c0e0c030b002b00c2c193c030b000d00c2c2cac030b03d500c2c2ba4030b018500cac0654037f01c700dfc06cc037f099100dfc1a7c037f0af500dfc0534037f01b700dfc205c037f081500dfc1f7c037f07dd00dfc025c037f00b504ba406ce070601b38015806ce0c9e01b380e3806ce131201b38177806ce05ce01b38078806ce05da01b38006806ce165601b381ea806ce15d201b382c3806ce10de01b38438806ce11fa01b380d9806fe08d201bf8490806fe140e01bf823e806fe090201bf8249806fe088201bf840b806fe102a01bf851e806fe110a01bf851b806fe012e097480d9c0f4c0367052900d9c0f440367048500d9c2ba40367058700d9c15cc036706a700d9c2b2c0367069f00d9c1b04036706950345406561676019585068065612a6012480c2c06ec030b03d300c2c0f44030b042900c2c115c030b043300c2c013c1651010380e38040e037e045e8077c0e5c01df000d0077c2cac01df03d70077c0f5401df03d30077c138c01df05730077c163c01df027d0077c192401df07590077c13e40ee1002784c48009e0706002780158009e0176002781768009e05ce002781778009e0b66002781ca8009e0166002783278009e0ae6002781e98009e09c60027841d8009e0bde002780068009e1656002781eb8009e0b0e002783398009e0d36002783518009e113e002783678009e0a52002785748009e0ade002784878009e03ba0027849d8009e141a0027847b8009e01de0027811d8009e0486002780138040e0f16010382c68040e04c2010382b28040e0472010381a68040e0af6010381898040e045e010383b78040e0df2010381da8040e02060185824a80616151a018585428061614e601858333806160d3e0185847c806160d3a018582f58061615060185848a80616168601858368806160392018583648061603660185836380616030a019580cc81f6a01df05730077c003401df0b2b0077c0f5c01df090f0077c24ec01df0a0d0077c0e0c01df002b0077c077401df09590077c0f4c01df04e30077c14a401df056f0077c262401df00bb0077c0bb401df02e70077c0bbc01df05b30077c02cc01df064f0077c20ec01df0ae90077c1da401df063f0077c1ed401df02250077c17e401df00ef00cac06f4032b019500e1c2594038708f500e1c25ac0387014d0446403be001a00ef82b9803be165600ef81eb803be127600ef8506803be11ee00ef8327803be15d200ef8230803be11fe00ef8214803be08ae00ef822f803be08ba00ef80e1803be01a200ef8578803be01de081480eec043403bb03d300eec138c03bb052900eec15bc03bb057300eec262403bb083b00eec17bc03bb01dd00efc1da403bf07b500efc08a403bf058d00efc0c5c0699) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x4d849d80136141a004d847b8013609c6004d841d801360bde004d854a80136140a004d81cd801360706004d8015801360c9e004d82c3801360ce6004d834d801360d46004d81e880136090a004d8574801360eae004d80b680136021a004d802780136160a004d822a80136089a004d833b801360cf2004d820f80136087e004d8223801360d4e004d830380136009a005d802e8017e00be00718568801c60d3e00718236801c60d2a007182f5801c60d1600718360801c612be007180c9801c60282007185bc801c600e200738449801ce02460073840c801ce0312007380c3801ce147e0073857b824aa00e30ae90038c0f4c00e305290038c0f4400e304850038c15cc00e305870038c262400e300b30038c138c00e3083b0038c17bc00e305ab0038c2a5400e3000d0038c2cac00e303d70038c243c00e3093b0038c283400e3039b0038c281400e302ed0038c05b400e303830038c00ac00e3064f0038c1d5c00e3004f0038c2c1400e306770038c1a9c00e3069f0038c1a5400e3068b0038c1b0400e306730038c1a6c00e306a30038c19e400e3043f0038c111c00e3044d0038c257c00e301410038c2de400e301510038c053c00e306070038c11b400e305eb0038c043400e3041f0038c017400e306570038c199400e3056f0038c01c400e7034d0039c0f0c00e7031f0039c16e400e7023f0039c256400e708950039c2bec00e7012f0039c1c8400e703b704c3401c60ae6007182c3801c60ce6) (ReplayFast.packedGroup 1 0x1361312004d817680136001a004d8059801360ae6004d85958013607ae004d81e9801360a52004d82d580136121e))))
def a7 : List (Nat × Nat) := [(19,0x34a100077039015e0a90488140060020), (23,0x34a100072034415e0a90488140062020), (38,0x1a508003901a20af05402440a0020), (119,0x34a0c005f82c015c0ac055824411c088), (129,0xfc07002040fe041), (194,0xd284001c80a90488140060020), (202,0x1a5070034419c05f), (217,0x1a5068833815c09103f81b80c205e02800c004000e), (225,0x10007c83d81e20e006b03201700b705802a414c091)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x13981eb804e61082013981ee804e6143e0139806b804e6117601398157804e607b6013984be804e60e1e0582809ac17cc0161010d81c18043607c6010d8385802c2021306070084c22dc0cf90105823182c0a01fb00f1007ec115401fb02df007ec1a0c01fb0b3b04c7403c6144e00f184f0803c6145a00f1834d803c60d4600f18006803c60d0600f18340803c605be00f181a0803c6066e00f181f0803c60cee00f1833c803c6089e00f18353803c612de00f181fe803c60be600b0805ac289c016b09e1005ac28b4016b0381005ac18e4016b0079005ac1a0c016b0681005ac0b7c016b0341005ac0cdc016b03e1005ac1154016b0677005ac0ff4016b06a70058c02c4016b02af005ac208c016b0649005ac0824016b05850335402c6013600b18411802c6055600b18158802c6143e066a804dc182401370209004dc287c0cd5009781578025e04020097853f8025e0f3a009783a08025e0a86099e803cc2cec141900738513801ce13c200738516801ce0d3600738351801ce0cce00738356801ce00de007381c1801ce0736007381dd801ce0766007381e6801ce16020073816c801ce05aa007380f4801ce05be00738341801ce11da007384c4801ce1646007381e9801ce0ae60073844f801ce15d20073852f801ce02c2007381c7801ce07ae00738271801ce0d9e0073858d801ce141a00738234801ce148e00738494801ce0d4e0073853a801ce0d5600738327801ce0c2e0073834f801ce12fe007384f4801ce00960073848b801ce0c2200738463801ce0cfe007382d9801ce127e007380ae801ce0bd6007380c0801ce02fe007380bd801ce163e007381d2801ce050200738101801ce04f200738525801ce0f4600738032801ce0cc6007382e1801ce03f60073823d801ce108a0073859b801ce077200738068801ce13660073844a801ce12ae084e8032c05f400cb04e30032c058400cb00550032c11d400cb08010032c019400e7084b0039c05541295006f81c1801be0736006f81dd801be0766006f81de801be03e2006f8177801be05ca006f816e801be05d6006f8341801be11da006f84c4801be0192006f81e8801be07a6006f82b9801be0b0e006f844f801be15d2006f8006801be115a006f845f801be0c9e006f84ef801be090a006f8271801be0ce6006f8367801be1656006f847b801be15d6006f834d801be141a006f8351801be1672006f84c5801be038a006f84a6801be0d4e006f853a801be0d3e006f84bf801be122a006f8519801be13d2006f8332801be118e006f849f801be02ba006f80be801be02fe006f80bd801be163e006f82ba801be0406006f8350801be0f46006f8037801ce0cf200738303801ce08da00738453801ce16420073823d801ce00f200738032801ce0b8600738425801ce01fa007380aa8252a00df01350037c04e400df06030482401b60892006d82cd801b60cca006d82c5801b61042006d8082801b6000a05c28025c0ecc009705a50025c0034009703d10025c1214009703d30025c14a4009709e50025c1a3c009706c30025c227c009706cf0025c138c00970ae90025c161c009705730025c0ef4009708e70025c012c00db00470036c010c00db0aff0036c1b0400db0a3d0036c167400db068b0036c27ec00db069f0036c199400db06990036c1a9c00db06a90036c282400db04690036c11ac00db06070036c11b400db09f70036c01b400df0b030037c24b400df02df0037c23b400df0b170037c233400df015d0037c05e400df01810037c05f400df05890037c229c00df04770037c01bc00e705c30039c11cc1001006d82b9801b60b0e006d8345801b60d32006d844f801b60d9e006d84fd801b6147a006d834f801b60d4e006d8234801b60c0e006d8236801b613ee006d81d9801b6001a006d8595801b607aa006d8574801b607a2006d802f801b60cee006d816f801b611da006d858b801b6119a006d80ae801b602f2006d80c1801b602fa006d80bf801b60372006d84cd801b60fbe006d83ee801b61332006d84ba801b6012e006d804d801b61022006d80368200200bf0607002fc11b400bf03d1002fc121400bf03d3002fc14a400bf09e5002fc1a3c00bf06c3002fc167400bf0665002fc27ec00bf0603002fc2cfc00bf0147002fc042c00bf099b054d4017605be005d817780176032a005d81768017605ce005d81d9801760c9e005d80068017601e2005d80dd80176009e005d802f801760d3e005d84c88017600ba0073859d801ce166600738506801ce01320468802fc193c00bf02df002fc0bbc00bf02e7002fc0bb400bf0195002fc0ecc00bf00f1002fc013c00bf01bb002fc003400bf0b2b002fc0f5400bf0ae9002fc227c00bf06a7002fc11a400bf0607002fc11b400bf05eb002fc1b4400bf06c7002fc071c00bf005d002fc281c00bf0af5002fc054c00bf01b7002fc1f7c00bf07dd002fc01c400bf005f0039c205c00e708150039c025c00e700b504ba401c6001a0071844f801c60c0e00718236801c60bd600718368801c60d8e00718367801c615d2007184bc801c608620a98802fc003400bf089f002fc11a400bf0607002fc11b400bf05eb002fc1b4400bf06c7002fc071c00bf03d3002fc14a400bf03d1002fc121400bf0ae9002fc2b2400bf0a0903604017605de005d81d98017605be005d81738017601e2005d80ca801761322005d8026806ca009f01bb0027c115c009f067d0027c10cc009f06070027c11a4009f06a70027c1a7c009f09150027c2ca4009b03d30026c14a4009b03d10026c1214009b08e50543400be0ae6002f84c4800be07a6002f8271800be1076002f82f7800be0a52002f82d5800be0ade002f854a800be009a002f81d9800ba009b03d30026c14a4009b05ab0026c17bc009b04e30026c15cc009b03490026c0d1c009b06450026c1814009b006b0026c0134009f07570027c1d94009f023f0027c156c0ed1004d81e9801360b66004d8114801360e9a004d82b281da2005f004d0017c00bc0309) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0xfd8173803f605da00fd81a0803f6066e00fd819f803f6067a00fd832b803f60bc200fd832c803f616a600fd8084803f602c600fd8508803f608d200fd8353803f6016200fd809a803f6021a00fd81c0803f603da00fd80f5803f60a5200fd8296803f60a5600fd84ee803f613be00fd82d1803f60f4200fd82de803f603aa00fd8155803f6080a00fd8200803f60f3a00fd82ff803f6079200fd80be803f6034200fd8031803f6081600fd81b2803f6083600fd8097803f601a208088031c034c00c700630583401ce00de007381dd801ce13c200738513801ce145a0073834d801ce0d4600738333801ce00e600fd807e804e60762013985a9804e60c06013980ca804e60d0601398340804e603e601398173804e605da013981a0804e6066e0139819f804e6067a013980b1804e6144601398082804e6021201398234804e60d4e0139834f804e613e201398340804e60d0601398086804e6026a01398286804e609c601398288804e60a120139826b804e609b20139809c8055603ce015580a98055605560155815880556055e0155850f819aa02a7074500a9c1e7402a7014f00a9c054402a709a700a9c271c02a7074300a9c15f402a70a4500a9c1c7c02a7035d00a9c17f40b91015184d881ef2029f0adf00a7c0d94029f099f00a7c1c7c029f035b00a7c17f40b9101398270804e609be01398284804e60a2201398271804e60d02013983b8804e6071e01398104804e60c9e01398335804e603aa) (ReplayFast.packedGroup 1 0xfd8039803f60cca00fd8514803f60d3600fd8351803f60cce00fd8313803f600de00fd81dd803f6001a00fd8341803f60d0200fd816f803f603e6))))
def a8 : List (Nat × Nat) := [(23,0x34a10007202bc122020), (37,0x1a507203441980ae0488184082021), (38,0x6220d282b8082031), (39,0x6941c80e006703301900ae030017809e041), (46,0xd283c41c80d106002b8122020), (47,0x6b12e8869410006e03081780a004f01800bc038018), (49,0x9701c40dc04101d80bc05a00e), (50,0x1d08e0617105a02940fe07102480f806e03001780b401e007), (54,0x5302200cc02a814009e049018004401c00c), (55,0x3841a209102f815006002f), (56,0x1ac434a17e0a7039015c08002f014009e02e), (57,0x15501a209102f815006002f), (60,0x6940fc01e), (75,0x8003fc1dc0de05d827c11c08b), (77,0x32f18843480ba050827c122084), (88,0xcbc6210d204001fe0ee04f824411c084), (90,0x15501a209103f013805e00f), (120,0x2aa03fc1c00d1048817c0a804e), (126,0x3fc1a209102f815006002f), (130,0xd8a0fe07003380fc05f), (132,0x6b1070017c0a804f), (134,0x1978c421a408003fc1dc0e004f82440c001e), (154,0xcbc6210d204001fe0ee051027c122084), (167,0x2000ff07d83dc1e20ec07403101760b4052028813e071), (168,0x7b835c17c0ba050027c13808a), (169,0x4001fe0f107703b01d00de06202f81680a4051028013e09c04c022810c071)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2bf0093c0b0c024f01230093c04f4024f03b70093c1a0c024f05110093c29dc024f069b0093c1a9c024f06ab0093c1a7c024f0a890093c049c0327093300c9c089c0327031500c9c1e140327034f00c9c15c40327054d00c9c17ec0ca5012781dc8049e0d4e0127834f8049e0d2e012783478049e03060127853b8049e0d36012783408049e0d06012780938064e0246019383558064e0c62019383d38064e0bf6019382dd8064e02aa019380998064e08a6019382338064e01be087e8099c12540267039f0099c142c0267050f0099c04cc0327012900c9c1af4032706e700c9c10540d85015581b381cba01c702510071c0a2401c702690071c15d401c706690071c0a7401c706810071c1a0c01c706a70071c11a401c709e70071c181c01c7046d0071c17ac01c706d10071c189401c707190071c080401c709c30071c0f2401c7057b0071c07ec01c705910071c1e6401c707950071c13bc01c7021f0071c13a401c7021d0071c13d401c703c70071c0d8c01c7035f0071c14dc01c7073f0071c1b1c01c708930071c0e3c01c706090071c082c01c702c50071c071401c701d30071c19f401c7012b0071c055401c703c50071c16bc01c7032f0071c0cb401c709db0071c1e9c01c703570071c29e401c706750071c240401c705970071c048c01c703b90071c1f3c01c701930071c06dc01c705b50071c038c0fe9012b8234804ae0c0e012b833e804ae13ce012b8236804ae0bd6012b8368804ae0d8e012b8285804ae0a1e012b8235804ae0cee012b8461804ae020a012b80af804ae100e012b80db804ae036a012b85a4804ae0fae012b83ec804ae12ce012b84e9804ae024e012b84b1804ae025606ba80e9c1a9c03a7046900e9c181c03a7067d00e9c189403a709c300e9c0ed403a7071900e9c0f2403a709e700e9c11b403a705eb00e9c1b4403a706c700e9c11ac03a703b300e9c0cdc03a7015500e9c19dc03a7010500e9c057c03a7080700e9c06dc03a701b500e9c2d2403a707d700e9c1f6403a7096700e9c048c03a70a8d00e9c258403a702e104a74071e055a01c780e38074e0b9e01d3831e8074e039a01d382e88074e04d601d380fa8074e0f7e01d382bf8074e0e6e01d381008074e138601d382bd8074e0a7a01d3827481cf2039b028d00e6c07fc039b079b00e6c15fc039b053f04d040726001a0b2a80e3c0ab4038f05cf00e3c18f4038f01c700e4c15fc0393053f00e4c07d4039301f900e4c26dc039305d100e4c15ec0393028d00e4c13e40e5501c781568071e03fe01c784e18071e050601c782e88071e04d6059080e0c178c0c8101bf834b806fe0d1e01bf8286806fe0a1201bf81ec806fe0d6601bf8361806fe0d8201bf835e806fe0d1601bf823f81a520373022100dcc1f0c0373058d00dcc08dc07bd016180b0806e6115a01b9816b811120023026f0008c08440b05000f85138003e0d2e000f83478003e13c2000f83618003e13da000f83608003e0a16000f82878003e06fe000f80088003e001e01b98346806e60d7a01b98148806e6000e01b98388806e6042206108001c289c000706970001c1a3c000709e10001c1b0c000709ed0001c1b040007050b0001c143c000707e70001c1f4c0007037f0001c0004000705c30001c00440007000f0001c1a34000706bd0001c0a44000700070001c1c440007021103084000606f600018513800060d2e000183478000613c2000183618000613da00018360800060a160001828780006000200038001806e60d7a01b98308806e6002a01b98137806e60b0601b9810881a3200a703930029c014c037305990308406ce072601b38029806ce0f02061080d0c19a4034303d700d0c14bc03430531038a406160bc6076a80c1c0f9c14c101818353806060d3e0181816f8060605a601818352806060032018181f38298202ff06a700bfc1a7c02ff02ef00bfc0b8c02ff06a500bfc006402ff03e705304019e072e006785138019e0d16006783498019e0d36006783518019e0cce0067834b8019e00de006781d98019e020a0067816b8019e05a6006780bd8019e08d200678033805fe06fe017f80be805fe14ea017f800c81a3202fb029103ba405ee13ce0b1a8033c1a2c00cf06930033c1a6c00cf06ab0033c1a9c000b03930002c171c000b068b0002c1a4c000b06970002c1444000b050b0002c1a84000b02690002c019c000b06610002c170c000b04db0002c001402f7005300bdc1d9c02f7073b03084019e072e006783458019e0d26006782878019e06fa00678033805ee1102017b83b9805ee0d3a017b8346805ee051207748098c134c026304d50098c118c026301c503fa4015602c200558231804c200a305c70028c1a5c00a307fb0028c0e4c00a30051002ac015402f7061100bdc170c02f7026f00bdc220402f7078100bdc08440d19017981c9805e600a20179802a805e60c2201798331805e604e6017980eb81cea02e702a30532404c602e6013180b7804c61152013180b0804c6163a01318237804c608c201318236804c602620179848f805e6092e07ce80aac179c02ab062500aac1c6402ab020100aac270c02ab057b00aac0b2c02ab09cf00aac15ac0f550139834b804e60d1e01398361804e614c201398455804e6008a01398020804e60d8201398345804e60d2a01398287804e60a1606bc8049c0f5c012703d50049c194401270093009cc1a74027305750350404be07ae012f81ea804be0b0a012f81298287a01fb0573007ec161c01fb089f007ec2cac01fb0673007ec2c6c01fb03d7007ec1a6c01fb0469007ec1a8c01fb06a7007ec199c01fb069f007ec1ab401fb0a5f007ec27c401fb0079007ec291c01fb064f007ec22bc01fb0ac5007ec11b401fb08d7033f401be00de00fd8039803f60cca00fd8514803f60d3600fd8351803f60cce00fd807e804be020a012f816f804be0d06012f81e8804be07a6012f82c3804be113e012f8242804be0a52012f858d804be1466012f8234804be0d4e069e8082c2c040209) (ReplayFast.packedGroup 3 0x1b58197806d6078a01b58222806d60cea01b58355806d60cb201b58216806d607da01b5806f806d60d3e01b58234806d60cca01b58045806d610e601b5849b806d60b8e01b580d28000a032705e300c9c087c0327074100c9c08040af5012782b98049e0b0a012783348049e0cd60127815d8049e0582012781288049e03fa012783ca8049e0a82012781b18049e078e012782c88049e0f32012781048049e0586012782888049e0256012780938064e1062019382f18064e0c36057a8095c179c0ef10127809e8049e0ae6012783408049e039e012781de8049e076a0127824a8049e024e012b8234804ae0256019382548274a024f05730093c1614024f066b0093c19a4024f02c10093c0b14024f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3630093c0824024f02bf0093c0b0c024f01230093c04f4024f013b0093c0edc024f06810093c073c024f06830093c29dc024f069b0093c049c036b032f00dac06d403a707a700e9c15c403a704e900e9c24cc03a7022700e9c15ec03a7078500e9c080403a7055300e9c189403a7079300e9c15b40b1901b582b9806d60d0601b58340806d6065a) (ReplayFast.packedGroup 1 0x24f05110093c15cc024f05850093c19a4024f066b0093c0aec024f01fd0093c0944024f02c10093c1e64024f05910093c064c024f07950093c1504024f))))
def a9 : List (Nat × Nat) := [(0,0xc44554074030416a0b00088034012007), (1,0x6222aa04401d80e806082d4160050018008002200e), (2,0x32f1888ba255407603a01980c806082d4160090037014009203e01b00c005e02b013808002200c), (7,0xc44554076030416a0b00088034016009), (8,0x3a01820b505802b4152088), (40,0x6222e8955025c0e806082d4160090037014007c03701800bc040011), (41,0x62207883941700b505800bc04e007), (42,0x1b142c014c07f03c41c0071037817c0a004d017808003a00c), (51,0x1888ba255407f03c41d80e807003441820b505801b80be05401f00d806002f015809c040011), (55,0x1a209102f815006002f), (73,0x32f1884366035), (113,0xcbe1a406082ec16e0b5055028813e084), (126,0xd283f81c00cf048017c0a802f), (130,0x6c507f038019c05f), (147,0xe606b83401760b705a828814209f03c81840ba059), (149,0x7703781a00cf063028813e084), (151,0x32f18843660b5), (152,0x5f81fc07303881b808203e), (153,0x2e902d414407d03081740ac018), (156,0x188814409002080d0044021), (170,0x4001fa0ec07583701780bb), (176,0x3f81e20d103881bc09002f), (185,0x33c1820b705a028813e084), (188,0xc44554074030416009904200dc05e027), (189,0x6b107f03800be054), (190,0x3b01820b505802b415408c), (191,0x1a70ce60f1070834405a00d), (192,0x1a70ce60f1068833c05a00d), (193,0x1888120010), (194,0x7702f81600af055028813e084), (201,0x1bc0be05d82dc15e0a7051027c12c084), (208,0x34810005f02d4160040), (217,0x31103a01700b005200bc04e007), (220,0x39016e0af055829c14403a), (223,0x62205a028810a018), (224,0xee07202f816e0b0057828813e084), (227,0x6082ec16e0b4051027c11c084), (228,0x3641a5), (230,0xdf06082f81760aa050027c13a08e)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x38500ecc1dfc03b302c700ecc15fc03b306e500ecc09dc03b301ff02e24075e090a01d781e88075e0d0601d782458075e07aa01d783358075e049e01d783408075e13c201d783328075e13c601d781c88075e07b201d7816f8075e0c0201d780eb8076613e201d9801f807660fb201d9808b80766023201d982f080766081a01d985278299a03af048500ebc0f4403af068300ebc0b7c03af048b00ebc0f5403af066b00ebc093c03af039100ebc0f6403af029d00ebc176403af020900ebc19340be101d3801f81fa2039f038f00e7c0824039f07e904f840696090a01a581e880696091601a581ea806960cd601a583418069606e601a580858069600fe01a581c88069607b201a5817980696150201a5803e80696034a01cf82ee8073e0b5e01cf82c08073e0e6601cf85098073e13e201cf81c78073e070207e880d2c01f4034b048500d2c0f44034b048b00d2c0f54034b066b00d2c1a0c034b037300d2c1a04034b09e100d2c1994034b040f00d2c0204034b03e500d2c083c034b082700d2c1ccc034b05e100d2c176c034b010f00d2c27c4034b091103f840206022a0081801081fc200fb0485003ec0f4400fb0683003ec0ecc00fb02ef003ec0b6c00fb0183003ec103c00fb002103f840186018600618053801860822006181c88018614ee0061834d801860d460061833380186090a006181e8801860d06006182458018607aa006183358018613c200618332801860912006181ec8018611b20061846b8018611aa0061820780186082600618508801860bce006181bc8018605b6006184128018605460061814e80186080e006182048018600920061848f8018609620061825781faa009304870024c122c0093049f0024c12740f91001783ee8005e0fbe001780ce8005e031e091e8005c278c001701c50005c1044001703910005c29dc0017069b0005c1a8c001706670005c0474001700490005c235c001707d70005c1f74001707d90005c1f7c001704a90005c1264123d000983408002613c60009804880026091200098243800260d06000980048002e081e000b80058005e078a001781938005e10020017806f81072001706810005c278c001700910005c122c001703d50005c19ac0017007d0005c00240017040f0005c17640017038d0005c005c0017039b0005c2784001706650005c1224001704870005c0e44001703d90005c1a0c001700450005c0d040017000b0030c200400c300df0030c034c00c300d70030c107400c3061d0030c101c00c3079d0030c29f4133d000b84f18002e0d06000b816d8002e0826000b80248002e0d02000b819e8002e0686000b81a08002e0766000b81ec8002e0722000b82f38002e0bb2000b850d8002e081a000b853b8002e0d36000b82458002e07aa000b83358002e0122000b84f08002e0cca000b820a8002e0d9e000b825e8002e0976000b81c18002e02e2000b85128002e12da000b84118002e0c16000b82e78002e040e000b81608002e057e000b82378002e0af2000b82368002e0d0e000b83038002e08d2000b80408002e0016006183e88018600c201a585188069607fe01a582cc806960b2601a5827481d9a0017037b0005c002c034b059301ff402060d4e0081834f802060d2e008181bf8020603020081834680206042a0710803ec0e6c00fb0489003ec121c00fb03a9003ec0aac00fb0a250400401160bce0045843680116040a085a800bc0f64002f0391000bc103c002f09e1000bc1994002f0a11000bc179c002f048b000bc0f54002f066b000bc1a04002f0683000bc0cbc002f033f000bc21b4002f0205042d4005601ba0015800e82012001304890004c121c001301630004c00840ffd000784f08001e0cca000782bc8001e0d0e000782448001e090e000782428001e0a1e000783348001e09ba000781c18001e0082000783408001e01220007834b8001e0d1e000783448001e0a22000782858001e0cd6000783418001e0702000782f38001e03c6000782788001e09ca000782778001e081e000785448001e022a000780b18001e0ffe000780a38001e00fa000780408001e0fce000783e98001e06fe00078003800260d7e0009800b80026002a00098241800260bc200098346800260522000981258002606420009838880026042a00098108800260eea0009830880026146a00098206800260012004581e0801160622004583e380116015e04168004c1a0c001302e10004c1a040013040f0004c04540013066b0004c1e9c001303b70004c01140013000900d2c0eec034b05db00d2c1f540825004581e78011606f2004583e78104a001306830004c0b840013040f0004c29dc0013069b0004c1a8c001304110004c199c001306ad0004c0e0c001306690004c19ac001306810004c0d3c001305b10004c15a40013041d0004c2a3c001301c50004c037c0013087d0004c19fc0013020b02eb4001e00120007800380116081a004581ff80116049a0045818a8011604de073a8020c060c008306970020c1a3c008306890020c0e7c0083050b0020c01140083004100d2c04e4034b06bf00d2c199413c1013d8151804f6105a013d84d881d0a0277034f009dc1d3c0bf5012d81bc804b605de012d810781682024f02ef0093c0b9c024f067d0093c117c024f044b0093c04b4123d012381aa81d42011705730045c16140117066b0045c0824011706690045c0b04011702bb0045c0afc011702c30045c048c0117013d0045c04ec011703b70045c1a04011701cf0045c1a0c011705110045c29dc0117069b0045c07f4011702510045c1e64011707950045c1644011703630045c1504011701930045c049c0117033f0045c0cf4011701b50045c15ec011704e90045c074c011704450045c19d4011706ab0045c19640117042d0045c0fb4011700df0045c1a7c011704690045c19940117008b00d2c0584034b087300d2c24dc034b05c700d2c0694000501d383bd8074e11a601d382ab8074e0aa6078480dac0804036b062500dac13fc0e81) (ReplayFast.packedGroup 3 0x4784168071a008709e10021c1994008701ad0021c1214008703d10021c1a04008709e30021c0714008700610021c1f740087019d0021c18740087048b0021c0f540087066b0021c065c008704190021c0a3c008706830021c0dcc008709c50021c0ed4008704b70021c12cc008704a90021c1f7c008703c70021c181c008704690021c1a9c0087069f0021c1a5c0087068f0021c1a240087010b0021c029c008701470021c121c008704710021c1044008704070021c0624008704170021c0694008704130021c002c008703e50021c093c008701d70021c103c008701130021c1fc4008707d90021c0e04008700230021c0e3c008700e90021c011c0087004300ecc284403b307f900ecc0a7403b3))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x683003ec065c00fb0419003ec0dcc00fb04b3003ec181c00fb0469003ec1a9c00fb069f003ec042c00fb0147003ec0e4400fb03d9003ec011c00fb0183003ec002c00fb0081003ec104c00fb040f003ec01f401d305e704124011e090a004781e88011e0d06004782458011e07aa004783358011e0722004781ec8011e0c12004781278011e0be6) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x3d1003ec122c00fb03d5003ec19ac00fb09e1003ec199400fb01ad003ec1a0400fb09e3003ec071400fb0061003ec1f7400fb019d003ec187400fb0043003ec0a6400fb) (ReplayFast.packedGroup 0 0x3ec121400fb))))))
def a10 : List (Nat × Nat) := [(3,0x6220d9069016a09f047821c046011), (4,0x34812e04f80bc046011), (5,0xddc17e0b001fc0e206e03080f8046011), (10,0x97010406002f015009803e011), (11,0xddc6c50bf02000fe06e02f00f8076037), (32,0x188816a0a204e0240082021), (33,0x6ee09782d80fe06e02d80f805e023), (34,0xee068033c1820a204f821009c01e), (35,0x2000bb05b827c122023), (36,0x26c05f02b80f806e023), (48,0xddc12f03f817c07c023), (62,0x6ee097827c0fe06e02d80f805e023), (64,0xa701c40dc05e027812805e011), (69,0x73035c1760b705a828814209f03c81840ba059), (145,0x4001f20e807283601700b5), (147,0x36283f01e20d104881800ba056), (150,0x1e20e106e035c182091), (157,0x4001ec0f107703a01a00cd06302c014c0a2), (158,0x8003781ae0c105b82d41600a004f827012c08a), (218,0x6f02f81780bb059027c12c08b), (231,0x62208f030414209102f00f803400e), (233,0x8f01840bc04101f007c03400e)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1198191804660916011981ea804660cd6011981b68046601860119805380466028e011983038046608d201198353804660d3e011982088046607220119853b804660d3601198351804660cce011984f1804660912011982438046606b2011981848046600c2011984f88046602320187814f8061e054a0187815c8061e0812018782038061e0c1a018781db8061e0236018783cf8061e0792018783f58061e103e0187801a8061e01ca0187848f8061e005a07f8808dc010c0237046d008dc104402370391008dc29dc0237069b008dc1a8c02370667008dc1214023703d1008dc1a04023709e3008dc174c023705d5008dc104c0237040f008dc07540237003f008dc044c11d5011980218046608da011983038046608d201198353804660d3e011982428046607a2011982458046607aa01198335804660d06011981b6804660646011981ac8046600c2011984f8804660a8a0119808580466028e011982088046607220119853b804660d3601198351804660cce011983408046613c6011983a2804661182011984e5804660f82011981dd80466081e011984888046613aa01198209804660226011983f88046603aa0119801f80466094e07d88030c0aac00c305e503a24010e082a004383678010e097a0043825d8010e0972004382378010e0c16004383648010e0a8e0a8e800ec1214003b03d1000ec1a04003b09e3000ec0714003b01ad000ec030c003b0411000ec0e44003b0a77000ec1a6c003b06a3000ec199c003b0683000ec122c003b03d5000ec19ac003b09e1000ec1994003b0489000ec0f64003b0607000ec11a4003b06a7000ec1a7c003b0061000ec1f74003b07df000ec0f1c003b0043000ec247c003b09d5000ec063c003b04a5000ec061c003b0499000ec101c003b0417000ec0ddc003b026d000ec007402330a11008cc0a8c02330119008dc0f9402370609008dc093c023705f3008dc011c023702c7008dc1024023703a7008dc06640237081d008dc106402370389008dc287402370297008dc15fc023701f502e840466090a011981e8804660d02011984f180466038a011980d68046600c2011983ef804660822011981c88046614ee0119834d804660d46011983338046600860119848f80466031e01198203804660916011981ea804660cd6011984f0804660cca011983038046608d201198353804660d3e011983ee80466078e011984ea80466094a0119824c80466030e0119820b80466003a0119850880466054601198136804660d06011981bb8046609420119808580466028e011980058046608260119841780466081a0119808d80466022e0119820780466004207f6808bc2784022f0665008bc2844022f0485008bc0f44022f0683008bc122c022f03d5008bc19ac022f0391008bc0f64022f05e7008bc0b6c108d001d803f8007613c6001d808b800760306001d801e80076003a07e2808bc0e34022f0485008bc0f44022f048b008bc0f54022f066b008bc09b4022f0683008bc0ddc022f03c9008bc1a04022f09e3008bc0714022f0083008bc051c022f0089008bc0e6c022f03d9008bc045c02330409008cc066402330419008cc0674023302b7008cc065c02330727008cc1cbc02330353008cc26ec023306e9008cc04640ba1019782428065e07a2019783418065e13c6019782448065e07860197818f8065e080601978063820320233038d008cc065c02330485008cc0f440233048b008cc0f540233066b008cc09b402330681008cc278c023301a5008cc1e5c023301d7008cc0bf4023302ff008cc104c0233040d008cc00fc0233011903eb4075e070e01d782428075e07a201d782458075e07aa01d783358075e04da01d783418075e06ee01d783068075e10a201d783198075e0612070480d2c065c034b048500d2c0f44034b068300d2c122c034b03d500d2c19ac034b024f00d2c09b4034b037700d2c1a04034b039100d2c0f64034b059f00d2c1454034b01f700d2c1834034b057b00d2c0cfc0f6d019d80cb80676090a019d81e8806760d06019d82458067607aa019d833580676049e019d81368067606ee019d8340806760912019d81ec80676058e019d81d3806760526019d814b80676052a019d8374806760ba2019d8201806760f2a019d8407806760b3e019d828a8067606fe019d830680676067e078e80cbc1214032f03d100cbc122c032f03d500cbc19ac032f026d00cbc1a0c032f037700cbc278c032f03d900cbc172c032f020d00cbc083c032f02bb00cbc2884032f079500cbc1e34032f04f3037a4045e090a011781e88045e0d06011782458045e07aa011783358045e049e011780418045e00fe011781ec8045e05320117803e8045e058e011781c78045e0b96011783f08045e04a2011781c481e4a00fb0485003ec0f4400fb0681003ec122c00fb03d5003ec19ac00fb0489003ec0e9c00fb028f003ec0a2c00fb0419003ec100c00fb015b04064010e035a004382428010e07a2004383408010e13c6004380e28010e00c2004383ee8010e0c0e004382348010e0d4e0043834f8010e00fe004383418010e0916004381ea8010e0cd6004384f08010e0cca004381ec8010e138a004380cb8010e033a004382548010e096e0043820c8010e0c3a004381b98010e051e00438021801f60532007d803e8045e13e2011780748045e07ca011781278045e022e01a581c780696007e01a5816380696105a01a582098069604d601a5809680696060605d0808bc1214022f03d1008bc1a0c022f048b008bc0f54022f066b008bc278c022f007f008bc03a4022f03e5008bc093c022f0147008bc1a04022f09e1008bc1994022f0391008bc0f64022f07e9008bc0e04022f0023008bc2444022f02df008bc0694022f0413008bc1f64022f011700ebc046403af05e100ebc103403af0a4f053340696090a01a581e8806960d0601a582458069607aa01a5833580696049e01a5834080696072201a581ec80696041e01a584168219a01d3003d0074c00740fd1) (ReplayFast.packedGroup 3 0xa7700c3c1a6c030f06a300c3c199c030f018700c7c0eec031f05d300c7c1754031f011b00c7c104c031f040f00c7c2444031f012100c7c00fc031f011300c7c074c031f0877048f4062e13c6018b82438062e0916018b81e38062e06c2018b82038062e015607ca80c3c1214030f03d100c3c1a0c030f048b00c3c0f54030f066b00c3c0db4030f00c300c3c029c030f004300c3c11b4030f041100c3c0e44030f0a7700c3c1a6c030f06a300c3c199c030f09e300c3c1224030f048700c3c1d14030f079f00c3c29fc030f02a500c3c0f24030f040900c3c101c030f07eb00c3c02ac030f003500c3c1f2c030f018b048f4046600860119823680466003a0119820e80466090a011981e8804660d06))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x119800e80466083a011981b680466014e011984f0804660cca011981918046602320187820b8061e0316018780c38063e00c20a1080c3c029c030f004300c3c11b4030f001d00c3c1074030f011900c3c105c030f018b00c3c1214030f03d100c3c1a04030f09e300c3c0744030f068300c3c0c8c030f007f00c3c051c030f041100c3c0e44030f) (ReplayFast.packedGroup 0 0x11982428046607a201198341804660916011981ea804660cd6011980218046608da))))
def a11 : List (Nat × Nat) := [(14,0x1bb825e07f03700f805e023), (33,0xe06023), (48,0x2000ff07b03b818209f), (62,0x12c05e82ec060023), (116,0x8f017808203e017807c034011), (139,0x2000e106782f804601e), (140,0x25e0e703700f805e023), (141,0x2c00ff06f816004601f), (203,0x2580fd07680ec060023)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4984e080126137a0049835f801260bc20049817d80126021e004982068012601f207f68010c010c0043046d0010c181c004304690010c1a9c0043069f0010c001c004309f10010c008c004304110010c0e4400430a770010c1a6c004306a30010c199c004308a30010c030c0043001d0010c1074004301990010c1abc0043010b0010c01fc004301470010c1214004303d10010c1a04004309e10010c1994004307e90010c1f8c004303890010c128c0043049b0010c17a4004307f70010c1fcc0043011b0010c104c0043010f0010c0ebc004309d902f04001e0232000782428001e07a2000783418001e0916000781ea8001e0cd6000780218001e08da0007800e8001e083a000781b68001e01e6000780618001e014e000780a38001e0d02000784f18001e0112000781cd8001e0822000781c88001e14ee0007834d8001e0d46000783338001e0d5a000783588001e097a0007825d8001e0912000781558001e0bca0007800380086030e00218357800860042004984e480126033200498204801260b1a00498366801260f3a0049819380126066e0049819c80126065a0049820780126009200e781ae8039e082e00e780e88039e01ca00e780c78039e071200e784e68039e0fd600e7840e8039e082600e7807380696147601a5856180696022607d880c7c1214031f03d100c7c1a04031f09e300c7c0744031f004300c7c11b4031f060700c7c11a4031f06a700c7c1a7c031f068300c7c122c031f03d500c7c19ac031f039100c7c0f64031f076d00c7c1d0c031f05f300c7c13b4031f01f500c7c0994031f025d00c7c15ec031f02c700c7c1404031f03a700c7c26cc031f052700c7c1744031f004100c7c1664031f00eb00c7c02bc07fd00e582428039607a200e583408039613c600e580e880396008600e58236803960c0e00e58234803960d4e00e5820880396072200e5853b803960d3600e58351803960cce00e582458039607aa00e583358039607b200e581c780396041600e5804d80396082600e5830c80396158600e5809081f5a009303c70024c030c009300a70024c1214009303d10024c1a0c0093048b0024c0f540093066b0024c278c009304890024c121c009303d90024c101c009307cb0024c1f24009303a30024c0394009300a90024c0e140093081d0024c0ffc009303890024c1d04009307430024c223c0093059902e7400860822002181c88008614ee0021834d800860d46002183338008600860021823680086014e0021800e80086083a0021800380086030e0021835780086078e002182f280086090a002181e8800860916002181ea800860cd600218155800860d06002181b680086021600218041800860d02002184f1800860112002183038008608d200218353800860d3e002182438008600fa002184cf800861386002183ce800860f2600218193800860672002180c780086081e002180c180086022a0021801080126033a00498203801260f920049802480696094607f680cec1214033b03d100cec122c033b03d500cec19ac033b03d900cec096c033b025100cec173c058d018781e38061e13c6018782438061e0916018781b18061e06b6018782038061e082e0187805581f2a000f00430003c11b4000f001d0003c1074000f05e50003c1214000f03d10003c122c000f03d50003c19ac000f02ab0003c1a0c000f036d0003c042c000f00c30003c1044000f03910003c29dc000f069b0003c1a8c000f06670003c1a04000f09e10003c1994000f09e30003c1224000f00610003c1ca4000f03270003c0f24000f040f0003c0664000f09d50003c061c000f000700cec1fac033b01cb00cec1874033b0365020c406660792019984f18066609120199824580666133e019984d38066608120199820c806660196081e8003c1214000f03d10003c1a0c000f00430003c11b4000f001d0003c1074000f048b0003c0f54000f066b0003c0db4000f00610003c0c9c000f040f0003c1794000f02ab0003c1ca4000f03c90003c1a04000f03390003c042c000f00c30003c029c000f00830003c278c000f00890003c181c000f04690003c1a9c000f069f0003c1044000f03910003c29dc000f069b0003c1a8c000f06670003c2784000f06650003c1224000f09c50003c061c000f07eb0003c1874000f007d0003c063c000f01830003c0454000f00210003c0664000f0ac30003c12b4000f04130003c21e4000f020b0003c0eac000d019982428066607a2019983418066600860199823680666003a0199820e806660916019981ea806660cd6019981b68066600c20199819380666081e019983038066608d201998353806660d3e01998155806660bca019984f0806660cca01998244806660186019983948066607920199808580666030e019983f5806660c3a019980c780666030601998010806660d020199808a8066606ca0199820c8066613c6019980448066601060199803e80666138a0199819c80666014e019980a380666031601998253806660fee019981d580666000e019981c7806660416019983ec8104a000f04850003c0f44000f048b0003c0f54000f066b0003c121c000f02c70003c0e8c000f000700ccc0e14033301fd00ccc1fe4080d000780218001e08da000783038001e08d2000783538001e0d3e000782428001e07a2000782458001e07aa000781c88001e07b2000783d68001e0f7e000783a18001e0a36000780ff8001e0402000782e88001e000e057a80c7c1214031f03d100c7c1a04031f068300c7c0ce4031f033700c7c122c031f03d500c7c19ac031f039100c7c0f64031f020900c7c17c4031f004703264062e138a018b80858062e090a018b81e88062e0d02018b83418062e0916018b81ea8062e0cd6018b80408062e13a2018b81f28062e0772018b80948062e025a041280c3c1214030f03d100c3c1a04030f048b00c3c0f54030f066b00c3c0e44030f03d900c3c0e24030f04b500c3c12c4030f008100c3c0f94030f05f300c3c08240ed9) (ReplayFast.packedGroup 3 0x4110024c0e4400930a770024c1a6c009306a30024c199c009304870024c1abc009301990024c012401cf040f0073c175401cf03270073c1e7401cf079f0073c0a9401cf03c70073c101c01cf002d03e4401260822004981c88012614ee0049834d801260d460049833380126008600498236801260d5e004983038012608d200498353801260d3e004980038012613e2004982428012607a200498341801260916004981ea801260cd60049800e80126083a004981b68012602160049834b801260d1e00498344801260d02004984f0801260cca004984f1801261146004980118012600420049801f80126007a0049801d801260072004982098012607ca00498177801260ba600498399801260f76))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xe782458039e07aa00e783358039e06da00e782448039e0baa00e781938039e0f3e00e7853f8039e079200e782048039e006a07ea8024c010c0093046d0024c181c009304690024c1a9c0093069f0024c001c009309f10024c1214009303d10024c1a0c0093048b0024c0f540093066b0024c00740093041d0024c0db4009300c30024c029c0093) (ReplayFast.packedGroup 0 0x39e090a00e781e88039e0d06))))
def a12 : List (Nat × Nat) := [(3,0x25e09f03700f805e023), (16,0x9783580dc04f01f00bc046020), (36,0x4bc1ac0a003700f805e023), (114,0xb002e814209f03c815c09e023), (115,0x9d03fc1ec0cf02d80f804601f), (195,0x26c0ff07b835c07c023), (197,0x4bc0fa07a03701780b604f02500bc04601a), (204,0x2740ff07d835807c023), (206,0x2000f705f02f01760b705982c013e023)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7001cc2a2400730247001cc1a04007309e3001cc121c00730837001cc086400730407001cc0ffc00730159001cc02a4007307cb001cc028c0f8d002582428009607a2002582458009607aa00258335800960d06002581c880096008600258236800960c0e00258234800960d4e0025834f80096000e0025854480096048e002583408009613c6002582438009607b2002580b88009602de00258010800960af60025841b800960432002582038009607fe00258054800960f960025805181f1a004304850010c0f440043048b0010c0f540043066b0010c1a0c004303910010c010c0043046d0010c181c004304690010c1a9c0043069f0010c001c00430a890010c091c004309e30010c12240043061b0010c08cc004304090010c100c004300c70010c207c004300c104064002605be000983d4800260bbe07788003c010c000f046d0003c181c000f04690003c1a9c000f069f0003c1214000f03d10003c1a04000f06830003c122c000f03d50003c19ac000f09e30003c1224000f04870003c0e44000f03d90003c0e6c000f00890003c001c001300210004c2014001308010004c0e04001300250004c0f1400130a250004c103c0013036d0004c175400130009001cc27c400730015001cc0f940073024f001cc0b7c007307a9001cc1de4007305df001cc0aec00730791001cc188c007304eb001cc13ec0af5000982428002607a200098341800260916000981ea800260cd6000981cd800260d0200098003800260912000982438002613c6000980448002600420009840080026144a000981b680026078a000980218002608da000983038002608d2000983538002607220009853b8002607b200098004800e6026a03e48010c001c004304850010c0f44004306830010c122c004303d50010c19ac004309e10010c1994004309e30010c037c004300dd0010c034c004300d70010c107400430a110010c1874004304070010c0db4004300090010c011c07c9000782428001e07a2000783408001e13c6000780448001e0d06000782458001e07aa000783358001e13c2000783328001e07b2000780418001e000e002181d48008601be0021806e8008601a60021806b80086083a00218508800860c3a002182038008606da002182f28008600fa0021800e80086067200218010800e606c6003980fe800e60046003983a1800e6105a00398163800e603fe0039813581742004704850011c0f440047048b0011c0f540047066b0011c278c004703d90011c0b04004705cf0011c09440f29002182428008607a200218340800860d06002182458008607aa002183358008606da002182f280086003a0021819c80086133e002184e1800860e52002180ce81e4a003b079d000ec29f4133d000780618001e014e000781cd8001e0086000782368001e0c0e000782348001e0d4e0007834f8001e0822000781c88001e14ee0007834d8001e0d46000783338001e090a000781e88001e0d02000783418001e0916000781ea8001e0cd6000782438001e000e001d81e28007602c6001d851280076081e001d81b6800760baa001d800e800860556002181528008613e200218203800860042002383578008e0332002380168008e0f3e002381e381f22004300c30010c029c004300430010c11b4004304110010c0e4400430a770010c1a6c004306a30010c199c004309d50010c061c01cd001d82428007607a2001d8341800760916001d81ea800760cd6001d81b6800760186001d8053800760f3a001d83a280076030e01988003c030c000f00a70003c010c000f046d0003c1214000f03d10003c1a0c000f048b0003c0f54000f066b0003c278c000f001d0003c1074000f036d0003c00e4000f02bb0003c001c0043040f0010c1754004303270010c1d140043079d0010c061c03310007801c8001e071e000780218001e08da000783038001e08d2000783538001e0d3e000780038008613e2002180858008600fe002182088008607220021853b800860d3600218351800860cce002182428008607a200218340800860916002181ea800860cd60021845180086004600218010801260fd2004984ea80126096a00498040801260fe2004981f2801260226004981078104a00730043001cc11b400730607001cc11a4007306a7001cc1a7c00730007001cc27c40073001d001cc1074007300c3001cc029c0073007f001cc104400730391001cc29dc0073069b001cc1a8c00730667001cc1214007303d1001cc1a04007309e3001cc0124007309d5001cc061c007300e7001cc103c00730911001cc04dc00730039007cc174c01f30413007cc075401f3003f007cc044c01f3087700e9400e6008600398236800e60822003981c8800e614ee0039834d800e60d4600398333800e60092003984ea800e60c0e00398234800e60d4e0039834f800e6000e003984f8800e601860039800e800e6083a00398053800e6030e00398073800e6081e0039809b800e6122200398242800e607a200398341800e60916003981ea800e60cd6003981b6800e602160039801d800e60fe20039825a800e609660038801dc1214007703d1001dc1a04007709e1001dc199400770113001dc043c00770111001dc104c007705e1001dc175c081900398053800e6008600398236800e6003a0039820e800e60092003980c3800e6090a003981e8800e60916003981ea800e60cd6003984f0800e60cca00398061800e60c0e00398234800e60d4e0039834f800e6000e003984f8800e60822003981c8800e614ee0039834d800e60d4600398333800e613aa00398079800e60c3a003983d9800e6083200398340800e60d06003981b6800e614fe0039819b800e601ce00398207800e6026e00398488800e600fe0039834b800e60d1e00398344800e613c600398074800e603a6003983f4800e60316003981f2800e608260039801d800e6007200f98080803e6025a00f98399803e605ea00f982f0803e6060206be8079c122401e7048b0079c00d40fd5) (ReplayFast.packedGroup 3 0x46d0024c181c009304690024c1a9c0093069f0024c001c00930a890024c0aa4009303290024c1e74009303c90024c1d14009302470024c1d2c0093076b0024c011c009306810024c278c009304890024c186c009302330024c0084009304090024c100c0093015b0024c031c009304190024c207c009309a70024c0314030d004781c88011e0086004782368011e0c0e004782348011e0d4e0047834f8011e000e004785448011e090a004781e88011e0d02004784f18011e07b2004780468011e011e004782018011e07fe004781198011e0432057a801cc1214007303d1001cc122c007303d5001cc19ac00730683001cc0e4400730043001cc11b400730607001cc11a4007306a7001cc1a7c0073))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x7f81ec801fe0ade007f83a5801fe0ed6007f8023801fe06da007f83ce801fe0e8a007f82b6801fe078e007f82ae801fe0b1a007f8024801fe0af6007f827a801fe09d2007f801c801fe081a007f8176801fe0b76007f81a7801fe0a9e07768024c1214009303d10024c1a0c0093048b0024c0f540093066b0024c0db4009303910024c010c0093) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x7f8245801fe07aa007f8335801fe0d06007f81c8801fe0086007f8236801fe0c0e007f8234801fe0d4e007f834f801fe000e007f8544801fe048e007f8194801fe0552) (ReplayFast.packedGroup 0 0x7f8242801fe07a2))))))
def a13 : List (Nat × Nat) := [(3,0x5e023), (4,0x10007f83c41dc0de06782f812208e), (14,0x8003fc1dc0de06082f81760b7), (16,0xee055823811607a03600f8060023), (17,0x7b02f81760b7050827c12c023), (18,0x1dc0ab05382380f407603780f8060023), (28,0xee053823810e07602480f8060023), (29,0x2000de050014409e023), (35,0x55829c062023), (36,0x1fe0de047022c07c023), (63,0xff06f024407c023), (121,0x4e80f405b01f00ec04601f)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x11b0024c050c0f8d003f8242800fe07a2003f8245800fe07aa003f8335800fe0d06003f81c8800fe0086003f8236800fe0c0e003f8234800fe0d4e003f834f800fe000e003f8544800fe048e003f8194800fe0552003f81ec800fe0f9a003f82bd800fe0072003f80c1800fe0d02003f84f0800fe0cca003f84f1800fe0ed6003f830d800fe0472003f8119800fe0812003f8201800fe01aa003f8024800fe0776003f82ea800fe11e6003f801f801d60786007580ae801d602b6007582f0801d608320075803a801de00ee007f801a801fe0a7a007f81b5801fe0aba007f8381801fe136e007f82c6801fe06a209ee801ac278c006b00d5001ac010c006b046d001ac181c006b0469001ac1a9c006b069f001ac00e4006b0183001ac00f4006b0485001ac0f44006b0683001ac0e44006b0007001ac2a24006b0329001ac122c006b03d5001ac19ac006b02a9001ac0db4006b0411001ac29dc006b069b001ac1a8c006b0667001ac272c006b0747001ac2754006b03c9001ac00d400ff00f3003fc02f40fd1007784f1801de008600778236801de0c0e00778234801de0d4e0077834f801de0072007780c1801de007a00778242801de07a200778340801de012200778341801de072200778003801de151200778194801de0916007781ea801de0cd600778154801de06da00778123801de07b200778320801de042e007781ff801de145e007781ae801de04da00778186801de06a20730803ac121400eb03d1003ac1a0c00eb0391003ac010c00eb046d003ac181c00eb0469003ac1a9c00eb069f003ac001c00eb0a89003ac0ca400eb048b003ac0f5400eb066b003ac0db400eb0247003ac16ec00eb02e101a7400fe13c6003f8242800fe07a2003f8340800fe0916003f81ea800fe0cd6003f8341800fe0722003f8021800fe08da003f8303800fe08d2003f8353800fe0d3e003f8003800fe1512003f8123800fe0652003f830d800fe0812003f806a800fe0092003f82e9800fe0826003f80ea800fe0072003f80c1800fe0baa003f8479800fe1162003f81dd800fe0552003f83b5800fe0466003f8201800fe018e003f801e800fe0122003f81b6800fe0822003f853b800fe0d36003f8351800fe0cce003f8244800fe0042003f8406800fe0792003f80a2800fe00ea003f8052800fe0e8e003f83eb800fe0fc6003f80c3800fe093606ae801cc1214007303d1001cc1a0c00730391001cc010c0073046d001cc181c00730469001cc1a9c0073069f001cc001c00730a89001cc0ca40073048b001cc0f540073066b001cc091c007309e1001cc1994007309e3001cc0f640073056f001cc00e4007f00d5001fc0364007f061d001fc101c007f061b001fc20dc0af500398242800e607a200398245800e607aa00398335800e60d06003981c8800e6008600398236800e60c0e00398234800e60d4e0039834f800e6000e00398544800e6048e00398194800e60552003981ec800e60ade003983a5800e60ed600398023800e60706003981b6800e60d02003984f1800e609120039803f800e60776003982e9800e60baa00398209800e6081e003980ea800e6007e00398089800e60072007782bd801de0c360077811c801de09f200778119801de081200778201801de018e00778041801de081a00778176801de142a007782dd801de0c46007783ad801de069e00778160801de06f6007780ed801de0786007781ff801de004200778406801de0792007780a2801de00ee008983a3802260fae00898518802260aba008981db802260b520089809181632010703910041c010c0107046d0041c181c010704690041c1a9c0107069f0041c001c01070a890041c1214010703d10041c1a0c010703290041c122c010703d50041c19ac010702470041c0aa4010703d90041c15bc0107076b0041c08cc010704030041c13e4010705050041c01fc010705d50041c103c010706810041c174c010704130041c044c010703bb0041c0db4010709e10041c1994010703ad0041c020c011303c30044c0574011305e10044c0b9c0113077d0044c0d3c01130549032a4020e13c6008382428020e07a2008382458020e07aa008383358020e0d06008381c88020e0086008382368020e0c0e008382348020e0d4e0083834f8020e000e008385448020e048e008381948020e0c36008382048020e0552008383b58020e0466008382018020e018e008383408020e03aa008383a58020e008e008381b68020e08220083853b8020e0d36008383518020e0cce008382448020e0042008384068020e0792008380a28020e014a008383a38020e0fae008380c38020e023e06ae801cc01fc007305d5001cc103c00730485001cc0f4400730681001cc174c00730413001cc044c007309e3001cc00fc007301d5001cc122c007303d5001cc19ac00730683001cc0e4400730043001cc11b400730607001cc11a4007306a7001cc1a7c00730007001cc2a2400730247001cc0ca4007302a9001cc0f640073056f001cc1d2c0073076b001cc011c0073036d001cc104400730a77001cc1a6c007306a3001cc199c007309e1001cc199400730487001cc20dc00730219001cc13d4007304e9001cc101c007303ff001cc02a4007300390041c272c010707470041c2754010705330041c0f240107056d0041c020c0113040d0044c0564011307c70044c050c011300bf0044c22f4011300f30044c106401130365030e4020e090a008381e88020e0d06008381c88020e05da008382dd81e9a007309e3001cc1214007303d1001cc122c007303d5001cc19ac00730683001cc0e4400730043001cc11b400730607001cc11a4007306a7001cc1a7c00730007001cc2a2400730247001cc0f640073056f001cc20dc00730407001cc0864007303ff001cc02a400730223001cc13a4007304f5001cc1a04007301d5001cc0eec00730487001cc0f1c0073053d001cc00e4010707cb0041c1c0c0107040d0041c0524010703110041c0bb4010707d70041c0edc0f4d) (ReplayFast.packedGroup 4 0x7f827e801fe048a007f81c0801fe13c6007f801e801fe0122007f8208801fe14ee007f834d801fe0d46007f8333801fe13c2007f8332801fe090e007f8203801fe0e3a007f803b801fe123e007f8357801fe030e007f81ad801fe013e007f807a801fe018a007f8052801fe082e007f83f3801fe01e6007f80e8801fe0156007f81bd801fe0c3a007f8075801fe06d2007f83dc801fe00fa007f82c6801fe0832007f8312801fe061e007f8068801fe0cb6007f80088100a00ef0487003bc122c00ef03b5003bc00b400ef0199003bc03140f91007581e3801d6008600758236801d60822007581c8801d614ee0075834d801d60d4600758333801d607b2007582bd801d60c0e00758234801d60d4e0075834f801d6000e00758544801d6007e007580f0801d6081e00758451801d6070200758242801d607a200758245801d607aa00758335801d60d0600758123801d6065200758154801d60f9a007584f1801d60072007580c1801d6007a00758243801d60a7a00758357801d6009200758203801d6005a007583e4801d6014207e28024c1044009303910024c29dc0093069b0024c1a8c009306670024c010c0093046d0024c14f4009306af0024c174c009304130024c1214009303d10024c1a04009309e30024c181c009304690024c1a9c0093069f0024c00e4009301830024c0244009300070024c2a24009304870024c085c0093035d0024c0ffc009304170024c16a4009301210024c02bc0093))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x7f8341801fe0916007f81ea801fe0cd6007f81b6801fe0722007f8021801fe08da007f8303801fe08d2007f8353801fe0d3e007f8003801fe1512007f8154801fe0652007f803a801fe0f3a007f81e4801fe048e007f81ec801fe0f9a007f82ae801fe078e007f8340801fe0072007f80c1801fe0af6007f801f801fe03c2007f8207801fe022a) (ReplayFast.packedGroup 0 0x7f8242801fe07a2))))
def a14 : List (Nat × Nat) := [(26,0x3fc1ec05e01d808c03e00e), (28,0x7f824404601f), (31,0xff047021804601f), (36,0x3fc1ee0df05b829c04601f), (58,0x3fc1ee0df04300f804601f), (59,0x7f83ec0ec05701f00dc04601f), (63,0x3fc1ee0b604300f804601f)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x487000cc27c400330039000cc060c0033003d000cc00c4003303c7000cc0064005b04070016c0364005b003f0016c1e74005b03bb0016c1754005b053d0016c23cc005b06af0016c00b4009307c90024c02840fc5003f8021800fe08da003f8303800fe08d2003f8353800fe0d3e003f84f8800fe13c6003f800c800fe080e003f806c800fe0062003f81e3800fe007e004982428012607a200498340801260072004980c1801260122004983418012607220049800380126151200498194801260916004981ea801260cd60049815480126048e004982088012614ee0049834d801260d46004983338012613c2004983328012607920049803b80126123e0049835780126030e0049806280126014a00498079801260c3a004981b28012608320049801a801260806004984198012604620049827781d2200330031000cc00fc003309e3000cc010c0033046d000cc181c00330469000cc1a9c0033069f000cc27c400330039000cc060c0033003d000cc1214003303d1000cc1a0400330091000cc1a0c00330391000cc001c00330a89000cc0ca40033048b000cc0f540033066b000cc0aa40033036d000cc091c003303d9000cc087c00330363000cc0d7400330417000cc0744003300190024c1e740093001d0024c18dc009309a70024c1024009304190024c0354009300cb0024c0664009300f70024c03ac009303a30024c02bc009308610024c0ffc00930599041540066090a001981e8800660d02001980218006608da001983038006608d200198353800660d3e001984f8800660072001980c1800660722001980038006615120019801f800660d0600198194800660916001981ea800660cd60019812380066106e001980f280066081e0019808a800660062001981ae80066082e001982088006614ee0019834d800660d46001983338006606c600198357800660702001981b080066043e001984f180066007a001980488006606da001984f0800660cca001982e98006606d6001984d680066136e001982098006602420019808d80066027e001983e98006606fe001980248006608320019803a8006608060019800c8020e0bc2007f818e801fe0ec2007f831d801fe13de007f8170801fe0aa60654803ac121400eb03d1003ac1a0c00eb048b003ac0f5400eb066b003ac0c7c00eb0295039740126029a004980a280126090a004981e8801260d02004984f18012603a2004982458012607aa00498335801260722004980218012608da004983038012608d200498353801260d3e0049800380126151200498154801260d0600498123801260652004983a4801260072004980c180126007a004980488012607b20049801a8012608060049811a801260462004982c68012608120049806a80126019600498075801260746004980578012610c2004981ff801260b32082a801ac1214006b03d1001ac1a04006b09e3001ac1224006b00d1001ac056c10190031801f800c613c600318021800c608da00318303800c608d200318353800c60d3e003184f8800c60072003180c1800c6007a00318242800c607a200318341800c6072200318003800c6151200318194800c60916003181ea800c60cd600318154800c606da00318123800c608220031853b800c60d3600318351800c60cce00318340800c613c200318332800c61396003183a2800c60e8e003183e0800c613aa0031829f800c60776003182ea800c6079200318209800c6116200318479800c6006a0031830e800c606ca0031820c800c600620049820380126043e004983a480126050a07388018c278c006304850018c0f44006306810018c0754006308bd0018c067c006301410018c04a40063040f0018c010c0063046d0018c181c006304690018c1a9c0063069f0018c1a5c0063068f0018c1a24006306830018c2784006306650018c0364006307e90018c1f8c006300310024c21dc009300290024c16740093016f0024c1a1c0093080b0024c20240093068b0024c1234009306950024c143c0093050b035f400fe13c6003f8021800fe08da003f8303800fe08d2003f8353800fe0d3e003f84f8800fe0072003f80c1800fe007a003f8242800fe07a2003f8340800fe0122003f8341800fe0722003f8003800fe1512003f8194800fe0916003f81ea800fe0cd6003f8154800fe06da003f8123800fe0822003f853b800fe0d36003f8351800fe0cce003f84f0800fe0cca003f81ec800fe0af6003f83e6800fe007e004981c08012603c2004981228012609fa004982078012611460049808a801260092007584e5801d60e8a007583a3801d60f820075801a801d613aa00758299801d608260075830e801d603aa007583dc801d606d20075820c801d6117a0075809f801d60286007580a2801d600fa00758312801d600ea007f832d801fe0a1e007f8285801fe0a5e007f83918169a00eb0485003ac0f4400eb0681003ac278c00eb0091003ac0e4400eb0043003ac11b400eb0607003ac11a400eb06a7003ac1a7c00eb0007003ac2a2400eb0683003ac121c00eb0217003ac096400eb03ff003ac225c00eb040d003ac16ec00eb060d003ac105c00eb05a9003ac02bc0f8d004982428012607a2004982458012607aa00498335801260d06004981c880126008600498236801260c0e00498234801260d4e0049834f80126000e0049854480126048e00498194801260552004981ec801260f9a004981b68012613c2004983328012613c60049803a8012601aa0049806c801260c3a00498203801260092001c803ac121400eb03d1003ac122c00eb03d5003ac19ac00eb0683003ac0e4400eb0043003ac11b400eb0607003ac11a400eb06a7003ac1a7c00eb0007003ac2a2400eb0247003ac0ca400eb02a9003ac0f6400eb07cd003ac1a0400eb09e3003ac00e400eb0183003ac024400eb036d003ac121c00eb0075003fc1e7400ff007f0041c085c010703630041c0d74010703ff0041c0664010704170041c16a4010700bf0041c02bc0f8d) (ReplayFast.packedGroup 4 0x3c90018c1a04006309e30018c00640063041d0018c0714006306830018c091c006304110018c29dc0063069b0018c1a8c006306670018c1cfc006307410018c0e3c006302bf0018c0b14006305cf0018c082c006302090018c104c006301830018c235c0063011d0018c00b4006301850018c15dc006303c50018c0cb4006305ab0018c159c006309db0018c2694006303570018c064c006305970018c101c006303b90018c036c006307d90018c06dc0fb9002d82b6800b6050e09a4800cc1214003303d1000cc122c003303d5000cc19ac00330683000cc0e4400330043000cc11b400330607000cc11a4003306a7000cc1a7c00330007000cc2a2400330247000cc278c003303d9000cc0db4003302a9000cc0ca4003300190016c1794005b00610016c178c005b01850016c1e74005b08230016c00b4006305430018c1d04006302870441400b6090a002d81e8800b60d06002d8245800b607aa002d8335800b606da002d81c8800b60086002d8236800b60c0e002d8234800b60d4e002d834f800b6000e002d8544800b60552002d800c800b60652002d81ec800b60bc6002d8411800b60bca002d83ce800b6138e002d843d81d0200330485000cc0f4400330683000cc0e4400330043000cc11b400330607000cc11a4003306a7000cc1a7c00330007000cc2a2400330329000cc122c003303d5000cc19ac003302a9000cc0db400330411000cc29dc0033069b000cc1a8c00330667000cc278c0033))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x430018c11b4006306070018c11a4006306a70018c1a7c006300070018c2a24006304850018c0f440063048b0018c0f540063066b0018c0a9c006303d90018c178c0063) (ReplayFast.packedGroup 0 0x18c0e440063))))
def a15 : List (Nat × Nat) := [(12,0x1fe023), (22,0xfe07d835c15609b), (24,0x1f60de06b827c12c023), (26,0x12c03e80c005a023), (63,0x7f83f41f40f106e033419408c)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6070012c11a4004b06a70012c1a7c004b00070012c2a24004b03d90012c1214004b03d10012c1a04004b00190012c1074004b015f0012c103c004b05f70012c1a0c004b016f0012c05dc004b03c50012c01d4004b04070012c278c004b00230012c27c4004b00e10012c0f24004b048b0012c0f54004b066b0012c091c004b076b0012c1d2c004b056d0012c0084004b0025003bc268c00ef057b003bc0f1c00ef0189003bc0dcc00ef0223003bc273c00ef0417003bc163400ef05330540401d600320075820e801d613c600758021801d608da00758303801d608d200758353801d60d3e00758011801d613e200758070801d6079200758242801d607a200758245801d607aa00758335801d60d06007581c8801d6000e00758544801d6048e00758340801d607b200758150801d600ea007781e2801de02ee007780b7801de02be00778207801de0bee007783b5801de106e00778010815ea00eb0391003ac010c00eb046d003ac181c00eb0469003ac1a9c00eb069f003ac001c00eb0a89003ac121400eb03d1003ac122c00eb03d5003ac19ac00eb02a1003ac006400eb041d003ac278c00eb0023003ac27c400eb00e1003ac104400eb0a77003ac1a6c00eb06a3003ac199c00eb08d5003ac275400eb03c9003ac1a0400eb01c5003ac1a0c00eb0247003ac278400eb0665003ac0f6400eb07dd003ac06a400eb01ab003ac06bc00eb01b1003ac03cc00eb061d003ac00f400eb0075003bc0ffc00ef0047003bc023c00ef0377003bc0d7c00ef026d003bc01f400ef02c7003bc01dc0107040f0041c0cac0107061b0041c20dc0af5007781c7801de034e007780db801de072200778021801de08da00778303801de08d200778353801de0d3e00778003801de151200778242801de07a200778245801de07aa00778335801de05420077800c801de083a007784f1801de01c200778208801de14ee0077834d801de0d4600778333801de11aa00778340801de038a007781ec801de003e007781f2801de041e007782e5801de082600778128801de0226007783ca801de0fb2007781c2801de095607e0800fc0454003f001f042f401d600320075820e801d613c600758021801d608da00758303801d608d200758353801d60d3e007584f8801d601c200758242801d607a200758245801d607aa00758335801d60c560048801ec0064007b041d001ec278c007b00e1001ec0e44007b0043001ec11b4007b0607001ec11a4007b06a7001ec1a7c007b0007001ec2a24007b0485001ec0f44007b0681001ec0f64007b0381001ec15bc007b05f7001ec060c007b040f001ec00f400eb0115042f401260722004980218012608da004983038012608d200498353801260d3e004980038012615120049810b80126090a004981e8801260916004981ea801260cd600498150801260d0600498123801260d02004983a5801260aee0049819780126066a004981428012604f60049839d80126058e0049828b81652008f04170023c1214008f03d10023c1a04008f09e30023c121c008f03ff0023c16a4008f008f0023c02bc0f8d003980d7800e603520039800c800e6083a00398242800e607a200398340800e60916003981ea800e60cd6003984f1800e6090e003981d1800e60c56003981ff800e60b520039804781f1a006304850018c0f44006306830018c122c006303d50018c19ac006303790018c0e44006300430018c11b4006306070018c11a4006306a70018c1a7c006300070018c2a24006302a10018c091c006303d90018c20b4006302c70018c16840063026b0018c0c0c0ba1002381e48008e00320023820e8008e090a002381e88008e0916002381ea8008e0cd6002383418008e0722002380218008e08da002383038008e08d2002383538008e0d3e002380038008e1512002381238008e0d02002381ec8008e0bc6002381538008e0062002381dd8008e0bb20023829e8008e0a660023829f8008e081e002380af8008e00720023819a8008e0b56002384788008e13b6002385408008e082e0023801f8008e080e002380e38008e0046082c801fc1214007f03d1001fc1a04007f09e3001fc0064007f041d001fc0714007f0487001fc122c007f00db001fc02ac007f0189001fc1f74007f01af03e5400e6090a003981e8800e60d020039800c800e6083a00398018800e60bb200398207800e602be0039829f800e60a660039829e800e60776003981c8800e6008600398236800e60c0e00398234800e60d4e0039834f800e6000e00398544800e60916003981ea800e60cd600398153800e607b2003982f1800e60792003984f1800e6038a00398341800e6048e00398243800e6030a003983a5800e6008e003982b6800e6005a003984d1800e6134a003982bf800e606e60039830d800e60046003982bd800e6080e0039810c800e604460039806d800e607fe003982c6800e60fba00398054800e61502003980d4800e60b5207c68018c0e44006300430018c11b4006306070018c11a4006306a70018c1a7c006300070018c2a24006304850018c0f440063048b0018c0f540063066b0018c0a9c006303d90018c178c006303c90018c00640063041d0018c1a0c006302470018c104400630a770018c1a6c006306a30018c199c006309e30018c00c400730385001cc07f4007301fb001cc150c00730539001cc101c0073057b001cc00e4007f076d001fc0b04007f02c5001fc082c007f0413001fc235c007f003f0024c06140093061b0024c15b41349003f84f1800fe0032003f820e800fe01b6003f8242800fe07a2003f8340800fe038a003f8341800fe090e003f8245800fe078a003f8197800fe0fba003f8306800fe035e003f820b800fe015607f8801cc0e4400730043001cc11b400730607001cc11a4007306a7001cc1a7c00730007001cc2a2400730485001cc0f440073048b001cc0f540073066b001cc0a9c00730019001cc1a0c00730247001cc0f640073002d001cc080400730185001cc159c1349) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x6a70012c1a7c004b00230012c27c4004b00e10012c1044004b03910012c29dc004b069b0012c1a8c004b06670012c2354004b09d50012c0f24004b04850012c0f44004b06810012c0714004b048b0012c0f54004b066b0012c1a0c004b00070012c2a24004b02470012c0f14004b01750012c05c4004b01770012c057c004b040f0012c0094010702b90041c0af40107029b0041c1024010709a50041c03cc010705610041c052c010701b10041c02fc010707db0041c0f1c010701890041c105c010700770041c0ffc010703130041c0d3c0107060d0041c0b6c010702df0041c0edc010704130041c18b40fad007784f1801de090e00778242801de015207c68012c0e44004b00430012c11b4004b) (ReplayFast.packedGroup 2 0x20e0722008380218020e08da008383038020e08d2008383538020e0d3e008380038020e1512008382428020e07a2008382458020e07aa008383358020e0536008383418020e048e008381ec8020e0c36008383a58020e0432057a8012c01d4004b04070012c0064004b041d0012c278c004b00430012c11b4004b06070012c11a4004b))))
def a16 : List (Nat × Nat) := [(15,0x17f03881b80b604f01f008003e011), (17,0x7d835c13e023), (18,0x7d835c0de023), (24,0xfd070835c1a00bc05d82dc140023), (28,0x17f07c02e407c023), (30,0x2fe08f037016c04601f), (31,0xf4079037017806e023), (35,0x9403e0150023), (36,0x7d82ec1700b7054827811c023), (58,0x7d835c16e023), (59,0x25006801b80c0052023), (65,0xee05d82a411c023)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x4110011c0e4400470a770011c1a6c004706a30011c199c004709e10011c1994004704870011c122c004709d50011c008c004b09f10012c2354004b00e10012c01d4004b04070012c0094005307dd0014c00fc005301a90014c06bc005301b10014c00f4005304170014c03cc0053061d0014c0224005303ff0014c02a4005307cb0014c1fe4005303c70014c00a4011b008d0047c023c00ed008d82428023607a2008d82458023607aa008d8335802360d06008d81bb802360722008d80218023608da008d83038023608d2008d8353802360d3e008d8003802361512008d83408023613c2008d83328023613c6008d81e08023602b2008d82068023605ee008d8390802360c1a008d82fe8023604e2008d813b802360d6a008d8343802360d16008d834a802360dc6008d806780236019a008d820c802360806008d8540802360b5608328044c2784011306650044c010c0113046d0044c1044011303910044c29dc0113069b0044c1a8c011306670044c2754011300190044c1074011309e30044c181c011304690044c1a9c0113069f0044c008c011309f10044c0384011303c90044c2354011304850044c0f44011306810044c0714011300250044c1f74011301b10044c03cc0113061d0044c122c011303d50044c19ac011306830044c01d4011304070044c00fc011304170044c0ddc0113003d0044c06bc011300070044c2a240113062b0044c020c011305ab0044c0c94011309db0044c0d440bf1) (ReplayFast.packedGroup 0 0x4700430011c11b4004706070011c11a4004706a70011c1a7c0047))
def a17 : List (Nat × Nat) := [(17,0x7d835c10007f03d01c4082023)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1475 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1475 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1475 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1475 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1475 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1475 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1475 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1475 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1475 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1475 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1475 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1475 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1475 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1475 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1475 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1475 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1475 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1475 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1475 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1475 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1475 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1475 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1475 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1475 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1475 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1475 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1475 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1475 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1475 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1475 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<1475 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<1475 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<1475 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<1475 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<1475 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<1475 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<1475 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<1475 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<1475 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<1475 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<1475 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<1475 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<1475 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<1475 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<1475 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<1475 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<1475 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<1475 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<1475 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<1475 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<1475 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<1475 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<1475 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<1475 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<1475 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<1475 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<1475 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<1475 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<1475 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<1475 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 32, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<1475 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<3872) : outRef i%2≠0 → outRef i/2<1475 ∧ newAt (outRef i/2)=i := by
  by_cases he0_30 : i<1920
  · by_cases he0_15 : i<960
    · by_cases he0_7 : i<448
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
        · by_cases he3_5 : i<320
          · by_cases he3_4 : i<256
            · have h := routePg3 ⟨i-192,by omega⟩
              rw [show 192+(i-192)=i by omega] at h
              exact h
            · have h := routePg4 ⟨i-256,by omega⟩
              rw [show 256+(i-256)=i by omega] at h
              exact h
          · by_cases he5_6 : i<384
            · have h := routePg5 ⟨i-320,by omega⟩
              rw [show 320+(i-320)=i by omega] at h
              exact h
            · have h := routePg6 ⟨i-384,by omega⟩
              rw [show 384+(i-384)=i by omega] at h
              exact h
      · by_cases he7_11 : i<704
        · by_cases he7_9 : i<576
          · by_cases he7_8 : i<512
            · have h := routePg7 ⟨i-448,by omega⟩
              rw [show 448+(i-448)=i by omega] at h
              exact h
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
            · have h := routePg14 ⟨i-896,by omega⟩
              rw [show 896+(i-896)=i by omega] at h
              exact h
    · by_cases he15_22 : i<1408
      · by_cases he15_18 : i<1152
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
      · by_cases he22_26 : i<1664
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
        · by_cases he26_28 : i<1792
          · by_cases he26_27 : i<1728
            · have h := routePg26 ⟨i-1664,by omega⟩
              rw [show 1664+(i-1664)=i by omega] at h
              exact h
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
  · by_cases he30_45 : i<2880
    · by_cases he30_37 : i<2368
      · by_cases he30_33 : i<2112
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
            · have h := routePg36 ⟨i-2304,by omega⟩
              rw [show 2304+(i-2304)=i by omega] at h
              exact h
      · by_cases he37_41 : i<2624
        · by_cases he37_39 : i<2496
          · by_cases he37_38 : i<2432
            · have h := routePg37 ⟨i-2368,by omega⟩
              rw [show 2368+(i-2368)=i by omega] at h
              exact h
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
        · by_cases he41_43 : i<2752
          · by_cases he41_42 : i<2688
            · have h := routePg41 ⟨i-2624,by omega⟩
              rw [show 2624+(i-2624)=i by omega] at h
              exact h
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
    · by_cases he45_53 : i<3392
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
            · have h := routePg52 ⟨i-3328,by omega⟩
              rw [show 3328+(i-3328)=i by omega] at h
              exact h
      · by_cases he53_57 : i<3648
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
            · have h := routePg56 ⟨i-3584,by omega⟩
              rw [show 3584+(i-3584)=i by omega] at h
              exact h
        · by_cases he57_59 : i<3776
          · by_cases he57_58 : i<3712
            · have h := routePg57 ⟨i-3648,by omega⟩
              rw [show 3648+(i-3648)=i by omega] at h
              exact h
            · have h := routePg58 ⟨i-3712,by omega⟩
              rw [show 3712+(i-3712)=i by omega] at h
              exact h
          · by_cases he59_60 : i<3840
            · have h := routePg59 ⟨i-3776,by omega⟩
              rw [show 3776+(i-3776)=i by omega] at h
              exact h
            · have h := routePg60 ⟨i-3840,by omega⟩
              rw [show 3840+(i-3840)=i by omega] at h
              exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<3872 → wantedMask (newAt (0+i.val))=get4 s18 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<3872 → wantedMask (newAt (64+i.val))=get4 s18 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<3872 → wantedMask (newAt (128+i.val))=get4 s18 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<3872 → wantedMask (newAt (192+i.val))=get4 s18 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<3872 → wantedMask (newAt (256+i.val))=get4 s18 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<3872 → wantedMask (newAt (320+i.val))=get4 s18 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<3872 → wantedMask (newAt (384+i.val))=get4 s18 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<3872 → wantedMask (newAt (448+i.val))=get4 s18 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<3872 → wantedMask (newAt (512+i.val))=get4 s18 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<3872 → wantedMask (newAt (576+i.val))=get4 s18 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<3872 → wantedMask (newAt (640+i.val))=get4 s18 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<3872 → wantedMask (newAt (704+i.val))=get4 s18 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<3872 → wantedMask (newAt (768+i.val))=get4 s18 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<3872 → wantedMask (newAt (832+i.val))=get4 s18 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<3872 → wantedMask (newAt (896+i.val))=get4 s18 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<3872 → wantedMask (newAt (960+i.val))=get4 s18 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<3872 → wantedMask (newAt (1024+i.val))=get4 s18 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<3872 → wantedMask (newAt (1088+i.val))=get4 s18 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<3872 → wantedMask (newAt (1152+i.val))=get4 s18 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<3872 → wantedMask (newAt (1216+i.val))=get4 s18 (1216+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<3872 → wantedMask (newAt (1280+i.val))=get4 s18 (1280+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val)<3872 → wantedMask (newAt (1344+i.val))=get4 s18 (1344+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val)<3872 → wantedMask (newAt (1408+i.val))=get4 s18 (1408+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 3, newAt (1472+i.val)<3872 → wantedMask (newAt (1472+i.val))=get4 s18 (1472+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1475) : newAt i<3872 → wantedMask (newAt i)=get4 s18 i := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
