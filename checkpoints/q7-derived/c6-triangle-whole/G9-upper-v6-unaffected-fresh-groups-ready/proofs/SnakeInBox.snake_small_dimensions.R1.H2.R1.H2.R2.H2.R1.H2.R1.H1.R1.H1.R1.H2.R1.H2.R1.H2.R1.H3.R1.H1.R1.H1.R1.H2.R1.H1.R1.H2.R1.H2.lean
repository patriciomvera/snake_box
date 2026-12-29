import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
  let v : Nat := (if page < 8 then (if page < 4 then (if page < 2 then (if page < 1 then 0x1d2839417a50360c4464d0c5502215741431570142156410340845e515540b815500b71530071162806e0e3c3d80e3038b0b503d50f502da408034e04003bb03f43b403ec3b20ec40fa0198353018c34a01883480d1c06109680ab04d025101440ef04fc13904d80e402d00af02b4044 else 0x117c4600f8c3e70f888ad0f848ac25648ab0e743a10e7087a0e6c877250c8760cac32e0cc4330423d08941d903b40a484c222084940e88a420e4111043c10e221010c220c88241f503921cc83001d884b01d40742110073210c84241b505640e10260f7c6561e243dd19450370f105eb) else (if page < 3 then 0x423508441ed07341009e727a09e9428509e420c7a21ea096727747a72598a4e1e3c7911e4c95e1e50960428109d420903e1dc47752554a4b1d6875c1d7875f25290964245081416c8ee1b1c8e2276065b196865922c08af17bc5ee21f887d21f1095424108041dd07040f102a23c045e else 0x3608e8e35f4e9035f8e8c3a50d813a34e8f39d8d5239cce4333c8e953884e5831dce1c3020e0037ecc0537e8e562f38e532f28b9537c4b9237bce1f2d38e172d2cd322f08cdd2d04caf2e1cbfa2fe0bb32eb4bac2e28b892e14b242c8c803201080d2630a1a286d0a542910a2427d099)) else (if page < 6 then (if page < 5 then 0x3cb0f2d3f78f2f3f8500f40390183c7cf063f58f093f65006405cef33f30ef63f2ca122838fb83ee8fb6400d00d39e4e7d3e9cfa639f10084010e473930f8b3928ffc3e8cd1d3470d1b3f18cca3324f843334ccc3e78ccf3338fa83320f823e04ccb3e6cf9a3e7cc0e3e38b562d54b54 else 0x18a05cc17285c917185c217045b916e02bf0af82bd0ae42b20ac42b00aac2aa37b054b2a2ca7f29cca69299ca5327b89de27589cb270099925d896c255894b24248e9223c8531ea47951dd87601af866518705f9167050811d03e80f283a20d8c3390a4c14e04480c101e4f4c3d00f41) else (if page < 7 then 0x166885126f485026e056f0f209580d8484e2514933148c3d90f5c13e0ecc3900e3834903dc0f503c80e80384059015c054010404d43010bb29a8a5a260097f25f48bd22f08bb22d8897225889522488902190863218885e216c7821e047801df877a1de07421d0473f1cec73318c462b else 0x4a806a0044da60de0d2937687122a30edc3d54ab93988e603e55009401ce2838acf794000e293de0ffd3fecffe33dccf63dd8ddd3564c04300cd51353cc0134bcd2e34b0b912e40d0c3428b8e3380cde3414bc82f18bb52ec8baf2d1cb452cacb292c98b062cb4618186888d274c9cf))) else (if page < 12 then (if page < 10 then (if page < 9 then 0xc40d4000101621ac8c33d70f610e004311fecac427c8ecc311cece19709fb063400f25c07853b24d6636f8a1d17503790168efc42f49fa0a5cabe2bb8a3709bc7364308abb227c2483ea8d943f94ad72bb4acd3b3c2552b6c0282b38858314cdd52828dbd3708dc51d84e36371082b else 0x181057c15f83430d183410d1011b046411a0470089022808d03580d700d803728e8a3928ec99d273899b26dca5b29f09a4148051f0f4c3870e210c325050be21b48a042e50ba1d1c78742e078642dc6fe17450b418dd0b342bc985261892023108c521b07481c006390b402d124ad0ac) else (if page < 11 then 0x2c84c4138c8e312dd8bed2fc0b5a36ec60a04c0f44384ce672db450b2d84dad3c94be434805831fc8cfe38ccf4538c0cfd33f0f992c5c8343b90ee53b98b183f04cdb3df0d013da8ba735a4ba22c54b0b2c70b1b3524f1039445110d945151448366246891900283700db036b0094606 else 0xe1465e28187570c6410b15c0af42b4849e08ec5fd1d9449f19fc6fa128c4af1b0079a048823e20fc24120b87b90e94199062807b020882c026c18f0ce87ba1ef47c013408eb13584cf1330128045407d0cf433c3118cd92ea8e4e3088fe43518d443354d45359cd433d5c54f2fa8b58)) else (if page < 14 then (if page < 13 then 0x11c827509944a123f8a150600cbd10dc4ec0728d840c90beb30b48e7237033f1d4478b046030a16a05aa0a8050710a466426d41c513e501b13d0a4c13d880b13c845d1188a4413e07a013e8a71298c3991dbc5a12aa008f01f817500f804e0a981f92a3417d2ad005033688b52b74b12 else 0x82c1d9119042219504d223a04c8069029606b828f126841d12a4e1437b4ee11e281b226482850dfc4803808ca70b7c67b08e4643119427826786441d3064a195447623904b8132479824783cf12f493e307c44f3b043203854ab323f09ea0c946d709b427206d49c709c4235285c5bb) else (if page < 15 then 0x194c9cc3b287af24208de0c8c9f930ac5f542983ac0ec03ad0ea49572494e6434f4d402584bff2f1cd2b3e44fbc349cba42f5cba62f64f8c3520f1b3f10f0d3c2cfcd3f0c7b217e09a32028a812a089a2321428d110c9eb2620987276c7ab09b8a76277c67a265c9271ecc4db0c38848 else (if page < 16 then 0xf589052a64daf075c9ff09807ae130c1a813444270c3030224fc96b25a0e12226c8aa3fe01a214782ce1c68473032446c09ac7272060a0132b4cac2ad4df0070844c2b844a630c44c22b403731434ab106fc41f3f8ccfb344482d314041613bc4b212dcad413dc7b630709f027dc9f4 else 0x10c608d04ad27804ab32186cb3a48192074042607481ec3a8c1cf0cc81ce08e818207ac1cc1f3c1d810ac4dc138815e201c7b4242844b11344c022e01ea12d88db1ff8dc312b86df306ce930c104ac0c0c2f30cdc2eb30fc471204837a00b04470dec4210df0a3826341b1)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 8 then (if page < 4 then (if page < 2 then (if page < 1 then 0x42ad0ab42ad0ab16a10ab053418242ad0ab42ad0ab42ac1cd12c50ab42ad0ab29a90ab07510ab42acc0a42ad0ab42ad0ab42ad0ab42ac5b442ad0ab1034b0642ac3292d981d213c41d142acdff1dc49c8131c1b20dc800113188c63a30b7830c0ca009d073732a8c243a18e573a14c73 else 0x42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab28790ab0efcde730c89ec42acb8b20b90ab42ad0ab42ad0ab42ad0ab13250ab256c25e42acc8f42ad0ab42ac1d342ac4f324e017b42ac95e12650ab327d0ab42ad0ab42ad0ab) else (if page < 3 then 0x42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab10a10ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab12f50ab else 0x42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab)) else (if page < 6 then (if page < 5 then 0x42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab else 0x42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab) else (if page < 7 then 0x42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab else 0x42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab))) else (if page < 12 then (if page < 10 then (if page < 9 then 0x42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab else 0x42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab) else (if page < 11 then 0x42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab else 0x42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab)) else (if page < 14 then (if page < 13 then 0x42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab else 0x42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab) else (if page < 15 then 0x42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab else (if page < 16 then 0x42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab else 0x42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab42ad0ab)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 8 then (if page < 4 then (if page < 2 then (if page < 1 then (0x3c81040720378203901b8066080e406e0299b847e080c4052011e204101880b6080c405a011968447680c405a025c405a025006fa0310168096d015809401b880b4056025ec05a02b005ca422304072031014e901880a404b880a404a009e4062029012d202701280271014809c04b9c06e027003e701b80a404fb80a404e007c204101080670810404201dc202100f80660808403e0198403e019008e1010807c03b0404201f00ec201f00e80463e1118403e01b00bdb01d806c0176c07601f00df601f00d802ed80ec03a01bec03a01b005db00f8074037d807c03a01bf807403600bae03700b801eb80dc03e017dc03e017003d701b806402fb806402e007ae01f00c805f700f806402ff00c805c00f44062011007e201100780271008803c01b0807c02200ff804401e007f804401e00b9a02d00e8036680b402200d9a01d00880366804401a00b9202900c8026480a402200992019008802648044012007,0xb020ad40aa60a780a620a340a0609d809c209940967093a090d08e008b3089d086f0841081407e707ba078d075f0731070406d606a8067a064c061f05f105c3059605800553052504f704ca049c046f0441041403e803ba038c035f0331030402d602a9027d024f022201f501c8019c01700142011400e600b8008a005c002e0000) else (0xbe05b027807f0817c09e01ffa05d0268077e81840ba01dc205d0268077e81840ba04dba05b0268077e81740b604dfa06102e816f081740b604df20590248067c81840b2019c20590248067c81840b2049b20570248067c81640ae049f206102c815f081640ae049c205102480470814409a011e205102780470814409e011a785369e149a784ee9e11fa784477817c09e047de05f027812f7813c096047a6847f081740a204dda05d02681175816c09600bb604f025802f5813409600bd605b026812e7813409600bd604f026812ed813c09a04ba485069211fc20590288126c812408e045ae04f023801f3815c09e047ce049023801eb812408e007ce057024811e7812408e007ce04f024811eb813c092047a084de8212da0847e82111fa04101e8077e810407a02dfa04101e80ee080f407601d8203d01d80b67611ff603b019806fc8104072029,0xa480a1a09ec09be099009620934090608d808aa087c084e082007f207c407960768073a070c06de06b006820654063e0628061205fc05e605b8058a055c0546051804ea04bc048e04600432040403d603a80392037c034e032002f202c402960268023a020c01de01b0019a0184016e0158012a00fc00ce00a00072005c002e0000)) else (if page < 3 then (0x2fe149bf8506fe13bbf84defe11ffe07b03b81be040fe077037c081fc0f606fbe85c6fa161be8507e81d40ba03d8103e81d407b0207d03a8176040fa075036fd03d81d407bf40f607502ec081f40f6075f606b02d80eff81ec0b603bfe07b03580eff81ec0d605bfe07d03d80eff81f40f605bbc85c6f2161bc8506f211ff207502c80e6040f207501cc081e40ea0598103c81dc0ebdc0ce05701bff03b815c06ffc0ee06701bff03c81dc06ffc0f207702bdc429f710a6dc428371096dc01e008003881b80d80680285c01e007103701b00d00500187f03781ac09f0207d03881b7e81b409a02de206d02680b7681ac09a02dfa06d0358137881b40d604df206902480a7881a4092029f20710348127c81a40ce049e20690338126c214fb08536c2141b084eec2137b0847ec2111c205d02c8146f815c09e01f,0x9ce09b809a2098c097609600932090308d408be08a8089208640835080607d707a9077b074c071e06f006c20694066606380622060c05f605e005b205830554052504f704c9049b046d043f0429041303fd03e70383031f02f102c2029402660238020a01dc01ae01800152012400f600e000ca00b4009e00880072005c002e0000) else (0x7f82fc15e09fff05f82dc15f7e0b7057827ffc17e0bb057df82ec15e09fbf05d82dc15ffe0c105f82bf0417e0af04fe082fc16e0afc105f82ec15ffa0c105e82b70417a0ad04efe82f41760adf906082e41537e0b905b825ffc1de0bf057f782fc15e0a7ef05f82bc1577e0af055823efc15e0ab053f682b414a08ded05e82b414bda0ad0558296b41560a5046de82b41560a5bf05d82bc157d60af055822fac15e0ad055d782b415608be90548294113d20a90538296a414e0a5044dc82a414e0a5bf05b82bc14fce0af053821f9c15e0a9053d782a414e087df05f827c1373e09d04d822f5c13e09904bcf826412e087e10688284123a20a1048822744142091046d6827412208dcd05682341175a091046822e7412208d045e88324122089c90548244113520990488226a4122089043cc82441120878103c81840830207d0308106040fa071020c081fc0e20618103f81e40e30207f03e81c6fe17dbf85e6fe171bf8586fe14f,0xb430b140ae50ab60a870a580a2909fa09cb099c096d093e090f08e008b108820853082407f507c6079707680739070a06db06ac067d064e061f05f005c1059205630534050504d604a704780449041a03eb03bc038d035e032f030002d102a202730244021501e601b701880159012a00fb00cc009d006e00580042002c00160000))) else (if page < 6 then (if page < 5 then (0xfd07a837417bfa0f507682f7f41ea0ed06ec041fa0f505ec041fa0f506ec041fa0f5076fe83ec1ea0ed8083f41f60f5fd07d83ac177f20f507482e7e41ea0e906cc041f20f505cc041f20f506cc041f20f5074c041f20f707afb839c1ae0b7ff07b839c1aff20f707382dfe41ee0e706bc001e20ee07603a0160070f107703b01d00d005801c2020f10748346020f10768347c41da0e9068c041e20ed074c041fa0f1076f883b419a0adfd07883b415bfa0f10768337f41da0eb066f883b41d60adfd07883b41d70107c83c41d3e20e906482a7e41e20e9054fc83c41d20c9f1074839c153f20f1074839ff41c20dd066fc83841b2099f906c835c133c20d906b8267e41c20d906bf88344192091e10688324123e20e10688327c41a20cd048f0834419a091f1070834419be20d10678247841a20cf048f883841a20cfd10678324123e20d10678327841a20cf064e8833c19a091f1068833c19bc20d10678337c41da0d1066f6833418a08deb0678334197ce0d7063821f9c19e0c7043eb833c18e087,0xc1c0bed0bbe0b8f0b5f0b2f0aff0ad00aa00a710a420a1309e309b309830953092408f508c60897084007ea07ba078a075b072b06fb06cc069d066e063f061005e105b105820553052404f504c6049704680439040a03db03ac037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000) else (0x33815804e0167f02a00fc028fc05401f0051f00a803c00a3801500600146702a009c028cc0540130051740a801d00a2d81500360147f02400fc010fc04801f0021f009003c00438012006000867024009c010cc0480130021900900240042e812003a0085b024006c010d282934a024808207fc0fffa07dfb03dfc81e7dc0efde06fed036f581afa40d3ce067e1030ef817f740bbb2059d702be881473c09f9604bc7023de80f6ec07772039b701bd780beb405b5602ba9014d3809e840433e01f9d00ecd806e640332e01791008c7803e3401b1600b89004c3801e020f90708307fc1ee0df05fff83ec1be0bf,0x7660737070806d906aa067b064c061d05ee05bf059005610532050304d404a5047604470418040203ec03d603c103ac03970382036d03580343032e0319030402ef02da02c502b0029b02860271025c02470232021d020801f301de01c901b4019f018a01750160014b01360121010c00f700e200cd00b800a3008e005e002f0000)) else (if page < 7 then (0x1bc0ce027de067023f7037819f4819c08fbc0d2067ea065012df02d806ef81740b77c0ae017be057023f702c815fa81565011dd0108077d0108076100e8036100e806ec8084033c80840330806402f2c01e00bac01e00bd803c01758034017e00d005c7007801e7007801ee00f003f802400f6007e046efd6069dfe07e01f80f9fc0f803f01e3f81c007e0307e03800f8060f807001e00c1fc0ce03f013bf019c07c0277c03380f004ee0067018009dfc0cc03f0133f019807c0267c03300f004ce006601800999c0cc0270133f819007e0247e03200f8048f806401e0091c00c803001233819004e0247f02e80fc03afc05d01f0075f00ba03c00eb8017406001d6702e809c03ac805d0120075fc0b603f00dbf016c07c01b7c02d80f0036e005b018006d9c0b602700dbf815807e0167002b00c002c,0x9b10990096f094e092d090c08eb08ca08a90888086708460832081f07fe07de07be079e077d075d073d071c06fc06dd06bd069f067e065e063f0621061005f805e005b105820553052404f504c6049704680439040a03db03ac037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000) else (0x14c03d81b00b605002781340194e03701780a004f024807c00fc80d406603200880140068003841b80d70680282d415fc038018cb04f0270137d40e6072028b4a035a20450218109a505af403601a00c90630312bc1440910478213ec1d60abed07582afb41d60cbfb07683afbc1da0ebe7063829fdc1ce0a7ef073831fdc1de0e7e9073829fa41ce0c7f7074839fbc1d20e7eb073fb835c12fbe0d704bef835c18f4a0a3dd05e82777413a08dbd04e82377414209dbd05082768413a08ddd04e826ef413a09ba104e826f64132089b904c822764142099b9050826684132089b904c825e841320979d04ce5826c1175609b045e582341175608d045cd82341178e097043d3825c10f8e089043d3822410f2e089043d282162c10fac09602bde06b015ef035812fd81bc0d7bc0da06b,0x979091508b1085c081207e007b10782076c073d072706de06a20680065e063c061a05f805d605b405920570054e052c050a04e804d304b1048f046d04580436041403f203d003ae038c036a03480326030402e202c0029e027c025a02380223020101df01bd019b017901570135011300f100cf00ba00a500840063004200210000)))) else (if page < 12 then (if page < 10 then (if page < 9 then (0x554043021000d5501140840056c834a074d906941e95fc190048afe0ce02772032018bc80cc062da82bf830015803d00c5a82bf810404201fc00205a028413e0910427a83c41dc0e407083781a00b405802881400840384041ea0f10720384169dc0b705802bc15408e8083fc1ea0f107202d2e00f004001c40dc06802800b7fc1fa0f107203401600a204201c23c05e01f007c0340160075a02b0088014006ce03f81840bf5fc17403a8083d41c80e106082d3f81800bf05d02d813da507203041620af0517f0380180081038e2205400a2d300700314803401600a0049007801e000f907b03a01b00b8ddc6b18003f41e20ee07203401600a204201c30015006802100f0070030010cf057828811e084d283c41d20c90560288109a507881c6aa013c03e00fb602d015806dd00e075e0a204f823c1095fc19804ca7033019006e02f016c0a004f00770837c19fc20df04fff83841bf6809c04c0213841820b40508213041680a10488213f01f00f507202d2aa007c02200fe105a028413e084aa800a0037082d014209104278834412204c02477034019e0ca063023bc41d40e9064828a000f107703b01820b905481c3c41da0e6056828bbc1c80cf057828bfc1de0e4057828af008003c81d80d006102480e34a0ad054f883bc1c80af051694182041,0xf230ef10ebf0e9c0e790e540e2f0e0d0deb0d9f0d600d4b0d0f0c6b0c210bd80b8e0b2a0aba0a630a2809f909d4098a094108f708bb08960871081a07d007b8073a06d8069c0645062205f005c105a9056d054804d704b5049304710442040603ca038e035c032002fb02bf0283023a01fe019a015e012200e60082005f00230000) else (0xbc83a80f406e03601ac09402aa783980ec06e034019c08c026b883980ec06e034019c08c026a783580ec05e02c015c08c016bf83580ec05e02c015c08c0168f83580ec05e02c015c08c016b083580ec05e02c015c08c016a082700b803c010007403400c8882700b803c010007403400c8f82700b803c010007403400cb082700b803c010007403400c8882600b0038010006402c0088f82600b0038010006402c008b082600b0038010006402c00888822809402a00d003801800b8f822809402a00d003801800b88821808c02600b00380100078f821808c02600b0038010007ed474103976839f81cba181cba11c0c1d40e40350193a01c5c1d406ae8470307303900cc064e80717073019bb483f81f007e03c76b07f01fb8b1bb41c8064ba45a9051008ae8169c144022b4c09c00e5a82bf8260031698130018e7c717ddc6c506b015b761b174e19cc190048cbe0cc02669c32fe9a339e5e31082d806d88c17403acbc623cbc62105d00eb3918871117e4168034bf45d105400a2fd174efd174415802cbf05d1b4c57fe046ed07001837783800c1ac41ac05602a6b034d833809da7419c04ecbe0c802462305b00db1002d00697e015802cad45550480042bf0240021b10d36054afc555,0xe640e000d9c0d380cd40c700c0c0ba80b440ae00a7c0a1809b4095008ec0888082407c0075c0737071206fa06ae067c063005fe05bf059a05680536050404df04ad04880470043e042603f403cf03b7039f036d0348033002fe02e602b40282026a02380220020801d601b1017f014d0128010300de00b900940062003d00180000)) else (if page < 11 then (0xc6053025811c088043f702c015e0aa053023be01d20e60720320151e00e907303901900a8e806c03401920c40446e034019a0ca0620233b01b80d00668310119a00b00488238118088e405a02b01500a50517502e81580ab04500ab3015809c04682280190107f03f01e00e00607b03b81d00e7063029bf01da0ea0720330159d00b805802a414c0889902c806c034019808b601700a004c82581110007083781b80d80504001fa0fa0760370179b80bc050027413408cfa05e02ec1640aa04d7302d81500a7043009a000bc05c02c0140040f806002e41680a804c7c03c01d20e406402a2020fe07e03e01c00c0f806002e416c0b40547c02e416c0b40540263001720b605a02a0131f80f007683a81c80ccb6050827812e086a203100c8048022fc03dc1cc0d605b7f03dc1cc0d605b7f03e01ee0d605b6b02d813c0970437f03e01ee0e606b6b02d813c09804bfc03801b20d60647003641ac0c804c73035819c0c8063f503381980cb0457f03801be0ce04f5d027813809b0456b02781300970436402a01300890437303381900c70436b03381900c70437e03801ba0cc04e7f03f01f60ea05d6582e81580abe406a03301900b405602a008b901a80cc06402a00d004401c00c5140e406a03301900452503901a80cc0640117202d01580a803400e0062ea07202d01580a96f03901680ac054a8034011007003000a0035d40a803400e00626605401a00700312502a00d0038018ba8088014006bf83a80f406e03601ac09402a,0x114810ff10b6106d10240fdb0f920f490f000eb70e6e0e250ddb0d920d490d000cb60c6d0c230bd90b900b470afe0ab40a6b0a2209d8098f094608fd08b40878083b07ff07c30787074b070f06d30697065b061f05e305a7056b052f04f304b7047b043f040303d40372030302b9026f021a01dd01a0014b010e00d1009400640000) else (0x1f20d706082801320910438063a11c0c1680a504201a80cc02d8003c41dc0cd06482c0144070bc02000f20760340160082037b803c0100071037013405a011a701b80bc0500278118017ea0b605a02cc14a075012f883901680b10578294109c80b405882bc14a09104250018007d01f00e0060020a701780a004f025011801d3a03d00f807803b01900aaf008003c81d80d005801c50018008001f00e0060020b701f80e006f035019805d7403e01e00ea07203200d2800c004000f807803001050018008001f00f0070020a0030010003e01e00e00617c04001f40f406c02e00f25806c01e00c005a02a0065380dc05e028013c08c00ea701b80bc050027812808d4e03701780a004f025003a9806c02e014009a04a0225f80fe07a03b01b80bc03e9d01e807c03c01d80a80351e02f00f804001f00d003a3c03e010007c0340160074400a0020008803801800888014006002000880380114803401600a004902301129006802c01400920460044780bc03e010007c02c00e8f017807c02000f806802d7e04001fc0ec06e02f00fafc08003f81e80dc05e01f5f810007f03d01d80bc03eb002000c205e02e01400416004001840bc05c02c0142c008003081780b805801058010006102f01600a0020b001840bc05c02c01400414c03601700a004d025003220050018008002200e0064400a003001000440180089b01d807c03801b809802d3603b00f806e032013005bc41ce0af05502a411dec0de06c035c18c096ca055026811c08c045fd03b81d80eb06502ab7814009f04d025811d0007f83e81ec0ee06f7e030017a0ba05a0273f017a0ba05a02b0139ec0b805b82c814c096fc06002f41680ac04e7f030017e0ba05b027b0017a0ba05a02b0139d80dc06803341940c492019006802c0140097b01780b005682a8119600a00488238118088,0x152114be145813f41390132c12d5127f122911d3117c112510ce107710200fc90f720f1b0ec40e6d0e160dbf0d680d110cba0c630c0c0bb50b5e0b070ab00a590a0209ab095408fd08a6084f07f807a1074a06f3069c064505ee0597054004e904920449040003b7036e032502db02920249020001b7016e012500dc009200490000))) else (if page < 14 then (if page < 13 then (0x34a0fe067017c03f5a819c09000f803f4a0ce05600b003e00fc004001fc0fa06e02f00f8076030010670330120071028f801c3110694220050018008002200ed283fc1c80c10578246d30584180080030813407c03b01b80c405a02500fda60308104043bb8d8a5a608f017807c02000f803b4a0ff072038415e09fc441a502080c4023fa0eb05d82c015a08cfe077030016c0b0057829813c08ee8071703f81bc09fbb8d8a07f02f813f771b142fe0d603f81780b004f02480dc02dd00e2e6c50bf02000fe06e02f00f806fd00e2e6c50bf02000fe06e02f00f80773808003081780b805001e008003a01a00669413c0610108046e88694058028c441a501600a2d402781200610108042e8069413c090010d8010007d030816c0a002000ff030d281fc0e206f016f4038b81a80cdac428208003f81b80a803e010007c01d5fc34a09e0208087641a507e83e74a0e00480104043d041ea07c03c01d6d30240082021fe07a82040ea071020e9413c090020808758817c0a804f00feee362817c09e01fd281cf4a0e004f0104043740ac03e810407b74034a09e0208087a083f00f9d041f0078b60540104072019ba21a505b02a0082039d281c80d406603200b0051c80d006783241740af05602ac14408e04255404581b80bc04f026812406e02600f8022400b005001c00dc06001f00c804401c008c0048014009a03e01d80e005a020008803b380dc05e027813409202600b00380100079e02f014009203e01b808003e011006001fb81da0d005802bc15a0a5048821c05c010a703380e406e02f015009e04d024808801da00c805802ac1500a2048823810c084b4c5540880140092030010004401ddc0ed074034019e0c906302381091e05b017807c03b010007c01c0078003fc1fa0f607703781b00c604b4001dc0e1068033c14008e030013bc41dc0e106782d014409f0426f035814009f04d026011c086,0x15da159d155e15141497145b144613e0139612ef12bd124a120011c11178110810c9108a0ffd0f7d0efd0e730e360e040dd20d860d470ce30c970c650be50ba60b760b390afa0ac80a7f0a420a0309c409ae0971093508f608d108ac0870082407cd074306b6062c05a20518048e0404037902fc0289021901a8013700c600630000) else (0xd285381c80a803701900bc054028013c05000ed6265f0d2853819c0cc06401b80a801f0076b1030817c0a801fd6216004001f40c2054028013409202000fdf010007d03601ac0c204d01d80b758974034a16007a827810007503081400417441e00e4037813f5896982c008003c81840bc05402800834a11e05b013c07c02c014008003e00ed601a5067027801fac4aa811e02f015007c037010007c01d5f812004f007df82d306942800c004000f806e0300106b12d3030010007903401840a8050026812407c03b01b808003f7e034a14006002e816c08001f00c00418e0b6054029f9019e0cb05782a414e0a5f807b831c16dd08e066ee36285f81c808003f81b80c805e01f00eeaa047816c05e01f00ec04001f0076c81fc0f004081f80c39c0ba04f00e801fac4ba01a508f027812007f01f00f4031da434a14007f030010007e01f00c0052020e406f034019e0af052e941c80d005782801232c03600ec06002d0150074023a5070030417e07c03c018005dac034a0ce06603201740b604001fc0ea06e032017807c00ed905c01e00d104882000dc06002800c005bac40fe05f02a007ed304b0220090036014009a04901d80c005a020007eee0d285f81820bf05782000fe06e03269c0b803c01a209104001b80c005001800b74a17e04001fc0ea06e032017807c03b01bf030d905c01e0080037014006002dbe02000fe07d036018409a03b016e942800fe06002fc15e08003f00c005a02801074038b81c40de04fd6217e0b002000fe06e030814007c020d625a82bf858010007d03081780a80500105f010007f03e81b00c205b01e6b102d01580a9a503e01d40c806102d01640a801cb4c16004001840bc0500268124041bb8d8a05a02b6941c80d0060824411d7e04001fc0fa06e02d80f803fb20d282e81677007802000fe06e0280134092030008f803a41c80c8054029fb81c80de068033c14e08e0424001fa0e106702801320900388147c01c80ce03f81bee883c0062011ba20f002080c73819804c00f803f4a0fc06701f003e00fddc1a504001fc0dc06402f01500a004f01f008003e00ef806402a00e2069d2838019c06000f803f4a14e06703301900ba037017807400ee820f504081fc0ea071cbc1a505d010407a028,0x19d4193c18af187017e3177216e516a6162615a8156914e914b71437136912e912ba12641235118e111b10d1109510150f880f3f0ef50e910e2d0d6c0ce10ca20bfb0b7b0aee0a6309f0097f08e708a80828079b073707050694062105ef05a5054105110493044a03e70376033a030802d6029a0250019c016001160098004c0000)) else (if page < 15 then (0xe847030bf83901680a504201fc0dc066032013c09a03b016f42381974434a0e707202100d50107a83c41c80c105a74235885f41c808003f81b80c8054028013c07da7434a0f507803901bc0c104f0147a11c0c1c807f037819009f74434a0410188046000f107703901c20cd0580288108070f0077030017e0ba05b02c01540a804e826c11de00e404882000dc029bf61a5a7835c0f405e02e016c09401abf835c0f405e02e016c09401ab0835c0f405e02e016c09401a8f835c0f405e02e016c09401addc6c506b816b58835c0b4054fc07d03781ac0ca05e82e81680acd6065826fec1ac09bd602deb827813608dd605d826c117ac09f04e826fac1ac0cf065ef83741adf40de06e035819409ad705d027013608ad6067832c117ae0ce066032c115d60d6065822fa81ae0ce066032ff01ba0d70660273ec1d60d605dff83f41f60d6fe07e03ec1ae0bafe07d83a81ae0bafe07e03ec1d40d7ff07d83ac1add08d3a171072033810007f03701900a805001f7803901c00a804000a78183f81e00e40378193f81e00e407003380de041f00540278101e00c10540202e883c01c80e106081bc0c9e00e004f02434a0ce04f024009e00fd6217f08003e41ea0f0070833812007f03a81780a805102780f807603700fff03c01c80c105f82a012206ffe07803901820bf03781900c3fc0f007202780de064030e5f07e03300e206dd285c41c80ce04f02000fe06e03201780a805002780fbc00c204f00f803ff81e00e004f01fbc01c80c105f82a01220800375381fc0f0072033813c09103f01b80c002eba00f004f01875883f80e406102f81532f85c41fc0f5066032010007503901b80c205001f78008250068024810406e0300148098023bb8d8a554035813c096047,0x1420135f12f912af121511a21149110a108c0ff50fac0f940f300ecc0e680e040dd20da00d300d0e0cec0cd70ca80c790c4a0c1b0bf90bb00b740b450b090ada0a9e0a620a330a0409c8098c095009210887083e07f2079c076d073e06e506b6066c0577051404b1045b041c036a032e02f2028f020401d2018600df00ca00590000) else (if page < 16 then (0x35896a0afe16007a82000ea06102f014004001de00660320120051fc07683901a00ca05802b01520a2050827412208e0427e030017a0b40560287a11ac4aa814e03701900a8050027807c01d0007883b81d80e006703301600900386942000ee072024410006102780f804001f007f4235885f829c0e404001fc0c805e02a014009e03ecbe5a82bf858019808003081780a004d0106941dc0e4068833019009104001840a004f01f00b804001f00769c2d306942c00cc06402000c205e02800831106941980bf04001f40c205e028013c04001fc441a507f82fc14403101100471106c81fe0bf05d02bc120080028008002397c1c00cc02e815b8103801ae0cc05101776283e01c00d706601e00bbfe0ee074039c1ae0c605369c0660288099ac41c005d02b0137641a5072eb104001c80dc06102a014009e03e011008003e00ead60b4051008b110288120010d28144074036d8a1a507f03800be01fb405401d00d003801b00c002b4d83f81f807c02f807f4a0f1072033c12003a01b007c01f97834a0f1072033c15e03a01b6ed0d906941fc0e00408106000f507883b81a00b405282440e1a507e83e01dc0ec07483901be0d006783201780b005402841230107883b81da0df068033c1600ad0540294142091ee07683a01ce0d0067832411c084f107683a01c80d806b034018e0a9053829758969823c05e02a00f804001f0076230d285f81c808003f81e40dc06402f015007c01f8003d41c80e106802d013e084c445a60d2850018008003e80f8060020f1072034019e0a504f823b5896982c008003081780a80500268083c41c80de067829414409104262206000d0038018c4457f05100d0045e20e406f033c19a0a2047021358955023c0ba05b01780a803e010007c01dac4aa816106b81e80bc05c02a00f807602000fc001fe0fd07b03b81d60def107503a41c80e006c82881310007f83e41d00d705482669806c030816c0a004d0250113b81d80df068033c19a0ca062023b4a09e00f6941e20e40578278108041010f4235885f81c808003f81b80c806102a014009e03e0106b10a082000fe06e030814007c020d283c41c80e10578244109a5068833c13c041010f42358974434a17e072021010007f03e81b80bc05401f6941e20e4068033c1920b0057828412208ef107703a01a00cf06683241600a204702100e100078839019e0cd05802881080708003d41e20ee07203401820b40528288108070,0x1bee1b541b181a671a1e19911913187b17d41747167b15ee155414ee1461142213d6137d132712f512b6129311ec11ba11881158110c10aa105e0fed0f870f2e0ebd0df10d4c0cdc0c520bdf0b380ad40a5409fe097e091b08dc089d083a07ad071306bc06590602059e052e050b04a703f30380032902df022b01a0010900980000) else (0xd906941fc0f107703901800ba05b02d01600af051027c12008e04201c80e006e02080971106941900c0048023810207903a814009a04901d80dc01dd04afe1b20d285f02f014006002000fe06101d80dc062020c461b20d285f81fc0f105d02d815e0800376942800c005d02d81000750180083641a507802bc13e090ba21b20d285c01e00800370140061b20d282f815fac4aa81b20d283c01a209104001b80c005e02780c005a01c00c003b641a508003f81e20ee07002c010005e028013c04001f0076ee34e06942c010007883b816008003a81840bc050027808003fac43641a507f03800bc050027808003e00ed906941fc0e006702780a004e010003b641a508003c41dc0d00586b10d9069410007f02f014009e02000f803b4a100078839015e05102780474e06c834a0fe066024009e041010007c01db20d283c41c00ce05782781200410076c834a09e04001840bc050020808002200ed906941fc0e00670278120041010003b641a5067024010005e027010404001f00769407fd08d625540a703900fe06402a014009e01f0076b12d305801ea0e004001d40a002000fe941c00a802080a0043a507002d8082036010da60b081780a0030010007c02200ee821a508003fc1e20ee07202bc102061020e942fc0e404001fc0fa06e02f014407da503501980b405602a74135886942fe0e607201fc0fa067030816c0a204101f007efc08003f81f40ce05e02d80f803fa506702fc15e08003f81b80c20500270134041b20d285f819c0bf05d82bc10007f03b81b809da70b4c0d1067024410007f037018409e03e010003ad306942820cc06402000fe06e03081780a003e0106ee36281840be04ff8070033810204e020c001fe0f1072033c15e0a2c441a506782bc062020c441a508083c419e0af018e942020f107703901be0cf056028412208ed284041e20e406082fc15fac4c441a5088033c15e020008e5e31106942800cf06002bc10007f018008358988834a0cf057827c040011d386220d284401fc0cf06002bc052020008e9c0d284001e20e406782bc0a2011e066220d283f818006e02800f804001f008f883b81c80e1067829411d88834a0fe07882bc0be01fe820fe07a82040ea072020e942000ff07c03d41e20c005782400ec06002c00e004001f00c69423e06f03301900bc05b026812808203b010007c03a006d6211f03b01680b0054027812406e01fc441a508003fc1f00f5078830015e09003000e004001f00c6941fc0f807a8244102041010007f4a08103e01d40e2041010807c031bbc1fc0f507002040ea072e820f504081fc0ea061d625a808f01780a803e01d808003e00e,0x1e441d2a1c691ba81b1b1aaa1a6019ed19bd18e21823175516c8164a15f315661502147513f7136c12ee1263124d11b3113310e9109f102c0f9f0f210ed70e160da50d0d0c750bce0b270ae80a9f0a4809fc09a3091808c1085b07ce076806db066805db0585052c04d30407034802c802070196012500cc00800000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1085 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<4294 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank) i else 0x4002000000000000000000000000000000000000000004002401000000001045180048001401000054000000000020000002000000000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<4295 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<4295 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<4295 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<4295 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<4295 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<4295 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<4295 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<4295 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<4295 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<4295 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<4295 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<4295 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<4295 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<4295 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<4295 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<4295 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 61, refAt (1024+i.val)<4295 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1085) : refAt i<4295 ∧ rawSeed i=rootMask (refAt i) := by
  by_cases he0_8 : i<512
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
theorem seedOk (f : Nat → Bool) (h : ∀ j<4295, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1085) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<4295, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1085
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x19824580066095e00198254800660fae00198201800660be20019823d8006606d20019823c8006608860019840f8006606860019824b8006608ae001982198006600320033806c800ce064a00338011800ce0b5e00338019800d60d56003581b5800d601be003582da800d602a6063c8019c10cc006702d90019c11ec006703750019c11e4006707d70019c213c006706310019c135c006701590019c16d40067037b0019c04e4006704d10019c18f4006703cd0019c022c006704d50019c0e040d590023815b8008e0886002381a18008e08660023823d8008e06d20023823c8008e020600238011800ce02720033809e800ce0c7a0033807781aaa004704330011c10e4004702d90011c11ec004703750011c11e4004707d70011c213c004706310011c135c004705b50011c0e0c0047015f0011c1354004706290011c18f4004702450011c01fc004705e70011c0b1404ad00198221800660686001982198006606d2001982d9800660de20019831e8006602a600198077800660b6a0019809e81aaa002f086b000bc07c4002f046b000bc07ec002f01f7000bc07fc002f02db000bc0e34002f03c5000bc10c4002f047b000bc0da4002f07d7000bc18c4002f0341000bc1244002f0443000bc207c002f07af000bc083c002f0215000bc0d0c002f0497000bc12ac002f04ad000bc1234002f02b7000bc123c002f0433000bc1c24002f04db000bc132c002f0017000cc21c40033010d000cc16b4003305b3000cc03740fc50017825a8005e08860017824b8005e05b6001781e28005e05b2001781b38005e0ee6001782628005e0f5a001780828005e002e0019800c8008e097e002382248008e0746002380448008e01ee002380058008e09d6002382e28008e0066002380008106200330105000cc0a540033007d000cc000c003300e7000cc1394003305c5000cc008c00330009020c4005e096a001782218005e092e0017800b8006600320035801a80d2e052a034b803e80d2e01ce034b827280d2e0692034b801280d2e0832034b824a80d2e0d56034b83f180d2e06a6034b81ab80d2e02b20764801ac12fc006b0449001ac0e8c006b0089001ac03dc006b04eb001ac0d4c006b003501a5c10640697075f01a5c1aac0697034901a5c0d34069700dd01a5c04f409e50231816c808c608f6023181ba808c606d2023183eb808c606ce0231816d808c6078a023183b5808c6094202318263808c60c620231826b808c607e2023183d3808c608aa02318255808c6091a02318259808c6068202318221808c606860231824b808c6086602318384808c609b602318265808c60eea02318248808c60f5e02318107808c6056e02318217808c60fde023180a6808c6021a023180b6808c610ea087080d9c21e4036707d700d9c0b6c036703c500d9c21bc0367040300d9c21ac036701ff00d9c0b640367047b00d9c0dd40367063100d9c135c0367038d00d9c0d9c036703f100d9c0fb40367060300d9c06cc046307a70118c11d4046304ab0118c12cc046303410118c110c046303430118c10cc046307750118c132c09b501b38437806ce0fae01b3823c806ce085201b381f6806ce05b601b381e2806ce071a01b3821c806ce080601b382f8806ce083601b38233806ce044a01b3815b806ce0c0601b38232806ce0ee201b38038806ce10f201b38435806ce03e201b38235806ce03f601b380fb806ce03fe01b38218806ce08f601b3816c806ce06ce01b381f8806ce090201b38242806ce046201b38248806ce062201b38192806ce063601b38259806ce02c601b38255806ce094a01b38333806ce093a01b38262806ce0c7601b38438806ce012201b380d980d2e097e034b83d480d2e0746034b800580d2e0b4a034b814480d2e068e034b800280d2e08fe034b820c80d2e0ca2034b822580d2e0716034b80db80d2e035e034b803280d2e054a034b82be80d2e0b2e034b82bf80d2e0ada034b83a480d2e079a052e80d9c0fb4036703f100d9c1294036702db00d9c0e34036703c500d9c10c40367029500d9c000c0367042500d9c16940367028d00d9c0d3c0367000d00d9c11f40367041900d9c19440367048900d9c0e2c036701c700d9c06cc0697034b0300c0a840c03057d0300c18040c1b059b0306c15540c1b03cd03a0408c605b20231823d808c606ea023183eb808c60c620231826b808c60dd2023180b1808c6068202318221808c6068602318219808c60eea023182658136a02c7048500b1c120402c7046b00b1c0fb402c703f100b1c122c02c704a700b1c0b6c02c703c500b1c0b6402c7036700b1c12cc02c704b700b1c12ac02c704a500b1c199c02c7049d00b1c131402c7063b00b1c183402c700910438401c610f2007183eb801c605b6007181e2801c610de00718201801c607da007181c6801c60be20071821c801c610d6007180f8801c608d6007180fd801c603ee007180ff801c6086200718318801c605b20071823d801c606ea007181f8801c6091600718253801c60962007181b4801c609060071825c801c609920071825e801c609b20071823c801c6109e007181b3801c605ae007183e1801c61026007183d9801c60836007183b8801c60c0600718214801c608660071815b801c6044a007181a1801c60886007181a0801c6092600718259801c60fb60071825b801c60cc200718255801c6095200718257801c605da00718252801c60f4e00718333801c6093a00718240801c60dd200718262801c610ee0071831d801c60c1a00718266801c600e2016380488058e0c820163819f8058e02c6023182f6808c605560231803e808c600f60231825f808c60f5202318328808c60896023181d1808c6046206cb836581cfe0476073f82ae81cfe088a073f815181cfe0e7e087b82cf814f210f307d7043cc0b6c10f303c5043cc21bc10f30403043cc0fb410f3038d043cc17c410f30439043cc21ac10f301f1043cc11ac10f301fb043cc07dc10f301ff043cc10c410f30631043cc21e405b1) (ReplayFast.packedGroup 3 0x4b70019c058c006706510019c112c006706810019c0034006706c10019c1694006701250019c0484006702890019c0d1c006700030019c11fc006704190019c12fc006707a90019c06bc006701b70019c0d4c006703a30019c15fc006704f10019c0ac4006702010019c03dc006700bf0019c125c006704990019c12ec006704330019c17f40067063d0019c0ddc006700e102e04006610d6001980fb8006603f6001984278006603e2001982358006605b6001981c680066078a001982188006603fe001981188006609020019800b80066096600198255800660cce001981f68006607e200198252800660dc6001980be8006602d6001980868006602960019816c8006606ce0019824e80066098a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4ab0019c199c006703ed0019c0fc4006704a50019c1b8c006700950019c0244006700af0019c0b64006703670019c1274006704c50019c122c006704a90019c1204006704a70019c12c40067047b0019c0da4006704830019c12e4006704790019c1f5c006706310019c135c006707af0019c083c006702150019c2074006702b70019c1f6c0067) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x710019c213c006702db0019c0e34006703c50019c10c4006701ff0019c07c40067086f0019c21e4006701b30019c11ac0067063f0019c08c4006704850019c12cc0067) (ReplayFast.packedGroup 0 0x19c21ac006701f70019c07ec0067))))))
def a0 : List (Nat × Nat) := [(11,0x34e95503641a5078838015e09f0400138040011), (12,0x6b10d906941e20e0057827c10007f0378138040011), (17,0xd621b20d285f82f00f1077033416008003f81bc0c205e02e8144082037), (25,0x1a703641a506782bc13e090), (56,0x3641a5057827c120081), (177,0x34e15f834a0c806002e816c09004001d40a000e), (217,0x3641a507082bc13e090), (280,0xafe1b20d283f81e20e006002e816c09f04702000de020), (1084,0x3641a5057827c12006e)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x49d0019c1204006704c50019c1934006707050019c19ac006704390019c17c40067003f0019c033400670033001ac0b5c006b085f001ac216c006b0673001ac199c006b046b001ac07bc006b01ed001ac12bc006b04a9001ac00d400e304db0038c132c00e301730038c05c400e308030038c126400e307710038c089400e307db0038c12dc00e30071004ac0ae4012b0029004ac0264012b05eb004ac13d4012b00b5004ac038c012b0419004ac1124012b000b030a401c6019a0071801f801c6097600718352801c6007200718058801c60bd6007183b1801c6013a00718079801c6083200718224801c600120071800181712006b0631001ac1f5c006b02d9001ac11ec006b0375001ac0064006b0343001ac110c006b0341001ac12cc006b03ed001ac0fc4006b048b001ac12a4006b04af001ac0b6c006b03c5001ac12ac006b07d1001ac199c006b046b001ac0b2c006b02d7001ac217c006b0439001ac0d9c006b07a7001ac1204006b02b5001ac19fc006b04a7001ac12c4006b0369001ac120c006b04b9001ac1324006b038d001ac1984006b00350038c12ec00e306a50038c00e400e300950038c01c4015f032d0057c082c015f02590057c02bc017f0385005fc0314017f00bb005fc191c017f047d005fc1064017f037f005fc0e2c017f0001005fc009c09b900af8066802be05b200af823d802be06ea00af83eb802be07da00af81f8802be091600af8253802be096200af81b4802be090600af825c802be099200af823c802be05b600af81e2802be0bd600af81be802be099e00af8323802be079a00af811b802be046a00af81c1802be0e6e00af82b7802be083e00af83b1802be03d600af815e8156a012b02cb004ac217c012b00cd004ac030c012b0439004ac18c4012b07d7004ac0b64012b047b004ac0dd4012b0019004ac0d0c012b0443004ac0d04012b02b5004ac0fb4012b03f1004ac122c012b04a7004ac12c4012b0369004ac120c012b04b9004ac0b6c012b03c5004ac0d9c012b0323004ac0894012b05fb004ac1264012b07e1004ac11c4012b07f5004ac1f6c012b02c9004ac02c4012b0799004ac17ac012b0763004ac1504012b037d004ac0e0c0a290035816c800d608f6003581ba800d60fae003581f6800d607e200358245800d6094e00358258800d606d200358241800d6097200358264800d60cc200358318800d60032003581a1800d60886003581a0800d6096600358257800d605ae0035821c800d606ce0035816d800d6078a00358255800d60f4e00358240800d6056a0035833f800d60596003581c6800d600520035801a8025606fa0095806280256013200958053802560c8e009581918025608fe0095820c80256070e009582fd8025607160095801b8025609c20095800481f6a006b02b9001ac0b64006b047b001ac0dd4006b07d7001ac0fb4006b03f1001ac122c006b04a7001ac12c4006b0369001ac120c006b04b9001ac1324006b0661001ac18c4006b0019001ac0d0c006b0443001ac0d04006b04b3001ac12bc006b02d7001ac0334006b0079001ac12ac006b04bd001ac1364006b084f001ac17ac006b0385001ac134c006b0647001ac0f34006b037b001ac0dfc006b053d001ac13d4006b05a3001ac0aec006b0143001ac0aac006b005b001ac1334006b0445001ac08ec08950033816d800ce078a0033816c800ce06ce003381f6800ce07e200338318800ce0fae0033823d800ce06ea0033800c800ce068600338221800ce068200338259800ce095600338252800ce093a00338262800ce002e0033815a800ce0e42003383ca800ce0cfe00338427800ce091600338253800ce0962003381b4800ce090600338326800ce0cd600338066800ce071a00338382800ce0be20033821c800ce0f4e00338240800ce0fa200338165800ce10d60033825c800ce09920033823c800ce006600358232800d60ee20035842f800d610b60035842c800d60fb600358112800d608d60035825b800d603de003580f6800d6095e00358254800d6006a009582658025609b600958038802560d4a00958014802560132009582f580256070a0095805a802560c8e0095823e802560832009581bf802560716009580008137200e300cd0038c00e400e300b10038c17ac00e3037d0038c027400e306470038c11fc00e304190038c0e1c00e3038b0038c002409c1003580bb800d60cc20035801a801c6097600718352801c602b20071801c801c60162007182da801c60ec60071809c801c601e2063c801ac05dc006b02b9001ac00a4006b0099001ac04f4006b04f5001ac16d4006b00e1001ac054c0c790033816d800ce078a0033816c800ce06ce003381f6800ce07e2003381a1800ce0886003381a0800ce096600338255800ce094a0033824e800ce098a0033815a800ce0e42003383ca800ce0cfe00338427800ce091600338253800ce09620033823d800ce06d200338241800ce0c9a00338335800ce020e00338382800ce0fa20033825c800ce08f2003383eb800ce10a60033824c800ce08d60033806a800ce0ef60864800bc21ac002f03ed000bc0fc4002f048b000bc129c002f04b1000bc11ec002f0369000bc120c002f04b9000bc0b64002f0375000bc1f5c002f084f000bc0b6c002f03c5000bc0e34002f0631000bc10c4002f01ff000bc07c4002f01f7000bc07ec002f046b000bc21bc002f0879000bc01c4002f01b3000bc18fc002f0231000bc1214002f00170019c1ba4006700190019c0d0c006704990019c110c006700d50019c0d04006704b30019c12ac006704a50019c199c006706730019c02440dc50019826b800660866001983ba80066099604da800bc0b6c002f038d000bc0f14002f0431000bc21ac002f01ff000bc07c4002f01f7000bc07ec002f086f000bc21e4002f0071000bc06cc002f046b000bc18fc002f0231000bc1214002f0481000bc0fb4002f03f1000bc122c002f04a7000bc12c4002f0017000cc00cc00330335000cc00640925) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x9582e1802560b4e0095800180256000200958004802560016050a8038c199c0ce500358427800d607da003581f8800d609160035816d800d6078a0035816c800d606ce00358221800d60c66003581a0800d6096600358255800d60952003583d3800d60fa200358333800d6090200358339800d6007e06d88019c005c006702b50019c1c84006702cb0019c1e540067086b0019c0fb4006703f10019c122c006704a70019c12c40067047b0019c0da4006704830019c12e4006702d90019c0dd4006704790019c1f5c0067084f0019c0b6c006703c50019c0e34006703670019c18c40067067f0019c0064006703430019c110c006703410019c12cc006704ab0019c1294006707a70019c1f440067) (ReplayFast.packedGroup 2 0xbf8066802fe05b600bf81c6802fe0c6200bf823e802fe083200bf81c5802fe013a00bf8000802fe004e00bf82f5802fe09ba00bf81c2802fe06fe06208057c0334015f02d90057c0d9c015f06310057c0a2c015f00b50057c00dc015f00090057c17ac015f04e10057c0df4015f038702894025605b2009581b38025607e2))))
def a1 : List (Nat × Nat) := [(11,0x1b20d282bc13e090), (12,0x1c0c1fc0e403901bc0c804f), (25,0x6c834a0fe05782400de04f), (26,0x3771b1434a0ba05b02400a004f020808003e00e), (56,0x3110694220050020808002200e), (74,0x34a11002a014009a049018008002200e), (87,0x34a12508f81bc0c805e028013c09a03b00f804401c00b), (95,0x2aa069423e06f03201780a004f02480dc05802800f804401c00a)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x64e8016c213c005b03ed0016c0fc4005b048b0016c0b6c005b03c50016c0b64005b03670016c16f4005b05c90016c0084005b00310016c0d04005b04b30016c12ac005b04af0016c12a4005b07a70016c007c005b00270016c07b4005b04810016c1ea4005b002d020c400c6109e003182e4800c60b7a0031816c800c606ce0031816d800c6078a003183b5800c6094200318263800c607e2003181f6800c60f6e00318262800c6093a00318252800c6091a0031800f800c6005200318375800c60d5600318240800c6006203f68032c213c00cb03ed0032c0fc400cb048b0032c129c00cb04b10032c11d400cb03050032c124c00cb048103754018e001e006381658018e002e006383ca8018e10d60063823c8018e0fae0063816d8018e078a006381f68018e00ca006383828018e00ee006380fe8018e03f2006382308018e00c60089841680c4200ef03ed003bc0fc400ef048b003bc129c00ef04b1003bc11ec00ef0369003bc120c00ef07d7003bc0b6c00ef03c5003bc0e3400ef067f003bc1f3400ef043d040b4019605960065800b801960f2a006584358019607da006581f8801960916006582538019609620065823d8019606d2006582418019605b2006581ba801960fae0065816d80196078a006581c6801960c9a0065831b8019608d6006580f9801960cfe006583e680196087a0065840b81c9200c7000f0031c0b2c00c700170031c1e5400c7047b0031c0da400c707d70031c0b6c00c703c50031c0e3400c707050031c018c00cb04b30032c0d0400cb04910032c110c00cb06fb0032c10f400cb0817024b4018e07da0063816d8018e0fae006381c68018e0e0a006382f88018e0872006380078018e05960063800b8018e0f2a006384358018e08f6006381b48018e08f2006384278018e07e2006382458018e094e006382588018e078a0063816c8018e06ce006382558018e095e006383d38018e0fa20063840a8018e0902006380f98018e08c2006382358018e10be006384168018e10ae0063815b8018e0926006383b88018e044a006380388018e064a0063818d8018e00660063820c8018e00ee006380138018e06da006382e38018e06e606aa8019c11ac0067084f0019c0fc4006700370019c0024006705c70019c0dbc0067001f0019c1aac006707a90019c0dc4006702990019c022409dd000f81658003e002e000f83ca8003e10d6000f81538003e08f6000f81b48003e08f2000f83eb8003e109e000f81f68003e07e2000f82458003e094e000f816d8003e078a000f81c68003e0c62000f815a8003e0e42000f80198003e05aa000f80fe8003e03f2000f80f98003e08d6000f831b8003e0e0a000f821c8003e0be2000f82308003e10ae000f842f8003e0ee2000f81128003e056e000f80078018e0c6a0063807f8018e0202006380648018e018e006381a08018e0a1a0063821a8018e0966006383ed8018e096e006382558018e0952006383e88018e0cce006383398018e007e006380318019600ee0065814580196006e006580048019609c6006581c38019600ca009d82f1802760dde009d81bf8027606ee0702803bc0b6c00ef03c5003bc0b6400ef0367003bc0fb400ef03f1003bc129400ef049d003bc131400ef07d1003bc11ac00ef0667003bc19cc00ef003f003bc1e9c00ef0481003bc213c00ef038d003bc11f400ef0419003bc0e2c00ef0001003bc009c00ef05c7003bc137c00ef002f003bc014400ef0449003bc194400ef007d030c4003e002e000f84358003e0066000f80f98003e08d6000f831b8003e03f2000f80fe8003e056a000f83908003e0f2a000f823d8003e06d2000f84278003e07da000f81f88003e0916000f8007801de004200778254801de08aa00778259801de0902007783d180d020043084f0010c1724004305bd0010c0b64004303670010c0fc4004306090010c00e4004300370010c00bc0043050b0010c008408b100738427801ce07da0073816d801ce078a0073816c801ce06ce007383e9801ce090e0073836c80b7a001f03ed0007c0fc4001f048b0007c129c001f04b10007c11ec001f03690007c120c001f00170007c1e54001f02b50007c1c84001f086b0007c00cc001f01fd0007c07e4001f01f30007c11ac001f06370007c1c14001f02db0007c1f5c001f038d0007c17c4001f02cb0007c11e4001f04610007c217c001f02b70007c00d4001f03430007c10cc001f08570007c0894001f03c50007c10e4001f07710007c0b64001f03750007c0d9c001f076b0007c1284001f04c70007c1f4c001f06310007c135c001f00cd0007c01cc001f07d10007c1214001f04870007c0b7c001f02dd0007c0b8c001f02e10007c12ac001f049b0007c12cc001f04c50007c0d04001f00770007c11f4001f04190007c0274001f05eb0007c0acc001f03850007c02c4001f077d0007c1354001f075f0007c1aac001f04d10007c072c001f07330007c0dec001f05990007c2034001f02410007c1034001f00e30007c18a4001f049f0007c18b4001f03f70007c0a64001f002f0007c03ec001f000f0276401de05b6007781e2801de05b2007781b3801de093600778262801de019a00778219801de0e0a007781f6801de0fae007781c6801de0be200778165801de08f200778230801de10be0077815b801de10d6007780f9801de08d6007780fe801de08f6007781ba801de06d2007783b5801de094200778263801de0c620077826b801de068a0077805a801de08fe007782f5801de0562007781be801de013200778268801de092a00778355801de0376007783ee801de101e0077811a801de046e007781fb801de0c4e00778251801de0c460077814a801de003e00778075801de000e04e68039c00fc00e702d90039c0dd400e703690039c0b6c00e703c50039c0d9c00e703f10039c01c400e704ab0039c123400e704b50039c123c00e700950039c1dcc00e70073003bc01dc015f04c50057c1614015f049b0057c1204015f00bf0057c02bc0959) (ReplayFast.packedGroup 3 0x1d80168007603ea001d80f780076013a001d81a0800760966001d8255800760952001d83d380076006e001d8017800760902001d820c80076003a07a8804ec213c013b02d9004ec0d9c013b02db004ec0f14013b076b004ec1284013b04c7004ec0fc4013b03ed004ec1edc013b0801004ec1314013b04ad004ec12940939008980078022605960089800b8022610d60089816c8022608f6008981ba802260fae008981b38022605b6008981e2802260ed60089825080226098e008981c68022607e2008981f6802260c9a0089831b80226093a0089823580226094a008980f980226095600898259802260682008982488022608860089821e8022606860089839680226102e0089824b802260caa))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x84f0031c0b6c00c703c50031c0e3400c703410031c124c00c704b30031c10f400c708170031c12ac00c707c30031c20ac00c708210031c1b4400c706b50328400760112001d800b800760f2a001d84358007608f6001d81b480076109e001d81f68007607e2001d82458007605b6001d81e28007605b2001d81b38007600c6001d82de800760b92) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x6310031c0b6400c7047b0031c0dd400c707d70031c0fb400c703f10031c122c00c704a70031c12c400c703690031c120c00c704b90031c132400c704bd0031c136400c7) (ReplayFast.packedGroup 0 0x31c21ac00c701ef0031c11ac00c701fd0031c1c1400c7))))))
def a2 : List (Nat × Nat) := [(7,0x3641a505782400de04f), (14,0x6c834a11e05782400de00e), (16,0x1a508f02d80bc05401d808003e00e), (22,0x34a11e05f82d815e05e02a008003e00e), (24,0x6b10d2847816c05e02a008003e00e), (25,0x358988834a11e08883000be05402680ec06e02000f804401c00b), (49,0x6b00d906942800ee05b82bc09c020), (50,0x34a11e06702d80bc054027008003e00e), (57,0x34a11e05d02d812005e010007c02000e), (59,0xd906941fc0f107702bc0be01f), (68,0x3641a505782400de021), (78,0x6b10d2847817405e02a008003e00e)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7050004c0adc0013085f0004c1194001302e70004c0ab4001307cf0004c0b6c0013038d0004c1a640013047b0004c0b64001305f30004c10e4001302bb0004c02ac001302e10004c0014001302d30004c107c0013023f0004c095c0013060b0004c0f1c001307b903704001605b6000581e2800160fa200058255800160966000581a0800160886000581a1800160866000581f6800160fae0005823c800160e0a000582328001605ce000582428001608d60005816b8001608f6000581b480016109e0005816c8001606ce000583b5800160942000582638001605d60005831e8001604f2000581268001604e20005803f8001601d20005806f800160aae000582ee8001608de0005824a800160eaa05828000c00740003003f0000c041c000303ed0000c0b6c000307d70000c0e34000300890000c1c14000305f10000c0b2c000300170000c21ac000303f10000c122c000304a70000c12c40003047b0000c0da4000304830000c12e4000304790000c0b64000303670000c0f140003076b0000c1284000304c70000c00140003057d0000c0004001308170004c03cc001301050004c0484001304ab0004c07b4001304b30004c11ac001303410004c1f0c001304430004c0d0c001304970004c10cc001308550004c16b4001304850004c1abc001307ff0004c18f4001300e901fb40006053e0001805f80006003a000180428000600f20001801f800060186000181f68000605b6000183eb80006071a00018044800060e0a000182f880006001e0001816580006002e000183ca8000610d60001816c8000608f6000181ba8000606d20001823c80006109e000181f880006091600018253800060962000183188000609ae000181e28000606ce0001823a80006092200018182800060926000181728000609020001825980006088600018255800060686000182528000600e2000183398000608660001824e8000608d6000183f380006098a000180f6800060ef60001843080006066a000181888000610be0001811280006043e0001818d80006064a000180048000608fa0001820c80006071600018013800060c2a000180008003609ba000d81468003600da000d80058003606fa000d8050800360ca2000d817f800360892000d82618003609a2000d83558003600b6000d814a8003603d2000d81e68003602b2000d801c800360b46000d8273800360b06000d826a800360272000d8054800360592000d81c380036070a000d831e800360b96000d80b48173a001306730004c0b6c0013038d0004c0b64001303450004c0024001b047f0006c1714001b01b70006c017408950005805f80016003a0005804280016007e000581f68001605b6000583eb80016071a00058044800160e0a000582f880016001e0005816580016002e000583ca8001610d60005823d8001606d20005823c80016109e000581f880016091600058253800160962000581e28001605b2000581b3800160546000580e68001602420005823a8001609220005818880016060a000582498001605ca0005824080016096600058221800160956000581a18001600e20005833980016086600058235800160fce000583bd8001610c20005819a8001610be0005811280016043e0005818d80016064a000580028003600d6000d8006805ae0c2a016b820c805ae006e016b82e5805ae02ea016b80a9805ae02b2016b831e805ae0d56016b80708057a000b04910002c12cc000b04ab0002c11d4000b04810002c0b6c000b038d0002c1944000b02ff0002c001402d701c700b5c171402d70009023e4057e05b2015f823d8057e06ea015f83eb8057e0c62015f826b8057e05b6015f81c68057e0572015f80148057e09ea015f81be8057e0142015f82688057e08fe015f820c8057e079a015f81c58057e006e015f80048057e09aa015f81c2813820297044300a5c0d0c0297043300a5c0da40297014300a5c18f40297016700a5c172c0297002f00a5c00e40297044900a5c038c0d550121805f80486003a0121801f80486020e012181f68048605b6012183eb80486071a01218044804860e0a012182f88048608720121816580486002e012184358048608f60121823c80486078a0121831880486102e01218079804860b16012183bd8048610be012183c180486042a0121808280486095601218259804860206012181a080486100a04428082c0b6c020b03c50082c1f44020b082b03394040e0966010382478040e0682010382218040e092e010382d68040e0b660103806e81f8a01e704790079c1f5c01e702db0079c0f1401e703ed0079c1184105900bf800e802fe012600bf801f802fe020e00bf81f6802fe05b600bf83eb802fe071a00bf8044802fe0e0a00bf82f8802fe087200bf8007802fe059600bf800b802fe0f2a00bf8435802fe08f600bf81b4802fe08f200bf816c802fe06ce00bf81e2802fe0ed600bf8250802fe098e00bf8318802fe03fa00bf80fa802fe03de00bf8235802fe00c600bf8221802fe068600bf8219802fe102600bf8428802fe087a00bf840b802fe08c600bf824b802fe015e00bf8255802fe017e00f38242803ce01aa00f383ff803ce0b5a00f38357803ce07ee00f38074818f201ab038d006ac0f1401ab043d006ac1c1401ab0817006ac0adc01ab00d50079c1ff401e7061f0079c072401e701d30079c104404ad00d5815b803560d9e00d5815180356071a00d581e280356087a00d5838280356018a00d5823980356091e00d58055803560b5e00d5815e80356018e00d5806480356049600d582b6803560a3600d581cd815d2019305870064c15cc019301d1028d4031e040e00c781f281e5a018b038d0062c0f14018b043d0062c1e14018b061f0062c0724082100bf816d802fe071a00bf81e2802fe087a00bf81f6802fe0fae00bf8382802fe0be200bf821c802fe10aa00bf815b802fe01b200bf806d802fe096a00bf8247802fe0f0a00bf830f802fe039204108057c0b6c015f03c50057c208c0fa1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x23840e8008e047a044a8006c1f5c001b086b0006c0224001b07050006c0fb4001b02db0006c0e34001b05f10006c0b2c001b02b70006c217c001b08250006c11ac001b04790006c1184001b02d70006c05dc001b003f0006c0524001b06310006c110c001b00af0006c0d0c001b04ab0006c10cc001b04b50006c136c001b0023026540026055a000983e78002608d6000981f6800260fae0009823c800260e0a0009816580026056e0009842f8002608ca000982308002605ae000980bb800260126000980838002602920009816d80026078a000983e88002605da000981738002609560009825980026068200098004800360b5e000d806080036004602e28004c0fb4001307d70004c11e40013) (ReplayFast.packedGroup 2 0xd81f6800360112000d83828003608f2000d83eb8003605b6000d81c6800360be2000d816580036056e000d842f8003608c2000d843580036104a000d816b80036007e000d8083800360872000d81f8800360916000d825380036078a000d806c8003601b6000d82d780036001a002381a08008e0966002383ed8008e096e002382558008e0f0a))))
def a3 : List (Nat × Nat) := [(0,0x1b20d282bc12008e03781780a000e), (2,0xd9069428010106002ec1640b0055027812007c02c80dc040010), (4,0x3641a508f833c1800bb05b02c01540a704f024011c06f02f0144040010), (6,0x3641a508f833c15e09004701bc0c205e02c014406e011), (87,0x358988834a11006782bc120020), (95,0xd9069416e0af04801bc0bc00e), (98,0xf107703901a00cf06683241740b005782ac14a070), (99,0xee075837c1a00cf066831015608e), (100,0x7603701a00cd06202e81560a5), (106,0x65f0b003b81c80cf05d02c015e0ab052824010007003081780a2020), (121,0x3641a507f83c419e0af), (129,0x65f0b003801980c804001780a0020), (130,0x6220d2844019e0af048014004000e), (165,0x6b12d304e81ea08103d01d40b204901f00ec05401f), (175,0xe065540d9069423e07603781780b00570268124076037015007c02200e)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3410004c110c001308050004c0fc40013048b0004c129c001304b10004c0da4001304830004c1f340013038d0004c17c4001304390004c041c001300090006c1dec001b085f0006c1e0c001b02b70006c085402050009804980026020e0009800b800260f2a0009800080026001e000982558002605b600098147800260fae00098165800260112000983828002607da000981e28002605b2000981b3800260fa60009833e80026102e000981f8800260916000982538002609620009823d8002606d2000982418002601e6000983e680026071a000982f880026087200098435800260972000984278002608d6000983e18002600460009800e80026056e0009802d800260cc6000982c580026091a000980ec800260012000d806c8003601b6000d80068006e003600a9825a802a6091e00a982f2802a60f0a00a9811e802a6028e00a9803d802a6047202f8802dc07d400b700d5023140076020e001d83ca80076001e001d8255800760966001d81a0800760886001d81a1800760866001d823d8007606d2001d823c8007605b2001d81b38007605b6001d81e2800760ed6001d825080076098e001d82d6800760dea001d800e8016e090a005b83578016e0ffe005b831e8016e01d203f6800ec041c003b05ad000ec11ac003b0093000ec110c003b0343000ec10cc003b047b000ec0da4003b0479000ec213c003b02d9000ec0d9c003b02db000ec0f14003b076b000ec1284003b04c7000ec1074003b0773000ec1204003b05e5000ec1abc003b0147031e4003e05b6000f81e28003e05b2000f81b38003e07e2000f83d38003e0fa2000f824081072000303ed0000c0b6c000307d70000c0e34000300890000c1c14000305f10000c003c000302cb0000c005c000307950000c21ac000304790000c00740003003f0000c000400b70077002dc07cc00b70461002dc03cc00b7046b002dc217c00b70491002dc0b9400b702b7002dc12cc00b704ab003840006003a000180428000600f20001801f8000607da0001816d800060fae000181c680006011200018382800060be2000180078000605960001800b800060f2a000184358000605b20001823d8000606ea000181b48000608f2000184278000607e20001824580006094e00018258800060c620001826b80006078a000181b380006017e000180008016e087a005b80ed8016e0922005b81828016e0926005b81728016e0966005b82218016e0956005b81a18016e094a005b824e8016e098a005b80548016e10be005b815b8016e00e2005b83398016e08d6005b83f38016e03da005b819a8016e10c2005b81888016e044a005b810f8016e0636005b81928016e0182005b80b98016e02e2005b80618016e079a005b82688016e06fe005b81be8016e06ee005b80568016e05a6005b80b38016e02ca005b80908016e092a005b80148016e09ea005b82d18016e0296005b802d8051600ce06508090c0c44024303ed0090c0fc40243048b0090c129c024304b10090c124c024300850090c213c024302d90090c1d7c024307390090c00e4024307630090c172c024302b30090c019c024305990090c090c05fd00ad81e6802b610be00ad8112802b6063600ad81f6802b605b600ad81c6802b6084600ad815b802b6078a00ad816c802b606ce00ad81f8802b6092200ad8259802b6095600ad8252802b6093a00ad8262802b6091600ad8253802b6096200ad8249802b6088600ad81a1802b6086600ad803c802b6015a0121821c8048608f6012181b48048608f2012183eb80486109e01218199804860c7a01218320804860482012180a28048602860121812c804860b46012182df804860af60121814980486003e012180148048605120121820780486097e0121824a80486045a055e8061c0cd4018703ed0061c0fc40187048b0061c129c018704b10061c124c018703110061c0304018701710061c05cc018702db0061c0f14018702d90061c0d9c018704910061c12cc018704ab0061c12940187049d0061c1314018704430061c0d0c018704750061c1204018700850061c11ec018703750061c0da4018704790061c1f5c0187084f0061c18c4018704d70061c1354018703870061c0e140187014b0061c057c018704950061c1aac018707370061c00e4018707630061c172c018702bd0061c0594018702af0061c01ac018703330061c0bfc0187024902ad40306088600c181a180306086600c180bb8030605b200c1823d8030606ea00c181b48030608f200c183eb80306109e00c183188030609ae00c180608030e0c7a00c380a98030e0b6a00c381bd8030e027a00c382688030e092a00c383558030e079a00c3801c8030e01e200c383b18030e070a04d48060c110c018303430060c05dc018302d90060c11ec018303750060c0da4018307d70060c213c018306310060c135c018301390060c16d4018303830060c0564018304d50060c1d7c018306ab0060c0f34018300290060c0384018304d10060c0df409e900a9816d802a6071a00a981e2802a6000200a9821e802a6011200a98382802a6001e00a9800b802a60f2a00a98435802a60fae00a9816b802a6104a00a98428811aa000300bf0000c0074000300930000c00fc000303ed0000c0b6c000307d70000c0e34000300890000c1c14000305f10000c10e4000302cb0000c005c0003086b0000c11e4000303c50000c0004015302b70054c217c015302d70054c2094015304610054c11940153046b0054c162c015306630054c214c015301cd0054c0024015300230054c0364015300db0054c02a4018303410060c02bc018304ab0060c12d40183048f0060c1e140183024f0060c08e4018304110060c1534018302070060c09bc0b3100a98382802a6087200a981f6802a607e200a98245802a6094e00a9816d802a6078a00a981c6802a6096600a983ed802a6096e00a98255802a60f0a00a9840e802a6047a044a8011c0cec004704970011c110c004703410011c12cc004704ab0011c20ac1041) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x1b82598006e0682001b82218006e100a001b824b8006e0686001b82198006e09b6001b82658006e07da001b81f88006e0916001b82538006e0962001b81b48006e0906001b83e68006e05b6001b83eb8006e071a001b82f88006e0872001b81658006e10d6001b816c8006e06ea001b84278006e09ae001b81e28006e03de001b80f68006e0ef6001b82468006e095a001b842f8006e0f06001b815b8006e042a001b825a8006e0206001b82478006e0306001b800d800760c7a001d809c8007601ca001d82da800760706001d80ac8007609aa001d83af800760d56001d81e6800760052001d82688007606fa04f2800dc060c00370443000dc0d0c003702d9000dc11ec00370375000dc0da4003707d7000dc213c00370631000dc135c00370153000dc03d4003705b5000dc0dec0037013d000dc134400370495000dc1aac003703cd000dc00e4003704d5000dc0e140ec9000d8221800360686000d8219800360596000d816c8003608f6000d81ba8003606d2000d823c800360fae000d8427800360c62000d826b800360c52000d831e800360272000d82da8003605a2000d81c18003602b2000d826a800360ebe000d83a780036048205988004c18c40013047b0004c11e4001302db0004c00040013028f0004c1f5c001302cb0004c0224001307050004c005c001307950004c0fb4001303c50004c0b64001303670004c1f4c0013067d0004c205c001300f30004c003c001304ab0004c12cc0013) (ReplayFast.packedGroup 0 0x1b83188006e08f6001b823c8006e0e0a001b80798006e0956))))
def a4 : List (Nat × Nat) := [(0,0x3641a505782400de00e), (4,0x3641a508f82bc12006f), (6,0xd621b20d285f81e20cf05502000fe07c0378178076037), (7,0x6220d2824003e00f), (13,0xc461b20d2838019e0c105781bc04001f), (17,0x34a14007f038019e0c005782000c0020), (45,0xcbe160077039019e0bf05b82c015e0a5048023810007003081780a2020)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x443004bc0d0c012f0433004bc03cc012f038d004bc17c4012f0439004bc21ac012f047b004bc11e4012f02ad004bc07d4012f01cd004bc1f1c012f05f3004bc198c012f00970060c18a4018300c10061c0fcc018701bb0061c0f540187059f0061c0fbc0187056f0061c0924018701e70061c160c018702590061c0e640187027102ab4030607da00c1816d80306071a00c182f880306078a00c1813780306048200c182cc803060e9e00c1836f803060ade00c180f3803060cca00c183aa8155a012f029f004bc11ec012f0479004bc0b64012f03ed004bc0b6c012f086b004bc07d4012f05f3004bc0734012f0631004bc0a3c012f07d7004bc0b2c012f0705004bc205c012f00f3004bc12cc012f0341004bc110c012f0805004bc0d0c012f0433004bc136c012f04cb004bc0fc4012f048b004bc129c012f04b1004bc0da4012f0483004bc1f34012f0375004bc213c012f04d7004bc0f14012f02d3004bc02ac012f03f3004bc1344012f037b004bc0354012f05b5004bc20ec012f00c3004bc025c018100d5822180356068600d583188035609ae00d5816c8035608f600d581ba803560fae00d582688035605b600d581e28035607e600d581698035608d600d58147803560e0a00d5840b80356092e00d582198035606d200d584278035602f200d5806080356107a064a8060c0ab40183046b0060c1c140183084f0060c0fc4018303ed0060c1d7c018306ab0060c1cf40183074f0060c00a4018305990060c16ec018305a30060c090c018302970060c0d4c0183007d0060c155c018307cb0060c0a640b1900ab8435802ae039a00ab8318802ae08f600ab823c802ae05b600ab83eb802ae0e0a00ab840b802ae01e600ab8259802ae068200ab8221802ae100a00ab824b802ae07da00ab81f8802ae091600ab8253802ae096200ab81b4802ae090600ab83e6802ae071a00ab82f8802ae087200ab81e2802ae037600ab81ea802ae0b3e00ab81ee802ae07de00ab82b7802ae015600c183af803060ea600c183a3803060b3600c1820980306034a00c1815b80306042a01028055c1c140157064b0055c03bc015702b70055c16bc015702570055c02ac018307bb0247402fe002e00bf83ca802fe011200bf81f6802fe05b600bf81e2802fe05b200bf81b3802fe0fa600bf8000802fe0cfa00bf8147802fe0fae00bf8165802fe0e0a00bf840b802fe001e00bf800d802fe001200bf8318802fe08f600bf823c802fe01e600bf8255802fe096600bf81a0802fe088600bf8402802fe092e00bf81a1802fe086600bf826d802fe099600bf81f8802fe091600bf8253802fe096200bf81b4802fe090600bf83e6802fe071a00bf82f8802fe10d600bf81ba802fe109e00bf826b802fe021200bf8086802fe02da00bf80c1802fe017e00c181568030603ea00c180e6803060f8e00c182f9803060cc600c1814f80306018200d5816980356018600d582da8035606f600d5809e8035609a200d5824a803560d5600d581e68035601de00d5826a803560e6a00d581c080356070a00d58356803560eca00d5815780356052e05568061c0b4c018702ad0061c11ac018704430061c0d0c018707050061c0b2c018702d90061c11ec018703750061c0da4018707d70061c213c018706310061c135c018703f10061c0fb4018702d10061c0e0c018701610061c0544018704d50061c17740187075f0061c1aac0187074f0061c01f4018700290061c1664018705bb0061c090c018702970061c0d4c018705570061c1f2c0187029902c64030608d600c1822180306068600c18219803060f2a00c1816c8030608f600c181ba8030606d200c1823c803060fae00c18427803060c6200c1826b803060ed600c18314803060c7a00c1803f80306027200c182ee803060bca00c182d1803060b6a00c181578030600d600c1800f80306005200c1816880306070600c182ab803060da600c1824a8030609aa00c183aa803060cca049e805fc060c017f0795005fc0b6c017f028f005fc1f5c017f02cb005fc1c14017f0817005fc006c017f046b005fc18c4017f047b005fc11e4017f00f3005fc12ac017f04b3005fc0d04017f0443005fc2014017f0497005fc0d0c017f0433005fc136c017f04cb005fc0fb4017f03f1005fc122c017f04a7005fc12c4017f0369005fc120c017f07cd005fc0e34017f05f1005fc10e4017f086b005fc0b64017f0375005fc213c017f04d7005fc0f14017f069f005fc1144017f04ad005fc06f4017f0463005fc0a8c017f00ad005fc12d4017f07a5005fc083c017f0783005fc0314017f0473005fc031c017f03f3005fc1354017f0383005fc0e04017f05b5005fc0b34017f00bf0060c18a4018302470060c09dc019100bf8154802fe02da00bf8085802fe08f600bf81b4802fe08f200bf83eb802fe109e00bf816c802fe06ce00bf81f8802fe07da00bf8169802fe011600bf820f802fe0d5a00bf82ec802fe0bd200bf811f802fe04d200bf83af802fe01f200bf82b0802fe0ace00bf82c7802fe0a0e00bf8101802fe052a05268056c060c015b016d0056c0434015b046b0056c18c4015b04430056c0d0c015b04330056c136c015b04cb0056c0b64015b047b0056c0dd4015b084f0056c02a4015b001d0056c022c015b01530056c03d4015b05dd0056c177c015b05d90056c16d4015b00610056c01bc015b03810056c0dec0c4100a980c1802a6109e00a9816c802a606ce00a98318802a60eae00a980ac802a6007200a98076802a60b6a00a982dd802a60eca00a981bd802a6069200a981ab802a6070a03fa800ec110c003b0343000ec10cc003b0629000ec1904003b0479000ec11ec003b063d000ec060c003b014d000ec18c4003b04db000ec132c003b02d9000ec0dd4003b0369000ec1f5c003b084f000ec135c003b075f000ec1aac003b0137000ec037c003b05b5000ec0e0c003b04d5000ec0f34003b04d1000ec14dc003b037d000ec0ddc003b04f3000ec179c003b0293000ec0aac0b1d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x7050000c10e4000305f10000c00040013028f0004c19f4001308170004c03cc001307cd0004c003c001304ab0004c12cc001303410004c110c001303430004c10cc001304970004c20140013001b0004c02fc001300090060c1144018304630060c016c018305ad0060c16cc018300970060c18f4018306af0060c12040183041d02424025e0966009781a08025e08860097824b8025e01ca0097806f8025e091e009783f18025e042a00c48004c02fc001300170004c1e54001300890004c0fb4001302db0004c0f14001302d90004c0d9c001307d30004c00040013067d0004c0a3c001307d70004c0b2c001307050004c205c0013000f0004c006c00130009004bc12ac012f04b3004bc0d04012f) (ReplayFast.packedGroup 2 0xc005c000307950000c21ac000303ed0000c0fc40003048b0000c129c000304b10000c11ec000303690000c120c000304790000c1f5c000302d90000c0d9c000302db0000c0f140003076b0000c1284000304c70000c1f4c0003038d0000c18c4000302cb0000c02240003))))
def a5 : List (Nat × Nat) := [(0,0x1b20d282bc12006f), (14,0xd621b20d285841fc0b7059029810007c03781840bc05a), (75,0x197c1e20ee072038019e0ba05802bc1560a503c81c00ba059), (84,0x6942c211e04001fc0de06403081780b604d01d808003e00f), (85,0xcbe1b20d285801dc0e706782ec15e0a704701f404001f), (86,0x1ac43641a50b084781fc0c005b82c814c08003781840bc04d01d808003e00f), (106,0x1ac43641a50bf858023c0ee073033c1800bb05902a810007f03e81d80bc037013008003e00f)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x433006ac119401ab04db006ac217c01ab04cb006ac0adc01ab05b9006ac16dc01ab085d006ac20dc01ab015301884030e015600c380668030e0fae00c3816d8030e078a00c383828030e080600c381f68030e071a00c382f88030e000200c3800b8030e0f2a00c3823c8030e07e200c382458030e094e00c382588030e068200c382498030e096600c382558030e0fa200c3805f8030e10ae00c382358030e0ef600c3842d8219a017f07d7005fc0b6c017f03c5005fc100c017f03ed005fc0e34017f05f1005fc10e4017f047b005fc0da4017f0479005fc0fc4017f048b005fc129c017f0465005fc217c017f085b005fc1dc4017f0225005fc1744017f05d5005fc10b4017f07db005fc12dc017f00b3005fc026c017f0099041f402ae0fae00ab816d802ae078a00ab8382802ae080600ab81f6802ae071a00ab82f8802ae087200ab800b802ae0f2a00ab8435802ae08f600ab81b4802ae08f200ab81f8802ae091600ab8253802ae096200ab8016802ae03ea00ab80f7802ae013a00ab8235802ae068200ab8249802ae10b200ab8429802ae08ca07708044c0024011307d70044c0b6c011303c50044c1c14011304030044c005c011307950044c0fb4011303f10044c122c011304a70044c12c40113047b0044c0da4011304830044c0e340113043d0044c205c011300f30044c1f34011300890055c0304015700ab005fc02fc018703410061c041c013900c1816d80306071a00c181e280306087a00c183eb803060e0a00c1820180306102e00c1800b803060f2a00c181f68030607e200c1824580306094e00c182588030608f600c181b480306090600c18079803060f9a00c182f88030610d600c1825c8030608f200c183188030605ae00c18402803060f8600c1842f80306088600c1823580306056e00c181a08030603de00c1825980306005a00c1825580306007e0104805fc0224017f02db005fc0e34017f03c5005fc10f4017f07d7005fc1c14017f0403005fc205c017f0017005fc1e54017f03ed005fc0fc4017f048b005fc129c017f04b1005fc11ec017f0369005fc120c017f00f3005fc1f34017f0009005fc0004017f00ab005fc0d04017f0443005fc0274017f0497005fc05dc003500ab8044802ae05b600ab81c6802ae078a00ab821e802ae0fae00ab8382802ae080600ab840b802ae002e00ab83ca802ae07da00ab81f8802ae091600ab8253802ae096200ab823d802ae06d200ab8241802ae01e600ab83e6802ae001200ab8000802ae10d600ab823c802ae096600ab8255802ae095200ab83e8802ae105600ab8055802fe03de00bf83bd802fe005a00bf840d802fe007e01048055c0b6c015703c50055c0b64015703670055c0fb4015703f10055c12940157049d0055c13140157084f0055c18c4015706790055c1ec4015704cb0055c024c015704db0055c19ac0157043301a14022605b6008981c680226078a0089821e802260fae008983828022608060089840b80226002e008983ca8022607da008981f8802260916008982538022609620089823d8022606d2008982418022601e6008983e6802260012008980008022610d60089825c80226109e0089816c8022606ce008981568022603ea008980f680226005a0089823580226020e008980498022602ee008983e18022600460089800d80226068200898259802260956008983e280226094a0089841580226093a0089826281b9a0037084f000dc18c400370443000dc0d0c00370433000dc136c003704cb000dc21040d61000983eb8002605b6000981e2800260e0a000982018002600020009800b800260f2a000981f68002607e20009824580026094e000982588002608f6000981b48002609060009823c80026109e0009816c8002606ce000983e9800260c6200098147800260cfa0009800780026102e00098079800260956000983e6800260966000981a0800260886000981a180026100a000982198002609b600098265800260012001b81568006e0f8e001b800d802260306008982dc802260d420089809e81aaa0037028f000dc1f5c003702db000dc0f1400370705000dc100c003703ed000dc0e34003705f1000dc21ac00370009000dc07340037057d000dc0a7c0037047b000dc11e4003702d9000dc07d4003705f3000dc005c00370795000dc0d9c003707d3000dc19f4003702ad000dc1f1c003701ed000dc03cc00370631000dc003c003704ab000dc12cc00370341000dc110c00370343000dc10cc003704db000dc132c00370817000dc2014003703f1000dc122c003704a7000dc12c400370369000dc120c003707cd000dc000400370375000dc213c003704d7000dc02ac003704d1000dc04ec003705b9000dc05dc01a90009838280026002e000983ca8002607da0009816d80026078a0009816c8002606ce000983e9800260cfa00098079800260c62000980078002609560009825980026068200098221800260686000982198002609b6000982658002608f60009823c80026051e000983eb8002608060009840b80026100a000981f880026091600098253800260962000981b4800260906000983e680026071a000982f8800260872000980008002610d60009842780026095a000980a9800260b6e000980c1800260012001b82c58006e0ef6001b842f8006e0f06001b815b8006e042a01028004c00040013084f0004c1c14001300170004c1e54001303ed0004c0b6c001303c50004c0b64001303670004c1f4c0013067d0004c03cc001306310004c003c001304ab0004c12cc001303410004c110c001303430004c10cc001304db0004c132c0013047b0004c11e40013028f0004c1f5c001304030004c205c001308050004c0fc40013048b0004c129c001304b10004c0da4001304830004c1f34001301530004c16dc001301830004c125c0013038d0004c17c4001304390004c21ac0013076b0004c1284001304c70004c07bc0013005b0004c11ac001306790004c1bd4001306af0004c1dcc0909) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x358427800d60c620035826b800d60186003580fe800d603f2003580f9800d608c200358016800d608d60035842f800d6012600358066800d610ae00358428800d6056e0035810f800d6044a00358438800d6085a003582ea800d6006a0061834280186068600618045801860bba00618030803560dfe00d5820280356047600d5812c803560aca00d581e68035609a200d5804d80356014a00d5825b803560d5603408061c0224018700090061c1f5c018702db0061c0f14018707050061c100c018703ed0061c0e34018705f10061c0004018700170061c1e540187086b0061c11e40187084f0061c18c4018700ab0061c041c018701770061c030c01ab0443006ac006c01ab0343006ac125c01ab) (ReplayFast.packedGroup 2 0xd6011200358004800d60fae0035816d800d6078a00358382800d60806003581f6800d6071a003582f8800d608720035823c800d605a60035820f800d600020035800b800d60f2a00358435800d607e200358245800d6094e00358258800d608f6003581b4800d609060035816c800d606ea))))
def a6 : List (Nat × Nat) := [(4,0x6c834a0af04801f404000f), (13,0x35886942fc16007f039010007d03701840bc020), (26,0xd9069415e09004001f40bc020), (68,0x6c834a0cf05782400fa020), (85,0x3641a508f03f819c0af048017804000e), (95,0x34e06c834a14e078838415e06e02f013c02200e), (96,0xd9069419e0af048020404000e)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3430005c10cc001700090005c0bac001706410005c0ba4001702d90005c0d9c001704850005c126c001704c50005c0b04001700010005c0dd40017084f0005c0e34001702b50005c10f40017040b0005c205c0017042b0005c1814001706750005c1ddc001702130005c1a0c0017048f0005c1ca4001707b50005c045c001702a10005c06140017045f03294002600020009800b800260f2a000984358002605b20009823d8002606ea000981b48002608f2000983eb80026109e000981f68002605b6000981e28002606ce000983e9800260c620009826b80026071a000981f88002605a60009820f800260012000b814e8002e0c9a000b831b8002e093a000b82358002e094a000b80f98002e089e000b80f68002e0956000b82568002e0966000b81a08002e0886000b81a18002e0866000b826d8002e0996000b83618002e02a6000b80178002e092e000b81428002e00160033815a800ce087a00338205800ce102e00338215800ce0c0a0033833a800ce0eee00338109800ce041a00338341800ce091e0033825a800ce0e2e00338394800ce0f1200338150800ce080a003380f2800ce030a003380bd800ce0ca6003382a9800ce10da00338096800ce00d600338033800ce0bee003382c8800ce078600338089800ce0b9600338243800ce0aba00338268800ce006e00338115800ce079a0033823e800ce0e8e0033828e81d72005f02d90017c0d9c005f02db0017c0f14005f076b0017c1284005f04c70017c19540c9d000b81f68002e07e2000b800b8002e0012000b83268002e093a000b82528002e0956000b82598002e0922000b83ca8002e05b6000b81e28002e05b2000b81b38002e0fa6000b833e8002e0682000b823d8002e06d2000b84358002e0c6e000b82358002e03e6000b83188002e0886000b81a18002e0866000b826d8002e0996000b83618002e03da000b82568002e03de000b82468002e08f2000b83eb8002e05a6000b820f8002e0002000b81ba8002e109e000b826b8002e071a000b81428002e0016002f833a800be0d06002f83c4800be030a002f80c0800be0e3e002f8436800be0fee002f83498121a001703ed0005c11e4001707d70005c0b4c0017041f0005c005c001700090005c18dc0017046b0005c0a14001703f10005c19340017049d0005c1294001704ab0005c12cc001704910005c1e54001702db0005c0f14001702d90005c0d9c001707d30005c19f40017086b0005c07b4001704ad0005c07cc001706310005c0d04001704430005c0d0c001704330005c136c001704cb0005c054c0017047b0005c0da4001706c30005c07bc0017048d0005c113c001700010005c213c0017038d0005c10e4001704030005c1e04001707710005c0894001704b50005c1bf4001701810005c21cc001705cd0005c05940017013d0005c1aac001704950005c00e4001700b103b440026002e000983ca8002610d60009823d8002606d20009823c800260fae000984278002607da000981f88002609160009816d80026078a000981c68002605b2000981b3800260e0a0009821c800260be200098201800260012000b80448002e006a000b803b8002e03fa000b80fc8002e03e6000b82308002e08d6000b842f8002e10ae000b815b8002e0ee2000b81128002e0066000b81a08002e0966000b83ed8002e0956000b82578002e0952000b83d38002e0fa2000b80388002e0fce000b80458002e02c6000b80488002e0bda000b80b28002e00fa000b83d48002e0532000b8005800be005e04ee8019c11ac0067084f0019c0b6c006703c50019c0b64006703670019c0fc4006706350019c11d4006704910019c0b94006703110019c0c94006703050019c1204006704b30019c12ac006700710019c1f9c0067003f0019c0244006700330076c17b401db04190076c01f401db00270076c1ea401db002f02e3400d6011200358004800d60fae0035816d800d6078a00358382800d60806003581f6800d6071a003582f8800d6087200358000800d6002e003583ca800d610d60035816c800d608f6003581ba800d606d20035823c800d6109e00358318800d609ae003581f8800d60916003581b3800d6006a00ed816b803b602ba00ed80b2803b610be00ed815b803b6018600ed8221803b6068600ed8219803b609b600ed8065803b60ee200ed8112803b601aa00ed8055803b6102600ed8265803b6019a00ed80bb803b608d600ed82e6803b60dfa00ed80f7803b603da00ed8255803b6095e00ed8254803b60f4e00ed809e803b6027600ed8240803b60d5600ed824a803b609a200ed83fb803b6007200ed83b1803b6079a00ed8192803b6016e04d4806ac0b6c01ab03c5006ac07f401ab01f3006ac00b401ab046b006ac00fc01ab00cd006ac1bf401ab04ab006ac01c40fa100cb800b8032e10d600cb823d8032e08f200cb83188032e10ae00cb84028032e03e6046a8061c1c14018703ed0061c0b6c018707d70061c0e34018705f10061c0f14018704030061c0b5c0187085f0061c0adc018704390061c0004018700170061c1e540187086b0061c0fc40187048b0061c129c018704b10061c11ec018703690061c120c018702d90061c0dd4018704790061c0d9c018706310061c0d04018704930061c12cc018704ab0061c1e9c018704810061c0184018708570061c11ac018701f30061c02ac018708050061c0334018705d10061c1754018707010061c02fc018707db0061c17ec018704b70061c0ff40187009b0061c0264018704190061c02ec0a3100bf8058802fe016a00bf8352802fe014e04188030c0b6c00c303c50030c0d0400c304b30030c12ac00c307d10030c0fb400c303f10030c122c00c304a70030c12c400c304930030c1c1400c307d70030c0e3400c305f10030c100c00c3085f0030c0adc00c304390030c000400c3086b0030c11ec00c303690030c0b6400c303670030c1dc400c302250030c02fc00c307db0030c12dc00c300cd0030c032c00c300950030c1f9c0155) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x3c50005c1f44001704ab0005c12cc001703410005c0024001702eb0005c1904001702e90005c0fb4001702d90005c0d9c001707d30005c121c001704850005c0004001700170005c1e540017086b0005c11ec001703750005c0da4001704790005c1f5c0017084f0005c18c4001704d70005c0e34001706370005c11ac001701f30005c07bc001701ed0005c114c001702ed0005c0b74001702df0005c1b0c001701390005c002c0067067d0019c124400670033001ac19d4006b0403001ac1e04006b02b7001ac0894006b07f7001ac123c006b0181001ac21cc006b05cd001ac050c006b0159001ac1d7c006b06ab001ac00a4006b0099027c400ce095600338259800ce0922003381f6800ce05b6003381e2800ce05b2003381b3800ce0fa60033833e800ce0272003381a0800ce08f6003381b4800ce0d860033814e800ce0886003381a1800ce0866003381ba800ce08f2003383eb800ce109e003383b5800ce094200338263800ce0c620033826b800ce0d06003383da800ce02ee003380c0800ce0fee0033815b800ce0cee0033834b800ce046600338260800ce07f20033800f800ce06ba0033824a800ce08b60033827b800ce014e0033801b81062001700170005c1e54001702db0005c0f14001707d10005c12ac001704b30005c0d040017047b0005c0da40017086b0005c18dc0017046b0005c07cc001702ed0005c1b0c001703ed0005c1f5c001704790005c114c0017029d0005c110c0017) (ReplayFast.packedGroup 0 0x5c0b6c0017))))
def a7 : List (Nat × Nat) := [(4,0x1b20d282bc12007d), (5,0x6c834a0e10578240042010), (23,0x1a504f02400c2021), (48,0x1ac03641a5080038419c0af048017804000e), (95,0x1bb8d8a5540278134096047), (97,0xd601b20d2833815e090040817804000e), (101,0xdde1b20d283c41c00ce057824010200e), (106,0x35886941fe0ce066032017e0af04801b80bc054028008003e00e)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb81e28002e06ce000b83188002e002a000b80798002e0016003383e6800ce05ae00338412800ce08d60033831b800ce0066003f842a800fe001e003f820e800fe0026003f8008800fe0956003f8240800fe0a06003f8259800fe0936003f82f0800fe0682003f8262800fe0886003f83b9800fe0686003f8219800fe09b6003f8265800fe0f1e003f83da800fe0bca003f80c1800fe028e05ac8019c005c0067046b0019c18dc006700030019c1e54006703ed0019c0fc40067048b0019c129c006704b10019c11ec006703690019c120c006707230019c03cc006707cd0019c0024006700010019c12e4006702d90019c0dd4006704790019c1f5c0067084f0019c12640067033b0019c008c006704330019c20640067017d0019c1ed40c790015800b80056000600158391800560f2a001584358005607da0015816d80056078a0015816c8005606ce001583e9800560cfa0015842b80056065e00158235800560caa001580f982182001700170005c000c001707230005c0fb4001702db0005c1f5c0017038d0005c17c4001703c50005c100c0017085f0005c10e4001700090005c0004001707950005c21ac001703f10005c122c001704a70005c12c40017047b0005c0da4001704830005c11e4001702d90005c0d9c001700f30005c1e0c001702150005c1f340017000b000ac1294002b000f000ac1274002b04c5000ac1934002b00c1000ac20ac002b0105000ac2114002b003f000ac0244002b084b000ac018c0059000b83ca8002e07da000b81f88002e0916000b82538002e0962000b823d8002e06d2000b82418002e0f9a000b816c8002e06ea000b823c8002e0fae000b84278002e0c62000b82558002e0966000b81a08002e0886000b81a18002e100a000b824b8002e0866000b832a8002e09b6000b831e8002e0206000b82658002e030607b48001c0024000700010001c005c000707950001c21ac000702d90001c11ec000703750001c0da4000704790001c1f5c0007084f0001c0b6c000703c50001c0e34000706310001c0fc4000703ed0001c0b040007000b0001c000c002b029d000ac1934002b0637000ac0104002b0047000ac1274002b046b000ac1424002b04a5000ac07cc002b0453000ac1784002b04ab000ac12cc002b0341000ac110c002b0343000ac10cc002b04db000ac132c002b06c3000ac0054006704910019c10f40067040b0019c10ac006708170019c1814006706750019c1a4c006707770019c084c0067020d0019c1a0c0067048f0019c12d4006707b50019c06140d390015843580056002e00158001800560c6e001582358005603e6001583188005607da001581f8800560c9a0015824e80056094a00158255800560966001581a0800560886001581a18005608660015826d800560996001580f680056095a001580f780056091a0015816c8005606ce0015816d80056078a001583b580056094200158263800560f2a00158005800560082001580238005607ee001582408005608f6001580048005606ea001581b4800560a12001582f0800560fae0015823c8005608a60015800a800ce00020033826b800ce0066006183fb800d610b60035806b819d2006701390019c12ac006704b30019c0d040067047b0019c0da4006706c30019c0b64006703750019c1f5c0067084f0019c0d9c006706310019c0fc4006701810019c1ed4006705cd0019c050c006701570019c0564006705170019c1d7c006706ab0019c029400670029027c4000e0016000381608000e00120003800b8000e0f2a000384358000e05b20003823d8000e06ea000381b48000e08f2000383eb8000e07da000381f88000e0916000382538000e05b6000381e28000e06ce000383e98000e071a000383188000e0e0a000382f88000e0806000382328000e10be0003815b8000e0432000381128000e0cfa000380198000e00ee000380fe8000e03f2000380f98000e08d60003801a8000e0c6a0003807f8000e0202000381a08000e086a000382878000e09660003825b8000e0bc2000382558000e059e0003803f8000e00e2000383f28000e1016000380a18000e052a0003800180186003e04e8801ac21ac006b0017001ac1e54006b07d7001ac0b6c006b03c5001ac1c14006b0403001ac00cc006b0077001ac07cc006b046b001ac07e4006b01fd001ac0fb4006b02d9001ac0d9c006b07d3001ac0e34006b05f1001ac11e4006b0465001ac217c006b0219001ac19f4006b0225001ac0adc006b000b001ac0b04006b0009001ac11ec006b0475001ac1244006b0305001ac0ccc006b031b001ac12cc006b0163001ac1904006b04ab001ac0cc4006b07e7001ac01fc006b0143001ac0504006b0811001ac000c0c350033800b800ce0f2a003381f6800ce05b6003381e2800ce05b2003381b3800ce0fa600338382800ce0fae003381c6800ce0be20033823c800ce08ca00338201800ce10be0033810c800ce0cfa00338112800ce056e0033821c800ce0ee200338005800ce001200338000800ce10d60033823d800ce06ea003381b4800ce109e00338318800ce09ae003381f8800ce091600338030800ce01aa00338221800ce0156003381a1800ce019a003380bb800ce08660033837e800ce09b60033831e800ce095600338265800ce0f4e0033840c800ce0902003380f7800ce03da003383fb800ce095e00338342800ce06360033809c800ce0d76003382e6800ce0286003380ab800ce02b20033826a800ce0ebe00338355800ce079a00338014800ce09a20033804f813d2001700090005c0004001700170005c1e540017086b0005c11ec001703690005c11e4001707d70005c0fb4001702db0005c0f14001702d90005c0d9c001707d30005c0e34001707d10005c0bac001704ab0005c12cc001703410005c002c006707050019c10e4006705f10019c100c006704650019c1104006707710019c0adc006702190019c08940067067d0019c1244006706fd0019c18d4006700cd0019c03540155) (ReplayFast.packedGroup 3 0x4790008c1f5c002302db0008c0e34002305f10008c0f14002304030008c0adc0023085f0008c11840023086b0008c2094002304390008c0024002307950008c0b640023047b0008c0dd4002303670008c18c4002303f10008c003c002300130008c0044002b04ab000ac140c002b04b3000ac1784002b0341000ac0b3c002b0443000ac1534002b0497000ac0934002b0271000ac0364002b00db000ac095c002b04b5000ac123c002b0411000ac081c002b043b000ac07240b31000b800b8002e0006000b83918002e0012000b80008002e0f2a000b84358002e07da000b81f88002e0916000b82538002e0962000b823d8002e06d2000b82418002e05b2000b81ba8002e0fae000b84278002e05b6))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x43d000ac10e4002b0785000ac093c002b0239000ac1044002b043b000ac1534002b0207000ac0724002b027102cc4004e05b6001381c68004e078a0013821e8004e08720013825a8004e091e001383c28004e049e0013811c8004e08220013821d8004e0a9a001381038004e03920013813881662002303ed0008c005c002300030008c1c8c0023) (ReplayFast.packedGroup 0 0xac0b6c002b038d000ac0f14002b))))
def a8 : List (Nat × Nat) := [(1,0x1b20d2838415e090), (5,0x6c834a0af048014009c011), (8,0xd9069419e0af048014402200f), (9,0x197c34a10107f03d41e20ee070034019e0c005802bc098048), (10,0x34a10107f03d41e20ee070034019e0cd06483001600af), (26,0x6942000e4057814409e011)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4708004c0f14001304030004c092c0013040d0004c074c001304710004c15f4001303dd01f54001607da00058000800160fae0005836680016053a000583828001608f20005816d80016078a00058201800160872000583e08001608c2000581c680016082e000582348001607d200058351800160bde000584358001608f60005816c800160a9a0005813c80016049a000581388001604ae000580028002608220009821d80026039200098231800260b32000982c1800260be6000982c580026034e000981fa8155a000b00010002c1f5c000b06cd0002c0a74000b07050002c0b6c000b03c50002c100c000b038d0002c0fb4000b05ef0002c10e4000b04790002c1f04000b04610002c105c000b03e90002c1a8c000b054d0002c0934000b02570002c09dc000b04690002c21ac000b04730002c00140013056f0004c070c001301c50004c08dc001306630004c15f4001305710004c0fcc001301f50004c072c001300c90004c0a34001303b902b5400160002000583eb800160d9a0005814e800160e0a0005816d80016078a0005820180016071a000581f6800160bde0005821c8001608f2000583e08001608c20005820b8001607d200058351800160a9a000581268001604ae000582348001610d600058202800160af6000581ea8001607a200058331800160afa000580fa8001603a200058307800160d3e000582b8800160752000581c7800160aa2058e8001c0fb4000700010001c1f5c000706cd0001c0a74000707050001c11e4000702db0001c0f14000704030001c10e4000707c10001c11840007038d0001c105c000703e90001c1a8c000705ef0001c1eac000707870001c209c000704050001c1ef4000702570001c08fc0007054d0001c09e40f7d000184358000605b20001823d8000606ea000181b4800060fae000184278000606ce0001816d80006078a000183b5800060942000182638000607da000183e980006071a0001800b800060f2a000180008000e001200038001800160e460005821c800160be200058201800160016000583e88001605ce0005817580016095600058327800160c82000582598001605d2000581a0800160df60005800880016056e0005842f8001608ba0005816b8001605da000583da800160306000580bb80016000a001380fa8004e013a001381478004e00b6067c8002c1f5c000b00170002c1e54000b047b0002c0da4000b00030002c002c000b02e70002c0b6c000b03c50002c1f44000b04ab0002c12cc000b03410002c1bec000b00010002c0024000b02eb0002c1904000b02e90002c213c000b07230002c0fb4000b038d0002c17c4000b04030002c0044000b02b70002c217c000b02d70002c0b64000b03750002c10e4000b045d0002c0bb4000b07b50002c05f4000b01870002c0934000b02570002c0b14000b086b0002c2094000b046b0002c0d9c000b076b0002c1284000b04c70002c193c000b04790002c17cc000b058b0002c0b74000b01cd0002c04e4000b000502fc4004608f6001181b4800460006001180058004605ce0011800b800460f2a0011816d80046078a001183e8800460956001182598004606820011837d800460886001180048004605d6001183208004605d20011816c8004606ce001183b580046094200118263800460c9e00118242800460e46001180008004606ea0011823c800460fae00118427800460c62001180088004e01e6001381768004e100a001383da8004e0306001383ff8004e0b5a0013807480fda002302db0008c0f140023000b0008c1f44002304ab0008c12cc002303410008c110c002302d90008c0d9c0023076b0008c1284002304c70008c005c002300030008c0b9c0023064f0008c1c8c002300010008c1e540023047b0008c0da40023084f0008c0fb4002307d30008c18c40023067d0008c0b94002300cb03ea4002e002e000b80018002e0e46000b83ca8002e10d6000b81f68002e07e2000b82458002e094e000b82588002e08f6000b81b48002e0906000b80088002e00160013815a8004e0e420013842b8004e08d6001380f98004e0f9a001380098005608860015843180056005e04968009c000c002700170009c1e54002703ed0009c0fc40027048b0009c129c002704b10009c11ec002703690009c120c0027086b0009c1c8c002700110009c002c002702b50009c1c84002708570009c11ac002701f30009c1f34002704790009c1f5c0027077b0009c0b6c002703c50009c100c0027038d0009c17c4002703410009c12cc002704ab0009c12940027049d0009c1934002700c30433400460fae0011816d80046078a0011800b80046000600118391800460806001181f680046071a001182f8800460f2a001184358004605b2001181b3800460fa60011815b8004610be001184128004608d6001180088004e0cfa08568008c005c002307d70008c21ac002300030008c1c8c002303ed0008c0b6c0023038d0008c17c4002303c50008c100c002302b70008c217c002308250008c11ac002306370008c1e54002303f10008c122c002304a70008c12c40023047b0008c0da4002304830008c11e4002304610008c1f34002302d70008c0004002304b90008c0b64002303750008c213c002306310008c135c002300110009c004c002b0499000ac125c002b033b000ac008c002b0443000ac024c002b017d000ac0d04002b002d000ac1b6c002b04b3000ac07d40951001380088004e002e001383eb8004e10d6001380018004e0e46001381f68004e05b6001381c68004e0be2001381e28004e08060013815b8004e10be001384128004e08d60013831b8004e08f2001382308004e05ae001380008004e0f2a0013823d8004e06d2001384278004e07e2001382458004e094e0013806c8004e01b600138009800560956001584148005600660015800a800fe096e003f8191800fe0682003f832282082006704ab0019c213c006702db0019c0f14006707db0019c0cb4006703410019c19141041) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x1382958004e07d2001383518004e10d60013823d8004e05b2001382b78004e0ff2001380088004e07e6001381f08004e07c6001381f28004e0ff6001382318004e0afa001382128004e0be6001382c58004e036e001381d28004e0aae001381f78004e0a46001382ce81d4a002302db0008c0fb4002303c50008c15bc002306cd0008c0a74002307050008c100c0023038d0008c17bc002304390008c095c002303e90008c167c002301b90008c07340023051b0008c158c002307fb0008c0ea40849000b83668002e053a000b83828002e05b6000b81e28002e0806000b81c68002e07da000b82f78002e0872000b812b8002e07d2000b80048002e0ade000b80ce8002e0aee000b82b88002e0412) (ReplayFast.packedGroup 2 0x383eb8000e00020003816d8000e08f2000381e28000e0d9a0003814e8000e0e0a000382018000e07da0003821c8000e0f82000380028000e047e000381338000e0016000381c68000e0bde0003812b8000e04d2000381318000e0c82000382308000e08d20003820b8000e0006))))
def a9 : List (Nat × Nat) := [(0,0xd9069415e090), (1,0x1b20d2834015e0ac), (2,0x1b20d283e01a00af), (4,0x7883b41d00e406c03401920b005782b414a08e), (5,0xd283a01c80d8068032415e091), (8,0x6941f80e807383901a00bf05c02bc158091)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x51030b4015e05b6005781e28015e05b2005781b38015e07da005781f88015e0886005781a08015e0966005782558015e094a0057824e8015e098a005783d38015e0902005781c68015e0842005784278015e07de0057823e8015e006e0057822d8015e06b2005780148015e097e005782ff812ea00a707d70029c000400a7086b0029c07cc00a7071d0029c1c9c00a706750029c07c400a707950029c07b400a701ef0029c000c00a702b70029c0a9c00a7047b0029c213c00a702db0029c0f1400a7038d0029c0b6400a703670029c18c400a703f10029c132c00a7030d0029c0c6400a7033f0029c1c4400a702fd0029c1b5c00a704db0029c057400a701670029c059400a701270029c086c00a702210029c089c00a7070d0029c10cc00a7067f0029c0cd400a7032d0029c0c8c00a700d30029c04d400a700cf0029c0d0c00a701190029c04ac00a704430029c017400a700570029c0d0400a704b30029c12ac00a707a70029c120400a7061d0029c11f400a700b50029c00dc00a705a90029c0d440b95004782028011e0e4e0047816b8011e0fae004780008011e10d6004780f98011e0e3a0047833a8011e03e2004783ca8011e05b6004781c68011e07da004782108011e03de004782008011e00060047815b8011e0bde004781e28011e07d2004781538011e05b20047823d8011e06ea004781f88011e0916004782538011e0962004781b48011e09060047825c8011e09920047823c8011e05a6004783208011e03d6004782a98011e0a92004781d78011e074e004782c08011e0346004780e88011e07de004781438011e002e004781f98011e058e004780208011e00b6004781608011e0436004781138011e0cfe004783448011e008e0053814f8014e00b2005382bf8014e056200538029801860e1a0061819180186067a0061806880186028605be8029c1a0c00a7018d0029c191c00a7005301844016e0cea005b83888016e031a005b80c780cda008f07d70023c0b6c008f03c50023c0fcc008f02c70023c19d4008f086b0023c07bc008f01f10023c07cc008f00030023c0adc008f00010023c0a9c008f02d90023c11ec008f03750023c0fb4008f03f10023c122c008f04a70023c12c4008f03690023c120c008f04b90023c1324008f06310023c0b04008f021b0023c011c00b704cb002dc1c3400b70335002dc0c8c00b7033d002dc136c00b70141002dc191c00b7009b027e4011e0fae0047816d8011e078a004781f98011e058e0047816c8011e08f6004781ba8011e07da004781f88011e0916004782538011e0962004781b48011e09060047825c8011e09920047823c8011e06ce004783188011e0d06004780c68011e0c8e004781988011e063e004782f08011e06120047804d8011e0a060047809d8011e09fa05f48020c0bf40083018d017c4005e0376001782be8005e07b2057e8002c1014000b02db0002c0e34000b03ed0002c1f5c000b00010002c17bc000b03c50002c0fa4000b086b0002c11e4000b02c90002c074c000b01d70002c0754000b0005000bc1604002f0033000bc0fcc002f0013000bc005c0083041f0020c09d4008302490020c09cc0083027b0020c0104008f04010023c07bc008f05530023c0ebc0a91004183eb8010605b6004181e28010608d60041801f801060082004782048011e084e05948020c11ac0083003f0020c000c008300010020c0b6c0083038d0020c0fb4008307d70020c17bc008303c50020c0fa4008305810020c067c008306750020c1a24008302b70020c21ac0083047b0020c11e4008306390020c1ca4008301f70020c07ec008304290020c1574008302bb0020c0ec4008304250020c15640083076f0020c0b2c0083076d0020c04b4008302fd0020c0bbc008302f90020c053c0083013902fc400fe0e0a003f833a800fe10d6003f823d800fe08f2003f83eb800fe0c5e003f8424800fe03fe003f831c81cba002f02db000bc0e34002f03c5000bc0004002f03e9000bc0fb4002f07d7000bc17bc002f0033000bc000c002f086b000bc1904002f0017001fc0b5c007f0253001fc1c9c007f0545001fc1ca4007f0221001fc07fc0ad1001783208005e05b6001781c68005e078a001780008005e07d2001781f68005e0fae001782f78005e0066001781f98005e0026001780018005e033e001784358005e07e2001782458005e094e001782588005e08f6001781b48005e09060017825c8005e08f20017800b800fe002a003f8235800fe0a4a003f80f9800fe03e2003f80dd800fe0afa003f8165800fe0806003f833a800fe0e1e003f82a2800fe0442003f8388800fe0d06003f80c7800fe086604988019c0f34006703df0019c15f40067029f0019c0e440067046302aa4005e0c82001780018005e0002001780cf8005e05b6001781c68005e07da001783eb8005e0bde001781e28005e07d2001784358005e08f60017823c8005e07e6001780098005e002a001782928005e0376001782be8005e0596001780f08005e08060017833a8005e0e0a001782a28005e0c72001781108005e0eda0848800ac0ebc002b03b102224004e07ae001381ed815f2000b02db0002c075c000b01d30002c1014000b00030002c0e34000b03ed0002c1f5c000b00010002c17bc000b03c50002c0fa4000b04790002c0a74000b04210002c06b4000b07050002c100c000b02230002c08a4000b021d0002c0924000b02530002c1034000b02430002c118c000b057d0002c107c000b01bb0002c0f6c000b03ef0002c0014002703ab0009c0eb408890005816d80016071a000581f680016084a000582a380016076600058222800160b36000583a0814c2000702db0001c0e34000703ed0001c1f5c000700010001c17bc000703c50001c0fa4000702910001c0a9c000704790001c1b340007029d0001c1c14000704390001c100c000707c10001c00140007023f0001c099c000702570001c002c000700030009c1014002706130009c075c002705710009c0ea40a49) (ReplayFast.packedGroup 4 0x29c000c00a702b70029c000400a7086b0029c0b6400a7047b0029c0dd400a707d70029c0fb400a703f10029c122c00a704a70029c12c400a703690029c120c00a704b90029c132400a7084f0029c0b6c00a703c50029c0d9c00a703390029c18a400a7033f0029c0cac00a703210029c0ccc00a704330029c198400a703430029c110c00a703410029c12cc00a704ab0029c129400a7049d0029c131400a7066d0029c1a9c00a708350029c060c00a706ed0029c196c00a701fb025740146000a0051816d80146071a005181f6801460fae00518000801460bde0051843580146078a005180238014608720051820180146104a02588023c21ac008f01f10023c1e54008f02db0023c0e34008f03ed0023c0004008f04210023c07b4008f01ef0023c07cc008f04050023c000c008f07d70023c17bc008f03c50023c0fa4008f02a70023c0fc4008f048b0023c129c008f04b10023c11ec008f03690023c120c008f04790023c0b64008f03670023c18c4008f06750023c1c14008f07270023c1c74008f00470028c107c00a302cf0028c014c00a306830028c063c00a3018b0028c10cc00a306c90028c0bec00a303170028c0c2c00a307c90028c0d0c00a3021b0028c088400a302270028c110c00a303330028c1a3400a3032b0028c0c8400a303410028c184400a304b30028c033400a304ab0028c1e9c00a304810028c015c00a3028b0028c068c00a304190028c160400a302890028c009c00a3))
def a10 : List (Nat × Nat) := [(1,0xd906941a00af), (2,0x3641a507683a015e0ad), (9,0x1ee0e705802bc15408e), (10,0x2000f907b03a0132089), (11,0x7382c015e0aa04b0238110087), (25,0x7683ac1600af05502a011c089), (31,0x6c834a0f007002bc150041), (32,0x1fc0f805402040e2028), (35,0x3641a5078030415e0ad), (40,0x3641a5074030415e0ad), (41,0x1b20d283f81f80e006703301900af04001f00bc041), (43,0xddc6c50d284781f20c104882280bc03b01b808403e00e), (45,0x1fc0f8078038013c081)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc1823580306067600c1819e8030605fa00c1819180306013200c1804080306023600c1807280306080e00c180a6816b2015700910055c132c0157033b0055c0cd4015704db0055c20c40157043301a14024608ae0091824b802460cbe032e8045c1014011702db0045c0e34011703ed0045c17bc011703c50045c0fa4011704630045c15f4011705830045c152c011701a30045c06a4011703ef0045c06ec011700a70045c0fcc011705330045c1d140b31007781f6801de08f2007783eb801de05b6007781c6801de0002007782f7801de078a00778201801de000a0077821c801de04b200778230801de000600778114801de00a200778202801de07d200778435801de083e00778133801de04c600778134801de012200778045801de00ee00ab83ca802ae03ee00ab8234802ae014a00ab82be802ae014e00ab81f7802ae034600ab82c1802ae0b0200ab82c9802ae074605248053c0b6c014f038d0053c0fb4014f03910053c0e54014f05810053c157c014f01a7021240296071a00a581e28029607d200a580ec80296038e00a580e48029603a200a581f78029607e600a582c080296072605668048c0b6c0123038d0048c0fb4012307d70048c0004012305ef0048c0f14012303e90048c21ac012301f50048c06f4012304630048c1a7c012301c70048c07240123058f0048c0fbc012303f30048c0e5c0acd008b80288022e08d6008b816d8022e071a008b80008022e0fae008b83c68022e0006008b81118022e0452008b810e8022e07da008b82f78022e078a008b82018022e000a008b821c8022e04b2008b816b8022e08f2008b82308022e00a6008b820f8022e04c6008b82028022e056e008b84358022e07e2008b82458022e094e008b82588022e08f6008b81b48022e0906008b825c8022e05b2008b81ba8022e109e008b83188022e09ae008b81b38022e00c2008b80488022e0f26008b84248022e0536008b80fb8022e00f6008b804c8022e013e008b82558022e0952008b82528022e0f4e008b80458029602a600a5824e80296090200a58262802960cda00a5818e80296093200a5824b80296065e00a583ba80296088600a58363802960db600a580bf8029602fa00a580bd802960bb600a5802e8029600be00a580528029e053200a781af8029e0b2600a782e58029e054600a781aa8029e0b0600a780d1811f2014b00510052c11ac014b066d0052c0a74014b00030052c0adc014b02db0052c0e34014b03ed0052c1f5c014b00010052c17bc014b03c50052c0fa4014b02910052c0b64014b047b0052c0dd4014b03690052c18c4014b04d70052c0fc4014b043f0052c130c014b035d0052c069c014b05bf0052c111c014b05810052c0ac4014b009b0052c11fc014b03910052c159c09a1009f82358027e05b2009f823d8027e06ea009f81b48027e0fae009f84278027e0c62009f826b8027e05b6009f81e28027e071a009f81b38027e07e2009f82598027e091e009f825a8027e0682009f82488027e0886009f81a18027e092e009f83ba8027e01ea009f83368027e009a009f80278027e0ef2009f82628027e0f52009f83c48027e095a009f80c18027e0302009f80458027e02a6009f82d88027e0bb2009f806e8027e023e009f83558027e0a2e009f80588027e013605d2804cc11ac01330631004cc0fc4013304cb004cc0cec013304db004cc01340133004f004cc10cc013307a9004cc0d0c013304ab004cc110c0133034102594024607da0091823c802460fae0091816d80246071a00918000802460bde009181e2802460806009180028024608720091812c8024608c20091816b8024600060091810e80246045200918111802460f1a009180288024608d60091820280246054a0091815b8024610d600918427802460c6200918047802460112009182658024606760091817e80246065a0091826d8024601ea0091803d802460866009182d980246068600918086802460886009182ee802460682009180458024609660091818c802460956009180fb802460fd207948047c11ac011f04050047c213c011f03ed0047c0fc4011f048b0047c0b6c011f03c50047c0b64011f03670047c1244011f032f0047c0bd4011f03250047c12cc011f00f50047c01ec011f04ab0047c16cc011f04a50047c0434011f049d0047c1774011f04c50047c0abc011f008b0047c023c012304a90048c130c012301cd0048c069c0b05008982358022600060089815b8022610d6008984278022607da008981f8802260916008982538022605b6008981e28022605b2008981b38022600c60089825580226094a0089832880226093a0089803d80226098a008980448024606820091825b802460fb600918048802660fd2009983f5802660f2a009980868026603ee009982ee80266011604a88048c21ac012303ed0048c0fc40123048b0048c129c012304b10048c11ec012303690048c120c012304b90048c0b64012303750048c1f5c0123084f0048c18c4012304d70048c1264012304970048c1dd401230091004cc16e4013305b7004cc04f40133015103524024608d6009184278024607da009181f88024609160091816c8024606ce009183188024602fa009180c0802460bba00918308802460116009183768024603ee04a88044c0b6c011303c50044c0b64011303670044c0fb4011303f10044c018c011304ab0044c12940113049d0044c13140113047b0044c0dd4011303690044c1f5c0113084f0044c18c4011304d70044c110c011303430044c125c011307750044c20cc011307910044c1774011301830044c05a40b650063816c8018e08f6006381ba8018e06d2006383eb8018e109e006383188018e09ae006382598018e0206006381a08018e0222006380c181fc200c302d90030c11ec00c303750030c0da400c307d70030c213c00c306310030c135c00c303ed0030c0fc400c3048b0030c211c00c304af0030c0c3400c303050030c12cc00c301030030c0d0400c301110030c060c0fe1) (ReplayFast.packedGroup 3 0xbb823b802ee061e00bb81a0802ee090200bb83af802ee0fb200bb823e802ee02b200bb805d803360eca05b2802fc1f5c00bf02db002fc0f1400bf03f3002fc0b0c00bf046b002fc0b6400bf047b002fc0dd400bf03ed002fc0fc400bf048b002fc129c00bf04b1002fc0da400bf0483002fc12e400bf04c9002fc11e400bf084f002fc0d9c00bf0631002fc032c00bf05ad002fc053400bf010d002fc060c00bf0871002fc16e400bf05b5002fc0e0c00bf04d3002fc145c00bf0621002fc18f400bf007d002fc017c080d00cb816c8032e06ea00cb81b48032e0c6200cb81f88032e01ca00cb80738032e0a1205e08061c16b40187014d0061c060c018705e70061c16e4018706270061c19840661))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x631005dc0fc401770517005dc1ea40177050b005dc1444017704ab005dc12b401770159005dc02f4017707e3005dc1d9c0b69005f815c8017e0002005f80018017e043a005f81148017e05b6005f81c68017e0fae005f83c68017e056e005f823d8017e06d2005f81f68017e07e2005f82458017e094e005f802f802ee063600bb820a802ee096e) (ReplayFast.packedGroup 0 0x17702b9005dc0b6401770375005dc0da40177084f005dc0d9c0177))))
def a11 : List (Nat × Nat) := [(47,0x1b20d283c41d40d706002e816c0af04502000fe07c03b01840bc037016008003801a), (48,0x1b20d283f81c00ce066032016c08002f0140082036), (49,0x32f86c834a0e0066032010007f02f014009e020), (59,0x6c834a0fc07883a015e0ad), (68,0xd906941c00ce06603201800af04001fc0fa05e02780dc058020), (69,0x1a507d03e01dc0ec07203801a20ce06603201800bc05782b4154091), (71,0x34a0ec07003381980c005f82c015e0ad04882000fa05e028013806e020), (72,0x6c507003380fe05f), (76,0x34a0fe07003000fc021), (79,0x197c3641a507003381980c806002e810007f03e81780a0021), (82,0x7b03b81d00e405f82c015e0ad0558294140091), (83,0x34a0d805c02c015a0a7050024411c087), (85,0xd8a0fe07003380e405f), (93,0xd283801ae0cc06002e810007f03b01d40cc05e00e0068030006), (96,0xd283f81f00e0064030015008003f01d80bc050), (97,0xe2e0f806702000fe07603401840bc05802800f8070020), (101,0x6940f8075030816409201c)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd181f880346091600d1825380346096200d1823d8034606d200d1824180346097200d180ff803460f8600d180fd803460c6200d180558034600c200d180fb80346058a00d180688034e092200d381978034e066200d3817a8034e064a00d382598034e010200d38069820e201a302b90068c0fb401a304790068c1f5c01a3041f0068c0b4c01a3046b0068c0b6401a3047b0068c0dd401a303690068c213c01a306310068c135c01a303670068c0fc401a300770068c01ec01a300d1006ac034c01ab04b3006ac12d401ab0341006ac110c01ab06ab006ac0d0c01ab0497006ac02c401ab0433006ac135401ab004f006ac18f401ab0155006ac1ea401ab050b006ac04e401ab05b5006ac1d9c01ab003b02564034e08d600d3816c8034e06ea00d384278034e07da00d381f88034e091600d382558034e095200d383d48034e0d7600d380278034e06ba00d380c38034e066e00d3809c8179a01a302d90068c11ec01a303750068c213c01a303ed0068c0fc401a3048b0068c018c01a304ab0068c12a401a307a90068c1aec01a301870068c060c01a305b30068c0c7401a303370068c03ac01a3013902f3401de109200778225801de00c604aa8028c165c00a3059d03a84005e07da0017816d8005e071a001780008005e08d2001780028005e080a001780018005e0fae001782f78005e078a001781f48005e08f2001783c68005e044e001782148005e0af20017834d8005e0a9e001781e78005e04ca001781358005e0afa001782ae8005e038e001780e88005e019a001781f78005e0b02001782128005e071e001781db8165a000b04050002c0a94000b00030002c0b6c000b038d0002c0fb4000b07d70002c0004000b05ef0002c0f14000b03e90002c0a44000b086b0002c0b64000b047b0002c0dd4000b03f10002c122c000b04a70002c12c4000b03690002c120c000b04b90002c1324000b04790002c18c4000b0005000bc0144002f046b000bc01dc002f0675000bc1c14002f003f000bc0a74002f02c1000bc086c002f0221000bc089c002f00ad000bc0a6c002f01ff000bc07dc002f01fb000bc10a4002f0639000bc005c01a303a30068c0a6401a301a70068c10fc01a305810068c189401a3035d0068c149401a3038f0068c165c01a303b50068c1d4401a305830068c0a8c01a301dd0068c072401a300a50068c0fcc01a302cd0068c096c01a302c30068c1a2401a300cf0068c1a5401a3076d0068c0bd401a302f90068c0bcc01a306210068c0bc401a300b30068c179c01a3011d0068c055c09fd00cf833a8033e099600cf817e8033e066a00cf826d8033e0d66076c800bc1014002f0051000bc11ac002f0077000bc00fc002f047b000bc02b4002f0429000bc21ac002f01f7000bc000c002f0001000bc089c002f021b000bc1c14002f029d000bc0014002f02db000bc0e34002f03ed000bc1f5c002f05ef000bc0f14002f03e9000bc11e4002f0425000bc0334002f00170067c068c019f05830067c1604019f05930067c09fc019f03b10067c09e40ab9001780fb8005e071a001781e28005e07d2001781f78005e035e001780cb8005e0b2e0017800b8033e0e9200cf83ac8033e07e600cf82978033e0eb600cf82bf8033e03be05988066c0e34019b03c50066c0fa4019b01c70066c0744019b03ef0066c065c0b0100ad8382802b60cea00ad83ca802b60e5200ad8024802b603220806803bc014400ef0005003bc000c00ef02db003bc0e3400ef03ed003bc1f5c00ef0001003bc17bc00ef03c5003bc0fa400ef086b003bc11e400ef0439003bc100c00ef078d003bc088c00ef0229003bc087400ef0259003bc118400ef00770056c1904015b02790056c09c4015b02770056c022c015b01cd0056c0764015b01c70056c0724015b03ef0056c0fcc015b052d0056c02b4019b04690066c198c019b052b0066c0304019b074b0066c0984019b020502b34030607660528805dc1e5401770003005dc0adc01770001005dc0a9c017707d7005dc213c017707ed0430402b60c6200ad81f6802b607e200ad8245802b6094e00ad8258802b608f600ad81b4802b6090600ad816d802b6071a00ad8000802b60fae00ad83c6802b6000600ad810e802b608f200ad82f7802b6078a00ad8201802b6000a00ad821c802b604b200ad8230802b6015600ad8028802b6044600ad8114802b600ee00ad8320802b604f200ad8138802b6011600ad80e4802b607e600ad80e3802b607de00ad8435802b6039a00ad834f802b603a200ad80ec802b604ee00ad8169802b605ae00ad8235802b6080a00ad815b802b607d200ad816c802b606ea00ad8427802b6014a00ad82c0802b6059a00ad80cb802b6084a00ad814c802b60ab200ad814b802b6018200ad805d802b603f600ad8130802b60f2a00ad8317802b60eae00ad805e802b60d5200ad82d6802b6020e00ad80c1802b60b9200ad82dc802b60dda00ad8347802b6015a06d4805ec0fb4017b03f1005ec122c017b04a7005ec12c4017b047b005ec0da4017b0483005ec12e4017b02d9005ec0dd4017b07d7005ec213c017b0631005ec135c017b0499005ec125c017b032f005ec1a1c017b07750345402ee000600bb815b802ee080a00bb816d802ee071a00bb8000802ee0fae00bb83c6802ee045200bb8318802ee07da00bb81f8802ee091600bb8253802ee096200bb823d802ee06d200bb8241802ee043a00bb8055802ee059a00bb8060802ee078a00bb81f9802ee058600bb81f7802ee050e00bb8111802ee08d600bb8152802ee097200bb816c802ee06ea00bb8427802ee09ae00bb829d802ee00c200bb805d802f600fa00bd802f802f6063a00bd817b802f6066e00bd824c802f6092e00bd8197802f6062600bd808d802f601d600bd83ba802f60bce00bd80c381b6a00bf047b002fc0b6c00bf038d002fc000400bf07d7002fc1e3400bf0003002fc088c00bf03c5002fc0fbc00bf0287002fc0fcc00bf02c3002fc02ec00bf046b002fc013c00bd) (ReplayFast.packedGroup 4 0x5f80e48017e000a005f83ce8017e03a2005f82c08017e038e005f81f78017e0726005f81c78017e07e6005f81e88017e00a2005f80e78017e036a005f82ac8017e0e9a005f823c8017e046a005f820f8017e05a6005f814c8017e0586005f80018017e056e005f81118017e0452005f81f88017e0916005f82538017e0962005f823d8017e06d2005f82418017e0972005f80ff8017e0f86005f80fd8017e0c62005f80558017e00c2005f80fb8017e058a005f81528017e05b2005f81ba8017e0992005f84278017e09ae005f81b38017e01a2005f802f8030e025200c383308030e0eea00c3803b8030e0a2e00c3831e8030e093200c3803d8030e009e00c380748030e027200c2802fc0ae400bf03ed002fc11e400bf07d7002fc107c00bf02d3002fc11ec00bf0369002fc0fc400bf048b002fc129c00bf04b1002fc0b6c00bf038d002fc11d400bf0493002fc0cbc00bf0331002fc0c4400bf0481002fc1aac00bf0139002fc11f400bf003b002f4034605b600d181c680346078a00d180008034607d200d181f68034608d200d183eb803460bde00d1806680346084a00d182028034610d600d180f88034608d600d1800b80346007e00d180e480346000a00d183ce8034603a200d182c080346038e00d181f780346072600d181c78034607e600d181e88034600a200d180e780346036a00d182ac803460e9a00d1815e80346053200d1811a80346050e00d1800180346056e00d18111803460452))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x5f81c68017e078a005f80008017e07d2005f81f68017e08d2005f83eb8017e0bde005f80668017e084a005f82028017e10d6005f80f88017e08d6005f800b8017e007e) (ReplayFast.packedGroup 0 0x17e05b6))))
def a12 : List (Nat × Nat) := [(2,0x1b20d283a015e0ad), (11,0x3641a507082bc15a09f), (40,0xf606f036018c0a004f827412c08e), (47,0xd9069419c0af05682ac13e07f), (59,0x1b20d283801980c805402000fe05e028013c082028), (86,0x34a0f005402780ea041), (93,0x3641a507f03b81c00ce066032015e09e040018404000e), (94,0x6c834a0e006702000fe06002f014004001f), (96,0xba050827813608a), (102,0x5802bc15a0ab0528280132091), (103,0xe2e0fe078039019c0a804882000fc072)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x780028001e0fae0007816d8001e078a000780e48001e07e6000781e98001e071a000780e38001e07de000780e78001e03a6000784358001e03ba000780ec8001e039a0007800b8001e0f2a000782028001e00060007815b8001e07da000780008001e0bde000781f48001e07e2000782458001e094e000782588001e08f6000781b48001e09060007823c8001e109e0007816c8001e08d6000780568001e0c5e000781118001e04520007812a8001e046a0007820f8001e05a60007801f8001e0356000782bf8001e0526000781d28001e084a0007814c8001e077a000782ad8001e000e001f800f800de063a0037817b800de092e00378197800de066e00378343800de088600378319800de010200378433800de0b7a003781a0800de03fa00378049800de096600378438800de09560037802e800de0f52003780758139a003f0003000fc0adc003f0001000fc0a9c003f047b000fc0da4003f07d7000fc213c003f03ed000fc0fc4003f048b000fc129c003f04b1000fc0b6c003f038d000fc00ec003f0475000fc124c003f031b000fc0c44003f0481000fc1bec003f00cb000fc11f4003f05ad000fc00dc003f010702dd4001e05b6000781c68001e07da000782128001e05320007823c8001e0fae0007820f8001e05a6000780008001e00060007823d8001e080a0007800b8001e08d6000780568001e0452000781118001e0c5e000783ca8001e056e000784358001e07e2000782458001e094e000782588001e06d2000782418001e05b2000781ba8001e0c62000784048001e105e000780fe8001e0e760007802c8001e01fa000780ca8001e063e0007817c8001e0fbe000782f08001e003e000780038142200b3046b002cc20bc00b302db002cc0e3400b303ed002cc109400b30299002cc0fc400b3048b002cc129c00b304b1002cc0da400b30483002cc213c00b302d9002cc0bdc00b30497002cc0c1c00b30337002cc1a1c00b3007b002cc110c00b30633002cc050c00b30141002cc00b400b30341002cc01e400b304b3002cc168c00b304ab002cc016400bf04e703d4400fe07da003f823c800fe0fae003f8002800fe05b6003f81e2800fe0392003f81f9800fe08f6003f8202800fe002e003f8235800fe015a003f811a800fe083e003f8169800fe0006003f812a800fe0002003f8114800fe0446003f8317800fe07a2003f81e9800fe071a003f80e3800fe07de003f8435800fe039a003f834f800fe039e003f80e8800fe03a6003f80ee800fe03b2003f83ca800fe056e003f82f7800fe07d2003f81f8800fe0916003f8253800fe0962003f81b4800fe0906003f825c800fe05b2003f81ba800fe0c62003f826b800fe019a003f82c0800fe0f3a003f82a8800fe0512003f81c7800fe0b1e003f8228800fe0c0e003f815f800fe0502003f82ad800fe057a003f83a6800fe007e005f84178017e003e005f81938017e0932005f824b8017e0626005f83438017e09aa005f83b08017e005a005f80598017e0072005f80ad81d8a003f02db000fc0e34003f03ed000fc1094003f0299000fc0b64003f0375000fc0da4003f0631000fc0fc4003f0195000fc0c7c003f02f9000fc0c24003f05e1000fc032c003f007b000fc1424003f05ab000fc007c09c9003f8002800fe0006003f823d800fe080a003f800b800fe08d6003f8056800fe04aa003f8435800fe03ba003f81f6800fe08f2003f83eb800fe05b6003f81e2800fe0392003f81f9800fe046a003f820f800fe071a003f80e3800fe07de003f80e8800fe0002003f82f7800fe07d2003f82c0800fe071e003f8066800fe0f3a003f81e9800fe07a2003f80e6800fe0aa2003f80ec800fe0d3e003f82c7800fe08a2003f8303800fe039e003f80e9800fe0502003f82ad800fe0e9a003f815e800fe057e003f8114800fe0446003f8317800fe0f2a003f8162800fe056e003f81b4800fe109e003f81f8800fe0916003f8253800fe0962003f816c800fe06ce003f801f8017e0922005f82498017e065e005f81988017e0636005f81928017e060a005f81888017e0966005f83728017e0956005f82628017e094a049c801fc000c007f0001001fc21ac007f02a7001fc0fb4007f03f1001fc122c007f04a7001fc12c4007f047b001fc0da4007f0483001fc12e4007f02d9001fc0dd4007f07d7001fc18c4007f04d7001fc00ec007f0327001fc1264007f0497001fc0c4c007f0687001fc1354007f0761001fc00b4007f00b3001fc00e4007f015b03b1400ee056e003b8427800ee0fe607ec800bc1014002f0003000bc0b6c002f038d000bc0fb4002f07d7000bc0004002f05ef000bc0f14002f03e9000bc21ac002f01f1000bc11ac002f0017001dc00fc00770403001dc017c0077021d001dc00ec0af9005f80008017e0006005f82028017e10d6005f80f88017e08d6005f800b8017e007e005f81148017e07da005f816d8017e071a005f82348017e03f6005f80028017e0fae005f82f78017e078a005f81f48017e08f2005f814f8017e07aa005f82bd8017e0aaa005f81358017e04da00a6801dc18c4007703ed001dc0fc40077048b001dc129c007704b1001dc11ec00770369001dc120c0077086b001dc07fc00770017001dc02ac00770001001dc000c00770405001dc07c40077046b001dc00fc00770223001dc12e4007707c3001dc0b6c0077038d001dc11a4007701f7001dc0014007702b7001dc1f5c007705ef001dc0f14007703e9001dc0b6400770375001dc132400770367001dc071c007701c9001dc0744007701cf001dc0334007703ef001dc0fcc00770581001dc10940077079d001dc0e4c0077038f001dc0f4400770051001dc06d400770559001dc0af40077074d001dc017c007704cb001dc0cec0077032d001dc0cd400770319001dc0264007704db001dc16cc00770433001dc134c00770343001dc02cc00770443001dc1d8400770341001dc056c007704b3001dc1d94007704ab001dc00ec018707a70061c120408f9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xad000fc18bc003f0403000fc088c003f0229000fc0954003f0251000fc118c003f057d000fc0a7c003f03d5000fc15ec003f0555000fc1904003f026b000fc09b4003f00a7000fc06a4003f0583000fc0eec003f0593000fc07e4003f067f000fc1f0c003f0053000fc0184003f008f000fc0224003f003b019d4001e002e000782028001e0006000780008001e08f6000783eb8001e05b6000781c68001e003e000782358001e015a0007810e8001e0f1a0006800fc1f5c003f02db000fc0f14003f01c9000fc0fcc003f01cf000fc0014003f0405000fc0e34003f03ed000fc0004003f05ef000fc21ac003f0401000fc07bc003f0421000fc011c003f00cd000fc2094003f0235000fc15240aa5) (ReplayFast.packedGroup 2 0x3f0007000fc005c003f0795000fc0014003f0405000fc0a94003f0003000fc0adc003f02db000fc0e34003f03ed000fc1f5c003f0001000fc17bc003f03c5000fc0fa4003f086b000fc0a9c003f03f1000fc122c003f04a7000fc12c4003f047b000fc0da4003f0483000fc12e4003f0479000fc11ac003f))))
def a13 : List (Nat × Nat) := [(3,0x1b20d282bc15a0ab), (11,0x1b20d282bc15a09f), (15,0x6c834a0e0067030015e0ad), (29,0x34a10007703901a20cc064024410006102780b804001f)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x463000bc15f4002f03f3000bc17cc002f01c3000bc06dc002f03ef000bc005c003f041f000fc0904003f0259000fc1184003f0279000fc09c4003f058b000fc1664003f03a102ab4005e05b6001781c68005e078a001780008005e07d2001783eb8005e07da001780028005e0ade001782cf8005e0006001781148005e0806001782f78005e0afa001780db8005e0a46001781f78005e07e6001782318005e10d60017823c8005e002e001f82a18007e003e002781298009e08c2002781318009e04ce002782958009e0b16002782ce8009e0e7a002783a181662003f0003000fc0004003f0017000fc06a4003f0641000fc0b6c003f038d000fc0f14003f07d7000fc0fb4003f0005000fc15bc003f03e9000fc100c003f05ef000fc15f4003f01b7000fc0fbc003f028b000fc070c003f059f000fc0fcc003f0463000fc11ac003f062f000fc1e54003f0229000fc088c003f0439000fc0adc003f02a7000fc11ec003f0369000fc213c003f03f1000fc122c003f04a7000fc12c4003f0259000fc0f8c003f059b000fc0a5c003f03b3000fc007c004f00290013c00ec004f04750013c124c004f03330013c0c6c004f03250013c0c14004f04810013c1bec004f06f90013c1064004f01070013c009c0b750029816d800a6071a002981f6800a6084a0029814a800a608d600298317800a60f2a00298002800a600060029815b800a610d6002981f8800a6091600298253800a609620029823d800a606d200298241800a605b200298193800a606020029824b800a6065e00298343800a6067200298003800a6011a00298221800a60c6600298016800a603f2002981a0800a6012600298259800a610e200298255800a600da002983d4800a601f604ec800fc0b6c003f07d7000fc0fb4003f03c5000fc0014003f056f000fc0e34003f0001000fc0fa4003f0403000fc17bc003f057d000fc070c003f01bf000fc005c003f01b7000fc0fbc003f0003000fc06a4003f059f000fc0fcc003f0439000fc0964003f03e3000fc166c003f03b3000fc1094003f03ad000fc1114003f02cd000fc0a54003f0297000fc1904003f0463000fc11ac003f062f000fc1e54003f086b000fc0fc4003f048b000fc129c003f04b1000fc11ec003f0369000fc120c003f04b9000fc213c003f02d9000fc1f0c003f01f9000fc1e6c003f001f0014c0c04005304970014c0cbc005303130014c1a1c005303390014c021c005304430014c18cc0053002d0014c0574005301650014c0d04005300850014c12cc005305cb0014c12ac005300690014c13b40f51001f83ab8007e0c82001f81678007e05b6001f81c68007e078a001f83eb8007e07da001f80028007e0ade001f80008007e07d2001f82018007e0bde001f82be8007e036e001f81f78007e0516001f82318007e0b3e001f80018007e0452001f84358007e05b2001f823d8007e06ea001f81f88007e0916001f82538007e0962001f81b48007e0906001f825c8007e0992001f81b38007e0c62001f80c98007e1086001f81858007e0642001f81998007e0bc2001f83468007e099e001f807e8007e0a06001f82878007e005a001f804d8007e004e001f806e813d2002f0641000bc0b3c002f02db000bc0e34002f03c5000bc1f5c002f03ed000bc0014002f056f000bc0004002f03e9000bc100c002f05ef000bc15f4002f01b7000bc0fbc002f028b000bc0704002f01c3000bc11ec002f0479000bc0b64002f0463000bc17cc002f059f000bc0fcc002f046b000bc18bc002f0795000bc000c002f0229000bc088c002f0439000bc21ac002f0375000bc0fc4002f048b000bc129c002f04b1000bc0da4002f0483000bc12e4002f04c9000bc0d9c002f0631000bc1604002f0399000bc0684002f039d000bc1094002f058d000bc147c002f0017000fc0aec003f0267000fc08bc003f0259000fc1d5c003f03e1000fc155c003f074b000fc1144003f02bf000fc00a4003f001f001bc064c006f0843001bc0c2c006f0321001bc0ccc006f05e1001bc1a34006f04cf001bc140c006f050f001bc00b4006f009b001bc04fc006f0027027a400a610d6002981f6800a607e200298245800a6094e00298258800a608f6002981b4800a609060029825c800a605b2002981ba800a60fae00298318800a609ae0029818e800a609320029824b800a6065e00298343800a6060e00298268800a6097600298016800a601360029809f800a6005204f4800fc0004003f0003000fc08a4003f0223000fc1f5c003f02db000fc0f14003f0403000fc0014003f02b7000fc0a9c003f047b000fc213c003f02d9000fc0d9c003f03f1000fc0fb4003f003b000fc16b4003f0491000fc0c94003f02ff000fc0c44003f0305000fc0434003f04b3000fc21c4003f04ab000fc19bc003f04a5000fc127409890017816d8005e071a001781f68005e0002001781e28005e0fae001780028005e0ade001781f48005e0806001782f78005e0afa001780db8005e07de001780e08005e0b02001780d08005e084a001781ce8005e0c82001780df8005e0386001782cf8005e07e6001782318005e0c5e001783ca8005e0006001781148005e04460017815b8005e08f6001781b48005e08f2001782af8005e0a720017815c8005e0796001782228005e05ae001781298005e08c2001782cc8005e0cfe001781688005e00a6001780038005e0176001783768005e0d1e0017833d8005e0d56001783ec8005e011a001780928005e0c96001780b681762000f067f0003c02f40675000580018001600020005823d800160fae0005816d80016071a0005820280016002e000580028001e08d6000780568001e043a000783c68007a000b00070002c0014006f0405001bc000c006f02db001bc0e34006f03ed001bc1f5c006f0001001bc17bc006f03c5001bc0fa4006f086b001bc11e4006f01ef001bc1084006f0047001bc100c006f0229001bc15f4006f029f001bc0f54006f057b001bc1554006f026b001bc09b4014d) (ReplayFast.packedGroup 3 0x1f81a18007e0866001f826d8007e0996001f800f8009e07e6002782b68009e09aa002781c58009e02ae00278013800a60a420029824a800a60ace00298166800a604ba002982da800a60c4e002980c1800a601be05ac8013c0ae4004f075f0013c1f64004f00390013c02dc004f076502d94007e03b2001f816d8007e071a001f81e28007e07d2001f84278007e079a001f80e58007e07de001f80cc8007e0ac6001f81558007e03c6001f82ee8007e0afe001f80868007e0a5e001f82d98007e057207d8800bc1f5c002f02db000bc0f14002f0403000bc10e4002f03ed000bc0014002f056f000bc0e34002f0001000bc17bc002f03e9000bc21ac002f047b000bc11e4002f02d9000bc167c002f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1f81118007e0fae001f816d8007e078a001f82018007e07da001f80028007e0ade001f815b8007e071a001f82f78007e05b2001f823d8007e06ea001f81b48007e08f2001f84278007e0c62001f826b8007e05ae001f812a8007e08c2001f833f8007e0b16001f80038007e0176001f83768007e0d1e001f833d8007e0daa001f82218007e010e) (ReplayFast.packedGroup 1 0x7e10d6001f800b8007e03b2001f80e68007e0546001f82358007e0c5e001f83ca8007e0002001f80018007e0452))))
def a14 : List (Nat × Nat) := [(2,0xd9069415e0ad), (3,0x3641a507f038019c080030014004001f), (11,0x1b20d283c41c00ce06002bc15409e), (15,0x1b20d284041e20e0067030015e09e)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3f1001bc0004006f0003001bc088c006f0005001bc08a4006f086b001bc001c006f01ff001bc07dc006f02b7001bc11ac006f03ed001bc122c006f04a7001bc12c4006f047b001bc0da4006f0483001bc12e4006f07c3001bc18c4006f00ab001bc07ec006f0061001bc0094006f084f001bc18b4006f002b001bc007c006f02d9001bc00dc007f05b3001fc0434007f0871001fc00fc008f006f0023c022405fd003f82d9800fe02da003f81f6800fe07e2003f8245800fe003a003f81a0800fe0bb2003f8259800fe02a604a8801bc11ac006f03f1001bc0134006f009f001bc12ac0f51002b8235800ae056e002b8027800ae00fa002b82ee800ae021a002b82d9800ae0b5a002b807a800ae01ce04148012c11ac004b062d0012c18c4004b03ed0012c0fc4004b048b0012c129c004b04b10012c11ec004b03690012c120c004b00ab0012c12e4004b07c30012c0b64004b03750012c1f5c004b084f0012c0c74004b03270012c0c04004b04990012c125c004b032f0012c0c4c004b033b0012c0494004b00190012c110c004b01530012c1aec004b03410012c0624004b04b30012c1764004b04ab0012c03c4004b00fb0012c1d84004b06a50012c1ea4004b00250015c038c0cb9002780018009e056e002782358009e0002002781118009e0452002781f68009e07e2002782458009e094e002782588009e08f6002781b48009e09060027825c8009e10d6002780038009e03fe002783e18009e0c62002780558009e03f6002780308009e05b6002781c68009e08d2002780fb8009e0fae002781e28009e08060027821c8009e000a002782b78009e0bde002781f48009e05b2002781ba8009e109e0027800b8009e0b3e002782be8009e07e60027814f8009e0386002780db8009e03820027812c8009e07de002782c08009e0592002781208009e0516002781468009e0342002780298009e084a002783168009e052a00278013800ae064e002b824c800ae092e002b8197800ae0626002b819d800ae0032002b8221800ae02a6002b835d800ae0682002b80c4800ae0966002b82ec800ae0956002b807d81ea2004f02db0013c0e34004f03ed0013c1094004f02950013c18c4004f03f10013c122c004f04a70013c12c4004f047b0013c0da4004f04830013c02ac004f046b0013c12e4004f07c30013c009c005700990015c01340057009f0015c12ac0f51002781f88009e05b6002781c68009e07da002782128009e052a0027800f8009e05b20027823d8009e06ea002783eb8009e0916002782538009e0962002781b48009e09060027825c8009e0992002784278009e078a002781b38009e0c62002782d98009e0212002780878009e02da002782ec8009e003a002781a08009e0926002782598009e0fb6002782558009e0952002781ff8009e0f4e002783d48009e02a6002782408009e0cae002782658009e0832002780418009e09b6002782198009e099e002781a18009e0d4a0027809f8009e005605a0800ec18c4003b0443000ec0074004f03430013c132c004f04db02194007e01ea001f807c8007e096a001f825581ea2003b02d9000ec11ec003b0375000ec0da4003b07d7000ec213c003b0631000ec135c003b05b3000ec0444003b016d000ec060c003b05d9000ec1fc4003b015301884005e0002001780018005e0446001783eb8005e05b6001781e28005e08060017821c8005e07da001780028005e0ade001781c68005e0bde0017800e8005e04b20017800b8007e046e001f81f380fca003b02a3000ec0b6c003b07d7000ec0fb4003b03c5000ec0014003b056f000ec0e34003b0001000ec17bc003b03e9000ec11e4003b03e5000ec1594003b056d000ec09ec003b027d000ec0e6c003b039f000ec1604003b0559000ec066c0849001780008005e0006001781118005e0fae0017816d8005e078a001782018005e0872001781f68005e000a001782b78005e071a001782f78005e07d20017823c8005e04b20017811d8005e038a0017820f8005e0b02001781468005e0736001782b58005e0782001781df8156a000f00010003c000c000f02290003c088c000f07d70003c0b6c000f03c50003c100c000f04390003c11ac000f03ed0003c0014000f056f0003c0adc000f038d0003c17bc000f03e90003c21ac000f02a70003c0fc4000f048b0003c129c000f04b10003c11ec000f03690003c120c000f04b90003c0b64000f03750003c11e4000f07950003c18bc000f00170003c0734000f01d90003c1a7c000f001f0003c009c000f03e50003c072c000f03e70003c0964000f03ef0003c08ec000f01c50003c107c000f02d30003c00dc000f067f0003c1f0c000f058b0003c001c003b00bb000ec00ec003b06ed000ec1a3c003b06d5000ec0cc4003b031b000ec0cd4003b0839000ec0394003b05ad000ec041c003b00a9000e400de079a003780fe800de006e003f801c800fe0f3e003f836e800fe0796057e801cc0f1c007303c902bf400de0a5e0037829f800de0afe003782ca800de0a6a003783a6800de0746003782c48156a004f086b0013c0734004f00050013c146c004f01d90013c0a8c004f00010013c000c004f02290013c088c004f07d70013c0b6c004f03c50013c100c004f04390013c0fb4004f056f0013c0e34004f05ef0013c11e4004f03f30013c15b4004f02370013c0e2c004f039f0013c0964004f05650013c09cc004f027b0013c009c006f0029001bc1484006f074b001bc0a0c0acd002983ee800a604be002981e381652004f062f0013c1e54004f00010013c000c004f02290013c088c004f07d70013c0b6c004f03c50013c100c004f02b70013c0a9c004f03ed0013c0fc4004f048b0013c129c004f04b10013c11ec004f03690013c120c004f04b90013c213c004f052b0013c19fc004f07c30013c001c004f00bb0013c1d2c004f003b0013c1bb4004f068f0013c1b54004f02b90013c1d7c004f04750013c0cd4004f07d90013c0564004f04810013c1e840b65) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x1d81f68007607e2001d824580076094e001d82588007608f6001d81b4800760906001d825c8007610d6001d80038007603fe001d83e1800760c62001d80558007603f6001d80308007603ee001d83eb8007605b6001d81e2800760806001d80028007605b2001d81ba800760992001d842780076071a001d81b3800760c5a001d8012800760056001d800f80076006e001d8265800760606001d819680076066a001d818c800760132001d826d80076024a001d82d980076003a003f8086800fe021e003f80b6800fe0682003f8438800fe0bb2003f837b800fe0966003f8036800fe05a2003f8269800fe0956003f82d4800fe0f4e003f8159800fe016a003f8240800fe0b32003f80e5811f2006f) (ReplayFast.packedGroup 2 0x9e08d6002780868009e0306002782ee8009e00fe002783138009e062a002781988009e0cc206588012c11ac004b033d0012c0c8c004b007f0012c0394004b05dd0012c04340b59001d800180076004e001d812980076056e001d8235800760002001d8111800760452))))
def a15 : List (Nat × Nat) := [(3,0xd906941e20e0067030015e09e), (11,0xd906942000f105d02bc1560a0), (14,0xd906941e20e0067030015e07d), (15,0x33018007d0308174068018), (18,0xfe07c032018008003f01840bc05001f00f006e020), (19,0xe2e6c50b083e019c0c005d02000fe05e01f00f006e020), (20,0x8003fc1f40ee074039c1ae0a6), (28,0x1be0d70530238110087)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x56f000ec0adc003b038d000ec17bc003b0375000ec213c003b0631000ec135c003b01f1000ec07bc003b01ed000ec1afc003b0795000ec0c1c003b0313000ec0614003b017b000ec1f34003b06c5000ec117c003b006b000ec019c003b02c5000ec044c003b0117000ec1344003b05fd000ec189c003b03cd000ec06e4003b0157000ec0794003b0501000ec158c003b05cb000ec02e4003b00b7000ec066c003b003d000ec1064003b0761000ec1a94003b04bf000ec04f4003b00e3000ec028409ed0017833a8005e054e001782268005e03e2001783888005e031a001780c78005e031606c88003c21ac000f02a70003c001c002f01f3000bc07c4002f0017000ec19d4003b0711000ec0074004b018d0012c063c004b018b0364400760fae001d843580076000e001d80f88007603e6001d800b800760e22001d834a800760cea001d83ca800760c62001d81f68007607e2001d824580076094e001d82588007608f6001d81b4800760906001d80558007603da001d80f780076000a001d800180076056e001d825c8007605b2001d81ba80076109e001d826b8007605b6001d81e280076071a001d81b380076003a002581808009609320025824b80096065e002583438009608860025835f800960e2a002581a08009603020025822f800960966002582e8800960baa002582558009606f2002583d3800960bfa0025824081c02002f02db000bc0e34002f03ed000bc0004002f0421000bc21ac002f01ed000bc1004002f07d7000bc0f14002f0005000bc15bc002f05ef000bc0fa4002f0439000bc100c002f0825000bc005c004b059f0012c15f4004b03f30012c070c004b01b70012c0704004b01bf0012c0964004b03ef0012c1604004b05530012c0904004b01a102c8400760f2a001d816c8007608f6001d81ba8007606d2001d83eb80076109e001d81b38007605b6001d81e2800760ed6001d825080076098e001d83188007609ae001d81f88007607da001d8382800760e32001d8385800760096001d802280076093a001d81fb80076094a001d8240800760956001d824680076095a001d8259800760d76001d81a0800760922001d80c0800760e26084c8003c000c000f02b70003c21ac000f03ed0003c0fc4000f048b0003c129c000f04b10003c11ec000f03690003c120c000f04b90003c0b64000f03750003c1f5c000f084f0003c18c4000f04d70003c0b6c000f03c50003c0d9c000f046b0003c001c003b0705000ec18bc003b01ff000ec1f0c003b00ab000ec1cac003b0099000ec0074004b004f0012c19b4004b04c50012c1a44004b086d0012c1cc4004b004d0012c1ea4004b04b302554007607da001d81f8800760916001d8253800760962001d823d8007606d2001d8241800760972001d8435800760e0a001d83178007603fe001d83e18007603ee001d833a80076000a001d800180076056e001d816c8007606ea001d83eb80076109e001d83188007609ae001d8180800760932001d824b800760626001d803a800760d72001d80c281b6a000f046b0003c0014000f00030003c0adc000f00010003c21ac000f03ed0003c0fc4000f048b0003c129c000f04b10003c11ec000f03690003c120c000f04b90003c0b64000f03750003c1f5c000f084f0003c18c4000f04d70003c0b6c000f038d0003c088c000f02290003c001c003b01ff000ec07dc003b01fb000ec1f0c003b00ab000ec0184003b001d0012c014c004b06410012c0094004f031d0013c0c9c004f03010013c1264004f04970013c0cbc004f03370013c0c4c004f033b0013c0064004f01390013c1aec004f077f0013c061c004f01810013c026c004f01150013c174c004f05f90013c02c4004f00e10352400960c62002581f68009607e20025824580096094e002582588009608f6002581b48009609060025843580096000e002580ff80096015600258235800960972002583e18009603ee00258000800960006002581148009604460025816d800960fae002581e280096000a002582b78009605420025815b8009605b2002581b380096004a002783408009e0966002781a08009e0922002782218009e0686002782198009e09b6002782658009e00c6002780278009e0cda002780268009e098a002783d48009e0ca600278043812b2004b046b0012c0004004b00030012c088c004b02290012c0fb4004b03f10012c122c004b04a70012c12c4004b047b0012c0da4004b04830012c12e4004b086b0012c001c004b01ff0012c1f0c004b06310012c02ac004b001d0012c014c004b06410012c0adc004b01fb0012c0184004b01f70012c0b64004b03750012c1f5c004b04c90012c213c004b002b0012c013c004b00250013c009c006f05ad001bc03a4006f00e7018f400ae003a002b8001800ae056e002b8235800ae0002002b8111800ae0452002b81f6800ae07e2002b8245800ae094e002b8258800ae08f6002b81b4800ae0906002b825c800ae10d6002b8003800ae03fe002b83e1800ae0c62002b8055800ae03f6002b8030800ae03ee002b816d800ae0fae002b81e2800ae000a002b82b7800ae0542002b816c800ae06ea002b8427800ae09ae002b81c6800ae06ce002b8015800de013200378336800de009a00378262800de0f5200378284800de0ca600378255800de095a003782f0800de096600378247800de096a0037803f800de0272003781a0800de092200378221800de06860037800c800de0d76003780c3800de0efe0037808a8101a0057046b0015c0004005700030015c088c005702290015c0fb4005703f10015c122c005704a70015c12c40057047b0015c0da4005704830015c12e40057086b0015c001c005701ff0015c1f0c005706310015c02ac0057001d0015c014c005706410015c0adc005701fb0015c0184005701f70015c0b64005703750015c1f5c005704c90015c213c005700250015c009c005701030015c16cc005705ad0015c12ac005707a90015c03dc005704150015c03940651) (ReplayFast.packedGroup 3 0x1d825580076003a00258235800960f160025803a8009603ee002580fd800960d7a00258189800960d0200258183800960262002580b7800960bb6002581ad8009600fe002583d4800960c7a002581b28009602a605d8800ec0b6c003b03c5000ec0b64003b0367000ec0fb4003b03f1000ec125c003b0443000ec0d04003b04b3000ec12ac003b04a5000ec1274003b04c5000ec1e9c003b0481000ec0014003b0301000ec0004003b0003000ec001c003b021d000ec19d4003b0211000ec0c9c003b0123000ec122c003b04a7000ec12c4003b047b000ec0da4003b0483000ec12e4003b0499000ec10cc003b033b000ec1924003b0217000ec0c74003b086b000ec005c003b0705000ec1f5c003b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1d8382800760cea001d81088007605b6001d83eb8007607da001d81e280076000a001d82b7800760542001d815b8007607e2001d824580076094e001d82588007608f6001d81b4800760906001d825c8007608f2001d8427800760602001d824c80076092e001d819d80076064e001d8324800760866001d8221800760246001d81a0800760966) (ReplayFast.packedGroup 0 0x1d8435800760002001d800180076000e001d810e80076002e))))
def a16 : List (Nat × Nat) := [(3,0x1b20d2838019c0af), (11,0x6941fc0f007002fc15e081), (14,0x3641a507f038015e060)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x2b825c800ae0992002b8427800ae06ce002b8318800ae00ea002b8362800ae0266002b8098800ae02de002b8097800ae0bb6002b8012800ae0966002b825b800ae0fb6002b8255800ae0952002b8257800ae0246002b83d3800ae00fe002b82d4800ae0bae002b8240800ae0712002b820c800ae004e002b8219800ae09a6002b8323800ae0686002b81e6800ae0226002b802a800ae0146002b825d800ae027e04fa8013c136c004f063d0013c132c004f015302ec40096002e00258000800960006002580038009604360025815b8009605b20025823d8009606ea002581b4800960fae00258427800960c620025826b80096068200258398800960886002582658009606860025826d810ca003b02db000ec0e34003b0001000ec1f5c003b0007000ec1e34003b0675000ec005c003b047b000ec11e4003b0639000ec1004003b0705000ec000c003b021b000ec0b04003b03ed000ec0f14003b0005000ec15bc003b02a1000ec0b64003b0367000ec1dac003b04a1000ec131c003b03f1000ec0a6c003b067f000ec11b4003b0043000ec18ac003b0481000ec1ea4003b0653000ec1a44003b04ab000ec12cc003b0341000ec1244003b06f3000ec10dc10d10017816d8005e071a001780008005e0fae001780038005e0f1a001783828005e0cea001780018005e0436001781608005e07da001781e28005e000a001782b78005e05420017823d8005e06d2001781f88005e0ce2001783348005e08d6001783ca8005e0c56001783218005e0086001780248005e0ca6001783488005e0902001783d48005e0956001782598005e0682001782488005e0c6a001783798005e086e001784348005e032208068003c000c000f00010003c21ac000f07d70003c001c002f021d000bc1c14002f0017000ec19c4003b01ff000ec18bc08d5001780008005e0006001780038005e043a001783828005e0cea001781088005e042e0017816d8005e0fae001781f68005e078a001780028005e0ade001781508005e056e001784358005e07e2001782458005e094e001782588005e08f6001781b48005e09060017816c8005e06ea0017823c8005e109e001783188005e002e001d800e80096004a002780f88009e03de002780f68009e0e36002783ca8009e0e22002783858009e0f9a002780258009e008a0027824e8009e0ca6002782848009e094a002782558009e091a002782568009e096a002782478009e0e0e0027835d8009e02460027822f8009e03120027808b8009e0d6e05e08012c0004004b00030012c0874004b07050012c0844004b02170012c0b6c004b07d70012c0fb4004b03c50012c0014004b056f0012c0a84004b02b70012c0b64004b047b0012c0dd4004b03690012c11e4004b084f0012c0d9c004b06310012c0fc4004b046b0012c013c004b066d0012c0134004b05050012c1314004b07a90012c1614004b06910012c12ac004b04b30012c0d04004b04430012c0d0c004b072d0012c1c1c0d71) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2b81f4800ae0bde002b8002800ae0ade002b80cd800ae0b02002b8001800ae0442002b81b0800ae0ad6002b81cc800ae0b2e002b80d8800ae0516002b81b2800ae06c6002b8435800ae03f6002b80fb800ae0cea002b800b800ae08f2002b831c800ae0802002b8113800ae056e002b816c800ae06ea002b8245800ae094e002b8258800ae0906) (ReplayFast.packedGroup 1 0x7606d2001d8160800760522001d800e800ae087e002b814c800ae084a002b83ca800ae0852002b820b800ae078a))))
def a17 : List (Nat × Nat) := [(3,0xd906941c00af), (11,0xd906941fe0af), (14,0x1b20d283c01c80e105a02bc14a09104201d40dc04101a00b4042018), (18,0x1a743641a50b882bc10006e), (19,0x3a085f01fc0f504001e00ea072036017007803b)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1086 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1086 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1086 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1086 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1086 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1086 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1086 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1086 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1086 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1086 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1086 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1086 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1086 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1086 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1086 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1086 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1086 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1086 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1086 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1086 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1086 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1086 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1086 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1086 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1086 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1086 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1086 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1086 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1086 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1086 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<1086 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<1086 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<1086 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<1086 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<1086 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<1086 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<1086 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<1086 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<1086 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<1086 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<1086 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<1086 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<1086 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<1086 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<1086 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<1086 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<1086 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<1086 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<1086 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<1086 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<1086 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<1086 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<1086 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<1086 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<1086 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<1086 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<1086 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<1086 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<1086 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<1086 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<1086 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 64, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<1086 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg62 : ∀ i : Fin 64, outRef (3968+i.val)%2≠0 → outRef (3968+i.val)/2<1086 ∧ newAt (outRef (3968+i.val)/2)=(3968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg63 : ∀ i : Fin 64, outRef (4032+i.val)%2≠0 → outRef (4032+i.val)/2<1086 ∧ newAt (outRef (4032+i.val)/2)=(4032+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg64 : ∀ i : Fin 64, outRef (4096+i.val)%2≠0 → outRef (4096+i.val)/2<1086 ∧ newAt (outRef (4096+i.val)/2)=(4096+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg65 : ∀ i : Fin 64, outRef (4160+i.val)%2≠0 → outRef (4160+i.val)/2<1086 ∧ newAt (outRef (4160+i.val)/2)=(4160+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg66 : ∀ i : Fin 43, outRef (4224+i.val)%2≠0 → outRef (4224+i.val)/2<1086 ∧ newAt (outRef (4224+i.val)/2)=(4224+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<4267) : outRef i%2≠0 → outRef i/2<1086 ∧ newAt (outRef i/2)=i := by
  by_cases he0_33 : i<2112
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
            · by_cases he31_32 : i<2048
              · have h := routePg31 ⟨i-1984,by omega⟩
                rw [show 1984+(i-1984)=i by omega] at h
                exact h
              · have h := routePg32 ⟨i-2048,by omega⟩
                rw [show 2048+(i-2048)=i by omega] at h
                exact h
  · by_cases he33_50 : i<3200
    · by_cases he33_41 : i<2624
      · by_cases he33_37 : i<2368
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
      · by_cases he41_45 : i<2880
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
            · by_cases he48_49 : i<3136
              · have h := routePg48 ⟨i-3072,by omega⟩
                rw [show 3072+(i-3072)=i by omega] at h
                exact h
              · have h := routePg49 ⟨i-3136,by omega⟩
                rw [show 3136+(i-3136)=i by omega] at h
                exact h
    · by_cases he50_58 : i<3712
      · by_cases he50_54 : i<3456
        · by_cases he50_52 : i<3328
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
            · have h := routePg57 ⟨i-3648,by omega⟩
              rw [show 3648+(i-3648)=i by omega] at h
              exact h
      · by_cases he58_62 : i<3968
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
            · have h := routePg61 ⟨i-3904,by omega⟩
              rw [show 3904+(i-3904)=i by omega] at h
              exact h
        · by_cases he62_64 : i<4096
          · by_cases he62_63 : i<4032
            · have h := routePg62 ⟨i-3968,by omega⟩
              rw [show 3968+(i-3968)=i by omega] at h
              exact h
            · have h := routePg63 ⟨i-4032,by omega⟩
              rw [show 4032+(i-4032)=i by omega] at h
              exact h
          · by_cases he64_65 : i<4160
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

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<4267 → wantedMask (newAt (0+i.val))=get4 s18 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<4267 → wantedMask (newAt (64+i.val))=get4 s18 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<4267 → wantedMask (newAt (128+i.val))=get4 s18 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<4267 → wantedMask (newAt (192+i.val))=get4 s18 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<4267 → wantedMask (newAt (256+i.val))=get4 s18 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<4267 → wantedMask (newAt (320+i.val))=get4 s18 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<4267 → wantedMask (newAt (384+i.val))=get4 s18 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<4267 → wantedMask (newAt (448+i.val))=get4 s18 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<4267 → wantedMask (newAt (512+i.val))=get4 s18 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<4267 → wantedMask (newAt (576+i.val))=get4 s18 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<4267 → wantedMask (newAt (640+i.val))=get4 s18 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<4267 → wantedMask (newAt (704+i.val))=get4 s18 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<4267 → wantedMask (newAt (768+i.val))=get4 s18 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<4267 → wantedMask (newAt (832+i.val))=get4 s18 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<4267 → wantedMask (newAt (896+i.val))=get4 s18 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<4267 → wantedMask (newAt (960+i.val))=get4 s18 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 62, newAt (1024+i.val)<4267 → wantedMask (newAt (1024+i.val))=get4 s18 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1086) : newAt i<4267 → wantedMask (newAt i)=get4 s18 i := by
  by_cases he0_8 : i<512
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

end C6NextNew
open Replay ReplayFast C6NextNew
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
