import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
  let v : Nat := (if page < 11 then (if page < 5 then (if page < 2 then (if page < 1 then 0x10f46ac10dc4461ac04391b9443c1aac3d5179c6e619703bd16dc65916586b11a986580d8055219546510c983160c706053d08f2f14a0f2e0e343d0109c2f20e2c2d60f302dd3cb444a10983b30ed41040ebc359019434f09a4266050013c03a00e703980b602c40b002bc045010003f else 0x20085ec247859816747d41670f9a3e54f863db8f643d5cf493cdc452114c45d117c8270f703d71ffc3db0f688a20e703a00e6c7cf223c7cd0ce07cb1fe03360cd48191f243321fd4f6d3d8cf483cd8f3504501111f6407901e07a001d479a3da8f453ccc71f13b06361b286f93dcc43a) else (if page < 3 then 0x3120ab230fcc1f2f38bd62aa8bcb2a90b701d808d6235c9551d888d81dbc9563e9cfa43e78f723d347213ea0fa63e8cf893d98f5a3ce86ed22a08aa248cfa53e88f391af8893225490b3e84f9b3ce062f19146422114917190c927245464424c8916249482f20c483220b883017a85ef else (if page < 4 then 0x36bce00390cc913668c8f37d8df4324cd9831bcd8437f8d7f3860c6d3604dfa35a4c4937bcd661984de83764c173708d7936a8dc32f6cbdd3584bd7350cb7f3500b413658b403648b3d3644b0834dcabc3590abb3574ab93570d4514dcd3b3034c662fc4cad2fcccc82fdcb383218ab4 else 0x389ce293ba0f0f3758951252494a25a896e25d496b25c897825e896d25d0dda25ec97725e4dcf374cdd03748db63b00f0d3c74d873aa0d8a3a9cf1332f4ebd3a94ea431d4ea33b38c3030a4ea230b0eb83a7cc2e3b04ea13ad8ac23a2ccf41de47751dd877b32c0cb536cccaf3908cb2))) else (if page < 8 then (if page < 6 then 0x14c0de01934d34145c9c726ec9ae269499024e492a249091923e08e123108b3227c89721548391f8c7a91c9c7001bbc6d01b00679192462717cc5be156850b11ac3dd0f143a10da03400a7015704580c401ece7039d0f0139d4f0239d8f033c98f273bf8f283970e4f3940f213898ee5 else (if page < 7 then 0x21ec80e203080820147eb1fa87bb1ec06db1b686d91b606d71b506d31b446a11a6c69417385ca17245c717185c5170858015f857b15e857715bc55d0fe03f10fb83e30f882c00af82bd0ae82b80ad82b00abc2aa0a8c9af269c99a26208cf22088101fb07be1b706a216084030b1865d else 0x2a40a712990a522a6c65f16e85bd1f8855615647a814d48f50f047df1f783c2228c7dd22843640d948901e8c87e21e887822a489421e4672195065202e038e0d4c0b40f4c3920e1c10e041c10503f80f903b006801200423f18fc53f04fc02698998265898726188cd23288c8220487f)) else (if page < 9 then 0x160c6c20680b942720bb21308e1d382893139e09f93680eb33c80d9e35bcd523a18d513540e843c30f09314ce943148ee20004c513b80ede37fcdec3524dea37a4cb62de8b7932b8cac2ddcc8b3220b042c08c4030f8a7032c4a5e31b0a5d3180b3a2cc0b202ad4ab32ab0aa92a98a97 else (if page < 10 then 0x24fca3e27e858e2550d2827fca8b3830a2f2d449f72804a3b25f027a1a5cfc727f4cec27f07f23b0cceb33a898c3b10efc2884a2428e8a13263426a09a06770084a141e10bc53494d12345cd1a1b04d2b34a4db8161cd191f54cfe033837c2218cff3950b0137786ad34a8e0101e869f else 0x23508d521a081420547c21a942d00b44e6d21d8fb200bc0d635c4de11f0481339fc66f050c7582808a0a2824a06279cd2624f493b28709e92ee09e334782f43474ae02d9ccba2678c5505eca7b31e8884112442f1b78b2e296481c1134d132568ea6161837d38b459b23f41803f08400)))) else (if page < 17 then (if page < 14 then (if page < 12 then 0x363474f1d5c7512d64b5634c4c590290c4236f4cd93b68c5b2a30cc42a1085a216086016a053e0d300d7048c11f048008a02340db037c0d800d098026048ff23a88e923bc3790f283850e18fc42234fc31ec47c31fccfbd1fd06a41b7cfbc199cfba19985843ee45d23ee0fb43c90953 else (if page < 13 then 0x2bb4b573988e6431f8c9f30d0c382b38d582fa874e1d40ad934bc0c639e8ae72ba40d32d6c64e2e6cbb929f80a22bacb642d88b4c2b28514343c5ad36f81381458d5a2ed8d56399ce632e58c372b84c362b50d013410d0238b8e2f3954ec92d4ce593bd07442f90eeb34cc5431454c7c else 0x3fca0c28341103328ccc2904a192ee8aa229085fe2adccf11db0b502ea0ba3092c09601f8b351b186c41b1c5f5122848104a08ad1bd46f71bd88b4120023004a4220093c25506b007d020c07c06841a41c40713131c83b1318119272850c02506c32bc8e663914cf93af074d30e4e88)) else (if page < 15 then 0x28e06171be84fa221c9ac26801861cc47330b048c71ce072c021072d17dc11727a07bc0b141b0016c9eb27d89c9274c3ef2844d10160480a276c2cd0b389ec290c0ee0b0865e1d189e40e54aec28a89b2020431d27b8a0b28d8a2b27c09e228489d826cca470b2c9d01cfc9432c54405 else (if page < 16 then 0x1ca4cd00be025f20ccb6b2bd8867210421a08388892ea49262ae084b334c56d0ab85c039b89181c446870a004640a0483f099c33a11389523484d1513144ef2eb4170335c1b206a4ba52b98aee3c1c55b1bc8c0821402a8142041c347c21908a06950cecd2413dc70510a04501158989 else 0xeb03aa228086d0e9caa326a0e603670c9a326c8ac2cecc8d32eced53b50ed62c64b183abcca33290edd38e4e3a3b98eb03b60e4c392c83a0a2c5041c5492821cc870196cd620974cf03710f11378c79e0a3068f2eb0d160a587200a5c3140a243f4348c29e0a347b405e44711170560))) else (if page < 20 then (if page < 18 then 0x336cccb1a2ca1634146341a28bf90a4c6810dd44982a8416627c48fc39f8e0f26d0c5727bc9da0fa0e6108609d128f49ea277096527b42c3348086e27c8cf7102cd1c1028234182093a28f093c32a452f28cc8f9272c5e924f840c28fca17383867c16248342810e3b1cc098a3eb0ee7 else (if page < 19 then 0x22e87281a18187064cccf333443605b472b28d0d183450d1b373817e2710db2270cf102f5095c35347430800e48107c88b22c8eea3934e222c5c9501fbc1761fb88b13a1ca000a9c95d016895e06942cf05f446327306191ea86840acca3027e02bc1ef47b61a346801a2075f1418685 else 0x2d5467e1d680221a40816192ce190fc04f33444dfc287ca2c0e0ca272798fab28a06dd064475628982d2054015121d0a2919ece0b230c96228383f920909d928202a412a46070d5c8370b4cf2b07a41e7074c4551074420349c48912e0d220660213096c1f107e822d03d42b7056c820)) else (if page < 21 then 0x2b4018503c4e21129c8c608300f32584ce83a707a212fcfbf3ef8fbb3edcd2e1d4c6e0113049b38fc4942d3c448139c67809ecd2d34b0406102040721580ca15b0251243c33f085406105e0a69112c5011740e1e1f4ca792e98a562970a5a09f8a680224a7409707371cbca6319fc9d2 else (if page < 22 then 0x17d8cf337ec5fa06344bc05d44cd1cec29412d4dd53a749de106c86b2f001f325988e821bc4d312e437b129844231c4901280c76b27947241c889e005fcca225c04de0958b5c12f421c29202e40ca8a49073c0b926649c02364325191c64628d474b2134fb516fce1c0dd84470590734 else 0x3f2c94f0c1c3061230195181850a3ecc30f26e859e29a87262b4c04c1ce87391c6473d02a89b511eca051c6c1c007b40a722202140834bf605e811a12903e51c682161c945ff28745fc)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 11 then (if page < 5 then (if page < 2 then (if page < 1 then 0x3f7008d1ca471e0698fdc3f70fdc1c7c18713b8fdc1cd4d343f7051b057c2d91ab0f1c141c16b1cb44331a18fdc1cb024509b0fdc23a8739091824b3f70fdc1130fdc11284263f7067e3f70fdc3f70fdc08542f13f70fdc2588fdc3f7051a03c44493f701683f70fdc000044f00046b3 else 0x1464fdc1cdc7ed3f707363f70fdc1cbcfdc2158fdc2fb8fdc3f70fdc3f70fdc3f707283f707203f70e2c03a4a09212c73c39b073b3f70fdc3f705a30fa8fdc09406f21ce897023d026705d8fdc3f707331ce0fdc0f9846337f8264114019121887cb1cfcfdc3f70fdc3f70fdc1134fdc) else (if page < 3 then 0x1cc0eda3f709da3c78ca03f709db0be072b3f70fdc3f70fdc1268fdc1d6871d1d0cfdc1c9c73113f8fdc3f70fdc3f70dd337405712dac7321c70fdc3f70fdc3f70fdc26bc7223f708bb093c854175cfdc1d80fdc3f70fdc03acfdc3f70a1a27a0fdc03b09712138fdc3f70fdc15fcfdc else (if page < 4 then 0x3f702c8225c2d13f70a613f70fdc2390fdc086c74a1d4474c3f70fdc3f70a203f70b6c3f70fdc2874fdc22f0fdc3f707d525783f83f70fdc3f70fdc18d0fdc3f7020c3f70fdc3f70fdc3f70e5a1d18fdc3f70fdc27c0fdc3f702cb1cd06773f70fdc3f70fdc3f7019e3750eb925a0db6 else 0x3f70fdc38949f83f702c733dca0e3f70fdc3f70fdc3f70fdc33ecfdc3f709d43f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc28c8fdc34dca6d3f70fdc1cf4fdc3f70a181bc4a1b287cfdc2888fdc3170fdc3f70ed31cb8fdc08a4fdc3f70fdc3f70fdc1424fdc3f70fdc3f70fdc))) else (if page < 8 then (if page < 6 then 0x3f70fdc3f709e927d0fdc27f0a083f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70a113f70fdc3f70fdc3f70a3e2810a2c2940fdc3f70fdc3f70fdc2850fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70a023f702d33f702d43f70fdc28cc3ee3f70fdc3f70fdc3f70e27 else (if page < 7 then 0x3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc288cfdc3f70fdc3f70fdc2e08fdc3f70fdc3f70a4e3f70fdc3f70fdc3f70fdc2088b0e274895c2568fdc3f70fdc3f70fdc3f70fdc3f70fdc285cfdc3f70fdc3f70fdc3f70a0a3f70fdc3f70fdc3f70fdc3f70dc0 else 0x3f70e6e2f6cbe33f70dc628c0a2f3b0cea5281c8903f2cfdc3f2437c202c7dc3f70fdc1a98fdc3f704093f70fdc3f70fdc3f70fdc3f70fdc3f7040b3f7040a3f70fdc3f70fdc0b5482e3f707c928a8a2b3f70618399cfdc3f70fdc2814fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70a0d)) else (if page < 9 then 0x16387d63f70a64284cfdc3f70fdc29b8fdc28e4a191f0868d33e0fdc0a4c2903f702d80a68fdc3f70e160ae495b3f70fdc3f70a543050fdc27c429d25647cf27f895d3f70fdc3f7088927acfdc3f70fdc3f70a633f70fdc0a204730a187cd3f704663f70fdc3f70ea12b74fdc3f70fdc else (if page < 10 then 0x2600dd133f0fdc3f70dc50ab8fdc05d48ce233ce6f2884ec72928fdc107cfdc1d14807016483825fc5ed27245343f70fdc3f70cc43f70fdc3f70c783f704653f70a0c3f7050b39a084d3728a16261c77827ecde73f70de92894fdc05f0a0f3f70fdc3f70fdc27b067a0b08a150b24fdc else 0x3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70b6a2a649f32df83ef13d4d5429443863f70a472818a483f70fdc291814c05344e83f7067c3f70e133f70fdc3f70fdc260cfdc3f70a310fe4fdc3f70fdc27e4fdc28a4fdc3f7080c)))) else (if page < 17 then (if page < 14 then (if page < 12 then 0x3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc else (if page < 13 then 0x3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc258cfdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc else 0x3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f702c13f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc)) else (if page < 15 then 0x3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc else (if page < 16 then 0x3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc else 0x3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc))) else (if page < 20 then (if page < 18 then 0x3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc else (if page < 19 then 0x3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc else 0x3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc)) else (if page < 21 then 0x3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc else (if page < 22 then 0x3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc else 0x3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 11 then (if page < 5 then (if page < 2 then (if page < 1 then (0x1fc07e03b00fff01f80ec06ff80ec06e01ffe04101f807ff810407e0378203f01b807ff810407e03b8203f01d807e080fc076037fa04101e8077e810407a02dfe07b01f80efd80fc076033fc07603300dfe03b01980aff01e80ec067e4082039014ff03b80fc06f0407e03901bf701f80dc067f80dc066017fc06e033013fe03901b80cecc06e035019f102080c4023c4062029008f101880b4023c4082031017cbc23f2d088ed01e80b404b29088e102080840338408202100ee1020808403f8404201f008e1010807c0330807c032011c202100f8076100f80740231f088ff02f80fc03f0407e02100ffe02100f806ff01d807c0376c03e01b005db00f8074037f80dc03e017ae01f00b801eb807c0320179e02f008803e7807c02200f9a02d0088036d00e804401b3402200d005da011006802fa011006802e480a403200992029008802648064022009a4032011004c9014802400f48044012007c8044012007,0xb0d0adf0ab10a840a560a2809fa09cc099e09700942091408e608b8088b085e0831080307d507a70779074c071f06f206c3069506670639060b05f505df05b1059b056d053f051104e304b50488045a042d041703e903bb038e03610333030502d802aa027c024e022001f201c50197016a013e011000e200b400870059002c0000) else (0x1f40e206d026f1036819405bf40e206d035f10348124053e40e2069014f903881a4093c40d2067014d8429f610a6d8428361097d8425b61094d8423f61088df02d813c03f840be04f00fe102f815c03f840be05b00fe102f816c09ff40c205d00ee102e813403bf40c205d026fd02e816c03b840ba05b00efd03081740b7e40b204900cf90308164033840b204900cf90308164093e40c205902be102c815c093c40c2051008f10308144093c40c2051026f1028813c023840a204f008f1030814409fc40a204f024d10278134023840a204f026d3c25f4f096d3c23f4f088d342236c09e04b005cf026812c0176c09e04d025e7027811c00f5c09e047003e702b813c08f3c092047003e7027812408f41097d0423f41088e0820408203fc102080fc0438204101f80c70408203f01ce0810407e03d9f84cff80fc06e01f,0x9ed09bf099109630935090708d908ab0895087f08690853083d0827081107fb07cd079f07710743071506e706b9068b065d062f060105d305a505770549051b04ed04bf049104630435040703d903ab037d034f03390323030d02f702e102b302850257022901fb01cd019f0171015b0145012f010000d100a200730044002e0000)) else (if page < 3 then (0x6b82dc13e097d704f825c10fae0b704c825fc41a20b1048e8828412208fcf057827c11f9e0af047821ebc13e091047d7824411e087cd056824411b020710308106040f2071030c081f40e20618103e81e40e30207f0308106040fe071030c081fc0f20418103f81e40e37f0b8dfc2c37f0a7dfc25f7f08fff03b81bc07f7d0bcdf42e37d0b0df42837d096df42537d088ff03d81ac077fc0f606b02dff03e81ec0b7fc0fa07b035de42e3790b0de4223fc0ee06701bff03b819c0affc0f207702bff03c81dc0cf710b0dc429f71088dc010007103701b00d00500187882040e2031f103881a4063e20710348147c4102071034f881c40da031f104081c40dbe207103681a7c40e206f018f882040e206ff103881bc0d3e207103781b7f81bc0ce04ffe06f035813ff81c40de04fe206f033813f881bc0d604fe206d02680b7e81c40da02d,0xa2309f409c5099609670938090908da08ab087c084d081e07ef07c0079107620733070406d506bf06a90693067d066706390623060d05f705e105cb05b5059f05710543051504e704d104bb04a504770449041b03ed03d703c103ab0347031802e902ba028b025c022d01fe01cf01a001710142011400e600b8008a005c002e0000) else (if page < 4 then (0x1820bd05d82b70417a0bb05afe83ec17a0bbfb05d82ac137f60bb05982aeec1660ab04dfd82fc1760b3fb05e82ec1677a0bb059826ef41760b3055fc8304172099f906082e4153f20c105c82d7041720b5054fc83041720b7c105c82dc133820b905b82a7041720b705afb82dc1660a7b7059829c12fee0b905b82cee416e0b3053db82d4166033bb05b82d4167010788304163e20b10578247c41820b1057f882c415e0a9f105882bc15be20ef05882bfbc15e0a7047f782bc15608fef05782ac14f5e0ab053823ef41620ad052de82b415608dbd05682ac14bd60af055822fac1760af055dd82bc15608beb05782b41575e0ad055822eec15e0ad055d882a414a089b9054829c14bce0af053821f9c16e0af053db82bc14e087e705782a414f5e0a9053821edc15e0a9053f282d415a0a5e5054829404bca0ad0548297841820a1048f08304142099c10508264123c20c105082770414209d048f0830414209fc1050827c1237609f04d822eec13e09d04deb82dc12e087,0xbc10b920b630b340b050ad60aa70a780a490a1a09eb09bc098d095e092f090008d108a208730844081507e607b707880759072906fa06cb069c066d063e060f05e005b105820553052404f504c6049704680439040a03db03ac037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000) else (0x3e41ee0e705bff83e41ee0b7ff07c83dc1affa0f907a8396000f107703b01d00d00584001e20ee07603a01a0070f107703b01d00d005801c2000f107603a01a00b00387883441620718083c41620718083c41a2071f107482c40e3e20e906881c6020f107481c6020f107681c7c41de0b1038f883bc1a2071f107783441630107883bc0e3e20ef07481c7c41de0ed038f883bc19e0afff07883bc15fe20ef07382bfc41de0eb057f883b419a0adfd07883b419bfa0f10768397f41e20ed075f883a41920a9f907883a4193e20e907382a7c41d20e7064fc83c41d20e7fd070837413bfa0e106e8337e41c20d9064fc83641ae0c9e106c835c133c20d906b8326020f10708347c41c20d1048f88344192091f10708344193e20d10668247c41c20d1066f8834419a0c9f1068833c123e20e1068833fc41a20cf064f8834419e0cdd7067831c10fae0cf064831e000c105f02f01700b00504041820a1020e082e4142041c105e8284083820bd05c8107f417a0ad04efe830417a09dfd06082f415b820bd0568277f41820bd05de082f417609d,0xc8e0c5f0c300c010bd20b7b0b240ace0a770a480a1809e809b9098a095a092a08fb08cc089d086d083e080f07e007b107820753072406f506c6069706680639060a05db05ac057d054e051f04f004c1049204620433040403d503a603770348031902ea02bb028c025d022e01d701a701780149011a00eb00bc008d005e002f0000)))) else (if page < 8 then (if page < 6 then (0x1e20c105281c4082025d982cb66032d282934a024808207fc0fffa07dfb03dfb81dfbc0dfda06deb035f481a7940cbc2061df02fee8177640b3ae057d1028e7813f2c0978e047bf01fde80f6ec07772039b701bda80d6c40635e02fad016d580ae9c04f420219f00fce80766c037320199700bc880463c01f1a00d8b005c480261c00f0107883841830107c83c41830107c83c41c30107e83c41830107e83c41c30107f83c41830107f83c41c30107f83e41e30107f83f41e3fe0fb07b837e020ff07d83dff41ea0dd05eff83ec1d60bbff07e83ec177fe0fd07d83affc1ee0d705bff83dc1ce0d7,0x73d06f406de06c806b2069c06860671065c06470632061d060805f305de05c905b4059f058a05750560054b05360521050c04f704e204cd04b804a3048e04790464044f043a0425041003fb03e603d103bc03a70392037d03680353033e032902f902c9029902690239020901d901a90179014a011a00eb00bc008d005e002f0000) else (if page < 7 then (0x1c006002aff03380fc04ef806701e009dc00ce030013b380aa04efe06601f8099f80cc03e0133f819007e024660320098048fe05d01f8075f80ba03e00ebe017407801d5d01cc075c00ba03000eae80aa03ace05d0138075900ba02400ebf816c07e01b7002d80c0036ce05b013806dfc0ac03f00b3801580600165601540599c0ac02700b33015804c0166402b009002cba05600e8059fc0a803f00a3e01500780147002a00c0028a802a80a33815004e0145d02a0074028ac05400b00513c05500f67027809c01ecc04f013003d5809e016007aa013c02800f7f02400fc010f804801e0021200730087002400c00109002a80433812004e0085d0240074010b604800d80215009001400427812001e0087f02140fdf808503e7c02140f10a073e00428182140ab9c085027660214099900850245d02140756c08501b5402140513c08500f480214021e20c105981c4082033,0xa950a730a440a1509e609c4099509660937090808d908aa087b0859082a080807d907aa077b074c071d06ee06bf069d066e063f061005e105b2058305540532050304d404a504830454042503f603c7039803690347031802f602c702980269023a020b01e901c701a50190016e01590137011500f300d100af008d006b00490000) else (0x23c112087c5042d282162410b16087e6033d604b015fb03580afd81ac0979c08e027ee067013f7033811fa819404bd40da065b604b00dfb02d812ef816c097740b601bf605d02ddd02d812ef81740b75c08e017b205700bf702c815ec815c08fd40ab740ab640abcc0b7cc0af6c0abd407a035ea035019f2035019d900c8026c808403364032017c805c013a8077500cf40332c05600b9601b005d601b005cb007802f600f005cb006802e3805c00f1c012007b802400fc58e07c08ddfb10d63ac0d3bfc0fc03f01f3f81f007e03c7e03e00f8078fe03f01cff00f8073fe07001f80c1f00e003c0183800e6060fe03f0157e00f0055,0x7aa07880773075e07490734072006ff06de06bd069c067b065a0639061805f705d605b50594057305520531051004ef04ce04ad049904850471045d04490435041403f303d303b2039103700351033e032b031902f802d702b70296027702560235021401f501dd01c501ad019501660137010800e600c400950066004400220000))) else (if page < 9 then (0xd982d4150028bc02000f206802a80e23c05e010007c0340160075f028013e09a04b023a881140860425f02c015e0aa053023ac0080030816c0b00500106cc1760b7d282d7a11c5c1d40e603f81c40dfd00d8068032418c0c4af051024411e084fb07582afec1d60cbfb07783afb41d60abf7073829fd41ca0a5f50728317b41ca0a5e90728297a41ca0c5eb072f38397dc1ae097f706b831f7c1ae097f706f835f7c1ae0c7d906b825fdc1b20d7df06c835fd41720b5f505a82ced41660a5bd05a82cee416a0b3dd05e82777413a08dbd04e82377414209dbd05082768413a08ddd04e826e8413a09bb904c822684132089b904c825e84132097b5042da82767410b6a09999042ce8266ac13608b9b047822e3c11a08bc704b821e9c12e087c7047821e9c11e08797047821e9c112087,0x9800950090608af0866083707ee07970774075e070506bc0680065e063c061a05f805d605b405920570054e052c0517050204e004be049c047a04580436041403f203d003ae038c036a03480326030402e202c0029e027c025a0238021601f401d201b0019b01860171015c01470132011000ee00cc00aa00880066004400220000) else (if page < 10 then (0x10007e83c41dc0e406802c014408403867832c1920c705102133c1440910478212e008003881b80d804d02480c0053ea0f103a81c7c41da0e6066828b3c15e0a20478213dc1900c70436230d982d6000e1068030417c0b404f8213401820af051028012208ca204f824411e084de05f028814009f04b0244109a507883a41920ac05102134a0f1038d54027807c01f6c05a02b00dba01c0f3c14409f0478213fc1be09faf051027c11e084afe0cc02670837c19fc20df04fef833c13ff80f507202d00e9fe0df067ff83841bf6809c04c0213041680a104f8213841820b40508213041680a10488213f01f00f505a01d2aa00bc02200faa801f008803ed515fc13809801ad54005001b841680a10488213660f10608107b81a00cf065031811de20ea0748324145e20ed07302b4145de0e406782bc145fe0ef07202bc1457804001e40ec0680308124071fe0f10778390145e20ef072033c145a507282b7101680a7c41de0e4057828be01500710348126000e106e035c1a00a08d016807401c00d802ad415fc038018afe0558003dc1c20d70680282000fd07a03b01b80bcbe05c02dc1640a604f0260113be0d705f02e016e0b2d980ec06fd40e6072028b660bb05ad380dc05e028013c0940078003d01d80dc05e02d80f8036,0xed10e530e0a0dce0d5d0d2e0cf20cb60c870c620bfe0ba80b6c0b090ab20a8f0a5d0a2e0a1609da09b8097c09570935091308f108b5089308710842080607ca078e0752072006ee06af068a064e061e05d50599055d052104e504810445040903e603c6038a034e030402ba02880270022601dc01790130010d00de00bb00640000) else (0xe046ed07001837783800c1ac41ac05602a6b034d833809da7419c04ecbe0c802462305b00dab51554120010afc0900086c83480c0d8869b02a57e2aad54043021000d55011408400557f0d282b0151740b605a02cebf83200915fc19c04ee40640316cc076035fe06602b00fc011006e001034017c0b6058028814009f04b8244109a00c805f02d01600af051027c122084d005a02c01520a204f8244109680a104f8244109c20be05d82d014409f0470213fc1f60f7072032c1450007883b81c80d006682c01440840384001e20ee06803241600a204201c3fc1e20e106482d0122084ee07202f816e0b0057828811c084ee05b82c015e0aa0476f02f816e0b4051028013e08e0427f83c41c80e105f02dc14569804201f008c001fe0ee072037817c0b70517c83c416e0b00548298111ae0be051028013e0970470236000e106f03601a009dd983e01740b603c6941380988803c41780b00428140060029010004401d5fc10b7c0bc05d82c815409ad282b0150055c461b302080fc03f6980c202100fd7f05d00ebb81820bb05802bc11c08be00508278120085e004801c40a204fc005a80fc03fa507203041620af0517f0380180081038f48394193888150028b4c01c00c4001f20f60740360171a40ca029e8471707281a80cd698aa81100388140052020008803b771ac67810201e,0xf8c0f5a0f350f030ed10eac0e870e620e300e0b0de80dc30dab0d790d470d150ce60cc10c9c0c7a0c580c0f0bfa0b7d0b000a9d0a6109fe09b5093708c60870080007b7074706f106bf065b060505a20558051b04f8046d0455040c03dc039d036b034602f002b40278024901ff01c301a1017c0157010d00ec00ad003a00220000))))) else (if page < 17 then (if page < 14 then (if page < 12 then (0xfa05f02f01760b20554001780b805802800810005f02f01700b002040017c0bc0580280081d80bc05802b414808cbc05802b41540a40467602f01600ad0550293e01720b605a02a0131720a704802240114409f04e826c12ffc0ef072833815d820bf05a02cc13ffc0f807b83981adc00d906b0320131cc0d6067031c10dfc0e006f833813dac09e04c025c10d1b03901680ac0548681c80b405602a52c0e405a02b0152c20ea03d01b80d806b02500aa820e603b01b80d0067023009af20d603b01780b0057023005a7011405c02500f005402000e806801c00c005df413805c01e008003a01a00644413805c01e008003a01a00647c13805c01e008003a01a00644413005801c008003201600458413005801c00800320160044b411404a015006801c00c005d3c11404a015006801c00c005c4411404a015006801c00c005c4410c046013005801c008003f6a3a081cba181cba11c5c1d40e6035019ba11c0c1d40e40350193a11c0c1cc0e403301938b1bb41c8064b5457f04e0260038018b4c09c00e5a82bf8260031698130018e286edddc6c506b015b761b1739833019004c02469c339832009197c19804cd3865fd3867306601332f188416c036c460ba01d65e311dfb05a00d31117ef1117e4168034bf45d105400a2fd174efd174415802cbf05d1b4c57fd203c348070,0xf780f2f0ee50e9b0e510e080dbf0d760d2d0cf10cb50c790c3d0c010bc50b890b4d0b110ad40a970a5a09f60992092e0897083307cf076b070706a3063f05db0577051304ee04d6048a043e03f203c00374034f031d02f802e002ae029602570225020001e801b60184015f01470122010a00d800a6008e005c0044002c00160000) else (if page < 13 then (0x3a01b00d00648318111d80b005682a814808cff07d03d81dc0de05f4001fe0fa077037817df40be05e02ec15409afc05e82e81680ac04e5f02e016e0b2053025bd817c0b805b82c812da00b0050024411c088f605f02e016e0b20536002c415c0ac0540242f81780b805802800810005f02e01600a00205c02c01520a60520223a01700b005482981490c02600b003800d0057603701a00cd0650313601a00c90630310111d00d80648318188088a501a80b404c025802bb01780b005682a81193203900e806c034019ef02f814009f04d023bb817c0b005782a811d9c09e048023c114086c805402401120860047403601a00c90620223b01b80d00668328119d80dc068033418808cd0058028012208e0466802c012208e0460222d01580a80528288049c80b405602a014a0a2ea05d02b015608a0157f03bc1d40e606702bb3015809c0468228019c80b40560294144024f607703a01ce0c60537702f81600af053023bb817c0b005782a814d0007f83e81ec0ee05f4001fe0f6077037817dbc0be04f826812c08ef605f02e016e0a604b7402e01600a90530223d817c0b7059029812db00b8050026412c0888003841b80d80680282000e106f03701b00a08003841bc0d80680282000f907b03d01b00b88003e41ec0f407402e2000fd07d03b01b80bc8003841bc0dc06c0343701780a004e82681190007e83e81e80ec05e4001fa0fa07a03b01b90005f02e016009d02070028413c09c04c0242000f907b03d01d00d8f407603a01ca0c40527302d81500a7043009b901680a80528288049f40be05d82c815409a,0x1252120911c01177112d10e4109b105210090fc00f770f2e0ee50e9b0e520e090dbf0d760d2d0ce40c9a0c510c070bbe0b750b2c0ae30a9a0a510a0809bf0976092d08e4089b0852080907c00777072e06e5069b0651060805bf0576052d04e4049a0450040603bc0372032802de0295024b020101b7016e012400db009200490000) else (0x14c03601700a004d007802f4a0e105f028813e09104277038419e0a204f82441094e03701780a004f023002e000ff077039016e0a204fc001fe0ee07202ec14409ff107202d01620af0528213c41c80b40588294122084f1077030416e0af055023bb81820b705802bc11c087f107203041680b10528213b81820bb05782b411c02eee05f02dc1600af04f821e000c105d82dc16a0b00507883041740b405981c4083a00b005782881400910464001c20d006082f813e08e8003fc1dc0be050027c11d4e02f014009e04a023003a5006801c00c00520260044400a00300088038018008d006682c014009f048822ef008003c81d80e805801c5e010007903b01a00b0038bc02000f207603a01a00713e03f010007e03a01b00ba800c004000f807803001050018008001e00e00600209601b007803001680900197c04001f40f40740360172f808003e81e80d805c01e5f010007d03d01d00d803cbe02000fa07a03a01700797e04001fc0f4076037017a800c001f00f00700300104b80dc03e01800bc05400e9601b007803001680a80192e03700f806002f013003a9c06e02f014009e0460075380dc05e028013c09400e8f017807c02000f806801d10028008002200e006002220050018008002200e00444006002000880380180088f017804001f00d005801d1e02f00f804001f00b003afc08003f81d80dc05e01f5f810007f03d01b80bc03eb002000c205e02e01400416004001840bc05c02c0142c008003081780b00500104400a0030010004401c00cee05f02c015e0a604302125006801c00c00520260124a00d003801800a4048008bc02000f20740340160071920b4051024411a089ff07b03c41dc0e105f7f83f41dc0e105f02effc1c20dc0680304141fa0f107083781b00cd8002f016e0b00500103d81bc0d806b831812ddc0de068033c1940c6,0x154514ee1497144113ea1393133c12e61290123a11e4118e113810e2108b10350fdf0f880f310eda0e830e2c0dd60d7f0d280cd10c7a0c230bcc0b750b1e0ac70a700a1909c2096b091408bd0866080f07b80761070a06b3065c060505ae0557050004a9045203fb03a4034e02f702a00249020001b7016e012500dc009200490000))) else (if page < 15 then (0x4001fa0e106f03401680a004269b07203380e206f03200bee815807d02080f6e8069413c041010da602af4107e01f3a083e00f1698aa811002800c005a020008803a000fd07c836017a0b405602a41440a004201f00f00408003f41f20ec05f82d01660b0056828814008403e01033c1980c905a02c015a0a2050824411c0880420043f41f00f107203841a00c105c82881320840380182000f907602fc1780b405982c015a0a204882100810007f83f41f20f105a028810807e03e01e00e2040c105402400d005002080fc05202600880380110007f83f41f60f907882d014408403f01c4081fe0ee06f030417c0ba057828413608e02080bbc412007103780f005a02a010004401c00ce4068033c1920ba05782b01560a20470213a01a00c906202c01440a00488220108048e806683241820b405802a414409104200433810006e03081780b6050027808003600ece04801b80bc05002780c0040017008801fb81c80de068033c1600af0510238109c20d006482c015a0a204c824411e084d006402c01560a8051024411c08604276038419a0c905a02c01440910460213b81a00cf05f028813e08e042013803de20d006483101600a90510280122084f107703a417c0bb05802bc1520a50517703a01820b705802bc15208f04200a3c41c20cf05a0288122084038813bc419e0b405682881400910470213401680b005682881400910470043401920b4058028814009104700434a0f107202f81680af0510238109dc0be05c02dc1640b00578298109b80bc04f02680a8034011007002fc419a0c1051027c12208c0420043c41c80b405982a014a08403880ce000be05982c01560a70510280081a506f02f81440a004f82381097804001e40ec06803080dc033e20ea072834019a0c90630223c41dc0e106782d014409f0427f83c41c80e105d82bc14407e88018409e03000c804401c008a603300e205c026812805a011ee06f034019e0c90510238109bc0be05b82d014409f0488212000e106f03401920b40500213b81a00cf05f02d814409f0427703781a00cf066828811c084ee06f034019e0a204d8238109a00b405782b41440a00488213fc16e0b4051027c12208e0427f83c41c80e105f02ec14407eff07703a01ce0b705802bc109a00b0051028013e0910460043341680a2050024411a0890424001b20be05c02d01600840204001e20ee06683241600a20387603a81a00ce066831011808a8003841a00c105f027c11c01e,0x1c3b1bd71b7e1b421b031aeb1ac61aa11a2e197c18ca1826178216dd163815a11509147213e8135e12d4124a11c0113610b9103c0fbf0f420ec50e480dcb0d4e0cde0c6e0bfe0b8e0b1d0aad0a3e09ce095e08ed0889082507c2075f06fc0698063405d1056e050a04a7044403e1037e031b02b8025501f2018f012b00c700640000) else (if page < 16 then (0xc465a606082c014007f03d81dc0c205d02a01340817e0b405982bc13fac4b4c55404001b80c2054028013c06002d0100047a01c5cd8a5540a701b80da05e028013c01dd00e2e071037813eb01560a10480236a014e0a104802275881680ac054ce04801c40c2051d6217f04001b80c2054028013c04000ed6208003f81b80c2054028013c07c0200076ee36281680ada507082f813e08ecc05601f40e206de4067832c18e0a2043e70320120071028e941c20be057827f660a801d00d8051b304800e806c010d982b00740360166941fa0e106f0340183f00c805401c40d37e05b02000fe07d03c81b80bc03ed983f00f803a01b56a057024003e00fd360ce03f817c03f5a819c09000f803f3812007102a81473803e011007e703300e2051008ff030017403f00ff801c2000ff07e83b81c80de05f028a000ff07e83d41c80be05d82dc15e0a2b001f40c205e02c01400416980c2041010c001fe0e406f034019e0a204755408f81b807c02f01480940400110076941c20c1057827f771b1422208003701840bc050027808003a00eddc6c508882000dc06102f014009e02000c803b4a0e105982bc13e08e8003f81f20e406c03241700b60548223a01c80d80648318111b30d283e01ea0e4d28154058028be02000fa06c02f816c079a508003841bc0c905002474e838019c071028da804f02400c20210085d00d28278120021b002000fa06102d814004001f8003fc1c80de068033c17c0a2d621600a702000dc06102a014009e0200075540d984b815806e01f00c005e02c014803b8019c0b6038814406dc00ce0388144023fe0fb07b839018e0a2b4c09002080875885f810007f03b01b80a804f01f5a8048010404201fd6205f02a013c03fbb8d8a05f027807f4a073,0x1434138d135112aa121d11de11a21166113410f810780feb0fb90f7c0f400ef70ebb0e7e0e410e040dc70d7d0d410cd00c930c540c150bd60b9a0b6b0b2f0af30ade0a7a09fc09a50973090f088f085207b8071e06d40656060d05d005a0054904f204b30467042803c4036002d3024601fd01c10178014600d30094005500160000) else (0x17d06b81e80bc05c02d81280356106b81e80bc05c02d8128035bb8d8a0d702d6b106b81680a91106b81e80bc05c02d8128035dc0ea06f035c19e08e043fe83e41b80d906b03041780b905a02cc14407c8003fc1ec0ee06b02fb5c19c0cb055ef8358137f60d604deb016f5817609b045eb02ec13e09be106e835813bfa0e106e835b7c1ba0d6fb06e835b5c17409c04d822b5c13c09c04d822b7c1ac0cbe006e835c19809cfc06e835c19809cff07e83ec1adf80fb075035c175fc0fb075035c175fc0fc07d83a81aff60d6065fd837c1adfe0fb06b02eff41f60d605dd8010006102f01540a1a5057027812002f007da60480184043d043661a50bf03f01f008003f81b80bc03ecbe0fc06601c40dba7419c07f02f81535883f80e406102f8152f808003e81b00b803f01d80ce000ff077037817c0b405982ac14fd08d625540a703940dc05e02a014009e00ed284001f20c105f02cc1600a08003fc1f20cf05f02d01660afc441a5072c001fe0f9077037817c0b4059eee36295500d604f025811eb5033812002f007e230d980e806d0007f839019e0be051023bfc1c80e106082dc15e0a2ad40ae048013c01f978c420ba05b010407f5f812004f007d5409402dc15e0a704201a00700300148046b5024009e02f007e70278120071028807bfc1fa0fb072033c18e0a2d2833815c09e007e702e813c03a007e7306703200fe05f0245a8088014009a030014808002200ecbc6212d305001800bf05782000600290106b103f817c0a801fd28394058028,0x1189112510c1108f105d0ff90fa30f0c0ec20e930e710e4f0e3a0e0b0ddc0dad0d7e0d5c0d3a0cfe0cc20ca00c640c280bf90bbd0b810b450b230b010ad20aa30a590a0f09dd0950091108d20886082207b1072406c0065c063705d3057a053b050904b2045c041d03d1039f031202d3028a023401f701bb016f00fc006f00300000)))) else (if page < 20 then (if page < 18 then (0x1a5067830416609f8003fc1e20e405b828813f0007f83b81c80a204f80e806de20e406f033c14a0a204882130017a0ba05a02b0143b305d01c4074036018ecc10a03a01b6802d01600a9051027c123888afc0d005a02c01520a2042013c01fb30670138074036c440c001a007003188c36612f06002000fe06e02f00c0041e20ee05a02cc15e0ad04f823810f10038812405201d008803bc41c80de067833414408e04274038a83940d4066cc06403172f18843660ba05b6cc1fc0ba05b01fbc41d40e907203801b20a204c7883b81bc0cf064828811c084f106782d01520a2050024411c084ff05d82c013c041018807a000ff07d03b81ba0bed6214104001b80c2054028013c04000eec06e034019a0b0051028012208c0427703781a00cf06682bc144084ee072032c17c0b0057828811c084d006683241600a2050024411c084f107703a41be0d006783341920a204701c6000f107703a01a00cf06683241600a20470213401920c105a02c014409104702100210007f83901a00cf05f028b5883b81d80df068033c19a0c9051024410807b02e8153b81c80de068033c14408e0424001fe0f107703841a00c105f0282bf827803dfe0f1072038417c0b4059828b4a09e00f742381955025c0b405282100dc03e01800bc05a00eba21a502080c405fe20ee074034019e0cd06482c014408e04201c34a0f1072033c17c0af0510212000f1072033c19a0b005102100e10007e03e41e80f1070837c1b00d005802b41540a20500276000f907a83c41c80c105f82e41680b30528288108040012e941fa0f807883901c20d006082b41440a00425d10d281974a0e406682c015e0a20500244110084cbe0f007203801a20ce06082f81680b005782b01520a50510244112084034810005b0007883b81c80e106682c014408403862204f007bc41dc0de06783341920a204277037819e0c9051024410969816b88c366035b405602a014a0a201680a74d83f815c0a803f01bc09f7c0bc05b828814009f04e8268122084fc07d83b41ae0bae6040d62073bf61a5fe07e03ec1de0d7,0x17d11794173d16d91676162d15e315b3155d14dd14a0146113e11371131a12b712781256121711da1177111410a4104e10040f840f070ea40e340dc40d3a0ca20c250bce0b1a0ab70a460a2109be099b08f408b5081e07ba0749068a05cb0533050e04900381030302de027b0225020d01e80192013900bc0080006c0054003c0000) else (if page < 19 then (0x36283f81c00ce039017f4a03fd983e00f003a01b5a62aa04400a0041016808002200eb4c1a508803940a0030010004401da5080030417c0b305802b813f0007f83c41c80bb051027f660fe07e01f007e03600fda60b081780a0030010007c02200ee821a5078839014409104202040fe0610206942000e406082f81600a20500212000ff078839019e0af0514001fe0ee07203781680b3057828a000ff07703901bc0be05a02cc145a508003c41c80d006782bf2f96a02200f106880c0052020008803b661a5078830417c0b0040c001fa0f407883701780add986941e20e506082f8160081ba21a5072e942000e106f030417c0b305802b013e08fe820fc07c02040e30007c83941b00b8052c0017c0bc0580264081d08d625540a701b80c8054028013c03e00e8003f41f40f406e03041776982c00cc05102000fa06102f014004001fcbe0e006601740adc081c00d706602880bb0007e83e41ec0f10728362000ff07b03b81bc0bb8003fc1dc0de06b830416f0007e83b01ca0dc052824011a08a8003c41dc0ec07283400e1a701980a202669c310832016c071034010406002f014808002200ee506603001740b60510133f01c00d706602880f805de506c034019a0c90637703a01bc0d0067832418c0c4051023c109a405a028813c0900308084021e20ee06783341940c9058028811c08904201c75895a81fc0ae04802000dc04101800a404001f008001e000f1077033c19a0c9058028811c084038d5409701b807c030017806c02e00ec440a204800434e19ccb4c11007f039019e0cc05082100fc05101800a404001100769b07f03f00f805f00ffb83c41c80de06c034019e0c905b0288110084e060fe07201c80de064017e7308003c41c80d005a02bc14a07002601236605101d00da000e106803341920c105a02c01440a004882100900108003841a00c905a027c109e20d006683101600ad051028012208f0427883a01c20dc06c03401920b405102801220870388043c41dc0e8072834019e0cd06482881220840247883bc1a00cf066832414409104201c4091b305a80e806db30640120074036d983f80fc03a01b7f03c41dc0e406802c014408404081c00c2041ba01a5072034019e0a204f0210043b30700180074036,0x19ca197e1968192b18b8184517e1178a173316c0163315c2156b14fa1489143213b2135b130412a0127b11f011b11167111d109010390fac0f6d0f210eca0e800e290db80d610d2f0c880c320bdc0b930b090aa50a0e095a08cf085c082a074f0703066c06130586055604a4044d03c30312027b01f101c10184014700b0003d0000) else (0x3c41cc0dc06783341940a20467702c015e0ad0470100074036d90102d00e803600d00365e0d980e806dac019c04eb905b02cc0650007f83b81bc0c105f02ec16fdc0d0067830414409f042013803d88816a0a204e02400820218003d81e20ee074034019a0c605802981450007c83a01ca0d805c02d77817c0bb05b82bc14e0a204f8258109dc0de068033c18c0a204f8212e902d414407d03081740ac018cbe1a406082ec16e0b5055028813e084c105d82dc1680a204f8238109b20d2f7039017c0b705802bc14409f0427202dc15e0ab0538288075888aa811007603a01820b50580140060020008803b4810005f02d4160040ee05f02c015e0aa051027c109888120010d38673078834419e02d006e9c33983c41c20d101680375883f81c005f02a67830416e0b4051027c109978c421b301ae5e31086cc16bb141fc0e0067017e000ff07883b81d80e806f031017c0b4052028814009f04e0260114086038e5e31086902000ff077028813e09104265e31086902000ff077038013e091030007b5883800be054027e5e31086902000ff077027c12208e04265e31086901740a104f8244109a507282440a00200086941ca0d006702b81220410106941ca04101880bf4a17e04001fc0dc05e02a806c02fc0c34a0e405701bc09fa50788304162010d283ff58969823c0e001f008003e00ed625a608f018407c02000f803b58969823c04f01f008003e00ed8a0e002f813c03fac42c008003081700a002000fe5f0b003801980c804001e40a002000fff83f41ec0f1072038419e0cc05150018007901f00f0060020d625a60b002000fa061028013c041fe0fd07883901bc0be0516942200e502801040400110076941fc0d0057024410006e027810404000ed6214e03d81dc0dc05e02a014009e00ed626230d986941fa0e0068030016009104001fc0dc05e02a013c04001f0076b10d9869423c05e02a008003e00ed9869425c0e4037010405e0290075380dc06b02f014009e00e005e9425c0b104f024009e010d284b812006e01800bc02000ece60cc06402400a204f,0x17ce176b170816f216b716851660163115cd155d15041479142213a5134212dc125c11f911e31173111d1076102c0fc90fa40f4b0ef20eb30e5d0e2b0df90dba0cc70c470bba0b7b0afb0a950a4b09e709aa093908ed08b0089a083407ce0768072906c3064305d3057c050904b3044f03c40344024f01dc016b010700b0004c0000))) else (if page < 21 then (0x1e20e106082c012208e0445a82aa044013809802800c005a020008803a2005001800b4040011007002e000ff077039c1ac0c105bd800e206102f015c09204101069d06f81c40de060cbe57e08803c41c20d102800c004000e8882000c205702800ec04001f007002fc41b80cd06502140e3fe0f607883b818209ff1072837019a0ca064e9c07883941b00cd033813c08f6004001840aa05001069ace5882d5d1e5e070828408197817403acbc07f01f807e000f207403401840b605802800e00410007f83f41dc0ec05f02f017797cb4c57e08803841a205002780c0041a00b0051028013e0910466cc1fc04101f807f11028812004101a0086bf86cc144035ce02a807c01f748b520a2ba05a70515d22d3828813c01eba00a204f007ad4828813c01ee406a03301900b405602a5602380d803001700557f051024411408901a00a29c0ce03901b80bc054027813409200ec104281a3fc1f20c90608214023a40b005380c205e02b814009e04a010003a5006801c00dc060029008801eaa04400a004d01800a40400110077c83a01820b005482171181fc07e01fc105782140c2021fd06082c010a02cff07e83c41dc0de05f02df0015e0850340127f41f20e5042c001fe0ee073037817c0b4059827c11db307703781ae0c7057827c11c085cf057824410b820af04f824410b60091042807c01fb308003fc1d20e605f02ec15e0a9042d540b081a00b005002480c00400110047c03a01c00d006482172f955029c0e8068031011006e02f01500a004f0076802d01600a90488238108040e6072033c17c0af05402100e2040c440a2042f7033c1740af0560100074036f106783041680af0510244118084,0x135913031276121211bb115711181098101a0fd10f880f3f0ed90e8f0e840e790e6e0e630e5b0e290e040dd20d550cf10c710c1b0bde0b920b600b310b0c0ae70aa80a760a4409ef09a7094e08d008ae086507da0776070306ba0688064c061005ba057e054f04d10460043103f503b9033b02bb027201cb016800f800d300700000) else (if page < 22 then (0x3b815c03e0177e83c41820be05c02d41600a0df06082f81760b705adf82b813e04f0175a82aa044016a05002480c00400110076b10b0040418208003081780a8050010554088014006002d014808002200ecbe160070034412208002f01400410007c830417c0bb05a02c014008402057e07883341820b4058021009e00fe8465f2bf04001dc0e507003241820b4058021010006e02b01500a004f0104001e20ee07283341920b0e807283601ac0d00670334193e20cd05a02c014009104702135885801fe0fb05d82000c2054028008003fac41fe0f705b81840b20548003fc1e20d006782f811d88c10007f03701840bc054028008003e00ef106f033c1940c604701c7a11c0c0d40660326230d9858410007f03e81e40ec06e03401840bc054e846b104001fc0fa07903881bc0c205e02a008358858010007d03c81840bc0540280082d402d4038018d6216004001f40e206102f01500920410106230d985f810007f03e81ec0ee06e02a00f803f0007c83d81d00e10608267a11d04e2e0fc07a82d00fe07b03a019a000e106f83401980c90500264122084c105b02d0166071020e082f41720b705a02cc14009f04702131184001600a004f827413607f01fe2308003c41820b4058028013e09904702100fe07101ff883241820b40488238109100388124052020008803a000fd07a03b01c00cc05e0273e01ea0f107202d00e3a50a004001fa0f907883bc1c80e106b834019c0cd064830016208403e01800414e03881b80bc05b027813401de20e505e02d41600ad04665f0b003f81a20cf04001500a0020d3a1110700338100071037015004000ec461a407f83c41c20cf05782134a11f04201500a2031017808003e011ae02a80c4023a508003f41f20f107203841820b004274235896980dc064028013c07c02000f803b4e06cc19009000e0027fc1f20e106b82d016608403c6ef07f8300108081ed674107882d0108081038818711030416c0af03880d8062011c105782b4152031ae05602a00e20318003c41c20d006782bc1400848003041780b405802bc140040cbe57e08003c41c00d006082c00e2051c4457fc440ac01a00b3fc1e20ee06783041760b7c4403400e0062e816c04101f807eaa04400a0030014808003a0110074001820b505802bc0fc040,0x1a321a0319a01957191b189b181b17a8173516b71644154f14f81495143213a5134c12f51268121211d3112c109210120fe00f530eb90e620de20d640d1b0c9e0c2b0b770b210aca0a660a1d091d08b9086307f00770070a068c065d05df0552050604a3046403fe0398035c032002bc025801d801c0018e0138010600ca00570000) else (0xe847032aa069425c0ef070837c18e0b4058829413808d042020408203e01800bc01dfa0ec07203841b80d006483040e197cb4c11f07e83b01c80e1066832c1920ae0380144040011cbe5a608f83901800ae04001c00bc0510100046d306942800c004001e40a203e0180082e8869423e0ae02880c004001100769412004101880bf11838018009e010d6b9e030808402388c15c08503ff082140d2029c105b82a410b5c03fd806082dc14009904b0222c206e02f014009e030010004401c0078002f81680b005682801080408002f81680b00548280108040f905a02c014008402000fe000f905f02d01600a00420102aa05380dc05e028013c01c00d004f4107f01fa800c004000d40660300106f034017c0b6058028013e0910427f83b81c20c105e82d010804001fe9d31104001c00ce060828010006e02000fc074036010007c01dac4aa816106702000e406e03081500a004f010007c01d69810006102f014006002000f804401c00d004e2202aeb12aa02000f206e03081780a8050027812404000ee8465f2aa06cc1e20e907282000dc06102f015009e03a01b008001da00c105f02d01600a004f82472f96a02200ec07283701a008c0388140060029010004401da741c00ce04001c40dc054018008002200e0066b12d306902c010007f82d010808003081780a80500278100041fe0e1068030416809e037013c07e03c01c00c003dfe0ee070830416e0b4042010007fd08d62554072838010007d03c81b80c2054028013c04000eff07703841820a004880feb805dfe0f1067830417c0910426702b80dc02e,0x1254114510d510140f7a0efa0e870e4a0e0b0e000dd10d9f0d700d410d2c0cd60c580bf40b900b3a0ad60a630a3e09e7097709070839078506eb06d3062c055104ee042d039302c5022101b100f0009a0085002f0000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1450 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<4043 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1.c6MidBank) i else 0x400000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000004000000000000000800280000080001200201000201200000000000000024001800000004000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<4044 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<4044 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<4044 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<4044 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<4044 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<4044 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<4044 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<4044 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<4044 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<4044 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<4044 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<4044 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<4044 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<4044 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<4044 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<4044 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<4044 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<4044 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<4044 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<4044 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<4044 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val)<4044 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 42, refAt (1408+i.val)<4044 ∧ rawSeed (1408+i.val)=rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1450) : refAt i<4044 ∧ rawSeed i=rootMask (refAt i) := by
  by_cases he0_11 : i<704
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
    · by_cases he5_8 : i<512
      · by_cases he5_6 : i<384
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
      · by_cases he8_9 : i<576
        · have h := seedPg8 ⟨i-512,by omega⟩
          rw [show 512+(i-512)=i by omega] at h
          exact h
        · by_cases he9_10 : i<640
          · have h := seedPg9 ⟨i-576,by omega⟩
            rw [show 576+(i-576)=i by omega] at h
            exact h
          · have h := seedPg10 ⟨i-640,by omega⟩
            rw [show 640+(i-640)=i by omega] at h
            exact h
  · by_cases he11_17 : i<1088
    · by_cases he11_14 : i<896
      · by_cases he11_12 : i<768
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
    · by_cases he17_20 : i<1280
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
      · by_cases he20_21 : i<1344
        · have h := seedPg20 ⟨i-1280,by omega⟩
          rw [show 1280+(i-1280)=i by omega] at h
          exact h
        · by_cases he21_22 : i<1408
          · have h := seedPg21 ⟨i-1344,by omega⟩
            rw [show 1344+(i-1344)=i by omega] at h
            exact h
          · have h := seedPg22 ⟨i-1408,by omega⟩
            rw [show 1408+(i-1408)=i by omega] at h
            exact h
theorem seedOk (f : Nat → Bool) (h : ∀ j<4044, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1450) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<4044, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1450
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9590023c290c008f04590023c2774008f02fd0023c1e04008f05bb0023c0fec008f09a90023c25f4008f046f0023c1f04008f02eb0023c0974008f01c50023c18ec008f0b050023c17ac008f066b0023c15f4008f04bd0023c23fc008f083d0023c22cc008f09a70023c011c037707b500ddc22c4100101a9817c806a608ba01a98229806a613ba01a9817e806a6135201a98247806a60c2201a980f9806a6109a085c80afc297402bf058100afc128402bf02f700afc0be402bf019700afc158c02bf095900afc290c02bf02d700afc1f0402bf057700afc02dc02bf056f00afc26ac02bf01cd00afc155402bf07b904d9402460aea0091816b802460b020091817c8024607f6009184d48024608de009183e0802460532009180488057e08ae015f849e8057e0c76015f81388057e096a015f83d08057e039a015f8269817aa01230a5d0048c2994012305810048c11bc012302d70048c0be4012303fb0048c15d4012307c10048c0a64012309150048c22cc012309a90048c1674012303950048c140c012303990048c137401230b290048c220c0123058b0048c2914012309dd0048c25f40123009100afc0afc02bf02c300afc1bcc02bf06f100afc1bac02bf0b0500afc20fc02bf055500afc1e1c02bf00b100afc15dc02bf07cd00afc26b402bf098b00afc1a9402bf06af00afc024c02bf049300afc15a4124d00b1852e802c60f8200b1814c802c60b0200b1817c802c607f600b184ee802c609a600b18251802c604ea00b18272802c6095e00b18121802c6037600b183d3802c612ba00b18308802c610c200b18232802c6042e06808049c297401270a650049c0554012700930058c1604016302f90058c1f04016303fb0058c11bc016302d70058c1674016302bf0058c1bc4016308830058c162c01630a450058c0a64016309150058c22cc016306eb0058c1554016307870058c1bcc01630b050058c20fc016302c30058c0b84016302f10058c26a4016303950058c140c016303990058c137401630b290058c27740163097d0058c15dc016307cd0058c262c016306a50058c1abc016303290058c26bc016300b100afc057c0353059f00d4c0e040353023900d4c08dc0353024300d4c1a1c0353062100d4c09d403530ab500d4c211c0353061700d4c0b34035301bb00d4c1aec0353052500d4c23dc035302c900d4c06a408c7047103d540afe14ca02bf852e80afe0b0202bf823780afe05f202bf81fd80afe0f8202bf814c80afe122a02bf845980afe135202bf81ca80afe0a0602bf81cc80afe09ba02bf859480afe13ba02bf84be80afe0a8a02bf813880afe041602bf817580afe094602bf824e80afe09ca02bf825780afe048602bf858080afe0aee02bf83e680afe101a02bf815f8118e08c6052d83d3814b60ee6052d84d1814b61316052d8308814b61486052d858d814b60f4a052d8103814b60aaa052d84c4814b602be052d8457823a201230a5d0048c16040123046f0048c0b5c012302f90048c0fec012305750048c1f04012302990048c2454012309a90048c1674012303950048c140c012303990048c137401230b290048c27740123097d0048c011c012300910296c19240a5b052d03bfc1aa40eff054503bfc09c40eff02eb03bfc128c0eff049d03bfc13940eff04af03bfc090c0eff0b0103bfc15dc0eff080d03bfc118c0eff07a703bfc1dcc0eff061103bfc0b340eff020703bfc26640eff055503bfc2d1c0eff015f04c841aa614ba06a982c081aa605f206a981fd81aa6135206a983c081aa608de06a983e081aa6058606a9837981aa60de206a9858281aa60ade06a9841f81aa6130606a982c281aa6123a06a984508290a0a5b05810296c11bc0a5b02f90296c0fec0a5b07c10296c0a640a5b09150296c0ae40a5b077f0296c134c0a5b05770296c082c0a5b06f104c24082e14ba020b82c08082e05f2020b81fd8082e0f82020b814c8082e08de020b815c8082e0efe020b848a8082e1166020b84418082e0b16020b85228082e13ba020b82a28082e04e2020b82728082e095e020b81218082e08c6020b83d38082e1146020b83088082e0c1e020b82aa8082e0416052d811c814b60f0e052d8563814b20c930a5d0324c16040c93046f0324c0b5c0c9302f90324c0fec0c9305750324c1f040c9302990324c24540c9308b30324c220c0c93058b0324c29140c9302ad0324c18ec0c9306490354c0ae40d5307870354c15540d5306eb0354c2a940d5302710354c228c09c9063b83e0818ee0532063b82c0818ee1352063b817c818ee05ee063b8228818ee08a6063b8250818ee032e063b822b818ee127a063b8138818ee038a063b831d81aa60cd606a9826981f5a0c930a5d0324c16040c93046f0324c0b5c0c9302f90324c0fec0c9305750324c1f040c9302990324c24540c9308b30324c19240d5302c30354c15140d5302eb0354c128c0d53049d0354c2c040d530aa705544192614ba06498156819260b02064982378192605ae0649817c8192607f6064982ba819260f820649814c81926122a064984d4819260b3a064981ca819260a06064981cc8192609ba06498594819260122064984be819260c9206a9805881aa60aee06a9826981aa6094606a984b181aa60fae06a9857f81aa604ea06a9841f81aa60aaa06a9812181aa6169206a983b981aa6148606a980af82d2a0c930a630324c29740c9302ad0324c16040c93046f0324c0b5c0c9302f90324c0fec0c9305750324c1f040c9302990324c24540c9308b30324c26a40c93059d0324c0e540c9305030324c0e640c9304dd0324c2ca40c9300470324c00bc0c9307810324c16ec0c93097d0324c246c0c93059f0324c2c140c93083f0324c08e40c930b490324c290c0c9305850324c1ddc0c9305690324c200c0c930b4f0324c19240d5302a90354c1aa4169b02a505a6c2d44169b055505a6c2d3416a7015f05a9c1dcc16a7023705a9c090c16a7068705a9c188416a7067f05a9c09d416a7027105a9c10ac16a5) (ReplayFast.packedGroup 3 0x59500f9c167403e7039500f9c140c03e7039900f9c137403e70b2900f9c128403e702f700f9c0be403e7019700f9c149403e709dd00f9c0bf403e707c100f9c087c03e708ff00f9c2abc03e7057d00f9c058c0aa901bb852e806ee094201bb817b806ee05f201bb80cb806ee0ac601bb82b7806ee135201bb8414806ee0b2a01bb82ce806ee072a01bb8281806ee073201bb826e806ee165201bb82b4806ee0a4a01bb84ac806ee148601bb84ee806ee116601bb83cd806ee097601bb8401806ee131601bb8017825da008f0a5d0023c1604008f04a10023c0bdc008f02f90023c065c008f05630023c15bc008f02c30023c20a4008f05950023c1674008f03950023c140c008f03990023c15a4008f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x59d0086c0e54021b05030086c0e64021b04dd0086c2ca4021b039b0086c1284021b02f70086c0be4021b01970086c158c021b05690086c1494021b09590086c290c021b07810086c16ec021b09770086c038c021b00a70086c07cc021b05770086c042c021b083704174042e0216010d80868141a03e702d700f9c160403e709a900f9c20a403e7) (ReplayFast.packedGroup 0 0x21b0a5d0086c0b5c021b05810086c26a4021b08290086c1654021b))))
def a0 : List (Nat × Nat) := [(35,0x1fa0ef07282c4120070), (72,0x197c1fa0ec07081c00a2048), (73,0x32f84bc23c0fd07603901c20ce06481c00dc051), (88,0xfd07603901c20d00678324162070), (133,0xe8471707281fc0de04f), (134,0x72834413e070018008002200e), (175,0x1a741ca0ce05881c00c2051), (212,0x6942000fd076039417e0bc), (221,0x34a0e504f02400a0030), (249,0x5801ca0d1067827c0e0020), (261,0xfd07603901c20d006482c00e0021), (797,0x3f41d80e50708340120070), (852,0x1c0c25c0e405882780e0010)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x19783e98065e0406077480bcc297402f30b3f05024057e14ba015f84fd8057e05fa015f83288057e0e5e063280a9c1ee402a7077700a9c165402a7057500a9c167c02a707ff00a9c1a7402a703b900a9c031402a705ab00a9c07ac0ee50047852e8011e072a004784428011e0b76004782bb8011e0a06004781cc8011e0736004780858011e09ba004782c08011e0f820047817b8011e05f2004782378011e12fa004784ee8011e1052004782508011e12b2004780cb8011e05fa004782ca8011e1486004782b18011e0a4a004782b48011e106e004780238054e055a015380a98057e05ae015f80bc8057e045a015f81158057e044e015f84da8057e105e015f82be8057e0aea015f82cf8057e0572015f82908057e0f72015f80788057e02ae015f851f8057e0aaa015f82f48057e12b6015f83c48057e0d42015f83ff8057e0d3a015f80628057e0ee6015f814f820b202a70a5d00a9c011c02a7058100a9c128402a702f700a9c0be402a7019700a9c149402a7083700a9c256402a70a4300a9c20a402a709dd00a9c25f402a707c100a9c0e5402a7088500a9c16ec02a7057700a9c140c02a7039900a9c0e6c02a7010b00a9c137402a702f300a9c043402a702f500a9c071402a7057d00a9c02bc02a708b300a9c148402a709a500a9c2b7402a7015300afc057c039f078900e7c1a84039f0acd00e7c1dd4039f029b04c6402be14ba00af8156802be0b0200af84ac802be148600af84ee802be05fa00af817c802be07f600af8237802be0f8200af82a6802be015e01cf84da8073e0f7201cf82aa8073e135601cf82f482c52015f0a5d0057c1604015f02f90057c0fec015f04e90057c11bc015f054d0057c20a4015f05950057c1f04015f05770057c057c015f00af00e7c2b940b3d01c5852e8071605ea01c582508071605ee01c5817c80716032e01c582b1807160ad201c582928071613ba01c5817e8071607f601c584ac8071612fa01c5823780716110a01c582dd807160a0601c581cc80716073601c580858071609ba01c5814c80716054201c5814e807160aaa01c5841d8071602a601c580aa80716016e01c58274807160dfa01c583d68071615f201c584d880716116201c583c982002016f09dd005bc22cc016f077904c54011e14ba004782c08011e09420047817b8011e05f2004780cb8011e0a4a0047841b8011e0ac6004784ac8011e14860047822c8011e13ba004784be8011e0f82004781ca8011e110a004782dd8011e0aee004782818011e0732004781cd8011e02160047826e8011e05e6004781718011e0ade00478023802de116600b783cd802de131600b78551802de02a600b7816b802de016e01c582be807160c7601c580868071605ea01c5814e820ea021b05810086c0be4021b04570086c1164021b07c10086c09c4021b093d0086c07140bd50047852e8011e0b02004782508011e05ee0047817c8011e032e004782b18011e0ade004782928011e106e004782b48011e12b2004785218011e13ba0047817e8011e12fa004782378011e0f82004781ca8011e110a004782dd8011e0aee004782818011e0732004781cd8011e0216004780238043605ae010d841780436014e010d805680436021a01cf81618073e039e01f384c9807ce0aaa01f382f4807ce12be01f383f5807ce0afa01f38268807ce045e01f384ab81f9a039f09dd00e7c0bf4039f046f00e7c20f4039f078b00e7c15f4039f055500e7c08bc039f07b300e7c17a412e9010d852e804360b02010d82508043605ee010d817c80436032e010d82b1804360ade010d84ac804361486010d81fd8043613ba010d84be8043608de010d81cc80436021a01cf841e8073e0f1601cf82be8073e0aaa01cf83d98073e160a01cf84588073e0f2608008023c2974008f05810023c2564008f0a430023c2774008f02fd0023c0be4008f03fb0023c11bc008f07c10023c0e54008f05030023c011c039f083d00e7c1e2c039f057d00e7c1554039f02a100e7c17a409d9004782c08011e09420047817b8011e05f2004780cb8011e0ac6004782b78011e0a4a004784ee8011e05fa0047822b8011e08b2004784be8011e08de004783e08011e072a004784428011e0b76004782bb8011e0a06004781cc8011e0736004780858011e05e6004780238073e0bd601cf80e28073e0ffa01cf81388073e0fbe01cf817a8073e0afa01cf805b81faa008f05810023c1284008f02f70023c0be4008f01970023c1494008f09dd0023c0bf4008f04570023c1164008f097d0023c11bc008f07c10023c0e54008f08850023c16ec008f05770023c140c008f03990023c0e6c008f010b0023c09d4008f02730023c0bd4008f01cf0023c19ac008f07fd0023c1f7c008f057d0023c057c0fd5001b852e8006e008e001b82c08006e0942001b817b8006e05f2001b80cb8006e0ac6001b82b78006e0586001b84d48006e1052001b82ca8006e0b3a001b81ca8006e0a06001b81cc8006e09ba001b85948006e0736001b82b48006e0a4a001b84ac8006e1486001b822b8006e08b2001b83c08006e0b76001b81fd8006e13ba001b84be8006e08de001b83e08006e04ea001b816b8006e0376001b80b18006e107a001b83c58006e0afa001b82aa8006e0e4e001b81148006e044a001b80e58006e0aee001b841b8006e0aea001b82cf8006e160a001b800d807ce021601f3851a807ce015a01f38458807ce0f26080080b1c297402c7058100b1c0b5c02c701bb00b1c128402c702f700b1c0be402c7019700b1c158c02c7056f00b1c26a402c7082900b1c165402c7059d00b1c0e5402c7050300b1c0e6402c704dd00b1c2ca402c7056900b1c117402c7045900b1c277402c702fd00b1c0fec02c7097d00b1c11bc02c707c100b1c043402c702ab00b1c205c02c704bd00b1c15dc02c70b0500b1c087c02c7021b00b1c133c02c708ff00b1c07cc02c707fd00b1c15f402c7055500b1c03b402c7072d00b1c058c042f06cb010bc0b34042f048f010bc10bc1571) (ReplayFast.packedGroup 3 0x1410099c04cc0a0d0197852f8065e082e0197820d8065e110a019782dd8065e02b2019780ab8065e1082019784178065e0f2a019782b48065e007a0197801f816c202b7055500adc27ec02b702fd00adc056c032f05e900cbc10e4032f043702fe4056e13f6015b817e8056e0aaa015b80b88056e09c6015b84ea8056e0cce015b82fc8056e162a015b812f8056e0456015b81138056e02be015b859c8056e02f2015b80cb8056e1662015b85998056e165a015b85618056e02b601c583ea80716152a01c582b080716024a01c58101807160fca077480b8c297402e3017100e2c05e409d1019782fc8065e0cce019784fd8065e05fa019780af8065e02f2019785968065e1586019783b98065e0ac2))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x3d83ca800f60ad2003d801e800fe007e0141852480506092a014182c9805060b160a448099c140c026703990099c0e6c026708850099c16ec026705970099c15cc0267) (ReplayFast.packedGroup 0 0x3d852e800f6110a003d82dd800f602b2003d80ab800f6032e003d8420800f6105e))))
def a1 : List (Nat × Nat) := [(13,0x2000fd07282c4120070), (30,0x35886cc2fe0e504001b80c205e028013c08200e), (35,0xd3a0e506701fc0e000e), (87,0x34e83941a00ce04f82440e0061), (91,0x6b12e8069423c09e02f015008200e), (134,0x2000fe072834019c070), (153,0x358988c1ca0ba05b01fc0f6077), (169,0xe826232d305801980c806082e41600a004001fc0f607703081780a0021), (173,0xe8210007882c014009f04882000fe07103701780a0040), (175,0x8003b817c0b0057828011c040), (177,0x8003f41ca0d104801c0060020), (184,0x4f824411e07f), (188,0x2b810a07f), (203,0x35885fc1ca0b504001b80c205e028013c08200e)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f380e5807ce05fa01f3817d807ce110a01f38281807ce073201f3826e807ce0b7a01f38249807ce079a01f381e5807ce079201f3809f807ce04a601f38179807ce0b0201f38167807ce03e6021b80988086e0ac2021b80308086e00ce021b81418086e1282021b85858086e0c5e021b816f8086e0996021b82258086e0f3e021b82be8086e148e021b854d8086e0d3a021b809b8086e01c6021b80a58086e0d7e021b83ba8086e0ec2021b81c08086e03f6021b82fd8086e0c52021b81038086e0336021b81a98086e0686021b83338085e0ad20217815c8085e0982021782b78085e00960af280fdc0b2403f701df00fdc11f403f700f701a1407ce14ba01f384be807ce0b0601f3859c807ce0aaa01f380e5807ce05fa01f3817d807ce0b2a01f382ce807ce072a01f38281807ce073201f3826e807ce079a01f381e4807ce04a601f382c0807ce059e01f38165807ce104201f3802c807ce00a601f380f9807ee0cf201fb8413807ee050e01fb80f8807ee03ee01fb81c0807ee12aa01fb8548807ee0ca201fb8369807ee057201fb8260807ee098601fb8279807ee026e01fb83e4807ee14ce057c80f9c25f403e7058300f9c2ce403e7055500f9c072c03e7039500f9c221403e7050300f9c0e6403e704dd00f9c16f403e703cd00f9c0f2c03e703c900f9c094c03e7058100f9c0b3c03e702df00f9c132403e704cb00f9c112403e7079f00f9c15f403e7062f00f9c2a6c03e7069d00f9c0bbc03e7028700f9c07c403e701f700f9c052c03e7077500f9c254403e70a9100f9c1b1403e704c700f9c0ba403e7010100f9c10ac03e7065701a9407ae072a01eb8281807ae073201eb826e807ae039e01eb80e2807ae05b201eb83f8807ae067601eb81e6807ae079601eb84be807ae0b0601eb859c807ae027e01eb8129807ae0b0201eb8167807ae13f601eb82b6807ae025a01eb8046807ae00ea01eb8042807ae026201eb826f807ae050601eb84f8807ae151201eb8346807ae0c5e01eb816f807ae0f3e01eb82be807ae05de01eb8143807ae108201eb83ba807ae029606be80e7c2974039f031300e7c2814039f087900e7c1654039f039502ce4071614ba01c5816c80716027e01c581678071612fa01c582c180716167201c581298071609b201c5831680716050601c5826f80716050201c58227807160cf201c581608071609ae01c5836e807160c5601c580aa80716032e01c584fd807160ada01c583af80716039601c580fc8274a032f048900cbc121402610155852e8055612fa015582c18055616720155812980556059e0155826b805560dba0155826c80556098a0155850d8055605fa056c809fc2974027f02d9009fc25f4027f0581009fc160c027f0b39009fc0b3c027f013f00aac04c402ab015500cbc1674032f039500cbc1fc4032f031300cbc0e0c032f0b1b00cbc289c032f033b00cbc135c032f014100cbc15cc032f007700cbc1554032f09fb00cbc072c032f04ef00cbc1314032f0abf00cbc199c032f0b3100cbc2cb40be1015585328055614ba0155853080556027e015580988055605b2015584be805560b060155859c80556059e015582ca80556140a0155858d805560ad60155843d8055607320155826e8055616520155852b8055611320155826b8055602820155826f8055600ee015582aa8055613f6015580e58055605fa015584e280556098a01558333805561662015582fc80556165a015580f7805560be201558210811e202830a5d00a0c2ce4028304d700a0c25f4028302cf00a0c11c40283017f00a0c15b4028309df00a0c0744028301dd00a0c2bec028309e70339404fe14ca013f8530804fe14ba013f816c804fe12fa013f82c1804fe1672013f8167804fe027e014182b58050610f20141843d80506072a014181cc805060b3a0141826e805060b2a0141859480506140a014180398050600fe0141803e805060aaa014184fd8050611320141826f8050603960141817e80506138a0141826b80506098a0141833380506158605f8809fc2974027f097d009fc1604027f0583009fc2ce4027f02cf009fc0c4c027f0383009fc2c6c027f0073009fc01fc027f007d009fc15cc027f0555009fc27ec027f033b009fc072c027f04ef009fc135c027f017f009fc1314027f0abf009fc11e4027f0ac10263404c614b2013181b1804c60b3a0131843c80e52025b097d0096c15b4025b09fb0096c160c025b0b390096c094c025b02d90096c01c4025b006f0096c137c025b09410096c1364025b08990096c0cec025b05950096c21e4025b039502ce403ae08a600eb8124803ae128a00eb813c803ae05b600eb834e803ae05ba00eb8247803ae0c1e00eb80fd82132007b0047001ec138c007b0395001ec140c007b057d001ec0584007b079f001ec0bcc007b0397001ec270c007b0885001ec16ec007b0577001ec0e64007b039b001ec042c007b04dd001ec0124007b0b05001ec00f401d706a10075c1a8c01d702ef0075c02b401d700f10075c210401d700eb0096c141c025b013f0096c04ec025b07f10096c1dd4025b03d10096c04bc025b02490096c1a74025b07730096c0b74025b02790307403ae108200eb8176803ae0a0600eb81cc803ae09ba00eb8098803ae025a00eb83f8803ae0ee600eb809e803ae07b600eb83ba803ae0d3a00eb816d82512015b06b30056c1ac4015b03e90056c0fbc0a0d003d8442800f60b76003d80ac800f602ae003d80cb800f6007a00ad8420802b6105e00ad83ca802b60ada00ad82b4802b6144a00ad855e802b615ca00ad82af802b6146a04d48024c2214009305bb0024c140c009303990024c0e6c0093010b0024c0124015b00ad0075c055401d701570075c1ae401d706b50075c1acc01d706b10075c0fb401d703f30283402b602c200ad8442802b60b7600ad8281802b6073200ad81cd802b6021600ad8350802b60d4600ad801f802b601d600ad8056805061082098e801fc0124007f06b9001fc1ad4007f03f1001fc0fac0a0d) (ReplayFast.packedGroup 3 0x25d807b809760ee6025d80f18142a04730b39011cc0b3c04730631011cc07dc0c490237859c808de059e023780cd808de03be06288117c034c045f00ff03614086e14ba021b84be8086e0b06021b859c8086e08d20ae480f9c298403e701eb00f9c2c6c03e7087900f9c0e5403e7059d00f9c073c03e701c500f9c226403e7097d00f9c160c03e70b3900f9c04fc03e7025300f9c0b6403e702cf00f9c145c03e709c500f9c27ec03e7012d00f9c01d403e7013100f9c137c03e70afb04f8407ae0b2a01eb82ce807ae03d601f38277807ce14ba01f384be807ce0b0601f3859c807ce039e01f380e2807ce05b201f382ca807ce0b3a01f381ca807ce0fe201f3819d807ce03d601f38291807ce0aaa))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x12d8167804b613f6012d82b6804b6025a025d803a809760396025d80988097609be025d81418097613e2025d8544809760d1a025d8317809760882025d82258097613ea025d82be8097609c2025d805a80976046e025d8287809760472025d815d809760342025d823b809760ace025d828e8097608d2025d82b7809760006025d83b18097605ca) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x12d843d804b60732012d826e804b610f2012d8546804b60ad2012d80e7804b6038a012d844c804b612fa012d82c1804b61672012d809f804b604a6012d816c804b60b02) (ReplayFast.packedGroup 0 0x4b614ca012d852e804b603d6012d858d804b60ad6))))))
def a2 : List (Nat × Nat) := [(30,0xd3a10007883941c00ce058028012208e03f810407c00e), (31,0x3a11c5c25c0e503d81dc0e206e02080f805e00e), (36,0x35883940fe07103081780a004f02080f805e00e), (86,0x1d08e2e14e07281ec0ee06e02f014009e00e), (117,0x16008003f81fa0f907b03c41ca0d704001840bc050), (150,0x1b2080035c0b403f), (152,0x6b82e80b403a), (159,0x10007f035c0b403f), (160,0x1ae0bb05b827c10803f), (170,0x4001fe0e605a027c10803f), (203,0x1b306b82d40b4037), (226,0x2000d704f82100b403f), (231,0x35c10a05a), (245,0x623080035c0b403f), (249,0x10006b82d40b403f), (253,0xbc03041720b704001e40e2055), (267,0x15f82200c105a028410807102800b405200e), (269,0x3341680b0050024410803f), (279,0xbe02000fa07a038818409a03c), (283,0x1ec0c105b82a412c03f), (284,0xfb07b03b81760b7058029812c03f)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x13182c1804c616720131832d804c60c9601318223804c604be0a18807cc297401f30a05007cc165401f3059d007cc0e5401f30503007cc0e6401f304dd007cc28cc01f302e5007cc03e4026300f50098c0c1c02630a2903b94035614ba00d584fd80356090a00d582aa80356167200d581678035609ae00d582628035601aa01318329804c608960478806ac27ec01ab0485006ac0bf401ab097d006ac160c01ab0b39006ac155401ab01cb006ac160401ab02cf006ac07bc01ab01f5006ac2a4401ab025b0328401ee14ba007b816c801ee12fa007b82c0801ee0b06007b859c801ee059e007b80e7801ee00f600d5812d8035604da00d5806a804c6052e01318096804c6027e013184fd804c605fa013180bf804c609be01318040804c600fa013180cb804c6026201eb80e2807ae09ae01eb84e9807ae098a01eb828e807ae03ea01eb823b807ae02fa047880e2c2264038b033b00e2c1654038b087900e2c0e540b39017f809f805fe13f6017f80e7805fe00f6017f84be805fe0b06017f806a805fe052e017f8096805fe08e2017f8098805fe00fe017f80bf80716113201c5819d807160b2a01c5843c80716072a059c80bfc297402ff013f00bfc27ec02ff02fd00bfc0bec02ff01d300bfc035402ff097d00bfc160c02ff058100bfc073c02ff007b00bfc09b402ff025b00bfc2ce402ff02cf00bfc135c02ff06e700bfc274c02ff017f00e2c1314038b047700e2c104408f1013f80e7804fe00f6013f84be804fe0b06013f806a804fe052e013f8096804fe05b2013f8039804fe00f2013f803b804fe0262013f826f804fe0282013f844c804fe0676013f82ca804fe10f2013f81ca81672025b0a650096c0e0c025b0b290096c15ac025b04dd0096c0e6410f500d585328035614ba00d584be803560b0600d582c080356039e00d5803d8035604da00d5812d8035605b200d5859c80356059e00d582aa803560ada00d5817e8035601aa012d8096804fe09be013f803b804fe0912013f8098804fe027e01c582b58071610f201c5843d80716072a01c581cc807160b3a01c5826e807160b2a01c5859480716113201c5826c8071609ae01c584e9807160c6601c580fa80716036201c583158071608120476809fc2974027f0b39009fc0b3c027f0383009fc0cec027f04d9009fc135c027f09d3009fc18cc027f01f5009fc06c4027f062b009fc102408ed012d852e804b601aa012d84be804b60ada012d82aa804b60b06012d82c0804b6039e012d803d804b604da012d812d804b605b2012d859c804b6059e012d8238804b60262012d8039804b6025a013f82ca804fe0b3a013f81ca804fe0fe2013f81c1804fe0676013f8148804fe0506013f826c804fe0cf6013f8373804fe13a6013f8427804fe036a04768096c2994025b0a5d0096c25f4025b05830096c1604025b01cf0096c01ec025b026d0096c096c025b0b390096c0b3c025b0b1b0096c2264025b056b0096c135c025b06e70096c274c025b017f0096c21ec025b04770096c1044025b03990096c18ac025b04dd0096c1364165100d584be803560ada00d582aa8035605b200d580388035600ea00d580988035608e204de803dc071400f701eb003dc2c6c00f70899003dc21e400f70395003dc167400f7012d003dc01ec01ab0555006ac01c401ab007504fb401ee14ca007b8530801ee14ba007b80f5801ee03e6007b858d801ee10f2007b81ca801ee0b3a007b8096801ee138e007b82c7801ee0b0e007b8521801ee05fa007b817d801ee0ad6007b843d801ee0732007b826e801ee151a007b82b4801ee039e007b80e2801ee1132007b84be801ee0b06007b859c801ee027e007b8129801ee05b2007b82c0801ee059e007b8259801ee0396007b803d803560cf200d5841380356128200d583b98035609be00d582b080356004200d5802980356050e00d580f88035603ee00d584aa8035612a200d58548803560ca200d58318803560b5600d5815c80356098200d582618035609e600d58202803560ade00d582be8035613ea00d582b3803560f1e00d580648035601be00d58000803560b8e069a803dc299400f70a61003dc297400f7097d003dc160c00f70b39003dc072c00f7012d003dc12cc00f701eb003dc07cc00f70b1b003dc21e400f70395003dc167400f709c7003dc163c00f70587003dc290c00f7056b003dc21ec00f70399003dc137400f702fb003dc0fd400f705bd003dc0b6400f705dd003dc176400f705db003dc0bf400f70a8d003dc15a400f701cf003dc071400f70899003dc04fc00f70253003dc160400f702cf003dc0b7c00f704c9003dc132c00f7044b003dc112400f7057d003dc27d400f7062f003dc02d400f70a9b003dc148400f704e1003dc035400f704df003dc158400f7007b012ec008404bb0287012ec07c404bb01f7012ec1dd404bb0951012ec2a4404bb0651012ec18c404bb04c7012ec16ac04bb04c1012ec101404bb02b5012ec15bc04bb0477012ec159c04bb02a7012ec000404bb0497012ec1a9c04bb00e5012ec00bc04bb069f012ec1aac04bb06ad012ec034c04bb004b03304035614c200d5852e80356151a00d582b48035609c200d584e3803560b1e00d582c380356148600d582908035612fa00d582c1803560b0200d5817d8035607ea00d582de80356153600d5805a80356167200d580e580356096600d5817e80356059e00d5816380356046e00d584fb803560a1e00d580138035601aa025d834b809760c66025d83148097602de025d80f18097603c2025d82b7809760ee6025d82d5809760a0a025d80648097601c6069a806ac297401ab0569006ac138401ab0521006ac25f401ab0581006ac02d401ab0583006ac2ce401ab01cb006ac0b3c01ab01a1006ac075401ab0477006ac159c01ab060d006ac199c01ab02a7006ac16bc01ab04c1006ac15bc01ab0505006ac013401ab00e3006ac00bc01ab00a7006ac1a7c01ab047b006ac035404bb03a1012ec1d4c04bb06db012ec04140cb1) (ReplayFast.packedGroup 3 0x13f82ca804fe0b3a013f81ca804fe0a06013f81cc804fe09ba013f84be804fe0b06013f82c0804fe0aaa013f8519804fe023e013f8088804fe0242013f808e804fe0a52013f82b4804fe082a013f820c804fe13f6013f8242804fe1672013f80e5804fe014e013f80ab804fe0d7a013f809e804fe0eea013f8101804fe0536013f8511804fe1522013f815c829f202630a5d0098c035402630a050098c16540263097d0098c1604026305550098c160c02630b390098c072c026300f90098c15d402630a330098c0b94026309fb0098c0bf4026302cf0098c04c4027f0231009fc08d4027f0441009fc1114027f0a0d009fc18ac027f025f009fc07d40ca1013181fe804c607f2013184be804c60b02))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x581009fc1214027f0593009fc162c027f0a45009fc0354027f03f9009fc0ff4027f0529009fc2814027f0a15009fc28cc027f0569009fc15bc027f0595009fc0b94027f0111009fc047c027f059d009fc03e4027f0575009fc04c4027f02ab009fc05d4027f0837009fc0c44027f013f00abc2acc02af0a0b00abc088c0b3d013f852e804fe140a) (ReplayFast.packedGroup 1 0x9fc2974027f097d009fc160c027f0b39009fc1554027f01cb009fc27ec027f007b009fc0f0c027f))))
def a3 : List (Nat × Nat) := [(61,0x35c0b403f), (106,0x1ae0bb04f821008003f), (124,0xc105802140e2049), (150,0x7f035c0fc05a), (152,0x1ae0bb04f823808003f), (159,0x6b82ec13e07f03b010007e034), (226,0x6b82780b401e)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x94700f9c0e4c03e70ae500f9c080c03e7029b00f9c092c03e70afd00f9c10fc091d01ef84be807be0b0601ef8167807be054201ef811681c02030b0a6500c2c0f0c030b056b00c2c0f1c030b097d00c2c160c030b02cf00c2c0b7c030b097f00c2c08b4164900a585328029614ba00a5816a8029601aa00a5804480296010a00a5804580296011a00a584be802960b0600a5859c80296039600a580cb80296151a00a582b48029609ae00a5803d80296078600a582b580296058200a582c080296059e00a5819880296102e00a580da80296014a0185812d80616054201858374806160a3a018584e9806161386018581c48061606ae018582b280616057a018583aa8061601460185853d80616002205c08052c2994014b0a5d0052c2a34014b05690052c065c014b00d50052c022c014b00850052c205c014b01b50052c0cc4014b00890052c25f4014b05830052c2ce4014b01cb0052c135c014b007b0052c0f0c014b056b0052c0b3c014b01890052c07bc014b03570052c0294030b0a7b00c2c1594030b051d00c2c06c4030b018500f9c093c03e7060100f9c149c03e7020304254029614ca00a5852e8029605aa00a5859480296167200a5826b80296078600a582b580296078e00a584be802960b0200a582c180296059e00a58052807ce014e01f3804e807ce12fe01f381eb807ce07be01f38380807ce044a01f3839080dd2013b0a65004ec2974013b097d004ec160c013b0b39004ec072c013b04dd004ec0e64013b03c3004ec15ac013b05a5004ec16a4013b06b3004ec1ac4013b0825004ec028c013b0565004ec12dc013b051d004ec027403e708e1024e407be14ca01ef852e807be05aa01ef806a807be011201ef8045807be12fa01ef82c1807be167201ef80e5807be032e01ef826b807be00f601ef81e1807be0ad601ef8160807be0b0201ef8167807be035601ef80ff807be0dd201ef82ff807be0a4e01ef812b807be04be01ef824e807be05de01ef8440807be056601ef80c2807be0cae01ef82f9807be0dbe01ef82b2807be055201ef849f807be138601ef8051807be0d3201ef816e821da03130a5d00c4c0b540313008900c4c022c0313008d00c4c25f40313058300c4c2ce4031301cb00c4c2ca4031304dd00c4c0e640313059100c4c162c03130a4500c4c2a340313056900c4c1604031302cf00c4c0c0403130ac500c4c27cc0313041b00c4c105c031302c500c4c10e40313043b00c4c08540313018900f7c270c03df038900f7c07ac03df069900f7c29f403df02a900f7c2a2c03df01ab02fa407ae0f6201eb83d782b42036b0a5d00dac0cc4036b097d00dac160c036b0b3900dac072c036b04d700dac0b04036b058100dac0b3c036b02eb00dac1ba4036b051d00dac274c036b035700dac1594036b02bd00dac00440eb9008f85308023e1032008f846e827ea00870a5d0021c2ce4008704d70021c01f4008702c70021c25f4008705810021c160c008702cf0021c0e54008705030021c0e64008704dd0021c2ca40087013f0021c01bc008701970021c055c0087056d0021c0bf4008705610021c106c0087017f0021c09b40087026f0021c0734008703250021c2b7c008705770021c02e400870a5d0021c25f400870b390021c135c0087007d0021c0e64008704dd0021c2ca40087013f0021c065c008701570021c15b4008702fb0021c0bf4008700510021c01bc008705970021c160c008702c70021c15840087041b0021c05fc008701cd0021c292c008703250021c07240087033f0021c1644008701c70021c224c00870a430021c162400870a9d0021c147c008705690021c016c008704d90021c0e6c0087007b0021c0f1c008705bb0021c1604008702cf0021c010c011f01150047c041c011f01050047c141c011f09950047c0dac011f077b0047c205c011f0af30047c023c0d910197852e8065e09b2019784be8065e0b060197859c8065e04a60197826b8065e059e019780cb806d613a601b580d8806d608ee01b580be806d60c5601b580fc806d603ea01b5833c806d605fa01b5814b815b2032f0a5d00cbc25f4032f058100cbc160c032f0b3900cbc09b4032f01cb00cbc25cc032f056d00cbc1144032f048500aa4010e14ba0043803e8010e07320043826e8010e16520043809f8010e00de0043802d8010e09b2004384be8010e0b060043859c8010e04a60043826b8010e058e004382c08010e059e0043828f8010e0b2e004382b48010e02ae004382b68010e153a0043817d8010e05fa004380288010e0ac20043820d8010e02fe0043802a8010e0586004381368010e0392004380e38010e039a004383168010e08fe004381a58010e1496004381928010e102e0043813d8010e15e6004382978010e0082004380478010e024e0043807b8010e0d920043834a8010e0086012480bfc297402ff04d900bfc25f402ff058300bfc2ce402ff025300bfc135c02ff02cf00bfc274c02ff063300bfc05d402ff062b00bfc102402ff044f00bfc11dc02ff062d00bfc19ec02ff01b500bfc0a44109d017582088216a02af04d900abc25f402af058300abc2ce402af025300abc0b0402af02cf00abc0a5c02af0a6d00abc1b7402af044f00abc1d7c0c55013f852e804fe09b2013f84be804fe0b06013f859c804fe04a6013f826b804fe059e013f82aa804fe13f6013f80e5804fe052e013f817e804fe13a6013f8319804fe15020830803ec297400fb02c7003ec01ec00fb03c7003ec16ec00fb03c3003ec25f400fb0581003ec160c00fb0b39003ec0b3c00fb02f3003ec01dc00fb007d009fc0174027f0555009fc27ec027f01cb009fc0bec027f02fd009fc0144027f013f00abc296402af030b00abc158402af059d00abc275402af043900abc10dc02af039500abc0bd402af025b00abc09ac02af029b00abc0a7c02af02a100abc19a402af050300abc1c6402af036b00abc14bc02af09cb00abc15f402af079f00abc0ae402af013d00abc2b5402af0ad300abc05640d79) (ReplayFast.packedGroup 4 0x1ff0a63007fc297401ff007b007fc2ce401ff04d7007fc167401ff0595007fc2a3401ff0569007fc023c01ff0197007fc2ca401ff097d007fc160c01ff01cb007fc0b5401ff0187007fc061401ff0389007fc035401ff008b007fc023401ff01f3007fc1a7c01ff00f1007fc027401ff012b007fc03bc01ff02ad007fc022401ff0581007fc0b3c01ff0215007fc060c01ff0393007fc027c01ff059b007fc2bb401ff0227007fc1ccc01ff01e7007fc079401ff08c7007fc05b401ff07d5007fc0d5c01ff010100924027e013e00ff807f807e6090601f9837f812da03070a5d00c1c01ec03070b3900c1c135c0307056900c1c065c03070b2900c1c25f40307058300c1c072c030702d500c1c061c0307018500c1c0e24030700d500c1c022c0307008d00c1c07cc0307069f00c1c03c40307009d00c1c03bc030702cf00c1c07e40307037500c1c027c0307048300c1c159c030704b700c1c05f4030703a500c1c1bfc0307047900c1c21f4030702e900c1c060c044702ef0111c21540c2d01f9852e807e6059e01f980c3807e612fa01f982c1807e6167201f980e5807e6042a01f982b4807e609ae01f9803d807e615da01f98113807e6049601f9821f807e60aa601f9836a807e60c2201f9823c807e60aca01f98177807e6056601f981d3821f203e70a5d00f9c0e2403e7097d00f9c160c03e70b3900f9c072c03e70b2900f9c137403e7007b00f9c0b3c03e702dd00f9c033403e7))
def a4 : List (Nat × Nat) := [(33,0xd3a0d704f821007e037), (62,0xd704f81fc07e037), (71,0x32f02e816c03f), (78,0xe805540a7030417608e04201b80bc05b028013c07e00e), (79,0x5540a705300fa07103701780b805b028013c09a00f), (82,0x62206b83041760b604f824010807e028013c07e01e), (127,0x1a702000e006b83041780b604f824410807e037014009e03f), (159,0x1fe09f04201f808003f), (171,0x7f835c1820ba04f823808203f), (186,0xd705d02ac13809b), (191,0x7f835c1740b004f827010803f), (194,0x3f819c0b6058028013e091042017c0b603f), (196,0x6c531104001fc0c105d82d816609f03f01b80a004f02080fc02200e), (203,0x1fe0d705d827c10803f), (218,0x55407f030417609f04802100fc06f01f80f004000e), (245,0x6ee36296a02220b504001b80c205e028013c04000e), (247,0x38418209f048823807e01e), (249,0x7f03801ae0c105d828012208e04201f80ba03f)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9854f800260c5a00098317800260afa000985a28002605be000981438002603ee000983ba80026159e00098076800260d92000980358002600da0009819a800260b5e0009828680026038e0009820980026018e000982e3800260ca200098004802f608d2056e803ec297400fb0555003ec027c00fb0899003ec25f400fb056d003ec13bc00fb0891003ec164c00fb058b003ec290400fb02fd003ec160c00fb0b39003ec094c00fb0595003ec167400fb0395003ec140c00fb0399003ec137400fb0501003ec22dc00fb0305003ec01ec00fb0581003ec0b3c00fb007d005ec22d4017b04c9005ec1a2c017b0aab005ec0a54017b068d005ec1144017b02e3005ec1dd4017b0339005ec19e4017b0443005ec0bbc017b00bd0065c0ae40197078b0065c08b4092100bd82c0802f6016600bd807a802f60b3a00bd81ca802f60a0600bd81cc802f6017a00cb82d78032e0a1a00cb82988032e019600ff8528803fe026a06d0805ec1554017b03c7005ec16ec017b0581005ec160c017b006d005ec0344017b06c9005ec0524017b06c3005ec043c017b00fb005ec2b64017b009502ea4027e058608d2803ec03d400fb0595003ec167400fb0395003ec140c00fb057d003ec2d1400fb00bd003ec031400fb04a7003ec04dc08e50043852e8010e12fa004382c08010e0b060043859c8010e059e0043803e8010e0086009f85028027e063a009f82ca8027e04a6009f826c8027e013e00ff807f805f60c5a017d8132805f604d6017d8149805f60632017d806c805f60d1a017d8506815d201ff0a5d007fc281401ff0595007fc0ff401ff03f9007fc25f401ff0581007fc160c01ff0443007fc113401ff027b007fc0c6401ff00d9007fc15d401ff065b007fc099c0cb900d984be803660b0200d9859c8036601ea0a1e804fc2974013f097d004fc160c013f0b39004fc094c013f0a05004fc1654013f03fd004fc0fe4013f0581004fc072c013f0a6d004fc28cc013f00f9004fc110c013f044d004fc0b94013f065b02ba4010e14c2004385328010e14ba0043803e8010e058e004384be8010e0b02004382c18010e1672004381678010e09ae004380218027e0b3a009f82ca8027e011e009f806a8027e032e009f802d8027e1652009f826e8027e0732009f82818027e013e00d982b68036605f600d984e38036600aa00d9806c803fe0af200ff8267803fe04aa00ff83a4803fe04de00ff84e9803fe036600ff80d8803fe10ea0476806cc297401b3097d006cc15b401b30485006cc163c01b30587006cc290c01b30197006cc160401b302cf006cc2ce401b304d7006cc152c01b30513006cc0e2401b302fd006cc035401b30a8d006cc01ec01b30583006cc036401ff0183007fc097c01ff09d3007fc06c401ff0477007fc05f401fd00d984be803660b0200d9805a8036601b2018783dc8061e151a018782b48061e0b060187859c8061e0586018780e48061e038e018780e68061e0692018781ab8061e06620187840b8061e12f2018780718061e0082018780538061e0d3e018781ec8061e019e018783588061e11d6018780888061e000e06d880c1c29740307019700c1c0b3c03070b3900c1c135c0307097d00c1c15b40307048500c1c152c0307038900c1c1604030700b500c1c01ec030700d900c1c03540307058f00c1c161c03070a4300c1c1ee40307051300c1c0bf403070a8d00c1c15a40307058300c1c060c030f047700c3c159c030f01b100c3c1944030f047500c3c0bac030f025100c3c1814030f08ef00c3c153c030f033100c3c013c030f0b3500c3c1a7c030f03d900c3c033c030f048300c3c23ac030f00a700c3c00040e450183852e8060e032e018381678060e16720183826b8060e0a96018381c48060e12fa018382c08060e016a0183803d8060e01b20183806a8060e0f72018382b48060e07ee018380be8060e0aca018380518060e01fe018381758060e03060187823a8061e0802018780ce8061e0692018780c28061e0a9a066e80c2c15a4030b033100c2c205c030b050500c2c029c0d610183852e8060e059e0183859c8060e09ae018382a58060e0712018384be8060e0b020183805a8060e0f72018382b48060e0356018380fa8060e06ae0183823c8060e0a9a018381988060e102e018384bc8060e014e06b0807fc297401ff0569007fc0fdc01ff0565007fc028c01ff02cf007fc2ce401ff04d7007fc152c01ff0389007fc25f401ff0581007fc02d401ff00d9007fc1ee401ff0583007fc274c01ff08e7007fc0af401ff01f5007fc0d5c01ff0479007fc153401ff0331007fc205c01ff0011007fc25e401ff00e3007fc170401ff03dd034f4027e14ba009f82ce8027e011e009f80cb8027e1672009f826b8027e12fa009f82c08027e0b06009f81678027e014a009f81be8027e013e00ff816b803fe016a00ff81c4803fe054207008052c2974014b097d0052c160c014b0b390052c072c014b04d70052c0b3c014b04cf0052c0954014b051d0052c274c014b04770052c06cc10e9009f85328027e14ba009f84be8027e0b06009f859c8027e0396009f82ce8027e011e009f80cb8027e1652009f82ca8027e09ae009f803d8027e0786009f82b58027e0b4a009f82d48027e0b02009f81678027e014a009f80f78027e013e00ff8175803fe020e00ff8082803fe0a3a00ff84e9803fe0c6600ff8470803fe08ee00ff80d9803fe034a0486804fc2974013f0b39004fc135c013f059d004fc023c013f0187004fc05b4013f0197004fc0e24013f00d5004fc022c013f008d004fc01ec013f097d004fc160c013f01cb004fc0b54013f0185004fc07cc013f069f004fc03c4013f00ef004fc2ca4013f0595004fc2a34013f0569004fc0274013f009f007f405b614ba016d84be805b60b06016d859c805b60396016d82c0805b6059e016d812d805b604d6016d828e805b60c66016d8337805b608020476804fc1604013f0583004fc07f4013f0203004fc2b94013f0393004fc027c06e9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x6d804f801b609de006d8448801b60b26006d82c5801b61482006d859c801b604a6006d845b801b60ad2006d8280801b600f6006d81e3801b60b76006d81e1801b60b02006d8167801b60996006d8220801b6088e006d819c801b60f3e006d84cb801b6026e006d8076801b60d92006d8035801b600da00bd819a802f60b5e00bd8286802f6038e00bd8209802f6019200bd82e3802f60e5600bd8328802f6054a00bd8088802f6055600bd858481ea200fb0a5d003ec155400fb009f003ec226400fb097d003ec15b400fb04ef003ec224400fb0593003ec162c00fb0a41003ec0bf400fb0583003ec2ce400fb0253003ec165400fb059d003ec0e5400fb0503003ec0e6400fb04dd003ec140400fb08b7003ec0c1400fb0581003ec0b3c00fb0773003ec0a4c00fb027b003ec2a7c00fb0235003ec090c00fb062d003ec20ac00fb062f003ec15f400fb0b45003ec182400fb0447003ec0ce400fb079f003ec0a1c00fb04f7003ec133400fb045b003ec1dd400fb046b003ec196c00fb0997003ec08ac00fb02a5003ec038c00fb031f003ec205c0d550009852e800260aaa0009804f800261132000984be800260ada00098277800261122000982c9800260b16000985208002605fa000982c180026167200098129800260b2a000982ce80026072a000982818002607320009826e800260a020009845b80026060a0009803d800260786000982c080026059e0009803e800260ee6000981498002604f6) (ReplayFast.packedGroup 2 0x6d852e801b60086006d844c801b60b2a006d82ce801b6072a006d8281801b60afa006d82aa801b600b6006d8037801b60b2e006d84be801b60ada006d817d801b600aa006d802c801b600ae006d8004801b60aea006d82c1801b60512006d8257801b60732006d826e801b6050e006d83ba801b605fa006d80fb801b600fa))))
def a5 : List (Nat × Nat) := [(4,0x7f835c1800bb04f01d809203f01c009803c016), (33,0xd704f80fc06e01e), (54,0x1fe0fb070037c1ae0c001f80dc04001e), (79,0x1fe0bb04f010406201e), (82,0x35c19e0c105d827c10803f), (108,0xc004281e409203f), (182,0x8083041760a0048823810803f), (194,0x5a62bf03f812007e03881b80bc0500278128052020)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5b82ca8016e0b3a005b81ca8016e0a06005b81828016e063e005b805e8016e0afa005b802d803d6150200f58591803d609860a90802dc297400b7097d002dc160400b7007b002dc0f1c00b705bb002dc010c00b70899002dc165400b7059d002dc0e5400b70503002dc0e6400b7039b002dc0bcc00b70b39002dc160c00b70009002dc0c7c00b700bd002dc15f400b70725002dc0c1400b70aab002dc0ce400b700cb002dc22dc00b70817002dc204400b704dd002dc0b3c00b70253002dc0a5c00b700c7002dc0a1c00b70775002dc28f400b7006b002dc072c00b70569002dc140400b703c3002dc016c01eb0085007ac022401eb00c9007ac029c01eb0143007ac20bc01eb07a3007ac0ba401eb0839007ac040401eb0225007ac0cd401eb0b0d007ac06ac01eb01ff007ac06640be500cb80838032e020a05068064c25f4019305830064c0b3c01930b390064c094c0193068d0064c110c019304c90064c0a5c019301cb0064c15a401930a730064c22e4019306150064c14c4019304c30064c214c01930af70064c2ba40ae900bd852e802f6113200bd82ca802f60b3a00bd81ca802f60a0600bd81cc802f609ba00bd8167802f612fa00bd82c1802f6167200bd8129802f6052e00bd8063802f6050e00bd83ba802f605de00bd8182802f6147a00bd8035802f6116e00bd82b4802f60a0200bd803d802f6078600bd82c0802f605c200bd805f802f6017a00c9804280326011200c9806680326019200cb81558032e09e600cb819c8032e137600cb834f8032e01c600cb80788032e029600cb83558032e0d3200cb83618032e021e0b2a8064c25f4019305830064c2ce4019301cb0064c22dc019305690064c1404019303050064c0b04019305810064c0b3c019306e90064c19440193051d0064c0cd4019302bd0064c1594019300110064c0404019306c30064c051c0d6d00c7833c8031e0892062e805ec25f4017b0583005ec0a5c017b0b39005ec072c017b0253005ec0bcc017b007b005ec0f0c017b02cf005ec27ec017b0a81005ec0bf4017b00bd0063c1944018f06330063c07dc018f08310063c11240c5d00bd852e802f612fa00bd82c1802f6167200bd80e5802f605e600bd814b802f6150200bd844c802f613f600bd8448802f60b2600bd82c5802f6148200bd82c0802f6017e00bd8170802f6060a00bd851e802f60b2a00bd82ce802f6072a00bd8281802f600d600bd8129802f6116e00bd82b4802f60a0200bd851f802f6059e00bd8155802f609e600bd819c802f6137600bd8587802f601c600bd8282802f60b1a00bd8036802f6066a00bd854b802f6035600bd80ff802f60d3200bd8318802f60bf600bd8154802f6034e05f48036c012c0ee1006b852e801ae12fa006b82c1801ae052e006b859c801ae0396006b8129801ae05e6006b8167801ae0572006b8045801ae0bf2006b8540801ae02be006b8591801ae08d2006b82be8015e1682079c8004c2974001300430004c2264001305950004c0c140013097d0004c160c001305550004c15b40013005b0004c01bc001302fb0004c2244001304ef0004c165c001300550004c0164001300570004c164c0013058b0004c2904001300090035c15d400d7006b0036c2d1400db054303c5401ae14ba006b8021801ae1132006b82ca801ae0aaa006b802d801ae00de006b82cb801ae12fa006b82b6801ae05f6006b802a801ae00b2006b802b801ae0012006b82ba801ae013e006b8277801ae1122006b82c9801ae0b16006b8520801ae0b06006b859c801ae04a6006b82ce801ae072a006b8281801ae0732006b826e801ae0a02006b82c0801ae059e006b8036801ae017a006b8346801ae0cf6006b8317801ae0afa006b8265801ae0882006b8223801ae04ca006b8135801ae04da006b8148801ae0672006b83cf801ae0cfe006b83ba801ae132e006b8152801ae01da006b803e801ae0d92006b8328801ae00d600c780d580cd2017b0a5d005ec25f4017b0583005ec2ce4017b0253005ec2264017b0595005ec1674017b0395005ec140c017b0399005ec1374017b0305005ec1604017b02cf005ec110c017b0449005ec1134017b0679005ec0994017b026b005ec09b4017b0291005ec0a54017b067f005ec1dd4017b02a5005ec01f4017b0651005ec18cc017b01b1005ec100408ed007d852e801f61132007d82ca801f60b3a007d81ca801f60a06007d82be801f60a02007d8182801f612fa007d82c0801f61672007d8155801f609e6007d8234801f60672007d83cf801f6063e007d84cb801f601c606aa8036c297400db00430036c226400db05950036c155400db005b0036c01bc00db05970036c25f400db056d0036c0bec00db00550036c016400db00570036c002400db05750036c027c00db02fd0036c160c00db0b390036c094c00db059d0036c0e5400db05030036c0e6400db04dd0036c140400db02c70036c01ec00db05810036c0bbc00db02870036c0a2400db01f70036c07c400db07750036c01b400fb028f003ec110c00fb0281003ec0a3400fb0487003ec01f4017b0335005ec01ac017b0101005ec1b24017b0149005ec1b0c017b02dd005ec0334017b057d005ec08a40c29007d852e801f612fa007d82c1801f61672007d8167801f6038e007d8256801f60ca2007d8318801f60be6007d8202801f6032a06048036c297400db00430036c226400db05950036c167400db03950036c140c00db03990036c137400db05550036c01bc00db05970036c0a1c00db07750036c25f400db056d0036c0bf400db01f10036c07dc00db009f0036c13bc00db08910036c164c00db058b0036c290400db05830036c2ce400db02530036c22dc00db05690036c140400db03050036c160400db02cf0036c1a3400db057d0036c01b400fb062d003ec098c00fb026d003ec194400fb0631003ec0aac00fb04f3003ec11a400fb0405003ec193c00fb0339003ec1e7c00fb031f003ec103400fb0997003ec195c00fb00e3003ec1dc40669) (ReplayFast.packedGroup 3 0x5b8037827ea00130a5d0004c0b3c0013097d0004c160c00130b390004c094c00130009002dc0a5c00b700c7002dc0bbc00b70043002dc0c1400b70a3d002dc226400b70595002dc167400b70395002dc140c00b7006b002dc072c00b70399002dc137400b70501002dc01ec00b703c3002dc0b0400b70581002dc0a1c00b70775002dc016c017b0469005ec2c0c017b06e9005ec1944017b0633005ec1474017b0339005ec0cd4017b01f7005ec11dc017b0101005ec0bf4017b0401005ec27ec017b0a7f005ec0214017b057d005ec1e7c017b09bb005ec0334017b069f005ec052c0d85005b84be8016e0b06005b80048016e052e005b859c8016e0396005b81298016e05e6005b80218016e1132))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5550037c072c00df03990037c137400df05010037c0c1400df007b0037c0f0c00df02d90037c160400df02cf0037c11a400df04c10037c2b9400df0abd0037c2cbc00df016d0037c0cdc00df09490037c15d400df07730037c17e400df015f0037c2cc400df00bb0037c126c00df00c50037c080c00df02eb0037c1a7400df0ad703ba4016e0912) (ReplayFast.packedGroup 1 0xdf0a5d0037c226400df05950037c167400df03950037c140c00df057d0037c27ec00df04ef0037c25f400df05830037c2ce400df))))
def a6 : List (Nat × Nat) := [(4,0x1fe0d705d80fc06e01e), (43,0x5a804f02400c2021), (45,0xfc076037), (53,0x37796a01fe0c104f021007e021), (54,0x5a62aa04400e2050016808002200e), (55,0x3801ae0bb04f02440fe07602f010007e01e), (62,0xb4c0e004f023c0fa03f018008003c008), (99,0x2000ff07d03b81ae0be), (100,0x65f2d415f82200ff07e03941c20d706082100a003f018008002200e), (101,0xe8471707281c40de04f)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6f81e1801be0b02006f802e801be1486006f82c3801be0b1e006f82ca801be0b3a006f81ca801be0a06006f81cc801be0afa006f81cd801be09ba006f83ba801be02ce006f8066801be00de00bd8181802f60ade00bd82b8802f609e600bd82ae802f60b5a00bd83cf802f615c600bd809b802f6029600bd858f802f6021e00bd8088802f6020e00bd8082802f6019600bd8362802f60e5600bd82dc802f612ce00bd827b802f60ee600bd822f802f6047a00bd82208182200df0a5d0037c25f400df05810037c167400df03950037c140c00df057d0037c0a1c00df03990037c137400df07750037c059c00df02b90037c0aac00df05830037c0a5c00df0b390037c072c00df03c70037c0f0c00df04690037c05dc00df0a170037c14a400df0a330037c2a3c00df03110037c15a400df01110037c2c7c15c5005d82c2801760b56005d82b780176075e005d80c5816ba00470a5d0011c27ec004704850011c25f4004705830011c2ce4004705550011c072c004705810011c0b3c0047031d0011c2ca4004704dd0011c0e64004705030011c0e540047059d0011c165400470a8d0011c163c004705870011c290c0047005d0011c0e24004700230037c15bc00df04690037c130400df0b2f0037c05b400df06670037c2cc400df015f0037c17c400df025f0037c10940cdd0023806d8008e0a42002385948008e09ba002381cc8008e0a06002381ca8008e0b3a002382ca8008e151a002382b48008e063a002384fd8008e090a002382aa8008e12fa002382c08008e16720023825d8008e017e00238011801be098e006f82d5801be00de00bd803b802f600da00bd8282802f606ae00bd8287802f6152e00bd834c802f6163a06aa803bc036c00ef00e3003bc00bc00ef069f003bc0f740d4d006f84be801be0b02006f805f801be1652006f826e801be0732006f8281801be072a006f82ce801be0b2a006f8546801be0ad2006f82c1801be1672006f82aa801be0396006f8167801be05ea006f8091801be023a006f80b4801be0c1a006f81c8801be03d2006f81a4801be0a0a006f8003801be008206d88011c25f4004705810011c02fc00470b290011c1374004703990011c140c004703950011c1674004705950011c2a34004705690011c12ec004700db0011c1484004705830011c2ce4004705550011c072c004702cf0011c104c004705af0011c033c004700230037c1a9c00df00e50037c00bc00df069f0037c01b400df02f50037c0d5c00df01ff04a8401761652005d826e801760732005d828180176072a005d82ce801760b2a005d8546801760ad2005d818e8017613f6005d82428017612fa005d82c1801761672005d82aa801760396005d82c080176059e005d8150801760986005d8597801760cce005d82fc801761666005d8598801760722005d8166801760406005d81008017606ae005d82f8801760726005d82d7801760202005d82128017602ca005d8068801760046005d8021801760662005d829c801760976005d800a801760b96005d82e7801760f4606a68021c29740087097d0021c160c00870b390021c072c00870469053f4002614ba0009802d80026058e0009803d8002612fa000982c0800260b060009859c80026059e0009802180026060a0009844c80026116e00098280800260b2a000982b4800260b3a000981ca800260a06000981cc8002609ba000982cb800260012005d85948017600ee005d802e801be0aaa006f84fd801be0396006f817d801be1122006f8277801be00a6006f802a801be0b26006f82c5801be1482006f8037802f6054200bd8261802f6165e00bd8333802f60bf200bd8599802f6166200bd83b9802f6059a00bd8101802f6040200bd819a802f6066600bd82f8802f601ee00bd83ba802f60b5e00bd8080802f6093e00bd8212802f6027a00bd8068802f60d8600bd80a2802f60db200bd805e803be0ade00ef8234829fa017b0147005ec0514017b049f005ec0054017b0a2d005ec002c017b06b7005ec12dc017b0575005ec0eb4017b03a9005ec08a4017b071b005ec0b7c10fd006f852e801be12fa006f82c1801be1672006f82aa801be0396006f844c801be0b2a006f82ce801be072a006f8281801be0732006f826e801be1652006f81cd801be0a02006f851e801be060a006f803d801be078e006f82dd801be0786006f82c0801be059e006f84e5801be0afa006f8037802f600ae00bd818f802f6017e00bd805d802f6017a00ef834f803be01de00f580ac803d601ea00ff835e803fe021200ff82bb803fe09e600ff8328803fe0c6600ff828e803fe036600ff823b803fe034a046c807ac226401eb09fb007ac13bc01eb097d007ac160c01eb0b39007ac155401eb01cb007ac165401eb059d007ac0e5401eb0503007ac0e6401eb04dd007ac0c1401eb0581007ac0b3c01eb02ef007ac0f8401eb013d007ac1dd401eb0203007ac0a6c01eb0951007ac2a4401eb04c7007ac109c01eb042f007ac19dc01eb0617007ac06ac01eb024b007ac0cd401eb0721019b402f614ba00bd84be802f60b0200bd844c802f60b2a00bd82ce802f6072a00bd8281802f60afa00bd805f802f613f600bd8448802f609de00bd82c9802f60b1600bd8520802f605fa00bd82c1802f6167200bd82aa802f6039600bd81cc802f609ba00bd845b802f60ad200bd8280802f6060a00bd803d802f6078600bd816c802f6059e00bd816e802f6019a00bd8067802f6129200bd83ba802f60b5e00bd8125802f6040600bd814d802f6152200bd830b802f6085600bd80fb802f60ca200bd832b802f609e600bd819a802f6067200bd8025802f6021207fa805dc29740177097d005dc16040177031f005dc02fc01770a3d005dc015c01770899005dc16540177059d005dc0e54017708b7005dc15a401770501005dc0f1c017705bb005dc0f0c01770583005dc2ce4017702eb005dc127401770255005dc0ce401770817005dc20bc017707ed005dc03c4017706bd005dc0f6c0d3d) (ReplayFast.packedGroup 3 0x59d0037c0e5400df05030037c0e6400df057d0037c0e6c00df04dd0037c16f400df07750037c2a6c00df07990037c01dc00df00e50037c1a9c00df07550037c045400df01070037c041400df06ab0037c16e400df00070037c067c0b19005985a18016614ba005981678016600120059803a801660aaa005984be801660b060059803d80166058e00598040801660042005984fd8016605f6005980298016600aa0059817e8016600a20059801180166052e0059859c8016603960059812980166018e005980f8801660bf20059815c8016603ee00598328801660556005984a8801660c620059814480166050e0059817780166090a005982c9801660b16005985228016600b2006f81e3801be0b76))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xbd854d802f60f3200bd803b802f601ca00bd8078802f6163e00bd8353802f6022a00bd81f1802f60d5600bd81cf81b6a00df0a650037c297400df097d0037c160400df078f0037c162c00df0a450037c0f1c00df05bb0037c0f0c00df056b0037c160c00df0b390037c161400df0a8d0037c157400df05ad0037c290c00df05950037c268400df) (ReplayFast.packedGroup 1 0xbd806d802f6078e00bd81e1802f60b0200bd82c1802f6072a00bd82bb802f60a0600bd81cc802f609ba00bd82de802f60eea))))
def a7 : List (Nat × Nat) := [(4,0x6b80fc06e01e), (17,0x7f02ec16c07e02d810007e03801a009803e016), (33,0x1c20c1048822010803f), (44,0x1c00d705d80fc06e010), (46,0x5a60608284130010), (55,0x5fa2bf83f01d40e006702d014e098042016c07e02000f805802200e), (59,0x11104001840b6050010007c02c00e), (93,0x1de09e04801fc0ec06102f016c07e01e), (94,0x34e95503480fc06702d010806102d814004001f00b004401c007)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x818403802060aea008184998167a00eb0b43003ac16ec00eb0581003ac160c00eb09d1003ac0c9c00eb032f003ac15c400eb0595003ac167400eb0395003ac140c00eb0399003ac0e6c00eb00cb003ac2c7c00eb0b19003ac267c00eb0575003ac2ba41291006f852e801be12fa006f82c1801be052e006f859c801be04a6006f80e5801be059e006f8234801be0982015e802cc038c00b30077002cc11cc00b3069f002cc0edc00b300cf02864015614ba005581678015612fa005582c18015616720055812980156052e005584fd8015605fa005582b0801560506005583168015609960055816f801560c5e005583468015605e6005580e58015600020055803d80156078e005582dd8015607860055816c801560b0200558410801561232005584fb80156120200558185801560a3e00558476801561016005582c8801560b3a005582c580156072a00558522801560a06005581cc8015600d60055826e801560b7a0055854d8015600aa0059822980166004600598427801660ec20772802ac297400ab097d002ac160c00ab0581002ac0c2c00ab09fb002ac000400ab09f7002ac167400ab0395002ac140c00ab0399002ac137400ab02cf002ac2ce400ab0253002ac0bf400ab0561002ac0a0c00ab068d002ac240400ab007b002ac0f1c00ab05bd002ac2a6c00ab02fb002ac0bcc00ab02c1002ac1b3400ab0083002ac195400ab03bf002ac0ef400ab0297002ac18b400ab044b002ac08dc00ab07dd002ac23d400ab0919002ac111c00ab0441002ac18bc00ab01cb002ac150400ab0469002ac1f6c00ab0055002cc1dcc00b301e3002cc186c00b3076102664015614ba0055859c80156059e00558185801560a820055828f801560ad2005584be801560b020055807b8015614aa005580628015606be005580298015603420055840a801560ace0055802080156000606aa8029c297400a7097d0029c160c00a70b390029c0b3c00a706970029c18c400a703ff0029c119c00a704af03d44014614ba005180108014612fa005182c1801461672005180e580146056e0051803d80146078e005182dd8014607860051816c801460b02005181678014601160051803c8014600e20051854280146011a005183718014606160051852c8014606da0051828f801460b3a005181298014605060051814b801460ad200518346801460c5a005181b28014605be0051826580146089600518245801461016005181b0801460f3e0051811b801460c4a005180f180146067e0051815d801460342005181b4801460ace0051807b801460046005182a08014608d20051819280146000607628011c1674004703950011c140c004703990011c0e6c004705690011c032c00470aeb0011c2c640ae90021852e8008612fa002182c1800861672002180e580086056e002180008008600f6002181e3800860b76002181e1800860b02002181678008608360021820b80086083a002180048008601160021803c8008600e20021854280086011a0021852c8008606da0021828f8008603ba002182ce8008604a60021814180086052e002182b480086072a00218346800860c5e00218316800860a06002181b280086099600218245800860732002184058008606c2002183cf80086087a0021821c8008607360021810a800860c1600218234800860dde002182a08008608ce0021806580086109e0021858f800860492002184cf8008605ba048e8004c25f4001305830004c2ce4001301cb0004c0b3c001309fb0004c2754001302fb0004c0bf40013090b0004c0a5c001301d30004c01fc11b5000184be800060b060001859c80006059e000181638000600b6000180048000601020001803a800060aaa000184fd8000603960001817e800060002002181b6800860ac20021814b8275200030a5d0000c0024000300750000c27ec000302fb0000c0bf4000300510000c0154000300530000c25f4000305830000c2ce4000305550000c072c000300210000c0204000302c70000c01ec000305810000c0b3c000304850000c008c000302530000c0a5c000300c70000c07c4000309510000c17e4000305fb0000c000400b304c9002cc1c9400b304c3002cc296c00b3068d002cc209c00b30451002cc0fe400b303fd002cc03e400b30443002cc113400b305f1002cc284400b3065b02ba4000614ca000185318000614ba000181678000600120001803a800060aaa000184be800060b060001803d80006058e00018040800060042000184fd8000605f6000180298000600aa0001817e8000600a20001801180006052e0001859c8000603960001812980006018e000180f8800060bf20001815c8000603ee00018328800060c6200018202800060556000182fd8000612a20001814480006050e00018242800060b260001815b800060786000182b5800060b4a000181e3800060b76000182c08000600b200018156800060c160001828d80006056a00018279800060f1e00018037800060ad2000182b380006017a000182be800060afe000181bc800060a06000183c1800060736000181ca800060b3a000182ca800060b1e00018543800060b0e000180008025e1486009782f78025e01de009780178025e014e009782e48025e0b7e009783538025e05b6009781688025e012e00d181f1803460b4200d1835880346095e00d1806581ea2017b0a5d005ec25f4017b0581005ec160c017b00db005ec02f401a3059d0068c165401a3058f0068c2a1c01a305870068c000401a30a430068c034401eb04dd007ac0e6401eb0503007ac27d401eb00ef007ac00bc01eb00a7007ac01dc01eb06a7007ac044c01eb03e30358403be12fa00ef82c0803be167200ef8355803be00da00ef8282803be151600ef854b8143a01a30a5d0068c163c01a305870068c290c01a300db0068c0f1c01a3097d0068c160401a305830068c2ce401a305bd0068c1dd401a30a9b0068c1e6401a300770068c25bc01a3006d0068c141401a30a8b0068c2a5c0a1d) (ReplayFast.packedGroup 4 0x1070a650041c2d0c01070a5d0041c1f2c010705830041c0a5c010702f30041c0f0c0107056b0041c1694010703c70041c16ec010702d90041c1604010704530041c213c010707610041c020c012f032b004bc15f4012f057f004bc0de4012f0345004bc1e3c012f0503004bc0e6c012f004d004bc0e54012f00cb004bc1674012f0595004bc2a34012f058f004bc15a4012f0587004bc290c012f0539004bc1414012f002f004bc029c012f06a7004bc1ac4012f0753004bc028c096d0083852e8020e1686008383e58020e0b26008382c58020e148a0083815b8020e0b02008383f78020e00ae0083852e8020e0b02008382c18020e0106009780918025e0226009780b48025e0ee6009781a38025e06f6009781978025e09ba009781cc8025e0a06009781ca8025e0b3a009782ca8025e151a009782c78025e0ad2009782c38025e1486009782828025e005e009780538025e0d4e009783588025e0ea600978051812da01070a5d0041c164c010703c70041c16ec010703c30041c1604010700750041c0204010705950041c2a340107050f0041c163c010705690041c161c01070a430041c01640a090081852e802060b1600818522802060b02008182c1802060b3a008181ca802060aee00818281802060732008181cd8020609ba00818065802060ee600818556802060046008182c2802061486008182c680206009a0081855d8020612c2))
def a8 : List (Nat × Nat) := [(0,0x35c07e037), (4,0x3041740b502000fc06c01f), (16,0x1ae0c105d02d407e01f), (17,0xe8465f2bf04001dc0e507003041680b004202000f207103081780ac054028013c04000e), (40,0x1ae0c105d010407e01f), (41,0x3ec1dc0e406c032418c0b0053023c10803f), (42,0xff06b83041740b404f010007e03a), (44,0xb4c11104001840bc05b028008003e00e), (55,0x3fc1820b4048821008003f), (58,0xd204001f00ee072838019c0b004802000e406102f01580a8050010007c02000e), (64,0xe8465f2fd06902000f807703941c00d806703181820b405802a010808003081780ac054028008002200e), (65,0x6901fe0fb07703941c00d806b833818c0c105d02d01600a804802100bc05b02000d003e01a), (119,0x3111698aa8110060814007e034010004401c008)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6170089c0e240227078f0089c0134022703930089c05a40227096f03cc403fe012e00ff8041803fe12fa00ff82c1803fe167200ff80e5803fe059e00ff8306803fe0cce00ff800a803fe098e00ff8287803fe084606268006c2974001b00970006c163c001b05870006c290c001b0a8d0006c15a4001b00830006c27ec001b02fd0006c25f4001b05830006c2ce4001b01cb0006c01ec001b02cf0006c003401ff01db007fc075c01ff0697007fc18cc01ff060d007fc199c01ff03f7007fc05bc01ff0173007fc0aac01ff05af007fc0ae401ff04c3007fc159401ff0331007fc0df401ff0389007fc028c01ff000f007fc033c0ba1000d85328003614ba000d84be800360b06000d859c800360396000d84fd8003605fa000d80418003601de000d804b800360b1e000d82c3800361486000d859480036151a000d82b48003600f6000d81e1800360ad6000d82d2800360b52000d82c080036059e000d811b800360692000d800a800360592000d80f18003603c2000d80ea800360722000d82d5800360d2e000d83198003601ea000d81fb8003602de000d80b9800360556000d8006803fe01ee00ff82b2803fe066200ff81be803fe05b600ff8051803fe0a7200ff8026803fe000e00ff805c803fe01c200ff80c2803fe0a0a00ff8089803fe020e00ff8082803fe0fee00ff809a803fe008200ff8348803fe11c200ff82d9803fe07ce06928006c25f4001b05830006c2ce4001b01cb0006c27ec001b02fd0006c020c001b00ef0006c00340d050015804b80056151a001582b4800560106001584be800560b060015859c800560396001582c080056059e00158306800560bf600158333800560b5e0015815c80056098200158261800560662001581c48005609760015805f80056009a0015806d80056019e001582828005612de0015834f800560b9a001580b380056002a00ff81c9803fe040e0356807ac2ce401eb02cf007ac1a5c01eb04070319403be167200ef8167803be030200ef80ec81a5a001b0a5d0006c298c001b00970006c163c001b05870006c290c001b0b290006c1374001b03990006c140c001b03950006c2a34001b05690006c020c001b09fb0006c0bf4001b097d0006c160c001b0b390006c072c001b02b70006c01ec001b05810006c0b3c001b02df0006c112c001b02370006c0d24001b00f50006c1684001b000d0077c0b5c01df02670077c034401df03910077c03bc01ff01d5007fc1a5c01ff0633007fc0fdc01ff016f007fc05cc01ff02ab007fc159401ff0331007fc0df401ff05e1007fc028c01ff0539007fc2aec01ff04c3007fc089401ff05c1007fc2ccc0aad00ef804b803be151a00ef82b4803be010600ef84be803be0b0600ef859c803be039600ef82c0803be059e00ef8306803be0cce00ef82d7803be057200ef8260803be098600ef8198803be071200ef825d803be11ca00ef80b480162001b0a630006c2974001b0b290006c1374001b03990006c140c001b03950006c1684001b02df0006c025c001b058f0006c161c001b0a430006c2a34001b05690006c020c001b09fb0006c0bf4001b097d0006c160c001b0b390006c072c001b02b70006c01ec001b05810006c0b3c001b000d0077c183401df06670077c16bc01df04c10077c130c01df03310077c0e2401df05e10077c12ec01df08e50077c033c01df04f30077c12c401df02d3043b4003614ba000d8531800361652000d826e800360732000d828180036072a000d82d08003605be000d804b800360b1e000d82c3800361486000d8546800360ad2000d80418003612fa000d82c1800361672000d80e580036056e000d803d800360b02000d81678003603c2000d80ea800360b56000d834b800360c66000d8006803be07ee00ef80b7803be02e600ef8155803be0aca00ef8198803be06fa00ef82f0803be0fc200ef8051803be0a7200ef8261803be0c4200ef8077803fe05ba0876807ac08dc01eb097d007ac160c01eb0b39007ac072c01eb0581007ac0b3c01eb00f5007fc099c01ff0511007fc08fc01ff0a07007fc178401ff04c3007fc188401ff0685007fc199c01ff0435007fc0784098d00f584fd803d605fa00f584be803d60b0600f5859c803d6039600f58167803d601ea00ff80ea803fe0d2e00ff8319803fe07fe00ff80b9803fe0cfe00ff81148178201eb0237007ac25f401eb0583007ac2ce401eb01cb007ac0b3c01eb0667007ac18a401eb04c1007ac130c01eb07f3007ac178401eb021d033f4034603c6050a805ec0b94017b00f7005ec0e44017b01e302854025e0b2a009785138025e0b3a009785948025e072a0097826e8025e073205028041c297401070a050041c289c06390055852e801560042005580288015613f60055817e801560ac2005584be801560b060055859c801560396005582c080156059e005581298015605060055814b801560c5a0055822080156088e0055802a8020e07f2008381fe8020e140a008385198020e01f2008382ca8020e05ca0083832d815d200ab0a5d002ac014400ab09fb002ac0bf400ab02b7002ac008400ab00550041c1564010702fb0041c018c010700650041c1584010702830041c0b3c0107097d0041c160c01070b390041c094c010702970041c18b40107044b0041c08dc010704470041c1104010704cb0041c0b7c0107062f0041c1a34010702f30041c072c0107007b0041c16040107006f0041c020c012f0541004bc1cc4012f00bd004bc1d84012f0ab7004b402f614ba00bd84fd802f605fa00bd82b0802f6167200bd8167802f6109e00bd8444802f608ce00bd8318802f6034200bd80ea802f608ee00bd8306802f60bf600bd8206802f60cfa0674804bc2974012f097d004bc160c012f0b39004bc094c012f02cf004bc0a5c012f062f004bc27ec012f02fd004bc1584012f01cb004bc0a14012f0487004bc068c012f0697004bc18c4012f0629004bc0fdc012f01e1004bc18f4012f04c7004bc2ccc012f0207004bc10bc12b9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x630006c019c001b05590006c163c001b05870006c290c001b000d000ac095c002b025f000ac0964002b024f000ac0954002b084d000ac0164002b0015007fc03fc0227019b02874016614ba0059803d8016606fa0059807080166012e00598546801660ad200598270801660b22005982c580166148a005980418016612fa005982c1801661672005980e580166056e005982c08016603c6005980f08016603be005981c880166098e005981a48016602260059834280166086a005981048016608620059824c801660726005982758016607120059828c8016602ce005981988016600ae0059802c81412022704c70089c0df4022700e10089c0ae40227042d0089c130c0227042f0089c01740227) (ReplayFast.packedGroup 2 0x3fe14ba06408032c29740c7d0061852e818da00b30a5d02434005614ba06028006c2974001b00550006c025c001b00210006c0144001b09fb0006c0bf4001b05610006c0bec001b007b0006c25f4001b05810006c160c001b0b390006c0db4001b00650006c0184001b))))
def a9 : List (Nat × Nat) := [(6,0x4001ae0c105d01f807e01f), (10,0xe405a02a014a024), (42,0x1fe0d706082e807e01f), (44,0x3a81cc0e4), (48,0xe405a02b014a024), (50,0xe405a02b01500a5), (65,0x7f021407e01f), (75,0x31183f807e01f), (94,0x2000fe07b03601820b703f01c40d2029), (104,0x4001f20f607403601820b7), (119,0x77035c16e0b3058025c10803f), (122,0x1dc0c7058029810803f), (127,0xb405602a014a024)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd802a80036012e000d8546800360ad2000d80418003600a2000d84fd800360042000d84be800360b06000d859c800360396000d80008003600f6000d82c080036059e000d8006800b600fe002d80168057614ae015d848c8057611ea015d82ce8057602ba016f80b7805ce0bf601738333805ce057201738260805ce0986017383ed805ce1202017380b98081603ba020584fe8280a02e7016100b9c12ec02e7039500b9c140c02e7039900b9c137402e703c700b9c0f0c02e7057700b9c042402e70b1f00b9c2ab402e7075500b9c1e5402e7079900b9c1aac02e700a900b9c1dd402e706a700b9c081c02e7039d00b9c0d2c02e70a7b025b405be02ba016f8006805be14ae016f82ce805be00a2016f84fd805be0002016f84be805be0b02016f803f805be11ea016f848c805be005a016f802a805be012e016f82c8805be0b16016f81f3805be151a016f82b4805be0106016f8010805be05fa016f82b0805be05f6016f82c1805be1672016f80e5805be00f6016f8167805be03c2016f80ef805be03aa016f8263805be0a1e016f834b805be0c66016f8318805be07ee016f80b7805ce02e60205815580816057a020582b2808160fb6020582bb80816004a0205805180816021202058358808160b860205839a80816014e02058154808160022020582cf808160696020581268081616660205810280dae0bee036b815c80dae085e036b839880dae12c20b1280aec003402bb0a5700aec167402bb039500aec014402bb09fb00aec000402bb097d00aec160402bb007f00aec23d402bb091900aec015402bb009700aec2a3402bb056900aec020c02bb002100aec0bf402bb056100aec160c02bb0b3900aec072c02bb02b700aec01ec02bb03c700aec16ec02bb03c300aec0b6402bb02cf00aec0bac02bb025700aec097c02bb014900aec093c02bb025500aec0b8c02bb084d00aec15dc02bb080b00aec253c02bb00f100aec029c02bb012900aec154c02bb068500aec2cbc02bb066700aec2ccc02bb0b3100aec0da402bb01e100aec0d2c02bb050f00aec057406d704c701b5c03dc06d7020901b5c049406d7010101b54154e0b3a055381ca8154e0a06055381cc8154e09ba0553848c8154e0572055382608154e0986055383ed8154e12020553834c8154e02c2055384cf8154e0552055383cc8154e05ba055384a48154e0eea055383238154e08b6060e82a8c2974149d054f852e828120a9b0a5d05004152e14ba09fe82a4c297413dd0547852e827b20a8b0a5d04f54150e14ba09e482a0c297413c5053d852e827820a770a5d04ef414e614ba09da829bc297413b10533852e8274a0a6309cf0531414be139a0a628296c29741495052984e3829820a4b09c505304146e14ba09c0828ac29840a2b0a5d04df4144e137a0a608285c26e414c1050784db829820a030a5d049d413fe14ba0928827ec297412d104fb852e825ca09eb0a5d04b3413ce14ba092e8277c24e414c104ed852e824d209d70a5d04a3413a614ba09948273c2974126104e5852e8266a09c70a5d04e44137e14ba094a826dc297412d904d9852e824da09af0b4304954135613020a628269c2974125904d1852e82272099f0a5d04394133614ba08a48262c2974114d04bd852e82362097309210532412d614ba08c88258c2974120504af852e822fa095b088d0532412ae14ba081c8254c2974117504a7852e82312094b0a5d04824128e14ba08d48250c297412c9049d852e822d209370a5d04454125e12460a62824ac29741185048b852e8247a09130a5d05244121e14ba09108242c297411c50483852e8230208ff0a5d0447411f614ba090e823cc297411950477852e8235a08df0a5d044b411ae14ba08f88234c297412250467848d8298a08cb0a5d047d4118e14ba08fc822fc2d0c1045045d85a18204a08b30a5d04924115e14ba08ee8228c237414c1044f852e8245a089b0a5d04544111614ba096a8221c297411e1043f852e82332087b0b43040d410ee14ba08ac821cc297412190437852e8231a086b0a5d044d410b614ba08bc8215c2974113d0421852e822aa08370b4303e541066100a0a60820bc2d0c0f9d041584048298a082307cd05324102614ba080e8203c29740fc503fd852e81efa07f70a5d040f40fe614ba07b681fac29740f7903f3852e81bea07e30a5d037e40fbe14ba054881f6c29740f1903eb852e8152a07d3056b053240f9e14ba0a4481f1c2974148503e1852f816c207bf059b053140f760b420a6281ebc166414c103d1852e82902077b0a5d051f40ee614ba0a3c81d7c2d0c0ae103ad82bc82992075305a3053140e9e14ba054e81d2c29740aa103a183be82992073f0a5d03cb40e5e14ba072c81c0c29740ea1035f852e8154a06a70a5d029940d2614ba0726819dc29740e810339852e81a3a066f0a5d039240cd614ba05468199c29740a89031f852e81d3a06230a5d02a040c0614ba0514817cc29740e9902f7852e81d2a05e70a5d039f40bc614ba075a8168c29740e3d02c5852e8225205870a5d029e40b0614ba071c815fc29740e3102b3852e81c5a053b0a5d038a40a6614ba073c814ac29740e75028f852e81c4a051b0a5d03a440a0614ba053a813dc29740a6d0279852e81c4204eb0a5d03b5409ce14ba06f68138c29740e710263852e81bd204bb0a5d03874090e14ba0746811fc29740e89023d852e813f204630a5d0274408b614ba04fa8115c297409b50227852e8139a04470a5d02f64087614ba04f480fec29740e6501f9852e81c2a03eb0a5d0272407be14ba076880f4c29740edd01e7852e81d9a03cb0a5d03b64077614ba04f280ecc297409d501d3852e8135a03930a5d03ac4071e14ba04fe80d3c29740ec9019f852e81c2203330a5d03ab4065614be04b880c3c297409510185852e812ba03070a5d03824060614ba04ac80bec297409450177852e8129202930a5d024e4051e14ba04aa80a2c2974146d0143852e81b8202470a5d03974045614ba04688089c297408ed) (ReplayFast.packedGroup 4 0x5182818014607320051826e801460aaa005184be801460b02005180b58014600e20051828f801460ad200518185801460b060051859c801460f8600518129801460ada005182918014605f6005185428014600560051828b80146059e00518136801460526005181488014606d2005183ba8014615a60051807680146164e005182c7801460b0e005181f18014600420051819280146022a0051829f801460c66005180d080146033600518089801460a1e005180d68014600be005183bd81b22004304bb04b7400360002000d803d8003612fa000d82c0800360b06000d859c800360396000d80108003600a2000d84fd8003605f6000d817e800360ac2000d802a800360106000d804b80036151a000d82b480036001a011b817a8046e04b6011b81358046e0536011b81508046e12e2011b80ae8046e0ade011b825d8046e02de011b80b98046e01b6011b805f8046e019a011b83cc8046e01c6011b80788046e0236020584838081613ee0205847a80816005a020582ce808160d560205834c808160aee0205808482caa0237014b008dc2a3402370569008dc12ec0237097d008dc160402370583008dc156402370833008dc163c0237011b0102c161c040b03e304b7405ce12020173803f80e2202df02fd00b7c00c402df003900b7c00d402df0a8700b7c15641201015d84be805760b06015d859c805760396015d808a805760dde015d837680576157a015d850480be2005b01dd0016c27f41405))
def a10 : List (Nat × Nat) := [(6,0xd706082e807e01f), (16,0x5a62aa05840bc050018008003e011), (22,0xee06782e81600af0420100074036), (40,0x1ac42020c005d01840bc05402800fc06001f), (137,0x22810c084), (138,0x57824411e084), (145,0x8002f81660b0055829c140040), (161,0x1a00b0057828012208c), (162,0xafe0910450224068028), (163,0x77839019e0af), (164,0x7883bc1c80af), (174,0xee068030416e0b4048821008003f), (183,0x18883660e001b008403e011), (185,0x6cc1fc0e003000fc06c01f), (187,0x7f83c41de0e4), (190,0x7883bc1c80cf), (192,0x7883b41cc0ad), (193,0x4001e20ee0668324160070), (194,0x7883a81d20c9), (195,0x7f83bc1c80af), (202,0x2bf8270130035), (204,0x1d00cd06483041680b00548244108010), (207,0x3341680a00488234112084), (211,0x8003fc1fa0f907882d010807e03e01e00e2040), (227,0x10007e83c41dc0e406802c0108070), (228,0x1d00d006483101600a00488220108048), (233,0x57827c11e084), (236,0x1a00c1057828012208c), (238,0x6782bc11e084), (242,0x10007e83e41d80bf05a02cc1600ad05002100f8040), (243,0x8003e41d80bf05e02d01660b00568244108040), (244,0x10007e83e41b00bd05a02b01520a004201f00f0040), (247,0x7e83e01e20e407083401820b904c82100e0060), (250,0x34a0f10748324158084), (252,0x3401600a004f8244118010), (254,0x78833418209f0488230108010), (270,0x7883b41cc0cd), (273,0x4f8274136097), (275,0x37817c0a004f8258122084), (277,0x67827c11e084), (278,0x67824411e084), (280,0x4f824411e084), (286,0xcf065832418e084), (287,0xf107703a417c0bb05802bc1520a5), (289,0xf106803241880b00548280122084), (302,0x3fc1e20e407082f817607e), (305,0x2000ff077039017609f), (312,0xd283c41c80be05a02bc11c084), (313,0x2000ff077039016e09f), (314,0x6783301920b405802b41420910470220108010), (316,0x3fc16e0b404f824411c084), (317,0x4001fe0ee072037817c0b7), (320,0x1fe0f1072038417c0b7), (326,0xee068033c17c09f047021009c01e), (327,0x3401680af0568280122084), (330,0x6803241680b0050024411c010), (332,0x6802d01600ad050024411c010), (334,0x3b81bc0d0067826c11c084), (345,0x3b81bc0d0067833411c084), (351,0x3b81a00cf05f02d813e084), (352,0x37817c0b705a027c122084), (353,0x6f02f816e0b4050027c11c084), (354,0x1dc0de0678324122084), (360,0x3b81bc0d0067832411c084), (376,0x1c80d006783241740af05602ac11c084), (377,0x78833c1680ad050024411c084), (379,0xec07083341920b40580244118084), (380,0xd006402c01560a8048823810c084), (384,0x1a507203041620af), (392,0x77039017c0b705802bc11c084), (399,0xe106803241600ad04c824411e084), (409,0x8003c41dc0d006482c0108070), (410,0x10007883b81c80d006682c0108070), (411,0x3fc1e20e407082ec15e07e), (412,0xc905a024411a089), (413,0x78838419e0b404882100e204e), (420,0x3c41dc0e106782d013e084), (425,0x35c17c0a004f825c11c08d), (431,0xd005f02d81600a004f825c122084), (448,0xee07203781a00cf05802bc11c084), (459,0x6941bc0be050027c11c084), (463,0x4001fe0e406f034019e0be), (464,0x1c80ce03881bc0c802f), (466,0xd006402f81680b0057827c122084), (467,0x3401680b0054827c122084), (468,0x660320098048), (470,0x1ac019c04e), (471,0x1554120010), (476,0x16a413c01e), (478,0x174013c01e), (488,0x2e9169c13c01e), (491,0x197816c036), (494,0x1a70190048), (495,0x1a7019804c), (496,0x57f04e0260038018), (497,0xba05a7), (499,0xba45a9), (500,0xd88054), (501,0x38417c0bb05a027c11c084), (502,0xff07d83dc1c80c7), (503,0xff07d83dc1c80cb), (504,0x34a0e105f027c122084), (505,0x1dc0e1067827c122084), (506,0x10007f83f41ea0e405f02ec16e0af), (508,0x4001fe0e406f034019e08e), (509,0x2000ff072033c17c08e), (510,0x4001fe0fd07703901bc0be), (515,0xe4067832c18e087), (516,0x1fe0fd07d839019e0c7), (520,0x6701fc0be01f), (522,0xce06401fc0be048), (523,0x57024003e00f), (524,0xcbc5a60a0030017e0af04000c0052020), (525,0x67024003e00f), (528,0x6941e20e406782f815e084), (533,0x1a507203341600af0500244110084), (534,0x6b107703b01be0d0067833419209104201ec0ba054), (538,0x10007883b81c80e106682c0108070), (539,0x6803341920b0050024411c084), (540,0x1e20ef068033c19a0c904882100e2048), (541,0x3c41dc0e8068033c19a0c90580238108070), (542,0x57024009e00f), (543,0xec06e034019a0b00500244118084), (545,0x1a00b405802a413e091), (546,0xd284001c80c105f02c0140084), (550,0x8003c41c80cf06682c0108070), (551,0x100070834019a0c906082d01600a00488210090010), (552,0x32f06cc1740b6), (555,0x6222bf03401680b0054821009e00f), (556,0x1888120010), (558,0x48013c05e00f), (559,0x67024005e00f), (561,0x2000ff078839016e09f), (562,0x4001fe0ee072027c074036), (563,0x2000f107203401680af05281c0098048), (564,0x1e20d006683101600ad050024411e084), (565,0x3c41c80de0678294122084), (567,0x3c41dc0de0678334192084), (571,0x3c41dc0de067832411c084), (572,0x3b81bc0d0067833415e084), (574,0x3c41dc0e8072834019e0cd0648244108048), (575,0x1680ac054029405a029), (577,0xd006483041680b00488238108010), (578,0x3c41c80de067833411c084), (579,0xf107403841b80d806803241680a0048821c0e2010), (580,0x15fc366035), (581,0x3dc1e20e406f03601a00cf06482d8110084), (586,0x4001e20ee074034019e0cd06482c011c084), (587,0x34e16982200fe072033c1980a104201f80a2030014808002200e), (589,0xbe05e02dc14009f04e8268122084), (590,0x3fc1e20e407082f81680b3), (592,0x8003fc1dc0e406f02f81680b3), (593,0x78833c1680a9050024411c084), (594,0x3f81e20ee072034016008404081c00c2041), (595,0x1e20ee074837c1a00cf066832411c071), (596,0x3b81c80de068033c11c084), (597,0x1fe0e4070830416e0af), (598,0x1fc0ae05401f80de04f), (599,0x2000ff072034019e0be), (600,0x2e806941c80d00678278108021), (602,0x7703901960be05802bc11c084), (604,0xfe07e01f00be01f), (606,0x3c41d40e907203801b2098), (610,0x2000fc07c83d01e20e106f83601a00b005682a814009d), (614,0x2000f907a83c41c80c105f82e41680b30528210080025), (615,0x3f41f20dc06c83581820bc05c82d016607c), (616,0x32f83c01c80e006883381820be05a02c015e0ac054829412208904201a408002d), (617,0x3c41dc0cf06683281920b00470224108071), (618,0xcc06402400a204f), (619,0x6b107f02b81200800370104060029010007c020007), (620,0x1ca0cc06002e816c04c), (621,0xe821a5078839012208404081fc0c2040), (623,0xb4c16006602000fa06102f014004001f), (625,0x19e0c105b82d013e084), (626,0x7f83f41ec0f1072038419e0cc), (627,0x1dc0e806f034019e0c9063031011e084), (628,0x1fe0fd07883901bc0be), (629,0x702070035c19805d), (630,0x1f80e006b83300f805d), (631,0x34e032016c071034010406002f014808002200e), (633,0x69016809e0480184042010), (634,0x8003fc1dc0e406f02d01660af), (637,0x2000ff078839017609f), (638,0x2000ff078839019e0af), (639,0x2000f1077033c19a0c90580238108071), (640,0x1a7019804c), (643,0x19783480ba050827c122084), (645,0x65e0d204001fe0ee04f824411c084), (649,0xcbc1a408003fc1dc0e004f82440c001e), (650,0x32f06902000ff077027c122084), (653,0x2000ff07883b81d80e806f031017c0b4052028013e09c04c022810c071), (658,0x19783660b5), (660,0x1978366035), (662,0x6220480104068021), (663,0xd380f1070834405a00d), (664,0xd380f1068833c05a00d), (665,0x3b817c0b005782a813e084), (667,0x1c80b705782ac14e03a), (668,0x77039017c0b705802bc13e084), (669,0x3041760b705a027c11c084), (670,0x65f0d203041760b705a82a813e084), (672,0x174816a07d03081740ac018), (673,0x3b81bc0d0067831813e084), (674,0x2000f607883b81d00d006683181600a6), (675,0xc440b504e0240082021), (676,0x77034019e0c104f821009c01e), (677,0x3c41cc0dc067833419408c), (678,0x78833c1820b40578244118084), (679,0xc44085), (680,0x1a00b0050027c12208c)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa570027c0f5c009f054f0027c2a34009f09fb0027c15b4009f0b290027c0a0c009f05690027c0214009f00870027c072c009f00890027c014c009f02970027c250c009f062f0027c039c009f014b0027c112c009f02ef0027c0a1c009f02390027c08dc009f07750027c0684009f050f0027c0334009f01130027c1b0c009f051d0027c045c009f01150027c20540add004b80028012e0596004b80008012e12fa004b82c18012e1672004b81678012e0b3a004b82bb8012e0096004f80278025603960095804a803b613f600ed8485803b611e600ed83ed803b6098200ed808a803b602da015e804ac25f4012b0583004ac2ce4012b01cb004ac140c012b0399004ac1374012b007b004ac036c012b0005004ac0f1c012b05bb004ac1604012b02cf004ac0214012b0079004ac2ca4012b0053004ac0a5c012b00f1004ac052c012b00c7004ac0bbc012b0287004ac0a24012b0775004ac0334012b022f004ac1afc012b06c3004ac167c012b03e5004ac043c012b00fb004ac1acc012b0ad9004ac16dc012b00950076c2ba40ae9004f80258013e0b3a004f82bb8013e0a06004f81cc8013e0736004f80028013e0596004f80008013e00f6004f81e38013e0b76004f81e18013e12fa004f82c08013e0b06004f859c8013e059e004f82aa8013e0ada004f85268013e0a46004f84798013e0fb6004f80298013e151a004f80e68013e022a004f82b48013e0ca2004f83198013e163e004f80d98013e0362004f80838013e020a004f80898013e034a05b88025c0014009702cb0025c00040097097d0025c160400970b390025c03b40097004f0025c012c0237004d008dc1554023709fb008dc1f6402370a9703ee403b6055a00ed82ce803b60aee00ed8281803b6073200ed826e803b600f600ed806d803b605c200ed8002803b6056e00ed81e3803b6078600ed816c803b612fa00ed82c0803b60b0600ed859c803b6059e00ed80768046e0106011b804b8046e1652011b82f08046e151a011b803c8046e0212011b82b48046e0aaa011b84fd8046e0fda011b83aa8046e163e011b80e58046e05fa011b857a8046e133e011b82398046e0f32011b83ca8046e05ba011b81ed8046e1292011b816d8046e0eea011b80548046e0d7a011b81258046e0406011b83538046e05da011b830b8046e055e011b83a98046e0d06011b80fb8046e0ace011b807a8046e080a06508076c140c01db03990076c137401db007b0076c036c01db00050076c0b2c01db00010076c0b6401db097d0076c160401db05830076c0b3c01db00530076c038c01db00e50076c03c401db014b0076c25bc01db06ab0076c1a6401db03e30076c161c01db00550076c0a5c01db00c70076c0bbc01db02870076c1dd401db00cd0076c03b402370821008dc27ec02370085008dc1b0c0237010f008dc1d54023706b1008dc1acc023706a7008dc0e8c023703b5051c403b6019a00ed84be803b60b0600ed859c803b6039600ed80a5803b6078e00ed81e1803b60b0200ed8167803b6151a00ed82b4803b6163e00ed8087803b60d8a00ed8361803b6078200ed8042803b613aa058e802ac25f400ab0555002ac15b400ab0517002ac0bec00ab052300064014e0a06005381cc8014e09ba005380028014e00f6005381e18014e12fa005382c18014e059e005385718014e0f32005380638014e052207748006c03b4001b096f0006c2c9c001b03e30006c163c0b0d0005815b8001600020005803d800160786000584be800160b02000582c18001616720005816780016001a000582aa800160ada000583e1800160a2e000580158001600e2000585428001605f6000582918001604a600058141800161232000584fb8001611ea0005828f800160d1a000582ce800161202000581ca8001602d60005806d8001600a200058316800160996000584058001600aa000582b780016000a005380768014e12de005385938014e07c6005382c78161a000b000d0002c1554000b00710002c147c000b00550002c15bc000b02b70002c1f0c000b02cf0002c25f4000b05830002c2ce4000b02530002c2a14000b02830002c01ec000b03c30002c0004000b056d0002c2464000b05810002c23d4000b068d0002c2404000b09f70002c1674000b03950002c036c000b00510002c18b4000b04cb0002c202c000b05770002c111c000b00c70002c140c000b03990002c1374000b039b0002c05ac000b05690002c0c2c000b05230002c0bec000b002b0002c0f1c000b05bb0002c0b64000b099f0002c11cc000b07990002c0b74000b00cf0002c2524000b07750002c092c000b02850002c017c000b01070002c0414000b00cb0002c16e4000b01a30002c001400a70269031a400161672000580d180016059e000584be800160b06000581298001605060005831680016088e0005822080016099600058063800160d1a0005803d800160b02000580028014e0e1a005383188014e00a6011b81338046e10de011b82ad8197a00bf0577002fc155400bf016b002fc0e5400bf0aad002fc233c00bf06ab002fc2c9c00bf03bb0543400160b3a000582bb80016072a00058281800160732000581cd80016078e000582dd800160786000584be800160b02000582c1800161672000581678001606220005831980016019600058574800160342000580cd80016155a000582ba800160ace0005828780016000a06aa802ac003400ab0555002ac01c400ab02b7002ac1f0c00ab02cf002ac25f400ab0583002ac2ce400ab0253002ac2a1400ab0283002ac01ec00ab03c3002ac000400ab056d002ac246400ab0581002ac23d400ab068d002ac240400ab09f7002ac167400ab0395002ac036c00ab0051002ac18b400ab04cb002ac202c00ab0577002ac031c00ab0503002ac0e6400ab039b002ac05ac00ab051f002ac15a400ab030b002ac00ac00ab03c7002ac16ec00ab01cd002ac045400ab0311002ac114c00ab00cb002ac213c00ab0b1f002ac2c5c00ab0249002ac2bc404ed) (ReplayFast.packedGroup 4 0x256009e00958025802560a06009581cc8025609ba009581cd8025600f60095806d80256000a00958165802560002009581e3802560b76009581e18025612fa009582c0802560b060095859c80256059e009580e58025600a60095804180256012e009585948025603ba0095803c8025613fa00958328802560c660095828e8025613f6009583ec802560366009580898025608020095843a802560432009580d280256033a0095822080256089200958236802560a1e0095824f80256012a00cd81328033604d600cd814f80336053600cd857a803360cfe00cd84b880336025600cd83ea8033602020124804ac025c012b0b39004ac25f4012b0583004ac072c012b02cf004ac18cc012b0083004ac0014012b051d004ac044c012b019d004ac143c012b0651004ac06cc012b01a5004ac0164012b09fb004ac0bf4012b01ed004ac11c4012b0001004ac0b2c012b090b004ac27f4012b07d9004ac2a34012b007b004ac036c012b0581004ac057c012b0951004ac17ec012b0217004ac17c4012b00e3004ac03ac012b079904b84014e12fa005382c18014e1672005380e58014e00020053814b8014e0996005385448014e09fa005381848014e08a6005380ee8014e0a3a0053843a8044a009f05030027c0e64009f04dd0027c0014009f02cb0027c0004009f007b0027c25f4009f05810027c160c009f0b390027c0b3c009f05950027c27dc009f))
def a11 : List (Nat × Nat) := [(2,0x6b82e807e01f), (6,0x6220b0830016808002f0140066030010007c02200e), (37,0x358997c1dc0d706702000c205001f808003e00e), (39,0xd6265e077035c10006102800fc04001f), (41,0x3fc1dc0d7067830417603f), (42,0x58418008002f014007e030010007c02200e), (47,0x69d311038019c0c003881b80c205902a0140066030010007002200e), (74,0x1ac41dc0d706082000c205001f808003e00e)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7d1001bc127c006f00f7001bc010c006f0101001bc1f6c006f04bb001bc2bcc006f0127001bc0494006f0a75001bc1874006f061f001bc089410a500318019800c6000a00318165800c6056e00318000800c600f6003184be800c60b02003182c1800c6167200318167800c6057200318015800c60aaa003184fd800c603960031817d800c6121600318238800c610420031848c800c613ee00318479800c6120200318597800c60b22003182ce800c60542003184bd800c60b16003181ca800c60cce003182fc800c6166200318599800c607ce00318281800c60592003182f8800c6059a00318101800c60a1e003183ec800c600d600318158800c6084a003184b8800c6093e0031807b800c6120e00318021800c602ca0031809e800c60202003183ed800c6006200378543800de077e00378360800de029e003780a6800de0d9e003780a880492006700050019c0b2c006700010019c25f4006705810019c160c00670b390019c0b3c0067004f0019c036c0067004b0019c0ae40067003b0019c00e4006705210019c00dc006700330073c155401cf09fb0073c1f6c01cf03e30073c072c01cf0a250073c0bec01cf090b0073c208401cf01150073c05b401cf0b2f0073c2af401cf0b330073c2b9401cf05910073c2a1c01cf015f0073c17e401cf0b310073c1f6401cf08df0073c163401cf03bf0073c095c01cf02590073c052401cf02030073c11fc01cf04bf03034036e000a00db81658036e000200db84be8036e0b0200db82c18036e016a00db808f8036e123200db84fd8036e0ada00db803c8036e146600db806d8039e06fa00e7805180d7201b7097d006dc160c01b70581006dc047c01b70001006dc0b2c01b70919006dc15b401b70a33006dc2ce401b701cb006dc0b8401b70253006dc014c01b707ef006dc1e4401b7011500664013e0b02004f82c18013e05ea004f808e8013e02d6004f80b48013e02c2004f80b38013e0aaa004f84fd8013e12f6004f84838013e0fa2004f85198013e121601a68025c0014009702cb0025c00040097097d0025c012c009f03950027c1674009f05950027c27dc009f03d70027c153c009f0a8d0027c15b4009f05690027c028c009f09f50027c1384009d00a384be8028e0b0600a3859c8028e039600a3812a8028e03ba00cc8027c25f4009f05830027c2ce4009f00050027c0b2c009f00010027c012c009f03950027c1674009f09f70027c15b4009f01cb0027c27ec009f00890027c1654009f0a8d0027c15a4009f054f0027c0f5c009f007b0027c036c009f05810027c0b3c009f09f50027c013c014700cd0051c0454014704590051c0094014702a70051c0fdc014704b70051c1a5c014702bb0051c066c0147050f0051c000c014707630051c1aac014701110051c1d4c00ed002582ca800961672002582a780096000a002580008009607ae002584be800960596002584fb800960ada002582c18009603960025806680096022a0025822c8009613f60025804480096151a002582b48009614ae0025815b8009600f600258167800960c9e002582b28009603420025820180096004a00a380518039e0c6200e7815e8039e035600e780678039e06ae00e781418039e052e00e7811c8031a019f0a7b0067c00440b8100cd828e803360dda01128027c012c009f09f50027c0e54009f059d0027c1654009f05910027c162c009f03e70027c25f4009f00050027c0b2c009f00010027c27dc009f056d0027c27ec009f00890027c2a34009f05690027c153c009f0a570027c01ec009f00db0027c0b84009f05810027c160c009f0b390027c0bac009f02530027c095c009f025b0027c097c009f01490027c1d54009f0b290027c013c019b09d10066c0454019b009d0066c03c4019b00a90066c11cc019b069f0066c1a9c019b00cf0066c07cc019b03b70066c2b440981004f806d8013e012a004f83cc8013e009e00cd810180e4a012b00e3004ac03c4012b06ab004ac2cac0d31004f85948013e09ba004f806d8013e05c2004f834f8013e0f32004f816e8013e07b2004f82758013e0726004f82478013e0d62004f822d8013e014e004f83238013e055206988025c0b84009700050025c0b2c009700010025c01ec009703c70025c0f0c009702d90025c25f4009705810025c160c00970b390025c0b3c009705030025c0e64009704dd0025c012c009f02eb0027c094c009f02570027c096c009f02610027c097c009f01490027c0954009f00830027c025c009f0b290027c2a34009f00790027c295c009f05690027c1554009f09fb0027c2754009f059d0027c11c4009f08ed0027c1384009f0b1f0027c2ab4009f0b210027c267c009f07990027c1304009f02dd0027c2524009f07750027c1f6c009f02030027c2a64009f04810027c1a64009f045b0027c0aa40c8d004b82818012e0732004b826e8012e000a004b80008012e12fa004b82c18012e1672004b81678012e009e004b82ce8012e00960095815580256012a00cd820d803360aee00cd80e680336142600cd8270803360ca200cd8319803360ad200cd80d880336151a00cd80898033603420572804ac0aac012b0005004ac0b2c012b0001004ac2ce4012b097d004ac0b3c012b00950066c1944019b06330066c06c4019b00e70066c132c019b00530066c033401db08f302b64039e055600e7804a8039e12fa00e782c18039e010600e7804b8039e165200e780898039e151a00e7803c8039e080200e782b48039e0aaa00e784fd8039e097600e784858039e13a200e781108039e0982066e804ac25f4012b0581004ac160c012b0b39004ac0b3c012b026d004ac09bc012b01cb004ac2b7c012b0555004ac29340ad9004b80278012e000a004b81658012e0002004b84be8012e0b02004b82c18012e1672004b81678012e00960095804a8039e0aaa00e782b68039e149a00e784798039e099600e780ee8039e019a00e783288039e04da00e7813782b7a019b01dd0066c06cc019b01b10066c21d40225) (ReplayFast.packedGroup 3 0x4b830e8012e0c52004b82648012e017a08148021c0a940087097d0021c160c00870b390021c072c008705810021c097c008702290021c0334008703ff0326400e60002003984be800e60b060039859c800e6059e003981ad800e606ba00398119800e604a60039845c800e6099200398112800e610a6061e801bc25f4006f0583001bc2ce4006f01cb001bc00c4006f0033001bc0014006f02cb001bc0004006f0581001bc0b3c006f04b3001bc242c006f0471001bc2084006f09f7001bc2404006f0a8d001bc1674006f02a1001bc130c006f0569001bc199c006f05f9001bc2cc4006f0aef001bc2ccc006f05f1001bc080c006f0201001bc143c006f097b001bc1f64006f0233001bc1094006f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x790021c021c008700330021c00140087097d0021c160c00870b390021c0b3c008702010021c0834008704c70021c00e40087017b0021c010c009703890025c094c009702830025c031c009701f103384010e02f6004382878010e151a004382b48010e08b2004384be8010e0b020043859c8010e059e004381198010e166e004380218012e0922) (ReplayFast.packedGroup 0 0x21c02240087))))
def a12 : List (Nat × Nat) := [(18,0x19781dc0d706702280a004f01f808003e00e), (24,0x6b80fc04201f), (25,0x6b818407e01f), (27,0xd9835c182084040014007e01f), (28,0x4001f80d706082d814009c04c81f80c003f), (33,0x188825010007e035c1820bd05a02a0140090042010407e01f), (39,0x1a40408184074036), (74,0xaa816103701780a004f018008002200e), (81,0x19e0c105d82dc10803f), (102,0x7703041760b705802bc11c084), (103,0x2280a004a01800b405402000d004401c00b)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5810012c0b3c004b007b0012c0014004b00310012c00cc004b04710012c028c004b09fb0012c01e4004b00890012c010c004b00530012c140c004b03950012c0eb4004b059d0012c0384004b05950012c2a34004b05690012c1384004b00390012c083c004b00b30012c1164004b00b90012c0274004b00ed0012c03ec004b05270012c0744004b04c30012c0e24004b02530012c0a0c004b00250025c18c4009709f10025c03bc009702370025c0a9c009702bb0025c11040097050f0025c12dc009700030025c1aac009707630025c0104009702e50025c0344009500fb82138039a01db05950076c2a3401db05690076c138401db00310076c001401db0b390076c070401db01b100124039e081e0858804ec25f4013b0581004ec028c013b0053004ec140c013b03ad004ec0e54013b059d004ec1654013b00b3004ec1164013b00b9004ec2a34013b0569004ec11c4013b09fb004ec0224013b0583004ec2ce4013b01cb004ec0334013b02eb004ec094c013b0257004ec0964013b0389004ec2ca4013b04c3004ec027401cf00a704eb402ce12fa00b382c1802ce167200b380e5802ce022a00b380c9802ce019a00b3812980e2200730005001cc00cc00730471001cc27ec00730079001cc014c00730503001cc0e540073059d001cc1654007300a3001cc0eb40073097d001cc160c00730043001cc2ce4007301cb001cc1604007306e5001cc00e4016700b90059c02cc01cf09d10073c0f7401cf0115055e4014e12fa005382c18014e0086005381cc8014e0afa0053826e8014e01b60b288021c0a5c008702a101c4400e60b2a00398546800e60ad200398002800e608e2003984fd800e600f200398051800e60066003984be800e60b060039859c800e6039600398167800e600720043810a8010e00a6004381c48010e06f2004381298010e09c200e6801cc00140073097d001cc160c00730b39001cc072c007306e5001cc165400730471001cc27ec007302cf001cc08040073020d001cc131c0073017b001cc00e4008700430076c0a0c01db00c70076c07c40ce1004382ca8010e1672004380028010e12fa004382c18010e03960043801c8010e019a0043808a8010e08b2004381558010e0dca004381008010e098e004380bd8010e08e2004384fd8010e041a004381018010e01120043803c8010e0146004380198010e0062004381678010e0712004381be8010e0466004380128010e0c46004381fb8010e054a0043834b8010e0d56004380cd8010e00820042801cc00140073097d001cc160c00730b39001cc072c007306e5001cc0804007304c7001cc05ec007301ff001cc080c00730471001cc27ec0073008d001cc01e400730033001cc160400730253001cc097c00730259001cc0e2400730357001cc126400730491001cc2b2c00730853001cc08dc0073021b001c4014e00a600ed84be803b60b0600ed8150803b6000a00ed859c803b6039600ed8372803b601b600ed8238803b613f600ed803c803b6165200ed826e803b6073200ed8281803b6072a00ed82ce803b6012e00ed8546803b60ad200ed8051803b606fa00ed8270803b6011a00ed82c0803b6059e00ed810a803b603c600ed80ef803b603c200ed8263803b601ce00ed812f803b6110200ed824c803b6085200ed8219803b60cee00ed80ec803b6035600ed801c80d5a01cf00050073c028c01cf00310073c25f401cf05830073c2ce401cf01cb0073c0b3c01cf00cd0073c009401cf03f70073c06c401cf040f0073c1a5c01cf01d502934014e12fa005382c18014e0542005380028014e1672005380e58014e0dca0053806d8014e08e2005384fd8014e00f2005385948014e09ba005381cc8014e0a06005381ca8014e0b3a0053804b8014e151a005382b48014e0146005381be8014e09c2005380188014e0b02005381678014e04060053810a8014e03c2005382638014e04760053824c8014e05ae0053812f8014e004a005380668014e081a005382078184a006f097d001bc160c006f0b39001bc072c006f0033001bc0014006f02cb001bc0004006f0581001bc0b3c006f03d7001bc0d6c006f059d001bc0e54006f0503001bc0e64006f04dd001bc014c006f09fb001bc2754006f0919001bc00dc01cf04c30073c2cbc01cf05f90073c080c12a9005380198014e0002005381ad8014e12fa005382c18014e16720053803c8014e06ba005381298014e00a600e781918032603260b068029c000400a705730029c2a3400a705690029c001400a7097d0029c160c00a70b390029c01e400a7035d0029c094c00a700530064c0d64019304e10064c16040193007b0064c0f1c019305bb0064c0f5c0193059d0064c0e54019305030064c0e640193039b0064c00cc0193035b0064c0cdc019300cb0064c0b8c019302cf0064c1a2c019300890064c16440193058b0064c0f9c019300310064c0f0c019300b90064c032401cf00a704a7400e60a1e00398546800e60ad20039822c800e609760039801b800e613f600398044800e6006200398019800e6000200398579800e6008200398073800e606b600398261800e600f2003984be800e60b060039859c800e6039600398019800e6059e00398021800e6042a003982f8800e6082600388073c12ec01cf00370073c27ec01cf00890073c00c401cf0af30073c049c01cf00410073c01e401cf00870073c25f401cf05830073c2ce401cf01cb0073c001401cf05810073c0b3c01cf00a30073c012c01cf00db0073c0e4401cf0b290073c0df401cf03930073c03dc01cf04dd0073c040401cf01250073c205401cf03990073c0bac01cf06970073c140c01cf03f70073c0e5401cf059d00124036e12fa00db82c18036e167200db81678036e04a600db8264827c2009700890025c01e4009700870025c25f4009705830025c2ce4009701cb0025c00cc009700050025c1604009702cf0025c0e24009703870025c094c009702830025c27c4009700c70025c03dc0097044b0025c20540471) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x538435817fa00970b390025c0b3c009701c10025c06f40e6d00398434800e600a600398281800e6072a003982ce800e60b2a0039858d800e607d2003983f4800e6078a003982dd800e60b4a003984be800e60b0200398051800e6075a0039805c800e6151a003982b4800e608e2003984fd800e6042600398044800e60116003982c1800e61672003980e5800e6059e003980e8800e60986003981c4800e60afe00398129800e614f2003981cd800e610e2003980ed800e60d2e00398318800e607ee003980d5800e60366003982b2800e606aa0039802c800e614f600398171800e6019600398053800e60df2003984c3800e601320ad88012c0adc004b097d0012c160c004b0b390012c072c004b) (ReplayFast.packedGroup 2 0x9d806f8027601ba009d81bb802760af609f4801cc25f400730583001cc2ce4007301cb001cc11c4007309fb001cc08440073020f001cc014c007301d1001cc130c00730115001cc0aac00730213001cc0b3c00730389001cc0cac00730253001cc00e4013b02df04f84014e059e005380258014e0a4e))))
def a13 : List (Nat × Nat) := [(18,0x1ae0c105b821007e01f), (27,0x4001ae0c105b021007e01f), (28,0x1ac0c105d82dc14208f04201f80c003f), (33,0x10107883040fc060), (37,0x5c02dc1640b0055823c10803f), (41,0x1ac0bc05d82e016e0b2058023c10803f), (78,0xd606701840be01f), (89,0xc105d82dc14209104201f80c003f), (100,0x1fe0ee070830412203f), (109,0x4001fe0e106082ec16e03f), (115,0xd704f027013608f)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xab81be802ae071a00ab81c1802ae0dca00ab8546802ae09ba00ab81f4802ae0ad200ab81cc802ae0f0600ab8270802ae0b4e00ab8059802ae13a200ab8147802ae0c8a00ab8241802ae15ca00ab81ab802ae055200ab81b8802ae06ea00ab851a802ae020600ab8094802ae015600e183638038609f200e1817f803860a1e00e180cd8038603be06628059c2a34016705690059c25f4016705830059c2ce4016701cb0059c0334016702530059c0e0c016703e90059c028c0167037d0059c2ca4016701490059c1604016702590059c0bac016704710059c27ec016700890059c022c016700b90059c0264016700a70059c1aac016702a50059c02cc01c300030070c143c01c3019b0070c077c0c4d00b3859c802ce059e00b382b3802ce096e00b380d0802ce14f600b3823a802ce03560356804cc1694013305a9004cc137401330399004cc1acc013306b1004cc0264016708250470400e608e2003984fd800e601120039803c800e6011600398051800e6004a003984be800e60b060039859c800e60396003982c0800e6007200b38066802ce05d600b38129802ce04ae00b3812c802ce029200b3804b802ce165200b381be802ce070600b38546802ce09ba00b381f4802ce0ad200b381cc802ce0b4a00b383c1802ce09c200b382d3802ce0b5200b38070802ce0166012b81c4804ae0662012b8261804ae0172012b84eb804ae014e012b8359804ae0d62012b804c804ae104a08e08070c25f401c305830070c2ce401c301cb0070c00e401c300cd0070c093c01c302510070c052401c305810070c096401c3025f0070c094c01c302eb0070c11c401c309fb0070c083c01c302110070c084c01c300890070c023401c300850070c022c01c300a30070c009401c302b70070c0b3c01c302e10070c0384025704c10095c062c0257018f0095c0744025700fb0095c11d4025706730095c19b40257048d0095c06ac025701b10095c177c025705e70095c190c0257040b0095c27a4025702a90095c179402570729031c403ee167200fb8167803ee034200fb80df803ee022600fb84338149a01c304710070c27ec01c300790070c0df401c3097d0070c160401c300b50070c2ca401c304dd0070c0e6401c305030070c0e5401c303830070c0fa401c305a70070c025c01c30a8d0070c15a401c304e10070c1e0c01c305910070c2ce401c302cf0070c0cc401c3013d0070c025401c304750070c1a6c01c30a770070c068401c3019b0070c0b6c01c303dd0070c178c01c307f3033f400e608e2003984fd800e6041e00398108800e6042600398044800e6011a0039803c800e6011600398051800e6004a003984be800e60b060039859c800e60396003982c0800e605560039808a800e600a60039801c803860fde00e1804e8038601c200fb807d804ae072a012b82ce804ae0b2a012b8546804ae1636012b822c804ae0ad2012b81f4804ae0256014d81758053604a6014d812f8053604b2014d80a4805360386014d804a805361652014d834d8053609ba014d816d805360732014d82d38053614ee014d806180536079e014d81ee805360722014d83598053615ce014d84a980536014e014d81ba805360cc6014d85158143a025704710095c27ec025702130095c0aac02570b390095c04540257097d0095c160c025701cb0095c0094025702110095c083c025700530095c01e4025700390095c03ec025703950095c1674025705950095c2c6c025703e90095c2a34025705690095c1164025705910095c028c0257008b0095c0234025700890095c0274025700e10095c1604025707ef0095c0214025702cf0095c04ac029b0b2900a6c1374029b039900a6c169c029b013d00a6c18c4029b02bb00a6c0684029b019b00a6c159c029b050f00a6c026c029b001f00a6c000c029b05bf0355404f612fa013d82c0804f60b06013d859c804f6057a013d80d5804f60362013d81ab804f60aca013d8008804f614f6013d8087804f60eba013d8053804f60d36013d81e781be2025704710095c27ec025702130095c0aac02570b390095c04540257097d0095c160c025701cb0095c0094025702110095c083c025700530095c01e4025700390095c03ec025703950095c1674025705950095c2a34025705690095c116402570b1b0095c1644025700a30095c022c0257008d0095c02240257009d0095c0384025705810095c1fbc025700850095c21a4025702cf0095c29e4025708710095c076c025706970095c18c4025703f70095c0af4025701ab0095c06cc025705650095c0164025702e30095c043c0257069b0095c0b6c0257011b0095c0114025700a70095c049c025700110095c1d74025706b70095c1be4025709870095c0ba4025701010095c040c025703cf0095c294c0257038b0095c0dcc02570a69051d4049e0b22012782c48049e1516012781f18049e0762012781d981432023706ab008dc1a6402370a7b008dc2c740237058901f14043e01c6010f84b78043e14f6010f82c480f8a01f7097d007dc160c01f70b39007dc072c01f70025007dc028c01f70471007dc27ec01f7008b007dc01e401f7008d007dc022401f7009d007dc038401f70581007dc1fbc01f70087007dc0b2c01f702cf007dc140c01f70885007dc0e6401f705bb007dc0e6c01f704dd007dc2ca401f70253007dc29e401f70871007dc0bb401f7027d007dc076c01f70773007dc1a5c01f70631007dc0a8c01f701b3007dc016401f700cb007dc03b401f703c9007dc0f3401f70841007dc04dc0da500ed8442803b6013a00ed8434803b60af600ed8570803b60d3600ed8071803b601ca00ed8078803b6163e00ed8359803b6075e00ed81ea803b60d3200ed84fc811ea01c3097d0070c160401c307ef0070c160c01c30b390070c0b3c01c303770070c27d401c3037d0070c157401c303270070c094c01c308710070c15a401c301db0070c2b8401c306970070c18c401c3069b0070c0fdc01c301ab0070c038c01c305650070c29ec06a1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xe182b48038608e200e184fd80386011200e180458038612fa00e182c180386167200e180e5803860d5600e1815280386015600e182878038603be00e180cd802ce12fa00b382c0802ce0b0600b3859c802ce059e00b38313802ce0cca00b3812c808fa015706990055c0aa401570b290055c1374015703990055c140c015703950055c25f4015705830055c2ce4015701cb0055c2bcc01570a2b0055c0d5c015705010055c06ac015701ff0055c09340cad0039801c802ae08e200ab84fd802ae011200ab8046802ae00f200ab8042802ae014600ab8012802ae12fa00ab82c1802ae167200ab80e5802ae0b0200ab8066802ae05d600ab8129802ae04b600ab812f802ae04b200ab804b802ae1652) (ReplayFast.packedGroup 2 0x95c25f4025705830095c2ce4025702eb0095c026402910129859c804a6059e0129834b804a60ace01298175804a6013606b28081c0aac0207097d0081c160c02070b390081c072c020702cf0081c066c020701df0081c02cc020703ff0081c1a5c020705670081c0bac0207009b035940386151a))))
def a14 : List (Nat × Nat) := [(28,0x3041760b7047021007e01f), (76,0x1d00d8a5540a703940dc05e02b814009e00e), (85,0x55408803f81820bb03f014007e030014808002200e), (89,0x2ec1700b0054829811003f), (112,0x18882200fe06082ec16e07e02800fc02200e), (118,0x1ac41fe0f706b033816e09004001b80c2054028013c074030010007c01c006), (125,0xef06b02f01760b7059029c10803f), (129,0x5540a703041760b7054823c10805e02b814009e03f), (135,0x17e82c20ac02f014006002000f804401c00b), (141,0x5fa08802b010006102f014006002000f804401c00b), (147,0x188815802c), (148,0x2aa05381600a604302100bc057028013c07e00e), (149,0x1d00d8a5540a703bc0bc057028013c07e00e)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x418163801060072004184be801060b060041814b8010616720041812980106004a004181678010610e20041813e8010601160041804d8010601b60041853c801060396004182c08010605aa0041806f80106008200e1803a8038604f600e1802c80386022a00e1842f80386108e00e181928038600e200e184fd80386001200e1817e80386156e00e180eb8038603b600e18306803860bf600e1831880386035e00e18230803860c1e0674806dc0ca401b70363006dc01c401b7000900374026e12fa009b82c08026e02d6009b80b48026e0012009b803780cba011703650045c0cac011700710045c002400dd004181f4801061342004184be801060b060041814b8010616720041812980106004a004181678010610e20041813e8010603960041803a80106022a004181968010200eb097d003ac160c00eb0297003ac2ce400eb0253003ac009400eb02cf003ac21c400eb027d003ac0bb400eb0039003ac072c00eb0581003ac18cc00eb06ed003ac066c00eb01db003ac0bf400eb09fb003ac021c00eb0071003ac296400eb051f003ac0da400eb033f003ac167400eb0569003ac03dc00eb0395003ac159c00eb057b003ac2b8400eb009b003ac007c00eb05d30368401060b76004181f480106134200418171801060b02004184e880106075e004181978010600ea004182ca801060186004182ce801060d36004181ca80106163e0041828180106020e004180828010615b20398801cc00940073097d001cc160c00730b39001cc072c00730581001cc0b3c00730471001cc028c007309fb001cc022c00730087001cc0234007300390020c0aac008301150020c0384008302530020c0a5c008300db0020c29e4008308450020c21c4008309f10020c0bb40083027d0020c0b7c0083086d0020c0314008306970020c18c4008303ff0020c06cc008300b30020c0164008300410076c0c8401db03290076c0cbc01db03270076c0cb401db032b0076c03dc01db05190076c01d401db00c30076c1a6c01db0137036840106004a004184be801060b060041859c8010601c20041812980106052e0041853c80106039600418167801060072004184228010610e2004184f88010610da00418062801060c62004180d98010600b20041834b8010605460041806d80106022a004181558010608e2004184fd8010601120041804680106011600418051801060596004182c0801060f1e00418020803b60ad200ed8249803b6151a00ed82ae803b60b2a00ed82ce803b6072a00ed8281803b6110a00ed81cc803b60afa00ed82dd803b6073600ed8065803b2008300a30020c25f4008305830020c0384008302970020c036c008305810020c1e3c008300250020c2ce4008302530020c29e4008301cb0020c0b3c008300390020c2114008308710020c27c40083086d0020c0314008306310020c06cc008300590020c1a5c008303ff0020c02cc008301ab0020c0fdc008308570020c0b7c008308d10020c0aac008304710020c27ec008300890020c02340083008b0020c1594008300130020c038c008300a70020c010401fb0377007ec0de401fb09f5007ec2b840d35001382c08004e0b060013834c8004e14f600138009803f6067a00fd81a7803f6157600fd853580d32018b0b390062c0b3c018b01bd0062c076c0c0100b384be802ce0b0600b3859c802ce039600b380cd802ce03be00b28020c028c0083097d0020c160c008300e10020c0a5c008300db0020c16040083078f0020c0b3c00830b390020c094c008309f10020c0b7c008300250020c21c40083027d0020c0bb4008308450020c2344008300390020c11c4008309fb0020c02340083008b0020c21a4008301cb0020c04d4008300e30020c0104018b00450062c03f4018b01290062c0e54018b059d0062c1654018b0b1b0062c0fa4018b07e90062c0e64018b057d0062c1374018b069b0062c1dcc018b00c5009ec0f74027b013d00a6c143c029b024503a1404f608e2013d84fd804f60112013d8046804f6010e013d8042804f612fa013d82c1804f61672013d80e5804f60b02013d8167804f601ee013d840a804f60d9e013d834b804f60c62013d827b804f607ee013d815e804f60356013d84a6804f60aca013d8093804f60eea013d8008804f6020206b68094c140c0253057b0094c21040af9010381a18040e0a1e010382bd8040e0b2a010381ca8167201fb00e3007ec028c01fb097d007ec160c01fb00e1007ec0a5c01fb00db007ec160401fb078f007ec0b3c01fb0b39007ec094c01fb09f1007ec0b7c01fb0025007ec21c401fb027d007ec0bb401fb0039007ec0aac01fb0471007ec27ec01fb0089007ec023401fb0087007ec022c01fb01cb007ec040c01fb00fd0094c0d14025303470094c030c0d3500fd8020803f6005e00fd809a803f612fa00fd82c0803f6167200fd807e804a6070e0129807b804a60da20129840a804a607a6012981e7804a60252013d823d804f60db6013d81fb804f607560564807ec010401fb002f007ec038c01fb097d007ec160401fb0583007ec2ce401fb069b007ec28bc01fb03d3007ec0f3c01fb047b007ec1acc01fb03ab007ec044401fb0565007ec205401fb03f7009440386167200e1801c80386022a00e181558038608e200e184fd80386011200e1803c80386010a00e1804580386014600e180128038612fa00e182c180386039600e182c080386012e00e185948038606fa00e181c180386066200e185468038609ba00e181f480386017200e182b480386073200e183c1803860b4e00e18070803f6008a00fd8053803f6020600fd8287803f601fa013d815d804f60342013d82b3804f60136013d800f804f6000605be807ec2ca401fb0383007ec0fa401fb097d007ec160401fb0331007ec02e401fb012b007ec169401fb0583007ec2ce401fb02cf007ec04a401fb03f7007ec159401fb0631007ec0af401fb01ab007ec0d5c01fb0011007ec1adc01fb075d007ec03f4027b07f9009ec02640b65) (ReplayFast.packedGroup 3 0x4182c1801061672004181678010604a60041814b8010610e20041813e8010601b6004181f48010601c20041807680106011600418020801d613420075804d801d6055600748076c25f401db05830076c2ce401db02530076c00e401db02c70076c032401db03250076c01c401db000905854038612fa00e182c180386052e00e1859c8038604a600e1801280386059e00e1843880386007200e1816380386039600e18070803b6022a00ed8581803b60c6600ed81b0803b603b600ed8038803b605fa09fa8070c25f401c305830070c0a5c01c30b390070c094c01c301cb0070c0b3c01c303250070c0c9c01c300710070c077401c304cb0070c27ec01c300090070c194401c306330070c20c405f9))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x75004dc0024013704c1004dc01e40137025b004dc097c01370667004dc17e4013701d9004dc0784013704310263401e60982007984fd801e605fa0079859c801e6022a007984be801e60b06007980e5801e60b0200798167801e60ca200798319801e602ba007981358048a00eb0079003ac01c406d90041801c80106004a004181638010612fa) (ReplayFast.packedGroup 1 0x1370039004dc0b1c0137097d004dc160c01370b39004dc072c01370581004dc0b3c01370097004dc11640137))))
def a15 : List (Nat × Nat) := [(9,0x1a408803941b80ca05602a00a0030010004401c00b), (28,0x1820bb05b821007e01f), (32,0xff06082dc10805001f808003e010), (58,0xfe05d010407e01f), (60,0x77030416e0b4048821008003f), (69,0x1fe0e006082e810806001f80d803e010), (77,0x3f81820b704200fc03e010), (89,0x1820bb05b82a411003f), (98,0x7d03dc1760b7053826811e03f), (112,0x7f830416e08402700fc03e010), (118,0x7f83841820b704200fc03e010), (129,0x6b02a00ac028), (148,0x35885801c00d604001780ac050)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3990038c2bcc00e305a70038c00740b91006784be8019e0b060067859c8019e043e0a928015c25f4005705810015c160c00570b390015c0b5c005700bf0015c02e4005709190015c05cc0057007f0015c0a84005704c30015c2a4c06f90019801d80066055a001980128006612fa001982c1800661672001980e5800660b02001981678006604a60019814b8006610e2001980208006600560019800c8019e0f1e006783e28019e0fc200678574812aa005702cf0015c0ae40057002b0033c199c00cf09fb0033c075c05f90019801d80066004a00198020800660f8e001984be800660b060019814b80066167200198129800660072001980e5800660b0200198167800660032006782558019e09920067833c8019e10ba00678033801c600e2008180448020606c60081852c802060b2e0081828f8020606ce008182ce802060ad2008182dd80206072a00818281802060732008181cd802060102008781b08021e0f0a008780658021e014e082e8040c16440103058b0040c0f9c010305690040c29cc010306990040c1a24010302a90040c083c010304c30040c0634010301910040c2ac401030a7d00934019e12fa006782c18019e1672006781298019e0072006781638019e00120b0a800cc00ec00330025000cc0104003307c7000cc25f400330583000cc0a5c00330b39000cc094c003302cf000cc21c400330a79000cc00e4003302c7000cc072c00330581000cc006400cf03650033c15f400cf03790033c0dfc00cf03850033c01c400cf00270033c140c00cf03e90033c16ec00cf09fb0033c002400cf03950033c169400cf09a10033c169c00cf02fd0033c167400cf057f0033c076c00cf01d70033c156400cf05950033c0e6c00cf06330033c1a5c00cf06310033c183400cf05fb0033c163c00cf0a8d0033c0fdc00cf03ff0033c161c00cf05690033c022c00cf03e30033c06bc00cf01b70033c016400cf06650033c032c00cf050f0033c141400cf002f0033c029c00cf047b0033c0f540d650019801d80066004a00198020800660f8e001984be800660b060019814b8006616720019812980066059e001984388006604fa0019801c80066058e001980e5800660b020019800c8019e06c2006782bb8019e13ea006782ae8019e06f60067804e8019e06ee006780388019e0b3a006785708019e0ad2006780b48019e13f6006780048019e0b2a006782948019e0d360067817e8019e0b1e006780718019e03b6006780eb8019e0b0e0067834b8019e0c62006783068019e0bf6006781f18019e07ee006780108019e0a0a006780458019e152e03408020c25f4008305830020c0a5c00830b390020c094c008302cf0020c21c4008301cb0020c1604008301dd0020c132c008304770020c1bb4008306790020c13c400830849056d4006612fa001982c180066052e0019859c8006604a60019801280066059e001984388006604fa001981768006600760019801c800660b020019800c8010601be004180208019e010e006780388019e011a006780448019e06c60067852c8019e0a3e006781b48019e0b3a006782b48019e072a006785708019e0d360067809b8019e012a0067808881b42008300df0020c00ec008300190020c25f4008305830020c0a5c00830b390020c094c008300250020c0b3c008308710020c09f400830a790020c0ab4008300390020c21a4008302c70020c072c008305810020c221c008309fb0020c0024008305bb0020c0bec008302fd0020c076c008301d70020c1a5c008306310020c1834008305fb0020c199c008307070020c0fdc008302cd0020c010400cf008b0033c06bc00cf02070033c016400cf00810033c165400cf08210033c167400cf00270033c019c018303950060c140c018303990060c0e6c018304dd0060c032c018307730060c16f401830a9b0060c1dd4018300b50060c15ec01830ad30060c0394018300f10060c11ec018303d50359402d6079600b581e6802d6108200b580a581afa0103097d0040c160c01030b390040c072c010302cf0040c18cc010306970040c0ffc010306310040c06dc010306650040c081c010304c70040c0ac4010302cd0040c0fdc010302fd0040c037c010300190040c1604010305910040c2a3401030b1b0040c162c010305690040c0f9c010305650040c0204016b050f005ac0134016b00b50060c2964018303690060c013c018307d10060c1674018309610060c0e54018300e30569402d612fa00b582c0802d6009a00b5858d802d607d200b58546802d60ad200b58013802d60ab200b58543802d6150600b58007802d60b9a00b5806b802d6071e00b583ba802d602d200b5826e802d614e200b581cc81fa201370581004dc160c013704f7025f4022e057a008b84be8022e0b06008b859c8022e04a6008b81678022e10e2008b813e8022e0b02008b833a8022e0c7a008b85108022e10a2008b81238022e08a6008b842f8022e156e060e8040c25f4010305830040c2ce4010301cb0040c0b3c010306970040c0fdc01030a8d0040c15a4010305650040c131c010302b10040c0b34010306310040c0af4010306330040c0ffc010300f50040c0bf4010300190040c0b54010305810040c0604010301af0040c06dc010302070040c09dc010300590040c1994010302e50040c1444010304550040c143c010307030040c0134010300810045c009c011705590045c2a1c01170a830045c003c011705c10045c1734011700a10045c035c06e5008182c0802060a1e0081802680206151a008182b4802061636008182c88020601be0081800c8020605aa0081852c8020606d200818027802061212008184ce802060102008b80608022e00160a0e8020c06e40fe9003b801c800ee004a003b8163800ee12fa003b82c1800ee1672003b80e5800ee0b02003b8167800ee0136003b8129800ee052e003b8438800ee01c2003b8076800ee0116003b801d80106016a0040801dc0ae40077003b006dc199c01b709fb006dc075c05f9) (ReplayFast.packedGroup 3 0x1010005c019c001700350005c0b6c001706210005c097c001702290005c0894001706970005c18c4001703f70005c0af4001705650005c0044001706b70005c0114001706990005c1b5c001700290005c2a840017000b0038c171400e305770038c028406dd003584be800d60b0200358080800d6009a0035803a800d613f60035817e800d6012e0035858d800d6006a0071852c801c606d2007181b0801c606da007182ce801c601ee007180b2801c60212007181ca801c6024a007182bd801c602720071809781b42006b097d001ac1604006b004d001ac025c006b0a8d001ac15a4006b04bb001ac2c6c006b03e9001ac01fc006b0559001ac2ca4006b0a87001ac1374006b00350038c001c00e3))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2b0005c025c00170a8d0005c15a4001704bb0005c0bf4001702ad0005c00940017097d0005c160c00170b390005c072c001705810005c0b3c001704c30005c2cbc001706670005c17e400170b310005c2ccc001702c90005c0784001701d50005c0b340017050f0005c049c001704c70005c0134001702b50005c218c001702090005c25c40017) (ReplayFast.packedGroup 0 0x5c0b1c0017003b0005c0064001700390005c01d4001709fb0005c00240017))))
def a16 : List (Nat × Nat) := [(5,0x4001c20c105b821007e01f), (12,0x1fe0c105b821007e01f), (21,0x3660fe06082d010805101f80d803e011), (29,0x1820b704200fc03e010), (32,0x3fc1ac0cf06082dc10803f), (51,0x2000e1067828010803f), (77,0x1a407e03e01ea0b4), (90,0x4001f40f406102f01540a003c)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x2d30003c288c000f028b0003c29bc000f06b70003c005c061d000384be8000e0b02000382c18000e1672000381678000e0006000785198001e01060007859d8001e04a60007814b8001e060e0007859e8001e01ee0007818a8001e0632000780198001e04fa08708001c0b1c0007097d0001c160c00070b390001c072c000705810001c0094000708690001c00e40007003b0001c0064000700970001c01d400070a8d0001c27ec000700090001c15a40007002b0001c0044000700070001c0bd40007025b0001c09940007029f0001c0a840007016f0001c05cc000700dd0001c002c0007004d0001c000c001f059d0007c295c001f05290007c0e44001f058f0007c030c001f05870007c1a6c001f03e300104002e12fa000b82c18002e1672000b80e58002e059e000b82878002e0336000b83a1818ca000f00250003c0064000f00110003c0b1c000f00390003c01d4000f00090003c025c000f003b0003c21a4000f097d0003c160c000f0b390003c072c000f02cf0003c002c000f00070007c1834001f05fb0007c199c001f04c70007c0ac4001f04230007c107c001f000f000ec143c003b019b000ec189c003b0535000ec08dc003b024102f34003e059a000f803a8003e13f6000f80b98003e01ba000f804b8003e02de000f80048003e0056000f85468003e0ad2000f825d8003e05f6000f84be8003e0b06000f859c8003e0396000f82c08003e009a000f80018003e0b3a000f84fb8003e14ae000f82948003e004e000f80318003e150e000f85418003e01c6000f80178003e008a000f823d8003e003e000f81e98003e096e000f834d8003e0f76000f8007800760232001d81c9800760d6e001d810380d5a0007097d0001c16040007004d0001c01d4000709fb0001c05cc000700dd0001c025c0007016f0001c2a34000705690001c12ec000708870001c2c6c000705830001c0e54000705030001c0e64000704dd0001c2ca4000705bd0001c2a6c0007007f0001c0074000705770001c042400070aad0001c2c4400070b1f0001c1aac0007069b0001c1e54000700030014c0f4c005300a90014c27e408f5001d84be800760b06001d859c8007604aa002c8003c0b1c000f00190003c00e4000f00750003c27ec000f01730003c0094000f00110003c0374000f00970003c00ec000f016f0003c0024000f002b0003c221c000f097d0003c1604000f05830003c0b24000f01e30003c077c000f01e10003c143c000f04c70003c0ad4000f0007000ec1674003b0395000ec140c003b0399000ec1374003b0b29000ec1dcc003b05bd000ec2a6c003b012f000ec03dc003b00c3000ec1b44003b0137034d4001e12fa000782c08001e009a0007804b8001e151a000782b48001e09760007852b8001e0a52000781c88001e150e000780618001e000e001d800e800a60b9206aa8008c025c00230b1b0008c0fa4002308690008c15ec002307e90008c0e54002303990008c1674002304dd0008c295c1651) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x11d0003c0b94000f00090003c0344000f0235000340026062e000982dd800260a9e000982ca800260b3a000981ca800260a06000981cc8002615b2000981768002604fe000982da8002615d20009850e80026061e0009818d8002601a60009809d800260d3e000980ac81af2000f0a330003c25f4000f05810003c2cec000f03070003c03cc000f05090003c0c5c000f05bb0003c153c000f05950003c1674000f03950003c140c000f03990003c2b64000f0b3d0003c0c54000f03130003c160c000f0b390003c072c000f00f90003c0c34000f00030003c0c14000f0a150003c0c0c000f00f70003c0c64000f0a310003c20d4000f031d0003c078c000f029f0003c2894000f011f0003c0484000f01170003c0474000f02e50003c0b1c000f02cf0003c0344000f06190003c0b6c000f04f70003c1a6c000f00e30003c052c000f00070004c0214001300730004c0c2c001308650004c0024001708430005c080c00170a1d0005c14ac001706770005c0aac001705370319400260a9e000982ca800260b3a000981ca800260a06000981cc8002609ba000981cd80026062e000982dd80026083a0009818d80026159206c08003c052c000f00e90003c25f4000f05810003c160c000f04f70003c0b9c000f0a330003c0444000f01210003c045c000f011d0003c2ce4000f01cb0003c0b3c000f09fb0003c17ec000f02fb0003c23cc000f02cd0003c01a4000f00630003c1b04000f05d70003c0c6c000f) (ReplayFast.packedGroup 1 0xf03050003c2854000f03030003c03dc000f03190003c28c4000f08350003c0c74000f029f0003c2894000f00f30003c1424000f011f0003c0444000f))))
def a17 : List (Nat × Nat) := [(1,0x6082dc07e01f), (3,0x6b107883b81920c105b82c015e08503901c40d206102a00fc05201e), (8,0xfe06b015807e01f)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1450 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1450 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1450 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1450 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1450 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1450 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1450 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1450 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1450 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1450 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1450 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1450 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1450 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1450 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1450 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1450 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1450 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1450 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1450 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1450 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1450 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1450 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1450 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1450 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1450 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1450 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1450 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1450 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1450 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1450 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<1450 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<1450 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<1450 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<1450 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<1450 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<1450 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<1450 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<1450 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<1450 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<1450 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<1450 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<1450 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<1450 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<1450 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<1450 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<1450 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<1450 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<1450 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<1450 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<1450 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<1450 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<1450 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<1450 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<1450 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<1450 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<1450 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<1450 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<1450 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<1450 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<1450 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<1450 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 64, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<1450 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg62 : ∀ i : Fin 64, outRef (3968+i.val)%2≠0 → outRef (3968+i.val)/2<1450 ∧ newAt (outRef (3968+i.val)/2)=(3968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg63 : ∀ i : Fin 28, outRef (4032+i.val)%2≠0 → outRef (4032+i.val)/2<1450 ∧ newAt (outRef (4032+i.val)/2)=(4032+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<4060) : outRef i%2≠0 → outRef i/2<1450 ∧ newAt (outRef i/2)=i := by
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
            · have h := routePg63 ⟨i-4032,by omega⟩
              rw [show 4032+(i-4032)=i by omega] at h
              exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<4060 → wantedMask (newAt (0+i.val))=get4 s18 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<4060 → wantedMask (newAt (64+i.val))=get4 s18 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<4060 → wantedMask (newAt (128+i.val))=get4 s18 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<4060 → wantedMask (newAt (192+i.val))=get4 s18 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<4060 → wantedMask (newAt (256+i.val))=get4 s18 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<4060 → wantedMask (newAt (320+i.val))=get4 s18 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<4060 → wantedMask (newAt (384+i.val))=get4 s18 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<4060 → wantedMask (newAt (448+i.val))=get4 s18 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<4060 → wantedMask (newAt (512+i.val))=get4 s18 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<4060 → wantedMask (newAt (576+i.val))=get4 s18 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<4060 → wantedMask (newAt (640+i.val))=get4 s18 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<4060 → wantedMask (newAt (704+i.val))=get4 s18 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<4060 → wantedMask (newAt (768+i.val))=get4 s18 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<4060 → wantedMask (newAt (832+i.val))=get4 s18 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<4060 → wantedMask (newAt (896+i.val))=get4 s18 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<4060 → wantedMask (newAt (960+i.val))=get4 s18 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<4060 → wantedMask (newAt (1024+i.val))=get4 s18 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<4060 → wantedMask (newAt (1088+i.val))=get4 s18 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<4060 → wantedMask (newAt (1152+i.val))=get4 s18 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<4060 → wantedMask (newAt (1216+i.val))=get4 s18 (1216+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<4060 → wantedMask (newAt (1280+i.val))=get4 s18 (1280+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val)<4060 → wantedMask (newAt (1344+i.val))=get4 s18 (1344+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 42, newAt (1408+i.val)<4060 → wantedMask (newAt (1408+i.val))=get4 s18 (1408+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1450) : newAt i<4060 → wantedMask (newAt i)=get4 s18 i := by
  by_cases he0_11 : i<704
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
    · by_cases he5_8 : i<512
      · by_cases he5_6 : i<384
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
      · by_cases he8_9 : i<576
        · have h := newPg8 ⟨i-512,by omega⟩
          rw [show 512+(i-512)=i by omega] at h
          exact h
        · by_cases he9_10 : i<640
          · have h := newPg9 ⟨i-576,by omega⟩
            rw [show 576+(i-576)=i by omega] at h
            exact h
          · have h := newPg10 ⟨i-640,by omega⟩
            rw [show 640+(i-640)=i by omega] at h
            exact h
  · by_cases he11_17 : i<1088
    · by_cases he11_14 : i<896
      · by_cases he11_12 : i<768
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
    · by_cases he17_20 : i<1280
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
      · by_cases he20_21 : i<1344
        · have h := newPg20 ⟨i-1280,by omega⟩
          rw [show 1280+(i-1280)=i by omega] at h
          exact h
        · by_cases he21_22 : i<1408
          · have h := newPg21 ⟨i-1344,by omega⟩
            rw [show 1344+(i-1344)=i by omega] at h
            exact h
          · have h := newPg22 ⟨i-1408,by omega⟩
            rw [show 1408+(i-1408)=i by omega] at h
            exact h

end C6NextNew
open Replay ReplayFast C6NextNew
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
