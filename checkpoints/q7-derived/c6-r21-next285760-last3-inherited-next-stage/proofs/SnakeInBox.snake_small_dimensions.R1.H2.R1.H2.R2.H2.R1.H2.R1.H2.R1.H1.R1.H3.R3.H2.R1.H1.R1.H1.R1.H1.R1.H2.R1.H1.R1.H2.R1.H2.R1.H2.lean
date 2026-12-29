import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
  let v : Nat := (if page < 13 then (if page < 6 then (if page < 3 then (if page < 1 then 0xce03340cac32f0cb8f3b0cb432904a4f3a0674f323cc4f30abf8e2e16d07022c8eb1c0908243091487d091826209483250c6890727f49c226ec9fe270c9bd063c9b621380de03600d7034c0d2241890003440d0033c0ce07201ca07401e6148851e145c510143c31c00140a0026c168 else (if page < 2 then 0x4a1d7ea4a90cd15878cd44a1929a5820b502d390b942d4b4d0004b484218b4a42854d72e32ba0ae1ab79ad4961f57fc97125cc97a27489d13d5eb78ad46b1f223ceb7224489d248d3c44f053b84ed53aeaddeb50ac784a93c0c4ab1360f5114fcf493d22b4fac742860a24eac0a3429d else 0xafa84f515e9a496fa1be568eabe9af2abaeadf2b55ac8c41f10844221130434adb9bdf0ec5be46f59bd4af26b7bad52b220b002c30b382df0b51b5d67399c768b9a3368b1a29674c107040d9de040410003f80fd67180fcae86b87adeab53ac84d2034893243520d3934c56d95fc1288)) else (if page < 4 then 0x6df8c09311cc436decc086de8c3730d8c047a54c357a51b6530fcc0630f9b7230cdb647a26b58ac99a1726449a0282ca1b6936bfeafaeb57ac948cf23488dd25499ee25419ec679894a6795dd5203880c1f407ce1f35b5a1fb47ec726c7c56cf1b3b1ffdd531f2db4e6d347ea722dc8a else (if page < 5 then 0x4d59dde8511ddd84da13886912f776192d286892f57611d8043f50fb45490fa45350f7451d0f84526c00afb6bceae36b80ad66b273738dd1378cddc375a0007e3ddd0758603c75bcce075b5f4e7d35d5f759abf58054c877324c9d72a5fff731dcc37a8cca07a85ca872f5cbc7a68c0b else 0x25926c099f256719a866e9636635961265098c850b16a45a6950253f94f835e649e0cb642591e830591164860c464ae24464960c8b102c3faeaab5c5dd57705e5229585f56f35c0614c8ad9645591154e7af95727aeac35b07ac01afbabcfaeceba8ae3ab81ad6ab284d1d3634d3135d))) else (if page < 9 then (if page < 7 then 0x3e7255b3e6e55a9564f9a955e5563b40dfa37ece0237fce5099ee72b99ce6729d5e67699d671f9c7a66f9da267999e27229c86670331a73c9ca4acd2c10ad12b94ad831d4c7431aa5999660c6e9af26bb9648c719bfe6fe9ad89a928c0a2f954254e953254b95288e723a08ea259e6ca else (if page < 8 then 0x620988164ed93864e593a9e4678d5f5981c6096770607a88060868d99db687ca3fe87ea35a8e95b357095c5673ba0fd7129ce28b8a0e97149cea83ea35283da2da8d557155e1575d5c7574682aa2b148f53014aa524149ba28539d4e793a0a28e8a299252314971235490a66095da825 else 0xa70e98ea791d3b7495d2674c9d2da60e9ba99b262f7209c5871adc5a7185bca703a9b9a6d5c0aa6ca9b1a67657b6c99afa6bedafe6c25b036eb1baa6ed65b06ec25ab6eba5a9a515bb36eb693f69a5a68699e560957e55ea5459aa66ad9ada549a07a51da0693ca942a5067806281889)) else (if page < 11 then (if page < 10 then 0x807aa21a7269cc7e01fa97eb67407ece7469cfe99c7ec27439cf6999a879fb29d1699b9d12a1ba8e1f357c5df187c92719a61aa12a87de837999e7979a1e727b3a95877f9dff78b6a0aa825dc07711dec9a41de877c26899a229959a3268ba71e686a64298f9a3e9e39a1e9919a2a9c4 else 0x889a22589562568976259a7fa25aaaba199865219086f6885a7b2889a7ba15caa4e125853a154a11a845855e84ba68a99fa9fe9a1aa220fa82ce0a783920e09e620e1838a79683a67999e5e79c80c602d814a053815a9e5a79a9e8a8e5fef7fba01d808201aa72e9ce807ea22a72a9cd) else (if page < 12 then 0x1a9264c0bc2478920a486a49a489a4a6a73a4b2a76aae692d917a45ba42e3f58fc63f08fb63ef8dca9058de2907a3923368cba32d8c9e32b8ca68eaa3c2a4aa3caa49a9368f1aa522a98b028dda37ea3d8b2a8e3a9068e1a8fe29ea3068c3a8922a4a322a28a316a26a24622e888e22a else 0xf403c721e03b789160087389ba16e7db626d09b416d016ea55b5140426505e317cc103038bea2e9c83720d48281f947d91e9c73691f6467ab86ade8ce2acdab0e2408672a8fa9ca037a962a43a8d1e8878129f17505c886f4a98d689d9b6a4916d85346873a0ce819382271d9bee6b5)))) else (if page < 20 then (if page < 16 then (if page < 14 then 0x25087906dc110062c0cbb30acc0b2f2381875e1d381920637bd1e477449c3670c1c2a6ab245f662d98565e584d56b9468514544b48111d93f964383a90ea23a70a8c2a14a8290b887621d487421cc87221c086f21b486c21ac87b21a8869219c865218c86221e885f217063f16ce42c else (if page < 15 then 0x46d9c003e4d9f889b616e8429e1c6fcd50a5e28c9654217395cdd1ae46bd7361d8137441cc71e41c527541461835e784865e584773bdc47311d4ee711d11b33b911ba4698ef803a4edd33709cb243974e329887121a085e217486e219085b216848702d00b202c00d902cc0b1028c099 else 0xa0de8769a0e87598b2646a44a63fa05e63ba04e89d98fa895a03a87098f286ca03686aa19a864a04a4ea9da676799567059d6275698e26c9979a9049dbe7639d6a4d9935e63698d24d59572551953e546951254194da53494c652d9576555952253c93c64e993724d292a5cdc736e177)) else (if page < 18 then (if page < 17 then 0x924dcc97a201053c837661f4cf38f5a21c88682a972068b0a2cea18a2caa17ab028b1a74e9d0aa129d2aabea82a746aa9a70686ea702aabaa32a89a052960a57e7e7aab2a85a9f69bea6eea52a6f6a14a6f2a4ea2fa759a4368bda3fa8bca3f28afa1a2900a2ba8fb9a168979a12682 else 0x83f0cff52e122241acd4f49bddd64e8de7e7198db29765151364d47595fcd5088806805200d524d5223c88d42d5626d89f0f867f19f1465847e8f089ef02e397c146648f467f8c954b636942388f894ab95f5a869605d872b0c29730f429e21fcdd02c6e31e8e325e422fe5f6a159cb0) else (if page < 19 then 0x6c4cbda19dd6361b3acb588c26302afdbcb6b2e2155dde31b2c75e4371a4b1e10102c1779199909b58904095b129ca069c8204ae008b623a878a88c9444ffb3fd467b3ffd89e9004275988424c114657734a4d73099134b280650a62102b2925a3d1944d89a0b466078db5d008f49c23 else 0x19c06a0190066018806101b006d32c0caf3a24c8b2164858047c3b35cbd95b65620b57f0a465b2f6cb8b2b6ca9b2a2ca2b286c9ab26633777e43dc4d0628171c00b6946964909644d18930721032122d667532b4009b4b1f2452143f27dd6b29ace19c89836c6d87981f95ce48fd029))) else (if page < 23 then (if page < 21 then 0x6a08ae98e52227195d4c46b55ac12ab0d404de0db0837cd9a7bf925058757ec586d7ef34c251f94865ec6b08db918246668e361ee87993219f58ad7471a5102ac97d772cd236483a3ee225cad59f9a5bd8d0569e75b95c28fa5fe16c2147f8c04b300e58e660dd439d100840801a0060 else (if page < 22 then 0x76f23ea3761e7d1335f20776179046315d090fc5c07f98dc116e9a7a79ed57669edade9fc95cf5280dc21729ffd6b5187aa31c3fb3898aba109e51987fd4bf52b04c945b442621dcaaa0fea5d78f225f98eedac61841ea28850dc31a327cd51cd5eb5c84e849fd958d79ea39034867d7 else 0x7ef23044928a5010e85d96b9c234407d49f8f04cae7a1223e485d0344cb13316c72604619a2ee19f23d479d066519f98628cca3fb4540ac76bb82f6023012508c8dfe8f121ac09f80730711c75882245340dc2ef879c28b396e0d90e522229a042f20db825a0bd002974a95474d15899)) else (if page < 25 then (if page < 24 then 0x42e14c28ded26e01545be6b940750fe008207822e332a58530a5a388221632f8c15f168c21f1d17adb218e2d47b19840c7713a3076b5e3cd32b4d3c2b4807103840e0484dc627c4a5298baa3b8933c23939fcb180db43706bfc28034165c59fd0d4335080dc94dc7b60b2e3b933d2859 else 0x516d06709700e68df58410940a4f3fe075c86791d3478643e6a1c35915441fc91023156b6c1d90ae84392a3423f56ada728c7e2cc717c3748b3638049c94a806e00720a497e5105427803fc10971821798dfcdf64d60d3f09e8d072a1c80f70a47c356bc1fb8c68037271192356cecc5) else (if page < 26 then 0x8f65aaa6c340fb9708888043010d03c61ce873da995168e0122b4085021025e043c273358e0ca09d921448e1aa964912cd7a7c47c66f00b767cc080041808f33e810e07e40818318d1a5f980df6dc5eef2b7843d8e0d0b61e4c65947240f98df9a328e140c903b408701461781f3cb4f else 0xb5947771dc9203364408e6aa0cf6091d21c09f06bc0150bf30388b1502edde788ca41c18187c26a2061a0414e4e18b40da)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 13 then (if page < 6 then (if page < 3 then (if page < 1 then 0x22dd21d8cf088db8d5cc68ecc90d923c5d206f25e30eaa8b10fec89b4a840760000ea84e6491e17445cf095c8ca4e308b20c4dcbb92382503904ea707aa61523a5ecd7a403ab7c864ee77dc29e09a0265249807506d8975071de8f07181dc087468572ace1b2c143120c524db08f4306 else (if page < 2 then 0x1740896b8d6314099a69db8d68b40928cf41d2243779b13cd6bf1b2a4374a7c73d1557114867f19e1fb322c46af916461e8ed05c101665919611cc822d1f1222222c14e740b2a569caa5a143004eae63a4cb05d32da1e4f17554f59addccb4ebc23890cc6a090e026d03a05d4103837e else 0xaa13b25274d671f7d3aa0154afe2c083116b7c8d03769baf040d8db3bf6e35742e0d792342451de1f1510b5f204cb5d9c2c2c28a2071dad5f49cdd1d760fc99f8e1d0ea1b4f6cd4899489c8a47388d7603e23ac85361c953c98c176653f791f2e35094d38b90f12938eb4691b8d4891)) else (if page < 4 then 0x22126276d76e351e1904e131c43f1d0a26d89fee3590c485709728a8b8d40dc9a45e53036ee356be54bd2260886215926e33d504644488aa0a8ae354f22633848e35b589e9279230a1109be12179482392c794bb9c419a15705c9ab8d663b447e43a8ee5b36823a3d412414e9b8d42ab else (if page < 5 then 0xb8d55238f19e8d02261087e7935fb8d6e35b8d4887761889773e24362248124b8d667f2a604442a694c052fee3573ccb29b8d52834a753acb8d4889b8d529c2cd0b2d73dae35b8d667d7630280222ae35182e23d7bd9b7bb8d68200a04282b8d6e35b8d42830a1ae357c5d1a71e1c06f else 0xb8d6e35b8d6e35b8d6e35b8d635c88bee35b8d48900b76e35b8d6e35b8d6e354ea6e35b8d64b83bea440b8d6e35454ae35b8d6e35b8d6e35b8d6e35b8d6e352d9824976863c5223c2d353c24392282e3522f23858e86e35b8d6e353b42e3522bae35b8d5907b8d4ecf02089d44ee2e35))) else (if page < 9 then (if page < 7 then 0xb8d6e35b8d6e35b8d6e35b8d6e35388150207621540b7ae35b8d6e35b8d6e35b8d6e35b8d425176d2e351126e35b8d52ceb8d6e35b8d6e3508aee35b8d4292b8d6e35b8d6e35a6392928ef2e35766ddc303cee3588c0289b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e3534fcda2 else (if page < 8 then 0xb8d6e35b8d6e35b8d6e35b8d6e35a25ee35b8d6e35b8d6e35b8d6e35b8d6e35b8d63cfb8d5cdcb8d55254caee35b8d5b3fb8d6e35b8d6e35b8d6e35b8d6e35b8d6e3509f6e35732927bb8d6e35b8d6e35b8d6e35b8d6e35494ae3573b6e35b8d6e350b7ee354ae2e35b8d638db8d6e35 else 0xb8d6e35b8d6e35b8d6e35b8d6e350892e3558fa49277e2e35b8d62c2b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e3501cee35b8d4faeb8d6e35b8d6e35b8d6e3593bdcee73dee35b8d6e35b8d6e35b8d6e35b8d6e35)) else (if page < 11 then (if page < 10 then 0xb8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35 else 0xb8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35) else (if page < 12 then 0xb8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d40b1b8d58c3b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35 else 0xb8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35)))) else (if page < 20 then (if page < 16 then (if page < 14 then 0xb8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35 else (if page < 15 then 0xb8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35 else 0xb8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35)) else (if page < 18 then (if page < 17 then 0xb8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d4aedb8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35 else 0xb8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35) else (if page < 19 then 0xb8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35 else 0xb8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35))) else (if page < 23 then (if page < 21 then 0xb8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35 else (if page < 22 then 0xb8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35 else 0xb8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35)) else (if page < 25 then (if page < 24 then 0xb8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35 else 0xb8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35) else (if page < 26 then 0xb8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e358b6ee35b8d6e35 else 0x2e35b8d5d083500e455312e358b1ae35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e35b8d6e358b4ae35b8d6e35b8d6e35b8d6e35b8d6e35)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 13 then (if page < 6 then (if page < 3 then (if page < 1 then (0x2a40d2029004e901c80a4013a4052025004d480a404e009d20290138027480e4052027e4052027004d202701280264c0a603300d805c027011001a9c06e029013ee029013801e9c05e029013e701780a404fb80bc05202790842704142041010c8014004001080780380180086102080840238408202100cc642231802c00e004001900b00500111804c00e004001900b00500111804c016004001900b00500111804c016007002000c80580291804c016007001900b00500111804c016007002000c80580111804c016007002000c80500113205900c8026c80840320099902c806402bdc0ae03700bd902b806402fc80dc0320179702b80dc02f2e05700c805eb80dc032017dc032017003d700f806402f1404a015006801c00c00540252a05500a80165406a015002d501a805400b5403a015002ea01d00a8016540aa01900ad501a806402b2a01900a8016a806402a005d4032015002f4032015002c400a0030010004401c00c004440120030010004401c00c004440120050018004401c00c004440120050018008002200c00448823c02200f8f027804401f3c05e011007cf00f804401f7807c02200fe4052019004c2011004800c00400120060024480a401200592019004801648064012007,0xe7e0e4f0e210df30dc40d960d680d3b0d0e0caa0c7b0c4e0c1f0bf10bc40bae0b7f0b1b0aed0abf0aa90a4509e1097d091908b5085107ed07be079007610733070506d806a9067a064c061f05f1058d055e052f050104d304a604770449041a03ec03bf0393032f02cb0267020301d401a501770149011c00ef008b005c002e0000) else (if page < 2 then (0x3f80fc06e02fbf03f810407f7e04101f80be080fc05e01fbf02080fc06f0407e03700fc101f80dc05f0407e03b017c101f80ec06f720390148067c80e4052019b902080e4053e4082039014c101c80a40337203901a80a7901a80a403304072035014f20370148066080e406e029f203901b80d7901b80d40333709acdc25f37094cdc233fc0ee03f01bc101f80e406f3605b00f8070037019009802d3605b01d8070037019009802d3605b01d807c03801b809802ddc06e02700bfe037013805ff01b80cc04f35094cd423335088cd016803c01c00d406402400a4d016807401e00e006a0320124d016807401e00d406402400a4d016807401e00e006a02400a720350198056cc0e6037019d980ec06e033b303980d40676603b01a80cf980dc06a0339784a65e1199784465c0ae01f00c005e02a013003a5c0ae03700f806002f015009a5c0ae03700c005e02a013003a5c0ae03700f806002f015003b780fc05e027fc05e027007ef01780ac04ff80bc056027948466521119401a007003001480980480089402a007003001480980480089402a00d003801800a404c0249402a00d003001480980480089402a00d003801800a4048008,0xdc20d940d650d360d080cd90cab0c7d0c4f0c210bf20bc40b950b670b390b0a0add0aaf0a820a540a2609f909e309cd09b709a10973094508e1087d081907eb07be0791077b0765074f06eb0687062305bf059205630534050504d604a80492047c04660402039e033a02d602a8027b024d0220020a01f40190012c00c800640000) else (0x53c2934e06701b80bc050027811801d7c09e047007ef02f813c08f9e06f027812f7817c09e04bbe04f025811e9a149a685069a137a684a69a119a684469806c02e014009a04a0220032980cc02e014009a04a0220032980cc036014009a04a0220032980cc03601700a004d0250032980cc03601700a004d022003296127cd06581340974a06501a80b404e02581080159605b027812f2c09e04d025db0278134097490a0d242534908cd242234803401600a004902301100114806401600a004902301100114806401a00b004902301100114806401a00b005002481180114806401a00b0050024811001192069028812748164092045b2051024811748144092047c702b812408f8e04f024811eb813c092047c9062812408b8a05502280171409a045002e2815409a045aa04d022801714092045002e5024811400b54092045002e281340920459a049022801682135a084be82129a0846682111a0020008203e01e00e0060020a0030008203e01e00e0060020a0030010004101f00f0070030a0030010004101f00f0060020a0030010004101f00e0060020a0030010004101e00e00600208203f01e80e70417e04101fdf80fc06e02f,0xdc30dad0d490d1b0ced0cbe0c900c620c4c0c360c200c0a0bf40bde0b7a0b160ab20a4e09ea09d409a50941091208e308b5089f08890873085d07f90795073106cd0669063a060c05de05b005810552052404f504c604970468043a040b03dd03af03800352033c0326031002fa02e40280021c01b8015400f0008c005e002f0000))) else (if page < 4 then (0xd903c8164093e40b204900cec81840b2019f206102c8067640c2059024e102c8124033e40c2059024ec81640aa019f205902a8066c8154092019d903081640ab840b205500cf903081640ab840b2055024f902c815c033640ae04900ce102c815c033840b2057024d902b8154033640ae055024e102c815c0ab5708cd5c2235606b01d80bc05802b814808d5606b01780b0057029011802d5606b01d80bc05802b814802d7c0ae04700bdf02b814c02f7c0ae053023d5429b550a4d5423355088d501a805c02c01540a404400a5501a807402c01540a404400a5501a807402e01600aa04400a6a81740aa015d502e815408baa05902a8057540b2055022dd02a814c08b640aa05300ad902a814c08b020710308147440e2051008f10308144023a2051024804788144092011c20510248047881840a2049e205102680470814409a011e2061028813688134092011e205102681270814409a049e20510278047881840a204fa204f02480478814409e049c205102781268813c09a011e205102781370814409e04d,0xc400c110be30bb40b860b570b290afb0acc0a9e0a700a410a1309e509b70989095b092d08ff08d108a30875085f084907e50781071d06ef06c10693067d06670651063b05d70573050f04e004b104820453042503f703c9039a036b033d030e02e002b202840256022801fa01cc019e01700142011400e600b8008a005c002e0000) else (if page < 5 then (0x17007802000e206c0340140061e20710348147c4102071034c081c40d20518103881b40d30207103781a7c41de071037f781c40de02fef03881bc09fc40de04f017f781fc0e206ffe07103780bff81c40de04fe206f035813fa40d2049014f90348124053d207103480a7881a4092029f207103480a748194092029e206903280a74819c092029e206903380a6c214db08526c2141b084bec2129b08466c2111b002000c205e02e01600a0020b003800c205e02e01600a0020b0038010006102f01700a0020b0038010006102f01600a0020b0038010006102e01600a0020e104081840bbc206102e81670817c0ba051df02f815c09fbe07f030817f7c0c205f027e102f813c03ffc0c205f027ef81840be057fe06102f815f0817c0ae04fc205f02d813eba14bfd06e81f40bb5c06e01f00c005d02d0150039ba07d02e8137e817409a01dfa05d02a8137740fa06102eee81840ba04dfa06102e8137740c205d02ae102e815403bf40c205d02ae102e815409bf40ba05b026e102e816c09b840ba05b02aec8164092019,0xc510bed0bbe0b8f0b600b310b020ad30aa40a750a470a1809ea09bc098e095f0931090208d408a60878084a081c07ee07d807c207ac07960780076a075406f0068c062805c405600531050204d404a504760447041903eb03bc038e03600332031c02ed0289025a022c01fe01cf01a001720143011500e700b9008b005d002f0000) else (0x35413209500aea82d4132095e10688284123a00b0050024411c08c04458028012208e0460220021a00b00488238118088008688284122089d1050824411b42091046822744142091047d0824411e08dce057027812008f045003b3c11e087007c8823c10e00fcf048823c10f5e091047821e7c12208f043c8822410e0098082040e20418082040e2061810388184083020790388106040f2071030c081f40c20418103e81c40830207d0388186040fa079020c081f40f20718103f81c40830207f0388186fe171be85c6fa135be8466f80fc04001f40f406c02e00f2f80fc04001f40e806c02e00f2040fa05d01efe82040fa0758103e81d40dbf207902c80e7e410207901cfc82040f2069f904081e40efee07702b80dff81dc0ae037f503a815406bea07d03a8157e81e40ea035fa07903a8156e2161b8855ee214db88526e2141b884dee2135b884bee2129b88466e2111b802000e206e03601a00a0030b803c010007103701b00d0030b803c00e206e03601a00a0030b803c010007103701b00a0030,0xc220bf30bc40b950b3f0ae90a930a640a350a0609d709a80952092308f408c5089608670838080807d807a9077a074b071c06ed06be068f06600631060205ec05d605c005aa054604e204b304840455042603f703c80399036a033c030d02de02b00282026c02560240022a021401fe01e801d201bc01a60190012c00c800640000)))) else (if page < 9 then (if page < 7 then (0x16e0a7043809f9c16e0a7043d7829c10e027e7057829c10f6e0af053821ea414e087013db82a414e087af054829c10fc80b4054029414408401260028413c09c04c0240041c00a104f027013009001070030014209e04e0260041c00c00508278138090010608284122021e10608284123c20c1050826784142099048e08284132091e1060828413bc20a104e82470414209d048f0828413a099c105082741334209d04c8247841820a104ff0828413e091c1050827c123c20a104f82670414209f04cd0827c132091de05f028013e096047007be41b20b904ce082e4142099d8050026412c0940440063601700a004c8258128018d805c026412c0940440063601700a004c8258110018d805c028013209404400636414209900cdc8284132019a104c8224033b20a104c8226e4142099044d0826412a019d9050826412b720a104c825684132095044d0826412e019d9050826412f720a104c825e8413209704aeb02d813c09804b824802dae097043805edc12e08700beb82dc12e087d704f825c10fae09904b821edc132097043cf826412e087b404e026012a09204200535013809804a8248108014d405a027012a09204200535416a09500aea82d413a095,0xe090dda0dab0d7c0d4d0d1e0cef0cc00c910c3b0be50b8f0b390ae30ab40a850a560a2709f809c9099a096b093c090d08de08af08800851082207f307c4076e073f071006ba0664060e05b805620533050404d504a604770448041903ea03bb038c035d032e02ff02a9027a024b021c01ed01be018f0160010a00b4005e002f0000) else (if page < 8 then (0x2000c105f02e01600a00204001820bc05c02c0140040808304142041c105c8284083820bd05081070417e0a1020c041820bf050e082fc1720a1fe06002fc1740b604f00fafc16e0af01fff830417e03fff06082fc13f820bf05780fffc1820bf057e082fc16e03fff06082fc16f820bf05b827f0417e0b7057ff830417e0bbc105f82ec15f820bf05d82de020f906082e7001720b605a02a0130038f905c8264073f20c105c80e7e41820b904cfc83041720a9f905c82d4073f20b905a8267e41820b905ae082e416a0a9f905c82dc073f20b905b8267e41720b7054fc83041720b7c105c82dc153f20b905b82d7e41ee0b905bdf02e016e0b2053025806dec0be05c02dc1640a601b7b02f81700b7059025806dec0b805b82c814c09601b7b02f81700b7053025806dee0b7059829fdc17e0b7059de02e016a0b20520250069e80bc05c02d41640a401a7a02f01700b50590250069e80bc05a82c814809401a7a02f01700b50520250069720b705a82cfc816c0b40598288124032f205d02d01660a204900cbc81740b60598288124032f305b82d4167760b705a82cfb817c0b005782a814c08ebe05802bc1540a604700bbb817c0b005782a814c02eee05802bc1540a604700bbb817c0b005782a811c02eef05782ac11fd00b805802a414c0a40445f82dc15e0a7,0xf460eef0e980e680e390e0a0ddb0dab0d7c0d260cf70cc80c990c6a0c3b0c0c0bdd0bae0b7f0b500b210af20ac20a6c0a3d0a0e09df09b009810952092308f408c5089608670838080907da07ab075506ff06a9065305fd05ce059f054904f3049d044703f103c2036c031602c002910262020c01b60160010a00b40085002f0000) else (0x3841a20cf066e8833c19a0c9f1077834419fdc0de068033c1940c60276f034019e0ca063023809ddc0d0067832818c08e0277703781a00cf065023809ddc0de068033c18c08e02777837c19e0c7ef06f833c197de0d1067823fb01b80d0066832818808cec06e034019a0ca0620133b01a00cd065031011804cec06e034019a0ca0460133b01b80cd065031011804cec06e034019a0c40460133a81b40ce065830811404aeb067832c097d60db067832fac1b60cd065e7833419604beb0678334197b60cf066832fe41d20d9064f403601a00c90630310111d00d8068032418c0c40246c03401920c60620220091d00d006483181880880247403601920c60620220091d00d8068032418c0880247403601a00c90620220091d20c9044812744192089024f48344192049e90688324113d20c90628127a41920c5044e8832418a049d10648314113d20d10648317a41920c7024e4831c18a049e9064831c18bae0c7043811f3c18e087023e4831c10e047e7064831c10fae0c9063821f3c1920c7043ee835419a0c5e4066032018a0c20420113901a80c80628308108044e406a033018a0c20420113941aa0cd062ea832418a045e506a832418b9a0c90628117341920c5042f283341920c5d5066832418b0006082f81780b80580282000c105f02f01700b00204001820be05e02c0140040,0xf920f630f340f050eaf0e590e030dad0d570d280cf90cca0c740c1e0bc80b720b1c0ac60a700a410a1209e309b409850956092708d1087b082507cf0779072306cd069e066f0640061105e205b305840555052604f704c80499046a043b040c03dd03ae037f035002fa02a4024e021f01f001c1019201630134010500ae00570000))) else (if page < 11 then (if page < 10 then (0x3741b60d502efe83741b60d5dd06d835419bc20dd06d8337801b20d606a0320130058f906c82640b3f20d90648167e41b20c904cfc83841b2059f90708364133c20d90648267e41c20d9064fc83641aa059f906c8354133b20d50648267e41b20d5064fc83841b20d5f906c835c0b3f20d906b8267e41b20d7064f083641ae099f906c835c1abf20f706c835fd81bc0d806b834818c056de06c035c1a40c604b015bd81b00d7069031812c056f606f03601ae0c604b015bdc1ae0d304bfb835c1a60c7f706f835c1a7f20f506c8357d01b80d806a8348188054dc06c03541a40c404a0153d01b80d806a8348128054f406c03541a40c404a0153d01b80d806a8310128054dd06a83140abba0d50698317c81b40d40698308124052f206d03581a60c2049014bcc1aa0d3029f9835c1aa0d3db06b83541a7c00d106703301900900287803801a20ce06602400a1e20d10488147c41c20d1048e88324122051f106883240a3e20d10648247841a20c9048f883841a20c9f10688334123c20d10668247c41c20d1066e88334192091f10688334193c20d10668327c41a20cf048f883841a20cfd10678324123c20d106783274419e0cd048f8834419e0cd,0xde20db30d840d550d260cd00ca10c720c430c140be50bb60b870b580b290afa0acb0a9c0a6d0a3e0a0f09e009b10982092c08d60880082a07fb07cc079d076e071806c2066c061605c005910562050c04b604870458042903d3037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000) else (0x8003c41dc0e806802c00e10007883b01d00d005801c3c41d20d1038f883b41a20718083c41da071f107683a40e30107883bc1a3e20ef07481c6020f107783b7f81e00ef075039819c06efe07803bc1d40e605701bbf81de0ea073033815c06ef1077833c0dfe20ef06782bfc41de0e7067f883bc1d60aff107783ac19ff40ee07603ac1940aa0354041f20f1074f803a41cc0e406402a00d1d20c905481a7e41d20c9034fc83a41920a9f10748324153f20f107481a7e41e20e9054fc83c41d20c9f90748394193f20f10748397e41d20e7064fc83c41d20e7f407603a01ca0c40520192000e106f03701b00d00304001c20de06e0360140060808384142061e106882840c3010708344143c20d90508187841ba0a1030f083741a20a1e106e83640c3c20dd06c8287841be0d1050f0837c1ba0a1fe070037c1b40d604f017bf81be0da06b033813c05edf06b833c0bfbe0db067817f7c1b60d702fef836c1ae0cfe106f835c19fc20df06d833f841be0db06bfe03801ba0da06a02700b9f80e006e836819809c02e7e837419a05dfd06e83540bbba0d50668177f41ba0d5066fe83841ba0cde106e83540bbfa0e106e8357841ba0d5066fe83741b60cd,0xdec0d950d3e0d0f0ce00cb00c810c510c220bf20b9c0b460af00ac10a920a630a340a0509af097f092908fa08cb089c086d083e080f07e007b107820753072406ce0677062005f005c1059105620533050404d504a60477044803f2039c036d033e030f02e002b10282025301fd01a701780149011a00eb00bc008d005e002f0000)) else (if page < 12 then (0x6440218f0476240110107f03f01e00e00600202020f90608206020f90708206020f90708306020f90788206020f90788306020f90788386020fd07c8306020fd07c8386020fd07c83c6020ff07c8306000ff07d03d81dc0be03f4001fe0fa07b037817c07e8003f41f40f407603701790007e83e81e80ec05e01f2000fd07d03d01b80bc03e4001fa0fa076037017807cfd07d03d01d80dc05e01f2000fd07a03b01b80bc03e7f83ec17607bfd07d83ac177fa0fb07981eff41f60f305dc001f20f607a03a01b00b88003e41ec0f407403600f10007c83d81e80e805c01e2000f907b03d01b00b803c7c83d81e80e806c02e00f10007c83d81d00d805c01e2000f907a03a01b00b803c7c83a41b20b98083e41d20b98083e41d20d98083e41ea0b9f907b83a41b30107c83dc1b3f20f707a82e7e41ee0f5074ff03dc1e40e606b02d80edf20f705b81dfe41ee0d705bfc83dc1ce0b7f907b839c1affe0f907b81dffc1f20f705bff83e41ee0d7f907b83cc16ff20f7079835fe41ea0d503afc83d41aa0b5f907a839416bf20f50728357f41f20f503afe83e41ea0b5fd07c83d41abf20f507982d7e41ea0f306ac001e20ee07603a01a00b08003c41dc0ec07402c00e1e20ee07603a01a00b00384001e20ee0760340160070,0xec70eb10e9b0e850e2e0dfe0dce0d9e0d6e0d3e0d0e0cde0cae0c7e0c4e0bf70ba00b490af20a9b0a4409ee099709680939090a08db0884082d07d6077f072906d2067b064c061c05ec05bc058d055d052e04ff04a9047a044b041c03ed03be038f03600331030202d302a402750246021701e801b9018a015b010400ad00570000) else (0x3f80fc00bcc026002e2c0273005fe83e41e207d03c81c7f41e20dd03e81c40bbfa0f106681f40e204dfd07883240fa071024fc83c41920790388127c41a60c9038814c093de0cd06481bc09a049e106683240c204d024ef833419205f0268127c41920b90388124073fa0f105a81f40e2035f107082a40e2061014f882d415207101a80a7c415e0a903880bc053f20f104c81e40e2019f106482640e204900cf083241320610248067c41820990388104033e20b504c81c406a019fd07882440fa071008fc83c41220790388047c41c20910388184023e20cb04881c4096011f106482440e2049008f0830412206102080478415209103080a4023008203fe07efe83f3f60fafc81e3ee0f6fa83d3e2070f781bbd20e8f08383be05eee8373b20d8eb835baa054e9814ba20d0e7813b9a04ce5812b920c8e3811b8a044e0830372038da80d35e0aed482a34e0a6d0808332098cb825b2a094,0xac20aa00a7e0a690a570a0e09c5097c093308ea08a10858080f07c6077d073406eb06a20659061005c7057e053504ec04a3045a041103c8037f033602ed02d602c002aa0294027e02680252023c0226021001fa01e401ce01b801a2018c01760160014a0134011e010800f200dc00c600b0009a0084006e00580042002c00160000))))) else (if page < 20 then (if page < 16 then (if page < 14 then (0xd00480164c0270e00785002cc00f3002f02377eee36dec4358ff03f00fc07cfe07801f80e1f80f003e01c3f81c007e0307e03800f8060fe06b01f80adfc0d403f0153f819c07e0277f03300fc04cf006601c0099c00cc0300133f819007e0247f030c0fdfc07e021fc01e0087c0060021ff03000fc040fe05b01f806dfc0b403f00d3c016807001a7002d00c0034fe05701f805d980ae02600bbf815007e0147f028c0fdfc07e011fc01e0047c0060011ff02600fc018f004c01c0031c00980300063f812607efe03f004ff00f8013f803c004fc00e0013e0030004f580ac013d402a004f3809c013cc026004f20090013c3009c3009e001000276c036009da00d00275c02e009d400a0027460138c02730018009ff02400fc010900098043f811607e,0x91808fa08e508d008bb08a90897087f0867084f082007f107c2079307640735070606d706a80679064a061b05f905d705b5059305640535050604d704a80479044a041b03f903d703b5039303640335030602e402c202a0027e025c023a021801f601d401b20190017b016701450123010100df00bd00a800950073004400220000) else (if page < 15 then (0xd604b015ef035812f7819c04fa40ca045f3039f581af940cb7c0b6053ba05b025fd01e80d7e810407b0407a01d8203d01afd01e80ee080f4077d80cc057f80ec057f80f4077c4062011e2041018f101880a710148046080c4053c406202fc405e029ed036de80f768037680f7d006ed012ca00dc401b88096b006fa02bac04b5602bec05e02ba5012d2025002ea029012df01f807ff00f805ee807402b7603b9d00edb009f6013f804fa013a6013cc0277009d40271a00d9a00d002f401a0058803400b1402a0058a00d002d401a0058a009002d4012005,0x6bc069b067a065906380623060e05f905d805b70596057505540533051204f104d104b104910470044f042e040e03ed03cc03ac03970382036e035a034703330320030d02fa02e702d402c102ac028c027702570237021601f601d501c001ab0197018401720160014c013901270115010000df00c000a10080005f0040001f0000) else (0xc105882a7c41620afb10578247041620afec05e02c01540a4046768237b417b7a08ded052d28236f414bda0b1b1046de82c6c414bda0abab046de82aeac14bd60bb055f582bc157760af055f282d414b520a5042ef828413f7e0a104fd0827c11f4209f04bee828413b7a0a104ed0827411b4209d04aed02e813c09c049022b6c1777609fdb04edd82773411a0859d04682173412208d9d04882364411a085c7053821f1c12e087a704b821f1c11e087a7047821e5c11e087c7044821e9c11208797044821e3c112087c3043d1821e4c10f16087c3042d182164c10b1608587042fd0368137881b409bf40e206d,0x76c074a0728070606e4069b06860671065c06470632061d060805f305de05c905b4059f058a057505530531050f04ed04cb04a9048704650443042103ff03dd03bb0372035d03480333031e02fc02da02b80296027402520230020e01ec01ca01a80186016401420120010b00f600e100cc00b700a2008d00780063004200210000))) else (if page < 18 then (if page < 17 then (0x8882d013007401c00dc06a02701200800320140045801c008003081780aa0500107d837c17409e04e02481150007e83d01d80d505e01f00bb7807c02000f207602c0154070035e406a03301900b404201d008803c01c009002a000c105c02d41600a002050018004101f00d40600290104001fa0f9076037016a07c8003c41d00e106682c00e10007883a01a00cd05801c2500a803400e00520260046e034019a0ca0620133cc1a60b3fb07982cfec1e60d3f707982cfdc1e60d3fb07b83cfd41e60b3fd0768337b41ca0cdfd0768397c41da0cdfd07883b7c41da0e5ed0758337f41da0ebfb075832fbc1d60abef075832fec1de0ebf7077839fdc1d20e7e50628297d41ca0c5ed0728317c81d40e60720308145e60ebf3072f38397ec1b60cbdb069832fec1be0dbdf06d832f7c1b60d3dd06d832f7c1ba0dbfd05e82d6f416a09dfd06082f70417a0b5fd05e82eef41760b5c105e82efec1760b3bb05982afec17e0bbbf05d82cefc17a0bbf10588247c41820b1c10588246c4152091,0xbf00b4b0ae70a910a2d09bc092608cf086b081407bd0766070f06c606a406820660063e061c05fa05d805b6059405720550052e050c04ea04c804a6048404620440041e03fc03da03b80396034d03380323030e02ec02ca02a8028602640242022001fe01dc01ba0198017601540132011000ee00cc00aa00880066004400220000) else (0x1e80ec07403941880b50327803800fa07103081540a00490148083e41aa0b805a82c8132034ee06382f815e0870175c01e00e903881b80d805001800a7c01c008003f81c40d806102c014009e03001078038010007103601840b805802b814009e030017e802c012208e04602200e2061028fd82d81660a204900cbe41b80d806a83341920b504c8153b01b80d5068033419208c0265801c006102e015c0aa05002780833c19a0cb05d02781380920456c03401920c604401c40d2029b0038010007d03081540a00490107a03541780b805a8214069920c2051024812208a044f8038010007f03881b00c205c02780c0041f20f107703b01b20d005801c3b41400910470220021e80b805a825011a034f007002000e206c03401840b805802800c00414d07802000e206c03401400610007883b81d00d00384001e20ee074033c19a070a683200d0058028012408800880030417c0b805a82c0081fe0f906082f81780b80580103c012008003881b00a0049014808002200cfd07c83d41d40e6061028be41ea0ea073030816a0a2d005802bc12208c044021c0210007c83dc1ea0f106102f816a0af05101c005de40f107303901840be05b02bc1500a2017009bc81e20ef072030815e0a2a403200d006102a814009a0490047e83ec1d60da04f027012408a8003f41ee0f407982e016a07c01a7702f815e0a604700bb4014009104702200210007f83e41e80d806b82e00f1f20d505e02e016a0a404c80d2c00e003e81c40c205e028013404110048014009a03001000440110007e83d01d80e106682f00f9e80b805a82c8128034c205102641240910450227c01d00e006c03381920c604802200a0048c906102881320920450227f81820b103f01bc09fb00d706102e016a0a2050026412408a04400632015006802c014009204401c00c00520240046a027013009504902100aa019a082a00d003801800a4048008b082600b0038010006402c0148c83800c205e02e01600a0020b0038010006102a814009a02000cc001f20f607a035c1aa0b803c4001fa0f407602f017409e04e024811407cfd06e835417409e04e02481153405a01d00700350190053fc1fa0fb04f027012408afa05f02f01760b20557203501980c506102100aa04d,0x19cd197718fa18a4185b17ea175316af163f15f61586152314b2144f13ec137b132512cf124511e21199115010b91055100b0fb40f500ef90e960e0c0db60d600cfd0c650bce0b780b070aa40a3309ea09a1093d08da0869080507a1075807020678062205d9054204ab044803e40380031c02ab024701bc0159010200ac00630000)) else (if page < 19 then (0xf9078835419a0c90440122c00e004001840b80500248104033e20c905002441180880087f030017e0ba05b0278082037a0030010004101e00e0032011d606898003c41d00d005e81c3b01b80d506803341940c90467c83841820a004c825010e018ef06d03381960c2045012b601a00cf06483101100870244001f20f10668324160070be03e41ea0d504001f40d805c01e4001f20e706c035c1920b803c5801c008003e81840aa0500100067e41b80d5064831012807502a7883701aa0cd06482300996007002000c205e02b81400400199481b007803001500900191106401600a00490230110011e20ec074033c1600af0380146980cc02e014009a04a02246013006102a80e006a02000c8023e41e20c105e02e0140040e805c02a414c0880147883a01b00d50668324110048ff07c830417c0bc0580280133920ab050024411c0108003f41c20d80668324140060f9070836018209904a0220031e00c004802000e206802481040700290100044011f20f107703a01c20cf0387883b01d00cf05802bc1220708003c41dc0ec074038419a0b0c605b829813208e044021fa01840b805782a41440920450220051d00b805802a414808701468033c15e0910460220021d00c205c02dc1600a9051024811408801470830417c0bc05c02c00810007e83e81e80dc03e4a015006801a80c005201900470837017809d04c82501196809803a016007803801a809004001900a0022980cc03601840b60500278134019f20f105c02c01520a605202238018008003081700b005002080f007003001050018008002080f80700208c02600c204902080e00320160044a41e007103701b00d00500184b822810803700be3029812c08e044021ff41f20c105c02c01400409402a00f206801a80c0052008cc04e024011a08a0424001fa0fa07c83b01780b503e6b832414c099047022010f0007f83041780b80578102900c8034015c0a00490220023841ba0d505d027812408afd07d827813809204501ee000e106f03601a00cf066831818a08e030013a000fd07c838419a0b503e7e03b01c00da06a034019a0ca04e02300b804c,0x1868181217a1174b16e81684166c162215bf155c150614a3144c13db1377130612a3124d11dc1185112110be10670ff60fa00f570ef40e910e480de40d810cdd0c870c240bc00b6a0aed0a970a4109b70961091708b3085d07c6075506f2065b06040593052f04f304aa045403f003a7034302ed0296023201dc018600ee00970000) else (0x292084022009002800c0040016aa084022009002800c00400166a084022009002800c004001682084022009002800c004001652084022009002800c004001632084022009002800c0040016c2084022009002800c0040016e2084022009002800c0040016e9169c14409e011007ae8169414409e011007ae8169c144022b4c57d04e0072bf1554124012af8553049004aaa022810c00a003552045002b2f18d417403ad14661061010b44197c184042dde0e00306ee36283680b5dac1fc07edb46b3d6468bcbc637c6c60fc6860dc1c5d3c185d1b4857daf8555ed60f803c6f03681b00d706a031818409604901580a5300900308140092038018006402c0110067803800fe07103601840b8058028013c0610007c83a01c20d505c01e00ebca0dc06a834019a08c02646013005801c00d404001900880175c19e0b70530238110087bf03f810007f03d01b80bc0378c02600b005701c00dc0320140044b815c06e01b80c005e02a0076082f01700b005002040fa0719402a00d004901c00d4052011a403200d005802a8140092011002df02c015e0a6052823805d4c06601f40b60500278134089f00f004001e40e807103601a00b005001c00c3a01700a90468220051c80cc06403141840840268126980cc03e81b00aa04d0248047401600a00488230110011007c001e20ec06802c00d2049014f903c41de0ea072033c1840a2e806783341920c4044021c091d00d706a83241880880438123341920b005002441180880084d816c03e01c00dc06402f014805be41d00cf06683241840a204c82481140488003fc1820bc0578280081f20e106e03401920c10500183d81e60b805b82d414c09601b7703b415e0a604700bbe41920b505802a4110028,0x13ee138a132612c2125e11fa1196113210ce1082103610040fd20fa00f6e0f2f0f0a0ed80ea60e740e4f0e1d0df80de00dc80db00d980d800d680d500d380d200cfb0c710be70b5d0af90aa30a3209dc0978090708a3084007dc076b071506b1061a05d1056e050a04a7044303e0037d031a02b7024601bc01650102009f00560000)))) else (if page < 23 then (if page < 21 then (0x3a01c80d806b83501980c9061022010e0550268123e41b00d505a826412c08800c7f83f41f20f407602f013c09c04902280f9fa0f907883a01a00b00386802c014e091046022010e010fd07982e016e0b505200d3a01ae0d506803241100870247403541a00cf06482441100870246b832417009904a022010e018a0030010006d02080e0060020a603300b805002681100636007002000c205e02c0134041c00dd06d035019809c030d801c006102b815409e04d0107b03781ae0c904c821c0ade20cf05802bc1540a604880bbf815c04101f80dff81dc0c705b021c08203ffe077029811c04101f80defc1760b602080fe520c0040010407803801800833c1920a604b0244110087c605b82bc12c091044021ff41b40bd04f027012408ae806c033c192091044021c0916007002000f206102b814009e020e806c03401920b0048823011008702400433c1920c2058028814009204882281100108003fc1fa0f406a82e813c09c04902280f90007903c41d80e807203081600af05101c2000f107603a019209103850018006102080f80780380187c83c81d40e90648308145ae0b8050026412808800c7f03b81800b605802bc14c09e04700f805dce0c9057825811c088043ec030416e0a004c822010e018fe07d830017e0b604f00fbd41a80cc0628308108055026ff82c015e0aa053023805d7c0b705802bc15408e04380bbfc1fa0f4076037017807cf805a02000f2074034016007803801a8090029b00b7050026412808800c7e83ec1cc0e406d8308145fa0fb07303901840b305102781380920457f038018008103cde01f008003f81e40d005802b80e3f81ac06102f813fd81e60b705a829813209601b4001fa0fa076035417807c8003f41e80ec07003501980bc04e01f00b9d00d5068032418c0880247a02f016e0b504a02340690007c83a01c20d505c02d40f13405a01f40aa03801a80900335407203501980c804201d00b80560220054540e406a0330190084022aa035016807402e015808803c01c009002a4e0aa03500e805c02b011002a2206c01e00c00540240065040d803c01800a804800ca6821008802400a003001000588821008802400a0030010005,0x19161872180f1785172f16cc1676161315a3154014dc1485142113cb1367131112ae1272121c11c6118a112610d0107a10240fc10f500ec60e3c0db10d260ccf0c6b0c150bbf0b350adf0a7c0a2609c3096d090a08b4081d07c7077106e706ab063a05fe059b054404b90463040d03a9034502bb026401da0176011f00c800640000) else (if page < 22 then (0x17007802000e206e0340142000fd07a03b01b60bc03e5801c007d03081780b00500107c83701aa0c405a82640a92e05f82b80dc03701800bc05200edd06d83601ae0c604b015bf81a209103f01840a34c06883140c2055028013407b6c0b305702ac14409204500c8055e60be05c02dc14c09601b7f03dc1e40e606b02d80fd380990380120030010fc07003741a80cb04e0172c00fe070035810006102e014009e0209c03801200700180084001e20e806c03501a00cc064830816008804201c00aa04d0247b83d01e60dc06c03541280548003e41d00d806a82e00fa07501af403901a80d006603241840a2049023c114088042015409a048e806a833c1920a204c824812208a0440123c81e20ed0730308145f20d705f02e016e0a604b00dbdc1e80f305e02d414809401a5801c008003081700ae0550278083601a00c205c02c01440a004c824812208a00c0043c41aa0cd06482300fa06102ef883a01b00cf064822010e048ff07e830415e0a00206cc1e60b5e006602000fa06102f013c09a0440100032000ff06082f01600a001f8087601aa0b705a826411008700c53019807d030813c09a0440066b832416e0a6047022010ffe0f107603841a00b005781c3541780b805a82c8148034f407982e016e0b504a00d25c0ae02080dc06002f01500a401dcc0b605702a014e0a2014d3019806c02e013c09a04400661022810c084009ec02dc16a09904a022010e018e006602000d806102e016009e04d0220080019b40c105f82dc13c09c049022a000fd076035419a0bc05a81f3681820bf057827012408a8003f41f40ea073035419a0c205101f3a01ae0d0064826411008702474036019a0c906102c014409204882281100480087e83b01a00cd06202300c205d02afe83e41e20cd06482c00e16007002000c205c02c013c041a00bd0500244110010fd07d83bc1cc0e406102ec145fa0f905a826410a0348003fc1fc0fd07e03ec1f40f807b83d01e00ef07703b01d60ea07483a01ce0e607283901c60e207003701b40d906b83501a60d0066032c1940c80638310036ed463507903981c80c205d01c80cc06402100eae815f414409e04e008be41e40f107503a41840a2fe07b03001700b7057029813c09601f00dbd01b80db06c035c1aa09402a4001fa0f9076035417e0bc04f027012408a03e58410004101f00f00700300107e83e41e40ed07483241840a2,0x1b651b0e1ab71a5319fd198c193618ed1889181917c3176d172416ce16501607153b14d81467139c131212c912661203119210ee108b10280fdf0fbc0f320ece0e6b0e070db10d4e0cf80ca20c310bdb0b770b3b0ad80a4109de097a092408a60843079f072f06d90675062c05c90580038802ee02a2024c01c2015f00c700630000) else (0x6ee34483680b50007e83e41ec0d805c02d40f1dc0ed05f02bc11c02ef407003601ae0d5063831018009904a022010007d03081780a805002080e0060018a603c019807d030814009a0440067403081700a905102801240910450220050010e806c035419a0c9048822009110048013409203001000440116e0b505802a414c0880147a03cc1a60bc05a8290128034fd07d03d01b80a503e65e2d3828807402200f7c83cc1b80d706a83100a9c0c1e0070ee05f02dc1600af048821c05de20c906102e01520a40510248114028f807802000f207603881b00d005802800e0061fc0f004001fc0ec071036018409e03e01874035c1a00cd06483081440990490228091fa0dd06682e813c0920457e83e41820b005002640810007c83a81b00c906102e016e0b505101e3841a00c104882301100108003f41d80e106a82d40f9f20f407083701aa0c404a0153401840af051028012409104502200217a0b0050024411c0880086082f816a0b00500264081fe0fd07c83d81d00d806a81e3f41f20f4076037018207cd8068032418808803881a4053f20d8060826412c0910440063e41e20d00648310132088024554045012405200a004d202300c804c01600a004902300e00400190040016f814c07e03300fc074036017009c04401e00378030012008003881a00a004101c00c00400110047003001420980480082000fd07c83841aa0ab03e7883bc15c07e037d002500c005402000d004101c00c005202000444410804401a809003200c0040016aa04a015008a03400e005e0290050022bf833013804c8003c41d80e106782bc0e10007f83d81dc0db05f01fbe41920c205e82e01520a20490228051900a804c02401120088003e41e20ec06482440e14105400e00600290130090011980b4e0ba051027808203f01b808a000fd07d03b01c00cc05d81f00c35502500a804501e40d0030014809003200a8003c41d80e706802c00e1e20cf05f02c015e0aa0530246aa02280520110050026aa046013008a02c00e006e035010006402200a8c028413007903080e003201400455404500a403200a004d54045002800c004ee06f033c19a0c6047013af80fc04001f40d806102a80d6e00f003e81c40d006102800c3fc1fa0c105e02e015e040,0x19d319a1193d18f417e8177716e0167d161915c31560151714cb1475145013ed137012d9124f11c5116f1119108e10380fe10f7e0f010eab0e550df20d9c0d390cd60c730c270b820aeb0a4709fe09a7096b08d3086207e207b0075907020685063c05e50581050e049d041003b90356030a027001ff01b30174011e00ba00560000))) else (if page < 25 then (if page < 24 then (0x3d016a0b104a0104072029f405e02ec1700b705a8290069fc0f907a82d40fc07cb803f81e008003f014009e04d01800be6010804401c009004001900b0050018008002d082641220700240060021b00d5066832418c0910440122a010806802200d406002900c8030010005f0066030010007d030814009a04402080e00600200066602100d805c028013408802400a002000be00e806c035419e0c9044021c0fa061028013409003001000440180088003e41e80d806b82dc132078ddc5a706d030814405a02100e804401e80033c1920c105c02641220880438102500a803400dc0600290120022000fd07a03c81d60e606102f014409e04e024811407c9a02d00e803c01a80a404801900a7c83d81e80e806c03040f1f20f607403601aa0c105a81e3fc1f20d806b833c18c09602b7e83e41e80e806c030416a078f907983601ae0d506302580adf20d506802e016a09404882381100340087c83c81d40e406c035c1a00c906203081440488003f41f20ec05f82f016a09e04e024811407cf407783b01d40da06b83181780b5058029014409c04a024811c08c045022010e034d006682c01400910438042900c8034016009a0490088017b01c20d5066831012208c0264001f20f606c03541820b503c7403841ae0d0064822010e048fd07c83b01c20dc05e02d40f9980b4e0db05100e804401ee006001f40c205802a814008203801800836018209904b025011001894821009a0490120050018008002c6013005502480e0040019002c6013005801c0080032016002df02c015e0aa053024410e02efd06e034019a0c40460133e41bc0d806b831816e09602b7402e015e0a9052022010f0007e83e41ec0d505c02640f10007e83d01e40e606e03081780a203e6683241840a9051025012408c045021620090030813406002000880237715fc1840a2021008a800c003e81e40820300100066aa046013008a02c00e004001900a004401555019809004501b00b80550268124060020008802ba01c20d806683241880880245202800f906403000fa0790280124088041018008001140060010406e03501800bc041fe0fb07a83981c80c205102781380920457e83c81da0e6061028a800c004001f40820380180082800c003e81e408203801800836017009904b02200aa015002e783241840b70530288132092047022810f4c07803300fa06102681100234806401a00ae05502481180880088003f41f40f907303701840bc05101f2800c0040010406a0300148083e817c0bc05d82dc16a0aa,0x1cea1c941c311be81b6a1ad31a7d1a1a199018df18551770170c168c160e15aa14f81487143113ce136b130812a5121b118410ec0fe00f8a0f260ec30e5f0dfc0d990d400cb60c600bef0b8b0b270ac40a6e0a0b09b5095108d3085607f207a6074206b5060e05ab04f90495040b03c2035e02fa0297020d01a9013800ba00560000) else (0x8003f81f20e8070835417007e03c00d2e00fe07801f80fa06102801240600298883f81f20e006a831813009603f01f40c2058028013c06a02000a0022200fe04801f80a0049018008000bfc0f9076035419a0c103f01f3f81f20ec06a82f017009e04e021c10207e03881840811804c01840920380100064028008a003e41b00a104c825812208802080dc06a0300178063e41d00b505802a410e028a083f81f20f006c035410e08003f01c40a004d02080c0023fc0ef05781f80e206ffe07403601600aa053024411008703f01c40de0480175802bc1540a604701c40de04f0177f035416207efe06a826412208804381f80e20610288123f81620af03f0026e00f003881b00d005001800bc05600f8883c015007103601a00a003c01800bc0520240060023f81f60f7073035816c07e8003e41e80e806c02dc0f1e20e806c035419a0c90438122520c0048010407803801800bc05602000880300112807f02a00fc07902480d4060008a603300fa05c028013408800cfe07c82e416e07e00c4a02000fe07c83d01e20d805401f80f004901c00d406002f0088022000fe07c83d01d00d803f01e006dfc0d806a832411008703f01380980488003f41f20e806c0354170078fe07c83a01b00d506082e00fc07c03c7603841aa0d0066831011804caa02d013c09a04b01d00b805602200f007002400a8003f81f20e806c035417007e03e01e3f81f20f506a81f80f97007f03c01a20c904882000fc05001800bfd016e0b50588250069550220090045013c0600200088030014008a804201a008803801800a402800c0040017f81800ae054020008203c01c00dc06002f0148090011fc0b605701f808203f9481bc0d803f01e00c005e0240066002a010006802080f00700300148090040008fe07a03841b00d504a01f8092045002ff035418a07e0228017f41d80d5068033418808c0267f03741aa07e03881b7f81f20f4076037018207e03e6e83541740a104f027013009204802280417008083f81f20f006081f80d005001850018007d03081040700300105002500fe06002b815004101c00dc06002f01480800114008003f81f20f407403601800b503f01f40700300178082000fe07c83d01d00d805a81f80f0018fe07883440fc051008c001de0ec07083701b00d006783341180600267f03e41e20e806c03541a008803f0144090011fe07c83dc1ae07e01b4a02220a803781b007803801800bc0520240060022000f907a03a01aa0c905c01e2aa022804e00f0050013f81ac07e02c806402ffc0ec06a82d410207e0388106f81700b7059023c10e036ed4703,0x1dc41d461cc81be21b711b0e1a5d19ec193a18e4182517dc172b16bb168c160215c615481496144013e9138612e11270120c11c310ea10790ffc0f980f1b0eb80e140d960d4d0cc20c790bec0b620ab10a6809f7096008e3089a083707ee078b07010683061f056d04ae043003e7034f02b8026f01ca0166011a00d1006e00180000)) else (if page < 26 then (0x10007e83e81f20ec05a81f3f81f20f1070831811007e0247c83c41c20c90630220091fc0e806c03541a00c904401f8090045002fe83ec1de0e607203681840a204f027012408aa083f81f80f907883bc1d00e006c03541700b4058024411008703f01840a004402080d406002901200800294c07f03300fc07d0308140092005a603f81e20d104881f80fa0610248016aa05201fc0fd07c83a01b00d505c02c012208a03f01c00c20500148017f81f20f1074032416009103f01f00e1fc0f907883a01a00b003f01f00e14c07f03e41e20e806a82c012208804381f80fa0610244001fc0f907403601aa0b803f01e0069f20d906a83001420900104d01fc0f907a835416807e01c00900291907f033010807e0248090028008002c641d00d00648318160091047023011008402a81200480140040017f81d00d806302c0142091044021c0fc07102a814009002400a0022980fe07003300fc07102a814000b1807f03e41b20d504c01f807003701000640114007f030015c08003f00e006e020f907a03a01b00b804081c40c31807f03a0142098048822010e07e02a80e006a0190045f02ec1600af053024410e02ebe05d82c015e0a604700bbf81d00d806a833412208803f0123f81f20e806c035417008103f01c40837007802000e206c028013c05ffc0ec068033418808c03f01f00c205d02aff03a01b00b0048822010e07e0240037f81d00d806b822010e07e0240116aa04601fc0f906c832413008a03f00e00400190088016000fe07c83a01b00b803f01d40b2045fe04802100fc05002200c004802000a002000bfc0e806c031811007e02a811400b1007f02400fc0500180080010005a003f818007e03e81c406a0290105301fc0cc03f01c40c20550280016220fe07403601a00c905c029c11008703f01240480180060022820fe07803b01b80cd048821010007e03881a00a004901800bc0480140040017f81f20e806c03541820b804081f80e2061a003000f207102080d4060020fe05f82dc0fc04101fff026412a07e00a8016000fe07c83d01b00b704c81f80c205902b0126000fe07c83d01b00b704c81f80f0056f906b82dc1320940440062980fe07e837419807e036014008800cfd07d03e41d80e606e02f010e07cfe04c01f8082039014c441e00c004001c40d0061028010407c011d006782c012208c044021c021fc0ee06002fc16c0b0057829814208e01f00ba980fe06601f80e206102a8140088005fe07c835419a0c103f01f3f814c096048822010e07e02b812408f0007e83e41e40e606a830817e0bc051027813809204501f2900c803401840aa050024804400bd00b805802a410e025002d20190068028012407201900a802000b55029011806402601140790280124070029010006402200a0040017f81f20d506081f80e206d8003f81d80e805801f80a2049008c001fc0f907403841aa0b803f00e4052019,0x211520be205b20051f7b1ee41d891d181c9a1bb21b351ac51a131995193f18c11843176a169216211589151814b5140313a0134a12da125d11f9116f10f210820fce0f500eb90e490dd80d670cf60c2a0b2a0aa00a3c09f309aa09120894083e07c007500707067c06190582050404ae04310372030102ab022d015200fc008b0000) else (0xb0053025010007f03e41ee0f107403901c00d806a82e41500a1048021c10807e02a014009203501800a4048020008802000b600a604a02000fe07c83c41d00e006c03541700a104381f80a004901a80465010007f03c81e20ec07403901600a804381f809203701a8047f81e40f107783901840a203f00bac00fe07003580fc07d028013c092020fe04802100fc055028012406a0300120080010005fe07c83c41d00e0050824011008703f01228010107f03e41e207e01a80c00520208883f81f20d805a02a013209604a02200fc03001200800300140046382f81600af055029810e02eb004a01f20e005401e40c2057028013c06a03001480800111107f03e41e20e807202d014209904b025011008703f01f00a804800c00463011107f03a01b0098044021c10807e03081200700350120080032011006002000bfc0e806c022010e07e030816409004500cd802a80fe07c83c41d00e006c030416a07e034814009a02000c8016c010007f03e41d00e006c03040fc04f02680e405202000cd540b004601fc0f907883801b20c9060826011407e028013c0520200088017f81f20f1070028412008703f0146000f107603a01a00c10387f03e41520a104381fbf81d00d8058022010e07e0388144090010fe07c83a011008703f01c40a2048008ff03e41e20e8058024411008703f01c40a2048fe06802c012208804381f809c04c0087f03e41e20e804c82200fc0550228017f814207e010c001fc0e806482c011c08803f01c0021fc0f906482e012c08803f015402a005,0x11cc103d0f4a0e7e0e0e0d900cec0c620be40b0b0aa809e908f607e9075f068605c704d20462040b03c2033802bb022401a7012a00fb007d0000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1692 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<11621 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank) i else 0x10000100000000100000000014282011101200000020001020001009040000000001102000021021100020120
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<11622 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<11622 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<11622 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<11622 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<11622 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<11622 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<11622 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<11622 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<11622 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<11622 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<11622 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<11622 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<11622 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<11622 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<11622 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<11622 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<11622 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<11622 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<11622 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<11622 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<11622 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val)<11622 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val)<11622 ∧ rawSeed (1408+i.val)=rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val)<11622 ∧ rawSeed (1472+i.val)=rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 64, refAt (1536+i.val)<11622 ∧ rawSeed (1536+i.val)=rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg25 : ∀ i : Fin 64, refAt (1600+i.val)<11622 ∧ rawSeed (1600+i.val)=rootMask (refAt (1600+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg26 : ∀ i : Fin 28, refAt (1664+i.val)<11622 ∧ rawSeed (1664+i.val)=rootMask (refAt (1664+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1692) : refAt i<11622 ∧ rawSeed i=rootMask (refAt i) := by
  by_cases he0_13 : i<832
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
  · by_cases he13_20 : i<1280
    · by_cases he13_16 : i<1024
      · by_cases he13_14 : i<896
        · have h := seedPg13 ⟨i-832,by omega⟩
          rw [show 832+(i-832)=i by omega] at h
          exact h
        · by_cases he14_15 : i<960
          · have h := seedPg14 ⟨i-896,by omega⟩
            rw [show 896+(i-896)=i by omega] at h
            exact h
          · have h := seedPg15 ⟨i-960,by omega⟩
            rw [show 960+(i-960)=i by omega] at h
            exact h
      · by_cases he16_18 : i<1152
        · by_cases he16_17 : i<1088
          · have h := seedPg16 ⟨i-1024,by omega⟩
            rw [show 1024+(i-1024)=i by omega] at h
            exact h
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
    · by_cases he20_23 : i<1472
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
      · by_cases he23_25 : i<1600
        · by_cases he23_24 : i<1536
          · have h := seedPg23 ⟨i-1472,by omega⟩
            rw [show 1472+(i-1472)=i by omega] at h
            exact h
          · have h := seedPg24 ⟨i-1536,by omega⟩
            rw [show 1536+(i-1536)=i by omega] at h
            exact h
        · by_cases he25_26 : i<1664
          · have h := seedPg25 ⟨i-1600,by omega⟩
            rw [show 1600+(i-1600)=i by omega] at h
            exact h
          · have h := seedPg26 ⟨i-1664,by omega⟩
            rw [show 1664+(i-1664)=i by omega] at h
            exact h
theorem seedOk (f : Nat → Bool) (h : ∀ j<11622, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1692) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<11622, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1692
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)



set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xbe3036b832340d9606e101e0831941a560cf300538165c015206b5059a82cec03ea092d06448039410320141057d8014c080601cb0180822340dc500a983c8819fc0df606ad03c981e540d7606d303cb82754180206f305d18279c161206d70373832340dc205970695834440d7e0b1103aa81cbc01020be3036580f041a0a04e5017e82ab4189e05c500fa82fa40b3a0bc9009f8050415f606e300928071c09760d4102584029e0f22067f037d81ab40f260795035d81b4c0f2e09d5060081bcc174609e70584834540dce043302a581b5c0d0a070b068881afc16220d0503aa8005402ce008b00a48153c0ab60c8d0370834ac19e60c6503978020c17c606cb01bf80204078200b9002c809140f0e06c90629824b401be082f035a81b34061a034701a980ce419520cbd009180494023a0067020180eac102605af06a081efa00cf0791033f827840f2606ad04f281e5406a606bb01a382a34138e09cb036580c340d92076d01bf81b840a9606d702a38150c0ab606fb036981e5c13aa0c01037982e8c13ce0b09068881afc0e5e0d0501ee80f5c0d8607bf0033835040b5e058902cc80eb4016600a7005482a3a1a8306e1027d82fa409820d2f041581b7c1a7b04810433434ae18ca0d11035f81e440cfe06ad03c981e540d7606d303cb82754180206f305d18279c16220755037d82c240e5e008105f181b2c078206ed0427811ac0d92092d006f81ad40d9a034701a98206c0b5b0a850201411ae0dda06d703c8819fc0df606ad03c981e540d7606d303cb82754180206f305d18279c1612081f055381b74179204e700fa82b040d690433834281e440cfe06fb035681e4c0f2a06bb036981e5c13aa0c01037982e8c13ce0b090385834440d7e0b11068281d541a2a001500b38052401160245037381cbc0f0e0d2b021981b2408d606e1009080794197a0021001881ad418f6025d0130833640b5a014504678328c0dc60131036f829bc0dda084f02c7834de18720d3382c2811ec0af908cf866c81b240f22067f037d81ab40f260795035d81b4c0f2e09d5060081bcc174609e70584800840d6a03c7001881b9c119e04db0371804c40dbe0a6f03768213c0b1e081f067f822940b8e039d043181f8c15d60d13841f8161214df06e70471833cc05a2085102408344c0d9908cf83c8819fc0df606ad03c981e540d7606d303cb82754180206f305d18279c16120021035a80f1c171a05bf02e080c3c0b16058f037182bac0dda0131041f833cc119e06de82d6c1e440cfe06fb035681e4c0f2a06bb036981e5c13aa0c01037982e8c13ce0b09001081ad4078e003105378340409e2030d02d6433660dce05e702f88238c0dd905ad836581b8c0b7e05c102c58163c055205ad0376820fc19e60c8782478234218f706b503c8819fc0d5a079303ca81aec0da6079704ea830040de60ba304f381afc16220755037d82c240e5e0be304d381b2c106304f10556411ae086606c9069581a140f22067f037d81ab40f260795035d81b4c0f2e09d5060081bcc174609e7058481c2c1a2206bf0588834140eaa0d15000a8052400b2059704188138409ca0ce5035a817bc078a09bd0365811ac0b8e0b3b80758321a137b04e5035a8037419b1046b821981b241a0a0831067280f14103205ef026a81b8c09ca06b50273813840b2e0c65069581a140f22067f037d81ab40f260795035d81b4c0f2e09d5060081bcc174609e7058481c2c1a2206bf058881d541a2a001500a48022c00b206e703978169c0b3a0ad701808100c01ca0087004082cec137a037f012e804c4026a003b02be816140dbe046b048c40c060f9a03a701b580c0407410831821981b240b2e0d2b034281e440cfe06fb035681e4c0f2a06bb036981e5c13aa0c01037982e8c13ce0b090385834440d7e0b11068281d541a2a001500898022c0e5e083101e38313c0b7e05ef02f3817c40d9a06ed03b58042c020e00cb0626c039418990c4f83c8819fc0d5a079303ca81aec0da6079704ea830040de60ba304f381afc16220755037d82c240e5e026105f182c5c189b0ac10365420c60d7e068503aa834140cfe06b5059a817bc078a05bf013082c5a08670d2b034281e440cfe06fb035681e4c0f2a06bb036981e5c13aa0c01037982e8c13ce0b090385834440d7e0b11068281d541a2a001500b38044c01160059012281cbc0f0e0d29069681b84105e0d35021980f1c078a0b348417c139409ce06b502d8c03841369043383c381e440cfe06fb035681e4c0f2a06bb036981e5c13aa0c01037982e8c13ce0b090682834440d7e072f034281d5416220d150695834b40dc20c6503858005402260d2900458314c02ce00b9012281b9c1a6a00e30219817240b12058d02cc8164c0dda0cf303b68214401620d33000f8313c0d9504338695834440d7e068503c8819fc0df606ad03c981e540d7606d303cb82754180206f305d18279c1612070b0588834140eaa0d15000a8022c0e5e024500b38044c1a520787069681b841a6a00e3004080974010e0c65062981b9c0b6203b5062681b2c0d86006d069b820bc1062084d0575815f40b0a0565036f810cc08260d3d065e804ec18f60325069fc1f0406110c7b83c8819fc0df606ad03c981e540d7606d303cb82754180206f305d18279c16120d05068881afc0d0a0755037381c2c162200150089816c41a7a008b03978038c010e03b50365801b40dc204bb025c8131c099207c70285824640dda07cb063d80f3406cd0d3d83708007c005e06b5025c80f340a1606cd0376834ee05a20b828219c1e1c0f22067f037d81ab40f260795035d81b4c0f2e09d5060081bcc174609e70584834141a2206bf039781a140eaa0b11069681b840e160015036e812a4023a0433065e82cb4005e06b5025c80f34121e07c7069cc1f2c06cd0d37868881afc0d0a075503c8819fc0d5a079303ca81aec0da6079704ea830040de60ba304f382c440df60b090385834141a2a001500458091402ce0113069481e1c0e5e0d2d0370834dc1a69) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xbc504988167407ae03a7054582b5c121207bf01d080e8c004607ed005481b74032a011d065e402a60d0a0493022b811a408c6011f00ca832f2014f0791033f81ab40f260795035d81b4c0f2e09d5060081bcc174609e7068881afc0d0a0b1103aa81bec1612070b0397834140dce0d15000a8091400b2008b00a48059c0866054f02ad8152c0102) (ReplayFast.packedGroup 0 0x2a61a0a07870040824b4162e03c1007281b240d9a059701a780d6c1032))))
def a0 : List (Nat × Nat) := [(51,0x5802680fe07c83c41d20e006c03341880c105f82e01680a104c821c0fc07d03c01900a805002600d804e014), (83,0xfe07c83c41c00a1048022010e07e), (84,0x2aa04a02000fe07c83c41d20e607083601aa0c205b82c01500a2050824812008a04381f80d004901800a40480190088028010005), (384,0x1ee0f4070035417e0bc05c02dc16a0a104c0240068020), (565,0xa404001fc0f907603541900b705a822010e07e03e01a00c2011), (726,0x4001fa0f907603541820bc05c02c013c09c04902280f8040), (728,0x11804c016006a0290100064022005), (1048,0xf906482dc16a09904a022010e018), (1127,0xb005301fc0f907883a01c00b6044021c0fc07803801540a004902380d0040015), (1246,0x2300fe07c83641aa07e01b80a4040008), (1335,0xb005302000fe07883a01c00cf03f01f40e00550280124040005), (1574,0x7f03601aa0b504c822010e07e02080e406c029), (1597,0x14809403f81f20b5054025011008703f01a00b00550280124030011), (1603,0x4001e20ee0740334192070), (1644,0x5802020fe07c83c41c007e02a8140092020), (1673,0x8003dc1e20ec074039c160070), (1689,0x4001e20ec074033c160070), (1691,0x4001e80f107603a019e0b705a82500e0034), (1692,0x3801800a104e024011e020), (1693,0x14006001f40c204101a80c0052020), (1694,0x3c41b80cf066832818804c), (1695,0x2d014209804a8248108014)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x30d005a81096017e06ca81c2c0f1c142502ff80538095409da036100e3800f40bda0791033f81ab40f260795035d81b4c0f2e09d5060081bcc174609e7068881afc0d0a0b1103aa81bec1612070b0397834140f0e0121017f8024c002a0d2d065e8022c0d920021065480204010e03c705568097404c206cb02df801940b160595036181ff41489009383c8819fc0df606ad03c981e540d7606d303cb82754180206f305d18279c16120121034283054190601a100c5825cc11a207e303fe81b7c0ac6055f0049800b4195206c901e380db61186039c8049c1b0c0d9a0791033f81ab40f260795035d81b4c0f2e09d5060081bcc174609e7068881afc0d0a0b1103aa81bec1612070b0397834140f0e09f70500827e4186a0087060d8006404c206cb00498316410e208c3036440bfe0f22067f037d81ab40f260795035d81b4c0f2e09d5060081bcc174609e7058480484014e025501b081b3409da003d02f6834440d7e0685058881d540e5e0d0503c380f4401be00e7006d816fc0b8206c903658169c1186030d05c6832f4182a01a100c5823440567055f036f40956038e003d0053817b40f22067f035681e4c0f2a06bb036981e5c13aa0c01037982e8c13ce0d11035f81a1416220755037d82c240e16072f068281e1c0d6a025500908008403da0cbd04fa8012c190600e5040281b3204ab06b500e3800f4014e05ed03c8819fc0d5a079303ca81aec0da6079704ea830040de60ba304f3834440d7e0685058881d540df60b09038581cbc1a0a06e106328320c002a008b012a80204055700ed0640409560d0a0791033f81bec0d5a079303ca81aec0da6079704ea830040de60ba304f382c240e160d11035f82c441a0a075500e38029c0bda003d0370831941906001500458137c0d6a072f03c38097404c2086d02be816140dba0499029880474197a0b2d001181b240b2e0a13025e812e40b920c59007680f14133a083b042e820fc0d96008705758019400da04c7026481b0c123207cb01c280db4103a021983e181fda038f003d0053817b40f22067f035681e4c0f2a06bb036981e5c13aa0c01037982e8c13ce0d11035f81a1416220755037d82c240e16072f068281e1c0e9a07e103f481fbc0fe608510427821340dba06ed00ca8047416e20cbd00458044c02ce099b00ae805840dc20507010c8081c09be0143035a8007c004606c902cb812f4073e039d025c8219401da03c504ce810ac01020c19024c823940d8608bb02bf4050e0226008b03c8819fc0d5a079303ca81aec0da6079704ea830040de60ba304f3834440d7e0b1103aa81bec1612070b03978341406c206cd03b58281c0efe00a900408021c021e0255004781d7c0d860a09050580dec01ea006e8054c0f4401be08ad0364400f61a2206bf034281d541a0a06ad03c981e540d7606d303cb82754180206f305d18279c0cfe079102a78152c0dae003d0370803440152074d04288213c0dba06ed010b82e7201a306d703c8819fc0df606ad03c981e540d7606d303cb82754180206f305d18279c16120121035f81a1416220755038581cbc0f0e06b500f68008413ee0cbd0500827fc13ea008305f18062c00320143002981b2c0dbe0425018a80dfc018b02e7048c402a60a9606d703c8819fc0df606ad03c981e540d7606d303cb82754180206f305d18279c1612003d0370804840a9e00a7068881afc0d0a0b1103aa81c2c0e5e0d0503c3813b401520081004182f8c07a206cb018680dfc171a0cbd0500827fc03160019036f80b9c1366093b037181094170d00a9805380d840d9a04ed02a581b5c0f22067f037d81ab40f260795035d81b4c0f2e09d5060081bcc174609e70584800f40dc2012102f6834440d7e0685058881d540e16072f068281e1c011600d1008b827dc18f20c37001680084006201a1036f81b24164e0aad01e381b0c0d9603390032803cc01b6030f048d82484021e00c5037181dac055602a905be81bb2007b054b036b8153c014e05ed03c8819fc0d5a079303ca81aec0da6079704ea830040de60ba304f3834440d7e0685058881d540df60b09038581cbc1a0a078706328137c016600a9001e81b2c02420be304fb8022c005a00210018831e416e20c37036481ad4182a019f00d081b740dbe059701e38235c10a205030231804e60b02011f8236814fa0167054b036b8151c0a86054f02f681e440cfe06ad03c981e540d7606d303cb82754180206f305d18279c1a2206bf034282c440eaa06fb058481c2c0e5e0d0503c381bb4109e050502c682d44184605d5049781b240d9a07c5040b8289c01be07bf004080d24011a008b035a831e417e200b1809c826d2007b00a7026f831940a9606d702a38150c0a9e05ed03c8819fc0d5a079303ca81aec0da6079704ea830040de60ba304f3834440d7e0685058881d540df60b09038581cbc1a0a0787005481b2c17c6008b008b831e416e20019061b83054033e01a1036e81b7c10a20503059380b9c0b02053f05598157c0f9e046d028d811bc106a04670371824640b120125001e827dc063202ff01b080c74097a06cd042e8036c171e05c48054c029c09be054b036b8153c0bda0791033f81ab40f260795035d81b4c0f2e09d5060081bcc174609e7068881afc0d0a0b1103aa81bec1612070b0397834140f0e00a9035a80efc061a0ac101b080ce40d9206cd065481db401be0081061a8022c017a0117008e830dc01620cb705c181b740dbe02b3042882c9c12b60c550361402a609be0c6502a581b5c0a8e054302a7817b40f22067f035681e4c0f2a06bb036981e5c13aa0c01037982e8c13ce0d11035f81a1416220755037d82c240e16072f068281e1c0152008b063c82dc4186e0c1500cf806840dba06df04288140c0b02053f02af811b4106a0467023181624024a07f105f8827dc0d920303050a402a609be0c6502a581b5c0a86054f02f681e440cfe06ad03c981e540d7606d303cb82754180206f305d18279c1a2206bf034282c440eaa06fb058481cbc0151) (ReplayFast.packedGroup 2 0x5ac27940f0e008100438097404c2086d02be81b7412260499029881224023a06df065e832a4070a06c903b382cb410e2002904f4810ac077e06cb052f803d401de00bf058d82efc16d200b503ea8276c0b320975025c81bbc133a083b04eb81fdc134608170376410ae070a06c9027680ce41372))
def a1 : List (Nat × Nat) := [(30,0xfe07c83c41d20a1048022010e07e), (73,0x10007f03e41e20ec07403601800a104c824010e07e02a8144092038), (84,0x1fc0f906a82f014809903f0104072029), (88,0x46013005102481140700350100064022005), (89,0x3f81f20f107483841aa0a1048021c0fc07c), (90,0x1bb8cc05530a6050026812808884001fc0f907883b01d00e106c03541840c005802a01440a104f0270132092048022811008703f01500a0049021010407003001480900440200090030010005), (98,0x33c18c0a604b022010e00f), (104,0x3f81900a804c024011008703f01a00aa020), (143,0x10007783841b80d8068033c196060), (156,0x8003c41d80e106e03601a00cf06582c00e0060), (161,0x4441fc0f907083541780aa052028413208703f01f40d805a0258124038011), (227,0x1fc0f907883b4142090044021c0fc049), (268,0x3b01780b0055029014209d), (298,0x1fc0f90788284130090044021c0fc049), (341,0x2000fe07c83a01c20d503f00e4052019), (345,0x1fc0f107783ac0fc04e), (383,0x1fc0f9078828412008804381f80aa049), (438,0x3e41d40e606102f01700b50520288128034), (450,0x8003e41d00e106a82d4132078), (530,0x1fc0b603f00fc066027)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6b48237c34140d7e075503758044c08b601a5004580a240f22067f035681e4c0f2a06bb036981e5c13aa0c01037982e8c13ce0b11037d82c240e16072f01fa80b5c01be07670140809fc140e0c0d047281cd40d8607ab06924116e0d9a0303816b82e0a04430685001e81bac0dce01a50682834440d7e075503c8819fc0d5a079303ca81aec0da6079704ea830040de60ba304f382c4409c20157004580914044206cd059a80b5c04aa025d012f823941542041d03d481b8c0dbe0a7d015bc089412b9025583c8819fc0d5a079303ca81aec0da6079704ea830040de60ba304f381afc16220755037d82c240e5e008105f18313204430685001e81bac0dce01a50682834440d7e075503c8819fc0d5a079303ca81aec0da6079704ea830040de60ba304f382c4409c2015700b38022c051206fb058481cbc078a0c85040c8088417c60b03060f809fc014e06cb037680b4c05ae034701a982d5410920c748053c19fc0d7e0685058881d540d6a092d0053408860b2e04e103758097c04b60b4305eb830a4080e06ed00bbc2e240db900a7835a82064078a0597034281bac0dce01a50632819fc0d7e0b1103aa8341401020be3058b8307c01ca06cb05e280c040805006f8682834440d7e068503aa81e440cfe06ad03c981e540d7606d303cb82754180206f305d18279c1622003d037581b8409c20157004580a2418ca06fb058481c2c0e5e07870053805dc0dbe018f011081b240b2e006f017e80c0c0d6a0a01020882d0c01020be301e4803940d9606cd02f983214103202830201809b407ba06c28110c1a14007a06eb00bb81b7c031e0d05068881b8409c200a7035f81d540f22067f035681e4c0f2a06bb036981e5c13aa0c01037982e8c13ce0b1100ab8044c011606fb058481c2c0e5e0787010e82d0c11ca0c2903d4832f4165a002f035a801bc1776058d065b81bb2043b06bf010e8020202ef0d05068881afc0d0a075503c8819fc0d5a079303ca81aec0da6079704ea830040de60ba304f382c44007a06eb03708138402ae008b037d82c240e5e041d04728020402ee06c9010ec24b401be06b501b081b3202ef0d11068281afc0d0a075503c8819fc0d5a079303ca81aec0da6079704ea830040de60ba304f382c44007a06eb03708138402ae008b037d82c240e5e041d04728020417c606cb01e08029c0e16078702cb801bc05fa0303035a82804162e00e5020881b34089205f3008e82d540dba015b82298219a02af0791033f81bec0d5a079303ca81aec0da6079704ea830040de60ba304f382c240d0a070b065c830dc0342019b0624402d60d92076d039783414022600b9065b80d840d6a001f05ef4029e0dd60791033f81ab40f260795035d81b4c0f2e09d5060081bcc174609e7035f81a1416220755037d82c240e16072f0281814140a0e0c25036e81bb40336001501448022c02ce015d008e804ac08920b43020e809fc05060be3036f80b3c04da026f036581b340d8603dd047c401be0dc204e1001e81bac0f22067f035681e4c0f2a06bb036981e5c13aa0c01037982e8c13ce0d11035f81a1416220755037d82c240e16072f068281e1c097a04b906148101c0dba019b03c180054197a028900458044c02ce015d00b081c9c0ede00a7036f8107411ca027f01418020401060be302fa808e4055e077b03be81b2c07820c5901bf8171410ba0a3f022d8055c02b60221003780874056e0c5c8053c1b740f22067f037d81ab40f260795035d81b4c0f2e09d5060081bcc174609e7058481c2c0dd6078300cd8058409c20d11035f81d541a0a00b50053817cc0bd205f5036681bb417f20281013f81dac0d86026f04728042c11f20cab052e402d602ee041d047280a0a014f06dd03c8819fc0df606ad03c981e540d7606d303cb82754180206f305d18279c1612070b037581e0c0336016100ae813841a2206bf058881d540e5e00a70472809fc0506008105f1808e4055e01750365814fc078207cf0412817140b5205248053c1bac0dba019b03c8819fc0df606ad03c981e540d7606d303cb82754180206f305d18279c1612070b03c18057409c20c65068881afc0eaa07ab03d28107c0dc60467029f82afc047206ed05fc80a0416660c670361400f60f22067f035681e4c0f2a06bb036981e5c13aa0c01037982e8c13ce0d11035f81a1416220755037d82c240e16072f068281e1c014e05ed001e802d40dae0cfd0274812640882041d020f81b7c0dc60c3700b3809540d6a042b03708253418220c29036e832f4165a002303648165c086604bd0233814fc157e06ed0234c213c16a1046783e7808cc104a05248219c1b740a0a0507062881bb20857012d00108280204ab067f03c881ab40f260795035d81b4c0f2e09d5060081bcc174609e7068881afc0d0a07550588834140df60b090385802d40dae00a7067e810740dbe0c3703d4800f4093204e9022081cbc0f0e0255009682804005a0d01017fc0f1c0d910255805380d840d9a067f03c881ab40f260795035d81b4c0f2e09d5060081bcc174609e7068881afc0d0a07550588834140df60b090385802d40dae0cfd020e81b7c186e011303d4800f4093204e90220817b40e5e078703708319418220c29065e8071c078e0a7d01c2832040cb60b8f06754071e0f22067f037d81ab40f260795035d81b4c0f2e09d5060081bcc174609e70584832a40dae06e104a681b740882040f06148304418ca06cd00b38044c01160d11035f82c440eaa070b0397834140f0e06c903b38037c165a087105c1800a4010e0339069080b3c077e078504d1815f40d960161050381f8400ca00f5007783102016b003d0053817b41a2206bf012a80d840d9a02ff0370802d407a200df0073831fa016b068503c8819fc0df606ad03c981e540d7606d303cb82754180206f305d18279c1612070b068881afc16220d0503aa8071c014e05ed001e80bfc0dc20c6506418005402ce00b900898022c04aa0361036680d54069204ed039781bc413a609d104ee802d413c1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xc65037d82c240e5e006f037380694044206c9022d8321408de04c7004082f8c16060c1f013f824b4122a00e3036581bb4195e06b505d58206c0a8a034701a98167417260c748263c1a140eaa0791033f81ab40f260795035d81b4c0f2e09d5060081bcc174609e705888055c0df60b09038581cbc0f0e0b430472830a40f520cbd0596800bc1776) (ReplayFast.packedGroup 0 0x37c1b8409c2015700898022c0512))))
def a2 : List (Nat × Nat) := [(30,0x7f03e41e20a1048022010e07e), (55,0x15501fc0f907803401920c20540288142090045022010e07e03881500600290100044014008), (83,0x15502e012807f03e41e00e006c03541820b5054028413009004501f80d0024), (90,0x4441fc0e105a02840fc07d03a01c4052005), (171,0x11007f03601aa0c9048022010e07e03880c0040008), (173,0x3ac1b80d0067833418804c), (187,0x14c07f03c019807e03e8184088011), (227,0x11108003f81f20f107403601a00c005a0284132096044021c0fc054027812002a011), (270,0x4a01fc0e105402840fc06801a80c0048008), (298,0x12807f03601aa0b5054026411008703f01a0082011), (347,0x16007002000c2057028013c040019), (383,0x1fc0f905c82640fc034), (385,0x14006001c40c204101a80c0052020), (533,0x11106282100aa02400c8030010005), (537,0x2980fe07083741aa0cc03f014008800c), (557,0x2800fe06001f80e206101a80c0052020), (563,0x7f037c1ac0d306702840ae04f), (564,0x4001fa0f1070835416a07c)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1b50500401be0f22067f037d81ab40f260795035d81b4c0f2e09d5060081bcc174609e70584800cc007a06eb034281b9c034a070b068881afc16220d0503aa8005402ce0cb500898022c05120b0303768215c18ee0ce5022d809520067003d037581e440cfe06ad03c981e540d7606d303cb82754180206f305d18279c1a2206bf034282c440eaa06fb058481c2c0e5e0d0503c381b84006606d700d080974002a028900458020417c606cb01e0801bc0d6a04e5018682b04067206c900178087401be0a01037381b34023a0c7d0056c324c0db9006f868881bac0d7e06d7012e81e440cfe06ad03c981e540d7606d303cb82754180206f305d18279c16220755037d82c240e5e008b004082f8c0d9603c100a480a2403420c65038581e1c125a00e5064481b240d9a0a01064282064183e0c29008e80a0c080606dd03e680f7407ae06c3013681b7c008a06e7063e81bb410ae046a8022c1e440f26047f01ad8140c11ce08668019c1b84007a06eb03c8819fc0d5a079303ca81aec0da6079704ea830040de60ba304f3834440d7e0685058881d541a0a04e100ab80a24048a008b0089801bc034e00e303648165c04ee06e7012a8097404be025b001980f1417ae0caf037680114080e09910371802b408fa06b5036f8077c143e023c8056c1b9c0dc204e103cb81e440f26079504768262c0a1a0ae5036f401160dce06eb03428069c0f22067f037d81ab40f260795035d81b4c0f2e09d5060081bcc174609e7058481c2c0dba0beb0253400ce007a0d05068881afc0d0a075503c8819fc0d5a079303ca81aec0da6079704ea830040de60ba304f382c440dd606e102708055c0512008b0089801bc01c606c9013b82cd4006607830612823b40db900338370801bc01c606c90682800f41a2206bf034281d540f22067f035681e4c0f2a06bb036981e5c13aa0c01037982e8c13ce0b1103758138402ae028900458044c04ee0b3501e381b9c0d9a02d700d38095404be025b02cb816fc0bf2081f045681f6c05fa0c65037d82c240e5e0281001980c2c0f9a07cb019c80394010e0109004a81b0c06f6038c8019c00f40dd60d05068881afc0d0a075503c8819fc0d5a079303ca81aec0da6079704ea830040de60ba304f382c440dc204e100ab80a240116011300378038c0d920277037381b3405ae01a701408165c04aa025b012f82cd4078e05c3047d8217c05fa0253012b8059c048a06fb058481c2c0e5e09e104f2827140f0e036703dc81edc0e4607c7047682be40dba0c29065e8057402c2020503be8275c0dde097504ed8011415820033036580e54015a0a0c8022c1d5401ca09770022804240ec6023d04ef81cac139609c704f6409560d920685068883414079206cd012a82cd2079306c90373800f40dd60d11035f81a140eaa0b0303768207c0f22067f035681e4c0f2a06bb036981e5c13aa0c01037982e8c13ce0b11037d82c240e5e008101e483214014e027f01a380d4c04aa08ad03f7831d204ef06eb03428069c0dc204e1063281e440cfe06ad03c981e540d7606d303cb82754180206f305d18279c1a2206bf058881d540df60b090397814dc090a048d029881b7c0dba0783013b81554085e0081004182f8c04fe0283057c80f240d9602af0137809b40d6a037f05aa81b0c01ca07d7036680e2e07ba038a813bc165c0dd60d11035f81a140eaa0791033f81bec0d5a079303ca81aec0da6079704ea830040de60ba304f382c240e5e027701e280d840b7e06b5012d82c5a04ef06eb03c8819fc0d5a079303ca81aec0da6079704ea830040de60ba304f3834440d7e0685058881d541a0a06cd013b8039c08df025b019fc0b54166d027783668165c18ca06eb03c8819fc0d5a079303ca81aec0da6079704ea830040de60ba304f3834440d7e0b1103aa81bec1612072f068280e1414260c5902e481ad401da06cb00438019400da06c3013a80a0412ee0109013781dac01ee06ed059980e2a04eb06c3036581b3418ca079703ca80b3c180a06ed049781f8410920853042d820d4107e098301c581f2c01ee0a348071c34141a2206bf034281d540f22067f035681e4c0f2a06bb036981e5c13aa0c01037982e8c13ce0b11001e81bac09c2015700898022c18ca06fb058481c2c0e5e00e30366832dc08b600df05c181d9c195a0871037681b9c0102008702fa809dc04ea0a070047814140b1a0b3302428097c0d86092f02e48316406f606cb007b80e2c10820221841f815b201c70d05068881afc0d0a075503c8819fc0d5a079303ca81aec0da6079704ea830040de60ba304f382c44007a06eb02708055c01160059037d82c240e16072f03c38038c0dce021d01b08097404be06b5007082cb4003e09b5002a8330c180d00e3801e81bac190a068500d3834141a2206bf03aa81e440cfe06ad03c981e540d7606d303cb82754180206f305d18279c162204e100ab80a240df60b09038581cbc0a7200e30463809fc04be025b011080cfc08de08a1023e81b7417d60c448237c1bac190a068500d380a2405020c6503c8819fc0df606ad03c981e540d7606d303cb82754180206f305d18279c1612070b020e81eac0f4a06df02538332404de06c304c180e2418ee073503b68281a0443005903c8819fc0d5a079303ca81aec0da6079704ea830040de60ba304f382c440df60b09038581cbc0f0e06b500708347a01c7008b002c813840f22067f035681e4c0f2a06bb036981e5c13aa0c01037982e8c13ce0d11035f82c440df60b09038581cbc1a0a0787016980b64059a06ed02c68088404ba025f06578316401c603cd036581ad4161e0d1d059640886059a06ed040d80b5c05b202d30270831940f22067f035681e4c0f2a06bb036981e5c13aa0c01037982e8c13ce0d11035f82c440eaa06fb058481cbc01020be304968038c0d9606b5065782eac0806034701a9815140b3a0c8e8037c34141a2206bf034281d540f22067f035681e4c0f2a06bb036981e5c13aa0c01037982e8c13ce0b11001e801bc0dd5) (ReplayFast.packedGroup 2 0x55e0de60ba304f382c240042002d035a81b24078e098b06808038e0f5208a08037c1e440cfe06fb035681e4c0f2a06bb036981e5c13aa0c01037982e8c13ce0b090019800f40dd606850373806940e160d11035f82c441a0a0755000a8059c196a0245039781e1c00de025d012f81b5c09c2040705a18264408fa06e3036f823a4036e))
def a3 : List (Nat × Nat) := [(25,0x7f03e4142090044021c0fc054), (34,0x3841aa0cf06683101820ba050827810e04c), (55,0xfe07c83801aa0a1048022010e07e), (86,0x3f81f20d506081f80f804c), (113,0x7803a01c00d8067032412e090044021c0a0048), (171,0xe040fe07c83c01d00e006c03341920c2051024812008a044021c0fc055028012008402200a8048014006), (272,0x3f81ee0f007783a819c06e), (314,0x8003f81ee0f406e03541800b605a829814208704081f80e202e), (315,0x5c028012807f03e41e00e1068832416a0a1048021c0fc054), (415,0xf006002400f207103401400820380180080022008), (453,0x77030416e0b005782a814c02e), (567,0xf006002400f207102801040700300148080022008)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x79704ea830040de60ba304f3834440d7e0685058880044164206d703aa81bec1612070b0682800b40d92003d00458045c19720c3705b880684033e06df036e81bac0dce085100f3817b406c20b27036681dac05ce0a5f006d8043a05cf06d703428067c0dce01a10375817b4164e0791033f81ab40f260795035d81b4c0f2e09d5060081bcc174609e7068881afc16220011059080d2406c201a3036480cb40646032b03cd81e740d9602e700d98024c0b3a05af0545830e408c3055f02c0400f60f22067f037d81ab40f260795035d81b4c0f2e09d5060081bcc174609e70584800b40d920011068881afc0d0a0b11059080cb40dae079b03ce81e7c0eaa072f06828020417c6003d00d08062c03460195037581b7c0dba0851068a80b9e0dd606cb019680c8c0656079b03ce834440d7e079703ca80d84069206cd0073817b4164e01b302d38167403d60bff02df816040abe0a8a80f5c1e5c0f2a05af04618157c128101b3836681b2c07560cab0544406b60dc605a90068c146c0995003d836581e440cfe06fb035681e4c0f2a06bb036981e5c13aa0c01037982e8c13ce0b09001681b240dae0121034281c2c002a014904d38242c036601ad0371816a4143a0033826580066099a08250259400460f22067f035681e4c0f2a06bb036981e5c13aa0c01037982e8c13ce0d11035f81a1416220755037d82c240e16072f068281e1c007a06eb001980044003206d700d08097402420d2d000a80344197a06c90045813b4072a0be303654006600220033001e81bac0f22067f035681e4c0f2a06bb036981e5c13aa0c01037982e8c13ce0d11035f81a1416220755037d82c240e16072f068281e1c09d201eb00d08063c03360d0d036f81b740aaa03c9020680abc0d9201e7000c8008400620395035a825140d9606cd05f18036c0ed602cf052b40066083a0791033f81ab40f260795035d81b4c0f2e09d5060081bcc174609e7035f81a1416220755037d82c240e16072f03c3827dc140209f5004182f8c003206cb017380dfc17160abd048c81ad40dc6031500ed8014a055f06bf0397800b413ee021c80f5c004409d20033001e81bac0f22067f035681e4c0f2a06bb036981e5c13aa0c01037982e8c13ce0d11035f81a1416220755037d82c240e16072f068281e1c002a008b00f581b24005a021d05008049c025a06dd0102c1234168501eb834281e440cfe06fb035681e4c0f2a06bb036981e5c13aa0c01037982e8c13ce0b090385834440d7e0b11068281d54002a016700458004409d20033001e81bac0e5e078700f581b2c17c6025f012d808140dba0127012a832f40dda002102f48163c182d025583c08085c02b90205868881afc007a06eb034281d540f22067f035681e4c0f2a06bb036981e5c13aa0c01037982e8c13ce0b11037d82c240e5e070b068280054011600330008807ac0d960be3012f8097409d2078702468110411ca040d021581ea4197a06b501e38340203d7008b0144813a40dd60791033f81ab40f260795035d81b4c0f2e09d5060081bcc174609e7035f82c440eaa06fb058481c2c0e5e078701db80e54140201210093804b40dba03c9024681b7c08920b4303d581e94010201e703c0809fc050605f5015780b3c04de026d05aa81b340d8607d7044e80e2203cf06ed0037c17a412050043840f8229a00230033001e81bac0f22067f035681e4c0f2a06bb036981e5c13aa0c01037982e8c13ce0d11035f81a1416220755037d82c240e16072f068281b9c034a001501448022c0292006f002182c0c01060be3037681b2c06fe020500f5809540b1e001100f48079c03ae06b5037182ab4157a0be903e081f2c0bd60366812ac34440d7e075503c8819fc0d5a079303ca81aec0da6079704ea830040de60ba304f382c440df60b0903978022c17c606cb0089834140f0e06c90016824b408b606b501868349c06a603048008c09540f22067f037d81ab40f260795035d81b4c0f2e09d5060081bcc174609e7058481a14006606e7001e81bac034a070b068881afc16220d0503aa80054029200430102807ac0116072f004082f8c0d9603c1004180dfc02ce0cb5014482c0c0dda0857012281e1c103e039505008049c025a03c9036f811f4198605a9055e80c4c0a8a03ad000880e4c0f8607c7051f81184108e0c9e823ec1b9c143e01d1043e80ba605ae06cc8008c1b7c0d960685068281f2c0022036701748074408d703dd056a40f2608fa096a81cac1e440cfe06fb035681e4c0f2a06bb036981e5c13aa0c01037982e8c13ce0b090010800c4155a06b4812ac010c0d0a0791033f81bec0d5a079303ca81aec0da6079704ea830040de60ba304f382c240e160d11035f82c441a0a0755001e81bac0dce01a5000a8052401160033039781e1c024201e50696832f40d9200210018831ea040b0c8d036b407ae006606e700f58010c0f22067f037d81ab40f260795035d81b4c0f2e09d5060081bcc174609e70584800f40dd6068500d281c2c1a2206bf0588834140eaa001500b3832d401160245039781e1c089e04f1026c81ad4166a042b0496800840d920a0100e88048403a5004383c8819fc0df606ad03c981e540d7606d303cb82754180206f305d18279c16120033001e81bac0d0a06e700d281c2c1a2206bf0588834140eaa001500b3832d400b20245039781e1c04ba025f036b8010c09e204f3026c81ad4166a042b001082e7c01c206c900e88074e132606de80e8c1b8c0dce0a1f047482bec036f020f0376806be10ae015782c782d120087003d0375834440d7e025d036b8096c04be0791033f81bec0d5a079303ca81aec0da6079704ea830040de60ba304f382c24006606850373806940e160b11068281d54002a0167065a8074c048a072f03c38055c14020cbb066181074084606e3036f823a403ae0a1f00d7821f403a201cf016c80b5c008606cd036580eec036b05ab02e04055e0dae0685037581b9c034a0791033f81bec0d5a079303ca81aec0da6079704ea8300402ad) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x685058882c84065a0755037d82c240e5e0d0503c3834b401be0092801ec1e440cfe06fb035681e4c0f2a06bb036981e5c13aa0c01037982e8c13ce0b09036b804841a2206bf034282c440eaa070b0397834140f0e003d04fb82804197a0be3061b82dc40342019f036f81b740dd606e7042880abc05cd003d83c8819fc0d5a079303ca81aec0da6) (ReplayFast.packedGroup 1 0xabe04ba06eb0131800440f22067f035681e4c0f2a06bb036981e5c13aa0c01037982e8c13ce))))
def a4 : List (Nat × Nat) := [(8,0x3f81f20a1048022010e07e), (12,0x7b03c81be0d806b835018c0c204b02480ac052), (25,0x3d81e40d806b835018c0c204b02480ac052), (30,0xfe07c832014209004381f80d0055), (33,0x8003f41e80ec070833416a07c), (55,0x1fa0f9070833416a07c), (104,0x7b03841b00d7067831812c056), (171,0x3f41f20ec06e030416a07c), (214,0x1fc0f9070836019e0c605b82580fc056), (215,0x3f41f20dc066830416a07c), (217,0x1fc0f606002e015c0a604f02580fc036), (218,0x8003e41d00d805c02dc0f0077), (219,0x1fc0f9066830416a07e03e01840ba055), (232,0x2c00fe07c83801ac0cd06082d40fc05802a814009e020), (233,0x1fc0e8066832418808804381f809c048), (243,0x3f81f20e106682d40fc07c), (245,0x1f20f707a83c41cc0e106782d410e070), (258,0xe106c03341920c404401c40d2029), (298,0x14c06601f40e2055028013408800c), (343,0x10007f03e41d80c806002a014209004381f80d2055024810406a029), (372,0x1fc0c004081f80e2061), (458,0xfe06c02dc16a08804381f80aa015), (484,0x6c033c19a0c9062022010e048), (560,0x8003c41d80eb068033c160070), (565,0xf906b83041700b7057829812c036), (574,0x2c00fe07c83801ac0cd05a81f80e205802a814009e020)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3d044f81ad4012606eb00ec80684034e018f00cd806940dbe06dd0373813a403da01ad01a780d6c035600dd0070803ac01da06cb03648206416aa0453023a811dc108a0841028c8076e0f7e01b181eb82e02035706e7036f81e440cfe06fb035681e4c0f2a06bb036981e5c13aa0c01037982e8c13ce0b09035a800840d7e072f03c3806ac04be044b0096827d4009601db03718146c120901ab836f81e440cfe06fb035681e4c0f2a06bb036981e5c13aa0c01037982e8c13ce0b09035a800840d7e072f03c3806ac186901ad801e81a14012606eb00ec806940dce04e900c781b7c034e01a103c8819fc0df606ad03c981e540d7606d303cb82754180206f305d18279c16120011044f81ad40042079903cd81e7c1a2206bf058881d540e16072f068281e1c0d9a00e500d6804b40896055500d5c0204011a004b00d88076c035606e3028d8133c08ee02798415826fa035b06bf035a81b3401ca00210397827dc13ea09f9061a82fdc010e004b013c8076c124201ad006081b2a03db0685004981bac03b201a503738066c0dba01a103c8819fc0df606ad03c981e540d7606d303cb82754180206f305d18279c16120011001e8227c0d6a002103cf834440d7e0b11038581cbc1a0a078702f9817a40bea06cd0376803940ed60977008a8045c13f2012d00f640766012606eb03c8819fc0df606ad03c981e540d7606d303cb82754180206f305d18279c16120011001e8227c0d6a002103cf834440d7e0685058881d540e16072f068281e1c002a0cbd0122801640116042b00908049c0dba01ed007281b3403b205f302f5817dc0dce09630376407b60d6a0021033f81afc162207550397833040102004b012f807a40896048d0373407660f22067f037d81ab40f260795035d81b4c0f2e09d5060081bcc174609e7058481e1c0022003d044f81ad400420d11035f81a140eaa072f068282c44197a0127036e804840e160015021580a24012606eb03cc81e6c0f3a079f006e8038401d600ed036581b2403b204e9024680d3c06b601e705aa8112c0f020555014182c0c03da05af01d580f7407ae06c303df809b404e20457023a81b7a03db06c9036e81ad40f0e079103c9817140b5201ed0281813e4112e02ab83df809f6072208a480f6c1b8c0dba0867029f8114c08ae0525011981b7a03b30d11035f81e5c0f26079103ca80044007a089f035a803840d920819006e81b2c01da00e5033f81bec0d5a06bb036982754180206f305d18279c16120787001081a140eaa072f068282c44197a0127036e81c2c002a0245004981bac0dce009f03768215c0b1e05d5063b81f1c06d6089701ef805ee18720402804fc0b3412c5009383c8819fc0df606ad03c981e540d7606d303cb82754180206f305d18279c16120011001e8227c0d6a002103cf834440d7e0685058881d540e16072f068281e1c0a960093004f80054197a0245002c810ac024e06dd04288123c089604e9066082cd401ba00e100758039401da05ef04028345c0d9606c902c381b7c1032056302af8100c118607cd02e380dac074e07c104524027e0126003d02a581e440cfe06fb035681e4c0f2a06bb036981e5c13aa0c01037982e8c13ce0b0900088227c0d6a002103cf834440d7e0685058881d540e16072f068281e1c093e0d1502f6813a40896012d0215827dc186e06df004f809f403360b17061a82fc417c606dd0072803b40d9206cb042881b3416aa080502af824f2013f067f03c881ab40f260795035d81b4c0f2e09d5060081bcc174609e7068881afc0d0a07550588834140df60b09038581e1c0e5e0011001e8227c0d6a054b024f8024c0f3e0d1502748112c08560c37036f80084025a09f904fa827dc0bda079b0468815940d86009f040281b3401ca0c1b002581b2c03b601ac804fc1e440cfe06fb035681e4c0f2a06bb036981e5c13aa0c01037982e8c13ce0b09035a800841a2206bf058881cbc0e1607870096827d40bda0d050436815f40dba084d00cc82204096e053f028d81b8c03b602ab05cf4024e007a054b03c8819fc0df606ad03c981e540d7606d303cb82754180206f305d18279c16120011044f81ad400420d11035f81a1416220755038581cbc1a0a07870090807b4140209f5065e82e7c16e201a1068a803940dba05ed03668201410d9003d800881e440cfe06ad03c981e540d7606d303cb82754180206f305d18279c1a2206bf034282c440dae0b210196800f404ba02630375807640d96009f01b0817b40d9a00db00bd8065401260851036e405ee1a2206bf00ec81b2c0f22067f035681e4c0f2a06bb036981e5c13aa0c01037982e8c13ce06850588800441642009f01b081b3401b6032d036b800f404c2032b0131809740dd605ed02df817040eaa06fb058481c2c0e5e0d0503c3800541a5a008b008981b24010e058f003281bb40d8608bf03b5805e601ee010e804fc07640d9606d7068881afc007a025d03758098404c6001103c8819fc0d5a079303ca81aec0da6079704ea830040de60ba304f381a1416220b21019680cac0df60b09009081d540e16072f068281e1c0dce0d1500f2800541a5a0245004f8052402ce06c9066c805140b8205bf02c781bb411c60cf3057d829bc05a20851036f81b3402f60179050f82014103205a502c28100c11860561057b81b0a03b306d7068881afc007a025d03758098404c6001103c8819fc0d5a079303ca81aec0da6079704ea830040de60ba304f381a1416220b21019680cac0df60b09009081d540e16072f068281e1c03b206e7068a80794002a0d2d01228052402ce06c9066c805140b820c5902d48163c0dc606ed0098829bc0dbd01d9836b834440d7e003d012e81bac04c20263000881e440cfe06ad03c981e540d7606d303cb82754180206f305d18279c0d0a0b11059080cb4065606fb0584804840eaa070b068280d840bda05c1062c8169c0b52059d037182b5c03b202af0364807ac0dbe0c3700c580b9e026209588157c1b340dae0d11035f80abc0079) (ReplayFast.packedGroup 2 0x1ab840c8165c069e035b02f9824c418b205c501eb80e9c0aaa054b021a810e40f7e0c21055c81bac098207ef03f68209410560c2304b8814fc0dba01a505d28024e05120b02801ec00440f32079b03cf81e440cfe06ad03c981e540d7606d303cb82754180206f305d18279c1a2206bf034282c440eaa06fb058481c2c1a0a))
def a5 : List (Nat × Nat) := [(30,0x3f81f20a1048021c0fc055), (73,0x8883c00fa07103401840a0030), (79,0x16007001f40e206102a8140040019), (188,0x14006002fc08203c01c00dc060020), (189,0x4001e80c105f02f01700b705a8250080034), (213,0x1fc0f907083601aa0c906082e016e0b50580284130092048022811207e03c01500800340180080022008), (216,0x3e81820bc05d82dc16a0aa), (237,0x3e81b40c105e02dc16a0aa04f027012408a), (316,0x6f03601ae0d4069832c18c0c204b02480ac052), (318,0x3d01760b805b82d4128034), (341,0x3d01b40b805b82d413c09c04a0248114034), (371,0x11106401600ae0500278124088008)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x813020180e4401be06c881a4c1b2c0dce0d0501a381f340d9a03ab0168816a4047601dd03714050e007a06e1000880c8c097606eb03c8819fc0df606ad03c981e540d7606d303cb82754180206f305d18279c161206850385834440d7e0b11068281d54011e06e700cf8005402ce0cf3042881cbc01160113005981b2c048a0c6503cd81e74059606c9047d80e440f7e07cd01d58050c065f0773047f40b2e0d0a0791033f81bec0d5a079303ca81aec0da6079704ea830040de60ba304f382c240e160d11035f82c441a0a0755004781b9c033e001500b38044c01160245001e81b841a520d348103c1bac0dce068500cf831940bce050b042781b74023a018b00ecc29e4034f0585023d812a2030b0d05068881e440cfe06fb035681e4c0f2a06bb036981e5c13aa0c01037982e8c13ce0b09035f81cbc0d0a0755058881c2c011e06e700cf80054011601130375802cc0d960011059080c8c02ce01490122800f40dc204b9025e804940316018503768179c109e0d3502ea8207c0d91018583c8819fc0df606ad03c981e540d7606d303cb82754180206f305d18279c1612012503738319419e6041300c24062e04c6055b04858329c027d018583758050c0b9605c302f782e640d9901438375821440f2e0795042e816a40b4e0835069781b7c090200b582af8160a016706bf05f18098c04c205bf02f8817bc0bce06cd03768036c1721008f801e81b8418ca001103cd81e740f22067f035681e4c0f2a06bb036981e5c13aa0c01037982e8c13ce0d11035f81a1416220755037d82c240e5e04df00c281ad4113e032b019180d84069206d703668023c016a01a100d180654033e018b037581b740dbe05ed00a1802cc0a060b2702c0814fc0ed606c302af811b41516046302c481fc40fda04bd005482174036605c50165830ca016b079703c981e440f2a001100c281ad4113e06d7068881afc011e026301aa80d240646032b001e81b8409be067f035681aec0da609d5060081bcc174609e7034282c440eaa06fb058481c2c0e5e0d05000a8022c02920be3010e81b2c0d920597047d830ac0722090b03df82424150e06e28047c06140d6a0361036681e5c0f26079103ca80044113e06d70195800f40dc204df033f81ab40d7606d304ea830040de60ba304f3834440d7e0685058881bec1612070b06828023c0dd601a1012e8332c128608c7006f8069a011f0185035a80d840d9a079703c981e440f2a0011044f81b5c0656003d03708137c18ca067f035681aec0da609d5060081bcc174609e7068881afc0d0a0b1103aa81bec1612070b0397834140bda01430641800540512008b00898052403560493036e8047403b2076b03c282e64140e05bf0509826e40b1205930364802d401be087102c28021c011e0d3080ecc137c0dda0b5102c681b2418a605be80d5c17b40d9a04df0632815f40b0e025d0665809cc050e0b8300d3c1e0c0f0206c900b0c079c0db9014383cb81e4c0f2207950008806140d6a089f036b800f40dc2067f035681aec0da609d5060081bcc174609e7068881afc0d0a0b1103aa81bec1612070b0397834140f0e074d03f081fbc0fe60851042781b740dda0b71008e8065402ce0a0101b5805840e4e020700a140616007a06e1026f831940022079b03cf81e440cfe06ad03c981e540d7606d303cb82754180206f305d18279c1a2206bf034282c440eaa06fb058481c2c0e5e0d0503c380cbc164201ab00d381bac0a9605ed024c821b412e608d102be829e40dba074d03f781bb406b601d902948141c06d6019500c28112c0dbe04b502b281b0c086209f500208133c0dc50431835f81cbc0046001f03648165c073a03b701e281b2c18320065058e40dae002a034f80b38057203b30791033f81bec0d5a079303ca81aec0da6079704ea830040de60ba304f382c240022079f001e81b8409be0d11035f81a141622032f05908069c0dd6054b024c831940bda086d036e80d6c14f206ed02be821340fde08d104b9806ac0eaa070b0397834140f0e034f000a8044c197a0b2d001181b240b2e039d00ec80f1411760c19036140d6e0822011d022540d3e007a06e1063281e440cfe06ad03c981e540d7606d303cb82754180206f305d18279c1a2206bf034282c440022032f05908069c0dd6054b024c817b40afa07ef043681b7411a2097300d58137c0f3e06fb058481c2c0e5e0d0503c380654033201850225814fc0dbe0c29028d8158c0dc60ad702c480764065b09f50020407660dc20023000f812f416da06c880d3c06ac0f22067f035681e4c0f2a06bb036981e5c13aa0c01037982e8c13ce0d11035f81a1416220011019782c84007a06e1026f81e7c0eaa06fb058481cbc1a0a01d900d08069c031e019b036f81b74080e050304338112c08a60555051f802040b120b67004682d3c0dc6027780118010600960041002a4076603560791033f81ab40f260795035d81b4c0f2e09d5060081bcc174609e7068881afc0d0a0b11000880cbc1642003d03708137c0f36079f03aa81bec1612070b0397834140f0e001501448016401160113004380764086204990298814ac04ee06c9000f826d400aa004103718132c0b5206cb043f834fc12c101d98682834440d7e068503aa806ac0f22067f037d81ab40f260795035d81b4c0f2e09d5060081bcc174609e7058481c2c162200150089808e40e5e008b00408096c04be025d00438059c00b20011019782c84007a06e1026f81e640f3a079f03c38112c080e0c29036e810cc14020b2d03c18008c0d92015d02cb812f403b20a13062c817240a7e03c5036582174098a06cd003282bac04ea083f0157c296c1241023982f9817a40bea06cd00f6c2e440dd901d982cb8137c1a0a053b011b808e414260c5905da80f140d9606cd00d6c0304124101ab83c8819fc0d5a079303ca81aec0da6079704ea830040de60ba304f3834440d7e0685058880044065e0b21001e81b8409be0c6503aa8341401ba00e100758039401da06cb0364806ac0d99) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xc29008e8048c00cd014383c8819fc0d5a079303ca81aec0da6079704ea830040de60ba304f3834440d7e0685058880044164206eb037d82c240e160d0503aa8023c0dce019f000a8059c02920113004580914007a06e1063281e6c0f3a072f005981b2c030a07c7010381bb419e60215020d813ec0286026302ad802040692036703df80f5c0766) (ReplayFast.packedGroup 0 0xcf008305f1802040d9600df01d580eb40d9a080b01cb802bc197a))))
def a6 : List (Nat × Nat) := [(32,0x8c02600ae0380100064028008), (51,0x58026812807f03e41ec0f207883a41c00d806a83341700b405402981440a104c825812409004382100fc07d03c01a00a805002480d40600290120080010005), (71,0x3f81f20e1050824010e07e), (89,0xa004a01fc0f907a03c41b00b805401f80920370180090040008), (90,0x7883b01d60e8068033c160070), (161,0x7f03e41e80d806402e014209004381f80e0049), (176,0x3f81f20e105a81f80f804c), (197,0x14807f03e41e80f107483601900b704c81f80c20500248110052008), (211,0x8003c41d80e807003441980c805802400e0050), (213,0x2e014007f03e41e20ec07403841aa0d006002e00fc05002480c0052020), (214,0x140060020008203801b809c040017), (236,0x10007e83e41e20ec07403801980c805802400e0050), (246,0x2800fe07e030010007e02080e0060020), (284,0x14008083f81f20e103f00e0060020), (315,0x11804c02540ae0380100064010005), (343,0x5001fc0ee060029811c08002080e006e020), (357,0x7f03e41e20e806c02e014209004381f8092035), (406,0x4c02100ae04401c009004001900a0030010005), (407,0x1e80ec07403941880b5), (423,0x8883300d805c028013408800c), (437,0x6602400d805c02801340880300100044018008)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xeb007281b2c0d9206cd02cb8206406c6035d05e28100c0dce05a902ce80e9c03ea06e3054582b5c114a002300298029c027e0141008e8072c0dba0afb063b4029e100e019d00c382bcc08c206de8033c1b5c0f22067f068881afc0d5a079303ca81aec0da6079704ea830040de60ba304f382c2c029200b900458016400220807037d82c240e5e0d050048802041656086903a981b0c0d9a037b01b180d740dce01f5002581c240046001f009f81b24030e081901ce81b7c0fb60a60801ec1e440cfe0d11035f81ab40f260795035d81b4c0f2e09d5060081bcc174609e70585802e40226008b000881bec1612072f0682800f40d9a07530072802040122006702f88179c03d900678033816fa0123059706718007c0d910067836681d4c174200670047c213c0dd9003d83c8819fc1a2206bf035681e4c0f2a06bb036981e5c13aa0c01037982e8c13ce0b0b00458016400220807037d82c240e5e0d0501b180d740bde06e7001e8165c103205bf02e5807e401d6004b00118007c114a039d042f81fbc0fa60067004082cac0eae0a4503614019e04c2025b058f81b5a007b00b9002c81cbc03b9001183c8819fc0df606ad03c981e540d7606d303cb82754180206f305d18279c16120d11035f81cbc1a0a0685038581d5416220011001e81b84011e06e700548019c0dae089f035a82cd401ce0015012280164011600b900df80244014e05ef02a58315c0dba0185068d807760d92001f00708338c161a05be80c2c1afc0cfe092d058b8339a014f068503c8819fc0df606ad03c981e540d7606d303cb82754180206f305d18279c1612070b068881afc16220d0503aa8039c002a00910045809140512008f00088019c0dae089f059a81ad4007a06e1005481b9c0f32079b03ce81e7c0e5e078703758321403ba059700538155404b60caf05ed816fc17ae028101f981bb402860cc901388081c0dc605a900c281b2c01ba00868103c1b7c0dce01df011e808ec04520211058381b7203bb06eb06428022c00b20289035a81afc0eaa070b0397834140d92001f007082cb4136a092d002082c34010e05550371832bc0502018501f9832fc0b82087f06074061602860065056a81b2a028706c30635822ca01cf008f037381a141a2a01a50375402460f22067f037d81ab40f260795035d81b4c0f2e09d5060081bcc174609e705848004400ce06d7044f81ad41a0a008f059a80f140d92001f01dd81b2c07aa03f1068881afc01da06850588800f40dc200a90373831940f32079b03ce81e7c0eaa070b039781e1c00b2008b059680104161a00810043830a40ef206e302aa8019410fe0bd5036181664071a08b302e481f840fb607d7041f8150410690067868881e440cfe06ad03c981e540d7606d303cb82754180206f305d18279c0d7e0685058880044007a06e100548023c0dce0755037d82c240e160d0500cf8019c002a00590048402a609c204e50590402460dce0685068280cac0d6a0b3500fa803b4078a09b503644019e0d0a0791033f81bec0d5a079303ca81aec0da6079704ea830040de60ba304f382c240e160d11035f82c441a0a0755004781b9c033e001500898022c0512003d0370831940022079903ce81cbc00ce025d004182f8c010206cb0048831f40dda00e7036682cd408b602d7064d81b2415fe0cab004a8207c0d8609a500544039e007a06e1068881afc0d0a0791033f81bec0d5a079303ca81aec0da6079704ea830040de60ba304f382c240e160b11068281d54011e06e700cf8005405120091063e81bb40b1a072f00458019c04ba0be303658319400220c85060f8206c118e02d3016b833540b8a0403021f820f40b3a07cd059082e4c06a60c748048c019c0d0a0791033f81bec0d5a079303ca81aec0da6079704ea830040de60ba304f382c240e160d11035f82c441a0a0755004781b9c033e001500b3800f40dc20091037681634109e00e70642831dc168a012306504039e012206ed0427800f40dc2058d02f3834440d7e068503aa81e440cfe06ad03c981e540d7606d303cb82754180206f305d18279c162206fb058481cbc0e160d05004781b9c033e001500458019c04ba0be303658020402920113000881b34166a045b00738227c0d9205bf040f82a9c03160123808e81b7201230d11035f81a140eaa0791033f81ab40f260795035d81b4c0f2e09d5060081bcc174609e7058881bec1612072f038583414011e06e700cf8005401160067012e82f8c0d960083008980a24007a06e10632800440f32079d03c080b34050e0273004881b340ed6010b0503832ac012a073501c781b0a0123001103c8819fc0d5a079303ca81aec0da6079704ea830040de60ba304f3834440d7e0685058883414007a06e106328023c0df60b09038581d540dce019f000a8059c19e60851003380a24059a025d03c080a1c04e60123059080c8c0e5e008b05f181b2c01060149012281e6c0f3a05ef00a1806140b2e05af036480eac0eda03dd0503802440d850185837381b8403160c29025c80854047601f300ee8329202870067034281e440cfe06fb035681e4c0f2a06bb036981e5c13aa0c01037982e8c13ce0b090385834440d7e0b11068281d54011e06e700cf80054051202cd012e81e04050e027300b3833cc10a2072f004582f8c0d960245001e81b8418ca02cb02c381b2409020597036f8172c0b520d2e8091c1e5c0f22079303ca8227c087a043f059a802be0bde05868033c1a140f22067f037d81ab40f260795035d81b4c0f2e09d5060081bcc174609e7058481c2c1a2206bf0588834140eaa008f03738067c002a0167001e81b8418ca001103758019c113e043d021f82cd414f205ef0376825a419e50067837581a140f22067f037d81ab40f260795035d81b4c0f2e09d5060081bcc174609e7058481c2c1a2206bf0588834140eaa008f03738067c002a0167005c8022c048a003d0370800440f36079d039781e1c1642014302c48165c0b1a06c903768314c05960cf30131816bc00cd) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x6bf03a981ad40f22067f037d81ab40f260795035d81b4c0f2e09d5060081bcc174609e7058481cbc0a96054f036b82cf401020be30073c037c0d960ac10364400f602920059012280044100e0d11035f834140f22067f037d81ab40f260795035d81b4c0f2e09d5060081bcc174609e7058482c2c007a054b02a78150c0ab606d700338037401c2) (ReplayFast.packedGroup 0 0x3db0b090397834140b2e0ac1005981b2a01cf06b5006d8039a03bb))))
def a7 : List (Nat × Nat) := [(8,0x1fc0f9050824010e07e), (30,0x4441fc0f907883601aa0b8050821c0fc019), (51,0x11107f03e41e20d506402e014208703f01a0070019), (71,0xfe07883b40fc07c), (72,0x2680fe07c83d41aa07e01c0090032005), (83,0x2000fe07883b01d609103f01840a2049), (84,0x3e41b20d50540240112008), (87,0x7c83c41dc0ec07403401820b0), (115,0x1fc0d806a822010e07e02080e4052018), (145,0x1fc0cc03f012408a005), (161,0x7f02f814c08e03f01c40de02e), (194,0x55409404001fc0f907403601aa0b805402280fc0680180090032008), (238,0x12807f03e41e20e906c035415008804381f8082018), (246,0x2aa05002500fe07c83c41b00d505c02d41500a104c822811008703f012406002900c0028010006)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4d300728037401c200eb050081b2c0d9207110387820640dba0403024b8214407ae07bf00a48117c082e0547041c8171a029306dd042881b840f2e078703c881e4c041e0b590411806e40dda046501518105c0a8e05c68033c00f40022003b01b181b9c03ee035d035a817bc06960357033f81e440d5a079303ca81aec0da6079704ea830040de60ba304f3834440d7e0b3d002c8201c1a0a06fb0584826f40d9600670384830a4023a004b036e8039401c207b1024b821440d92045f040c813ec155204028033c34141a2206bf033f81e440d5a079303ca81aec0da6079704ea830040de60ba304f382cf400b2003d04de81b2c09aa06e3026180044007603630373807dc0bde014904038019c06460145009f804c4063e0327824581b7a0647019f00c88061c15e60d088033c34141a2206bf033f81e440d5a079303ca81aec0da6079704ea830040de60ba304f382cf400b2003d04de81b2c09aa06e30261800440076035d035a80d8c0dce05ef00a48201c0f3a079b017980c7c00ce090b007080674032206c9036e821440afa00a702da826141515031f83cb81e5404c60261012e8171c0afa020182ce8169c15ad003b833f81e440d5a079303ca81aec0da6079704ea830040de60ba304f3834440d7e0b3d00b3805240226008b002c80044100e06fb058481cbc1a0a06cd03a980c8c0102008701318097406b606dd008e80c7c0d6a0bb7010082ed40dc204e1026a8137c137a06e3037381b2c0076019101bf8051419e60c91037680bcc14f1031f83c8819fc0df606ad03c981e540d7606d303cb82754180206f305d18279c16120d11035f81cbc0f0e0d0500088044c0d9a075301918022c167a008101318097406b606dd008e81c3c1402026100438059c029202450451813c409da04e5027a80c7c09b606e7037081b8c0322002d00a28324406fe08ce8191c19fc0f2206ad03c981e540d7606d303cb82754180206f305d18279c1a2206bf059e8059c0292024500088201c1a0a06fb05848036c01ca00df036581ad40d92030d0451813c409da04e5027a80c9c09b606e7037081b8c02420207019181b740e1e019101048299411720cd9064a805740dbe026303a68122c0af90323837381e5c0f260795000881e440d6a08a300a48022c048a0807068881afc1a0a07b1024b8214405ea019f063d83364132d020783d180b8c192206df00c380512007b0149002c80044100e0791033f81bec0d5a079303ca81aec0da6079704ea830040de60ba304f382c241a2206bf039781e1c007a06e1010381b5c167a0121014481b9c03ca0323045180d74068a06cd01aa8036c01be06cb036480c34072a0a01038881c2c0e1e06dd024b80bd40f4602e10171806cc0dbe05a900c380e3e0dc6036780988051206ab078703c8819fc0df606ad03c981e540d7606d303cb82754180206f305d18279c16120d050688800440dae06bf059e80164051206e701ae80d540d9a07530451807940242016700a48044c0116024503978020404c60261012e80d6c0dba070f00c882804028a002d00188233c155a06c881adc1b34100e04970428829e40afa06ed02f882e4206ab06bf036681d4c0242011300458201c0e5e00210072828040102074503878098c04ba0107036e80b44092e0cea8191c1e440cfe06fb035681e4c0f2a06bb036981e5c13aa0c01037982e8c13ce0b09068881afc00220059001e81b84040e06d7014480484167a08070397834140f0e06b505db8008401ba00e1007580394140206cb036481b340e22070b03878206406ae034b02f781b7408060497042880f5c0f7e0323036f80b8c08a202f5023181e7c06a70821023b40c8e0dae06e700f280524048a018700e8804fc0b52026302e040a261a0a03228103c00f40dc200590008834440d7e0d0503c8819fc0df606ad03c981e540d7606d303cb82754180206f305d18279c16120207014481b9c0647036301af81b340d6a00e505db40a26007a06e103c8819fc0df606ad03c981e540d7606d303cb82754180206f305d18279c161202070090834440d7e0b3d02a580044093a08df002c80914100e072f068281e1c05120021050081c440e16070f017a81b7405c60851036f8061c06460bb7006e803ac01ca06cb036680d8c0bde02cb0195c16a40b810323832c8195c06450289801e81b840f22067f037d81ab40f260795035d81b4c0f2e09d5060081bcc174609e705848081c02420d11035f82cf40022049d046f80914051208070397834140f0e06b501af80d740d9a0753019581b7c030e02cb066c80c3c1a020a01038881d240e16070f017a81b7405c2096903618097405ae0349813680a1a06570d11035f800440d6a035d036681d4c06be067f03c881ab40f260795035d81b4c0f2e09d5060081bcc174609e7010382cf40a96049d046f800f40dc201130045809140df60b090397834140f0e02e3020e81134065606dd051981c3c01660cb305c581b2a0657049d040381ec410a202f500cf8192406470cd9058f40b2e0dc601e500a480914026201870532834bc028e06dd0376809741535020782a580044093a079303c881e5c0f2a08df001e81b84048a0807033f81bec0d5a06bb036982754180206f305d18279c16120d11035f81cbc1a0a0787066282b2c08860441036f81ea4083e012d0680807b60dc60a01058882c2c153e06b5036e80d7c14ca06e6801ec059c0116024500088201c1a220d0503cb81e440f260795001e81ad41146035f01ae81b9c0d9a01dd00f681b5c19d20acb024e82a840dda06df03718179c0b1a0a7900c6816fc19aa0a4c80f6c34440d7e003d03cb81e4c0f2a001103c881ad41146035d03668039c011601dd03a980d7c0dce0113033f81bec0d5a06bb036982754180206f305d18279c1612072f068282cf40102026100f681b241a520b8302df80b44187901ed833f81e440d5a079303ca81aec0da6079704ea830040de60ba304f3834440d7e0b3d0008800f40d6a035d036681d4c11460113004581bec03d9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xd0503c382cf40076036301ae81b9c0d6a0067046f81384093a04d9037080484004202cb050081b7c0e22070b064c4019e007a0011001d80d8c0dce01f701ae81ad40bde034b01ab819fc0f2206ad03c981e540d7606d303cb82754180206f305d18279c1a2206bf059e806fc00b20807037d82c240e5e0d0503c38019c0dc204f7009082edc0042) (ReplayFast.packedGroup 0 0x67837982e8c13ce0b09068881afc0e5e))))
def a8 : List (Nat × Nat) := [(29,0x2220fe07c83c41b20c0050821c0fc049), (30,0x11107f03e41e20d805c028410e07e), (51,0xe0411107f03e41e20d906102e01600a2050824812208a04381f80920420110048014006), (246,0x5540b004441fc0e806c03581920c20580288142092048822811008403f015409e04802200a404802000a0030014005), (256,0x3e41ee0f1076830816e0a2), (259,0x5201fc0c804b024411e08804381f80c205802b8124088008), (324,0x2300fe070828412207e02a8124052005), (401,0xfe058024411008703f01840a2049), (403,0x1fc0f106882440fc04e), (405,0x8003e41d00d806b82e016e078), (420,0x17004001c40d8068028013c06002f), (425,0x6e836c1a00cf065031811c04e), (429,0x14007f03e41e20e8066830012207e03800e0060020), (435,0x14806401600ae0500278124088008), (455,0x5201fc0d606401f80b00500278124088008)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6d304ea830040de60ba304f382c241952034501a881c040e5e0d0503788274c13a209dd04f0827940d92002904f4800340672030f03d381e84061a06cb007780934022e014f00ee80204010e025d0032833bc0d8606ed002c834bc1476014982b281b7a01df0753043882e5c00b20a5e8006c00440d6a035103c8819fc13c207930356827940df60795035d81b4c0f2e09d5060081bcc174609e7058481b24005209e902728201c06be06e7045180c8c1a2206bf01ae81b340ea60345038281c241a0a06f104e98274413ba031d01df81b2c001a011700b5834a417060871063880b4401ee00ef052f803d4163606ed017082efc16d2081703ea81634109e05d504ed80e1c0a16050f04ba815940dba0163037781b7c02a209d68006c1ad4077e06cb000880d440f22067f04f081e4c0d5a09e5037d81e540d7606d303cb82754180206f305d18279c161206c90014827a4005a035d036681d9c1a2206bf04518139401ce080701af81b9c06460753065480d140e02072f03788274c13a209dd00ee80204010e025d0036801940d8602e1002c829041476024d00b7815940dbe014901c680fbc101a000d00b382144109e0cf303764059e0dce080702be8125c19e20b1903764003600220807035a80efc0d960d11035f80d740d9a079703c981e540f2208a302728039c0ea6067f037d81ab40d7606d304ea830040de60ba304f382c240e5e07010043801b400ca06c3017080d7c06a20345065481b9c064606c90016807740102025d03b381bc413a609d104ee8278413ca002904f4801641482024d00b7828ec0aca06df00a480e3407de0809039281ef4063a09190382800ec1a0a078702f88179c0b6e057302b781bb419e60d2f03d880bd40fee001b01b78003408260b6905bc8276c04460b7e80a4c1b9c00220d0503c8819fc0df606ad03c981e540d7606d303cb82754180206f305d18279c161207e103ee81f540f7e008b02f3816dc0dda0cf30697802e609f60a868045c201c0afa0cf103768163415f90059807b800f6199e0b1a801dc0044100e0791033f81bec0d5a079303ca81aec0da6079704ea830040de60ba304f382c241a2206bf0397834140de209d304e88277413c209e500458044c007a0149059e806fc0dc201c7001d81ad4114603c701e680c7407a203bf027280d44068a06c9036681b2c0ece002903a9831c4021e09e9004381b0c01ee0b1b00368334200770791033f81bec0d5a079303ca81aec0da6079704ea830040de60ba304f382c24038e07050384800f4029201bf0370834440d7e0b3d00b3802e40226008b002c800440e5e0d050198803b40046001f004881b24076e03c5036581b340076075300408021c04c60261012e80d6c0dba02ff03738247c032200c1067982904021206ed03a581d1c0be2084f06508175205ff080703cb81e5405f605ed02e4815f412e608d1041f81fbc15a60ad680e3c00f4029201bf0370819fc0f2206ad03c981e540d7606d303cb82754180206f305d18279c1a2206bf059e802e40116005900088201c0df60b09039783414038e033100768019c008200910273807d403fa06e3037380d8c05f605ed036681d4c010202630165c097403db05c902be816940b360ad680e3c00440f22067f037d81ab40f260795035d81b4c0f2e09d5060081bcc174609e70584834440d7e072f068281ad4114603c7019280f34063a04e5069381d4c0d9901bf833f81e440d5a079303ca81aec0da6079704ea830040de60ba304f3834440d7e0b3d002c800440df60b090397834140f0e0121014480a8c0dce0a0100f281cfc00ce06b5045180f1c064a031d01a08349a00cf0331003340526007a00590008834440d7e0d0503c8819fc0df606ad03c981e540d7606d303cb82754180206f305d18279c161206d7046f812740a96014900df81b84054601c701a0813640d6a06e30585803b4008101c7836b812740f26079103cb81e5411be02450403819fc0df606ad035d81b4c13aa0c01037982e8c13ce0b090397834140f0e0cc5022182b2c083e01ed036f406fe0f22067f037d81ab40f260795035d81b4c0f2e09d5060081bcc174609e70584834141a2206bf002c800f4002206d7046f812740292054b00898201c0e5e0787027083314037e0a0100e380a8e0042002d017f81ad2038f0791033f81bec0d5a079303ca81aec0da6079704ea830040de60ba304f382c241a2206bf039781e1c1a0a0059001e800440dae08df024e805240a960807027083314022601bf0500829c40dbe0a7303718285c08420c57036e8059c017201c70198803b4165a0023004881b24076e06cb001c8013403c601df0373817b40b920aeb042e812f40a0a05070376807c60f0a0ab080e3c1e440cfe06fb035681e4c0f2a06bb036981e5c13aa0c01037982e8c13ce0b09068881afc0e5e0787068280164007a0011036b8237c093a014902a58201c09c20cc50089806fc14020a71036f8285c0f5206b505a080f1c07a2035f01a881b340d9206e703a9834a408b601c70571406fe0022079303c881e5c0f2a06d7046f8285c0f5204e1068881afc1a0a06ad035d81b4c13aa0c01037982e8c13ce067f058882c2c149606b505a081ebc078e035f057481b240dce0757022d405260dae054b00a481b8409c20cf880a4c1c240e0606d702a58341c025a06b50220807c400cf00ed0025400f600b2024500088201c0f22067f037d81ab40f260795035d81b4c0f2e09d5060081bcc174609e70584834440d7e072f068281e1c007a0067036b8237c09c204e9024e8152c09e204f3026c81b840dce06b5001082c2c009600e5007081b340d9205ef00a48280408560127022381b74083a07a503d8825a40dbe02f500d2811f2029306d702a580044093a079303c881e5c0f2a08df0403834140cfe06fb035681aec0da609d5060081bcc174609e7058481c440e16070f017a81b7405c60969036f8342c08f90067801e80044100e0791033f81bec0d5a079303ca81aec0da6079704ea8300400cd) (ReplayFast.packedGroup 2 0xb383ca81e44114604e500738201c06be06e7019181d4c0cfe06fb035681aec0da609d5060081bcc174609e7058481cbc1a0a01dd00408021c0166025d003280934029e016f067781b0c0dda0cf3069782144127e06de8006c34440d7e0011035a80d740d9a079703c981e540f2208a302728039c100e035f037380c8c0ea6067f037d81ab40d76))
def a9 : List (Nat × Nat) := [(6,0x3f81f20f106a82d014208703f0124030015), (29,0x4441fc0f9078828410e07e), (30,0xcc05a705f02c015e0a6051027811c04101f80dc05c022), (44,0x6602d382c015e0a6051027811c04101f80dc05c022), (51,0x11805c82840b00290100064028008), (69,0xa604001fc0f907883b01d00db06a82f012207e0380184092005), (89,0x2500fe07c83d01e20d606a83081700a8050826412409104381f809204101b80a4030008), (92,0x7a036c1b00d706a8334128054), (119,0x330169c2800fe06002c014c0a204f023808203701a80a4044020), (164,0x1fc0f107782bc0fc04e), (246,0x10007c83d01e20e806c035c1a00c205802880f0070), (248,0xa603300fa05c027813408800c), (337,0x3f81f20b903f015402a005), (357,0x4001f20f407883a01b00d706803081600a203c01a4092029), (383,0x1f20f407883a01c20d805a828412809104381e00e0034)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8cc8192c213c0bce079703ca8177c043e0841054540c7e0a0a050b0373806440db9021f82ef8081e10c204bc80f0c03bc0a9606d703c8819fc0df606ad03c981e540d7606d303cb82754180206f305d18279c1612000b000f81b24103e084f02f3800840dc205970011800440b7a04df045281b9c03c20191005381b741516050b04318177a03c30791033f81bec0d5a079303ca81aec0da6079704ea830040de60ba304f382c240016001f001181b24004206e102cb816f4114a04df0273813540a9606d702a7800a40e120701068881afc1a0a013f01278052c1a5e09bd036f81b2c0abe01e08099c03bc0a9606d702a38153c0f22067f037d81ab40f260795035d81b4c0f2e09d5060081bcc174609e705848002c003e06c9040f8213c0052002103708165c00460705038481c041a2206bf068281e040266016302de8135409ce04df045281b9c059a019d009f8093c02960171011d834bc137a0cf3033a807f6042206df03658118c08a601e181c982a2a02c7054b036b8151c0dc201e1036e8064c02c501e184278179c0f2e07950285819cc08c605df025e8211c10c20a8a80b1c1e040dae06e103cb81e1c083204b902828087c194206e70128807d4026b02cd011d404ce1a2206bf03ab81b5c0dc206c902cb800440f22067f037d81ab40f260795035d81b4c0f2e09d5060081bcc174609e7058481cbc0f0e07b1046b81b74083200ed02de8064c0972008100b58328201df0791033f81bec0d5a079303ca81aec0da6079704ea830040de60ba304f382c240016001f03648207c109e05e70014800840dc20597001181c140e12070100088201c1a2200ef036b8237c093a04e10521829cc08860651033b8108414960c5902e481fb415a60aea8077c213c0bce06e102cb8201c1a0a016300778129414f2058700c980674031206dd037381b7c0f62050b026f8304a01df084f02f38201c0d7e072f009981ec4092e050b009a829e40b0e095f03ab809740f020273009f80a5c029a0287004080b3401dd0133809981b7202c706e10273807d403c201fd02e481b9c0dc602fb0282814fc02a304c5025e404d6100e04970339829e20267078504278179c100e0133058f815f40946048b037381b7c19e60211055580944038a01710168834bc027e06cd026a8346a026705e7035f81cbc0eae025d0338804fc029a01710040833cc01df00ed064081b9a00530791033f81bec0d5a079303ca81aec0da6079704ea830040de60ba304f382c240016002103708007c0d920597038281c240e0200110403834440d7e072f03768179c109e081f055382d440baa06dd0373800a4032201f5009a803bc026602f302be404d6001606ed03c8819fc0df606ad03c981e540d7606d303cb82754180206f305d18279c1612001f0364800840dc205e7042782d440dce002900fa8207c154e06dd00c88165c0baa050f03e382444004607090380800441a2206bf03978152c0a9e054302a3804fc029a017105358020401da00e5045281b3406960a248099c002c0dda0791033f81bec0d5a079303ca81aec0da6079704ea830040de60ba304f382c24003e06c9001081b840bce084f05a881b9c005201f5040f82a9c0dba0191000e8278413ca059702ea81f1c13d209eb04e38272c0a1e0afd04888008c0e0a0709038080044100e0d11035f81cbc1a0a00ef02c282c7c0afa02ed024580bc40dbe013305358058c02a209d70377825d413b60207009a813540dc60a1f009880c76048202ad812780512040f00eb00dfc09841131018180a680202026b084103648207c1a0a079703c981e5417ae05bf062c81724078e06cb042d820fc06d2083503dd81f4c13be039f0055c02ac11dd013384208165c0f2e079103c981e5404a20171011d80904027e014501568287c026604d505e6817240fa605a50078c216c106900ef836e81afc0cfe0757012e81e0c1942016b00b880204162e013f00768302a00530791033f81bec0d5a079303ca81aec0da6079704ea830040de60ba304f382c2400160021037081bb4109e001f03648165c0bce081f02ea8143c16a206e7055381b740e0a070900088201c1a0a06d7046f812740a960a710521829cc0dbe0783068581b8c143e0ca100ef8003604a202408005c1e440cfe06fb035681e4c0f2a06bb036981e5c13aa0c01037982e8c13ce0b09038281c240e0200110403834440d7e0d0503788274c13a209dd04f0827940d6a08a301af80d7406a20345065481b9c0d9a0753000581b5c093a054b02788110c15420acb03d481eac0f4a0421037181b7c067202a301e380efc0dc206c903658315c005206dd04f48060401de024d008b805bc1a460ce903768179c0b1a0a7902e481e0c15d60ca1056f4002e0f22067f037d81ab40f260795035d81b4c0f2e09d5060081bcc174609e7058481ad41952001101a280d4406be000d037080a8c005a000b03768179c0165000b8682800440d6a035f01a880d140f22067f037d81ab40f260795035d81b4c0f2e09d5060081bcc174609e70584832a406ba06cd040381b9c11460323000681b840546002d00df80944049e024d04f082794005609e90364807941a2206bf03a981c140e120701001d81bc413a609d104ee833cc0ed602d1067882ef40f62085100858036c0d96030d05568328c19560d0103718242c028a0207013180974026a02f502be8294c003605b303618002c075e00f10111c0e44038f0bbf03df406fe0dc206e7066c802cc02cf02d10471402ce0d9206e703c881e4c0dda084f02c78207c0bba08a502ea82bf410220b5905334003600220807035a80d7c0dce079703c981e540f2208a30191834440d7e035d036681d4c068a0351033f81bec0d5a06bb036982754180206f305d18279c16120705038481c041a0a04e50073800340b2e0a7d056080f1c061e06cb00598045c029a016b060e81bb40bce084f040f82a9c0bba05d5057e81b74194207bf02e881e0c0b9a0a8b0677402ce1a2206bf000881ad406ba06cd03cb81e4c0165) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x8a503738218c151600a7009f805c419e2013302c04058e0f22067f037d81ab40f260795035d81b4c0f2e09d5060081bcc174609e7058481c040e12000b001081b84005200ef02a58153c063e0547000f81b24103e084f02f38165c0046070500088201c1a0a07870192812e4083207b1024b8058c0b01031f836b814140a16031f0373833cc03ea) (ReplayFast.packedGroup 1 0x14f002103708007c0d920597001181c240e02001104038179c109e081f00778152c0a9e06d7018f8177c02c605bd02738137c03c2))))
def a10 : List (Nat × Nat) := [(5,0x7f03e41e20a104381f8030015), (6,0xa683800c205e02e01600a0020), (20,0x7f03e41e20a104381f80f8015), (83,0xfe07e83e41e20c2051028410e07e03e806402a005), (85,0x3ec16c0b30510248076037), (89,0x2000fe07c83c41c00d405c027813809404381f80f8034), (120,0x3ec1ee0ea07303901840a2), (154,0x16007001f40e206102e01600a0020), (168,0xf707a037c1b80d806b8354128054), (179,0x16007001f40c20550280124082020), (192,0xa482a00d003801800a4048008), (223,0x6402a00f2058028012408803801800a4048008), (227,0x1980b4e0ba051027813809204500e804401e), (254,0x3f81f20f107603a41b80d0066830816a0b305102300fc07d030817409c036), (259,0x7d83d01e60dc06c0354128054), (271,0x4001fa0f407983b01b80d806a82f0128054), (273,0x6602d382dc16a0b3051027813809204500e804401e), (342,0xb083200b00500248118088008), (398,0x7003200c205e02e01600a00490230110040008)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc01037982e8c13ce0b09038081d4c0e5e0d0501cb800a4183a011700408153c02de002103708098c19e2016304288160c03ea0087012680b440ed602ff012c8007c0d92059700118248c153206df04ab81b0c00ca0354809ec0b44027a0acd04be40bfe072e0133001481e440cfe06fb035681e4c0f2a06bb036981e5c13aa0c01037982e8c13ce0b090005800840dc2001f03648165c004607010008834440d7e072f068280d8c0d9a0753007283074022e016f00408153c04c603ad01d980bfa04c7080703cb81e440f260795013140e5e0266002903c8819fc0df606ad03c981e540d7606d303cb82754180206f305d18279c1612000b001081b840e0a0709038080044100e0d11035f81cbc1a0a06e701b180bec0d9a0753007281dac072e0507028181b740f0a03af016780ecc020e06d700b78237c0a96015d06088343a075f0791033f81bec0d5a079303ca81aec0da6079704ea830040de60ba304f382c2400160023000f81b24004206e102cb800440dce034d01cb8242407a20029028181b740f0a050701b181b340ed60d11035f803940ea605ed009981c140e120701039783414075e06df0558805ac02de008105d08153c05fd03af836581afc0d9a075303c8819fc0df606ad03c981e540d7606d303cb82754180206f305d18279c1612070503808201c0e5e02e301d78043c022e0a05004381cd400ca006d053081b0a07a303b7013e40ebe0d960a5900798297c0737056505bd82c9a072f0029000881b9c06c606cd03b5834440d7e000b007281d4c0bda02fb009981e440cfe06fb035681e4c0f2a06bb036981e5c13aa0c01037982e8c13ce0b09001081b84003e06c902cb8008c0e120701040381cbc1a0a0787025c812f40a7e039b01d680ebc076602ff02a78151c01020419008b82144021e058101e881714076e06cb052f822ec0aca04ad01cb40f4610ba04c500fe80e5a0767076b03a980974059e0c2c81d7c20940bda079703c98152c05fe05c9033682174098a04b081d6c1d4c17420261008b82c5a0737001103cb81e440f260795036b8237c0a960a71053980e5e0dbe046703714096602660791033f81bec0d5a079303ca81aec0da6079704ea830040de60ba304f382c240016002103708007c0d9205970011800440f8a0815012c81b9c05f6034d02f6824240f7e04bd01b4c20940a7d0259868881afc00160791033f81bec0d5a079303ca81aec0da6079704ea830040de60ba304f382c24003e06c9040c81b3401ca07530014800840dc2070100088201c0e5e0d05060e8045c02de008102a78096404c706d7046f833a204b30d0503c8819fc0df606ad03c981e540d7606d303cb82754180206f305d18279c1612000b000f81b2410320d11035f81b3401ca075300148307402de0133001081b840b2e002300b180964097204070131409660f22067f037d81ab40f260795035d81b4c0f2e09d5060081bcc174609e70584800a41a0a000b000f81b2410320d11035f81b3401ca0753060e805bc02c600110011800840dc20597009981c040e5e011700408153c04ba0261017f807d4049a02d1010a8106c153204bb012c81b7a04c70791033f81bec0d5a079303ca81aec0da6079704ea830040de60ba304f382c2400520d0500058007c0d920819068881afc0d9a00e503a98307402de016300088201c0fe6070103978045c0102054f0678809740b060023001081b840b2e0133013080bfc03ea014f012680b440fe20709025e809640dbe0187018f82a6415f6014502558084402e6096d0231409660f22067f037d81ab40f260795035d81b4c0f2e09d5060081bcc174609e705848002c004206e1000f81b240b2e0d11035f820640d9a00e5038081d4c0e5e0d05001483074022e008102a78096402de0163013180044100e07f30678809740b0602d103a58008c127e01fd0361830cc10ca0341836580edc1149026383f581fcc0826054080b1c1b7403220cf28099c00a40f22067f037d81ab40f260795035d81b4c0f2e09d5060081bcc174609e705848002c004206e1000f81b240e12070100088201c1a2206bf03978341409c20333026a8139c09be06d7037380c7c0dbe048b009981fcc103207c5036680da40ea600e503e481f34183a0115008b826f40102008703658098c04ba037f01db815f4029705b301d5404ce00220d0503c8819fc0df606ad03c981e540d7606d303cb82754180206f305d18279c161207010384800a40016002103708138409aa04e7026f80c7c0dbe048b037381b5c003e002303828201c1a2206bf00b180d0402960133046d8153c042a02cd00ce804fc06df024f011d40d061a0a0791033f81bec0d5a079303ca81aec0da6079704ea830040de60ba304f382c240e02070900148002c004206e102708135409ce04df018f81b7c003e06c902cb8008c1a2206bf0397815940d86034101aac1b2c076e0325045240d060d7e074f04de8037400ca033980468021a064b03b701c980e740fa601fc818fc1b9c0dc606d700c3804c4055a0d2e80fec1e5c0f2a01e182af8265202670d05068881afc0f22067f037d81ab40f260795035d81b4c0f2e09d5060081bcc174609e7058481c040e12070500058008c003e00210370800a402c604df03738139c09c2001100998052a02c704df0373813840dae06c902cb81d340fde085101cf80e740dba039b0108806440d96015d00b4826f2029706d7040381afc0e5e014b02f781b340ea600e5060e8045c02de008106788097411b5014b836b8201c0b0e0585012e803ba02670791033f81bec0d5a079303ca81aec0da6079704ea830040de60ba304f382c240016002103708137c0dce04e1036b8139c09aa0029000f81b240b2e0023038481c0400220807068881afc1a0a05b902a7816f4114a08d701ce81fbc01de0581016680674027e024f00a5805c41a5e023b04de807f419e500ef836b82bcc119a0cf08053c00a40f22067f037d81ab40f260795035d81b4c0f2e09d5060081bcc174609e705848029c0015) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1378428818c40c6a0807032081e5c0f22079303ca80c8c033e0187009b808d40f3a079b03cc8228c0bfe061f036f8185c0c5a06090301817f40c0a095702b38115403fa060d0361818cc0c360ac70430812bc095a085d0032818f40c460627031c82a4206ab00110403834440d7e000b007281e440cfe06fb035681e4c0f2a06bb036981e5c13aa) (ReplayFast.packedGroup 1 0x23584ea830040de60ba304f382c240016002103708007c0d920597001180044100e0d11035f824fc03fa06c30432801940681))))
def a11 : List (Nat × Nat) := [(83,0x7f03f41f20f1050821c0fc015), (119,0xfe078834419009103f01f40d006102c0110010005), (153,0x7f03e41e20d9050821c0fc015), (155,0x10007f03f01f40f007703b01d40e807303901c40e006e03681a80d006503100fe07883bc1d00e406a834c19a0cb05a824410e07e03801a40c205d0288124052027), (158,0x16007883801aa0cd06482300fa0690308124082019), (165,0x10107c836417c0b805b829812c036), (177,0xa603f819807e03e8184092005), (240,0x3c81e20ef072033c1840a2), (254,0x1e40f1077839019e087), (282,0x7f03e41e20ef07603a01c80d306783081440a1049022810e07e038010804e02200a8048014006), (300,0x7f03e41e20bd050821c0fc015), (305,0xa603f81f20f1074035412208703f01f40c2048), (383,0x7f03e41e20e1050821c0fc015), (399,0x3f81c00d606401f80fa0580278110040008), (402,0x7c83d01e20ef06782f016e0b5059825010e034), (412,0x8c82a00700300148098048008), (426,0x3f81f20f1060028410e07e0380170082015), (436,0x8003841b80db06c034c1a0060), (439,0xa4838010006102e01600a0020), (459,0x7f03e41e20a104381f80c0015), (461,0x100078838419e0be05782380e002e), (470,0x55406002a011407d03c8124082029012008003200a), (473,0x30015007d03881240820380148090040008), (488,0x3e41e80bb05b82d4128034)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x795046f819fc0df606ad035d81b4c13aa0c01037982e8c13ce0b090090804bc023a06e1036e813840f62044d03d280bd20077054b0008812740f26079103cb81e5411be00a7068881afc0eae003b0403834140cfe06fb035681aec0da609d5060081bcc174609e705848342c056200970383804ac0dba07b104bf810340dc2045f022081194088e07c702968208c0f4a041d037380bd40dbe020f000d8192c0a2a000f022e8179c0d86056102c34025e0562001103c981e440f2e0795046f8152c100e0d0b024e8002c0cfe06fb035681aec0da609d5060081bcc174609e70584834440d7e072f068281e1c064a097f004b833141596044304fa81b7c083e06e3013d80d8c06be0132813dc1b8c0f0e0791033f81bec0d5a079303ca81aec0da6079704ea830040de60ba304f382c241a2206bf03978002c13e606e10008834140dce01d7050f80d0410fa035d01744025e0022079303c881e5c0f2a08df0192825fc0dc207b101588152c100e0d0b024e834440d7e07570005834140cfe06fb035681aec0da609d5060081bcc174609e70584813a409e204f3026c81ad40682073b038580bd405c202e3017281b0c0dbe026d013d8091c0496006700258025c135a00e5007081b2c0d9a06c901f1817bc1195027b83738287c0dc606b5035f81d5c08fa087d0364809ec01c2092d01aac023400810341835a81b9c0dc2000b000881e440cfe06fb035681e4c0f2a06bb036981e5c13aa0c01037982e8c13ce0b09068881afc0e5e0d0503c3827cc13ea009f00338012c0dda00e500708179c0d9a035701a580c1c016503258158800440f26079103cb81e5411be054b04038342c093a000b033f81bec0d5a06bb036982754180206f305d18279c16120d11035f81cbc0f0e06dd038781e0c140609f304fa827e402e206ed02f380c9409c204e9066d81b82064b02b102a580044093a079303c881e5c0f2a08df0005834440d7e0d0505658110c0dbe07a9020f81b8c05fe06b50020803940d9a0363068c40bfe0dc60757068280d7c06ba06e7053281b3408b60a1f037080b5c0d920a6900ef829f20563054b0008812740f26079103cb81e5411be00a70403834440d7e0d05033f81bec0d5a06bb036982754180206f305d18279c16120703037f82c44161606b501af80d7406a20345027882cfc154206e7036682b2c08860a4b054f81b8c05ae06df021081fc40dba0225056281bb40bce058701588103c0b1a0a1b057e833da056306ed036e81b9c0f2e07870370828cc04120a188053c002c00220807068881afc0f22067f037d81ab40f260795035d81b4c0f2e09d5060081bcc174609e7058481d340fea057504288213c0af20577036e81bb4005208df00538342c02560171058882c2c149604f1035a404ae024e012b03708087609c2044080b8c1e4c0f22079703ca8237c0cfe06fb035681aec0da609d5060081bcc174609e7058481b740e1e072f068281e1c140609f505f680954042206e10373829cc06c6035f0371804ce0d9a06b50077c0394008100a786888002c0aea0577042881b7400520791033f81bec0d5a079303ca81aec0da6079704ea830040de60ba304f382c240e1e084f037681afc0eae072f03c382cf404ba0193033780474186a09f705018199404aa0163037081b9c1426021d0364400a60f22067f037d81ab40f260795035d81b4c0f2e09d5060081bcc174609e7058481c3c0d7e0757039781e1c0dae0b3d012e8064c023a0c3504fb827fc17c6013f048581b2c056206e301e0813740655000b868881afc0f22067f037d81ab40f260795035d81b4c0f2e09d5060081bcc174609e7058481c040e12000b001480e5c014e0133036b803bc03ea025d00ce82144027e017100b1404ce014e013303c8819fc0df606ad03c981e540d7606d303cb82754180206f305d18279c1612000b001081b84003e06c902cb8008c00220807046f812740a9602ff02f780f1411ae05bf03378193c149502ff82a5800440f26079103cb81e5411be002901cb8029c059a0d11035f81d5c0cfe06fb035681aec0da609d5060081bcc174609e705848002c004206e103808201c0e5e0d050366803940ed6010701d9805bc19d100ef801480e5c014e02cd068881afc0eae02ff009981e440cfe06fb035681e4c0f2a06bb036981e5c13aa0c01037982e8c13ce0b090005800840dc2001f03648165c004607090380800440e5e0d05036b807d404ba019d0077804fc049e014d00b8808ec01020be300b180854042200e5036581ec4097a0463036680f441056025981ab804de069607be8053c0bfc072e02590099800a40f22067f037d81ab40f260795035d81b4c0f2e09d5060081bcc174609e705848002c004206e1000f81b240b2e0023038481c0400220807068881afc1a0a00a7036680d5c069605ef01e282294073a040303f781f4c10160b1f03df81b5c03ea013702a7803bc0b0202350432812ac03fa031f036f408d60f2e0787025d812f409f604188053c0e5c04b20133001481e440cfe06fb035681e4c0f2a06bb036981e5c13aa0c01037982e8c13ce0b090005800840dc2001f03648165c00460709038080044100e0d11035f81cbc1a0a0753007281dac05a200a702f780f1407ea08a501ce81fbc0fb60b1f036b807d4026e054f0077802040b02011700a680444027e032300c381e740dbe0b130192830c2026f0b1f036b8201c0afa05bf0130803ba014f0397001480b440c860d11035f8002c01ca061103a980bfc0c5e013303148029c0c7e0791033f81bec0d5a079303ca81aec0da6079704ea830040de60ba304f382c24004206e1000f81b240b2e063703128183c004606010384818540e0205fb00088201c0e5e060b06828181c0c260c1d01268045c029e016f00408021c0a9e026300fa833c4075a01630310818ec0f62085102c1804f40c320355010a808440c5604bd0231826dc0c3a08430415804dc028a0afb011a81b7c02e6045c811ac1e440cfe06fb035681e4c0f2a06bb036981e5c0469) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5a9013dc0eec0b81013383378152c0cca05c102d481b2c01ba00db035a82d040d99012f8370800ec031200110403812740a960649004b819bc1a2206bf012e819fc0f2206ad03c981e540d7606d303cb82754180206f305d18279c167a0757000581bec1612072f068281e1c13ee09f3061a809ec17c60cd9033280cac0d95009783c981e440f2e) (ReplayFast.packedGroup 0 0x2e9836581b340563))))
def a12 : List (Nat × Nat) := [(5,0x3f81f20f1050821c0fc015), (20,0x4001fc0f9074032015008703f01c409a014), (29,0xfe07c83c41920a104381f80e2048), (75,0x7f03e41d00d006482c012208703f012408a010), (83,0x7f03e41e20ed050821c0fc071), (119,0x11804c015c0820290100064028008), (149,0x3f81f20e8068032411007e026812008a005), (151,0xfe07c83c41c00d806a032414208703f01c409e00c), (153,0x4001fc0f907883601ae0c904b024411007e0388124072029), (155,0x6d03041740a104e024812208a), (184,0x1fc0e806803301920a1048821c0fc07d03881b00a004802200a4028008), (270,0x7c83a01aa0d00648310110048), (282,0x3d01c80db06c03541a40c804a021c0a8044), (300,0x3681820ba050824812208a), (317,0x8003e41ec0e806c030416e078), (344,0x8003e41d00d806b830416e078), (372,0x2000fe07c83a01b00d703f01e0080036), (383,0xb005001fc0f906c035814209904b024411007e038813c09a029), (416,0x3f81f20f1070035014209804381f80e20580280110018008), (426,0x9482600ae0380100064028008)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x263840381b5c04c60cec8143c029c00160011068281e5c0f22079303ca8012c008201f5037181b5c083e08df024e8152c142d012f80538002c00220791033f81bec0d5a079303ca81aec0da6079704ea830040de60ba304f382c241a2206bf03978341406c6035f009780a1c0d9a06b5059e8153c0ea600e500fa805560102010f80468012a014f003b000580044100e0791033f81bec0d5a079303ca81aec0da6079704ea830040de60ba304f382c241a2206bf0397834140f0e06e701b180bec069a035901af817b40d9a06b503a982c2c01ca00a7026f804bc050e054f004080234022e0041002a81b8c021e0c35008e804940dba07b104288310a021f06cd037381e440cfe06fb035681e4c0f2a06bb036981e5c13aa0c01037982e8c13ce0b0904f0827940e220745038681c3c021e09e9036e81ca413de08510281827240b020463029f827341086051b028b8273c0dbe045d04ed8055416fd028780978029c09be0d11035f8004406c606cd01af81ad401ca0791033f81ab40f260795035d81b4c0f2e09d5060081bcc174609e7058581d4c0bda02fb001d8002c100e06fb058481cbc1a0a07870436829e40dba06ed0387804740ed603ad04fb827ec13f20bf700878021c012200c10625404be014e04df068881afc00220363036680d7c0d6a00e503c8819fc0d5a079303ca81aec0da6079704ea830040de60ba304f382c2c05f6000b040381bec1612072f068281e1c0dae08df02a5829cc198a04410371830a4065900a783c8819fc1a2206bf035681e4c0f2a06bb036981e5c13aa0c01037982e8c13ce001101af81ad4161605ed017d800ec00160807037d82c240f0e06e1005381b5c11be054b0274825a415c206dc8053c1afc06c606cd01af81ad401ca075302f68201c0e5e012101448023413ea008103878153c10da06dc801dc00440f22067f037d81ab40f260795035d81b4c0f2e09d5060081bcc174609e70584834440d7e072f03ab800ec0dae0b3d012e804bc014e06e701b180d7c09be06cd035a81b8401ca01f78144805fe011a00808053c04bc1a2206bf001d81b5c04ba067f03c881ab40f260795035d81b4c0f2e09d5060081bcc174609e7059e8029c0eae000b00088201c0df60b090397834140f0e053500fb80674050e04e500bf81354098606b503718039401c200dd007681b340d9206cb01ab80d2c0bde08190201831d407ae03dd017481efc0d860083003480ebc048e024f0029804fc02820315008e80494192206dd017780bcc07ab04fb022f40ebe047a023b050f813fc0dbe0c230245808440dba07b101cbc114408c50287801d81b5c033a012f00fb814d41a2206bf012e819fc0f2206ad03c981e540d7606d303cb82754180206f305d18279c167a00a703ab8002c002206fb058481cbc1a0a0787037080484072d012f868881afc007606d7012e819fc0f2206ad03c981e540d7606d303cb82754180206f305d18279c167a00a703ab8002c002206fb058481cbc1a0a0787009781b9c033a028703708048403ca0397809f8093c029a014f066c82f8c010206cb01e080d0406ba035701a581ad4060e009f0070802ca068306e700f2806740eae06cd022d80b5c0d9208e3011d81bb4041e086e8143c04bc0dce067f03c881ab40f260795035d81b4c0f2e09d5060081bcc174609e7068881afc007606d7059e8029c00160011037d82c240f0e017f014381b3401ca06b504518039a050f078703c8819fc0df606ad03c981e540d7606d303cb82754180206f305d18279c16120d1100088002c014e003b036b81afc167a012f0373805fc033a025d03ab8201c1a0a035d01ab80d2c0bde03cf064281ad401ca00e1006e807d401d606c903658165c10320bc5062c8100c18ea059d02d4815c40af603d701ee80e9c151607bf036180e8c0fda0341011e80a74049e0287009f809b4023a0125036f81b7408b2046481a0c1b8c143e0229036f80b8c064b0459023940ba603ea0249004680534047a005300d5c072c0281017f835f809740eae072f068280204011a017f01ae831cc0d69017f808b81d5c0e5e06cd022d80b5c183a06c9008381bb4103e074502f382a9c024609f68097c34440d7e003b036b809740cfe0791035681e4c0f2a06bb036981e5c13aa0c01037982e8c13ce0b3d005381d5c00160011037d82c240e5e0d0501b180bec069a035901af817b40d9a06b50072802040766008d005e81bb40512004b0370807d40122050502ea824bc0a7e0097840b821ea007700a7068881afc0eae000b00088201c0f22067f037d81ab40f260795035d81b4c0f2e09d5060081bcc174609e7058481cbc1a0a0787024e8152c00760b3d012e819240cde0097009781b740e1e01930501827c413ea09f9061a8199402fe02e9037380d8c051201ab037040ba60dba0193065a8058c0dc206ed00c4c179c188d017f801d804bc0dba019303c8819fc0df606ad03c981e540d7606d303cb82754180206f305d18279c1612070f00088201c093a054b03248025c1a2206bf059e8138409d204f1027980d02025f00110403812740a96003b03248025c1a2206bf012e819fc0f2206ad03c981e540d7606d303cb82754180206f305d18279c167a08df03d880bd405c202e3017281b0c0dbe026d00c4804bc09d204f3026c8051c0dcd012f8008812740f26079103cb81e5411be003b03248201c0f6202f503d2834440d7e025d033f81ab40d7606d304ea830040de60ba304f382cf40a960757037d82c240e5e044d020381b84025e036301af80a240d9a06b50046804ce01ca00808097c1b8400760011017181b7c031202e10361809b405ca07a10403812740a960649004b834440d7e025d033f81e440d5a079303ca81aec0da6079704ea830040de60ba304f382cf411be0757037d82c240e5e0d05037380794025e0749039d8051c026605f1066c805f6053a028680a3c1b7c0dc60a1f0098805f402fe01468099c1b0c0cde06bf012e8152c0eae0133004080a340146028704d680b5c05d1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3af836180b84100e079103c981b740f62049704288117c05ea04fb03ce80eb60f7e032d83ea80f64071902ef80b480234014e003b0005800440f22067f037d81ab40f260795035d81b4c0f2e09d5060081bcc174609e70584834440d7e072f068281e1c0102054f013180ba4092e0ce08174c05a4022a0807053c81bb402c6085101ad817bc0af9) (ReplayFast.packedGroup 1 0x177c1cbc0f0e0169017781cfc0ea6074f03aa827d40d9a0c2901ab80d2c075e011d036b8152c04c5))))
def a13 : List (Nat × Nat) := [(29,0x3f81f20f1050821c0fc071), (75,0x7e83ec1be0bd04f027012408a), (83,0x3f81f20f1050821c0fc060), (135,0x9482600b00380100064028008), (151,0x3f81f20f1070828410e07e), (153,0x12805401a00820300148090032008), (163,0xfe06b03380fc06e03401840b0050024811001c008), (170,0x5402600d005801c00c00520240100064028008), (190,0xb082000e206e03601a00a0030), (191,0x8c82a00d003801800a4048008), (196,0x7e83e41e20e806c0354170078), (213,0x2900c8034017c0b0057028012402e008), (251,0x3f81c20a805082440fc06802a81240700300148090010005), (305,0xa603f81f20f1074035412208703f01c00c2048), (323,0x8c03f81f20f106a828413008703f00e0032008), (372,0x4641fc0f907883a01a009103f01c00c204901c00c0040005), (375,0x8c83f81f20f106a828412208703f01c00c20380148050010005), (402,0x7703ac1bc0db068033c11c04e), (406,0x3041760b0057829811c02e), (416,0x2c014008003f81f20ec07003000fc07102a8124052020), (459,0x7603701b60d0067833411804c), (470,0x3681820b0057829813c09c049023811402e), (490,0x76036c1aa0d0066831011804c)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x70b035a801d4114602f5017080b940d8601f385988026203bb06dd00c880772028f0791035681e4c0f2a06bb036981e5c13aa0c01037982e8c13ce0d11035f8004400760119004581b840cfe06fb0584804ec024200a700058201c0e5e0787046f8127406460a7903768051c0dba01dd83c282fb2028f00110403800ec093a0a7903768029c0276079303c881e5c0f2a08df019181ab40d7606d304ea830040de60ba304f3834440d7e0119004581b840cfe06fb05848048403ca012f000581cbc1a0a078703d88214412d2058302f7833640d9a024b0126827cc0ea60c1d039d81c2c01d200db017a81b2c0f9607a103d180b8405c602e500d981b0c166205a9004c801d4028d013b83c881ab40f260795035d81b4c0f2e09d5060081bcc174609e7068881afc0022003b008c8022c0dc2012f00538201c0cfe06fb058481b5c093a054b053c81bb40416013b00968049c0dba07b104288117c0333046500c5c1f1c15cd013b83c881ab40f260795035d81b4c0f2e09d5060081bcc174609e7068881afc0022003b008c8022c0dc200a7040381b5c093a054b053c81bb4041608df0005819fc0df60b09039781e1c027606cd02f7825a4163e06dd03a68213415b60bed00cc8340a027700a703c881ab40f260795035d81b4c0f2e09d5060081bcc174609e7068881afc0022003b008c8022c0dc2013b035a807a4100e06d7024e8152c14f206ed01058237c025e000b033f81bec1612072f068281e1c0ea602d100728012c048e011504fa82a64183a070b036f817bc05c60d02809dc1e440d5a079303ca81aec0da6079704ea830040de60ba304f3834440d7e0011001d80464011606e100538201c0dae049d02a5829e40dda020b046f804bc0016067f037d82c240e5e0d0503c380d7409e20aa1068381b3415960cc50371827cc05a20ad1036f404660cfe0b11058582cf417ea06b48045c04bc014e003b000580044100e0791033f81bec0d5a079303ca81aec0da6079704ea830040de60ba304f382c241a2206bf0397834140f0e008b035a8228c06ba04e503668098c0ea600e70191804640ab605f102f381bb4183a076b008b805bc01020cf100b181ec410a20583009d827e40e1602f503d080b8414fa06c3061981b2419ea03bf0365404ee0d9a0c29008e804ec08be012582868248a02330d0503c8819fc0df606ad03c981e540d7606d303cb82754180206f305d18279c16120d11035f81cbc001600a700088022c0d6a035d036681d4c114604e500738062c04c6034501a8800ec100e078700f981bb4109e0b1f008c80f1c077e06c903658077410e20b97052f803dc05c2026101c680dec010e0287036e81ec4092e035b028580bd40a9e045f03858049418690287838782ee204c3079103c981f740faa088a80eec07cc0dda084f03cb81e4c0f2a001103c88022c0d6a08a302728098c06ba06cd001d8002c100e067f037d81ab40d7606d304ea830040de60ba304f382c241a2206bf039781e1c022e01dd02be8125c0dba070f0100c047413f101f3868881afc0f2e079303ca800440f22008b035a8228c09ca035d03668039c0ea602630053800ec100e0d05033f81bec0d5a06bb036982754180206f305d18279c16120c1d008b805bc03ba0cf104358058a031706cd02cb8163419c606ed008d830720233001104038029c0f2e079303ca81e44011606b504518139404c60323068881afc06ba06cd007381d4c025e067f037d81ab40d7606d304ea830040de60ba304f382c240e5e0d05008c807cc14460261004080924022e023b060e8041c0dda074b0427821e20233001104038029c0f2e079303ca81e44011606b504518139404c60323068881afc06ba06cd007381d4c068a035100978002c0cfe06fb035681aec0da609d5060081bcc174609e7058481cbc1a0a05bf02e28150c0a8e01dd005e8045c029a0c1d03768213c023206c903b3821c4016e020101438062c1852011d036e8104e0f6203af824b8309a050f079703ca81b2c14be00f3007b802fc1179020183cb81e440f26079504198216c125e0aa3058c82222023306ed035a8139405fa0a7d0556833fc061e0c5a8045c34440d7e011900728038401da00eb036681b240bde059701ec81b5c1a2206bf008c803b401d600e50366817bc01c206c902cb80f640f22067f037d81ab40f260795035d81b4c0f2e09d5060081bcc174609e7058480044007600dd03658201c1032040301ee80d5c069603d703df80ebc0e1e00a7000581cbc0f0e01f501438064413fe0a03009f8153c0b8e0201004540fbe0b3a0ad681ecc152c181503af840381b740f6204970428813ec0b020b15023182cc4063f08430177c11440ad102878614804740dba07b1024b804f610a203d4808cc04bc014e00110403834440d7e0d0503c8819fc0df606ad03c981e540d7606d303cb82754180206f305d18279c161202ef01438228c06ba0333036681d4c04c601f50191804641852011d036e81ec4092e0851022f8142c0a1a06ed03b580b441245011980088201c014e079703c981e540f2202ef01438228c066602630191807d41a2206bf01ae81b340ea60331019080d14025e003b033f81bec0d5a06bb036982754180206f305d18279c1612072f068280ebc0e22073b038581c3c0dba0497017a81e8c05c202e3017281b7c0232054b02a782262023306c3024b807d40d7e06cd03a98201c06b60a7901268045c023206ed004082ad4027a031f0365816a4036503af868881afc0d9a07530053800ec00160011040381e440cfe06fb035681e4c0f2a06bb036981e5c13aa0c01037982e8c13ce0b090397834140f0e09ff04fc830d4183a054f067781bb204c700a7001d8002c0022080703c8819fc0df606ad03c981e540d7606d303cb82754180206f305d18279c16120d11035f81cbc0f0e06d704bf812740a9606dd0131804ac198a0a028177c029c0076000b000881e440cfe06fb035681e4c0f2a06bb036981e5c13aa0c01037982e8c13ce0b09068880bbc0d7d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x72f068281e1c14f206ed00ee81ec410a2057d02c1817bc0d9a0753003a80c8c114606b5007280ba4176d0075868881afc0bde06cd03a981e440d5a079303ca81aec0da6079704ea830040de60ba304f38004400760119004581b840cfe06fb0584804ec024200a700f2804bc001608070397834140f0e0cd905de8092c049e09f30072804fc0e76) (ReplayFast.packedGroup 0 0x3ac1afc0022003b008c8022c0dc2067f037d82c240276012100538002c100e))))
def a14 : List (Nat × Nat) := [(58,0x2aa03f81f20f107403401900c20540288142092045021c0fc05c), (69,0x7f03e41e20d5050821c0fc008), (140,0x55407f028412208a03f01c0052009), (146,0x1c00dd06a833418008003081600a004101e00e0060020), (157,0x3f81f20f1050821c0fc048), (158,0x78836c1aa0d0066831011804c), (163,0xfe07c83c41d00c9050821c0fc05c), (197,0x3f01c00dd06a032c14205c), (204,0x7e03b01c00dd06a034019a0c405082300b804c), (249,0x25c0f107782b80fc03001780a804c00e), (256,0x141042013409202400a0030010005), (304,0x2000fd07a03b015e0ab04f027010e07c), (323,0x94821009a0490120050010005), (375,0xfe07783a81cc0db066832c15c06e), (399,0x7f03bc1cc0db066832c15c06e), (471,0xfd07883b01aa0cd062024411804c), (492,0x8003e41e80f106a8324170078), (503,0x7c83dc1e20ed073030816e0a2), (521,0x7e83c41d80d5066831012204c)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1e900eb81ad40dc6035d01a280c3c083e06cd00ee80b5c0d9203c7012580a3402d6027f065a81d24092209f70191c04b40891024b868881afc001606eb03ab800440f22067f037d81ab40f260795035d81b4c0f2e09d5060081bcc174609e7058481cbc17c60083036580dfc0b520a5300d94025604960d11035f8002c0dd6025f0370800440f22067f037d81ab40f260795035d81b4c0f2e09d5060081bcc174609e7058481cbc0f0e02e90376802540e9a0857036e8049c17d902e9835f81bac0eae0d05058180b34051a029d0040808ec06c6035f00e1c32740d990095812581b84007606d702a2815241a2206bf000581bac04be0757000881e440cfe06fb035681e4c0f2a06bb036981e5c13aa0c01037982e8c13ce0b09039783414038607c7029980ba40d9a02d7011d80a740492024d013f82bfc17c6008303a381b2c0216037f0655802540d8602e100a140ba60dda0d11035f8002c0dd607570008834140f2e078703c881e4c0f2a035d01a58206c0bd606b5018380ad40d9203c502c7833fc144a03a0815ac24b401c2010e80e1c1bb4049606e1001d81b5c0a8a0549068881afc001606eb012f800441a0a0791033f81bec0d5a079303ca81aec0da6079704ea830040de60ba304f382c24038602b501ab80d2c103605eb061180b46170a08c50513822da056b06ed035f81bac0eae072f03668077405ae06c9040f82f040476029d0128809fc196a07830131c1ec40922046280e1c1bb40dc2003b036b815140a920d11035f8002c0dd6025f000881e440cfe06fb035681e4c0f2a06bb036981e5c13aa0c01037982e8c13ce0b090397834140f0e01c28125c1b84007606d702a2815241a2206bf000581bac04be001103c8819fc0df606ad03c981e540d7606d303cb82754180206f305d18279c1612072f068281e1c04160209010781bb40dba085703d88124408c601c380e1807740d92081f02c78175c03220a270423816ec147e05cd0431822940f8203070116c0d140f7d01dd836681afc0eae00df044a8116a0323079703ca806440ba901c3837681e5c0f2a081b02f58308c032305d904238231200eb0d11035f8002c0dd6075703c8819fc0df606ad03c981e540d7606d303cb82754180206f305d18279c1612072f03c380a5c029a09ff03a4809fc05b202d700ac400ee1a2206bf000581bac04be0757000881e440cfe06fb035681e4c0f2a06bb036981e5c13aa0c01037982e8c13ce0b090397834140f0e019d00f280484007607b1003a8029c0dda08570033804ec0a220165009f80a5c13fe018783a4809fa02cb0437021d8117a0277012100f281bac033a072f0682804640e9209f504f980a240475011980f281bac033a075706828046411a9006783c381e440cfe06fb035681e4c0f2a06bb036981e5c13aa0c01037982e8c13ce0b09068881afc0e5e000b0375800ec002200a703768215c03ca0d05016c80b5c0d9a035d01ab80d2c1006081b035a80564011a0bb700338038402750159800881b3406ba06b503768206c1006034b01ab834440d7e000b037581d5c0f22067f037d81ab40f260795035d81b4c0f2e09d5060081bcc174609e7058481cbc0102092d01e7804ee0d92012f85e78100a023306eb00ce81d5c06c60289036680a2c016702d7013f4029e0dd6019d03ab83414160608fd014580a220117079703ca82314106a05cd02ee401d60dd6003b009080794033a070f03c18082403220a0304f8827cc05060165021d810b40cd2024103358056402ea0667023c81b7a0077012100ce81b740f06020905f64002e00220791033f81bec0d5a079303ca81aec0da6079704ea830040de60ba304f382c241a2206bf039781e1c0016003b005380464011606e1009d801d40a96054f00c881b740f0e0791033f81bec0d5a079303ca81aec0da6079704ea830040de60ba304f382c241a2206bf03978002c014e0011001d80464011606e1009d801d40a96054f00c8804840a8e041702ad8150c03ca012f0403834140f620497042881604028e045f0232802cc0f8e0823042181454118a0a8b00e180c8c030e08a3036f81ad4060e05650361808b4011a0bb700338037401c201dc8116c1afc0e9e067f059582f8c125a00ed00eec1b2c156e06c880e1c0794027e024f00e18238c056a01b880c8c04840e1e019104ff822e20167003b00088125c00ea055b0403821440b0207b103c381e5c0f2206ad03c981e540d7606d304ea830040de60ba304f3834440d7e0119004581b840cfe06fb0584804ec0242054b02a38105c0a9e00a7000581cbc1a0a045f023281f1c10860a8b00ee80c8c030e079d03cd8228c0dbe06b50183815940d86074f0059805fc176d00b3803a8156c0f2206ad03c981e540d7606d303cb82754180206f305d18279c1a2206bf0008800ec0232008b00978037401c200ed036582bb40f9a00b280eec1e540f2e0075001d80044092e055b0403821440b02078703c881ab40f2606bb036982754180206f305d18279c1a2206bf008c8022c0dc2067f037d82c240276012102a58151c082e07b102328210c151606ed022f814040f8e00a700a38153c03ca012f000581cbc1a0a09e104f2804fc049e014d00e1827fc048201bd039f81c2c0e1a0771004082f8c010609e904eb81b2c0dde03c101bf825d413b609cf04e68272403ba06df017180bd40f3608a3057681ad4060e07cd0496802ca03bb079501168287c13de031303e682bb2028f020b0663401d60f2206ad03c981e540d7606d303cb82754180206f305d18279c1a2206bf0008800ec0232008b03708029c100e00750105808240dda06dd024b829e200eb0791035681e4c0f2a06bb036981e5c13aa0c01037982e8c13ce0d11035f8004400760119004581b840cfe06fb0584804ec024200a700f2804bc0016072f068281e1c028e007505798122c092e06df036e81c3c13fe0a0300b9c27cc028b014504aa805cc0481007580a381e440d5a079303ca81aec0da6079704ea830040de60ba304f38344400e9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x9d5060081bcc174609e7058481cbc1a0a078701468045c13ee074903a280a140216010701388032c01d200e50238811d40d9606b503e78209c08a6035103df8230c17f900958370800ec0dae044f000881e4c0f22079703ca8237c1a2206bf000581bac04be0757033f81bec0d5a06bb036982754180206f305d18279c1612072f068281e1c012a) (ReplayFast.packedGroup 1 0x32e0196008105f18020c01ca06cb0034824ec0d6900cb836481b34002206df0171834440d7e000b037581d5c0f22067f037d81ab40f260795035d81b4c0f2e))))
def a15 : List (Nat × Nat) := [(5,0x1fc0f9078828410e07e), (29,0x3f81f20e9050821c0fc06102a8124028008), (51,0x7f03e414208704081f80d006102a8124028008), (58,0x2920fe07c83b014208703f01f00d00610280110028008), (69,0x4001fa0f907603a81cc0e405e02ec10e07c), (74,0x3f81f20e906a028410e07e0308140028008), (83,0x7f03c014209103f01f40d006102a8124052005), (89,0x17007801c40d80680308140082030), (101,0x3f81f20e6068033418c0c005e02a01480a1047022010e08003f01a009c04402080d006002f0148090028008), (140,0x1fc0f0050824410007e03601a00c205c02a8124052005), (151,0x4001fa0f907603041780b805a82c013c09c04902280f8040), (157,0x7f03c014209104202000fc06803081700aa0490148050010005), (162,0xb005302900e006603200c205c02c014009e04d0248110040008), (163,0x1fc0ec068033418808c03f01840ba055), (172,0x9404001fc0f9076028410e07e03e01a0080008), (178,0x7603a41b80cd0648230098049), (185,0xa605201c00cc06402100c205c02c014009e04d024811004802000a0030010005), (195,0xb803c0100071034014006000d), (200,0x2000fd07c83b01cc0dc06582f010e07c), (225,0x1fc0c004c01f8072029), (238,0x3f81800a803f01c40d006101a8090040008), (278,0x6d02e814209c04c824812208a), (305,0x3b01b80cd065032412204c), (346,0x2a013006802c00d40600290100064028008), (360,0x4001fa0f907a83981c80dc06102f014409e04e024811407c), (372,0x1fc0f0054028412207e03e81a00c205c02c0140048008), (401,0xd8068032418c08802a812008a005)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xe1015a8254c04ba0247036b8237c0922012f036f8063410fa0a1f0034c1364083e0cdc8033c1b9c0d6a01e903c8819fc1a2206bf035681e4c0f2a06bb036981e5c13aa0c01037982e8c13ce0b0b000881ec4001606eb037d82c240e5e0d0503c3806a405b202cd016b81bb40d9a085701ab80d2c1006081b003381b5c11be0491003481b8c023206c900708334c048e012f036f823a4041e014702ea804b4054a09f503a2824a2025f079303c881e5c0f2a08df03c380b8c083a0cde808cc206c0f22079301e2804ba00cf000b0375834440d7e025d0033401a6001606eb0008834440d7e079703c881e4c0f2a08df024881364083e044304728019a005300050373800ec0dc2000b037581e440cfe06fb035681e4c0f2a06bb036981e5c13aa0c01037982e8c13ce0b09068881afc0e5e0d0503c381c3c032e02090093801a40d6a0b0b00f4827d413fa09f301208014c009601bd04478027c039200e50070803ac05b206ed037181b340d9200290039c163c09b20bd68034c1b9c0412000b037581e0c00220d11035f81e440cfe06fb035681e4c0f2a06bb036981e5c13aa0c01037982e8c13ce0b0901ae81b3405ae0069012e8046200d3000b037581b9c0022035d036680b5c0f2e079303ca81e441146067f037d81ab40d7606d304ea830040de60ba304f382c24024e020900cb81e0c0e1e07b1068881afc0eae072f068281e1c0dae049105ad8262c0dc606df00eb823a411e609f3036182c4406b500058373800ec0dc20d11035f8002c0dd60757000881e440cfe06fb035681e4c0f2a06bb036981e5c13aa0c01037982e8c13ce0b090397834140de209d304e88277413c209e503c381b74012a070f03c18065c04120127014c8094402de0a03000282c2c167a06b5036b80d7406a20345027881b3408b60a4f016b81b240dbe027f0664821f4078e08e9003e81b0c045e0a1f04908041c18c20a6305508107c14fe074b03b4816a405e20445041c820dc0fa609e9036580e8c0fee080f058d400ee0dc20d11035f8002c0dd60757000881e440cfe06fb035681e4c0f2a06bb036981e5c13aa0c01037982e8c13ce0b09012f800ec161606b501af80d740dce06cd016b801a40dba009503c18065c11a500698370800ec00e6000b0375800440f22067f068881afc0d5a079303ca81aec0da6079704ea830040de60ba304f382c2c0d6a035f037380d740d9a02d7059e81b5c0a8a034501a882c440df60b0900028097c0eae072f068281e1c0f620491018780d6c0d8603c100cb806340dbe02e3017a80f3c0fd207e503f1810540f7e0417048782acc00d203bf065180214060a00df01c880e8c0b1e08c303768114c04160900820bc1b9c0dc602290293410561042039681e0c004400760791033f81bec0d5a079303ca81aec0da6079704ea830040de60ba304f382c241a2206bf000282c440f620b3d036b8124406b606c306828002c0dc206eb012f82c2c0d6a035f037380d740d9a02d7018781514068a075701d081b7c05c602f503f481f940fc603cf01e081b8c0452087d029380a741052082105818327c0dd903c1800881b841a2206bf000581bac04be0791033f81ab40f260795035d81b4c0f2e09d5060081bcc174609e7001d82c2c0d6a0b3d036b80e840dbe02e30361801cc06be06e701ae81b3405ae054501a280d440df60b09000281d5c0e5e0787048782acc00d203bf065180214060a00df01e040f3e08ee0b070229809c604e2056a81e0c1b9c1a2206bf000581bac0eae0d0503c881e4c0a3a052303df821f40722029d01d182c0c17f503a183618002c0dd6001101af81b9c06ba06cd016b834440d7e0d05013682bfc052a029d043e808bc143e02250531816a40d9600db066b40d6e18c208c08187c12440f6206e70375810a40f4a041f020e80bd40dc606df03f48318403ae018d00a381b0c153200a3813680276053a0afe8039c00440f22067f068881afc0d5a079303ca81aec0da6079704ea830040de60ba304f382c2c0d6a035f037380d74167a06d7000581bac0eae0d05037d82c240492011700b58116c0d92009500398107c083a06e3036f8075c031a047c804ac1b74032e0cb48039c1e440cfe0d11035f81ab40f260795035d81b4c0f2e09d5060081bcc174609e7058581ad41a0a000b037581d5c0022035f037380d74022e045b036480f1c0146028d036680b5c068a0351059e81b5c162206fb0584800140dfe025f039781ec40922009500398036c0d96030d052981b0c013a010b065580c3c0f060781011181bb2061f028d061780a120447049103d881e5c0f22079303ca8207c0b1e0857011180e4407260b5903df828fc0497045702314088e07460c030082c1f8c05e900e9842b8207c0f2e079103c981e5407220a250065c2d640bad009d8361834440d7e00db036580044092207b103648002c0dd602d7012f81d5c0f2e079503a381ce40ed60105013f80a140dda009d00c6809c405ca06df023a80bd408a607e3053a828fa012b0d05068881afc001606eb03ab8116c0d9206cd016b800440f2e06d304ea830040de606f104e98274413ba0791033f827840f2606ad04f281aec0f2a0921060e8041c0eba06ed03a581d1c0ed2058f013f827a4031a06df0171824d405ea06c3066b81f8c01f206cb011180e8a00770d11035f8002c0dd6025f037081d5c00220791033f81bec0d5a079303ca81aec0da6079704ea830040de60ba304f382c240e5e0d0503c3800ec0dce0363017d80d3406b2035f036681ad401ca008100468045c0512004b0020808e40dae04ef03718237c0a920545020f81124025a0415061a81ec40e8a070f008380b3c0dda08570284814fc08c6082705288064200770d11035f8002c0dd6025f037081d5c00220791033f81bec0d5a079303ca81aec0da6079704ea830040de60ba304f382c240e5e0d05001d81b5c11be044f02a280254094201a500cb80634035206dd036f81ec405c603c9020e824d405ea040d036181f940fc608030366807740195) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x11024881e4c0f22079703ca8237c0dce01e9033f834440d7e06ad035d81b4c13aa0c01037982e8c13ce0b0b03d88002c0dd606fb058481cbc1a0a0247009781b7c031a0069023e4051e00ce06e7035a807a40f22067f068881afc0d5a079303ca81aec0da6079704ea830040de60ba304f382c2c002207b1000581bac0eae06fb058481cbc1a0a) (ReplayFast.packedGroup 0 0x6984ea830040de60ba304f382c241a2206bf0397801a2025f))))
def a16 : List (Nat × Nat) := [(2,0xfe07c83801a80cc050821c0fc014), (20,0xfe07c83801a80a104381f809a014), (29,0x7f03e41d20d4050821c0fc014), (51,0x7f03e41d00e0066828413008704081f80aa014), (52,0x1fc0f9074035c1920c20580288142092048822811008703f01c40aa05002401080440140090028010006), (57,0x7e83e41d00d7064830416a078), (74,0xa603f819807e03881840aa005), (78,0x5841e008003881b80d0050), (81,0xb083c0100071034014009e02f), (101,0x3f41f40f407603341780ba04f024811407c), (116,0x7e83d01cc0e406682dc16a0b304f027010e07c), (130,0x34014a0910470230110010), (140,0x8003f41f20ec06082d416009e04e021c0f8040), (151,0x8c83f81f20e807003341920b5058028410e07e02a8120032014), (163,0xfe07c83a01c00cd058028413008703f015406a014), (273,0x1fa0f907483341920be05c02dc16a09e04e024411008702600d8068010), (293,0x7603ac1b80db068033411804c), (312,0x7f03c01de0ea07302b80e202f), (429,0x1fc0d0057824411808804381f8020009), (464,0x7f03e41920ae050826410e07e03401540a004f), (487,0xfe07803981bc0d0067833418c0ae04701c409c02f), (522,0x76037c1b60d0067833411804c), (523,0x3f81c00df06d035813c07e)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9dd0073403e61a2206bf000281e5c0f260795000881e44114604e501ae81b3401b6000b037580d7c0dce02d701a280d440eae0d05036982754180206f303788274c13a209dd035681aec174609e7033f8278413ca0b0b059e81b5c005a0107022d81da40d9209e90073c2b0414fa06cb03d381e84007500db80728039a005b029500088002c0dd6000501af81b9c014e035d036680b5c1a2206bf03ab8029404fe025d00164029e0f2e079303ca81e441146019d0631402960e9a0783061281b740f6200958203801d60922045e8016c0044001606eb01af81b9c0f2e079303ca81e441146000506318344406ba0345027280a54005a024d036680b5c18ca06bf03ab819fc0df606ad035d81b4c13aa0c01037982e8c13ce0b0903978341404be0257012982b6416e60cc5036f81b7417f20783036180a0404de0265003a8294c06ee041f063481b8c143e073505348281403be0767053e81b2200eb0011036180b841a22000b000280d74068a04e501af81b9c052a002d036681e5c0f26079503c88228c18ca06bf037581d5c0cfe06fb035681aec0da609d5060081bcc174609e7058481cbc0d9600db003a8021c06f6007d852d828ea00eb00db008d813940e5e06bb033f81b4c0e020b0b053e81b240ece00b705028029400cf07610018c1cd4141d002d837581b3405ae079703c981e540f2208a3063281afc0eae067f037d81ab40d7606d304ea830040de60ba304f382c240e5e07a703d081ea4061a06cb001581b5c18c60bf3036e81e0c04fe0281012f82394187606c306348050c0faa09788015c1d5c167a0029812e82f8a000b0d11035f8002c0dd60757000881e440cfe06fb035681e4c0f2a06bb036981e5c13aa0c01037982e8c13ce0b090397834140de209d304e88277413c209e50370800140e0202a30010800b40062002b035a81b241146035f01ae80d44068a06e70366827a405ae0029027883404155a07a703d081ea40d9600db001d8045c02de0081004a8124411c9003b836681aec12420cd7007981fec00b10029800581bac002206e103c8819fc0df606ad03c981e540d7606d303cb82754180206f305d18279c16120005001081ad406ba06cd01af81b9c05ae08a3001681b24054607090380834440d7e07570397834140dae025d00ce80794027e0297012780534029e027f05f18020c0e9a0747036580d0402160395018680dfc1956014a8002c1b841a2206bf000581bac0eae001103c8819fc0df606ad03c981e540d7606d303cb82754180206f305d18279c1612072f001d8001406c6035f036681ad4161600e5001481b5c04ba01f68014c34440d7e001101b181b3406be06b5007281e440cfe06ad03c981e540d7606d303cb82754180206f305d18279c161602fb000581bac0eae06fb058481cbc1a0a08df001480204011a0289002082f0c0dc500298274800440f26079103cb81e5411be0d11035f80d8c0d9a035f035a803940cfe06ad035d81b4c13aa0c01037982e8c13ce0b0b017d8002c0dd60757037d82c240e5e0d0503c38097411ca0b4305e181084025a06e300208045413ea0239038881d140e1e0cc5008381b740fd207e5016781bb40a12000f80c88118a000b003b0370834440d7e000b037581d5c00220d05035681e4c0f2a06bb036981e5c13aa0c01037982e8c13ce067f03c881b9c000a07b100148003c1146035d036680b5c00ce0b11059e81b5c13160491036f80d6c16b6018d036180e84143e007d043e80a74049a0a6d06644019e0dce000b0375800441a2206bf03c8819fc0df606ad03c981e540d7606d303cb82754180206f305d18279c16120067036b80974033a01e500908029c027e06ed042b801d200cf000b037581b9c0022000f01ae81b3405ae034501a881e5c0f26079503c88228c0f620d11035f81d5c0cfe06fb035681aec0da609d5060081bcc174609e7058481cbc1a0a09e104f281e1c09220067012e80674014e013b00ee81bb40406020d010781b2410ae058f04f48117c08c603c7040f810240bae082d042381efc13ae072502e6820440dde08350452825d4063609db05b4801a40d8603a10658803e40dbe0109052a8036c06fa06ca8034c0b84147100678007813c400220491000581bac0dce035d036680b5c0f2e079303ca81e441146067f037d81ab40d7606d304ea830040de60ba304f382c241a2206bf0397834140f0e0b5b04c5811040dc606df009680894031a087d014e827cc0e920cc5066481fec0d85000f800881ec40dce0d11035f8002c0dd6075703c8819fc0df606ad03c981e540d7606d303cb82754180206f305d18279c1612072f068281e1c0d6a0b0b00f48019c001e06cd00728012c048e008d008a80204183a0107012e81bb40e8a06d7042b827d411be049100968111c153a041d001fc2a640dbd000f803381e440cfe0d11035f81ab40f260795035d81b4c0f2e09d5060081bcc174609e7035a82c2c0dce000b000881bec1612078704018051c0d92003f000781b5a007f06eb012e8029c036e013a8007c00440922079303c881e5c0f2a08df04018051c0d92034b003381b9c0d6a01e9033f834440d7e06ad035d81b4c13aa0c01037982e8c13ce0b0b03d88002c0dd606fb058481cbc1a0a078700978014c0096003f036580c54001e06df01718293c083a0a55017a81364088e0a5301be81c2c1a1a012d0361827cc079e087d02908105a001f06b5068281e440cfe0d11035f81ab40f260795035d81b4c0f2e09d5060081bcc174609e7058581b9c03d2001104018051c0d92012f00298012c007e06cb018a80394092208df040c80f1400ce07b1000581bac0eae06fb058481cbc0f0e018d003480744048a01a903d581e9405ea070b000d827cc001e012d03618110407ba014b0201406a6053a079303c881e5c0f2a08df0375819fc0df606ad035d81b4c13aa0c01037982e8c13ce0b0903c38111c14a6012d0361827cc0e920cc88034c00440f26079103cb81e5411be000b0375819fc0df606ad035d81b4c00d1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x58d017e80f1c115a08a502e181f6c0fa60109036580f440b4e010b83df8289409fa0b6a8084c1b34124200f70032801b417660cd68073c004406a20791033f827840f2606ad04f280d740d9a0d11035f800140f2e079504518139401b60d05000581bac0eae035f037380b5c020e076904f48116c0d920345036982754180206f303788274c13a2) (ReplayFast.packedGroup 0 0x2d801683074020e045b037681d2c0d92))))
def a17 : List (Nat × Nat) := [(2,0x1fc0f906a028410e07e), (7,0x10007e83e41d80e606e034019a0bc046021c0f804c), (20,0x12805401c409203701800a4048008), (21,0xaa812805402280e204901b80a404800a), (22,0x2500fe07c83a01b00d506483081800b0051028413c09c04c824812208a04382000fc078038818408203801800a404e020), (24,0xe406a033019008403a01700ac04400a), (29,0x1980b4e14007f030014c0a204f024411c08003f00e006e020), (31,0x2c00fe070033810007e03081700b0020), (51,0xe406a033019008403301700ac04400a), (52,0x39c1920af04b0244110087), (58,0x76037019a0c9062024411804c), (62,0x7f03b81800b605802bc14c09e047010406e02e), (74,0x7603701aa0cd064824411804c), (82,0x3f81aa0c904881f80e206d), (83,0xfe06a826412208703f01c40c2051), (109,0xfe06c035411008703f0104072029), (115,0xa003f81f20a104c821c0fc018), (124,0x9403f81f20a104c821c0fc009), (132,0x2800fe06002c015409104382000fc03801b80a404e020), (133,0x3f41e80e607203541840ba059829414409e04e024811407c)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x13b01a580d5c051a0c6503ab81e5c0f2a00bd012e831f402a70c1f03768052c10920b54805ec00440f26079103cb81e5411be00db068881afc005a06b50046803840d920819006e81b2c01da00eb000581bac000a03630373804ec190a0249014681d5c1a0a00bd0096809fc04be0bdb06668293c0b5206dd00a381b7a017b001103c981e440f2e0795046f8036c1a2206bf001681ad4011a00e1036482064000a0597006e81b2c01da00eb000581bac06c606e7009d832140492028d033f81ab40d7606d304ea830040de60ba304f382c2c0eae0d05037d82c240fde0ab901ce80e4c004600bd012f82f6c19aa0bd706668293c075203a7014081bb40dba06df00a9805c402c30cc300a34054e0dd602ed061d8050a017b0011000581bac000a03630373804ec190a0d11035f81d5c0f2e0795013f82c0c195e0a810376402360022000b03758001401b603630373804ec190a0357004680a340f22067f068881afc0d5a079303ca81aec0da6079704ea830040de60ba304f3800b40d6a0b0b03ab81bec1612072f068281e1c017a00230184801040096005501e2820640dc601f5018b81b5c11be041f05f982f540dba070f04fb8330c04be0a3f013f82c0c025a08490376402f60f22067f037d81ab40f260795035d81b4c0f2e09d5060081bcc174609e70584834440d7e072f005e800b40d6a0005004880044001606eb006d80d8c0dce013b064280d2c06ae016b004680a3416160757068281e1c02c200410025801540dc601f500f480c5c0dae08df020f82fcc17aa06dd0387827dc18520cc30224812e404be0545051f8121c04260af5014181dd40dbe015f03df8144c04de015303ec817441726055c80b0c1e440cfe06fb035681e4c0f2a06bb036981e5c13aa0c01037982e8c13ce0b09068881afc0e5e00bd001681ad4000a009100088002c0dd600db01b181b9c02760c8501a580d5c02d6028d03ab8341413c209e5038481c140042001f000e81b2413d203c5040c82294073a07ef03ed81f4c025a027f012f8096c04ba0bd7037681b5c02c2049100d4405860dd6013b004680a340d6a075703c8819fc0df606ad03c981e540d7606d303cb82754180206f305d18279c1612072f00b0807440f7e03910365807740dc60c7d036b8237c14e5013b80ce804ec0dad01dd80ef8075e00720bb480e8c05ac011a06b5063281e5c0da609d5060081bcc0de209d304e8827740f22067f037d81ab40f260795035d82e8c13ce0b0900db812ac0dc601df05da800e4006a06cb05df81d9412b6073303618072605c20a2e80dbc06dc0dd5016180b581bac0f2e06d304ea830040de606f104e98274413ba0791033f81bec0d5a079303ca81aec174609e705848202c0f7e01610371812ac036f0235025d804ec080e01a985bb81b7202c3008d035a81aec03be0bb5001c800d40d960bbf01ee81d940d86014f83998256a029706ed008cc17ac0231012d800880d8c0dce034b01ab80014001606eb016b831d201b700bd001681ad4000a000b0375800440f22067f037d81ab40f260795035d81b4c0f2e09d5060081bcc174609e70584834440d7e072f036680394012200db016d80b3c05ae06ed037380bec069a03590282824bc0a7e082903df8205c102205d503f7804b40046001f01cf81b22025b0791033f81bec0d5a079303ca81aec0da6079704ea830040de60ba304f382c24001606eb03668036c059e06ed000280b5c0dce0505068881afc0e5e00bd001681ad401ca0091016d8004406b2034d049780bec0a7e082903df8205c0baa0857036e81c3c10a605d102e68023416160d0503c38010413ee02870371830a417a206d6806dc34440d7e002d035a81b3401ca011701468002c0dd60757068282e0c020e06c903a381dac01b606d7012e809fc033a019300b081b9a01b706cd008b834141a2206bf000581bac0eae002d035a80394020e076b03a381d2c170606c9049081e440cfe06fb035681e4c0f2a06bb036981e5c13aa0c01037982e8c13ce0b090397802f4000a0091014683194002208df006d81b2c076e0cab0096804ec04fe0281012f80974199a0a4f036e81b7c17f2026f05b181b0a028f06e3050f8077c14d1013b83c981e440f2e0795046f80674032e018d036e81b7c025f041d05f9404b60dda06c90002834440d7e000b037581d5c00220d0503c881e4c0dce02fb01a680d640472050502ed82d440a7e011b83f7820a4157200f5840881efa01b706cd008b834141a2206bf000581bac0eae002d035a80394020e076b037681da40ec6074503a381d2c170606c9049081e440cfe06fb035681e4c0f2a06bb036981e5c13aa0c01037982e8c13ce0b090397802f4000a0091000881bc413a609d104ee8278413ca00f7066b803cc01ea02e1006d81b9c069a0359011c8141413d205db05a8800ec1636085305bd80de4152900db817081e4c0f22079703ca8237c02d6028d063281bac0eae06bb0356819fc0da600db03ef81f5c01ce027f01408097c04ba025701298050c199a0a4f01bc81eac0dba06df02228249c04ca040f043a803e60eee08348073c128411e100db817081e4c0f22079703ca8237c18ca06eb03ab80e34070e07ab006d809fc033a019705f981b7201b7079303c881e5c0f2a08df037581d5c04be025d04728293c15e606df0053c09bc0501002d8002831941a2206bf000581bac0eae001103c8819fc0df606ad03c981e540d7606d303cb82754180206f305d18279c1612072f06828228c06be035d027281b9c0d9a02d700538036c005a028d0124802f4022e010704908116c01ce074b03a381b24064203310048809fc050208ad012f8097404b607db066681b5c0b8606dd056c81b7c17f2026f017f81b0c0b5202e101c3803dc0d95002d868881afc000a079703c981e540022079104518139406ba06cd006d8002c0dd6035f037380b5c068a0351063281d5c0cfe06fb035681aec0da609d5060081bcc174609e7058481cbc1a0a00f900408021c04be025d012d800b40dad) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x6ad03c981e540d7606d303cb82754180206f305d18279c005a06b505858001418ca000b037581d5c002206fb058481cbc0f0e00db01b180d5c069606e7009d8023401ca00e10364802f40dae025d063e832240dda014b01438215c0db900bd868881afc005a06b50046803840d9200dd0365803b401d600e500088002c0dd60005006d80d8c0dce) (ReplayFast.packedGroup 1 0x1d706dd036f8036e0f6200bd82858215c0906045e8046c0534051a0791033f834440d7e))))
def a18 : List (Nat × Nat) := [(22,0x1fc0f9050826410e07e), (70,0x4a41fc0f906c028410e07e), (83,0x17007803bc100071036014009e030), (94,0x7e835419e0cd062024411804c), (109,0x3f41aa0cf066831012204c), (115,0xc9058024411c08c04401c40c2051), (117,0x7f03f41aa0c404881f809c04c), (122,0x3ec1b40b304f027012408a), (124,0x1d40e60720308144073), (140,0x3f41f20ec06082d416009e04e021c0f8040), (141,0x7d83b41be0d505e02e016a09e04e0248114034), (150,0x1fc0f907603041780b8050821c10207e), (151,0xd806a833c19a0c9048822010e048), (157,0xfe06c035412208703f01c40c2051), (163,0x5801fc0e006b02000fc0610278134040019), (165,0x7f03e41d80c105a82c013c09c04381f80f8040), (167,0x9481b007803b01800bc04800c), (169,0x5c01fc0f907803601920c206082e016e0b5058028813c09c04381f80f80780340140080030), (176,0xb003f81d00e006c022010e08003f018409e04d0240114040019), (219,0x2980fe07a03c01c80db06c03541a4094048821c0fc07d030815008800c), (228,0x5f02dc1600af055024410e02e), (235,0x11804c01600ae03801b8080032005), (238,0x11804c01840ae03801b8080032005)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x791033f81bec0d5a079303ca81aec0da6079704ea830040de60ba304f382c241a2206bf03978002c0dd60005001681ad40022002b00528237c00a6025f009880974199a06dd001a81b2c01ba0083000f82c2c0eae008d0043801940d8602e100368293c0dbe0c6506628096c1a0a021101098051c08b600ed008a808dc00950147837681b0c184605eb03f0816fc07e2038c8070c00b40d6a0d11035f800d40d9600dd000581bac00a6025f0008800ac0262079303c881e5c0f2a08df012e8293c0dbe0005066681b74014a013b033f81ab40d7606d304ea830040de60ba304f382c2c0df60b090397834140f0e0bed0661804ac0dc60a1f024d80104048e023e8041c1634012206ed015f80b34028d0035800881e4c0f22079703ca800ac11be0d11035f8002c0dd60053012f804c4000a025d066681b7404b600a5001681ad40cfe06fb035681aec0da609d5060081bcc174609e7058481cbc006a0121036480384010603bb065782f740b1a0091037680afc028f076d009fc084412cd0083868881afc005a06b50002804c4001606eb00298097c04b60035009081b2401c20011001581e4c0f22079703ca8237c04ba0a4f036f833340dba0c650662804ec0eae0d05033f81bec0d5a06bb036982754180206f305d18279c161200830076404860b2e010781db8170a01db06cd016b81e440cfe06ad03c981e540d7606d303cb82754180206f305d18279c16160757037d82c240e5e0787000f8116c049a016104fc4020e0dd606cd016b833340dba0d05017d814ec02560c5905f7830f2006b0d11035f8002c0dd60053012f800440056013103c981e440f2e0795046f80974149e06df0002833340dba0253012d804ec011a067f035681aec0da609d5060081bcc174609e7001681ad416160757037d82c240e5e0d0501da816a40dc60a1f00ef8020c0d9a00e5016b8021c06fe003500a38090c0a760211061f400d60dd606cd016b81ad403be06bb014e8091c049a0bf905da80774020e0921001a81d8c19560b388041c16a4076a0d11035f8002c0dd60053012f800440056013103c981e440f2e0795046f80974149e06df0002833340dba00a5009d800b40d6a0c6503ab8341406c60caf00a380a7417f202810361809bc07ba0b628029c00ac0022000b0375800140262013b004681e440cfe0d11035f81ab40f260795035d81b4c0f2e09d5060081bcc174609e7001681ad416160c6503ab81bec1612072f06828020417c6092d007281b2c0d9206cd01b180d5c06960121014e804fc0296005302d481b8c03be0afb01748287c04220215036f81b74090e07b104754014e1a0a0011068881afc005a06b5004681e440cfe06ad03c981e540d7606d303cb82754180206f305d18279c1616000b037581d5c0df60b0903978020401ca06cd01b1800140262013b009080a7418ca035701a5824b40d92013f00a58027c0532028b02cb82f8c0d96008301bf803b4162e002b02e1817140a9203f301d580ec40f4207a9018a80c4c072206e303df8077c00a60afb038481c1400460a1f0114806dc0dbe082b00a0c121c08ed013f868881afc005a06b5004681e440cfe06ad03c981e540d7606d303cb82754180206f305d18279c1616000b037581d5c0df60b0903978020401ca06cd049681b2410320be30365803b4162e002b0098800140fde0ab901c9804fc0dba08550425820d4147e05a705ed404fe001606eb0098800ac0f22067f035681e4c0f2a06bb036981e5c13aa0c01037982e8c13ce0d11035f81d5c0df60b090397800b40d6a008d058b82c2c125a06c90040803940d9a000502cb82f8c0d9600ed040c81fbc15720393009681bb4059a001101ab80d2c072207bf009080a7406c6013b0682808441156023b00ef81b8c0b520313020f8147c0995012d83cb81e5415020bd68090c00441a2206bf001681ad4011a0791033f81ab40f260795035d81b4c0f2e09d5060081bcc174609e705858002c0dd60757037d82c240e5e0081007281b3406960357049681b2417c606cb007682c5c005600050098804ec18ca0b0300a9400ae0022000b0375800140262013b004681e440cfe0d11035f81ab40f260795035d81b4c0f2e09d5060081bcc174609e7001681ad416160c6503ab81bec1612072f036b809740102092d058b8039401da06c9036680d5c0696002b05818307c0dda014b00c282f1410a6011d841e8156200570011068881afc005a06b5004681e440cfe06ad03c981e540d7606d303cb82754180206f305d18279c1616000b037581d5c0df60b09039781b5c04ba0081007281b340696035701b1824b40d92081900028165c005606cb004180dfc01da01f50098804ec18ca0d05014580a5c053a0141009f8322418520121008e8014c0dba031503d880564025a014b011d808f4042a01cb022f81b8c05e602ed00b5c109c12310159836481bac02760791033f81bec0d5a079303ca81aec0da6079704ea830040de60ba304f382c240d7e072f068281fbc10ae0ab9037680e4415f602e903df8072c042a06e300a6c12ac09810131804681e440cfe0d11035f81ab40f260795035d81b4c0f2e09d5060081bcc174609e7001681ad416160005000581bac0eae06fb058481cbc1a0a04e1026f8135409ce06d7037180974033a008104968039401da06c90366820640262028b014b80a741216014106448047400a606dd00e5808f415f6012d042b81bb202630d11035f800b40d6a008d03c8819fc0d5a079303ca81aec0da6079704ea830040de60ba304f382c2c001606eb03ab81bec1612072f0002813840dae025d0040803940d9a092d03648206401da019d02738130c0f0e0b03060f81bb402b207ef042b80e740dba002303878047401d709ff009f402360f22067f068881afc0d5a079303ca81aec0da6079704ea830040de60ba304f3800b40d6a0b0b00028002c0dd60757000881bec1612028d00a68023409c204df026a8139c0dae06e7037180974033a090b0581805041852011d0376804c401d5) (ReplayFast.packedGroup 2 0xed816b83354078a06cc8041c00b40d6a0d11035f800d40d9600dd000581bac00a6025f0008800ac0262079303c881e5c0f2a08df012e8293c0dbe0005066681b74014a013b033f81ab40d7606d304ea830040de60ba304f382c2c0df60b090397834140f0e001f004182fb41986012b03718287c093601df0448801020107))
def a19 : List (Nat × Nat) := [(21,0x3f81f20c8050821c0fc061), (26,0x3f81f20b7050821c0fc061), (41,0x3f81f20a104381f80d0061), (65,0x3f81f20a104381f80c2035), (70,0x2520fe07c828410e07e), (112,0xfe07c828410e08003f01840b8014), (117,0x6402100d0058028012408802400a0030010005), (118,0x1fc0f907a03a01b00b504081f80e2061), (131,0x7c83d81e80e806c02dc16a078), (142,0x3dc1e00e90720320150068), (144,0x7c83d81d00d806a82dc16a078), (150,0x3f41f20f407903b41b00c906082d410e078), (152,0x3f81f20d9050821c0fc061), (159,0x2f80f907a835410007d036018409a03c), (160,0x6f033c1940c9063024411c04e), (163,0x3f81f20f407403701b00c1058029814208e03f01f00f002e), (166,0x7a03701b60d806b8354188054), (181,0x35c14c096047022010e047)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7a3016681e0401ce02f5024e809fa01af0683034a8200c0cf606f7037a819e4161209c3034c81a240d2e071d039081c7c0e3606fd034581a341302055301e581a441272099f049b82c8c129e0b75049981a3c0e62037503d180d5c06ba0693017a827a40d0e049d0243803b401ae06a7034f81bcc0ea2026d060080abc01fe0101046482752055f0693034781a440e260715038b8032401a600d5004d80a8e0e7200b68150c1e3c0f1a029f84e081ae40da20297860080a260de60ba2813ac1adc0f1e078d04ec81b3c17450265838a81c5c131a069280ffc1aa40d0e0a3d019a81a8c03fe0a20807ec1a3c0e2a071703f381f7c048a038901c381a4c01fa006d0064409760f6607b503c381e240f160b29033e81a7413ce09e2812bc1ac40d8a0a9303724094e0d66025183638093e152606e88124c13b41289024583f381f7c04870389011cc0e04070d01a38276828a2034303a503624043607da03dd00864037e0ea60767006f82902033f07e703fa812240bda058680cac0ef41249019383a982d9404ba005780c981e0c058e027e800bc006c002e01a100ca8068c0d8206db055d81b62004f0027002d8015a024f050905d840176024e00218010830d20037019f002e8006a01d700df04d44030e0df200ea8027c1d5c16be027f014580a34009e0089806180222009b0a2b0025c1d1c1341003783b680a8405920a2a800fc012c009a001f001b82c2203c701e304d74036601b20876811bc0d84046b04eb019b4045e0dd603cf03614044e0b9a0883042c8175a002b001504cc8006a0007005d05d2400060006000105844020616220755008b8044c01020869000d81cbc1811023383d882f1a04530b83039682252034b005d03aa806940c9a0217816b808560416027f0106c1d0c0e8e0c2c8105c0a34052a0b2e8101c15440dd601f780d28039203eb054d0637407be0d7a06af034081b54034a019f037582d840dad01e584018191c06c6087280e8c207c0b1e03b7062c8171c0a5e05a7045a82ea20397080103228071606e60b6e80dcc1ec4100602f88099c2c2c026501b78274806a60bd2094680cec0b6c05aa05c080cdc1e04059a0b0480c7c163c17ad018582cb8238202e304e30560405be06c2089f0275828da02c3034701ef82d2202b30523011481b8a02a7018f00a5c09b415fd0147826b8226a0287075b03c18066c01c9013b812d81d6c05a601a50330809fa026307a503cc81112025707f90200804260fba038c807bc07bc004b00250027403b60de209d304e882774177e0be68072c15440aae027e8070c102c173500dd8079803dc067a07a1018580e3400b207dd03ef824ac13d100c183da82e9a00d70081043481cbc00d60b08805fc1ffc0fa200a581dc80e0a0123075b00cd822a2011b049b05a94004e0e82073d000d80054002607ad017c4021e0ffe03c306454020e042e029f012a80156038a01b88029c1f0406520308801dc1d3c04be019b062f8005a0073079103c982a92006b053d0017c13140981002d836f81b8c0057023302924008e0f0e079303dc82094061204be800ec00140f22067f037d81ab40f260795035d81b4c0f2e09d5060081bcc174609e705848007c005e096f035a40046092a0bca8005c0cec0f3603348002c1e440cfe06fb035681e4c0f2a06bb036981e5c13aa0c01037982e8c13ce0b0903c3834440d7e072f00088002c0dd60757000283194005a06b5058580234005606e701b180bec09be06cd00728020404be025d036b8237c16860cc50614800740b2e009103648007c13f5001d800581bac000a002b03738137c002202fb068881afc0f26079103cb81e54011a067f035681aec0da609d5060081bcc174609e7001681ad416160757037d82c240e5e03630366803940102025d036b8237c11ca07ab012d8097c010e001d0665817d4059e0c5902e481bb40d9603d302828019404e9001d800581bac1a2206bf004681e440cfe06ad03c981e540d7606d303cb82754180206f305d18279c005a06b5058581d5c0df60b09039780044005606e701b181b3401ca0081012e8097c000a04df036b8237c199a06dd052781b7c030600a5012d8021c1a0a001d0032833240d960295011c83162003b000b0375834440d7e008d03c8819fc0d5a079303ca81aec0da6079704ea830040de60ba304f3800b40d6a0b0b03ab81bec1612072f0008800ac0dce03630366803940102025d012f8001409be06d7046f833340dba0a4f036f8060c05f608e503d281eac014a025b063283414003a06cb062c808e4052a0c6d014080bd40fbe0c68800ec002c0dd60d11035f802340f22067f035681e4c0f2a06bb036981e5c13aa0c01037982e8c13ce002d035a82c2c0eae06fb058481cbc0022002b037380d8c0d9a00e500408097404be0005026f81b5c11be0ccd036e8293c0dbe0183017d829cc0dc60b430614823940f4a07ab063283314014a035901a6834140de209d304e88277413c209e503c3800e417ee0023000f800740d9209e9001d80a5418da028105e980edc0211002b804681e440cfe0d11035f81ab40f260795035d81b4c0f2e09d5060081bcc174609e7001681ad41616000506328002c0dd60757000881bec1612072f0682804c40276002b046f8029400a6025f012e8096c199a0a4f036e81b7c006a06cb006e8021c00da0065036180b84010606c902cb803b401c2021101098051c0d9a0109014080a2c052a0921005f80304004600548084c1b340d8606cb01378050c14b60c96805fc1b340d9206ed040f81b2c0f260795049080424017e07e103ed8175c022b08ef01cf40386001606eb0098834440d7e0053012f8020c0d92000502cb803b400220035036581e440cfe06ad03c981e540d7606d303cb82754180206f305d18279c005a06b5058581d5c0df60b0903978023401ba0087003281b0c05c2006d00158237c04ba0a4f036f833340dba0c6506628029402760d05007081c240046015d014c805bc0502026f063481f740fb6039d01e280abc0d99) (ReplayFast.packedGroup 4 0x5ab02730080822c406ca036301ae80d2c059302c7034f8293c0aca0563026c80c6415660a548163c1a940d360719038981c5404d20443020f8108c0d4601df011280a8e00a2028580ea8073a04d306a5038981c5409b204e1027981a8c0d420051012382992020307f1034981a54100602eb0170810040d1e0101003280aba01ff069b02a581a0c093a072d040181c4c0e2a0717017a8292c12f602e1017280b8c066604f301b281a3c0d3e00510032809b4014200bb01518026201370683040181a6c0cf60699055781a9c093a054b02f782c7c12d207f5042681a7405ea0a4b03d281384088e007f844081a8200f30683016e81a6c01ae06950401801e400fe055301e58026c0d4e049d02f782c7c01ab07ef03fa8034e14ee0382804dc1a540796069b02a981a4c0d060803038a81c5c0136068f017080dc4175a07ed03ed8023405ea0a3101c480e340d4a049d025081ab404d603e701628032405260afe804dc1a540796069b006b81cb40d260683040181c4c0e2e00ff013280a4c019e00d3006a802dc0e960747039c81db40d560269004d8245c1602065d01b181ab4050a02c50352409a60d2a03cb034d8154c0d060803034c81c4c0e2a067b037e81a2c04d2026d035681a7c0bca0be505248293c06ca04f30028403fe0d2a03cb02a98035c0e5a0683040181c4c0e2e00ff008081ab40bca040301ff81d2c0fd607f1040d80d8c016e0383035581a940522))
def a20 : List (Nat × Nat) := [(0,0xaa808a0248064014009), (1,0x8802400c204d02080c0022008), (2,0xfe07c828410e07e), (5,0x3601700a004c825010e018), (8,0x38419a0b0050024410e010), (9,0x4401a00b0050022010a0500128080022008), (10,0x8803401600a004602200a00300100044018008), (11,0x2200ff0760330160090024810406002e0088038018008), (13,0x11003081240820300088038018008), (14,0x7f03e41c20c104381f806a015), (15,0x2aa046013008a02c00e006e0350100064014008), (16,0x5402100d005502200e006002900c8030010005), (17,0x37c1b80db06c03541880b404c021c0a8014), (18,0x11804c01600aa03801a806402c008), (19,0x23009503081600aa04101c006402c008), (21,0x7f037c1b40d606702780ae04f), (22,0x3f81be0da06b033813c07e), (23,0xf707a037c1b80d806b8354188054), (26,0x8003dc1e80e106e03601ae0d506202800c0054), (27,0x3e016807d03c81c40d005801c00d4048014), (28,0x1b40c105f82bc138087), (29,0x2e011007803a4120071036013405e02b0148044018008), (37,0x7c03c010007903a01c40d005802800f4070030), (38,0x3e01e00b404001e40e807103401600a003801a80c0048014), (39,0xf8078026010007903881b00d005802800e006e0290120064028008), (41,0x2d01420950490210032014), (42,0xa683500e805c02c0154088014), (43,0x17007801fc0e20680268124082030), (46,0x5402100d005502680e006002900c8030010005), (53,0x15502500a804501a007003701800a4014008), (60,0x1f20b605a02a410e04802000e006a03000c804c020009), (63,0x7203501980c5061021009a013), (64,0x2aa050415008a0340140070029010004401800a), (65,0x6a03300fa07903881600aa050026811002800c), (67,0x3a01820b5054821c04a005), (68,0x25007703400e006e030014809002e008), (70,0x3841920c10488230110010), (72,0x4401200710268080022008), (77,0x7c83041100840380120026010), (82,0x74030416e0b00548298148088), (95,0x3a01820b70548298110085), (96,0xcd06483081520a204a0248114085), (97,0x3200d0058028012408802400a0030010005), (105,0x3a01a00b805802a4148091046022010e010), (106,0x1da0e806802e01600a9048822010e010), (107,0x7c832411008702000a0026010), (108,0x17807c02000f207602c015406e035), (110,0x33015f41c20dc06c02c015e0a60510280132094044021c08203f01b8088038018), (111,0x50018006102080f806a029), (112,0x7403841b00cd064822010a048), (114,0x170074832415208003881b00a0030), (117,0x9402a00d004902080d4052011), (118,0x6ee2d3830814405a02100e804401e), (123,0x11804c01e40aa03801a806402c008), (126,0x26c0ee04702340fe04101c00b8052013), (127,0xf9078830416808c044021c0e204801c00dc06a0300148064026010), (128,0x2000b605a024411e08d04381b808003801800a4048013), (132,0x2f817a0b0057829811c02e), (134,0x14005f82dc15e08002080f0070030), (137,0xfd07983b01b80be05e02ec15407c), (138,0x3ec1e80bc05b02d41480a204a0248068032), (139,0x7f03c01cc0de068033c19a0c605702380fc04e), (147,0x3f41c20d0066831011804c), (149,0x10006082f815e0a6050023808002e), (152,0x3a01b00c9062023c10e048), (153,0x15502500a804501a0082030014809003200a), (157,0x17007082a40f20710360184052011), (161,0xb803a41920a904001c409a011), (163,0x70835c1840b805a82881400990490228110018), (165,0xb803c0100071034014009e02f), (169,0xb803c0100071034013c05e011), (172,0x1fc0df06781f80c205f), (176,0x30416e0b5058027c132040), (183,0x3841920c206082dc144099049022810e018), (184,0x6a832416e0b504c822010e018), (194,0x3e41aa0bc05c02d410a034), (199,0x3f41f20e806c030416a078), (201,0x38185c01e007f0268124082029), (202,0x7c83c416e0b00548298148088), (205,0x5f01f807d03881840aa035), (206,0x7c83d81d00d805c02040e2041), (207,0x3e41e20ee074038419e08d), (208,0x7002f01700b205202500c0034), (209,0x7c838416e0a004c8250110018), (210,0x70830015009103881a00c204101c00a4022008), (212,0x7e83e41c20d80668324140060), (219,0x3f41f20e10668324140060), (220,0x34019a0c1050024411c088), (226,0x2dc16a0b0054822010e028), (229,0xe105b82d4152091044021c0c2011), (232,0x10007e83e41d00e106102dc16a0a203e01e00c2034), (241,0x11804c01e40ae03801b8064028008), (242,0x8003841820b805a82440c2011), (247,0xfe05c02a414807e0308144050011), (250,0x3e41e20b505802a410e028), (251,0x2e00e906482a41000710360184060011), (255,0x17807c02e014009404402000fe06802480e0030013), (257,0x5c01fc0e906482a410007e0360184060011), (261,0x5c41800a804001a008203801800a4040008), (262,0x30015008003681a008203801800a4040008), (266,0xf006002a0100071034014008203801800a4040008), (267,0xf006002a00e2068030814008203801800a4040008), (276,0x300150080034010407003501800a4040008), (281,0x3b01c20d5066831012204c), (282,0x7083241700a004c8258110018), (283,0x7083241820b804c8258110018), (284,0x7702dc1600af055029c11c02e), (289,0x3b816e0b005782a811c02e), (290,0x1dc0b7057823811a02e), (292,0x3e41c20c104c8250110018), (295,0x7c83c016a09904281f00e0034), (296,0x3e41e009904281f00e0034), (297,0x3e41e008503e01c0068018), (299,0x3e41c008503e0180068018), (302,0x468214098006), (306,0x4d816c03e01c00bc052013), (308,0x3e41c00d9064826009e04d01c0080032013), (314,0x2bf838010a060), (322,0x8c83580bc05802b814808c016), (324,0xe0457f0610288084022), (331,0xed457f0610288084022), (335,0x57f07c0308144078), (336,0x2bf83e010a078), (337,0x6b02600bc05802b814808c038010006402c014), (343,0x16c0b405701b807c0380180098048013), (355,0x1f20e80700340130088043813c09a04801c0080032013), (356,0x7c83c41de0e807003401920b6054028813c09804902441100870268120070029010006402c013), (362,0x10007c83c41de0e806803241820b605a02a01440920488234110087038813409004001c00c005202400c8058026010)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7180e0806f200cb067b034c82abc0d0602dd034d8035c0d2a009b03ab8200c0e2606fd034581a4c00ee0691040c80f1400e20065024e8152c0bde095102018161c06ca036301ab80d7404e6007b034e80b1c0d3e02e305388158c0abe02f501838230c013307ed01ce401ee0d360683034c81c4c0e2a067b037e81a2c0f620a9f017a813cc05c202e5002881a3c01420af68032c19ec0d320aaf034180b740d2a009b003b81a4400e203c5040c81a6c01ae0757040181c4c0dfa071703458011c00ca036501b180d5c06ba0731039b803240d3a07b1024881fdc05ea02e1057780e94157203068038c1a0c05ba069b006b81d5c0d2a080303a681fd4011a06a500b68011c00ca036501ae81cdc00f60071006481a74092202f5017080b9405c6068f034f809b4031a00990141c0a3c0505016d834181a540d3607f5004680f1410320803024e8152c12a20851017a8292c06ca035d014d401de0cf60699055781a0c05ba069b006b81a5401360757040181cb400ee081901e280194093a054b02f78194c12a2040301b280d8c06ae034b00b681fd410a202f5052580a6e0d3a02e3011ec09a40d3d016d83528197c0ca6069b02a581a0c093a0715037e81a2c0b0e00cf0331805b40592069c80b6c1a6c0a960683034c81c4c0e2a067b037e81a2c12fe0a9f0350813cc033602bd00284033e0cf606fd05e781aaa00cb0693034180b740d3600d703ab81a541006004701b280d8c06ae035d01a581a940192069d03d88124405ea02e1017181e940d1e069f0032809b4019e074d03c0804640d5500cf80c681d5c0d360713038a805b409e6005101458033c048201cf0356405b60eae044304728154c02bd00c9835281a6c01ae0683034a8200c0f060197006481a7c05c6041d024380bd40fea0711011e807a403f606a10472811240b2e041100b681ec404d5016d83ab80a6402da027f00e780a4e058a06ac8135c057416ee021305a281aaa047b069f035281d5c0e260715002880a2c048e00cf00e781ab4058a023d01408099e0462022b8135811c2039f069501e282064039d00c983c181a940d2a03c5040c81a4c0eae0713038a809a40192005101458033c048206ad00e7c1794121a04030096c1a3c07d602648064c1a9403f201e900ef81a840d460597003c81794018f059f05e2401e60f0606a5040c81ab4058a026701158090411ba02c301088084c136206ab05a2817ac025a05cf02ed4011e0d2a03c5040c81a0c10060699033d81bf40d160a49006680ff4122e069f034e817940bee05f3035581e0c030606ad03528084411ba004704dd401de0cf60699055781a0c05ba069b006b81cb40d260695004d8200c0e260715037e81c5c0d160079007f8014c1492069f006681a740f0601830063813c409d204e10279809a40d4a06a100428082400ee09bb017581ab40522029302f2802dc0192074b0561403360f62098e8063c1a0c0cf60695040181a6c0d1606fd034c80b741492069f003c803fc01ae072d034981c640e2a00c703d28107c084608b103518126c0d4a008500ef8089400ee01cf014d80baa018f0683033d81a541006069b034581bf40d3202dd052481a7c030600d7039681a4c0e260715038b80b64093606a500428096c0aaa0077022280bac05220293014c802dc018e00c903b682bc4019a06ab035081ab405e305a305a340bae0f060683034a8200c048206ad02f280ba405c20b4b04c440ba60f06024103568060c0d2a068f013683324055e02cd01f581aac051b081b02004021603060783039681a0c0d2a0803012f81aac0bd6081b020080214048202830356809b41592068e8042c1aac103605eb039681a0c10060713038b80a34052200850443801940b22068f017080bdc11b207af057e800e205b3018303c181a0c0d32067b037e81a2c11ca0b4d03478019405a7026d00afc247401090053833d81a64155e069b006b81cb40d260695004d81a0c10060713037e81a2c06c6035701a58014c0d4a006d00af81a7c05c6041d02438293c11ca0449017a815140a9207f503f881ec40d3a0197012f81aac00fe05eb050d8289c0f7e02a982e88022a00ff069d034c801fa04bf0713038b81db4160601698148802da02bf068301b181a940696035d01ab80d940e5a069b038981c540e2e018d00e68107c02be005100fc807a403be06a105f981a740f06025f005b80a44057e024103568167c02d202cd0581808440aaa096705ee405a60d56081b00b44097e0f0606a10352819ec0dfa074b03b681aac0bd6058d00b481ab4058a026701158090411ba02c30109826c4120e05da80b4c1a840d56058d02f58107c0d060803034c819ec0dfa068b053d822140b3e0a4703f081fd4109205c901ed8220c147e086505ea812ec0f42042f017a4057e0d4a018d039681c4c0cf606fd038b80a2c048e00bb00b48221c016e074b03a381d140eda06ab02c8817ac02be01f900f481a84048206ad04428167c148e05c901ed8097c05d1024180c680b1402eb026701404057e0d4a018d00af81ab4058a08f480afc1aac0d4a018d033d81bf414f6088502cf8215c0bb6069d010982a640482015f0169805d411ee05c880eac1aac0d4a018d033d81bf403be0225011e80904058a06ad053d8221410ae05db010981a72039b06a500c681cb40e320713038a819ec0dfa071703518077c044a005101458091c017601d5011e82bec110e00b700e680b6405a602c5035581d1c055206ad02c8817240b8a0885012f80fc405d305e3016dc09bc0505006d834a81a0c06c606a501a580d7406ca00d7039681c4c0e2a06fd038b8136409c204f3035180c640d4200510123802ec019e0887005b82844054a074b0355801b40d3e026900c6823a40d3a020f016ac215c1689006d835581a540d06034b01ab81a4c01ae0803038a819ec0dfa071701718121c14aa02f5003681fd4018e0a7b0153c0a9c0d5900ff834d8035c0e5a0693034181a5410060715037e81a2c093a054b02f7803fc0fea07b102c380b540d39) (ReplayFast.packedGroup 3 0x5b60e26067b037e81c5c0d160a4900668245c008e069f034e81aac0d22018303c181db40e5a00b7014880afc02da049b035280b340422025f01208066c05720555035681a840bca04e1056e405b60d060803034c819ec0dfa068b05a682a5c0d1e09ab0664404a60d2a069b034181274014200c9854b825420143069b02a581a0c093a0803034c81c640e260715033d81bf40d16036501b180d740d4a0077034e821440f62097f054f80bd40d4204d9027980b8c0f4a06a3002881a7c088e0225012380704031a040d043e8027c11d201bb016281aac041e06ad040d801ee0b220a2c803bc1a940d36054b024e81c640e260715016381a7c083a0acb05388111c09e606a10094801440412))
def a21 : List (Nat × Nat) := [(35,0xf9078032416a0a004401c408003000c804c020009), (41,0x3e41e00b605a028411008402401000700350180064026010), (50,0x1f20b6042012008003800c804c020009), (54,0x3e41b20c905b02d014208804381c408003801a8064026010), (56,0x8c83500b805802a8148088014), (59,0xf90788380130091044021c09a04801c0080032013), (60,0x1fc0f907a03c01c00d8064830416a08703c01c409e04d01b80c0040013), (61,0x7f83f41f20ec06e02f00f8075), (63,0x1c80d40660314108013), (66,0x7c83c01680a8050022010e071034018409e04d02000e006e03501800a4026010), (76,0x3d01780b805a825011a034), (80,0x7c83c41820a1044021c0e204801c0064026010), (99,0x10007f83e41b00d706a830416a078), (100,0x1f20f106803041700a00488220080010), (102,0x3341920b00500244110010), (103,0x2000f907602fc1780b504f02700f8013), (127,0x7c83c416c0b4054022010e07102401000700350180064026010), (148,0x7c83c417008804381c409004001c0064026010), (150,0x13607f830417e0b605700e0052013), (175,0x7802a00e206e03601a00a003801800a404c024), (180,0xb882d007803801a80c8048014), (182,0x3e41e00c906103041700b0050024411007102000e006002900c804c020009), (186,0x17007802000fe071036014009e030), (230,0xf907803801b00d606082d014209e04e02600e204f01c00dc06a0300148080032013), (231,0x26c0ff07c82d816a0b002000e0052013), (234,0x5802000f907a038017809e04e01f00e20570278080032013), (277,0xde068033c18c08e03f81c40de04e), (286,0x3e41c00d9067032413004d01c0080032013), (288,0xb803c00fe071036018409e030), (303,0x7802d00fa07103401840a003801a80c0048013), (307,0x1a00cf06302380fe07103781840be04e), (309,0x2980f907a03c01d80cc06081b00c2050026811002600c), (321,0x9783c00e206e03601a00a0030), (326,0x4001fa0c105f02c0140040), (329,0xfe04081c40c2013), (339,0xfe03b815c06e013), (340,0x4001fa0fb07c83b01cc0e405e02ec10e07c), (361,0xf005401c40d8068028013c07003001780a404c024), (362,0x3f41f20f406e033418207c), (365,0x17007803bc0e206c034014009e030), (372,0x2e010007802d81680b005702800e206102781340800380180098048013), (376,0x7f83f41f20e806c03540f0077)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x8dd011781ab40b3e05c502f08164c172900d7834d81c4c0e2a029d0123809fc00a2025b02aa8077c149e05c1035181a7c0b3e02410356402de0d4a0713038a8083a00c7019703c181a6c09c2058d04728112404fe0411014c809aa009306ab03528065c0f0606990345809a40092088f03508163403aa06a3003181ab411ea08dd00fc8084c0b8a096505a2801960b360b928031c1aac0d4a067b037e822140b3e05db02e28084c03f20a988024c1aac0e260715033d81bf4053a0247012080a04199200510356809bc0d1e01e9044282dec143606a08004c1e0c0eb20683040180b740d32067b037e81a2c149208b1017b8252411b2069f024e8126c094207f103d781a9400b602d7000480124053a02410140833240d5a026f03478017e07ca03868024c1aac0bd606a503c181c740cf606fd044781a840b1a05d50109823741532023f03568077c045e0a7b035180fa4062203428004c1a9405ae005b03c181d640e26067b037e81c5c0d16076b0108823740d5a05e50004809a4009208ab004f82a64044a022f0350807e40d46041f02cf8134409960bc50255812b406260311034881efc0732072d01ed8220c016e088502e980afc0575004983ac80a74049a028106648044404de068f008180e1a0013005b00248252c0476010305414001e0d360683033d81a64155e02dd034a8035c01360007000480192000f0683016e81a6c01ae0757034a8200c0d3206f5038e81bdc0e36067b037e81a2c0d0e000701ae813c4079a0b57019b8018c149200cd056781aac0f42005f034f81a74093a049b03c080bdc0d4a07f101668084407fa08dd005dc17940d5900658341819ec0d320aaf016e81a540136069b006b8200c0e260715037e81c5c00ca03bb0094805b406ca036301ab80d74069606a50104806f40d3a07b1017a80b8c0f4a069f00c6807ec0d4201e900288091c0176009f0355817ac1036085702018046407ae0691044381efc054a0afc80fdc138417e501bd834181a6c01ae069501dd804a4041206a504018065c037a069f01718107405ea07f503f8809b4059a02110118808ec044e01fb00ef81ab40d46031305ec408c60eae0713038a80a74048e0b030028807ec11c90227835280844059a01970455808ec0462022700fd81a8c04e7031305d7409b60d4a0197034a80eec0e260715033d81bf40d5605eb020180f84150a06ad035080b14041f01e904498223a037b06a500cb81e0c0d2a03bb03ab81a6c0d32067b037e81a2c037a02c70355815140a9205eb040d8100c07c203d7035681efc058a08dd05138084c17090209835281a5407760757040181244090e04a1034e81a7c0f06026900de81aac0bd6081b020180f8407c606ad0162823d416ba01f900f4816ac0b8a01c182c681a82037b0783035281a54077607570389819ec0dfa071701668084411ba06ad02d08179407c2040303a58204c103207bf034882c940e5a00b70137806ee0522028080b6c1d5c0d060695040181a6402d9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x2c7047280b5c0a8a0549013f802dc051602c103508014403f201df035182f54106a004903b58084411ba0967045781ab200930699033d81bf40d1606ab02c682f820013078303ac81a6c0d0602dd00048018406c6035701fb80d74069603f901fd80fd4014206a5016b8065c016e06a102708035c009201df008181a8c031b041f05f9401260d3606a500cb802dc0d4204e103c181c4c0e2a0051011d80a2c0422027f0024804a60aaa0a4f034f4040e0d06078303528065c0d3600b703508138401ae080300ef81a8c083e0103034f8121c05ea08e5022481fd40e22027f02088018c05320b7703554040e0d4a0197005b81a8409c201f900ef81a8c12ca0783034c819ec0dfa068b0024808441156) (ReplayFast.packedGroup 2 0x5b806681e0c0eb202cf003b8016c0d4a008d024d833ec0e22044904c380a040822021b006bc0a6402b9007783b580b3c0f060759034d80444052a0281032a833ec00ed0061807d803cc080a03bb0349401460d0602e3034f8060c0f4a07a1016f81e0c0eb2069b034c81c4c0e2a068b003080d8c06ae03f701ae80fe407f600a1017681a9404d2))))
def a22 : List (Nat × Nat) := [(3,0x3e4108048020004c020009), (4,0x1f20c1047021c0e204d024010407002900c804c020009), (36,0x4001f20f207583981aa0bc04f02700f8013), (40,0x3e41820a1047822010e07102681200820380148064026010), (45,0x3e41b00d506483181820b0050024411008703e81c40dc050026812008203e01c0064026010), (47,0x7f83b81820b005782a811c02e), (48,0x2000f906082f01600a002080fc05e013), (49,0x3f41f20f007603541a00cc0630304110080038818409a04801800a402600c), (50,0x7e83e41ee0ed073035c1840a2), (91,0x1c009804001540a004d01c0080032013), (93,0x10107c83040fc013), (107,0xb883300d805c028013408800c), (148,0x1f20d806482441100870348138090013), (182,0x1f20f006482e0140088038810007002900c804c020009), (198,0xd806b835419a0c9048822010e048), (221,0x9a83c010007103701b00a0030), (224,0xfd07c83d40a8013), (253,0x7c835419a0c90630244110048), (275,0x16007c838018c0b704381fc0fa0710268080032013), (313,0x7c83781b00d706302dc10e056)]
def s23 := carry4 6 s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits4 (runProg 6 (evenMask 34) (s22,get4 s22 0) p22).1 a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step22 {f : Nat → Bool} (h : Good4 f s22) : Good4 f s23 := splice4 h ok22

theorem allReplay {f : Nat → Bool} (h : Good4 f s0) : Good4 f s23 := by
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
  have h22 := step21 h21
  have h23 := step22 h22
  exact h23

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1697 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1697 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1697 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1697 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1697 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1697 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1697 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1697 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1697 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1697 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1697 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1697 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1697 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1697 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1697 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1697 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1697 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1697 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1697 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1697 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1697 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1697 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1697 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1697 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1697 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1697 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1697 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1697 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1697 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1697 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<1697 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<1697 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<1697 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<1697 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<1697 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<1697 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<1697 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<1697 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<1697 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<1697 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<1697 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<1697 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<1697 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<1697 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<1697 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<1697 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<1697 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<1697 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<1697 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<1697 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<1697 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<1697 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<1697 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<1697 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<1697 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<1697 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<1697 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<1697 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<1697 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<1697 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<1697 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 64, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<1697 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg62 : ∀ i : Fin 64, outRef (3968+i.val)%2≠0 → outRef (3968+i.val)/2<1697 ∧ newAt (outRef (3968+i.val)/2)=(3968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg63 : ∀ i : Fin 64, outRef (4032+i.val)%2≠0 → outRef (4032+i.val)/2<1697 ∧ newAt (outRef (4032+i.val)/2)=(4032+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg64 : ∀ i : Fin 64, outRef (4096+i.val)%2≠0 → outRef (4096+i.val)/2<1697 ∧ newAt (outRef (4096+i.val)/2)=(4096+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg65 : ∀ i : Fin 64, outRef (4160+i.val)%2≠0 → outRef (4160+i.val)/2<1697 ∧ newAt (outRef (4160+i.val)/2)=(4160+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg66 : ∀ i : Fin 64, outRef (4224+i.val)%2≠0 → outRef (4224+i.val)/2<1697 ∧ newAt (outRef (4224+i.val)/2)=(4224+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg67 : ∀ i : Fin 64, outRef (4288+i.val)%2≠0 → outRef (4288+i.val)/2<1697 ∧ newAt (outRef (4288+i.val)/2)=(4288+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg68 : ∀ i : Fin 64, outRef (4352+i.val)%2≠0 → outRef (4352+i.val)/2<1697 ∧ newAt (outRef (4352+i.val)/2)=(4352+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg69 : ∀ i : Fin 64, outRef (4416+i.val)%2≠0 → outRef (4416+i.val)/2<1697 ∧ newAt (outRef (4416+i.val)/2)=(4416+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg70 : ∀ i : Fin 64, outRef (4480+i.val)%2≠0 → outRef (4480+i.val)/2<1697 ∧ newAt (outRef (4480+i.val)/2)=(4480+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg71 : ∀ i : Fin 64, outRef (4544+i.val)%2≠0 → outRef (4544+i.val)/2<1697 ∧ newAt (outRef (4544+i.val)/2)=(4544+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg72 : ∀ i : Fin 64, outRef (4608+i.val)%2≠0 → outRef (4608+i.val)/2<1697 ∧ newAt (outRef (4608+i.val)/2)=(4608+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg73 : ∀ i : Fin 64, outRef (4672+i.val)%2≠0 → outRef (4672+i.val)/2<1697 ∧ newAt (outRef (4672+i.val)/2)=(4672+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg74 : ∀ i : Fin 64, outRef (4736+i.val)%2≠0 → outRef (4736+i.val)/2<1697 ∧ newAt (outRef (4736+i.val)/2)=(4736+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg75 : ∀ i : Fin 64, outRef (4800+i.val)%2≠0 → outRef (4800+i.val)/2<1697 ∧ newAt (outRef (4800+i.val)/2)=(4800+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg76 : ∀ i : Fin 64, outRef (4864+i.val)%2≠0 → outRef (4864+i.val)/2<1697 ∧ newAt (outRef (4864+i.val)/2)=(4864+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg77 : ∀ i : Fin 64, outRef (4928+i.val)%2≠0 → outRef (4928+i.val)/2<1697 ∧ newAt (outRef (4928+i.val)/2)=(4928+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg78 : ∀ i : Fin 64, outRef (4992+i.val)%2≠0 → outRef (4992+i.val)/2<1697 ∧ newAt (outRef (4992+i.val)/2)=(4992+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg79 : ∀ i : Fin 64, outRef (5056+i.val)%2≠0 → outRef (5056+i.val)/2<1697 ∧ newAt (outRef (5056+i.val)/2)=(5056+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg80 : ∀ i : Fin 64, outRef (5120+i.val)%2≠0 → outRef (5120+i.val)/2<1697 ∧ newAt (outRef (5120+i.val)/2)=(5120+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg81 : ∀ i : Fin 64, outRef (5184+i.val)%2≠0 → outRef (5184+i.val)/2<1697 ∧ newAt (outRef (5184+i.val)/2)=(5184+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg82 : ∀ i : Fin 64, outRef (5248+i.val)%2≠0 → outRef (5248+i.val)/2<1697 ∧ newAt (outRef (5248+i.val)/2)=(5248+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg83 : ∀ i : Fin 64, outRef (5312+i.val)%2≠0 → outRef (5312+i.val)/2<1697 ∧ newAt (outRef (5312+i.val)/2)=(5312+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg84 : ∀ i : Fin 64, outRef (5376+i.val)%2≠0 → outRef (5376+i.val)/2<1697 ∧ newAt (outRef (5376+i.val)/2)=(5376+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg85 : ∀ i : Fin 64, outRef (5440+i.val)%2≠0 → outRef (5440+i.val)/2<1697 ∧ newAt (outRef (5440+i.val)/2)=(5440+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg86 : ∀ i : Fin 64, outRef (5504+i.val)%2≠0 → outRef (5504+i.val)/2<1697 ∧ newAt (outRef (5504+i.val)/2)=(5504+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg87 : ∀ i : Fin 64, outRef (5568+i.val)%2≠0 → outRef (5568+i.val)/2<1697 ∧ newAt (outRef (5568+i.val)/2)=(5568+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg88 : ∀ i : Fin 64, outRef (5632+i.val)%2≠0 → outRef (5632+i.val)/2<1697 ∧ newAt (outRef (5632+i.val)/2)=(5632+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg89 : ∀ i : Fin 64, outRef (5696+i.val)%2≠0 → outRef (5696+i.val)/2<1697 ∧ newAt (outRef (5696+i.val)/2)=(5696+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg90 : ∀ i : Fin 64, outRef (5760+i.val)%2≠0 → outRef (5760+i.val)/2<1697 ∧ newAt (outRef (5760+i.val)/2)=(5760+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg91 : ∀ i : Fin 64, outRef (5824+i.val)%2≠0 → outRef (5824+i.val)/2<1697 ∧ newAt (outRef (5824+i.val)/2)=(5824+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg92 : ∀ i : Fin 64, outRef (5888+i.val)%2≠0 → outRef (5888+i.val)/2<1697 ∧ newAt (outRef (5888+i.val)/2)=(5888+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg93 : ∀ i : Fin 64, outRef (5952+i.val)%2≠0 → outRef (5952+i.val)/2<1697 ∧ newAt (outRef (5952+i.val)/2)=(5952+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg94 : ∀ i : Fin 64, outRef (6016+i.val)%2≠0 → outRef (6016+i.val)/2<1697 ∧ newAt (outRef (6016+i.val)/2)=(6016+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg95 : ∀ i : Fin 64, outRef (6080+i.val)%2≠0 → outRef (6080+i.val)/2<1697 ∧ newAt (outRef (6080+i.val)/2)=(6080+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg96 : ∀ i : Fin 64, outRef (6144+i.val)%2≠0 → outRef (6144+i.val)/2<1697 ∧ newAt (outRef (6144+i.val)/2)=(6144+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg97 : ∀ i : Fin 64, outRef (6208+i.val)%2≠0 → outRef (6208+i.val)/2<1697 ∧ newAt (outRef (6208+i.val)/2)=(6208+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg98 : ∀ i : Fin 64, outRef (6272+i.val)%2≠0 → outRef (6272+i.val)/2<1697 ∧ newAt (outRef (6272+i.val)/2)=(6272+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg99 : ∀ i : Fin 64, outRef (6336+i.val)%2≠0 → outRef (6336+i.val)/2<1697 ∧ newAt (outRef (6336+i.val)/2)=(6336+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg100 : ∀ i : Fin 64, outRef (6400+i.val)%2≠0 → outRef (6400+i.val)/2<1697 ∧ newAt (outRef (6400+i.val)/2)=(6400+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg101 : ∀ i : Fin 64, outRef (6464+i.val)%2≠0 → outRef (6464+i.val)/2<1697 ∧ newAt (outRef (6464+i.val)/2)=(6464+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg102 : ∀ i : Fin 64, outRef (6528+i.val)%2≠0 → outRef (6528+i.val)/2<1697 ∧ newAt (outRef (6528+i.val)/2)=(6528+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg103 : ∀ i : Fin 64, outRef (6592+i.val)%2≠0 → outRef (6592+i.val)/2<1697 ∧ newAt (outRef (6592+i.val)/2)=(6592+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg104 : ∀ i : Fin 64, outRef (6656+i.val)%2≠0 → outRef (6656+i.val)/2<1697 ∧ newAt (outRef (6656+i.val)/2)=(6656+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg105 : ∀ i : Fin 64, outRef (6720+i.val)%2≠0 → outRef (6720+i.val)/2<1697 ∧ newAt (outRef (6720+i.val)/2)=(6720+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg106 : ∀ i : Fin 64, outRef (6784+i.val)%2≠0 → outRef (6784+i.val)/2<1697 ∧ newAt (outRef (6784+i.val)/2)=(6784+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg107 : ∀ i : Fin 64, outRef (6848+i.val)%2≠0 → outRef (6848+i.val)/2<1697 ∧ newAt (outRef (6848+i.val)/2)=(6848+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg108 : ∀ i : Fin 64, outRef (6912+i.val)%2≠0 → outRef (6912+i.val)/2<1697 ∧ newAt (outRef (6912+i.val)/2)=(6912+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg109 : ∀ i : Fin 64, outRef (6976+i.val)%2≠0 → outRef (6976+i.val)/2<1697 ∧ newAt (outRef (6976+i.val)/2)=(6976+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg110 : ∀ i : Fin 64, outRef (7040+i.val)%2≠0 → outRef (7040+i.val)/2<1697 ∧ newAt (outRef (7040+i.val)/2)=(7040+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg111 : ∀ i : Fin 64, outRef (7104+i.val)%2≠0 → outRef (7104+i.val)/2<1697 ∧ newAt (outRef (7104+i.val)/2)=(7104+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg112 : ∀ i : Fin 64, outRef (7168+i.val)%2≠0 → outRef (7168+i.val)/2<1697 ∧ newAt (outRef (7168+i.val)/2)=(7168+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg113 : ∀ i : Fin 64, outRef (7232+i.val)%2≠0 → outRef (7232+i.val)/2<1697 ∧ newAt (outRef (7232+i.val)/2)=(7232+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg114 : ∀ i : Fin 64, outRef (7296+i.val)%2≠0 → outRef (7296+i.val)/2<1697 ∧ newAt (outRef (7296+i.val)/2)=(7296+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg115 : ∀ i : Fin 64, outRef (7360+i.val)%2≠0 → outRef (7360+i.val)/2<1697 ∧ newAt (outRef (7360+i.val)/2)=(7360+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg116 : ∀ i : Fin 64, outRef (7424+i.val)%2≠0 → outRef (7424+i.val)/2<1697 ∧ newAt (outRef (7424+i.val)/2)=(7424+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg117 : ∀ i : Fin 64, outRef (7488+i.val)%2≠0 → outRef (7488+i.val)/2<1697 ∧ newAt (outRef (7488+i.val)/2)=(7488+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg118 : ∀ i : Fin 64, outRef (7552+i.val)%2≠0 → outRef (7552+i.val)/2<1697 ∧ newAt (outRef (7552+i.val)/2)=(7552+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg119 : ∀ i : Fin 64, outRef (7616+i.val)%2≠0 → outRef (7616+i.val)/2<1697 ∧ newAt (outRef (7616+i.val)/2)=(7616+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg120 : ∀ i : Fin 64, outRef (7680+i.val)%2≠0 → outRef (7680+i.val)/2<1697 ∧ newAt (outRef (7680+i.val)/2)=(7680+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg121 : ∀ i : Fin 64, outRef (7744+i.val)%2≠0 → outRef (7744+i.val)/2<1697 ∧ newAt (outRef (7744+i.val)/2)=(7744+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg122 : ∀ i : Fin 64, outRef (7808+i.val)%2≠0 → outRef (7808+i.val)/2<1697 ∧ newAt (outRef (7808+i.val)/2)=(7808+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg123 : ∀ i : Fin 64, outRef (7872+i.val)%2≠0 → outRef (7872+i.val)/2<1697 ∧ newAt (outRef (7872+i.val)/2)=(7872+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg124 : ∀ i : Fin 64, outRef (7936+i.val)%2≠0 → outRef (7936+i.val)/2<1697 ∧ newAt (outRef (7936+i.val)/2)=(7936+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg125 : ∀ i : Fin 64, outRef (8000+i.val)%2≠0 → outRef (8000+i.val)/2<1697 ∧ newAt (outRef (8000+i.val)/2)=(8000+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg126 : ∀ i : Fin 64, outRef (8064+i.val)%2≠0 → outRef (8064+i.val)/2<1697 ∧ newAt (outRef (8064+i.val)/2)=(8064+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg127 : ∀ i : Fin 64, outRef (8128+i.val)%2≠0 → outRef (8128+i.val)/2<1697 ∧ newAt (outRef (8128+i.val)/2)=(8128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg128 : ∀ i : Fin 64, outRef (8192+i.val)%2≠0 → outRef (8192+i.val)/2<1697 ∧ newAt (outRef (8192+i.val)/2)=(8192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg129 : ∀ i : Fin 64, outRef (8256+i.val)%2≠0 → outRef (8256+i.val)/2<1697 ∧ newAt (outRef (8256+i.val)/2)=(8256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg130 : ∀ i : Fin 64, outRef (8320+i.val)%2≠0 → outRef (8320+i.val)/2<1697 ∧ newAt (outRef (8320+i.val)/2)=(8320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg131 : ∀ i : Fin 64, outRef (8384+i.val)%2≠0 → outRef (8384+i.val)/2<1697 ∧ newAt (outRef (8384+i.val)/2)=(8384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg132 : ∀ i : Fin 64, outRef (8448+i.val)%2≠0 → outRef (8448+i.val)/2<1697 ∧ newAt (outRef (8448+i.val)/2)=(8448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg133 : ∀ i : Fin 64, outRef (8512+i.val)%2≠0 → outRef (8512+i.val)/2<1697 ∧ newAt (outRef (8512+i.val)/2)=(8512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg134 : ∀ i : Fin 64, outRef (8576+i.val)%2≠0 → outRef (8576+i.val)/2<1697 ∧ newAt (outRef (8576+i.val)/2)=(8576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg135 : ∀ i : Fin 64, outRef (8640+i.val)%2≠0 → outRef (8640+i.val)/2<1697 ∧ newAt (outRef (8640+i.val)/2)=(8640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg136 : ∀ i : Fin 64, outRef (8704+i.val)%2≠0 → outRef (8704+i.val)/2<1697 ∧ newAt (outRef (8704+i.val)/2)=(8704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg137 : ∀ i : Fin 64, outRef (8768+i.val)%2≠0 → outRef (8768+i.val)/2<1697 ∧ newAt (outRef (8768+i.val)/2)=(8768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg138 : ∀ i : Fin 64, outRef (8832+i.val)%2≠0 → outRef (8832+i.val)/2<1697 ∧ newAt (outRef (8832+i.val)/2)=(8832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg139 : ∀ i : Fin 64, outRef (8896+i.val)%2≠0 → outRef (8896+i.val)/2<1697 ∧ newAt (outRef (8896+i.val)/2)=(8896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg140 : ∀ i : Fin 64, outRef (8960+i.val)%2≠0 → outRef (8960+i.val)/2<1697 ∧ newAt (outRef (8960+i.val)/2)=(8960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg141 : ∀ i : Fin 64, outRef (9024+i.val)%2≠0 → outRef (9024+i.val)/2<1697 ∧ newAt (outRef (9024+i.val)/2)=(9024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg142 : ∀ i : Fin 64, outRef (9088+i.val)%2≠0 → outRef (9088+i.val)/2<1697 ∧ newAt (outRef (9088+i.val)/2)=(9088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg143 : ∀ i : Fin 64, outRef (9152+i.val)%2≠0 → outRef (9152+i.val)/2<1697 ∧ newAt (outRef (9152+i.val)/2)=(9152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg144 : ∀ i : Fin 64, outRef (9216+i.val)%2≠0 → outRef (9216+i.val)/2<1697 ∧ newAt (outRef (9216+i.val)/2)=(9216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg145 : ∀ i : Fin 64, outRef (9280+i.val)%2≠0 → outRef (9280+i.val)/2<1697 ∧ newAt (outRef (9280+i.val)/2)=(9280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg146 : ∀ i : Fin 64, outRef (9344+i.val)%2≠0 → outRef (9344+i.val)/2<1697 ∧ newAt (outRef (9344+i.val)/2)=(9344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg147 : ∀ i : Fin 64, outRef (9408+i.val)%2≠0 → outRef (9408+i.val)/2<1697 ∧ newAt (outRef (9408+i.val)/2)=(9408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg148 : ∀ i : Fin 64, outRef (9472+i.val)%2≠0 → outRef (9472+i.val)/2<1697 ∧ newAt (outRef (9472+i.val)/2)=(9472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg149 : ∀ i : Fin 64, outRef (9536+i.val)%2≠0 → outRef (9536+i.val)/2<1697 ∧ newAt (outRef (9536+i.val)/2)=(9536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg150 : ∀ i : Fin 64, outRef (9600+i.val)%2≠0 → outRef (9600+i.val)/2<1697 ∧ newAt (outRef (9600+i.val)/2)=(9600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg151 : ∀ i : Fin 64, outRef (9664+i.val)%2≠0 → outRef (9664+i.val)/2<1697 ∧ newAt (outRef (9664+i.val)/2)=(9664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg152 : ∀ i : Fin 64, outRef (9728+i.val)%2≠0 → outRef (9728+i.val)/2<1697 ∧ newAt (outRef (9728+i.val)/2)=(9728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg153 : ∀ i : Fin 64, outRef (9792+i.val)%2≠0 → outRef (9792+i.val)/2<1697 ∧ newAt (outRef (9792+i.val)/2)=(9792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg154 : ∀ i : Fin 64, outRef (9856+i.val)%2≠0 → outRef (9856+i.val)/2<1697 ∧ newAt (outRef (9856+i.val)/2)=(9856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg155 : ∀ i : Fin 64, outRef (9920+i.val)%2≠0 → outRef (9920+i.val)/2<1697 ∧ newAt (outRef (9920+i.val)/2)=(9920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg156 : ∀ i : Fin 64, outRef (9984+i.val)%2≠0 → outRef (9984+i.val)/2<1697 ∧ newAt (outRef (9984+i.val)/2)=(9984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg157 : ∀ i : Fin 64, outRef (10048+i.val)%2≠0 → outRef (10048+i.val)/2<1697 ∧ newAt (outRef (10048+i.val)/2)=(10048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg158 : ∀ i : Fin 64, outRef (10112+i.val)%2≠0 → outRef (10112+i.val)/2<1697 ∧ newAt (outRef (10112+i.val)/2)=(10112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg159 : ∀ i : Fin 64, outRef (10176+i.val)%2≠0 → outRef (10176+i.val)/2<1697 ∧ newAt (outRef (10176+i.val)/2)=(10176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg160 : ∀ i : Fin 64, outRef (10240+i.val)%2≠0 → outRef (10240+i.val)/2<1697 ∧ newAt (outRef (10240+i.val)/2)=(10240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg161 : ∀ i : Fin 64, outRef (10304+i.val)%2≠0 → outRef (10304+i.val)/2<1697 ∧ newAt (outRef (10304+i.val)/2)=(10304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg162 : ∀ i : Fin 64, outRef (10368+i.val)%2≠0 → outRef (10368+i.val)/2<1697 ∧ newAt (outRef (10368+i.val)/2)=(10368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg163 : ∀ i : Fin 64, outRef (10432+i.val)%2≠0 → outRef (10432+i.val)/2<1697 ∧ newAt (outRef (10432+i.val)/2)=(10432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg164 : ∀ i : Fin 64, outRef (10496+i.val)%2≠0 → outRef (10496+i.val)/2<1697 ∧ newAt (outRef (10496+i.val)/2)=(10496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg165 : ∀ i : Fin 64, outRef (10560+i.val)%2≠0 → outRef (10560+i.val)/2<1697 ∧ newAt (outRef (10560+i.val)/2)=(10560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg166 : ∀ i : Fin 64, outRef (10624+i.val)%2≠0 → outRef (10624+i.val)/2<1697 ∧ newAt (outRef (10624+i.val)/2)=(10624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg167 : ∀ i : Fin 64, outRef (10688+i.val)%2≠0 → outRef (10688+i.val)/2<1697 ∧ newAt (outRef (10688+i.val)/2)=(10688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg168 : ∀ i : Fin 64, outRef (10752+i.val)%2≠0 → outRef (10752+i.val)/2<1697 ∧ newAt (outRef (10752+i.val)/2)=(10752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg169 : ∀ i : Fin 64, outRef (10816+i.val)%2≠0 → outRef (10816+i.val)/2<1697 ∧ newAt (outRef (10816+i.val)/2)=(10816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg170 : ∀ i : Fin 64, outRef (10880+i.val)%2≠0 → outRef (10880+i.val)/2<1697 ∧ newAt (outRef (10880+i.val)/2)=(10880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg171 : ∀ i : Fin 64, outRef (10944+i.val)%2≠0 → outRef (10944+i.val)/2<1697 ∧ newAt (outRef (10944+i.val)/2)=(10944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg172 : ∀ i : Fin 64, outRef (11008+i.val)%2≠0 → outRef (11008+i.val)/2<1697 ∧ newAt (outRef (11008+i.val)/2)=(11008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg173 : ∀ i : Fin 64, outRef (11072+i.val)%2≠0 → outRef (11072+i.val)/2<1697 ∧ newAt (outRef (11072+i.val)/2)=(11072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg174 : ∀ i : Fin 64, outRef (11136+i.val)%2≠0 → outRef (11136+i.val)/2<1697 ∧ newAt (outRef (11136+i.val)/2)=(11136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg175 : ∀ i : Fin 64, outRef (11200+i.val)%2≠0 → outRef (11200+i.val)/2<1697 ∧ newAt (outRef (11200+i.val)/2)=(11200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg176 : ∀ i : Fin 64, outRef (11264+i.val)%2≠0 → outRef (11264+i.val)/2<1697 ∧ newAt (outRef (11264+i.val)/2)=(11264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg177 : ∀ i : Fin 64, outRef (11328+i.val)%2≠0 → outRef (11328+i.val)/2<1697 ∧ newAt (outRef (11328+i.val)/2)=(11328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg178 : ∀ i : Fin 64, outRef (11392+i.val)%2≠0 → outRef (11392+i.val)/2<1697 ∧ newAt (outRef (11392+i.val)/2)=(11392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg179 : ∀ i : Fin 64, outRef (11456+i.val)%2≠0 → outRef (11456+i.val)/2<1697 ∧ newAt (outRef (11456+i.val)/2)=(11456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg180 : ∀ i : Fin 64, outRef (11520+i.val)%2≠0 → outRef (11520+i.val)/2<1697 ∧ newAt (outRef (11520+i.val)/2)=(11520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg181 : ∀ i : Fin 64, outRef (11584+i.val)%2≠0 → outRef (11584+i.val)/2<1697 ∧ newAt (outRef (11584+i.val)/2)=(11584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg182 : ∀ i : Fin 64, outRef (11648+i.val)%2≠0 → outRef (11648+i.val)/2<1697 ∧ newAt (outRef (11648+i.val)/2)=(11648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg183 : ∀ i : Fin 64, outRef (11712+i.val)%2≠0 → outRef (11712+i.val)/2<1697 ∧ newAt (outRef (11712+i.val)/2)=(11712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg184 : ∀ i : Fin 53, outRef (11776+i.val)%2≠0 → outRef (11776+i.val)/2<1697 ∧ newAt (outRef (11776+i.val)/2)=(11776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<11829) : outRef i%2≠0 → outRef i/2<1697 ∧ newAt (outRef i/2)=i := by
  by_cases he0_92 : i<5888
  · by_cases he0_46 : i<2944
    · by_cases he0_23 : i<1472
      · by_cases he0_11 : i<704
        · by_cases he0_5 : i<320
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
              · by_cases he3_4 : i<256
                · have h := routePg3 ⟨i-192,by omega⟩
                  rw [show 192+(i-192)=i by omega] at h
                  exact h
                · have h := routePg4 ⟨i-256,by omega⟩
                  rw [show 256+(i-256)=i by omega] at h
                  exact h
          · by_cases he5_8 : i<512
            · by_cases he5_6 : i<384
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
            · by_cases he8_9 : i<576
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
        · by_cases he11_17 : i<1088
          · by_cases he11_14 : i<896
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
            · by_cases he14_15 : i<960
              · have h := routePg14 ⟨i-896,by omega⟩
                rw [show 896+(i-896)=i by omega] at h
                exact h
              · by_cases he15_16 : i<1024
                · have h := routePg15 ⟨i-960,by omega⟩
                  rw [show 960+(i-960)=i by omega] at h
                  exact h
                · have h := routePg16 ⟨i-1024,by omega⟩
                  rw [show 1024+(i-1024)=i by omega] at h
                  exact h
          · by_cases he17_20 : i<1280
            · by_cases he17_18 : i<1152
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
            · by_cases he20_21 : i<1344
              · have h := routePg20 ⟨i-1280,by omega⟩
                rw [show 1280+(i-1280)=i by omega] at h
                exact h
              · by_cases he21_22 : i<1408
                · have h := routePg21 ⟨i-1344,by omega⟩
                  rw [show 1344+(i-1344)=i by omega] at h
                  exact h
                · have h := routePg22 ⟨i-1408,by omega⟩
                  rw [show 1408+(i-1408)=i by omega] at h
                  exact h
      · by_cases he23_34 : i<2176
        · by_cases he23_28 : i<1792
          · by_cases he23_25 : i<1600
            · by_cases he23_24 : i<1536
              · have h := routePg23 ⟨i-1472,by omega⟩
                rw [show 1472+(i-1472)=i by omega] at h
                exact h
              · have h := routePg24 ⟨i-1536,by omega⟩
                rw [show 1536+(i-1536)=i by omega] at h
                exact h
            · by_cases he25_26 : i<1664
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
          · by_cases he28_31 : i<1984
            · by_cases he28_29 : i<1856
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
        · by_cases he34_40 : i<2560
          · by_cases he34_37 : i<2368
            · by_cases he34_35 : i<2240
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
            · by_cases he37_38 : i<2432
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
          · by_cases he40_43 : i<2752
            · by_cases he40_41 : i<2624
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
            · by_cases he43_44 : i<2816
              · have h := routePg43 ⟨i-2752,by omega⟩
                rw [show 2752+(i-2752)=i by omega] at h
                exact h
              · by_cases he44_45 : i<2880
                · have h := routePg44 ⟨i-2816,by omega⟩
                  rw [show 2816+(i-2816)=i by omega] at h
                  exact h
                · have h := routePg45 ⟨i-2880,by omega⟩
                  rw [show 2880+(i-2880)=i by omega] at h
                  exact h
    · by_cases he46_69 : i<4416
      · by_cases he46_57 : i<3648
        · by_cases he46_51 : i<3264
          · by_cases he46_48 : i<3072
            · by_cases he46_47 : i<3008
              · have h := routePg46 ⟨i-2944,by omega⟩
                rw [show 2944+(i-2944)=i by omega] at h
                exact h
              · have h := routePg47 ⟨i-3008,by omega⟩
                rw [show 3008+(i-3008)=i by omega] at h
                exact h
            · by_cases he48_49 : i<3136
              · have h := routePg48 ⟨i-3072,by omega⟩
                rw [show 3072+(i-3072)=i by omega] at h
                exact h
              · by_cases he49_50 : i<3200
                · have h := routePg49 ⟨i-3136,by omega⟩
                  rw [show 3136+(i-3136)=i by omega] at h
                  exact h
                · have h := routePg50 ⟨i-3200,by omega⟩
                  rw [show 3200+(i-3200)=i by omega] at h
                  exact h
          · by_cases he51_54 : i<3456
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
            · by_cases he54_55 : i<3520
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
        · by_cases he57_63 : i<4032
          · by_cases he57_60 : i<3840
            · by_cases he57_58 : i<3712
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
          · by_cases he63_66 : i<4224
            · by_cases he63_64 : i<4096
              · have h := routePg63 ⟨i-4032,by omega⟩
                rw [show 4032+(i-4032)=i by omega] at h
                exact h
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
      · by_cases he69_80 : i<5120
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
          · by_cases he74_77 : i<4928
            · by_cases he74_75 : i<4800
              · have h := routePg74 ⟨i-4736,by omega⟩
                rw [show 4736+(i-4736)=i by omega] at h
                exact h
              · by_cases he75_76 : i<4864
                · have h := routePg75 ⟨i-4800,by omega⟩
                  rw [show 4800+(i-4800)=i by omega] at h
                  exact h
                · have h := routePg76 ⟨i-4864,by omega⟩
                  rw [show 4864+(i-4864)=i by omega] at h
                  exact h
            · by_cases he77_78 : i<4992
              · have h := routePg77 ⟨i-4928,by omega⟩
                rw [show 4928+(i-4928)=i by omega] at h
                exact h
              · by_cases he78_79 : i<5056
                · have h := routePg78 ⟨i-4992,by omega⟩
                  rw [show 4992+(i-4992)=i by omega] at h
                  exact h
                · have h := routePg79 ⟨i-5056,by omega⟩
                  rw [show 5056+(i-5056)=i by omega] at h
                  exact h
        · by_cases he80_86 : i<5504
          · by_cases he80_83 : i<5312
            · by_cases he80_81 : i<5184
              · have h := routePg80 ⟨i-5120,by omega⟩
                rw [show 5120+(i-5120)=i by omega] at h
                exact h
              · by_cases he81_82 : i<5248
                · have h := routePg81 ⟨i-5184,by omega⟩
                  rw [show 5184+(i-5184)=i by omega] at h
                  exact h
                · have h := routePg82 ⟨i-5248,by omega⟩
                  rw [show 5248+(i-5248)=i by omega] at h
                  exact h
            · by_cases he83_84 : i<5376
              · have h := routePg83 ⟨i-5312,by omega⟩
                rw [show 5312+(i-5312)=i by omega] at h
                exact h
              · by_cases he84_85 : i<5440
                · have h := routePg84 ⟨i-5376,by omega⟩
                  rw [show 5376+(i-5376)=i by omega] at h
                  exact h
                · have h := routePg85 ⟨i-5440,by omega⟩
                  rw [show 5440+(i-5440)=i by omega] at h
                  exact h
          · by_cases he86_89 : i<5696
            · by_cases he86_87 : i<5568
              · have h := routePg86 ⟨i-5504,by omega⟩
                rw [show 5504+(i-5504)=i by omega] at h
                exact h
              · by_cases he87_88 : i<5632
                · have h := routePg87 ⟨i-5568,by omega⟩
                  rw [show 5568+(i-5568)=i by omega] at h
                  exact h
                · have h := routePg88 ⟨i-5632,by omega⟩
                  rw [show 5632+(i-5632)=i by omega] at h
                  exact h
            · by_cases he89_90 : i<5760
              · have h := routePg89 ⟨i-5696,by omega⟩
                rw [show 5696+(i-5696)=i by omega] at h
                exact h
              · by_cases he90_91 : i<5824
                · have h := routePg90 ⟨i-5760,by omega⟩
                  rw [show 5760+(i-5760)=i by omega] at h
                  exact h
                · have h := routePg91 ⟨i-5824,by omega⟩
                  rw [show 5824+(i-5824)=i by omega] at h
                  exact h
  · by_cases he92_138 : i<8832
    · by_cases he92_115 : i<7360
      · by_cases he92_103 : i<6592
        · by_cases he92_97 : i<6208
          · by_cases he92_94 : i<6016
            · by_cases he92_93 : i<5952
              · have h := routePg92 ⟨i-5888,by omega⟩
                rw [show 5888+(i-5888)=i by omega] at h
                exact h
              · have h := routePg93 ⟨i-5952,by omega⟩
                rw [show 5952+(i-5952)=i by omega] at h
                exact h
            · by_cases he94_95 : i<6080
              · have h := routePg94 ⟨i-6016,by omega⟩
                rw [show 6016+(i-6016)=i by omega] at h
                exact h
              · by_cases he95_96 : i<6144
                · have h := routePg95 ⟨i-6080,by omega⟩
                  rw [show 6080+(i-6080)=i by omega] at h
                  exact h
                · have h := routePg96 ⟨i-6144,by omega⟩
                  rw [show 6144+(i-6144)=i by omega] at h
                  exact h
          · by_cases he97_100 : i<6400
            · by_cases he97_98 : i<6272
              · have h := routePg97 ⟨i-6208,by omega⟩
                rw [show 6208+(i-6208)=i by omega] at h
                exact h
              · by_cases he98_99 : i<6336
                · have h := routePg98 ⟨i-6272,by omega⟩
                  rw [show 6272+(i-6272)=i by omega] at h
                  exact h
                · have h := routePg99 ⟨i-6336,by omega⟩
                  rw [show 6336+(i-6336)=i by omega] at h
                  exact h
            · by_cases he100_101 : i<6464
              · have h := routePg100 ⟨i-6400,by omega⟩
                rw [show 6400+(i-6400)=i by omega] at h
                exact h
              · by_cases he101_102 : i<6528
                · have h := routePg101 ⟨i-6464,by omega⟩
                  rw [show 6464+(i-6464)=i by omega] at h
                  exact h
                · have h := routePg102 ⟨i-6528,by omega⟩
                  rw [show 6528+(i-6528)=i by omega] at h
                  exact h
        · by_cases he103_109 : i<6976
          · by_cases he103_106 : i<6784
            · by_cases he103_104 : i<6656
              · have h := routePg103 ⟨i-6592,by omega⟩
                rw [show 6592+(i-6592)=i by omega] at h
                exact h
              · by_cases he104_105 : i<6720
                · have h := routePg104 ⟨i-6656,by omega⟩
                  rw [show 6656+(i-6656)=i by omega] at h
                  exact h
                · have h := routePg105 ⟨i-6720,by omega⟩
                  rw [show 6720+(i-6720)=i by omega] at h
                  exact h
            · by_cases he106_107 : i<6848
              · have h := routePg106 ⟨i-6784,by omega⟩
                rw [show 6784+(i-6784)=i by omega] at h
                exact h
              · by_cases he107_108 : i<6912
                · have h := routePg107 ⟨i-6848,by omega⟩
                  rw [show 6848+(i-6848)=i by omega] at h
                  exact h
                · have h := routePg108 ⟨i-6912,by omega⟩
                  rw [show 6912+(i-6912)=i by omega] at h
                  exact h
          · by_cases he109_112 : i<7168
            · by_cases he109_110 : i<7040
              · have h := routePg109 ⟨i-6976,by omega⟩
                rw [show 6976+(i-6976)=i by omega] at h
                exact h
              · by_cases he110_111 : i<7104
                · have h := routePg110 ⟨i-7040,by omega⟩
                  rw [show 7040+(i-7040)=i by omega] at h
                  exact h
                · have h := routePg111 ⟨i-7104,by omega⟩
                  rw [show 7104+(i-7104)=i by omega] at h
                  exact h
            · by_cases he112_113 : i<7232
              · have h := routePg112 ⟨i-7168,by omega⟩
                rw [show 7168+(i-7168)=i by omega] at h
                exact h
              · by_cases he113_114 : i<7296
                · have h := routePg113 ⟨i-7232,by omega⟩
                  rw [show 7232+(i-7232)=i by omega] at h
                  exact h
                · have h := routePg114 ⟨i-7296,by omega⟩
                  rw [show 7296+(i-7296)=i by omega] at h
                  exact h
      · by_cases he115_126 : i<8064
        · by_cases he115_120 : i<7680
          · by_cases he115_117 : i<7488
            · by_cases he115_116 : i<7424
              · have h := routePg115 ⟨i-7360,by omega⟩
                rw [show 7360+(i-7360)=i by omega] at h
                exact h
              · have h := routePg116 ⟨i-7424,by omega⟩
                rw [show 7424+(i-7424)=i by omega] at h
                exact h
            · by_cases he117_118 : i<7552
              · have h := routePg117 ⟨i-7488,by omega⟩
                rw [show 7488+(i-7488)=i by omega] at h
                exact h
              · by_cases he118_119 : i<7616
                · have h := routePg118 ⟨i-7552,by omega⟩
                  rw [show 7552+(i-7552)=i by omega] at h
                  exact h
                · have h := routePg119 ⟨i-7616,by omega⟩
                  rw [show 7616+(i-7616)=i by omega] at h
                  exact h
          · by_cases he120_123 : i<7872
            · by_cases he120_121 : i<7744
              · have h := routePg120 ⟨i-7680,by omega⟩
                rw [show 7680+(i-7680)=i by omega] at h
                exact h
              · by_cases he121_122 : i<7808
                · have h := routePg121 ⟨i-7744,by omega⟩
                  rw [show 7744+(i-7744)=i by omega] at h
                  exact h
                · have h := routePg122 ⟨i-7808,by omega⟩
                  rw [show 7808+(i-7808)=i by omega] at h
                  exact h
            · by_cases he123_124 : i<7936
              · have h := routePg123 ⟨i-7872,by omega⟩
                rw [show 7872+(i-7872)=i by omega] at h
                exact h
              · by_cases he124_125 : i<8000
                · have h := routePg124 ⟨i-7936,by omega⟩
                  rw [show 7936+(i-7936)=i by omega] at h
                  exact h
                · have h := routePg125 ⟨i-8000,by omega⟩
                  rw [show 8000+(i-8000)=i by omega] at h
                  exact h
        · by_cases he126_132 : i<8448
          · by_cases he126_129 : i<8256
            · by_cases he126_127 : i<8128
              · have h := routePg126 ⟨i-8064,by omega⟩
                rw [show 8064+(i-8064)=i by omega] at h
                exact h
              · by_cases he127_128 : i<8192
                · have h := routePg127 ⟨i-8128,by omega⟩
                  rw [show 8128+(i-8128)=i by omega] at h
                  exact h
                · have h := routePg128 ⟨i-8192,by omega⟩
                  rw [show 8192+(i-8192)=i by omega] at h
                  exact h
            · by_cases he129_130 : i<8320
              · have h := routePg129 ⟨i-8256,by omega⟩
                rw [show 8256+(i-8256)=i by omega] at h
                exact h
              · by_cases he130_131 : i<8384
                · have h := routePg130 ⟨i-8320,by omega⟩
                  rw [show 8320+(i-8320)=i by omega] at h
                  exact h
                · have h := routePg131 ⟨i-8384,by omega⟩
                  rw [show 8384+(i-8384)=i by omega] at h
                  exact h
          · by_cases he132_135 : i<8640
            · by_cases he132_133 : i<8512
              · have h := routePg132 ⟨i-8448,by omega⟩
                rw [show 8448+(i-8448)=i by omega] at h
                exact h
              · by_cases he133_134 : i<8576
                · have h := routePg133 ⟨i-8512,by omega⟩
                  rw [show 8512+(i-8512)=i by omega] at h
                  exact h
                · have h := routePg134 ⟨i-8576,by omega⟩
                  rw [show 8576+(i-8576)=i by omega] at h
                  exact h
            · by_cases he135_136 : i<8704
              · have h := routePg135 ⟨i-8640,by omega⟩
                rw [show 8640+(i-8640)=i by omega] at h
                exact h
              · by_cases he136_137 : i<8768
                · have h := routePg136 ⟨i-8704,by omega⟩
                  rw [show 8704+(i-8704)=i by omega] at h
                  exact h
                · have h := routePg137 ⟨i-8768,by omega⟩
                  rw [show 8768+(i-8768)=i by omega] at h
                  exact h
    · by_cases he138_161 : i<10304
      · by_cases he138_149 : i<9536
        · by_cases he138_143 : i<9152
          · by_cases he138_140 : i<8960
            · by_cases he138_139 : i<8896
              · have h := routePg138 ⟨i-8832,by omega⟩
                rw [show 8832+(i-8832)=i by omega] at h
                exact h
              · have h := routePg139 ⟨i-8896,by omega⟩
                rw [show 8896+(i-8896)=i by omega] at h
                exact h
            · by_cases he140_141 : i<9024
              · have h := routePg140 ⟨i-8960,by omega⟩
                rw [show 8960+(i-8960)=i by omega] at h
                exact h
              · by_cases he141_142 : i<9088
                · have h := routePg141 ⟨i-9024,by omega⟩
                  rw [show 9024+(i-9024)=i by omega] at h
                  exact h
                · have h := routePg142 ⟨i-9088,by omega⟩
                  rw [show 9088+(i-9088)=i by omega] at h
                  exact h
          · by_cases he143_146 : i<9344
            · by_cases he143_144 : i<9216
              · have h := routePg143 ⟨i-9152,by omega⟩
                rw [show 9152+(i-9152)=i by omega] at h
                exact h
              · by_cases he144_145 : i<9280
                · have h := routePg144 ⟨i-9216,by omega⟩
                  rw [show 9216+(i-9216)=i by omega] at h
                  exact h
                · have h := routePg145 ⟨i-9280,by omega⟩
                  rw [show 9280+(i-9280)=i by omega] at h
                  exact h
            · by_cases he146_147 : i<9408
              · have h := routePg146 ⟨i-9344,by omega⟩
                rw [show 9344+(i-9344)=i by omega] at h
                exact h
              · by_cases he147_148 : i<9472
                · have h := routePg147 ⟨i-9408,by omega⟩
                  rw [show 9408+(i-9408)=i by omega] at h
                  exact h
                · have h := routePg148 ⟨i-9472,by omega⟩
                  rw [show 9472+(i-9472)=i by omega] at h
                  exact h
        · by_cases he149_155 : i<9920
          · by_cases he149_152 : i<9728
            · by_cases he149_150 : i<9600
              · have h := routePg149 ⟨i-9536,by omega⟩
                rw [show 9536+(i-9536)=i by omega] at h
                exact h
              · by_cases he150_151 : i<9664
                · have h := routePg150 ⟨i-9600,by omega⟩
                  rw [show 9600+(i-9600)=i by omega] at h
                  exact h
                · have h := routePg151 ⟨i-9664,by omega⟩
                  rw [show 9664+(i-9664)=i by omega] at h
                  exact h
            · by_cases he152_153 : i<9792
              · have h := routePg152 ⟨i-9728,by omega⟩
                rw [show 9728+(i-9728)=i by omega] at h
                exact h
              · by_cases he153_154 : i<9856
                · have h := routePg153 ⟨i-9792,by omega⟩
                  rw [show 9792+(i-9792)=i by omega] at h
                  exact h
                · have h := routePg154 ⟨i-9856,by omega⟩
                  rw [show 9856+(i-9856)=i by omega] at h
                  exact h
          · by_cases he155_158 : i<10112
            · by_cases he155_156 : i<9984
              · have h := routePg155 ⟨i-9920,by omega⟩
                rw [show 9920+(i-9920)=i by omega] at h
                exact h
              · by_cases he156_157 : i<10048
                · have h := routePg156 ⟨i-9984,by omega⟩
                  rw [show 9984+(i-9984)=i by omega] at h
                  exact h
                · have h := routePg157 ⟨i-10048,by omega⟩
                  rw [show 10048+(i-10048)=i by omega] at h
                  exact h
            · by_cases he158_159 : i<10176
              · have h := routePg158 ⟨i-10112,by omega⟩
                rw [show 10112+(i-10112)=i by omega] at h
                exact h
              · by_cases he159_160 : i<10240
                · have h := routePg159 ⟨i-10176,by omega⟩
                  rw [show 10176+(i-10176)=i by omega] at h
                  exact h
                · have h := routePg160 ⟨i-10240,by omega⟩
                  rw [show 10240+(i-10240)=i by omega] at h
                  exact h
      · by_cases he161_173 : i<11072
        · by_cases he161_167 : i<10688
          · by_cases he161_164 : i<10496
            · by_cases he161_162 : i<10368
              · have h := routePg161 ⟨i-10304,by omega⟩
                rw [show 10304+(i-10304)=i by omega] at h
                exact h
              · by_cases he162_163 : i<10432
                · have h := routePg162 ⟨i-10368,by omega⟩
                  rw [show 10368+(i-10368)=i by omega] at h
                  exact h
                · have h := routePg163 ⟨i-10432,by omega⟩
                  rw [show 10432+(i-10432)=i by omega] at h
                  exact h
            · by_cases he164_165 : i<10560
              · have h := routePg164 ⟨i-10496,by omega⟩
                rw [show 10496+(i-10496)=i by omega] at h
                exact h
              · by_cases he165_166 : i<10624
                · have h := routePg165 ⟨i-10560,by omega⟩
                  rw [show 10560+(i-10560)=i by omega] at h
                  exact h
                · have h := routePg166 ⟨i-10624,by omega⟩
                  rw [show 10624+(i-10624)=i by omega] at h
                  exact h
          · by_cases he167_170 : i<10880
            · by_cases he167_168 : i<10752
              · have h := routePg167 ⟨i-10688,by omega⟩
                rw [show 10688+(i-10688)=i by omega] at h
                exact h
              · by_cases he168_169 : i<10816
                · have h := routePg168 ⟨i-10752,by omega⟩
                  rw [show 10752+(i-10752)=i by omega] at h
                  exact h
                · have h := routePg169 ⟨i-10816,by omega⟩
                  rw [show 10816+(i-10816)=i by omega] at h
                  exact h
            · by_cases he170_171 : i<10944
              · have h := routePg170 ⟨i-10880,by omega⟩
                rw [show 10880+(i-10880)=i by omega] at h
                exact h
              · by_cases he171_172 : i<11008
                · have h := routePg171 ⟨i-10944,by omega⟩
                  rw [show 10944+(i-10944)=i by omega] at h
                  exact h
                · have h := routePg172 ⟨i-11008,by omega⟩
                  rw [show 11008+(i-11008)=i by omega] at h
                  exact h
        · by_cases he173_179 : i<11456
          · by_cases he173_176 : i<11264
            · by_cases he173_174 : i<11136
              · have h := routePg173 ⟨i-11072,by omega⟩
                rw [show 11072+(i-11072)=i by omega] at h
                exact h
              · by_cases he174_175 : i<11200
                · have h := routePg174 ⟨i-11136,by omega⟩
                  rw [show 11136+(i-11136)=i by omega] at h
                  exact h
                · have h := routePg175 ⟨i-11200,by omega⟩
                  rw [show 11200+(i-11200)=i by omega] at h
                  exact h
            · by_cases he176_177 : i<11328
              · have h := routePg176 ⟨i-11264,by omega⟩
                rw [show 11264+(i-11264)=i by omega] at h
                exact h
              · by_cases he177_178 : i<11392
                · have h := routePg177 ⟨i-11328,by omega⟩
                  rw [show 11328+(i-11328)=i by omega] at h
                  exact h
                · have h := routePg178 ⟨i-11392,by omega⟩
                  rw [show 11392+(i-11392)=i by omega] at h
                  exact h
          · by_cases he179_182 : i<11648
            · by_cases he179_180 : i<11520
              · have h := routePg179 ⟨i-11456,by omega⟩
                rw [show 11456+(i-11456)=i by omega] at h
                exact h
              · by_cases he180_181 : i<11584
                · have h := routePg180 ⟨i-11520,by omega⟩
                  rw [show 11520+(i-11520)=i by omega] at h
                  exact h
                · have h := routePg181 ⟨i-11584,by omega⟩
                  rw [show 11584+(i-11584)=i by omega] at h
                  exact h
            · by_cases he182_183 : i<11712
              · have h := routePg182 ⟨i-11648,by omega⟩
                rw [show 11648+(i-11648)=i by omega] at h
                exact h
              · by_cases he183_184 : i<11776
                · have h := routePg183 ⟨i-11712,by omega⟩
                  rw [show 11712+(i-11712)=i by omega] at h
                  exact h
                · have h := routePg184 ⟨i-11776,by omega⟩
                  rw [show 11776+(i-11776)=i by omega] at h
                  exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<11829 → wantedMask (newAt (0+i.val))=get4 s23 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<11829 → wantedMask (newAt (64+i.val))=get4 s23 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<11829 → wantedMask (newAt (128+i.val))=get4 s23 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<11829 → wantedMask (newAt (192+i.val))=get4 s23 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<11829 → wantedMask (newAt (256+i.val))=get4 s23 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<11829 → wantedMask (newAt (320+i.val))=get4 s23 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<11829 → wantedMask (newAt (384+i.val))=get4 s23 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<11829 → wantedMask (newAt (448+i.val))=get4 s23 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<11829 → wantedMask (newAt (512+i.val))=get4 s23 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<11829 → wantedMask (newAt (576+i.val))=get4 s23 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<11829 → wantedMask (newAt (640+i.val))=get4 s23 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<11829 → wantedMask (newAt (704+i.val))=get4 s23 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<11829 → wantedMask (newAt (768+i.val))=get4 s23 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<11829 → wantedMask (newAt (832+i.val))=get4 s23 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<11829 → wantedMask (newAt (896+i.val))=get4 s23 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<11829 → wantedMask (newAt (960+i.val))=get4 s23 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<11829 → wantedMask (newAt (1024+i.val))=get4 s23 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<11829 → wantedMask (newAt (1088+i.val))=get4 s23 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<11829 → wantedMask (newAt (1152+i.val))=get4 s23 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<11829 → wantedMask (newAt (1216+i.val))=get4 s23 (1216+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<11829 → wantedMask (newAt (1280+i.val))=get4 s23 (1280+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val)<11829 → wantedMask (newAt (1344+i.val))=get4 s23 (1344+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val)<11829 → wantedMask (newAt (1408+i.val))=get4 s23 (1408+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val)<11829 → wantedMask (newAt (1472+i.val))=get4 s23 (1472+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 64, newAt (1536+i.val)<11829 → wantedMask (newAt (1536+i.val))=get4 s23 (1536+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg25 : ∀ i : Fin 64, newAt (1600+i.val)<11829 → wantedMask (newAt (1600+i.val))=get4 s23 (1600+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg26 : ∀ i : Fin 33, newAt (1664+i.val)<11829 → wantedMask (newAt (1664+i.val))=get4 s23 (1664+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1697) : newAt i<11829 → wantedMask (newAt i)=get4 s23 i := by
  by_cases he0_13 : i<832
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
  · by_cases he13_20 : i<1280
    · by_cases he13_16 : i<1024
      · by_cases he13_14 : i<896
        · have h := newPg13 ⟨i-832,by omega⟩
          rw [show 832+(i-832)=i by omega] at h
          exact h
        · by_cases he14_15 : i<960
          · have h := newPg14 ⟨i-896,by omega⟩
            rw [show 896+(i-896)=i by omega] at h
            exact h
          · have h := newPg15 ⟨i-960,by omega⟩
            rw [show 960+(i-960)=i by omega] at h
            exact h
      · by_cases he16_18 : i<1152
        · by_cases he16_17 : i<1088
          · have h := newPg16 ⟨i-1024,by omega⟩
            rw [show 1024+(i-1024)=i by omega] at h
            exact h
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
    · by_cases he20_23 : i<1472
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
      · by_cases he23_25 : i<1600
        · by_cases he23_24 : i<1536
          · have h := newPg23 ⟨i-1472,by omega⟩
            rw [show 1472+(i-1472)=i by omega] at h
            exact h
          · have h := newPg24 ⟨i-1536,by omega⟩
            rw [show 1536+(i-1536)=i by omega] at h
            exact h
        · by_cases he25_26 : i<1664
          · have h := newPg25 ⟨i-1600,by omega⟩
            rw [show 1600+(i-1600)=i by omega] at h
            exact h
          · have h := newPg26 ⟨i-1664,by omega⟩
            rw [show 1664+(i-1664)=i by omega] at h
            exact h

end C6NextNew
open Replay ReplayFast C6NextNew
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
