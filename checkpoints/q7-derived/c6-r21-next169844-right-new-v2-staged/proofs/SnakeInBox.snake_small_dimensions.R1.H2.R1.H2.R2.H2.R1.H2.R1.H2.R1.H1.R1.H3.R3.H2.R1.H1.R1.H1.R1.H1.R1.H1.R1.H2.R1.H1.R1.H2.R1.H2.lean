import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
  let v : Nat := (if page < 15 then (if page < 7 then (if page < 3 then (if page < 1 then 0x1f687cf210e39a1be46fb2f3c7041e09113407101d1b2101340490118e6437a0decc0f0e6838b104c3fc31343fa0fe4d7e06dcbc706e41c134e0c5003a813e3130c4b04e8c3a04dcc3430cc13630c8b5d29b40e30390849205478102c075d02b40ac10500ce03404150fd41240488121 else (if page < 2 then 0x8fb239e5cd03120cb03150c7950d0d556b65ae56ad0ac56c15ac16af5ab814c55d557255c406054400c0543e3ce8f0e3a98e70ac62b1cf9c2b54ad22b30f272a88f0d4d70aa93c8cf222a851e34780aa43c312d93c7d28c360128f35f4d7c4438d4d441cd4c35a51cf35a10ec43acc17 else 0x5f697d968b8ab45fa0aae5f999592ac59585f619c75f8176029d98e129e97455d658da66688a5666d8d4653d8cb632a3ef55107eb55e587b55f98788fba3c763594dd1ca473c1cb0737635d8d361d47a854658731e9a3691b2d86c5ce57278fb639f5f2953a0eb43b40ec443a5afc42f)) else (if page < 5 then (if page < 4 then 0x49a526466852ae669999e66a199f4aa59a46c3921c65c5205486d9704811c3c486596f6bb196a6fda45c912189b4251158454d8f9455916c45d0f533dd57fc3d48f6b5fd0f503db97f656d8e153830e0e90fe43a90a64228fc23c98ebe3a26088b1b2cc0b2a2c94b202dccb7868c17eb else 0x21f9f6e7815e0421f5f6a780df2d76487401efc7be7cb87b976c5db014645217bbdeae7b21ec77aac3c8118045f7b25ec61169dfa77e5df86abd45a517d4766ab2468916a3f48f623b3686d3454d0133d4ce937468c53754b212e9674e45890f23f28f2e3b18e9125c661527349b925e) else (if page < 6 then 0x82c9ec13b24ee63b34ed53e15ed97b51ed37b5e09a7b55ed1396de2233bccf133dce3481360628128c2a3255e113251e0f324de0d8175e0c8170be62ce4b372e04b807bc0b842e0df932dfdee97ba1eee7bb5f8e7e35ee77e448df23808e223c48e87e49f2a7ca5f6c7dadf24782487f else 0x84ae0af840d27d49e52b54ac5f9c4ad1f9b4ac9f9f7e65f9e4acdfa17e69fa07e761067d991ab46e51b246b51b146bdf7e7dee06c7dd60d87dea06b81ba06d835606a7c7d0bf43650cb43010c57cf518c7d0a05346291817d01f3b7cfe0d18145084420e0d64209081834908083420cf))) else (if page < 11 then (if page < 9 then (if page < 8 then 0x87796e65b961da86f15e6579d5ea57c15ee85be16b868619e867616585921635531e175641e165655e158681594785219c866e16c764d4e553a1dc4770d52f7709534770616d54cddc085a21674fbd3de4f554834d2534d4d3134b4d293944e5d3914e660b0841139a7f513968415398 else 0x8701fa886f5f67650993064f993164dd93365d597d7e0df827e01f2263158b363018b5640d90b7d2d90a7d29f4885fdf4e7c3d86588d622e88b58537c118577bf5efc86edf007be9f037bee1b85ef97ab5ed97b16031ee47b79edd7b85edb7aa570c5c597105e2178685cd6a25ba16e7) else (if page < 10 then 0x8221b176c6a0876c7a08d87221c582261c48a8db19821a1c7822e1c68ab1fe56a05a7e6ae1abf7fe1ffb89a1fca687da236885a47691220e8979fdc7f5e20f7f6625f882e20d6781a10684e1f0685a1f3891a1f2891627366ed98a66adfa766b9fad66c9fa666b1faa7e91fac7e95fab else 0x8431c47842210e7122109714a10f89962b284362e37021c017085c2583ba0f08925c2a83ce24c8aa9c2983ca24b8b85bef6f15bbc6f09bbe831e0c988820c6888e0c8887e2b68b61b526dbdb7382da21282ea2146dc9b7682d5b7c82ee21582de2118abdb7a82e62138b39b246bc5b1b)) else (if page < 13 then (if page < 12 then 0x7525d48751dd467559d5a8505d5e8516290757e1468a462d98a51d0a7415d02741213984f22838a0a13d8a122e972bdcc7732a12e89ddcce84c22d18b961107245c8c7219c897221c9e7285ca572a211c727dca68469ca0729e11b72ae2ba84762b883f1c3470cdc2f7115c49713610a else 0x84fd355844528383f51c283810e7833500f82a0ef281d4d16816cc307f9cb3e2421f681ff5f231d1453f7b103cb789a46a91ae47491da47891ea47c91f648392164879222489922a48f759dd6575bdd738531d7775d614e75e21518a61d7a8a6a2dd75e62998b7a29c8b7e2f47541d4c) else (if page < 14 then 0xb082c00afc2be0b489010ae02d114cc2b55d2c79b1e647981e5c7951e187848c45d6b8c41d53743e3018bcdc938bc1c388b99c0b6f422d76d6e2b36bf22966a5a28e68aa27c67b2267664e258652e23d632622b61aa21660d22055f0e1e75c961d45ab1608866555385894ef852d3f4 else 0x1b9db971b99a601b959291b8d8a71b897b91b806df57f86de7c5d4cc4f086dc46a46da42dc6d83b806d63419f142f0c6ec24086d113fc4fd13f04f913d04f313bc4eb13a44e514ec4d713544c813184bd12cc53a12b04a914e44670b3c2ce0b35b900b302cb0b242c80b1c2c657f42c4)))) else (if page < 23 then (if page < 19 then (if page < 17 then (if page < 16 then 0x3304cc032fccba32e4cb832b0ca73294ca174d0bc173bcbc071b0bbf6e70bbd6a2cbb96500bb8630cbb75ee8bb65c6cbb557fcbb453353e62ec91b62ec50d72ebcee12eb4d0923088c122fc8be22ec8ba22dc8b322c88b024148a32288899225c89122349042221d2f1ba5ce11ba1c5c else 0x52d58c452d17bb52b171e529d60252893bd4ef13b84ed93b34eb13aa4e953a04e7d3f04e751a646951a3468119c466d1954651193464919146410a942990a4428909f42710994249090423908d42310863aa8ea93a9cea63a60e963a54e923a34e8c3a24e8739f8e7b3330ccb3328cc8) else (if page < 18 then 0x4200980240bc41bac15003164e07349c5a7151b8b6e29b836951a536945a50647d91e647591a64518a4628d8a2627589a62597a05e7d79e5e757965e4978f5bed6f95be16f75bd16ef5bb96ea57115c156fd5be56d55b356b15a85675d4d5329d0b5315c8e5311bc752fda8c52e1941 else 0x418107a6239bf841e188c5dc4c8c6b99ad66ff5b346bbdadd6b9d88352954a029c0a72444910f4b5902e39a92dc34dcef83465b494c90ff04c7434f301c34b3004feb0d34fdf39d434c39b8bf639d8e653988c082fd0bf12ea83f7205d9d52adcaa729ac35d0d200a00b142bd04c010d)) else (if page < 21 then (if page < 20 then 0x7afa13a7ade0597ad20558329eb6830a0508295eb5828604f827209b826605476eddba8132041810203f80f9fd57b41ecf7dd1f737b31fcd7f2decd7dc5e7484b5f197f6dfd37c61f157c45f107abdda97849e0a7821e0077f9dfb76f1db676d1daa75f9e13782de0276fddb976b9d94 else 0x8aa21f78b4e2a68b362cb828a0a4828e1e58b3e07081ce1b286c62b081c61b08ab62ab815a058861a05786122a480c6047811a2d081162b18aba0448aa62a5878e1e0878a274878623789ca15c856e15a83aa13684aa0e882820db827612c827a0da7be60c47be207a7bda0ab7bddea7) else (if page < 22 then 0x42d1bcd00548cf874c283232603780f601a7501d290cd6014429dcda3b49d8614997de0f050d42bfd0cc789d5a474a1922232ccee48dc00d49590ff7bd10f41c692587a0a0975d3c0124ce5c167cd827d7f2515d56a4b932af8d086edd35a07210f7837223c837a2e4837623a8b821f8 else 0x7195d9d7a1de9073c5b936e85bab7768cbc337c5256eb9d9c57edd243389d0d6b388f077343300d28b1d2ba5fde2004f583d64c2b774d3c4019c51b14913da1fd931739681ce073dd81633dcf5776de8a42b83b52e390d53afce7a3ad8065053dbb17669e702c19dce42b1a1e6c84513))) else (if page < 27 then (if page < 25 then (if page < 24 then 0x4b412cf439149a526549c5f059c0743a4e293864dd93524d0933e4ce932a4c993224c12b11ddf775c39512d647e3b19d975cc889d32a8ce54a208ec23accec575cacf3b4ccfc334cac01489bc9936db9f6f19eaa3340cda431e02f5c51acb535926c42edcd173d10db42c1d0733ed5f5 else 0x7480bce0ea9b6873515b70321cec627dbbd73fd9dc0e903a373643a60e6dcdb42cc0025d25b504b192394abcba22e80b900aa82950a3428b0a2028500a40192f903010bac2f02a14a832a08ba82e9cba62210a6929a0a67241c46611946ce1b3404b03742b26e01bf06c9dae26b412d1) else (if page < 26 then 0x14b805479995bc808cf1a46908e4739125b22b202080c1e6522ac8ad22683a756e5b8422a9c9b726049312504cc578805100f80d657915ad578538b47b00550021dbe13350ab13b449b1428492035159e6d2c8de3aad9205bf43ab3c6d24848d97fd64448b10ea57e762958ea6c080d7 else 0x79a1d9539fc0dc490e03932d9b9e3ca9cc13a04e833c2470109e5b8f67604c714115d121291c54ca1b9d234df8f701175163410fd6e448bd33a404535e4ece3aca02c64c83c441fdd031bdd9736e322664b34a8c3e6d8f134bc041105cf910e100421bf88bc4824c0c6e353185684495)) else (if page < 29 then (if page < 28 then 0x328928d3390cf84a9d5cd0ef038c0041cd743a1dc6805a0156e388a1129047e80a84ca3a104823c6603b35e21026034f1733720367a45cd87184ceb3a004e22f61dc77659b955681d2e3e6404d00fe03812160242301e7b5700f103891d4f142d1c413e07d073a13585d4dd2209dd75f else 0x2b81de1407925077880e179a8eb4130c4b612ec49749084c50b602f422a5cc249aa00f11b4af02b94af33a81e7a49c11c7122048731055bd2c15de05698ae1573cb0b2c044e1778c4a14415293422449e12884ce4a4489e4a2d1064a244d14a284fa12b8ce0133c8a04638cb76e19b9b) else (if page < 30 then 0x2bb600e2bb08ae12599dd09d5b8873a847611e0ae813ec4c1134c4c073e04e075b1b851401d6d734c46f0138afc2b90aea478991b0004ae2766d3bf2c48afe469d5c267d0c3911dc27444055ba12ac47309cc03b2b2c04f492592f6ee57a10bd847d6e9cee462e405014555bb11c84c4 else 0x258600f403c221c4912bc4040010d23a56c448f70b15a511b925211d027611d4aee4cdcaef12e15af11c50ad2bc803711c0052)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 15 then (if page < 7 then (if page < 3 then (if page < 1 then 0x3e0890e7cb44b813509102d19dc2136891124216c952cd0e163498d0503839904604ba03392575abde5d7c6048623e8b11770cc70152ddc12c48915030cb497b212d2000206623e5a6701292d1875450312edd1b3d14cbd743456e0384f9d3d1c0ca23744974e044c8569094e13244ca else (if page < 2 then 0x4b511852e704e213944cd32ee7317904ba43e843c80e110da130d93a24f4b7e1234ba578e6731474cf8112704d39cc67319cc4b21766237c69608d39cc43822ebcd5b3cd004b13327319cc56bb2dd44ae12e5a0a49b83800dfcb682d3d2934e144854e00b1e5b4c51d73751e38704cc0 else 0x2db8b706934b8412244c29cc58bd38de7319cc4b733d988ea58cd8149cc5ffe311e7315c4cb83124a7319cc4b2b2ca936649fc4a33f2a73171e5d1846267314d1c04273827310eea7312c24bc9146cb5d6dce7316a10927131273113e448b10c56ce0a00bab242e0026168d475ae1937)) else (if page < 5 then (if page < 4 then 0x47127315b116e85aadf1b2e5493438ca1de2dbcb279cc5e50842a7313ece73100f673132c27311528b2687904e37fcda4b742d6f79cc437b7b280499cc54309cc59f649bcbd35120b7642acf3b9cc6731798a73160ecdaa9cc67313d727319cc53822ec0b8513bcb1d41a6687243d915 else 0x137e7317ac67319cc48df1316731125673178d6731127a7319cc48eb9cc6731145a2522c8e731076de6d9cc4dd3516c8fd9cc67319cc67312e767319cc62799cc43836b3cd591cedffd2e649012c90b79692a1bb5ab16d02de9f4e0369d5e036e7319cc43b90ef92b736ba2e79cc5e38) else (if page < 6 then 0x7aac1201295703359d7045c00b6c2c654a49cc5d1c9cc673113717025bacb527281e707d148e273b4d767275c1c51645422d4de3a73d1ff212be1c312804910edcfe50e0452e67696dc9cc67319cc534214012ac7daa73178fa7319cc6731727c5019cc67319cc67319cc4b187cce731 else 0x9cc4bae9cc67319cc67315321e44039cb7b79967314541a2f7d4e7319cc5a189cc67315bf27312c580909cc67319cc52cd354c4936ff4530791e7312d1450674aa73186f27319cc4b6d9cc6731693e1ba3f75a5982e67319cc60b87fe88ec71cda5b9cc56c024027312c552979cc6731))) else (if page < 11 then (if page < 9 then (if page < 8 then 0x7fe037e0df67316a167319cc42fd9cc67319cc5e4a0e162532dca7319cc4b4b9cc40cd9cc67319cc67312d684999cc427d6a3d6f66abcb7470867319cc490c9cc5bfe13627319cc67319cc67319cc67319cc673169c00cc35fa731792148f9cc67319cc51799cc56e65b48b98138623c else 0x9cc67314d567312d327319cc67319cc48e99cc67319cc67319cc67319cc67319cc5f2c230cb5f9cc4b0b80e603e630d6b69cc62ac230849a4f012989cc5ff156827319cc67319cc616423612b24ac52b0467e7312e690479cc67312c527319cc67319cc67319cc67319cc585412ac487) else (if page < 10 then 0x9cc67319cc67319cc67319cc67319cc67319cc67319cc67319cc67319cc67319cc67319cc67319cc67319cc67319cc6731135cb6a9cc5e669cc67319cc67319cc67319cc67319cc67319cc67319cc67319cc67314ab67319cc53899cc67319cc67319cc67319cc67319cc623b9cc6731 else 0x9cc67319cc67319cc67319cc67319cc67319cc673168e27319cc67319cc67319cc67319cc67319cc67319cc67319cc67319cc67319cc67319cc53839cc53869cc67319cc67312d3673112627319cc51779cc67319cc67319cc67319cc67319cc673179667319cc67319cc67319cc6731)) else (if page < 13 then (if page < 12 then 0x9cc67319cc4b1f9cc67319cc4916637e7319cc67319cc67319cc67319cc67319cc67319cc56ad9cc5ba49cc5fec4d0e7319cc67319cc5e1b9cc67319cc67319cc67319cc67319cc67319cc67319cc40d89cc67319cc67319cc67312d967319cc67319cc67319cc67319cc67319cc6731 else 0x9cc67319cc67319cc67319cc67319cc67319cc67319cc67319cc67319cc67319cc67319cc67319cc67319cc67319cc67319cc67319cc67319cc67319cc67319cc67319cc502013c8b969cc4d4b46367319cc45709cc67319cc67319cc67319cc673135567319cc67319cc67319cc6731) else (if page < 14 then 0x9cc44969cc67319cc5b769cc67319cc67319cc67319cc67319cc42819cc67319cc67319cc67319cc67319cc67319cc67319cc67319cc67319cc67319cc67319cc67319cc67319cc67319cc67319cc67312d567314a4a7319cc67310b827319cc67319cc67319cc67319cc67319cc6731 else 0x9cc67319cc67319cc67319cc67319cc67319cc4b4a9cc67319cc67319cc67314a2cf639cc67319cc67319cc67319cc67319cc67319cc67319cc67319cc67319cc67319cc67319cc67319cc67319cc67319cc67319cc67319cc67319cc67319cc67319cc67319cc67319cc67319cc6731)))) else (if page < 23 then (if page < 19 then (if page < 17 then (if page < 16 then 0x9cc67319cc673179be7319cc67319cc67319cc67319cc67319cc67319cc67319cc67319cc67319cc673150da7319cc67319cc67319cc67319cc673132d67319cc67319cc4b979cc67319cc67319cc67319cc67319cc67319cc67319cc67319cc67319cc67319cc67319cc67319cc6731 else 0x5a727319cc67319cc44a449e67319cc67319cc67319cc67319cc67319cc67319cc67319cc67319cc67319cc67319cc56869cc4d549cc5c059cc67319cc67319cc67319cc67319cc528d9cc67319cc4db09cc67319cc67319cc67319cc67316afa7319cc67319cc67319cc67319cc6731) else (if page < 18 then 0x9cc67319cc67319cc67319cc67319cc67319cc67319cc67319cc67319cc67319cc67319cc67319cc67319cc67319cc673142c27319cc67319cc67319cc67315b76731791a7314a38b642e05e999cc67319cc67319cc67319cc67319cc67319cc67319cc67319cc67319cc67319cc6731 else 0x9cc6731797a7319cc673162fa7317c5e7319cc67319cc67319cc4b54696a7319cc67319cc673188f67319cc52839cc67319cc67319cc67319cc6731232e3d39cc61d72d9e7312d994139cc67319cc67319cc67319cc67319cc4d5046de731232a7319cc6731141e7312e6e7319cc6731)) else (if page < 21 then (if page < 20 then 0x9cc67319cc67319cc673179267319cc67319cc67319cc67319cc67319cc67319cc67319cc673164ee7317eaa7319cc67319cc67319cc67319cc67319cc67319cc4f409cc67319cc67319cc67319cc67319cc67319cc67319cc67319cc67319cc67319cc67319cc67319cc67319cc6731 else 0x9cc67319cc44ff9cc67319cc67319cc67319cc6731126e7319cc67319cc67319cc67319cc5a869cc67319cc67319cc67317ea67319cc67319cc50dd9cc67319cc67319cc67319cc67319cc673143bd7089cc67319cc61d99cc6731877e7319cc67319cc56d19cc67319cc67319cc6731) else (if page < 22 then 0x3667319cc67319cc67319cc67319cc67319cc67310bfa7319cc67319cc67319cc6731621e7319cc52c79cc67319cc5a659cc67319cc67319cc67319cc67319cc67319cc67319cc67319cc67319cc67319cc673113667319cc67319cc67319cc673133a27319cc67319cc67319cc6731 else 0x9cc67319cc5e4014a67319cc67319cc67319cc67319cc67319cc545c9cc67319cc67319cc673112503c09cc67319cc67319cc67319cc67319cc67319cc67319cc519a9cc67319cc51769cc67319cc67319cc51a12c6a7319cc506033b27319cc67319cc673124fa7319cc67319cc6731))) else (if page < 27 then (if page < 25 then (if page < 24 then 0x9cc67319cc67319cc67312dae7319cc67319cc673177f5f1d9cc67317c727319cc67319cc67319cc67319cc67319cc67319cc67319cc67319cc67319cc67319cc4bcf9cc67312d467319cc67319cc67319cc67315bb45199cc56e99cc67319cc67319cc67319cc67319cc67319cc6731 else 0x9cc67319cc67319cc67319cc67319cc67319cc673145b27319cc67319cc67319cc67312cda7319cc67319cc673172a67319cc67317caa7319cc67319cc60209cc67319cc673180867319cc67319cc67319cc67319cc67319cc673114aa7319cc67314d8a7319cc67319cc67319cc6731) else (if page < 26 then 0x9cc67319cc67319cc67319cc67319cc67319cc67319cc67319cc67319cc67319cc67319cc67317be27319cc67319cc67319cc67319cc67319cc67319cc67319cc67319cc67319cc67319cc67319cc67319cc6731136e7319cc61009cc67319cc67319cc67319cc67319cc45389cc6731 else 0x9cc67319cc67319cc67319cc67319cc67319cc67319cc67319cc67319cc67319cc67319cc67319cc67319cc67319cc67319cc67319cc67319cc67319cc67319cc67319cc67319cc67319cc67319cc67319cc67319cc67319cc67319cc67319cc67319cc67319cc67319cc67319cc6731)) else (if page < 29 then (if page < 28 then 0x9cc67319cc67319cc67319cc67319cc67319cc67319cc67319cc67319cc67319cc67319cc67319cc67319cc67319cc67319cc67319cc67319cc67319cc67319cc67319cc67319cc67319cc67319cc67319cc67319cc4b179cc67319cc67319cc67319cc67319cc67319cc67319cc6731 else 0x9cc6731757e7319cc67319cc67319cc67312d3a7319cc67319cc67319cc67319cc67319cc4b719cc67319cc67319cc67319cc67319cc67319cc67319cc67319cc67319cc67319cc67319cc67319cc67319cc67319cc67319cc67319cc67319cc67319cc67319cc67319cc67319cc6731) else (if page < 30 then 0x9cc6731039a73103b67319cc673149c273103767319cc4b569cc5e589cc450a9cc67319cc67319cc50f16ffd16e9cc67319cc67319cc67319cc67319cc67319cc67319cc6731123c4909cc4b779cc6731507e7319cc67312df27319cc67319cc53589cc67319cc67319cc67319cc6731 else 0x27313cddce29cc4b250f2cb692d667312e30b8b9cc673178f58ee3f9915842bc4ad516848e9cc67319cc67319cc67319cc67319cc5a669cc67319cc67319cc673178da7315174b902d8cb432d127319cc67319cc6731)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 15 then (if page < 7 then (if page < 3 then (if page < 1 then (0x9b02d80ec03e01c00dc0640169b02d80ec03e01c00dc04c016fc07203700bcd42533403a00f007003501900900293405a00f007003501900900293405a01d007803801a80c80493405a01d007803801a80900296a07501a8056d40ea03d01ada81d406a033b505980d40673205901c807403601980880256603701a80cf980dc06a033ec06e035019cbc2532e03700f806002f015009801d2e05700f806002f015009801d2e05701b807c03001780a804d2e05701b807c03001780a801d2e05701b807c030017809801d5e03f017803ebc05e027007ef01f80bc04ff80bc04e00fbc056027007f903480e40532805400e006002901300900112805401a007003001480980492805401a006002901300900112805401a007003001480900115206901880a6bc14e02f013c9814c06601b00b804e0220035380dc04e007a701b80bc04f9c06e02f013ee02f013801e9c06e029013ee029013801e9c05e029013e701780a404f780a404e007dc05e029013d08184082021c204101080762c09601b0078030017009001a2c09602b0078030017009001a5c0ae03700bd701b807c02f2a05501a8056a80d402a005aa03500e8056a807402a005d403a015002ef02780bc01f0e04700b803c010007802800d0e047013803c010007802800d1e04f017803e780bc03e00f8f027803c00f1e02f007801e780bc01e007,0xfc80f640f000ed30ebd0e590df50d910d2d0cfe0ccf0ca00c710c0d0bde0bb00b830b6d0b090aa50a4109dd0979094a091b08ed08c0089308650801079d073906d506a60677061305e405b50587055a052b04fe04cf04a104740447041803ea0386032202f302c502960268023a020c01df01b1014d00e900ba008c005d002e0000) else (if page < 2 then (0x5342834d094e102e814409b4c06601700a004d02501100194c06601b00b805002681280194c06601b00b804d02501100194c06601b00b805002681100199a0510268116e813409600dda05d026812f3419604d025d102781340974a06501a80b404e02581080159606b027812f2c09e04d025eb02781340976c09e04d025e3813c08e007c7033813c08f8e057027811f3815c09e047a203100c804c0240114084004c502a813408b5409a045002e502a813408b4109bd0426b41097d0425340040010407c03c01c00c004140060010407c03c01c00c004140060020008203e01e00e006140060020008203e01e00c004140060020008203e01c00c004140060020008203c01c00c00417e07f01f80bff80fc05e01ffe03f01b80befc0fe04101fff02080fc03f7e04101f80bff810407e02f8203f017807efc08203f01bff02080fc06f0407e03700fc101f80dc05ffc08203f01dc101f80ec05f0207902080e6e40f2039014dc81e4082039b902080e4053e4082039014dc81e4072035f203901a80a7c81040720358203901a80a7c80e406e029f204101c80de080e406e029f203901b80d6080e406e0359b02d80ec03e01c00dc064026,0xdbf0da90d930d650d010c9d0c390bd50ba60b780b4a0b1b0aed0a890a5a0a2b09fd09cf09a009710942091408b0088108530825080f07f907e307cd0769070506a1063d05d905750546051804ea04bb048d045e0430040203d303a503770349031b02ed02be028f02600231020301d401a60178014a011c00ee00c0009200640000) else (0x37c0be057027ff02f815c09fbe07f030817ff81840be01fdf030817c09f840be04f00fff030817c09fbe06102f815f0817c0ae01ffe06102f815f0817c0ae04ffe06102f816f0817c0b604fdd030817409b840ba04d00eee81840ba055c205d02a8077081740aa04dc205d02d8137081740b60558103c81840b35806c01e00b205602a0120031b20790308167c81840b2055f206102c815fc81640ae055c205902b8156ae141ab03580ec05e02c015c0a4046ab03580ec05e02c015c08c016ee057029811fb817c0ae053ee05902b811fb81640ae053aa8506aa135f207502c8156a80d403a01700b00550290112a80d402e01600aa0520220052a80d403a01700b00550290052a80d403a01600aa0520220052a80d403a01700b00550220053540ea05902aea81740b2055d503a81540a7d40aa05300af502a814c08bd40ba055029d902a814c02b5308bd481a407202d01500a60420095b02b81540a7a206102881370814409e04da785069e129c205f028813e9c0ce03701780a004f025011a9c0ce02f014009e04a023003a9c0ce03701780a004f023003a9c0ce037017809e04a023003af813c09600fde05f027812e8813c08e00f,0xdba0d8b0d5d0d2e0d000cd10ca30c750c460c180bea0bbc0b8e0b600b310b030ad40aa60a780a4a0a1c09ed0989095a092c08fe08d008a2088c082807c407960768073a070c06f606e006b2064e05ea0586052204be048f04600431040303d503a70379036302ff02d102a20274025e0248021a01b6015200ee008a005c002e0000))) else (if page < 5 then (if page < 4 then (0x17807c02000f207603401600717807c02000f20740340160071f20790348167e410207901cfc81e40ea059f20750348167e40f207702cf903b81a40b3e40ee07501cf903b81d40b3e40ee075034fb81fc0ee037f703f81dc0affc0ee05701bfb81e40ee037f703c81dc0afe40ee05701bfb81fc0f2077fe07903b80dff81e40ee057fe07903b819fc81dc0e6057fe07903b81ceea169ba8566e80f403e01e00ea0720320152e80f403e01d40e406402a00d3d40ea05501af5032815406bea07903a8157c81d40aa035f207503280d7c81d40e6035ef037813c05fde07f03780bfbc0fe06f027ff037813c05ffc0de067017ff037819c09fbc0d604f017ff03781ac05ffc0de06b027da01d007803801a40cc0640247481e40d2029f206903280a7c81a40ce029b0855ec2155b0853ec214db08506c2135b084bec2129b0038010006102f01700b0050b003800c205e02e01600a0020b0038010006102f01700b0020b0038010006102f01700a0020b0038010006102f01600a0020b0038010006102e01600a0020e10308164043c206102f8087841be06102fef81fc0be04f,0xcf50c910c2d0bfe0bcf0ba00b720b430b150ae70ab90a8b0a5c0a2d09ff09d009a109730944091608e808ba088c085e0848083207ce076a073b070d06de06b006820654062505f605c70599056b053d050f04e104b3044f042003f203c403ae03980382036c03560340032a031402b0024c01e80184012000bc008d005e002f0000) else (0x16e09904b805f5c16e09904beb826412e087b704c825c10f3e09904b805f5c13e09904bcf826412e087b905a826412ba80b404e026012a0920426a02d01380950490210029aa09904a8056d413209500aea82d41320959904a821402baa09904a8216d4132095042e802c012208e0460220021a00b005002441180880086882c4142091d1050824411ba20a1048823ec4142091047d0824411e08dce057027811e08a043003b3c12208f007d7824411e00fcf057824411f9e09f048823e4411e087007e7824411e087af048823c10f3e091047821e0208103c8186040f2061020c081fc0c20418103f81e40830207f03c8186fe179bf8586fe141bf84defe12fbf03f810007f03d01d80dc05ebf03f810007f03d01d80dc03ebf03f810007f03d01d80bc03ebf03f810007f03d01b80bc03ebf03f810007f03b01b80bc03efe07702f80fff81dc0de05ffe07b02f80fef40fa03e01ec0e406a02d00ebec0fe07b01dfd81fc0f605bbc8586f2155bc8506f2135bc84bef2129bc02000f207603a01a00b0038bc03e010007903b01d00d0058bc03e010007903b01d00d0038bc03e010007903b01d00b0038bc03e00f207603a01a00b0038,0xdb50d860d570d280cf90cca0c9b0c6c0c3d0be70b910b620b330b040ad50aa60a770a2109cb099c096d093e090f08e0088a085b082c07fd07ce079f07700741071206e206b3068406550626061005fa05e405ce05b8055404f0048c042803c403960368033a02d602a702780262024c02360220020a01f40190012c00c800640000)) else (if page < 6 then (0x1fe0ef05f82bfb817c0b005782a814c08ebe05802bc1540a604700bbb817c0b005782a814c02eee05802bc1540a604700bbb817c0b005782a811c02eef057823c05fde0bf057823fbc15e0a7047df82bc14e08fef05782ac11fde0bf05782aefc15e0ab047d782ac14e08fea05d02b81560a204500aba01700b00548298148088b805802a414c0a404400a3a01600a90530290110028e805c02c01520a404400a3a41720a9014f482e41520a5e905c82a414f720a905382979816c0ae054029c144026b7053821c04fce0b7053821ebc14e087013db82bc14e087a9053821c04f6e0a9053821f9c15e0a9053d782a414e087b705782a414fc80b4054029414408401270030014209e04e0260041c00c00508278138090010708284122021c10508244043c20c1050824784142099010e08284132021e1060828413342099048808784142099048e08284132091e1050827c123820a104f82478414209f04ce0828413e099a104f8264123820b90508266e014009904b0250110018d8050026412c09404400636017009904b0250110018d805c02801320960440063601700a004c8250110018d905c8284133b20a104c8256e414209904aec8284132097b9050826412f4209904b82575c16e097043eb826412e017,0xea50e760e200dca0d740d1e0cc80c990c6a0c3b0c0c0bdd0bae0b7f0b500afa0aa40a4e09f809a209730944091508e6089008610832080307d407a507760747071806e90693063d05e705b80589055a052b04fc04cd049e046f0440041103e203b303840355032602d0027a022401ce01780149011a00eb00bc008d005e002f0000) else (0x1fe0c105f82ef0417e0bb057e082fc1760b7f806002e416c0b405400e3e01720b605a02a0130038f905c8264073720a904c80e7e41720a904ce082e4132039c105c82a4133720b504c80e7e41720b504cdc82d4152099c105c82d4133720b704c80e7e41720b704cdc82dc152099c105c82dc133720b705a8267fc1ee0bf05bfb02f81700b7059029812d7c0b805b82c814c09601b7b02f81700b7059029806dec0be05c02dc16409601b7b02e016e0b2053025806dec0be05c02dc14c09601b7b02f816e0b2053025806dee0bf05b825fdc16e0b304bfb82dc1660a7b7059829c12fee0bf05b82cefc16e0b304bdf82dc1660a7f705c82dc14f7e0b905b829fdc1720b7059dc82dc1660a7f405e02e016a0b20520252f01700b50590290128034f405e02e016a0b205200d3d01780b805a82c8128034f405e02d41640a404a00d3d01780b805a8290128034f505a829412bea0b905a80d7d41720b504afa82e416a0a5f505a82cc06b6a0b304a80d7d416a0b304ada82cc14a095bd05a82cc12bea0b905a82cee416a0b3052f982dc166033bb05b82cc067e60bb05b82cfcc16a0b3019dd82d4166033f305d82d41676e0b505980cfcc16e0b5059dd82dc16a0b3,0xe090dda0dab0d7c0d260cd00ca10c720c430c140be50bb60b870b580b290afa0acb0a9c0a6d0a3e0a0f09b90963090d08b70861080b07b507860757072806f906ca069b066c063d060e05df05b0055a050404ae0458040203ac037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000)))) else (if page < 11 then (if page < 9 then (if page < 8 then (0x3ac1b60cf065f5833419604bdb066832c097d60db066832fc41d20d1064ec03401920c60620220091d00d006483181880880247403601920c60620220091d00d8068032418c0880247403601a00c90620220091d20d90648317a41a20c9062f483641920c7e9068832418fb20d1064831fa41920c7062ec832418e0c5d1064831c18bcc0d6067031c1840860236b833c18e087c9063821c08fce0c9063821f5c1920c7023eb832418e087e706b832418f9e0c9063811f3c1920c7043f3833c1920c7d7067832418fb20d50648317901a80cc0640314184084e4066032018a0c20420113901a80cc0628308108044e5066831410baa0cd06282172418a085022f2832418a085d5064831408baa0c90628217941aa0c9062e6832418a045cd064831410bca0cd06483175419a0c9062c001820be05e02e016004080030417c0bc05802800810006082f01700b005001030417e0a1020e002fc1740b6057027807dfc0c005f82e816c09e01f7f030017e0ba057027807dfc0c005f82d815c09e01f7f02fc1740b6057027807dfe0bf05780fffc17e0b701fdf82dc15e03fff05f82ec07ffe0bf05d82bffc17e0bb05bff830417e03fff06082fc13f820bf05b80fffc1820bf05be082fc17603f,0xe5a0e2b0dfc0dcd0d9e0d6f0d190cc30c6d0c170bc10b920b630b340b050ad60aa70a780a4909f309c4099509660937090808d908aa087b084c081d07ee0798074206ec06bd068e065f0630060105d205a305740545051604e70490043903e203b3035d030702b1025b020501d601a701780149011a00eb00bc008d005e002f0000) else (0x1c20d906b8327641ae0d504cec835c1aa0c9f606f03601ae0d2063025bd81bc0d806b834818c056de06c035c1a40c604b015bd81bc0d806b834812c056f606c035c1a40c604b015bd81bc0d806b831812c056f606f035c1a40c604b015b5c18e09702bfb835c18e057f706b831c12fbe0d7063825f5c1a60c704bfa03701b00d50690310129e80dc06c03541a40c402a6e03601aa0d206202500a9e80dc06c03541a409402a7a03601aa0d206202500a9aa0c504a8157d41aa0c502afa835418a095dd06a83140abba0d50628257541a60c504afa83541a60c5dd06a834c12be40da06b03501a60c20497903681a80d306102480a5e60db06b834fcc1ae0d5069ed835c1aa0d3f106882440a3e20e10688247c41a20c9028f88344192091e10688324123e20e10688327c41a20cd048e88334192091f1068833c123a20cf0648247c41a20cf064f703781a00cf065031809dbc0d0067832818c08e0277703781a00cf065023809ddc0de068033c18c08e02777833c11e04fef06f833c11fde0cf063823f7c19e0c7047f7833c19608fcf065831c11fd80dc06803341940c404676034019a0ca0620230099d80dc068033419408c0267603701a00cd0620230099ba0cd0628137341960c5026ee83341960c5ea06703301960c2045012bac19e0cb025ed833c19604b,0xf410f120ee30eb40e5e0e080db20d5c0d060cb00c5a0c2b0bfc0bcd0b9e0b6f0b190ac30a6d0a1709c1099209630934090508d608a70878084907f3079d076e073f071006e106b206830654062505f605c705980569053a050b04b5045f040903b303840355032602f702c80299024301ed01970141011200e300b4005e002f0000)) else (if page < 10 then (0x1f20e906482a7c41d20a9034f883a4192069f10748324153f20f107481a7e41e20e9054fc83c41d20c9f90748394193e20e907282a7c41d20e5064fc83c41d20e5e907383240d3d20e706482a7e41d20e7064f883a41ce0a9f1074839c193f20f1074839e000e106f03701b00d00504001c20de06c03401400608003841b80d806802800c1c20dd0508187841ba0d9030f083741b20a1e106f8374143c20df06e8367f81c00df06d035819c09ee006f83681ac0ce04f017bf81c00df06d033813c05efe070037c1ac0ce04f017bfc1be0cf02fef835c19e05fff06f836c19ffe0df06d835ffc1c20df04ff0837c19e09fff070837c19fc20df06b827ffc1c20df06bf0837c1ae0cfe106f836c19fc00dd06d035019809c02e7e837419a05dfd06e83540bbfa0dd06a8337f41c20dd02efe83841ba0cdfd07083741abfa0dd06d8337f41ba0db06afe83841ba0dbfa06f03701b60d2065016be01c00d906b0350130058d906482640b3f20d90648267841b209902cfc83841b2099e106c83240b3c20d90648267641aa09902cfc83641aa099d906a8324133f20d906b8267641ae0c904cf083641ae099,0xd490d1a0ceb0cbc0c8d0c5e0c2f0c000bd10ba20b730b440b150ae60ab70a880a590a2a09d3097c092508f608c708980869083a07e4078e073806e206b306840655062605f705c80599056a053b050c04dd04870458042903fa03cb039c036d033e030f02e0028a0234020501d601a701780149011a00eb00bc008d005e002f0000) else (0x7f83dc1ce0b7f707982dc0efee0f306b82dffc1ee0f305bfc83dc16e077f907b835c16ffe0f907b81dffc1f20f705bff83e41ee0d7ff07c83dc1cff20f707982dffc1f20f7079fe03e01ea0f207203500e9f00f507903901a80b403a7e83d416a075fd07a83540ebfa0f506a82d7f41ea0e505afe83d41ca0d5fd07c83d40ebfa0f907a82d7f41f20f506afe83e41ea0e5fd07a83cc0ebfa0f507982d7f41ea0f306afe83e41ea0f3fa07b03d01e60d205901ca000f107703b01d00b00387883b81d80e806802c00e10007883b81d80d005801c2000f107603a01a00b00384041e20d1058c041e20e9058c041e20e9068f883bc1a20b18083c41de0d1f107783a4163e20ef0748346020f107783a6020ff07883bff81de0ea073033815c06eef06782bc0dffe0ef05781bffc1de0cf057ff83bc1ce0cfff07783ac15ffe0ef075833fc41de0af037f883bc19e06ff1077833c15ffe0f107781bffc1e20ef057ff83c41de0cff1077839c15fe20ef073833ffc1e20ef073f883bc1d606ff107783ac15fe20ef075833ffc1e20ef075fd03b81d80eb06502a80d5f00e907303901900a80347c83a4192069,0xd4f0d200cf10cc20c930c640c350c060bd70ba80b790b4a0b1b0ac50a6f0a400a1109e209b309840955092608f708c80899086a083b080c07b6075f070906b2065b062b05fb05cb059c056c053d050e04de04ae0458042903fa03cb039c036d033e030f02e002b102820253022401f501c6019701680139010a00db0085002f0000))) else (if page < 13 then (if page < 12 then (0x10007f83e81ec0de05f01fa000ff07d03b81bc0be03f4001fe0f6077037817c07eff07d03d81dc0de05f01fbfc1de0bf03fff83bc1be07fff077837c17ffe0f707781fffc1ee0ef05fff83dc1de0dfff07d83bc0fffe0fb07782fffc1f60ef06fff83ec1ee0ef8083fc1ee0df8003f41f40f407602f00f90007e83e81d80dc05e01f3f41f40f4076037017807c8003f41e80ec06e02f00f90107e837417b0107e83d417b0107e83d41bbfa0fb07a8376020fd07d82f6020fd07d8376020fd07d83d7f81f60f2075036817407afd07d82ec0f7fa0fb06d81eff41f60eb05dfe83ec1d60dbfd07d83cc0f7fa0fb07982effc1fa0fb075ff83f41f60f38003e41ec0f407403601710007c83d81e80e806c01e2000f907b03d01b00b803c7c83d81e80e806c02e00f10007c83d81d00d805c01e2000f907a03a01b00b803c7c83a41720798083e41720798083e41b20798083e41d20798083e41d20b9f907a82e40f3f20f507481e7e41ea0e905cfc83dc172079f907b83a40f3f20f707482e6020f907b81e6020f907b83a7e41ee0f505cfc83dc1ea0e9fe07c03dc1e40e606b02dbf81f00f707903981ac076fe07c03dc1e40e605b01dbe01ee0f2073035816c076f706b82dc0effe0f705b81dffc1ee0d703bff83dc1ae0b7,0xebd0e660e0f0db80d620d330d040cd50ca60c770c480c190bea0bbb0b8c0b5c0b050aae0a580a0109d109a109710942091208e208b2085c082d07fe07cf07a007710742071306e4068d063605df0589053204db04ac047c044c041c03ec03bd038e035f0330030102d202a202720243021401be0168011200bc008d005e002f0000) else (0x1bf05f6fc07db905c6e4071b705b6dc06db505a6d4069b30596cc065af0576bc05da90546a4051a705369c04da10506840419900c65c12d9700b6541299500a6440218f04763c01d890447f83f81fa0fc07d83e81f00f707a03c01de0ee07603ac1d40e9074039c1cc0e5072038c1c40e006f83701b60da06c835c1a80d306803301960ca064031c1888003f81fa0fc07d83e81f00f707a03c01de0ee07603ac1d40e9074039c1cc0e5072038c1c40e006f83701b60da06c835c1a80d306803301960ca064031c1888003fc1fc0fd07e03ec1f40f807b83d01de0ee07603ac1d40e9074039c1cc0e5072038c1c40e006f83701b60da06c835c1a80d306803301960ca064031c1888003fc1fc0fd07e03ec1f40f807b83d01e00ef07603ac1d40e9074039c1cc0e5072038c1c40e006f83701b60da06c835c1a80d306803301960ca064031c1888003fc1fc0fd07e03ec1f40f807b83d01e00ef07703b01d40e9074039c1cc0e5072038c1c40e006f83701b60da06c835c1a80d306803301960ca064031c1888003fc1fc0fd07e03ec1f40f807b83d01e00ef07703b01d60ea074039c1cc0e5072038c1c40e006f83701b60da06c835c1a80d306803301960ca064031c1888003fc1fc0fd07e03ec1f40f807b83d01e00ef07703b01d60ea07483a01ce0e5072038c1c40e006f83701b60da06c835c1a80d306803301960ca064031c1888003fc1fc0fd07e03ec1f40f807b83d01e00ef07703b01d60ea07483a01ce0e6072038c1c40e006f83701b60da06c835c1a80d306803301960ca064031c1888003fc1fc0fd07e03ec1f40f807b83d01e00ef07703b01d60ea07483a01ce0e607283901c60e207003701b60da06c835c1a80d306803301960ca064031c1888003fc1fc0fd07e03ec1f40f807b83d01e00ef07703b01d60ea07483a01ce0e607283901c60e2070037c1b80da06c835c1a80d306803301960ca064031c1888003fc1fc0fd07e03ec1f40f807b83d01e00ef07703b01d60ea07483a01ce0e607283901c60e2070037c1b80db06d035c1a80d306803301960ca064031c1888003fc1fc0fd07e03ec1f40f807b83d01e00ef07703b01d60ea07483a01ce0e607283901c60e2070037c1b80db06d03641a80d306803301960ca064031c1888003fc1fc0fd07e03ec1f40f807b83d01e00ef07703b01d60ea07483a01ce0e607283901c60e2070037c1b80db06d03641ae0d306803301960ca064031c1888003fc1fc0fd07e03ec1f40f807b83d01e00ef07703b01d60ea07483a01ce0e607283901c60e2070037c1b80db06d03641ae0d406803301960ca064031c1888003fc1fc0fd07e03ec1f40f807b83d01e00ef07703b01d60ea07483a01ce0e607283901c60e2070037c1b80db06d03641ae0d406983401980cb06503201888083f81f80f807003001010107f03e01e00e00600202020f10608206020f10708206020f10708306020f90788206020fd0708206020fd0708306020fd0788206020fd0788306020fd0788386020fd07c8206020fd07c8386020fd07c83c6020ff0788206020ff0788386020ff07c83c6020ff07e8386020ff07e83c6020ff07e83e6000ff07d03d81dc0de03f4001fe0fa07b03b817c07e,0x2495247f24692453243d2427241123fb23e523cf23b923a3238d23772361234b2335231f230922f322dd22c722b1229b2285226f22592243204c1e541c5c1a64186c1674147c1284108c0e940c9c0aa408ac06b404bc0465040e03de03ae037e034e031e02ee02be028e025e022e01fe01ce019e016e013e010e00de00ae00570000)) else (if page < 14 then (0xc0020002ed806c00bb401a002eb805c00ba3005cc022c03130018005c9802e4011601090008002fd41aa0cd03a815409bfe0c504a81fc08a015f506282540ea04500af7831412a06f02280578418a095030811402bae0c504a815c08a015c5060825408a04100ae282dc12a04501b805601080402080ff83fbfe07efe81f3f60fafc83e3f2078fb83dbee076fa83d3ea074f881c3de0eef781bbd20e8f481a3c20e0f08183be0deef817bba0dcee8173b20d8ec8163ae0d6eb815baa0d4ea8153a60d2e9814ba20d0e881439e0cee7813b9a0cce68133960cae5812b92048e3831b8e046e283138a044e0830382040,0x77807560734071206f006db06b9069706820660063e05f505ac0563051a04d10488043f03f603df03c803b2039c03860370035a0344032e0318030202ec02d602c002aa0294027e02680252023c0226021001fa01e401ce01b801a2018c01760160014a0134011e010800f200dc00c600b0009a0084006e00580042002c00160000) else (0x7c01e0027e00930387801c0027c0093030700180027ac09302b6b0158027a809302a6a01500279c0930276701380279804c009e4024c09190048009e1824e4c087800930206001000276c09301b5b00d80276809301a5a00d00275c0930175700b80275009301451824e4c0474601398049806260030013fe04801f8021f809003e0043e01200780087802400e0010e00480180021ac09002b00435012005400867024009c010cc04801300219009002400430c120010900218043001200400085b024006c010b404800d00215c0900170042a0120028008518240021200230084c024003001093048004240026010fe03f002ff00f800bf803c002fc0116070f0038002f800c000bd602b002f500a800bce027002f3009800bc804581232009000b,0x90f08ed08cb08a9088708650843082107ff07dd07bb0799077707550733071e070906e706c506a30681065f063d061b05f905d705c205ad059805760554052504f604c704980469043a040b03dc03ad037e035c033a030b02dc02ad027e024f022d020b01dc01ba0198017601540132011000ee00cc00aa00880066004400220000))))) else (if page < 23 then (if page < 19 then (if page < 17 then (if page < 16 then (0xe00540180051ac0a802b00a3501500540146702a009c028cc0540130051900a802400a3001500400145b02a006c028b405400d00515c0a801700a3f814607efe03f008ff014607cfc03e008fe0146078f803c008fc0146070f0038008f80146060e0030008f58146056d602b008f50146054d402a008f3814604ece027008f3014604ccc026008f20146048c8024008e8c087800a30206001000476c0a301b5b00d8047680a301a5a00d00475c0a30175700b8047500a30147f02600fc018fc04c01f0031f009803c0063c013007000c7002600c0018d604c0158031a809802a00633813004e00c660260098018c804c01200318609800c4c010c031800980200062d813003600c5a0260068018ae04c00b80315009801400628c130018980118063f812607efe03f004ff012607cfc03e004fe0126078,0x9b80989095a092b08fc08cd089e086f0840081107e207c0079e077c075a0738071606f406d206b0068e066c064a0628060605e405c205a0057e055c053a0525050304e104bf049d047b04590437041503f303c4039503660337030802d902aa027b024c021d01fb01d901aa017b014c011d00ee00cc00aa00880066004400220000) else (0x3580ac043d40618153500a8043ce061813b3809c043cc061813330098043c8061812320090043fe06001f8081f80c003e0103e01800780207803000e0040e00600180081ac0c002b01035018005402067030009c040cc0600130081900c002401030c180040c00218103f816c07e01b7e02d80f8036f805b01e006de00b603800db8016c06001b6b02d80ac036d405b015006d9c0b602700db3016c04c01b6402d8090036b602180db0016c04001b7f02d00fc034fc05a01f0069f00b403c00d3c016807001a7002d00c0034d605a0158069a80b402a00d33816804e01a6602d0098034c805a01200696804301a6002d0080034b605a00d8069fc0ae03f00bbf015c07c0177c02b80f002ef005701c005dc00ae03000bb5815c0560176a02b80a802ece057013805d980ae02600bb2015c04801757010c05d800ae02000bad815c0360175a02b806802efe05401f8051f80a803e00a3e01500780147802a00e0028,0xb0a0ae80ac60aa40a820a600a3e0a1c09fa09d809a9097a094b091c08ed08be088f08600831080207e007be078f07600731070206d306a406750646061705e805c6059705680539050a04db04ac047d044e041f03f003c1039f03700341031202e302b402850256022701f801c9019a016b0149011a00eb00bc008d005e002f0000)) else (if page < 18 then (0x7802400f14012005a802400b4602393009c3801e1400bb10d63fc0fc03f01f3f81f007e03c7e03e00f8078fe07801f80e1f80f003e01c3e01e00780387f03800fc060fc07001f00c1f00e003c0183c01c00700307f03580fc056fc06b01f00adf00d603c015bc01ac07002b7003580c0056fe06a01f80a9f80d403e0153e01a807802a7803500e0054e006a01800a9ac0d402b0153f819c07e0277e03380f804ef806701e009de00ce038013b8019c0600276b03380ac04ed4067015009dfc0cc03f0133f019807c0267c03300f004cf006601c0099c00cc0300133581980560266a03300a804cce0660138099fc0c803f0123f019007c0247c03200f0048f006401c0091c00c80300123581900560246a03200a8048ce0640138091980c80260123f818607efe03f010ff018607cfc03e010fe0186078f803c010fc0186070f0038010f80186060e0030010f58186056,0xa830a650a440a250a1009fb09e609d109b9098a095b092c08fd08ce089f08700841081207e307b407850756072706f806c9069a066b063c060d05de05af05800551052204f304c4049504660437040803d903aa037b034c031d02ee02bf029002610232020301d401a5017601540132011000ee00cc00aa00880066004400220000) else (0xe6053019fb03980cfd81cc0a7ec0ee073ea073019f5039814f6819409bdc0ce027ee069033f50348197cc0e7d606be7033f281975819fd816c0a72c0871c087e80d403b0407a01d8203d01afa03b01ac101e80efd80ec067d80cc057ec07e03b82031014c101880bf101780a7b40db7a03db1018ed01efa00dda0259401be8097680c71006fa031da02bac01be80aeb012d580af580bc057d80bc0574a025ca029012ea029012ce023fc03e00ffc03e017db02dcf807fb00ffc03b1a00d9a01d006cd00680165802eb005ce017003dc012007,0x694067306520631061005ef05ce05ad058c056b054a05350520050b04f604e204c104ad0499047904580437041703f603d503b50394037303520332031d030802f302df02cc02b802a50292027e026b025802440231021e020b01f601d501b501a0017f015f014c012c010c00f700e200cf00bd00a8008700660052003f001f0000))) else (if page < 21 then (if page < 20 then (0xed046f682f6f411bda0a5a5046de8297b41636208dbd058d88297b41575608dbd055d58296c4157d60af055dd82bc157ca0b5052da829410b520a5042da82a414b660a3ab051d3828e94147be0bf04fef827c11f7e09f047ef827c12f7e09f04bcf825c11fbe0a104fdf828413f4209f047d0827c12fb40ba04f027012408adb05ded824f6c13f7609fd3049d9824e5c1272a093cd04882364411a085c7053821f1c12e087a704b821f1c11e087a7047821e5c11e087c505282171412a085a504a82165411a085c2051024811408604261821e8c10f26087c3042d182164c10b0e085,0x71406ff06ea06d506c006ab06960681066c06570642062d0618060305ee05d905b7059505730551052f050d04f804e304ce04b90497047504530431040f03ed03cb03a903870365031c030702f202dd02c802b3029e0289027402520230020e01ec01ca01a8018601640142012000fe00dc0093007e00690054003f002a00150000) else (0x3f41da0e5f10768337f41e20edf10768397f41da0ebf107683afac1960abfb07582afbc1d60abef075832fec1de0ebe7063829fdc1ce0a7f7073831fbc1ce0c7f7077839fa41ce0a7e9073831fdc1d20e7ef074839f9418a0a5f50728297d41ca0c5e90728297a41ca0c5f50748397c81d40e60720308145e60a3eb051f983af9c147e60e7eb073f2828fcc1cbd60e5fb06d832f6c1a60cbdf06d832fec1ba0dbdd06d832f741b60d3df06e836f2c1878e0c3c5061fe82f416bfa0c105efe82f41777a0bb05afd82ec157f60bb059dd82cc157f60bf05ddf82ec1577e0bb059f882c4123e20c1058e082c4123e20b1054d882a4123e20b1057d882bc123d80bc05802a814808c,0x832081007ee07cc07aa0788076607440722070006de06bc069a067806560634061205f005ce05ac058a056805460524050204e004be04750460044b04360421040c03f703e203cd03b80396037403520330030e02ec02ca02b502a0028b026902470225020301e101bf019d017b01590137011500f300d100af008d006b00490000)) else (if page < 22 then (0xf405c02d412808d01a4001e20ee07403400e10f021008802400a0030013601ae0b804c825011008700c4001fe0fe07e83f01f60fa07c03dc1e80f007783b81d80eb07503a41d00e7072038c1c40e006f83701b60da06c835c1a80d306803301960ca064031c18806543c0b403a00f007002400ad805c02d41320960440214031ee0f207783a81c80c20517e83e41ea0ea0730308145f20f507503981840b50514001fe0fa07b033c17c07e8003fc1d60de06782f813c09c04902280fd4c072832418a06c02e014009a00cf207883bc1c80c2057828a000fd07b83d01e60b805a81f00690007f83f41e80ec05e027813809204501f3b817c0af053023805d840a7051024811e08a04268028012208e0440043981ac0ce063830810c057027d381de0c703701780ae050027803be41aa0bc05c02d414809901a5801c006102f015c0aa0500268083d01700b50590250069840a204c824812208a044f403901b00d4066032418c0c204402100aa04d0244001fe0eb06f02f815e09e04e024811407ef606f03601ae0c904b021c0adb00b805a82801320880428063a01600a304400a3f81f008003f81e40ec06e03401780b003e01c5a02100e804401e00e00480140060025e01f008003c81d80d005501c5e01f008003c81a00b005501c00d7f419a0bc058028c1237807c01fc0f2074034018406e0359a02d00e803801a80c80297807c02000fe07903a01600ae038ff07e83ec13c09c049022be817c0bc05d82c8155c80d4066031418408402a8137901a80cc064021008802400a0030012f20fe04001fc0ec06e02f00fbf41ea0a303c81d7501680a304e0257901a80cc06402d010807402200f007002400afd07083741740a304f6a02d013809504902100aa035e806c033c19208f044013c0913303901a80cc064021008a800c002080f806a0300148083c41920b005182640510007883a01c20cd05801c35c1700b705181fc08203f9402a00d003801480980117807c02000fe07903a01a006e035f306982cfec1e60d3f707982cfec1ee0f3f507982cfd41e60d3f707a83cff41da0cd,0x17f817af1765170e16ab14b3145c13f913a3134d12f712a0121511a4114e10dd105210090fb30f6a0f070e960e330dc20d790d230c7f0bf40b910b2e0af20a5b09df097b090a08c1085007f90788073206e90686060a05a6056a052e0498044f03ec0389033202ce0285022e01d80181011000ee00cc00aa00880066004400220000) else (0x4001f20f6074032418209903c6a83241560990440217fc1c20df05d027012408aea05d02b81560a20454001fa0f305982ac0f9e20ec074033c1600af04881c3c41d80e806783241600af0387f83f41e20e805802bc0e18c0b7053026411c088043f403501600a605202200a8028e806102e015e0a9051024811408801468033c15e0910460220021fa0f107403401820b003866832416a0a404c822010bf20e8068033c19a0c906102881320920450122000ff07b03981c80de06102f815e0a204f027012408a03f7403081700b705802a414409204502200510007e83e81e80dc03e7e83d01d00e506202900c9b00b5050026412c08800c6102a414a0a2049022810d4c06601b00c205b028013c09a00ca0030010004101c00c004000da0838010006102e01600a0020a0030010004101f00e0041e20e106082f81780b805802832012e056024006002f9c0ae04b823c11408602780bf3815c09e047822810c04f017f782d815c0a8053828804d8c0a604b023811008780030416a0b00500264081ca0d504c82301100850027883841320910460220021e20e105002441180880084001fa0c105c02c0140040ff07c83dc13c097049021802d4c06601b00b8050026811007bd40b305702ac14408a0157c02a010007903a01a00b003501800a40112805401e40d003501800a40119809c0480234114084f206b03501a60c2049015c0ab0007e83e81f20ec05e02d40f9ae0c9053026411c088043f083741aa0ba04f0248115fa0f905c02d413208501a58419c06e02f014009e04600743c0e406a0330190084022f906a82e016a0b204c80d3b818e0be057821c05de80d506102f81780b805a82c015e0a204b825012408a01a00baf81600af055025c1220870176a8334148094046022010a004c20510248114084003c001f20f107603341920b003866832416a0a404c8230110085fd06e833417409e04e02481156007001840b805702a814009e020cd06483141840a2049022810de80bc05c02d413208501a7f03801be0d306702780bdfe0ee07603ac19e0cd055027813809204501ab4019e0c205802881400920488228110010,0x1883181f17d61780173716ed168a162715d1157b1518149b144513ef13991302124311b9116f111910c3106d0ffc0f980f340edd0e7a0e310dce0d6b0d150ccc0c750c1f0bc90b730b1c0ab90a5509ff0975091108c80865080107ab075506ff069b064405ee05a504da0477041403cb0367030402a1023001cd01770121008a0000)))) else (if page < 27 then (if page < 25 then (if page < 24 then (0x1980c6e0ba01d65e31a82e80758e0c1e0b401a68a3308308085a20cbe0c2021663061010b45833809db6c1b405aed60fc03e6ec362eda359eb2345e6031ce38308e36307e34306e102eae0e2e9e0c2e8da42bed0018004101f00dc06a0300106b833c16e0a6047022010fae0cf053025811c088043cb815c06e01b80c005e02a0076082fc1200360170042000ff07f03f41f80fb07d03e01ee0f407803bc1dc0ec07583a81d20e807303901c60e2070037c1b80db06d03641ae0d406983401980cb065032018e0c45f02c015e0a6052823805daa0cd0548250118088042f2c09e04df806c03001680a8050026412808801c0063e01d00b0052026410e07801c80a3a01700a90468220051d00d405801e40a804101cfc83601ae0b704c8250110018d806b82e016e09904a0220031f20e8054829813208801474035c1aa0c9062022010e048b0830010004101e00e0060020ee07682bc14c08e0177c832416a0b00548220051d00af054829011008701450018008002080f00700290107883241400910460220021fe0f907883a01a00cf0386b0344f883b81d80d006482a40e10007883a01a00bd0387603701aa0d0066832819208ce805c02c015208804280a3a01700b505802a410e028f405e02e016a0a904a00d3fc1ee0ea072035c1840a2f106e035419a0c90460133f41e80f1072832410a064a603300b805002681280894107c02000f207603a0160071780b705a82c814809904a00d3fc1fa0fa07b03b01c20be05e02e812408a03f01f3fc1fa0fa07c83b01780b503e7e83cc1780b805b82d4148034fd06a82f01700b504280d3f41f40f4076038417807ce805c02a414c0880147883a01b00d50668324110048,0x138d135b132912f712c51293126e1249122411ff11e711cf11b7119f1187116f1157113f1127110f10f71093103d0fe70f830f3a0d4f0cf90ca30c800bf60b860b3d0ae70a840a2109cb0968090408bb0865080f07ab075506ff06e70691064705e4058e053804e2048c043603e00389032502c2021e01bb0158010200ac00630000) else (0xfe045021810807ef805401e40e806802c015c07003701780a4049a80c105f82d81680ae05401f80dc06802a00e001de20ef06702b80fc06ffc045021810807cf107483200f20690245501a808803a01700b0055024010804401800900400140090034001fa0ef07603981c80dc06102f014407cfd07a83500f207502a7e83e41e20ec07403401600708003f41f40ec06a82f00f90007e83d01d80e006a033017809c03e01729a0c005702000dc04101f00e005e00e9702b80dc03e01e80c005e00eff07e83c41aa0bc04f027012408a03e6002b810007f036813c082038017803a820ae03700f806002f015003bfc1fa0f407882f013c09c04902280f9e80bc05b82d412808d01a44012008402200c004802000a0048018009fc0ef06a03381980c506102b810806e02a8137f81de0e506702b80ddac0c6a0c205d01080750007c03041780b405802a014009802000e30417207901cdec0e406a0330190084022ba81c80d406603201080451703901a80cc064021008aea0aa03500e805c02b011002aea05a01d007803801200552c0b403a00f007002400aa2816807401e00e00480153302d00e803c01c009002a2e05a01d00780380120055ec084022009002800c00493810804401200500180097907201d00d806803281100494103600f006002a01200328209c02e00f004001d00a0032c209c02e00f004001d00a0032ea16a414409e011007ae9169c14409e011007ae8169414409e011007aea16ac144022ba45a9051008ae8169c144022b5057d04e0260038018b5458104e0072d415fc13801cb4c57d04e0072d415fc130018b005550490240024010afc5530490240024010afc555049004abe154c124012aa808a0420028009550114086005001aa90228015d041e40f003901c3b51d041e4072e8071707501aba01c5c1cc066e2c6ed07201933118e417403a,0x15601524148d13e913a01364131b124f11c4117b111810c110360fb80f540ed70e5a0df60d790d230c990c020bb90b6d0ae20ab30a5c0a0509ae094a08f3089c084507ee0797074006e90685062e05ca0566051a04ce04820450041e03ec03a0036e033c030a02d8028c0240020e01dc019d015e013900fa00c80096006400320000)) else (if page < 26 then (0x3b41a00a004882200217906002a012008804001a009003e01c0060020004fd07d83c41d20c9061028813c09c049022bfc1fa0f106c03541a00c905e028811007c0380123c81e20ea07483241840a2f806002000fe07903401840ae04101e00e005ffc0f807302f814609904b82540fe07901b6c02dc14009904a02200310007e83b01aa0c505e02540f97807c02000fe07903401840ae038fd07603981c80d506803241780a004e026412208f044021c0f804800c7e83ec1d40e607203081760a2fd07d83981c80db061028bf41f60e607203081660a204f027012408afe07e83c41de0ec07483541a00ce06482f015c0a004c823c11008403e01200310007e83bc1d80e607203541a00c905e028013208f044021c0f804800c7f83c41b00d506703081820bc05702a014009c04c824411e08804201f00dc06802080e0031f80b605a02b815007f03e01b80d004101c003bc41d00d8068032418208f04402100f80700247883b01a00c206082f015e0a0049024411e08403e01c3f81e20ec07483541a00c906082f0140099047822010807e03e01c0090018fe0700300102079e006002040fe079fd07c03c41d00e006a034019e0cc064830017809c04c824011008003e01e40e004801c0060021fc0f807883a01c00d4068033c1980c906002f0138099048022010007c03c81c009003800c0043f81f00f107603a01c00d006783301920c0058024011008003c81d80e006902f015409003800874035c1a00cf06482641100489402a0120088034012007003001200600200049402a01100680240108070030014809004401800900400140049402a0110068024010807003001480980440180090040014006d8068032418608802470034019e0c9062026411007903001640aa048d7068033c1920c404c8220091800ae04981fc07f7e07f02000fe0790370178082037e0066030015c09004001fc0b805802780e0020004a603300d8061028013c09a04201d008803c01c00900300140060027603141780b00550216f00f805e026412008504001fc0f206802c0154070010f405e02dc16a09904280d3981ac0ce06383081200860278042680f806c03001680a8050026412008803a01540700180086702b812008f0430043e01e20e006a034019c0cc064830017809c04c824011008704001f00f207002400e0030010bf05381fc0ef063825811c08003f81d80bc057028013c08201800b804802000a0037f03bc1d00d406803381980c9063030815c08804201b80aa04d0247f03bc1cc0ce06102b811e08604201bb601400990498220031840ae049022810c0840176b0308114086042015b301140860420133f81e20ef07003581a80ce066032418c0c5061030015c09e04c825810808003c81840b00380077f03e010007f03c81d80dc06802f0160082038017ff03e01de0d6067030015c08003c81a00c205802700e3f81f008003f81e40dc06803081600ae03e01c7883bc19c0ae037813ff81ec0e006c035c19c0c604f02580bc056d806a033014009c04c82581240880420154098018fe07003581800ae04001840b805802b014009e0380077f03580c205f027ea03081140860420152000fd07783b01cc0e407003501980c205e027012607c0308157c01d20c903c81c00d36107a835015008803401700b0055024010807003501800a40440180090040014006,0x263625ed254824be241a23c4232d22a3224d21e92178209320301fda1f501e511d6b1c451bae1b171a661974193818fc17c91696156315001468139c12d0128711f0118d115110e0103c0f630f1a0e680e120da20ce30c9a0b740a67098f091208c90873082a07ee06bb0617056604cf048603fc035802a7026b02220156010d0000) else (0xfd07d83cc1cc0e4061028813c09c049022b10148094046022010b4c0a003301900c005c02dc1600aa052023811008704001840aa050027812007002ea605001980c004001fc0c2055028013c09a04202080e005e022009002800df00e006a03201800b4058027013209504401fc0b80500278120071fe0f207883bc1c80c20516402e016e0b0052022010e0480144001fe0f1076039c1600a90385f81fc08003f81d80bc04f02080bff41f60ba04f027012408a03dff03b81800b605802bc13209704380f805dfc0ee06002d81600af053027811c03e0177f030010007f03c817809e04101e00e006e02f9a02d00f207702c80f00700350120053f81fa0ec07003701aa0c005e02d00fe07c03c81840a004f021010407003501780a404401c00a0048015fe0fd07883a01780ba058029014408c04501c2000ff07e83b01c00d406602f017609c03e0172a80fd07b03d41a80b805b827013209604a824010e07403901980b805802680d8021a80b404e02541200840087e83c81d80ea07403601aa0c906203081480a2044021c091e009904b81c006e017fe07803001720ae04c82000ec07002f013c070037bf03f81de08003f81d80bc04f01f7c03c01d20e60720324150070d806082dc140099044021c0310007f83041780b70580280133f00f50738350168074f506a033018a0c2042015409bd302b81576603701af8033815c09704781c3c01b00d40500270132095047822010e07000c5b82c015e0a905202641100289402d00e806801e00e006002a0120050012680f004c825410a0790380154082038014ff82c015e0aa053023805d7c0b705802bc15408e04380bbf41ea0ea07303541840a2ff06c035c1a40c604b015a9c0ce064829812c08e044021c0dc05e028013c01dfe0fa05e02ec16e0aa019ff83f41e80ec06e02f00f96104e01840b804d0208074029f703c815fc01a80b404e0254108070ef83fc1affe0fa07b83b01c80cf06102f81780b7055028813c09c04b824811403af407583901a00cc06583281900c706201fe0f807b03c01d80e407003501a00cf06603181800be05e02e015c0aa054027813808603f01f00e807002b811007403801b00c003d35060020008203e01e00e0061e00bc05c026410a07903a81c00aba701780a7e015008804001e40d005802a812008403801a80c005e02901100600240100050013c012208f03800bc01ff00c004001e40ec05802a810407c03801a80c3e01800ae04001e40ec07402c010407c03801800bc04c00ef8054022010007903a01a00b004802100e006a03001780a40440180090040014004f805a02000f2074034016007803801a8090029e00d8064831c15c0a004c825011e08804301c0031c00dd06c035c1a80cc06302700f207702e00def20c005402000d004101f00e006002901378035816c09704782180e14c072832418a05c028013407bb00d406803301920c606102201080550268123e01e00e006a83401780a004e02640f807002400e0030010,0x22202196214d20401f4d1e751e1f1daf1d4b1cda1c771bed1b631acc1a4e1901186a17d216c5166f15b1156814c4145313f0138d132912e0127d125a123711ee115710f4106a0fdf0f890f260ed00e7a0dd50d7f0d290cc50ca20c4c0c290b44091908b508450822071606cd06360578046c03d50331029a020f01b9015500be0000))) else (if page < 29 then (if page < 28 then (0xbf03f815008003c81780ae04f02080bc051e20c905a023411007902080e7c41920b80548234110028b805a82c01520a604400a3e01e00c005a01c00739c0c8057027811e08602470033810006e030816c0b0050027813401d4105701b807c030017809801de40ea06a033010806a022009002800c0048003fc1fa0f406a82e813c09c04902280f9f00e004001fc0f206102a814009e04d01c00dc06bfa0f40788394192085ff07e83e41ea0ef06102bc145fe0fd07c83d41de0e606102bc145fe0f907b83c019c0c704301c3e41e00d806702b814008f04401c008203f00c6482240900180087c03c41d20c905a024011008002c015409004101e00e0030010ff07e83d41e20ef07203541840a2fe07c032418e0c005802a812008e04381b80d006101e00e0021600af055029811c07f02080fc05d0007e83c41de0e906c03541a00ce064830014009c04a824011e08803e01e40c204801e00e0030010fe06002000fe076030813c08203c01c00bffc1fa0fb07883bc1c80c205178030013209504282000f207002a80f8078038014c001fe0fe07e83f01f60fa07c03dc1e80f007783b81d80eb07503a41d00e707303941c80e307103801b80db06d035c1a80d306803301960ca064031c18805c82dfde0f0057013f8018007f03081700b00500278104078038017fc83a01840af05482881320920450220051fe0fd07d83981c80c20517782e815c0ab051022a000fd07a03b01aa0bf05e027813809204501f2000f907a03cc1b00b704c81e3e41d00b005482901320880145f81fc0c005b02c015e09904b821c10007f03b017809e03e0177403601a00c9050024411008702400425c12807f03c01d00c005c82b815009904001e00ea072038017809e04801c00dc049aa0c9061029014409404902301140880436a8324148094046022010b0007883b01d00c904881c3d41d00d806a03301920c2051025c12408a04402100aa04d0244001fe0fa07b037815e08f03f50018006102080f80780380187c83c01d20c905a02200e8070024010407001800a00400093505402200d004802100e006002901200880300120080028009fe0f907b83a81c80c20517c83c01d20d4064826412a08503c81c00b805802401040700180087c83c81d40e90648308145f20e906c028013209604401e4031f60da05f827813809204563507e83ec19007f03d8122fc0fe04001fc0ec05e02780dc05ff00f507483981900a803c80a6000ff07d03b81d20e706f01fb5816c09e04b824010c010f807002000fe07903a01840b8058028013c070037ff07e83d41e20e806a03301780ba058027012a0900380042820b603b00f8070037013005bf41e20ef06e03541a20c205e02bc14407cb4e0c804f01fc0b404802080ff901a80cc0640314184055026c001fe0fd07b037817c0a004e0258124091045021c0fdf00b4054022010007903a01a00b004802100f007003501800bc05202200c004802000afd07a03601aa0c404a01840ba04d,0x21fc2171210e20b8206220191fc31f391ed51e4c1dc11d1d1cd41c711c011b9e1b071acb1a00199018c518551714168a16271583137e134e12b7122d11d7118e10f61092102f0f630ee60dd90d4f0cf90ca20bd70b730b0f0a510985092f085708010791073b06e20671060e05aa055404b003f2038e0304029e023b018900700000) else (0x16007e03c41d20e006c03541920c206002dc1600a604f027012c091044021c10007c03c81d40e0061026810407803801b00cc0419e0c90530258122088043ff83c41d20d806b83541920c205b82c014c09e04e025810e07002b00d80677807e83e01b60d806b835418c0b704b025010007903401580a8038c605b82bc12c091044021ec013409403f81fa0fa07603801aa0bc05a02b815008804001f00f2068030813c09a04801e00e006a03001700800300100037d036817c0bc05902a813c09c049022bb817c0b7057823810e02ed005b82c0150091044021c08203f01880434016e0b0057824411008701f80b8021a00be05802bc14c091047022005c010f807803801980c905802700f807002400e0030010bc05501f00d404001e40e805f02e01600ae05502200e3a01a80cf06603241840b805a82c0128091044021c0aa04d02400d00214c09403c01980a8044021c0f207003601840aa04f024010407e03a01c00c005202400e006002000ca705301e00e806c03301920b805a825812208804381c00d8061024010407e03a00e00600196007803a01c00d806603241700b5050824411008703c81c0090018fd07d835c1aa0d304f027012408a03dde01fa0f807a82d41000790340160071e40e6072030815e0ab0515041e00e006482a012c08704001e40e006802681200700370180080030010bc05802a80f8070035010007903a01840b805802b81540880380105001e00e806002e016008804001c00780380107c03c01800b404c825410a0700340184070020f0054829c10e0700177e836817a09e04e02481157807c03c013209704382000e006803080e2f00f804001e40d006102b80e006ff00f007003241700b405802a014209c03e01c009a04801c0060021f00f007003241700b4054028413808703e01c009a04801c0060021e00a704381c0052027f006c03501a00cc06483181100840380122c00f0070032414c09904b023811008704001e40e004d0107483441920a60508258122088043d801e00e807003601920a6050826412208804381e40e004d0245041f00f007403801b00c9062824411008504001c009a04801c00d4041d00d806783241220880438122c00e004001e40c2057028013c0416007002000f206102a814009a020e806c03401920b004882301100870240043441920c505b8298142099048822010fc00cc05002700f80700240060021f20f106402e01600880240104072035fd07883301900a004c82440f204801cfe83c41980c804c82440f204802080e4069fa0f907803241620a004401c00720180087e03e41920a003e01c00900180087883241700b4058024011004101c8043e41720b402080e7e41e00c9058028011007c03800e4031f20f006482d816a0b004401c0082039f907803241700b004401c008203901afc83c01920b004401e40e004101cfc03c016207001c8043c016209103c81c0082039c105881c0021e20c905c02c014409004400d8050010f106483081700b705802a41440920450220051f00c906002d01600a0049024411a08803800e4021fa0f806483041680b0050027012a09104682200e003900c7f03d81800b805b82d415c0a604f025807c036f1068032418608802400a3fc1fa0f107603401840bc05a82c014409e04e024811407c0384001fe0f207883b01c80d006102c0144070,0x26212485242f233d2264220e207f20021fac1f221ea51e281d841cd21bed1aac198518ac182f17b1175b1668158f14f71460141713c1133612c511ed111510cc10420f830f130e470d610cfe0c8d0c1c0b920b150aa50a2809ab09210897082707aa076e06f1067405f70587053e04e804b9043c03a50301024301ac0156008b0000)) else (if page < 30 then (0x1f00e006c832418009904001fc0d00610268100070020fa07903c41dc0ec07483281920c2055028be01c00c9063830010e08003f81a00c204d02000e0041fa0fa07883a41b00d506482e016a099044021c0f804800c7c03a41c00cc06482e416009c03e01c009003800c0042000ff07d03d81c00dd06a033017c09c03f0172000fd07d03e01ea0f107783b01d20e006e83501980c906102a014409804402000f8079034018409a04802100e005202201000600240100057f83f41e20ec07303901a00c205a82c014407c0384001fe0fd07d03c41de0ec072030816a0a203e7f03e01e20e907003241800be05b82c816009804b023810004d02400e00400180086783241800b7054026012c08704001fc0d004801c008003001094830010004101f00e0041f00d006703081600ae051027812208804301e0021a00ce06102c015c0a204f024812208a044021809e02f0086803381840c005802b813c0910440218080010d006702c015c09e0488230114088043013c05e0108003f41f40f307602d40f90007f83f41e20e906c03541920b0051027813809104402180f80700240043e01c00c00518207fc1fa0f1068030816a0b004f027010e07c0387c03801800900408043f81f00e00600207f01f00e006002040f9f00c906002a0132090047021c10007f034018409003801b8080030010a003f01c00c0054024411e08804001f00f2068030815409a04801c00dc0400180080012c00e004001e40c20550278134041f00c004001fc0f206802c01040700370105e418008002080f8070020fe057010407e037fe07c03981bc0d806b831816c09603b015b541920b504a0244110085f806002000fe07903401840aa04101c00dc041880b504a0244110085c2060022810c0840205801c00d406602000f206102f017009e020b0038010007f030817009e04d0107203501980c506102d8108036fe06c03501a00cc064831811008403f0123741a80cc0308177f01ae0c904c824411008703e00dc052027bc05002500f806a03081800b4054022811008604001e40d006102400e00400180085002500c0054022010a080034012008404101c00a404402000c004802000abc03e010007903401840aa03801aff83f41e20e906c03541920b004f027011008703e01c00914007883401840c005a02c012208804302000f807002701040700300100043501840c005a02a011408804302000d0054024010407002000c00430015008804282000d0048021010407003501800a404402000c004802000ac00540220100068024010808203c01c00c00520240110080030012008002800929060020008203c01c00c00412806702a011006802701200700300120060020004bc03f81f00c9063830811408604202000f20680308138071b60d806b835419e0c604b015bfc1fa0f1068033c160070ce061022810c084027504266072032013408403c01800bc05202701200880192807e02a011408804301f00d004802080e006a0180087f83f41e20d005802bc0e1dc0bb05b82c015e0aa05300bbf41b60d806b835418809402a4a01ac0a804401a00ac04801c00c00480180080013401600910458220021fe0fd07883601aa0d006482f013c09c04401f00e0048b005001f00f107483801b00d506483001720b4058027813809904a024410c08003e01e40e006102681200820380100060021a00c205402441100860270104062010,0x26cd261c259224e12423237222da211720731fdb1ecf1e041dad1d091c4b1bb41b101ab919c6198a18f318aa186e18251740162615b5152b14d41498140e13b8132112d8128f12041193113010a6106a0fe00ed30de00d6f0cb10bbe0ae609f408f5089107ec072d06ca0674062b057904c70471040e03ab030602bd020c007d0000) else (0x6b03541920c0054025012208804282000d0056024010808203801480880400180090040014004c00540220100068024010808203801a80c0052022010006002401000500130015008804001a009004202080f007003501800a404402000c004802000a0027f03e01e20d706a83401920c206002e016e0b0054026411408804302000fe079034018409004101c0080031fc0fd07c03c41d20e006a83301920c206002e016c0b0050827013209104302000fe07c03c818409003800c0043e01c008003f81e40d006102b8134070020a082a0110068024010807003001480900440180090040014004a082a0110068024010807003501800a40440180090040014004fe07e83e01e20e9070035c1aa0c9061030016c0b00508270132097048822811008604001fc0f8079030813409004101c7b03601ae0d5068032418c09604a82200ac048fe07e83e01d20e006603241840c0058027013209104382000f807003081200700180087f03e01ee0e606b02dc16a0b303b6b83501a00cc0648308132088043815409a048f807003241800a804c824410e08003f81e00d006102e015409004101c00dc0400180085e01f00f504001e40d005802a80e3f81c00d0066032418e0c005802a012208704001f80f2068030815409004101c00800300109402a011006802a813409004502100e00600290120088030012008002be01c00d0066030016e0b0054024411008704001fc0f2068030815c09004101c0080030010fe070035019c0c9063030015c09e04c825810007f03c81840a804101c0082820fe04001fc0ec06e02f00fbe01ac0d406002d810007f03c81a00c205602080e0041fa0fa07883b01d20d506802c015e0a6048822010e07c0170043f41e20e906c035c1aa0c906102dc13c09c04b025411408804381f00ac048fe07e83e01e20e907003301920c206002e016009e04e026412208003e018409004001c0080030010fd07a02e016a09904280d3e01c008003f81e40d006102e01600ae0380107c02b815008804001fc0f206802c012008403801b80bc05202200c004802000e0050013f41f00e006a83401920c005c02a013209104282000fe068030813409004001c0080030010f8068033c1920c406002a013209104602000fe06803081200800380120060020004,0x1a3719041812171315b9145213c812fc123010af10180eff0e8f0df80cdf0c6e0b480a62093c084a07e60735066a0578043803e2034b0232010c0000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1949 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<9606 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank) i else 0x600201000001000012012100000100004001060100020501050410
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<9607 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<9607 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<9607 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<9607 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<9607 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<9607 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<9607 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<9607 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<9607 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<9607 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<9607 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<9607 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<9607 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<9607 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<9607 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<9607 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<9607 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<9607 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<9607 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<9607 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<9607 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val)<9607 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val)<9607 ∧ rawSeed (1408+i.val)=rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val)<9607 ∧ rawSeed (1472+i.val)=rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 64, refAt (1536+i.val)<9607 ∧ rawSeed (1536+i.val)=rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg25 : ∀ i : Fin 64, refAt (1600+i.val)<9607 ∧ rawSeed (1600+i.val)=rootMask (refAt (1600+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg26 : ∀ i : Fin 64, refAt (1664+i.val)<9607 ∧ rawSeed (1664+i.val)=rootMask (refAt (1664+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg27 : ∀ i : Fin 64, refAt (1728+i.val)<9607 ∧ rawSeed (1728+i.val)=rootMask (refAt (1728+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg28 : ∀ i : Fin 64, refAt (1792+i.val)<9607 ∧ rawSeed (1792+i.val)=rootMask (refAt (1792+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg29 : ∀ i : Fin 64, refAt (1856+i.val)<9607 ∧ rawSeed (1856+i.val)=rootMask (refAt (1856+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg30 : ∀ i : Fin 29, refAt (1920+i.val)<9607 ∧ rawSeed (1920+i.val)=rootMask (refAt (1920+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1949) : refAt i<9607 ∧ rawSeed i=rootMask (refAt i) := by
  by_cases he0_15 : i<960
  · by_cases he0_7 : i<448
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
    · by_cases he7_11 : i<704
      · by_cases he7_9 : i<576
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
          · have h := seedPg10 ⟨i-640,by omega⟩
            rw [show 640+(i-640)=i by omega] at h
            exact h
      · by_cases he11_13 : i<832
        · by_cases he11_12 : i<768
          · have h := seedPg11 ⟨i-704,by omega⟩
            rw [show 704+(i-704)=i by omega] at h
            exact h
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
  · by_cases he15_23 : i<1472
    · by_cases he15_19 : i<1216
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
          · have h := seedPg18 ⟨i-1152,by omega⟩
            rw [show 1152+(i-1152)=i by omega] at h
            exact h
      · by_cases he19_21 : i<1344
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
          · have h := seedPg22 ⟨i-1408,by omega⟩
            rw [show 1408+(i-1408)=i by omega] at h
            exact h
    · by_cases he23_27 : i<1728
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
      · by_cases he27_29 : i<1856
        · by_cases he27_28 : i<1792
          · have h := seedPg27 ⟨i-1728,by omega⟩
            rw [show 1728+(i-1728)=i by omega] at h
            exact h
          · have h := seedPg28 ⟨i-1792,by omega⟩
            rw [show 1792+(i-1792)=i by omega] at h
            exact h
        · by_cases he29_30 : i<1920
          · have h := seedPg29 ⟨i-1856,by omega⟩
            rw [show 1856+(i-1856)=i by omega] at h
            exact h
          · have h := seedPg30 ⟨i-1920,by omega⟩
            rw [show 1920+(i-1920)=i by omega] at h
            exact h
theorem seedOk (f : Nat → Bool) (h : ∀ j<9607, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1949) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<9607, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1949
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)



set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xee18303829ec1b8a0eee876ec21641dc50e85830380fdc1d2e0e8f07438121c1d0a0edd04fd81ed41dc207ce8766c18b41cd203f70303829ec0a860507074b83a3c1bbe0e87071680aac053a0ef7027d813b409c204f904c5826341db20dc506ba81a5c1e1e0f3f037083b3411a6070d03bb81f64110608df03ff8206c106a08c900a683d4612ae0f4b80e18360a1d9b0f0f079f8377c1d9a0f4500cd808441e9608b30466823041e9f08d707a6c0574022a0b0a87a5c3cf4029e01fd02a882d741d66018f00b5822e41e9301c3041741b86131a098104c48262c09060b99013d80f44052a03f5013680efc0dc20f250699812fc150a09b907a3c287c18b90f4585a7802ec1286095702f08177c10120a830759812bc14560f438057817fa1e7f094b04a481fb21e7b08c7043f81ff40faa070b03b9820641066015100e18252c1e47095706c143b361e1e098d06ef817c40bea0ecd045982334103e08c1041c83c8402ba011504ab8235c02960dc88766c3c8c169e019b0108833b41e4a08ad046383b3411750f25824182b2604f60ac88791c26341bbe00a700568202c102e0813078b83c8410310f0f842e8219410d2085f0413804541e1b08610785c054403860ea9871983a46042a01fc834bc121c1d51062d86ef839a407ee0e87071680aac1dee04fb027c818b40f0a07e704488238411d608b50435823bc1e5e08d9024181a5c131e0e7f041d809841d8602950467809f402a20ecb0429439fe10d6080504a58255c1d3e0e90834bc18b41cd204fb071680aac11c208eb0477822d41e5e08d9024182244053a0ef701fb8377c04f60295034b83c84119d0697827d8238411d60f2f046c80f4404f608f50241821ac09f2080504a582244111e07e503c181c5407ee0ddf07938099c04d601dd041d8255c123a00bb00cd8031c042200cb06628081400ea0eb1042980b3c1cfd062d86ef839a407ee0e87071680aac053a0ef7027d813e414f6062d03ed81c340eee07d9044181de4110a0865046f81ffc11c6094b034b8263c11e609a5037e823240f9200c701088331c123a0835051180984160e0ebf02b180fac03fa0205014a8053403b608738469809f4109907c98432813e40ffe094b044281f6c169e00bb00568250c12ae081b0439820d20dfb09a50479821940ffe094b044181f640eee070d06ef8098c1d8603b306be820d412420957075041a5e10ca04f903ff8252c11c608df045782214110607d903bb81c3409f604e101fb8377c11ea0697046483c8411a601d900a683b2c03fe084d01058084404f20cc505a7802ec059e00b304ab80d3406aa0f23041a41a5e10ca04f903ff8252c1bbe03f70743822140fb60779067d8238c14f604fb024383be4106a0957048e802ec018e0231002281bf4109a0279016780a541cfa08bd03e48234c03b2017d06b781a5a0f9308e3044280f441e1a0e7700ec805f41ade081a837ec29ec00620027034bc3c3c1035062d871680aac1cd204fb01fb8377c0c5a088d043a8330c112a0f2f0241822020c5b0e69053d81b5c1c5a02ab032e8377c07ee0e87014e81a0c0db20ef7027d81aec09f20667034e819e40d9e064b035c81a540da60651032d81a340d860f0b079281f240d4a06fd044581e04116607e3038981dfc0fc208030466823b419f6015d04c78252c0da206af0479826941e7a0675042883cfc018e00ff0663824ec12420939048e819c410720a23013082c1c1402065506be80cc4150e056301f580ee407c20305067b81b140d5a02950342803cc0d16066d04f0829bc14e6027d013f80cfc06860347008a819ac1dce06c103488109c0d5208d7032b819fc0cc606cb034b805ec1a8e06b3031643cfe09f2080304a581f8c169e00bb00568250c12ae081f041c821ce04c209db058380cc410e60a00879ec0fdc1bbe0781074381f8c131e09a5012f823cc09f2080304a581f840efe07130445829ec09f600a705a78031c01920cc70490824a4123a0839051180984160e0a01019882a1c19ee09e1040f83b9c004e07bb81278016a0dfb0ddf01fb83a1c09f604f9037e831fc0fd2080704688224c0f0e071704798252c02a20705005d8250c126e09570663820f404160e5b058341c1611e6071703c38224c100e07e9006380844198e01fd048e807141e12083c837ec377c07ee0e87027d813e40dfa07bb03828066c04220ced07578231c02a201fd00e28070c1d830f09041943abe1bbe0483013e80a5404c209950752832fc02a20e9b80fe8070c105a0ecd041741c16134a08f304c28377c07ee04f9027d83a1c0dfa0a7b05a7802b410820a2301308276c1d7e0a0101f580a5404fa076904a581c140176020b04ab833b4160e0331040c821ce150e09e1067b41da60fee0f2f03fe41c16129600bb049b801141d12091b079781c1410e607690663421061d0e0ea5042080654152b02150757421061082094b074083b340fed0841805d83a9c12ae01730416805741d7507bb864d83cbc193a0483013e81d64052a0b4f04d48066c0422098f03e98340c1c660115074d41d660906027d054a80a541352098e837ec3cc411e609a5079e8031c042206fd03fd83b040fe106fd8798823cc12960f3f042481d640f760841037e80544198e01fd048e83d06038a0f09041243cfe129608f300ed83b2c040a01510637821ec0ede070903e883a94198e0a23048e82c1a1e7b0b4f0053802b40fe20849042281d640f760841037e8202c12960b69005d8211c126e0115066383cee032a0e328798c1d6c1d960151064341d6e0f7a075b04c741f26053a02ab07858377c07ee0e87027d813e41d5a07c9044581e040fc6071303bf81f841006098f04a5823cc04c60ec3079b820e21d5b0ddf063f81fa4100e089303c381c5c11e6026307618252c1e6e083c83e4c0a7405560f0b06ef80fdc1d0e04fb027c83cc41e660f3900a7833b402da0f07010a8082c0422018b007d81c1410e6076903e481fdc1d5a0c9a879cc377c193a087f03fe81f540e16077304798098c1e71) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x853012f8236413d20e49010580844198a0b4f0013802a4162e08208420c18b41bbe0e6901fb83a1c1c5a02ab014e813ec09f20a7b074783a5c0c0e0ecd074283b741e7e084103b18223410ea0885043c821f415660115071983aa4033601c5005d83a8e128605e08420c39a409f203f707478377c1d2e0edd079f8181c14f605430743813ec09da04e10642821040fb6070d03bb81f641106077903ff83b84131e0ea3041a432160fc60ee68420c377c1cd204f9027d80fdc1d0e0e8f074b83b7409c204ed0303829ec0a860eef075283cfc1d360841005d8250c12ae0c8503dc833ec1e8a0d74874dc054403360211074d43bbe14460ee103a681f4c0f9607cf062e804540ac607e30754c05441d51) (ReplayFast.packedGroup 1 0x1cf70eb1073d8214a162f02cf00188214a10eb08f5043582014129608eb044781f940f060715013c8266404f6))))
def a0 : List (Nat × Nat) := [(790,0x1fc0f807483801980c906002c013809904882000f807002400e0030010), (843,0x3fc1fa0f107483541920b004f027013208804381f00e0048), (880,0x1fe0fd07983c41d40e406b83501a00cc06482e016809e04e026411408804381f0090018), (894,0x7003541920c0054026412208504001a00c004801c0080030010), (898,0xa083f81fa0f805c02a013208804282000fc07903401600aa04801c00c0030010), (940,0x1ae0c906102e016e099045022010c08403f810407e018), (941,0x1840b60450218108036), (948,0xf807003581980a804001fc0f206803080e0050020), (989,0x25c0cf057024411e03e01800bc054026), (996,0x14007883b01d20e006483001700b004c823010a08003f8180070020), (1056,0x1fa0f807483801980c906002c013809904882000f807002400e0030010), (1081,0x1c009904b81800ac036), (1082,0x7e03e01a00c005802a0132097048822010e08003e01a00c204801c0080030010), (1354,0x1610a004a01f00d406103001680a8045022010c08003c81a00c204801c0080030010), (1380,0x7b03781b00d7064826410e056), (1419,0x1f80a704381f0052027), (1602,0x7c034019c0c205802b813c09104402180f0010), (1853,0x7f83f01e20e906c035c1aa0c906102c014c09e04e026412c091044021c0f807002b00cc052027), (1855,0x3f01800a8045022010c08003e01a009003801a8080030010), (1858,0xff07e83c41d20d506482c013c09c04c824411008603e01c0090010), (1864,0xb083e010007903a01a00b0038), (1869,0x14107c038019c0cc05a02000f20680308154070020), (1873,0x4001fa0fa07a03b00f803d), (1876,0x7c038010007903a01a00c20550280134070020), (1878,0x1fc0d50648300150099048822810c08003f01a009004101c0080030010), (1879,0xbc05801f00e006b83501a00cc06483081800b805b82a013208a0430214100079034018409004101c0080030010), (1888,0x7e83d01ac0b804c82140ac034), (1902,0x34019c0c005802b813c0910440218080010), (1904,0x1fe0fd07883bc1cc0e406102d414407c), (1925,0x7c038010007903401840aa05002680e006a020), (1926,0x1f00e006a030010007903401840a004d02000e006a020), (1927,0x7c03801a80ce06603001680800340100070020), (1937,0x1f00b4054022010007903a01a00b0048021010407003501800bc05202200c004802000a), (1938,0x3d81bc0d7064826410e056), (1944,0x7c03501840c005b022810c08404001fc0f20680308104070020), (1948,0x3581aa0c90610300150099048822810c080034015809004101c0080030010), (1949,0x12907002000f206102a814009a020), (1950,0xf806b03501680ae054022010007903401840ac04802080e0030010), (1951,0x5702a0082031), (1952,0x1fa0b805b026410a07903a815406c034), (1953,0x10007f83e81ec0de03f010407e02f), (1955,0x1fe0fd07a03c417609e04e024811407c), (1956,0x19c0b403c81d40aa04e), (1957,0x1f00b4054022010007903401600aa04802100f007003501800bc05202200c004802000a), (1958,0xb003800c205702a813c09a020), (1959,0x2c00f807003580f006102a813c09a020), (1960,0x1f00b4054022010007903401600aa048021010407003501800bc05202200c004802000a)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4510225822dc115a014f078b83b2c1089045183b48201a089709e904fd829ec1296097507978112c10fe07d5038581dcc117606a3008a806e408aa0451023b8177418970a6b0296425d613f608c5046d80454029e0e3500cd80854017601fd07248255c0ac20855041e8189e04ce0c5a8225c199c0cc60689032781aa40d320a7b036b819740d0606d9033c81b3c0c9606b90369819440cb6068d0797821fc0faa070b03b9822ec178e011500dc805cc0d7e06b3023b819ac0a5a08190535802b40da2067d05a78066c0462018b00c6832ec1ade04ab033a807b403ba06b102ee81b140d96055f02298112c0ce606550350818d208ef017300dc8252c14f60ae502a6811dc169e00b3005680bea08ef019b00638044c031a0cc50084812ac00a205dd017d8072e19ce0d9c8093c10dc07da03b301f78330c1d0e06ff03ae81efc10ba08570435821a41d7a086d053d823d41c620e3701e880f5c13460efb02a28243413ee085f06448218c022a01b900a7807641c6a019f00d18085404660ad700868051c0406022b01118246401c200df04ba825b40ac2012704a680044034a02dd03f940046155a0c4b05528072c0022095b00b1830c208030e69071680fdc09f204e10276813ec1dee0401023b81e340f3607a7038e81e7c0f5a07ab03c7829ec0c36023d00ab808dc0a86079703d7814641ba20ee1015a828841d1e0e97063581e4c18e203a703c881e84123a0eb301c480e0c128e011503ca8009c19a50477820083bdc1cd204fb02768138409f203f70716811dc0c4e029f015380abc0e42072f038d81bbc0e820733039d81cfc0e460cfb053d82884047a0157011b831ac0a860c7101d381d0c0a320ee1075980e2405fe0383074b81c9c0e4a0729039a82474128e0027008a8334e008a0195002f803f403220059002a824bc125a06978082803da08ef0401077b839a409f604ed0270813e407ee0ddf071683b541da60ed7076d8183c1d1e0e97053d80a7405560e8702a1811dc0d2e070d03bb81f641106077904428219411be07ff040d822f411920cfb06ba83b841e7e0cd3041a8070c12ae06e1054d802bc01460ee5042682324117a08af044283c8404f2017f046941b86123a00c7006582cbc198e0351847d801c202ff057902ff80d4402fe04cb0543828ac16b906978716810041dae029d073480fdc1da60ed5074b83a3c1db60ddf034b83b74047a088d077341a5e1bbe0e69020083b541da60ed7071680a7408ee03f7053d8183c0a860507074380aac1d2e0e8f076d83bdc09f604ed027c823d4131a0ed906ba81b840d2e023d079f8222c1166071303bf81f84100608cd040f82304107208d700ae80454123a09570585806540332019b06628331c1536002d00138005c015e0851003a809e40af20ed1818880d2a0d2f06ff03ae81efc10ba0857043481fcc101a085f04138218410c6015704a3804540386015d05858065403420c730597411de0d2e0e848200c39a409f604f901fb8377c1c5a0401023b81bd40e8e06f303a281e340f36078b03cc81e9c0e3a079f03d681eac0f1e02b50151829ec14420619067d8150c0bc20c6b07798177a08ef04fb01fb80a7c054e02af039081cbc0e3606ef03a081ccc0e76073f067d829ec1442061902a18178418d605df039b83acc038a04af0754828ac145a0115039a83a5c0a120743067b83cbc15060739024180f1e078e04768200c39a409da04e101fb8377c1c5a040103c681e6c0f4e071d03cf81eb40f2e0a7b001280aec136609bf04dd82704137a025f04fd80d141b8a06070767c31ac0bbe08418759812ba068b078d037a81d1c0f36071d01fb8377c04be09a504c7823d40f2e04f903c78252c0f5607a703cc81e2c0e8a06f3027d81ebc1e5e07a501e882d0c068a07a300a883b2c0f2a0eeb016781e84198a0115079d40d160f1a06f503a381e6c0e3a03f706ef8097c134a098f027d81e9c0f5607af079781e9407a20b430270811ec08de047500ee811040b1603450776410061dee0e69027d813b409c203f706ef838b408020721039781d040e66073b039f81cac14f60025015c826cc137e09bb04e0821041272029502418121c0e7207370797805740e8604af06e28181c16ba05ff02a18287615060d74849cc1c840dde071b03978263c0e56073f027d813e41bbe0261013183a940e4e0151043ac255c1bb908418716810040e76072b001280ae4137a09c104df839a409f2072304a581d0414f6073f039981bb40e5a071f038c81cbc0e4204fb02768138407ee0ddf047a82104198a00c705a7802ec1286087503a1837141d2e06070635832a210eb072b039f81cec1bbe0ed10797802b40e520739039280b24164d0841853d813e40e46072f0390813ec09da04e101fb818b40e860dc507478181c0bfe072502a18009c1aea05790394418b60e7e073b06ef83b441e5e0729039c80b3c164d0401877b839a409f604ed027c80fdc1bbe0e2d014e80aac1d0e062d042081c540f0607e5044781e1411c208eb045a821ac100a094b043a831dc1cfe08f304d2820ec04be0261075f83b0c077203e104678054402ba0ecf00cd8031c042200ff07198331c03fa0115049d824e4038a00f5058382874137208c30260810041e8b0515021343b3e119e083b04ed8098411e6086b04028252c11d608e1005d83b3c12860853058383b36066201c5073dc0c0c0acd08758420821ac1cd204f904028252c116a08eb047082244111e07e503c181c540c5a0e2d015580a741dee04fb01fb8377c11ea0875073d8233c1e420151046c83b341186011507198065403360215066282d3c03fe0e49058b8078410a60eef81c980d321d9b08e100ae8054411ea04f904028223c0fca0783038a813ec07ee0ddf028a8091407960e7d058b83314032a0e3300c78045402e301710210439ee11ea086b027c82014129608e104488223c0fca0783038a813ec1bbe0487014a8099c04d6083b04ab824740176019b00638032c198a0075058b839f411860115071a839ec11b1) (ReplayFast.packedGroup 2 0x57b06e982b940ea50769865d811de014e0455811882d3a08970ddf021b8121c07de0a6301f680ed40d0a03b1066181ab40d7a0e31071b80f441342099d01eb8268c13ee0659022580b8405ba036701af8252c08aa08b7045682114029e0eca822ac25d41e5e08bb04198212c03720173065d8029c04620bd68225c23d41312098b034e83a1c0d2a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x95700b98252c123a00bb03708066c018e023100898062c008a010900f68093400a209b586eb8088a12eb0c7f074a805cc193a098f04da826bc0eae04c904ab811cc03ba) (ReplayFast.packedGroup 0 0x1461532))))
def a1 : List (Nat × Nat) := [(8,0x2c20f404e01f00ea07203501980c806102d015009a04201d008804001e0090030014006), (40,0x7f03c41c00ce06483001680b005782a81500a6051826412208804001fc0f206e03401840a004f024011808404101c00d404402000c004802000a), (147,0x3f81f00f107403801b00d506603241800b004e024411008003e01c00c204802000e0040010), (184,0xee068033c18c08e030817c0ae04e), (191,0x2000ff07e83e81e60e006b033817c0b805b827812c07e03e015c09e036), (229,0x3f41f60e6072030817e0a204f027012408a), (418,0x7f03e01e20e907003781920c005f02c0130096047020009a04801c0080030010), (424,0x13405a01d007803801a8090012005), (483,0x7b03781b00d7069033c192056), (512,0xf807483801980c905802700f807002400e0030010), (549,0x1f007f03f41f00f107783a01c00d506603241800b004f027013209104382000f8079034018409004101c0080030010), (552,0xfe07c03801ac0cc05402000f206803080e0050020), (554,0x5fc18008002080f8070020), (571,0xbf830010007f02080e006e020), (787,0x7a03541780b705a826411a034), (790,0x3e01c00c906002a0132090047021c10007f03401340900380138080030010), (843,0x2980cc036017c0b8050027813401e00c), (880,0x5041680a804401e40e8068024010807803801a80c005202200c004802000a), (948,0x3f818008003f81e40dc05e02080e006e020), (1056,0x3801ba0da06a0330138061), (1082,0x7c03c41d20c905a024011008002c015409004101c00d4030010), (1180,0x7c03c41d20c9060026412a09004302000c204801c0080030010), (1210,0x3f81e20ef07203801b00ce061030016e0b4051027812c08a04302101000790308158082038), (1242,0x2fc0fe05802bc1540a604702000fe076037017808202e), (1294,0x7f83dc1ea0f107783901840a2), (1573,0x3f81f60ef073033815c06e), (1853,0xfc07c03d41c80d405b82d4166074), (1894,0x1f80f807a83901a80bc05c02dc16a0a404a01e40aa034), (1895,0x4001fa0fa07603801b40cc05e02700f8061), (1896,0x7b03cc17c0b7053025806c033), (1911,0x7f83d81700b7053025807e036), (1954,0x7f83c41bc0d0067832818c04e)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2eb017142636086e0859074383af4134a025f042e8218402ba0483066580fbc1dba085f01e98147c049a011500b982c841d7502c7801f839a4086e0e2d0155810041bbe000d01468125c0906028f079983adc014a08b304768235c02da00fb00cd82d3c016600a7005682144103e02430164839aa014b02ab000680a3c09060497014680a24131a0981021b83d74053a0ddf0163822dc11a208db00ae83d84118a01150585806540336019d062b82d3c116e01150468805740e2e0787044981fa4131a0981047a8377c121a09f7057380fcc134602e1040383c6c034a094b005d824fc126e095904a982d5401e600d10560830e418b200a50055800ee007600468573c2abc1a0a052f057343d86116e08d100ae810dc16ea03cb041180fcc129200d307b08255c038600bb072ac066c0422013b072a43d8611a208b704c68399410790eb784c682604086e09ff053c829ec04be08b500298233a058f02ab00068120c086e0f5d06ef80b1c115a016d00ec83264115201b903b4821141b3a0813012180b2404be09e907aa43676015a045506b74326616ea051d040982c7e015a0f528163c0aac001a028f02418125c051a028904c682604086e0f5d014e8377c058e0b1f062bc097c048e099d012182d46193203f2858fc23d4086e02ab014e8377c13d209f7012982c7c07ae09a3017083bec1e5e08c7045d8367402ba011505a882d3a163f098d04c080fcc16860b1f008a806e402e600fb03b48066c033a0eb7062b83c521d6f098d04c080b04059207f1075b821241296015d0682802ea1ebf081901648212a163f098d04c0822e41176044b0557805b418aa076901648211a058f043705ba8147407960245073e80fcc04be0b1f046382064058e00ad008a80b721e23019b071942c7e131a016d00ec803ec0336021505a78080c015a081700e183994101102c7848682634130208f50463821fc0faa070b040c805741a920aaf04a4802b412ca0b4f00cd80334042200c900c7805a402f20f1107af80b14058e0bc104258015400b201a500ed80204001609250101825dc163d0f5f80648031c10320773038581f5410fe07fd00168015400b2000b0494824ac12460afb002382bd411f60c328788c231c13f601fd07888070c18b6083287aec2bf40a8a0a7b031543cce131a0981042e821ac10d2086104368218c02ba016d00ec8063c042a020300e28070c104e0a23057f83bce0652025f04ee8014e133a0aaf01f940036086e0ddf01f680fbc1c620e3701e88267407ae09a304ff8243413d209f702a28003400a608b30466823b41182015d078982ebe022a096180b981a8e024a018c8029c268c07ae099d01e88263413020f5500298231411a20115034fc0574155e00d307198066c033a00f30682814be126a00ba8029c267413460f5504d0823d400a60115077983cbc118e0d9d016ec38cc024b019b05a74014e133a09a307aa82684131a0981047a822e41176044b04b082abc1e5e094b062a82ebc1df5000d84c68260411ea06ff03ae8217410d2086104368217c10c600d300a880574155e011500dc805cc03b20e35062a80674033e01a3010a808cc01f20d0500848051c0406022301158037c1232012500298253418620af50006400fe1bbe0e69021b83a1c0802048701f680ecc007e013d04ff829ec1c620c76809ec15040a5e0544801fc39a4086e0ddf02008121c07da03b30743800fc0c560c7706d88049e13fe0e30801fc377c1cd20401071680aac090e0127036b810dc07da03b5034280ec4076603ef066181ab40d3a065d074381a0c0db206bd033c81b3c0c9606b9034a81b4c0ca2065b034681b0c14f605450531800fc0f0208b303f1823b4131e0e31071b80f441342099d01eb8268c13f609e904fb81a64118206a9046b819640c9e0689033182f1c022a01b900b981afc0d6602dd033383c4c169e019b01188062c031a0ad3011180894095606a3009e8079c03ca06b1034f81b2c0cea085102e08292c15ca0a6b033581b440bba055f02b08114c0ce606c5032a837361b9a029482e0c15340b8205dc8789c02cc015a0759817d8207a05bb08ed016e80b8406ce094b01af820e410a2095700538079400a30f13005d400fe08020ddf0734810dc090e03ef053d8151414c60e2d01558049c07da03b101d98330c1d0e029d036180144007e0c9b063f83ccc1d2a011500dc805cc1dca075904e9c2b6419390759863f83a540372017303b481d6c015a00b301e981d6404fa035f01ad8274c131e097503a781d5c1c6a094b04ab82ed213a709d104e982a640f7207b504a58255c05f600bb07adc09341eaf0113008443cce086e048701f680ecc19860b75066583274029e0c9f80b6803ec03360b4f065e802b4193d003f821b8377c090e03ed01d880ed407de0cc307438262c131208f50718838dc07a209a104ce80f5c134609fb0486827a413ee0f55079980b7405c2003f01b383d5c118a08db041e8045412ae0f5985da838d21eaf0ef304b043d56116e08ad0454805b403b201b9079d83d4e1e260b4e879dc02cc015a02fb040943cce14c60a7b077d8201c118a08db04a5804541c6a019b00ce802ec127e09570079820f40956055f013380cac1e2f0ce502ee43bee1de607f9077bc252c12c10ef3808a806e402e60ee50059802b41b3a02fb00a7807641c6a0751037c83bb6033e01a3011983bae194e01448772c2d3c0336023100c5807c404450d9d8059802b405f6081884b0c1c1c0ed608bb00a7805b403b2044b03b4803ec033601a3011982d3c0176014500a3808ac016200a104ac8008412c20c3c807dc062c01f6018e8225c147c037608148028c377c086e048701f78298c07da03b101d98330c1d0e044b064d831fc1e5e0c9d066580f4c1d2a011500dc805cc0ed2075b013e8014406be02950669c26a4131e09cf84e78291e13a202e08028c377c086e0e8702438330c193a0c7f074a806e402e6076903ad809f41e66035b04ba8274413a608f9052381bdc0e9207c303dc801440a59) (ReplayFast.packedGroup 3 0x7cf03b680bac15ca0cb505118287c105e09b900e18110c0406095f80ee811ca120f0b4f00588029c015a00a1062b8045403720173075d80674033e0b9300848241c12be00df0126800141946080b03a881ecc11e60995013e82b04052a095901af839ae1e7e00ba862bc3a1c1d2a084704ca809f4052a035f01ad83a041d4d0849845c8321c022a01b900b9826540ed20849013e80a5406be035b03fd83a941062094b07728255c015a00bb07ad8205a1643024d008441a7e121a09a5074a804540d3e0c86850bc10dc1d0e085903e08217410d60869043083af410da0a7b00a88269404be098d0431805b403b200fb010a8080c038a01c304138288c04c209db075f80cac196a02e38493829bc142e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x847032b81a840d960673041781b1c0da2066706a2818ea0007076d03b581c1c102a025102968000c14de0c0f065a8305412860a23060f820bc12160f1b800a830ca18af) (ReplayFast.packedGroup 0 0x1e67))))
def a2 : List (Nat × Nat) := [(1,0x16a02820fe07e83bc1d80e606703141600ae04f027011e08a04302140dc05c02a813809a020), (6,0x1fc0f807883a01c00d806a03301920c0058027012208704001c00c204801c0080030010), (29,0x25012605402980cc03801b00c005c0290120088010006), (31,0x1f00e006a83301920c0058027013209104001f00e006102400e0030010), (40,0xfe06002000fe076037017808203e01e00e0060020), (41,0x1d00e406a03401980c9061023c110087042015409a048), (82,0xfe07c03c41d80e807003501980c906002c014209c04c824410e08003c81c00c204802080e0030010), (125,0xb0038010006102f016009a020), (146,0x58418008002080f8070020), (147,0x3b41d00d80680324160091044021c090010), (158,0x3fc1e20ec0740340160070), (355,0x3f81f00e006603241800b004e026412208704001f00e006102400e0030010), (366,0x70030010007903081540a004d02080f8070020), (369,0x1de0b3055828811e08a), (549,0x1e20ef06701fc0de04e), (663,0xa0030010006d02080f0070020), (736,0x7e83cc1d80dc06a82f00f807b), (847,0x3801a80ce066032418a0c2060024411a08a04302000f20610268104070020), (849,0x38018008003081780b805002080f8070020), (940,0x7c02f81600aa05302380f002e), (1060,0xfe07783801b00d706a033818a0c2060026412208f045022010c08003f81e40c2054026812008c04101c0080030010), (1155,0xa003f81e20ef07303801b00d706a034019c0cc06283081800b004c824411e08804302000fe07c03c81c00c205c026811808804101c0080030010), (1199,0xde06c035c1a409603f81e40ee056), (1200,0x70030010007f03081700a004f02080f8070020), (1222,0x3c41de0e8070035c1a80cc064830016009e04c824411008604001fc0f20610240100040010), (1255,0x1d00b805802a4146088), (1257,0xe606b033818e0c2045021810804f), (1291,0x7f03e01e20ef07403801a80cc064830016009e04c824411008604001f00c204802000e0040010), (1315,0x3a01700b00548290146088), (1395,0x29814006a03301920c5061030010808002e01540a004d02080e004000c), (1423,0x3f818008003f81d80dc05e02080e005e020), (1424,0x29c0ce057824411e06e02f014009e046), (1448,0x3f81e20ef07403801ac0d406803381980c906303081800ae04f026412c08804202000f206102c012007000e), (1495,0x70030010007f030817009e04d02080f8070020), (1579,0x17807e83e01e20ef07603901bc0d806b833818a0c205802bc13c09c04b023c11408504001fc0f205802b015409c038), (1612,0x3f81e20ef07603a019e0cc06002c012208003f81d80e005e0260104070020), (1615,0x7003081800ae045021810808003f81840b00570268104070020), (1641,0x1d00c205c02c0152095045022010c084), (1742,0x3f818008003f81d80bc04f02080e005e020), (1766,0x2000ff07f03f41f80fb07d03e01ee0f407803bc1dc0ec07583a81d20e807383981ca0e407183881c00dc06d83681ae0d406983401980cb065032018e0c4036016e09904b0250110018), (1834,0x5041f00e006a02000f207403081700b005702a8110070020), (1845,0x14006002b815008002080f0070020), (1883,0xf107683a01a80cc06482c012208804381f0090010), (1906,0x3f81c00c004001fc0f206e03481840bc05002080f8070020), (1909,0xbf055829c0fe077835818e09604702000fe07602f01600ae05002781180820180090040014006), (1910,0x2c20fe077835818e09604702000fe07602f01600ae05002781180820180090040014006), (1913,0x1e80e806a03401980c906102f01700b5058025012208c044021c1080550268120068010), (1915,0xfe07883bc1c00d6067030012c08003f81e40c204e02681180820380148080030006), (1917,0x3f81e20ef070035819c0c706002c01540a8053025811c08003f81e40d206102681180820380100060020006), (1928,0x14107002000f206102a814009a020), (1929,0xf805802a814c08e03f81e008203f), (1931,0x3f41e80ec07303901b80c205e02cc14409e04e024811407c), (1933,0x14104e01700aa03c01a808003a00c), (1945,0x2000ff07f03f01f00f707a03c01de0ee07603ac1d40e807383981c80e307103801be0dc06d835c1a60d006603281900c706201f40f607a034819c0b605a02a009c016), (1949,0xcc05802a814c08e03f813008203f), (1961,0x3f818008003f81d80dc05e02080f8070020), (1962,0xfe077835819c0cc06002c01540a604702000f20610260104070020), (1963,0xa083380dc05e028013c08c00e), (1964,0xe006002000f206102b814009e04101e00e0060020), (1966,0x3f81f00f107703a01c00d006002c0100070), (1967,0x1ac0a7043815806c02e)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa01061780caa142f0e37014680a3c1cc9006f8471821940ef207db051283a1c090e03ed01f780ecc131e0e31071b80f44133a09a304f4822f411a601b900be807640ed20d9d04268206c007f02fb01c883d4a00070ddf0200839a4086e0a250743838b40556003f0001804f4128a09f904fe827fc14f20a7b053a83adc11d608b50435831dc119e015100ae822dc0772099504568045411860ccb05b4801bc11b2082101478285c03360211009d8063c1cce01c500e182c1c10750a17843582524119e0e87063b823ac16a600bb07538255c160e056780e28159a115b015d07198066c033a08ac8037c10dc07de08cf00ae823ac02a207e7012f8289419960b69054f80f2411b2082105258285c16a6019b0108804ec031e006f062b820ea00df08cf0475801bc040601c500e180ca200df08cf00ef8050410a60133009a80c0c00de0c6780e282b4216a7086b04a482d3c01760ea700518255c10a60b35818180cc2142f08cf00ae823ac02a20a1700668084402760b35041d8070c026a020300a08241a166b086b04a4823ac06ce035b04028214c03be00a300138080c1a2a008100e2828f60616032a850bc21ac12920b4f07538028c06b60852845bc0fb4051a0d7c8456c03cc118e0b52820fc21ac19960b69046c82084082f016d005680b1e024a00fa8001c00fc1bbe04010734810dc144a0e87071680aac053a0f5d01638285c0006041703c0822cc0fc608eb0466823b411ae098f053d805b4029609a5007d8097c03360b4f00598029c015a0851040f82dcc0a2602ef059a82302082f000306ef839a408020e2d014e80aac007e043707ae80b1c142e0a2507438105c116e0c7f04688236c134a015d012f822a407de03f3014680a3c076e03b9020f828f41189041f8743831fc132e09a5012f8234402a208ef053d81fac0a12051b02888107c1496082304a4822b403360211009d8063c1886083d062bc070c1ccd0c4384cb8288c0a9e0cb5061cc0ccc185f09270599422b61d4e00bb05118153c12ae03288454c236c14c6041b0409c2b641189041780018377c1cd20401071680a740556003f021b83d74058e0a17051283a1c082e08b503e5822b419360a7b00b680764134a0c99012f822a403720d9d03b48204c108a0513017780bc4166b0ad901f780fcc121702890147820b6076e069f81a680d5415160ae4820bc000c1bbe0e690200838b4053a02ab001f810dc1eba02c7050b828941d0e090b014480a34092e028f034f8097c082e082d012882fcc185e03f3075f835f414c603db04ec82cd401b20009040c430be092e03df04cb83c5402ba0c39008a800241c660c2f0410430e6118608bb061782ed602da018e8416c10dc1bbe0e8707ae81a7c04be0a25028f8144c05de02f3041680fcc07b6095d0424821fc11e60ebf06be8248413b20b35008a805cc01b200db006e838cc0ed207d5038581dcc0ffa0b6d861c83164032a094b001d42cd611760e8100b683a9c120f019b007d421fe193a00d9074a420b605d602f3017880bbc0a26051f041680ee410fe015d0483828f6022a09358719824ce0336019d0497c231c0176092d849f82cd2118f0933049a803ca10ff09970467822e4118e0b6d053d8045412960cb5071a8250c1769082d864383274155e016d00ec828f41476076904c7816340eb609ad01a94105e086e0f5d05128146c0a3a041b01278105c083e0bf301f980ee4115600e7053d82364105a08208073c0574132e05410315830bc031e016900bc805b410fe070b03b982064129200ad05a78319c0192005704978249c1256092d04918249401ea0cb500738288c18860f1b0419430be0336021505a7802b4103201d9010180714038608090590c288c065108ab84638205c105b016d00ec802b401f607cf81198088a0d3f04370512827fc134a07cf064e82fcc07e60b73028982b641d2900038163839a40802043707ae800fc1bbe0a250743838b40556029d02418332c07de03d3000181e04116607e30466823b4190a08c104c7805740a3e011500b982694031a025f00cf82c820007040106ef839a4086e048301f780f4c07da0ccb071680a740556003f07ae80b1c142e0a2507438000c0f1208b703f5831fc11de08d1046281a7c076e03b9053d80574022a025f02a0838cc033a019f05c98038c01be082d05a38208a105b0a7b028f8093405d60ae50084832d402ee0a1f02ec8174413720443024d4000e1cd2043706ef81004090603ed0665838b4053a02ab001f83d74058e0a17051283a1c000607cb04558326c1152015104d280edc132a01b900b98097c0ed20845013e80a5406be035b03fb820b41296091d04ab8070c0176021100658080c00e601dd051382d1c10250a27817780bc41da20ae48512c2894144e03f285f9c327c1939090b821b83a1c198603ed01f78298c0f9e025f020d80f6c1092015100ae8242c169e019b00c7805cc12e7016d045d4242e083600b1005680284121609078461829ec120d090b80698057402a20a63020d80f6c12ba011500dc8036401b600dd0719832740faa070b03b981f5c1032019d047980edc049a0ae505c9837cc12d600e1056082ab41216097300794241e02a208bb074a8205402da01d90175803ec196a0215051183d2404050849845c80364118d07cf84ff826940d3e0c8705578327416ea0151051e805b4131e00fb065e8049200070ddf0734810041c5a029d0155800fc086e0f5d01638285c0d4a0e87034a81b4c0ca2065b03468120c19960cc301f680fbc14c603d3034481a7c04be084900a88057401a6090700cd8063c02e6017b00bc805b40f9a087703e782fcc1d2a0bf901db82f9c17ca0bdf06178000c14f608c28001c3a54132a065507ae8112c0d7e0997035381ad4042200d3034281abc14c60699035681b5c0d3a02ab032e80a740d0606d9035e819e40d9e064b035c81b0c0a82062b000180bbc049a02f1017980bac18ae06630326819fc0cd20cb50143809f40502046302338288c0bae05d10170819dc1e65) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x9a5012f817440a2602ef01788110c11a6017d056c81da407de03f3048582132088708bd053d822bc0ef207db021b82894090603ed01f780edc16a603d300898110a0ba308bd0128800241035044380dc829ec0a16024d017582b94196a0a1f02ec81744137209150221803a403020405824d8041e01c604048074c042401d2010685a9c265410ca0b4f0053802b4109a081b013e80bac052a0cb501af8250c175a07fe854fc232411c608af043283c8411a601d900be81da41b3a084d040d8090c0592025f04f4800fa14f308c9053d8237c115e086503bc81f6c086e0a25074380aac19960509028d8234c103601d900a682524015a0d1505a7820d404220a23010180714142e098f04d28098413b6) (ReplayFast.packedGroup 1 0xe05560437074382894000608e103ed81de410ca08df053d815040a8a013d0471801bc14f208bd00dc82a7c131e))))
def a3 : List (Nat × Nat) := [(1,0xf807883a01c00cc06483001600a104f027013209104402000f807002400e0030010), (31,0xfe06002dc1600af055029811c08003f81d80dc05e02080e005c020), (55,0x3f81de0e807003541a00c906002c013209104402000f206002400e0040010), (115,0xfe07c03c41d80e807003581a00cc06503141800b805802b813809404282000fe07903801b80c205802a813809a04402080e004000e), (116,0xa703380dc05e027813408c00e), (131,0x7503381980cb061022809e04d), (355,0x38018008003081780b004d02080f8070020), (514,0xfa07503781b80db06903381980c2045016809e04d), (523,0x70030010007f03081600ae04d02080e005e020), (527,0xfc07403801a00cf0648300132091046022010007f03e01840b004d02400e0040010), (545,0x8083f41e20ef07403801ae0ce06603241800b00578278138099048823c11408804282000fe06002400e0040018), (691,0x7e03e01ea0f207203500f2055), (744,0x70033815c09e047822810c060), (847,0x7883bc1c80c205f02e016e0af053028812c036), (999,0xb083f810007f03b01b80bc03e), (1033,0xfe073035819c0c706102180fc057), (1046,0x1e20ef06483141840be05c02dc15e0a6051025810a036), (1060,0x1ac0d4067031c0a8047), (1087,0x6b033818e0c20450218108047), (1108,0x7f03bc1ac0c7061023c10c07e), (1109,0x3f81c00d606a02b810007f03c81b80c205802a0134082020), (1110,0x1c00cc06002000f206c03081540a004d0220104070020), (1115,0x3a01a00c90620290142099046022010a048), (1123,0x53019805c0280134088031), (1155,0xa0838010006102f016009a020), (1174,0x53019805c028013408803d), (1175,0xa605001980c004001700a004d0220104070020), (1177,0x5841980c004001700a004d0220104070020), (1178,0x1c00cc06002000f206102e01540a004d0220104070020), (1209,0x1ac0ce03f81840be04e), (1291,0x1d00d406783301920c205a82c0142099048822010e0550268120068010), (1298,0x1d00d0064830c110048), (1299,0x7b03c41de0e406102dc15e0a204b023c06c033), (1310,0x7a03cc1780b50520250068033), (1340,0x1fa0f807883bc1d00e006a033c1980c906002c0142099048822010007f0300120070010), (1359,0x1fc0e006a03401980c90610300160099048822010e08003c81b80c004f02400e0040010), (1424,0x3f41e80b805a8290128034), (1434,0x7982f01700b705a8290128034), (1462,0xb082a014c088033012008404101c00d805c0290120088030012008002800c004), (1498,0x16007002000fe06102e01600ae020), (1529,0x7003581840c0057022810c08404001fc0c20580268104070020), (1559,0x1d40b305702ac14408a), (1564,0x3d01d40bc05c02d415c0ab052028812808a), (1569,0xfd07983b01d40c505c02d41600ae0510250114085), (1587,0x5c02d416409403c81d40aa034)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa7b030d8288416ce023d00ab808dc0536029f015781b6c0a8e0439021481a04074e06ab036a81d0c0cba0507028c81a6c0d32073501c480bfc070605ef02f480dfc0be60c63062e81afc178e067d033581c940cee0729036581b440bbe09b905bc81ad40d4a073700e28363c0a1e0eb3051681b140d5e06a103188244c13020cb50343825bc0d520d9301f1425be0d0e0655035e8377c0c96065b03468120c052a03f10140811ac07a60657035381a240c5d0913839b81a940e6606ef038d81cbc0e4206bd06ef81a540d1a098f06a481a1c0be206a901f180a241b5d03e3832a8192c0cb60659014a818bc07c6068a8318c19340012064e82f8c120c15f103a18153810dc1daa0ed30174c29ec02790003820081af41cd2067903678377c0c960e2d03698196c0d1a06c3036c8000c0536029f015380abc0e42072f038d81bbc0e820733039d81cfc0cba0a7b05108186416ce0547021c810a40d360699039a82f1c019e073700a8805741c660c6900cc80684042a01c5036283aa40406096f04898260405d20b7105598141c0a320d5f06c7819ac0e4a0cab03688177c0d7e09b905bc819540c9e0a2d0515832d40d0e05f1036a8143c0c6203a102ff8078c183305850394418c60d6a06a1039d81ccc0e6e015d0357805440d5606a5035c81a540d0203a701c480e0c0bde067d033b81ca40d9601df035381ce409060d0b023980f4c05020689032b818ba0a1f050f02ae83b820c5f0651033981c9c1a8a062f03188346c0cc905f1839f81cec0be20d9100ec81ca4165b073902418295604fa04728174c1cfc0e6e01c5039d805440e6a072103a1806e41b2201d903948383c0e720483013e80a5404c2026504c9826440e4e0d4b05008247414de007102968255c05d203a68489c1d0414f60a21030c81cec0e66073700ae831a416ce0429039a810e40a8e073f037781c6c0e5e072105968263c1226074305598357c0bbe09b906b0828ac14aa0d750541817fc0706072900ef8305e1e4a07388489c1cfc0e6e01c5039d8057402a20d9100ee8074c03b20729039c809e409060d5d014a4033e0852073503a08186414420a7b037781c6c0e5e072106ef8121c18c60c6b03a1829ac037200cf04c780ecc07e20a63069a814b41bd20d7f05724033e0852073503a0828840dde071b063181d0c0372073b00b98186414f60c6b05358121c0872072f03908377c019e03a704898176c1b16055f069a81c940e4e03d504a4802b412ae03f10062833bc03360295071a82dde04f607388489c1d0c0e7606ef038d828c4095609b900c68172404660cbb0112808ac0e52090b00ee822be04f2034c8067c1d0414f60c6b053581bbc0e360c6303a18121c0e5e072106ef828541372049f02ed8362c1a6a072501ea802e407e203970677800f604f202948001c10041cd20ddf07168000c0e42072f038d81bbc0e820733039d81cfc0e560a7b001280ae41366091304df826ec137a08af021c810a40e6a003d039b805741c6604af00cd80674042a0b7704c78033c0e86060705b88151c0e4a050f04a4802ec128609570696831c40aba07268067c1ccc0e56015d04978033c169e073f00a881bb40e5a071f038c81c84193e00a100538383c129600bb04a1824fc127a095904ab832cc16aa00f7039382c1c034a00e100e282a94181f01d3010142dde0e66073f039d810e41c66019b039580574033a092f006882d3c0852073503a081bb40e5a071f038c823d416ee0b71039282524013e00bb049f824f412b20cb685bbc23d40e66073f039d810e41c66019b039580574033a092f006882d3c02a20429039a81d040dda072d038f81c640e860c9f06bc832e4014e090b039482c9c16860adf017d80d3406aa03d5029b82ddc17cf01dd02c6400f61cd208af0214810e41c5a0003039d81cac004a02b904de826ec137e09b104d981d0414f60733039781c8408020ddf02438326c1302026305be80ecc052a03f1001e81d0c0c0e054702878141c1a6a0de906e2831ac17cb09f505efc27ec1af9003d839a81c640e3606ef037683034182e072b039d81cb40e3e072f0390805cc193e019b00648044c031a015b00b18360417e20c1f02a68156c17d60c2705f482f7417f20be305f382ffc17ca0bdf06148308418320c0f001e81c94036e0001017ec037401d1003d805082b9405ea02fd04a4800f4036e0001002ec248c00b90c9f839582d3c014e072901ad80d7c0e4e072305d6c255c17590c9b82438000c1cd208af021481cd408720e2d039d81cac004a02b904de82704137609bf04d881d0414f6073f037781c6c0e5e072102008377c165a098f05a98181c16e2054703928143c0a0e094905bc82e640e720e3500cd802ec128609570500831ac0e4e09dd06e242e660a0e0bb701e880ec41aea0b99064cc110408f10b53847a81cac0e7e073b037681c641bbe074300b982d4c0e72014f00ec838d41b3a019b00cf8068c0466072505a78242c16860adf01eb83baa16a70743024381cac0e7e073b06ef82edc07a20b27048582d3c03360e350792811d414ce01dd022681104052a033b02c54242e014e00ad039480b240e4908af87168000c0e76072b001280ae4137a09bb073481d0414f6073f039981bbc0e36072f0390810041bbe0545009e81d0c115e073700a8805741216098f047982d4c0e6a0115065c838cc0a26019b00ce824bc077203ed01f98120c195d0c57849f802ea16a70003020081ccc0e7e072b071681cec004a02b904dd826f41cd20741053d81514027a08af039b81d0c1bbe0ccf06658146c128607390392833d402da01d906664242e0006073f039d810040e66072b071680094057209bb04de839a40e820a7b02a2804f4115e073700a881d0c0e5e0ddf079081ce41e5e016d00ec8333401f60ca9010a8288c040601c30393422be0e86073b037681bbc0e360719039781c841bbe048701f680fbc0766098f047a80f2c07a203d7039a81ce41912011500a7807641dda00fa8001c10041cd20ddf071680a740005) (ReplayFast.packedGroup 2 0xbff05f182f74184e0c1b06118305412b20c110009834ac186600fb010e82d3a07c707af03cb80e240f42017300dc81da40f2a03c503d2807641b3a0d3703c840f1607a2047b01f740e261c6e03cb00abc0f1407e50003820081af41cd2067903678377c1c5a06b9034a81b4c0d1a06c3000180e840e42072f038d81bbc0e820733039d81cfc1dae))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x2bb04d9826c4137e09bd012f827ec121a09e904d28263c07c607a300068054402ba0499025780f4407e60aaf06a4828e4147605dd02e58085c04320bf105f582fa417f2) (ReplayFast.packedGroup 0 0x42f0797011f81ebc004a))))
def a4 : List (Nat × Nat) := [(1,0xf807003301920b004e02640f807002400e0030010), (30,0x6c02e016e09904a022010e018), (46,0x9701b807c03b01800bc04c00e), (103,0x1e20ef07403801aa0d106483041700b004f027013209004001f00f204801c0080030010), (171,0x7403641aa0d00648318110048), (267,0x57d08083f81fa0f807883bc1d80e807003401980c906103001600a20508270130092048822811007c03c81c00c204d024010807002200c004802000a), (372,0x3fc1fa0f10740340160070), (382,0x14e067031c0dc05e027813401c007), (452,0xe806a834019e0c9048822010e048), (464,0x7c03c41d00e006482c014209904882040f8070), (482,0x74035c1aa0d0064822010e048), (647,0xff07e83d41e20ef06102d414407c), (760,0x6b832417009904a022010e018), (791,0x10007f83f81fa0fc07d83e81f00f707a03c01de0ee07603ac1d40e9074039c1cc0e5072038c1c40e006f83701b60d706803301960ca06383100b404800dc05e010), (792,0x63c09e02f), (1111,0x7b02f81700b7053026410e036), (1157,0x29c12008703f810407e010), (1322,0x7b03781b00d706902dc132056), (1430,0xf606f03481920b704c82400ac010), (1449,0x1fc0f807403801bc0d5064830017c09904b024011c087040014009e04801c0080030010), (1467,0x132097048021c0ac010), (1484,0x3fc1e20ef07403781b00d706a83241840a204b022010e048), (1494,0xa0030010004101c00d4052020), (1519,0x1880bd0520250110085), (1522,0xc405e8250110085), (1523,0x7f03e01ee0f207303580fe079), (1543,0x17807c02000fe07903a01cc0b0038), (1547,0x7b0378192099048021c0ac010), (1548,0x1fe0f704801dc06c010), (1579,0xa0030010006d02080e0060020), (1612,0x7b03cc1bc0d806b835418c096), (1615,0x2800c005c826412008003f80e0040010)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x48706ef810dc07da03b306618283c1d0e0095004c82b140236030b84c780476135209ab014a4046e0132043706ef8121c07de0a0f0718826841bfa00df813380a5200f70487021b80fb4076603ef06618283c0eba085d042b821ac10ca0869075e829ec11ea038901e28268407ae013d02a28217c10c6086d008a832240372014f00ec838d4033e01a3011980434028e01450111808ac01be097b048b801ec107e002101b180474052a045702268046a02df043702438330c09f2016f01858098c1d860499029ec200c0a73008d041c41266011e009503f740c2e09f20487018581e040fc608eb0401833ec131e008d004b83be41071030b827c8121c011e0095004c81ec4100a074f03f78263c19f60ef880b7c13e4090e07c103af821ac10d207f3067d8026c01220827051183be402770b8704c74000e1c5a000304f9827bc1c22013b039e81d040e66073b039f83b5c0e560a05001281c94057209bf04dd82704137a016f039b8054402ba030b021c814e40a7e0e3306348066c042a01c505a78080c015a00a303a1830640bf5030b8001838440276073d071681cec0e560025039980ae4137e09bb04e0826f402de09b3039b80574095e030b076b81cfc0dde071b039781c840e3a09ed04f8827bc1bbe0499039a832a4022a098f0719822dc0336019d0262c0ee4125d04998001838440276073d071681cec0e560025039980ae4137e09bb04e0826f402de09b3039b80574095e030b076b81cfc0e82071d04f78377c19a10337830382bf20617073b039981cdc02ba073f00a8828140e4a072b076b81d040e5e072104f7827cc09c204ed027d814f40bbe0c6906e2807140e8601fd005683b2202df073d050281c9414120e11076b81cfc0e8206ef038d81cbc0e42071d04f6827c413de09f304a08377c090e016f019b810e408520539029f81cd418d60219038e8121c0e560ed7039f81cec0e5e072106ef82d4c0b7605bd06ac80ec407ba0dc505a18299c182e030b02fd40cde0e56073b03a081bbc0e36072f039081cf419f203ed03a180ecc131e03c5039c80c2e029e041680b7c1c74090e072b076b81cec0e8206ef038d81cbc0e42073d06ef80fdc09f60cf903a1802b4169e00c700b7824e41b69016f839183b5c0dda072d038f81c640e3a0ddf047a818b41989013b80018384413da09f104f7827cc12820ddf071681944141e0a0305038096c04aa07a904588237411ca0867040e80aac047a049902f48232c0c5208b701dc804ec022a0e3304568066c18ad013b850781ea413da025b04f8822dc132a03b90479823741162094104f9827bc11ca0a03040e817a41196015d00a88219c047a02ab03bd81c3c117e0ccb046a804ec01f6019b00d082d3c017600ab004f8028c12ae09590427820dc06b60d1d009ac04b4026a0119069e404ee141e07a9012d822fc199608d5047380a740efa071104588280c103a02ab04728237410ce023d04a0827cc13de05e9046580544122608e90559827b413e208b704ca81954077203b7032e8281c1002088903ef8095413c6065b0262805bc027600af004f8028c109e030b01ef80f24066e05210525814941c7205f984ab802ea0a4b09ed04f7820dc06b6042382a780ca2066f09e304f7827cc0bf204230691815e4052a0a4b019b80ffe07fe0e728185c213c117e0ccb046a81aa411d20981046581af40c9e08e5044481f7c0c96068d01f781094084202890147829b40a4a0659068e8292c0af20d20809dc22c411ca08dd0433808f4119601510489823a4117e04c506658235402ba08e7044481f7c169e00cd0108804ec1cce01c500e1834741a5a0837019580a3c095e035b01f7828bc109e03c902118009c03be0081029080c2c14950913843382374015a041705a78235403360ccb007d81bd602e608be8314c23741196015107088219c047a0801045881ea41112077d038881f7c12820ddf04c783c8411aa04170474818a4022a0e3300ca8066c033a0b4f005d8027c127e0937049e825641cc5062983ef81c440efa088904c782374116208cb00ae8239c13de09f3045f80f2c07e60d490696812bc145605ef8517810920bd308dd0433808f4055608b10473822240efa071103ef8121c07da03ef01d980ed4131e038904d1822fc1c76011500cd80674169e00bb0497802b412ae04ab0474820dc0983055f0696412661c5a0003050781ea405560a03040e8239411ba08b1044481df40e2207df012a8096c140e0e1104f6827c413de094106ef8320c080208cb00a8801b4131e049906be809841ca104998001827cc13de0e1105078280c103a0e2d03d480aac11ca0c8304a0827c413da0a07012d8095411620401024c81f7c0e22077d0444823741196015100368263c11e60867011e820040ef6088703ee81c3c1bbe0a4f01f080ee41aa20a590260804541c6608ad00ca824ec198d04c1846e822c41196015d04728054411ce08bf021081314098200fb0257808540b970f1d06964126611ba08b104658057411ca01510433808f411ce08e90314802b418d20b4f00e2811ee042201fc8036c2394190608dd0433808f40f5202ab040081dec110e07dd03878377c11ea004d014480a3407ce028f05a18391414be002d06a883314149a00c7010580ca40176006d00fe410060f52088903be81c440fbe0ddf0243801340433098f0027c098c1b65004d84728320c11ba0867011e820040f52077b044381f740e1e0ddf047a8086411d2021d046a80f8c022a016b071a806540336019f010a83314169e0e4b00268013c005a0e7d069840f8e11ca08dd010e82354029e0c83045f80f2c07ea0a4f06a88296414be0421073e813141c96023f810a803ea043b03d1059380fd414be0a4f06a84086611ea08e5046e8219c047a080103d481dec110e07dd03878377c015a0f2f05a782354042f00c70593800b41989000386ef838b41cd20401000181bd40e8e06f303a281e340f36078b03cc81e9c0e3a079f03d681eac181a0437053d8304c16ce0db102a2804f4042d) (ReplayFast.packedGroup 3 0x7cc071418d205dd0298812bc145e00f9068180a3415a203290181827941df900f984318209c10ba015d03e082164086e0a0f04ce80f5c0796025f00a38217c121a09e904fb8048c022a00f90197803840606053f8282833da00f70e2d022b8377c086e0a0f07438000c00f60ed507698183c14f60db1027c805bc0f560797004a81e3a02df029d00b74115e055607a7001281e5a00f7043705078000c1bbe0e2d003d80d8e0f560797015d80254013209bd03c7837ec04bd007b86ef810dc141e0e870001838b4053a04870661805bc07da03ef01d9801ec0236078103f18263c1c6209a104fb82f0c011a0097006f820e20237))
def a5 : List (Nat × Nat) := [(1,0x3e01c00cc06482700f807002400e0030010), (38,0xf807803a41c00d806803241800a8048823810e07002681200700300178080030010), (39,0x3541920a404c8230110085), (54,0xf807803a41c00d006483001780a80520284138091047021c0f807002c013409003801800bc030010), (61,0x1f00f107003541980c9060027012207c0380120030010), (111,0x6c03541700b504c8258110018), (124,0x1560a603f41f40f107603a41c00d606a03401980c906103001780b805b82d41440a104e026412208804382100f807903b01d40c205e02e01600aa04d0240100068010), (141,0x7883a01aa0c904c82440f204802080e4030010), (142,0x1b00b804c824c110018), (154,0x15406a02500e805c02c015c0aa04401d00d003c01c00c0048014004), (157,0x3f41aa0c205e02e016a0a2049022810c034), (183,0x7c03c41d20d5064830014209c04c824411408803e0120072018), (267,0x14106b8324150099047022010e068024010807003001780a40440180090040014006), (268,0x3541920c205202881320920460228110086), (270,0x1f00f007483601ae0d006482a013208e044021c0e0048), (287,0xbc838010006102f016009a020), (389,0x1b00c205c028813208a0440218108018), (411,0x3fc1fa0f107703a01a0070), (433,0x7c03c41c00d006483001600a104e026012208801c8080030010), (497,0xff07c03c01d20e006c03401920a804c824411c08804382000e004e0268120070020), (511,0x7d03ac19e0cb05f02f01640aa04f027012408a), (512,0x1f00f007483801aa0d006483001500a4048823811807002681200700300178080030010), (529,0x7e83cc1780b805a8290128034), (555,0x1c00c00508244042018), (573,0xa083e010007903a01a00b0038), (588,0xb405401e4082039), (608,0x7f83f41d80dc06a82f016a07c), (610,0x298140066032418a0c004282000b80500268104070020), (658,0xfd07983c016e0b104c82500e0034), (668,0x1f00b403c0104072029), (670,0x1f00b405401e0082039), (671,0x7d03c81e20ee07603a41940c906102a814406a), (741,0x2f00ff07e83e01d80dc05e02000f807903401600aa038), (756,0xf007603a01c00d506803301920c005e028413209104401f00f207002400e006002f), (759,0x6f03741b60d0067831811c04e), (764,0xa0030010004101c00d4060020), (890,0x1e00ce03f81c00c205f), (1161,0xf007403801a00c9060026411008003f81c00b004d02400e005e020)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8b004881cdc1d6604af0516828ac0e52072700a88071407060edf03a1833dc046e0509039a804541c66021501038077403b20b2c8151c1c8401120095004c81c8c14120e0e8010c000c1bbe0e2d001081f7c0e22077d044481ea411ce08e5070a80a9c1bee086701b58288c011e0089004a8213c10020b5f04eb80b7c058a098f04d2809841afa033101f580d0c0529002180018377c1c5a0a0f021b83a1c004202a7015a80a8c0e8e078d03cd81e9c0f3e07ad03d5829ec16ce0a21030c8313c09f204e10276813ec19f605430635831c40f1e05e103d183acc095e0a2d0515802540116009100e280544074e079503c980e0c1dbe07af067b808dc14de050903d0804541c66021501038077403b207a5001680d8e131e028384d2801ee13b60a008016c0a0c07a2046c8010c10dc141e000306ef838b408ae0363003d838b408ae0ddf021b8283c1d0e0003001680e84144a0021021381e040fc608eb053d804f40a82054502638200c06e60bc1016d82e0c04be05cd84ec82b72098f0a7b03f181e04086e0a25050783a1c011a0087004b8252c1072085105118131c131e09a501308276c04be0331050080c0414de02eb05bc4131e107208ed0466822cc11be015d021b82894053a0a0f04c08285c1e4208c1046b80454191201b900a580624098e019b00ce817340bab099d0121832920b9b08ed0507810dc144a08b30466820e4142e08c100dc83c8411ae0981051181f8c0f02029d07438097c13d209f7048b82cac0fee028d062d80cc40b9a0d4902ea81574060203f30572826e414c6052d049cc245414da049a83fbc2604119a08b305128340c07da09a3055783c4c1a0a00be8213c10dc144a0a0f07438023c01120095004c82b14123202e3040282d7c10a502e38507810dc1d0e0a250044802540132008f048c821140fee05390562829ec027a054505118109c131e09a501308276c04be0a01017180cc2108b0ac503ff82d7c109907f7856281fdc16be0844848cc1d3c0eae082584eb80b6a084f0a0f004a82b1401320089004782efc086e0a250743826240a72042704038183e16be08548213c283c086e0e870512826241e42034700a8805b401f602330213414e6012a0ac5004c80224011e049905af82092084f0a0f021b83a1c144a0989079080d1c142e0b9d00ec81fc40ff20dff00dc81fb41cda022281a3c2b140ffa0b5f0425400861c5a0a0f001680e84053a007b022b810dc00060ddf042e821ac10ca08690430829ec02a2013d02a2821b40042098104c68218c03b2016d007d80854068e07f301b982e7a068f0869004d80124012202070413807141e1100218436821a410ca086100a881d7c10ba07c106ef810dc144a0457050783a1c131e0f210431805b401f60021007cc1fcc06e600f785e082e0c0087099b012f400860466021504368377c086e0a25042e821840ebe0a0f074381f04131e0f210431805b410d201d900ae805440eba06ff004d8022c00920091041f8081c104e0a17013c807141446085f008a806e40446022b04a680084051a0c5b077940086034601a100cf806741bbe0437051283c8411ea0a0f014a8340c07da0e31013480f5c15ae00d305578243402660145048c83414023200210618830f2005b043705078000c09f204e10276803e4005a0ed5076983b6c0c36009d053d8150c111a08030770814e2005b00f9027d81aec09f20667071680a7400f606a5022b819740d060437034e8377c141e0e87000181b3c0c9606b9034a81b4c0ca2065b034681b0c0db20427046f81e04116607e30446823ac119a0803067d829ec02ba008d00438025c0da206af0338820e40cea0851033d8288c1c0606d70476800b4130209a501308276c160e025f032a83afc1402091701988158c07d603e101dc833dc060a06c5035680a540d16068504f0829bc0cda027d019f809fc068e0343033583b9c0d8206a903078235a005b0839027c8200c129608df04598233402ba0ddf021b8283c1d0e088d014e81f8c0f020cfb03f081dfc0e26088b027d8115c131e0f21013c8235c02da014b007d80654032e019b00d0803dc051a03e7073b8207c015a00bf049b824ac005a024701228015c036e08c08016c23d41446025f05a18316c005a056306398010a01ef019f00ce8066c1bbe04370446822cc119a0781050783a1c0fc6098f07908235c02da0279047a820e409f2080304a58057414f607e103bf81c4c111604ed014a8340c04d2099d04d180f2c1a56025f04608243413d209f7008a83c4c017e093f04a982d5401ee00f300718038401a20ac1048b833dc0a0a0ae500dc82b5c000e081e848bc288c17110427807c813ec09f20e2d014e801ec08ae0ddf021b8283c1d0e0003004780224012a0099024c83814153207fb03a781fdc0ffe07f104028288c02a20cfb053d8380c100e042704c780984160e0ebf00e280fac052a027d03fe81ec603b2062d80b6808fc040d0427827c8201c100a0a7b03ff81fdc0ff6015d00a8810dc1c0a04fb0790809e40ffa01d900b6803ec042a023301038071418d205dd0298812bc14560a2f0316839dc0fda0dff021381fe20c5b0807021b8283c133a09a301e58097c0ff209e906b7818a605ee07ec807cc13ec0d7604f90333838b4053a007b03528115c0cba0683021b81a741bbe0a0f07438000c0d9e064b035c81a540da60651032d81a340d86085903e0821740ebe086b0432821a40fe60861067d829ec0136008b00488054402ba06d1033d819d4107e0671041381aac0d5e0a23070181b5c19aa086d036c803e4130209a501308276c160e025f032a83afc06620a0100e28153c07d603e101dc80c140d8a0cf7014a81a2c0d0a066d04f0829bc04fa033f013f80d1c0686066b077181b040d5208630307c19fc0cae06cb03318093c02da0d4703268048e0d660bcc807cc21ac104e0a2304328217410c2015d04348054414f60437050783a1c10b2029d03e081d7c19f604fb04c783c8410c601d900b6803ec033a01a3010a803e4040d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x71b0045801240122072905e781c9c0706038501bd806f40e8609b9011b805cc06d6073700a8805741c660c69010a808cc0ac6020701128077403b205c7039c8177c0906027d01fbc28b41456047281b5c157c093e05da81a1c1d040e7a061905108283414f6073f039d81ccc0dde071b039781c8407ee04f9027d833ec0a86072302f0831ac0bbe) (ReplayFast.packedGroup 1 0x1bd853d80a8c0e560a0d015780dbc053e0a21030c80e9c0686054102a3810e40852073500de81c8c1c1e0383816d8021413ae072680dec1d041442073f039d81ccc0dde))))
def a6 : List (Nat × Nat) := [(16,0x3e01c00cc064827012207c0380120030010), (22,0x7b03781ae0d206482dc10e056), (33,0x6802c014e091046022010e010), (61,0x3b01780b505802a8118085), (123,0x1d00d005c02c0152091044021c050010), (124,0x7403401800b004c824411008702000e4050010), (145,0x4001fe0fe07e83f01f60fa07c03dc1e80f007703b01d60ea07483a01cc0e407183881c00df06e036c1b40d906b83501a60d0066032c1940c8063831005e), (222,0xfd07c03c41c00cc064828814209c04c824011007c03c81c0072010), (321,0x3b01780b505802a8122085), (337,0x78832412008803c8104072010), (369,0x3f41e20e807003501980c9050826412208804001e40e004802080e4040010), (419,0x3a01ac0c205c02c012408a044015806c028), (433,0x3b01840bc05a82c01540a20490244114086), (437,0x8003f41d80db06a82f016a07c), (449,0x3a01700b0054824011007901c80dc050010), (507,0x3d81ba0db06c035c12c056), (531,0x3c41d00e006a03301920a104c824411008003e01e40e004802080e4040010), (611,0x10107f03f41f00f107783a01c00d406603241800a104e026412208804001e009004101c80a4040010), (668,0x1d00c205a02c012408a04401e4082039), (742,0x6102a414e0a5051024811e08a), (746,0x1fc0ef07403501a00ce0660324184091047822010e084037015409a048), (775,0xfe07403081700b0054828812408a04401f806c028), (788,0x7702c01540a8053023805c028), (790,0xf807002000fe07903b01d00d006102c015c09a020), (984,0x7c038010007f03c81d00d006102c015c09a020), (1042,0x3a01700b505802a4110028), (1058,0x3a01c00c205c02c012408a044018006c028), (1163,0x3f41e60b805b82d4148034), (1164,0x3a01700b00498220068028), (1180,0x3e81de0eb06f03701b60d2)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4f1012f82d0c13fe09fb01f08177415ae045e82d2c155409ca04f1024a80a2c0b4a045b05ae82b5e19ce0a8d04dc817141b410ad5843381ea41112077d038881f7c169e05ab005d802b40166094304ab82074106e093b81338244e163202948295c23a410ce04ff04008252c0a0207a9044481df40ef6088703ee81c3c0e2207df06ef8244c127600c70118814ac131e08f304d28013c12420cc68295c23a410ce080104a581ea40ef6088703ee81c3c1bbe08f5012280f2c198a0e4305b7839f4164e084f046a8029c004e016d040e835ac0a560ad180f28088a1277086705a7802ec015a0957040e820dc16d20267057f4244e10ce04ff04008252c0a0207a9044481df40ef6088703ee81c3c0e2207df06ef80da406c2028702d5820dc109e00c7048e8331c008a08f30018839f4131d0051822b8377c141e04370279800840f5a08e1045a821ac053a049501f680144119e00d30305823bc047608e1045a8057410d604370507817a40336019d05a7824bc015a011504108230c16e6062184ff82da20c170a0f021b813cc00420e870305804f417520afd04ff83adc11860517012f82d1c104105e984708057403e608d9066583ae4118501f380b68052c01f5005182798377c086e0a0f001081eb4092a03ef01f6821ac0fce0785051283a1c0766098f01c480f141c62099d04d182684118608d904ff827a413ee016b009e815040a8a08ef0310806e400a2029501708099c08a60805041d816cc1296095700f3802ec1b3a023104da8208200a308ef043580da406c20371041d8214c100a09570053807941296005080dec38b408ae000306ef806f40fbe071103be822240f5208e704588237410ce029d024a808f403e6094104f9827bc13c60a03012d82074127603ed01f7817a41196015100ae8034c122605970474804540c0a0ab3045f831a41abe05df01e482bbc13720a2f04a9c25a40a420504849dc2374116208e700018169c0b42093b01dac176c06870eb30634407ce00060e2d022b806f411ba0867011e81ea4092a08b10473822240efa071103ef8377c068603b5008b807cc11960e3302cb8066c033a019f006982d3c07e205ab07298250c127e093d04ab8254c12b2083702ab82c1c131e09a10730416ae10ce036901b8820dc175a080080f9c000c1c5a045700de80ed4085608bf045882374022e025701a181ea4092a029d0473822240efa071103ef815540b5601f3030282acc1bda05b9050f81784142f0a7f049ac29dc1b4901f382aa8237410ce023d03d4812541162088903be81c440fbe045706ef823a402e601f304c780ecc04c60ec306c0820dc031a095700cd8394a03e708e9046e8219c047a07a9024a8115c1bbe01f300cd80674033e0b4f07298029c0142093f049e8255c12b2084f041b809e41cc101f3846e823a402e60867011e81ea4092a08b1022b8377c1cbe00fb071d820dc03f601f3050b836741c9d05ab82aa82374022e0867011e81ea4092a036902ce80dc4050e028b041b8200412ae0a1704a5802ec03f6019b007d806241c6a017706c08235407ba046e81dac0d0c00060e2d022b806f411ba0867011e81ea4092a08b10473822240efa071103ef8377c07da03ef01da8232c02a200d302cb80454117e0ccb071b80f2411aa098f04d280edc132a025f05b48106c0832081d020b823a40c0a0dc50301816740ae20d07014a4165e02ba023d049a40ed6092a03ef01f68237410ce023d014e822c411ce088903be81c440fbe055501d880ecc076a098f01c4838c407aa09a304d0822fc13fe09fb071d804540336019d05a7824bc095605db0696817740b560597047483394014e094d81a78213a0687000307168115c037a08dd0433808f40f52029d045881dec110e07dd03878377c09e20501027f813940b4e05ad04008252c129a0257008b810ac117e0a1701a18232c02ba0e330533c06540336019d005d824bc126e0f1881a1c239c106e0a2301a1827e415a90a17843382004129608dd011e81ea41112077d03bd8221c0fba070f038881f7c1bbe0957048e802ec033600c7071a8331c008a08d504798263c04f60b27072b80b3c109d094d8001816b40b3605a102d38139409fe05010278838b408ae01bd046e8219c047a07a9024a80a74116208e7044481df40e2207df06ef825341196015100ae826c418d2094504fc827fc14ee025f06d0825ac141a098f06d183474052a0d7d0069822b4022a08bf05b482074142e08e906e282d7415d604af0516802bc136e0549019f80e7a142f08dd0433808f4082e00ad046a82d3c04fa021104278082603b602088506c2604133a0e4084d8c219c1002094b03bd8221c0fba070f04a18288c0176083704c6c070c0dc1094d82d68166c0b4205a70272813c40f5204950473822240efa071103ef8377c127609f904ff8097c009e098f04ce82664129a03f5014a823a4089e097b86e282d7212df026306be4253611ba0867011e811b40486014f020b8207212770867027f82004129605ad02cd816840b4e04e50280813c411ba023d03d48125411ce088903be81dec110e07dd038781c440fbe0ddf01a18255c123a00bb00cd8031c198e08f304c7811b4083e08e906e2822ce1bda07f7850f8178208db07a9046a80f4404f60f2702f84107e029e038580b6803ea068708e7044481df40e2207df041b82c7414460ce50594406f6141e04370279800840f5a0a0f021b813cc004208e10435808f4116a0ddf024a80fb4037a08cf00a88034c0686094504ff822b4022a08c305d48107c11dd03438470822d402ba086b011e804f411de034300cd80674169e092f00568045410420b73046140d0e11c201510719803ec022a016d04618332c11b101bd821b8377c07de03ed0470808f40fce078503c181c54144a0a0f074380ecc131e08f501c480f141c62099d04d080f5c118608d904ff80454029e0e3500b5804f40a8a019f00d1808cc11de01d907754008614f60c6c8001c377c1c5a0003001081cf40e3a072103a0806f40e7d) (ReplayFast.packedGroup 3 0xb19842782bfe018e05a5801383312027f08e702aa8219c09fe080104a581ea4092a029d046e822240efa071103ef8115c1bbe08e90295822fc022a0173056a8066c031a00fb0255805740b4a013f057cc263c15af03b3013183602027f0ddf03d48125410ce04ff04008252c11ce0555047482b54046200c7045f814040ef6088703ee81c3c11ea0cc5009f809e404f6084f046a8029c004e01e506dd82072027f04ff04008377c0f52049504338252c11ce0555047482b54018e070f03bd81f74110e0501047a833141c860113045f822240efa071103ef80a5415ae099d01238090c103a01b706ce8009c0212084f009f815dc1e4e08d4856bc155409ca))
def a7 : List (Nat × Nat) := [(1,0x1f00e0066032413807c0380120030010), (16,0x3f41f20f10740340160070), (40,0x3e41e20e006603241800a104881f00f007002400e0030010), (159,0xfe07c83c01d20e006a83401920c0058028413809104001f00e004d02400e0030010), (222,0xe0066032418009c04881f00f207002400e0030010), (249,0x16007002000fe06102b815409a020), (260,0x17804001fc0f20740340160070037), (417,0x8003f41e80ec07003741a80cc05e02700f8061), (450,0x16007002000fe06102c015c09a020), (474,0x4001fa0f407603801a80cc05e02700f8061), (527,0x16007002000fe079030815c09a020), (566,0xf607803601aa0d006482e01100870380158090018), (661,0xfe07c83d01e00e906a834019e0c906002c014209104001c00c204801c0080030010), (715,0x70033018007903081540a004d0220104070020), (722,0x12805402200d004802100e006e03001780a40440180090040014006), (725,0x2800f9078030017209904001c0070020), (756,0x5801f80e8070034019209904402000fe07c02a8134090020), (773,0xff07c83c41a80cc064827812208803e01c0090010), (784,0x3b41a00cf0578244110010), (1019,0x4001fa0fa07a03b017607c), (1113,0x8003fc1fa0fa07a03b01aa09e04e024811407c), (1161,0x3d01b00d506102f81780b805a82c015e0a204c825012408a04400d005c018), (1178,0x7f83f41f20f707683901840a2), (1181,0x1e80d806a830817c0bc05c02d41600af051026412408a04400d005c018), (1190,0x7b03c01700b205302580e0036), (1193,0x3fc1f40ec075833c1940aa), (1207,0x3541880a404c8230110085), (1213,0x2000ff07e83d01cc0e406e030814407c), (1222,0x5041680a804401e40d0055024010807803801a80c005202200c004802000a), (1240,0x7e83c01800bd054022010007903801a00aa04801c0080030010), (1286,0x3c01b00d4068033019208f044021c0e0048), (1291,0x3fc1fa0f907b83b41840a2), (1331,0x5841980c0054022010006802e01540a004d024010808203801800a404402000c004802000a), (1384,0x17e07f02000fe06e02f015c07c037), (1386,0xa003e41e80f006c03541800b004402000fe07001c00c0040018), (1387,0x1fa0f406c035419209904281840ba04d), (1404,0x1fa0f406c03541920c2051026412408a04301840ba04d), (1407,0x14105402200d004802100e006e03001780a40440180090040014006), (1420,0x5041e00b605402200e0068024010807003001780a40440180090040014006)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2fb0717815ac13d60b9f84f2827841ab10ad381118089c037202f705d98279c13be0d6d02ee42b2e050e028b05a180f741b01001b8473815540f5204950433823741112077d038881f7c1bbe03ed01f780ecc0762098f01c480f14134609a1045f82354022a016b01688252c1616083704ab802ec0336018d0569812ac02b60163000d823a413e7060501f4c2acc16b9001b84338377c0f52049501f78268c05a2094b041b8255c017600cb0066808c4018e0b9d04ce80f5411ea08e704f98213c07d200a700f28020400fa001b056542e76092a03ef04d180dc4140e02e104fb838c21597094b03bd8221c0fba070f05658331216170369006f42b2e1296077b044381f740e1e083704ab8247400c60061002382b04188a08fb0038825b4039909f38433822240fbe036102d7816cc0c0a01e702b5836741496081d04f08280c05f602f700598354a07d303ef04d18267410ce08e703be81c44109e00a7001380794103a0a030718827fc13f609e900778177405f6022702e480e7205a30bb90400404ae1c5a000300de801440f52029d043382374116208e7044481df40ef6088703ee81c3c0e2207df022b8377c09e20501027f82004129609f3012c8095c022e042b01f280fa4117e012b01688185404760b0b04c7823cc159600c7066382484123a0d7d014582cb2159708f3047381df40e2208e9055982374116208cb00ae8219c000604ff04008252c09ca04f103d481254111207df06ef82b2c0aae0559057781644106e0da9053b82a6c0032039506be8207413ea00af077a8177a161708dd04588232c02ba08670001813fc1002094b02728140409e207a9024a81dec110e07dd03878377c11ea0b0b04c08239c0efa0711047482acc10ce094b03d4822240fbe0acb02ab8167c15de0591041b8349c1536029501ca809e416c3081d00518213a159708e703be81c4411d20ab3046e822c41196015d04338252c111207df05ae812bc14560b610565816d41b560da504a182de614ee00ee85b0c23a410ce094b01b480d840b3208370427817fc01520a9a8168c2374116208cb00ae8219c1002094b000181ea4092a08e7044481df40ef6088703ee81c3c0e2207df06ef82b84131e08f50168811641617019b006382c2c198a08d50547c390c164d04598473823a40c0a086705a7816ac01760acb04ab80e360aae08368168c23d410ce080104a5823740f52077b044381f740e1e017300c68065403360cc505a78390c014e0b6f0427404ae085608bf01f482374022e02590433813fc1002094b02728140409e207a9024a80a7411ce088903be81dec110e07dd038781c440fbe045706ef8155416f20615011d823a415660ded05ae8287c095600ef04f5827e414ee004f06d083694131e05b5047a80da406c202870145820dc109e0e3d04ab82474006202d1066280e34032a007905b082ac402ee006505478064400e6012b022c42de611ce05550433813fc1002094b0280813c40f520495014e822240efa077b044381f740e1e071103ef8115c1bbe0ae104c7823d416f208e90302837b4143e00ef053b836940b6a03610143816ac109e0e3d0063800c419890b7983be81c440fbe088906ef8115c0a0204ff05708263c11ea05550215822fc04b603e9046e8045c10ce080104a581ea4092a077b044381f740e1e0173056a8066c018e018d0662836041c860285071e427ce1c5a000300de8014410ce04ff04008252c0a0207a9014e82374116208e703be81dec110e07dd038781c4408ae0ddf00258232c02ba0a67030a808ec11d20ab305bc827cc13de0a0305c5803bc1abe05df040e820dc0ab2059104dc828ac12ae091d02ff802bc1b560b8980638032c198e0017003842de61c5a000300de8014411ce07a9014e81df40e220867046e8115c1162004b0533808ec11d20ab3030a8232c09fe080104a5813940a0204f1024a822240ef6088703ee81c3c0fbe0ddf05bc8263c11e609a5012f82e24165a0957048e8331c018e0dab05658155c0ab20aef02c8836a40032029501ca820741a8600af057540e56072a0523030042b2e11ce077d0388823a4156608dd04588232c02ba088903ef82d740b6a04af0515815c41b4a084f0051802a41596081c85c4c239c0efa0711047482acc11ba08b104658057410ce036102cf81664109e0b5d0257828ac136e05ff06d6802a4073d0b798473838b40f52029d03be81c44156608dd04588232c02ba0003024a8377c13020a0d07208097c134209ff04fd831a41716059f05a3c349c05290a67846e822c41196015d0433813fc1002094b028081ea4092a088903be81dec110e07dd038781c440fbe0ddf057083904131e03cb01e8822fc11aa011500b58299c15a50ae1843382004129607a903bd8221c0fba070f047982b841e6e0b2d8591820da15c3086704008252c0f52077b044381f740e1e036902d583cac106d013f84658219c11ba08b10444826041e420a0d07208235404be09a300f98052c13d2019b020b82d3c1bae081c8025c1ea4053a0867046e8239c1112077d038881f7c08ae0ddf02aa804fc13e609ef04f8827b414060255002782074131e00ef0474808ec009500ef830282b82009708f50433813fc1002094b028081ea4092a08dd03bd8221c0fba070f06ef802b4169e019b00638044c198a0e43001382c9c109e08d501b0809e416de016d014a839f407ae0267045f820dc022a01b704ab82474031a010900868012c01da00ef061a404fe11ce05550433813fc1002094b0280813c40f520495014e823741112077d03bd8221c0fba070f038881f7c1bbe013f030a808ec11d20ab306f68287c0bc209f904ff829dc009e025f06d28263c048605b5047a8207406d20361041b8213c12ae0027005183314163300c706d5404fe11ce05550433813fc1002094b0280813c40f520495014e822240efa077b044381f740e1e071103ef8115c1bbe013f030282acc1bda0a1f02f0827e413fe0a7700278097c1b4a098f0121816d411ea081d01b082c640b55) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x84f0302807a41b310007848e8044c019600c706628011c18b208fb0484801c400ea097704b680734039e01d100aa806ac12c601b3006b80424021a00ed061a8249c129e0c4500038311a0ad708e70255810ac117e0173012d8095c0aaa0495014e8219c1112077d038881f7c164e08d50565816bc0b66060500f383674103a0ad30053802cc109e) (ReplayFast.packedGroup 1 0xd782aa8219c12960ad50118810ac117e0173008b81dec110e07dd0387823d40ad6099f072182c2c106e0957000380dc4058202c502d7816cc103a))))
def a8 : List (Nat × Nat) := [(3,0x5041e80e806c03381680a804401fc0f807803801780ba05a02c81500a004f026812008403c01c00d406002901300880380180090040014006), (13,0xf907803a01c00d5068032418009e04e024410007c03c01c009a04801c0080030010), (37,0x3e41e00e907003541a00c9060028413809103e01e00e004d02400e0030010), (107,0x1fa0f907803a01b00d506883241800b00508270132091044021c10007f03e01e00e006102e81680b205402681200700290100070030010), (119,0x3fc1fa0f907a03b017809e04e024811407c), (149,0xe907003301920c004e02440f807002400e0030010), (159,0x7803801b00d406803301920c0058026412208804382000fe07002400e0040010), (360,0x7c83c01d00a604c82200e0028), (454,0x1fa0f907a83c00e0034), (458,0x8003fc1f40f607582bc0fc03f), (500,0x2000ff07e83d01b809e04e024811407c), (556,0xa003e41e00e407003601a80cc060027813809904001f80f807803800e0060020), (1273,0x1fe0fd07c83d01b809e04e024811407c), (1331,0xfd07c83c01d20e006a03401980c906002000e004801c0080030010), (1351,0x1e00d7064826411c08804381c0052027), (1381,0x7e83d01b00d506883241720a6050826411c08804381840ba04d), (1385,0x17e07f03f41e80dc05802bc14c09e04e024811c08a04001fc0f807602f013c07c02e), (1392,0x3f41f20f006002a011008504001c00d004801c0080030010), (1413,0x7c83601aa0b504c8258110018), (1420,0x9483000c204101f00f0070030), (1430,0x7e83e41e00b804c82140e0034), (1443,0x7803601a80b805a027013209604402100e0018), (1456,0x1e00b605701c008203f), (1468,0x3fc1fa0f907a03ac17809e04e024811407c), (1476,0xa082d015008803a01a00aa04802100f007003501800a404802200c004802000a), (1486,0x3e41d00d006482a4132091044021c090010), (1487,0x3f41e40ec07403601aa0c9062030815e0ab051022010e048)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x375024a80fb407de00e100718233c0c16015d0069823bc047605e900cd80674033e01a30119804ac01060853000e816cc1a92098104d282654132e0295013e8236401b208c3008a82b6414c60a6902a280b84128a09eb04fe8201401e6008d049e820ec066200bf019f802b402cf02f9041040366086e0a0f012f813cc0042086b03f380f2416d2041b041081514015a0a75005f82bb412ae083a800ec283c086e04f30010823bc119e07ad024a8377c1d0e001d006c4020e010e0083040282ec4107500d98507810dc09e6002104778230c02e608b5008a8377c0f5a049501f782994047608cf03c181c54144a057502bb8236415b200d900a5823d41d6e099d04d080514194e0544800ec0fbc07da07ad03f381e14144a0ccb071b80f3411b2098f00a5805b403ce099500a280a5404fe001d0429404ae0fce078504a582524100a010585b58208201c70ddf03d68125407de03ed03f381e14144a03b304c782e7413420805058580234107500e180288283c086e04f30010821ac0f5a045706ef807e4023604268028c282c054e07a903d6810dc003704f300104005600060ddf0325838b40ca2065b03468115c037a0051038881df40f5208e704588237410ce029d024a804ac003601ab000a81854047608e905598038404b2025702158096c0d3208bf00718155c020a05b1001780fc41bc6098104d082d1a020b086704738155c106e095702a9815640a9608b1046e8045c0efa0711047482acc035608cb00ae81254111207df01b080dc4050e028b02c98213c1002091d007f836ac033600cb07a6801c411aa010304c78041407ba0d7d04fc827d41abe05df04dc812fc023f0a2d02394041608de0d3300bb812fc0322011f02224040e130203d10566403fe11d2088903ef802a40146060106f38207201c708b105e382374022e069b032781b4411d206d5036d8232c02ba06af035281af4092a06ad04338239c111207df0366819740d060679035c81a540da606c30363816bc0b6e0b5d01b480d8406e202870145815cc0ade04af0339820dc0cee084f0333820040cb20655036481aa411aa0a2b04ab835141e9a06b500cd836ac015200a3033f817f40cd2081d02948148c0d7e0da504b2829fc18d209e704fa80bec16b6003101ee8034c0cc2068b0342818fa01c30e2d0001806f400a208e703d480a740efa0711043382374002a023b047482acc0da206d5030a81b6c1bbe012b00d5822c4003608cb00ae81abc0d4a06bd024a81ab4111207df03668115c0cba0683033c8192c0d7206950369819440cb6068d036181a7407da03ef0069800bc0d0a036901b080dc4050e028b0339820dc0cee084f0333820040cb2065504ab835140206055902c9835240d8a06cb04d2807440d3208bf05e380454020a067d06d58066c01fe0f4d05c981a9c11aa00e300708349407a603cf034482bbc14ee013f0335820741b960d1b0318818fa027f052304f081412020b08e9044481f7c015200a303008207414c60de48081c213c07da08e703be81c4411d20ab3046e822c41196015d0433822240fbe05b705ae815bc095e0a2b046a826dc02060dab00cd83d34117e0e3704c782694076e0b6906d280e7c15d1010381f7823a4015200a302fe820741406052706f1828341c6209a30068c27a41a71001587168000c037a0051046e822c40256001b0465805740d5e06a5035e81ea4092a06ad014e8219c11ce077d038881b3408ae065d0341819e41bbe064b035c81a540da60651032d81a340d8606d9006881b5411d20605055981b44027e019b000a8095c022e042b032781a6c031a0189034c822fc02ee014b05e381ad40d4e08d502b781b2c0b6205b702ff8180c06d2036101b880a1c05160559017f819cc106e067704278199c100206590237819540d8a066b040e8372c1a8a00a901ee80f4c1a36067d034381a240c7d001587168000c037a005104738377c08ae07a90095822c4003600d1047481814092a029d01f6800bc06e200150400400be119608b103d4822240efa05af02d8835240ae2098104ca8213c052a0d57059b40056119608b1024a80fb401a603ef009f803fc019600c900cd8239c0efa0711047482acc0c0a086700d58237402ba088903bd8221c0fba070f03ef80da406c2083704278255c123a01cd02ac8164c1a9200730038823cc134a0061000a80744117e011500c682e4c02ee017500b380414020605ff030182b04015202ff001780154103901d1830280f2415d60b690577802a414ee039f00e7c287c1abd01cd842780fb411ce077d0388823a415660605046e822c41196015d0433822240fbe05b705ae815bc095e0a2b046a826dc02960189008a822fc1c6e098f04d280edc16d20da5040e82ba40146039e80d5c22240efa071103ef8252c1292080106e382072027f08e704748181410ce05ab02d78155c0aa60837022c8255c035500d1846e822c41196015d0433822240efa077b044381f740e1e071103ef804fc022e042b012d822fc02e6018d00cd80674169e05ab0729824bc014200b1049f824f412ae0959006882d54165a0b130560404fe119608b100aa8066c0b56013f0498806ae12820e5280aac237402ba01f3046a8332c1d7208be809fc125410ce088903be81c440fbe0b4f02d5802ec015a0957040e82cb41406013f04c74006e0f520495014e8219c11ba08e7044481df40e2207df02aa8006c0c2a023b02db823a41bda0a1f006bc285c01dd001b8473815540f520495014e823740efa0711022b8006c022e042b045f8035c11d206050559816bc0b6e0b5d02d5815bc0956019b0086c235401db016b00c64035e08ae07a9014e8006c085608bf012d8239c0aaa04950433823741112077d038881f7c1bbe0173006b8200406e20b6b05af816bc0b66081d04278181403d20d9c806bc237408ae07a9014e8006c085608bf00b98096c022e08e702aa8125410ce088903be81c440fbe0ddf04a582b540336018d007d82be402c6015b00ae8377c0f520495012d8035c11cd) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x279032c819d40d5a067b032581a540d1a06c3034e839041e420a0d01e580f5c134606a9046a8193c0d3208bf03448198c1a8e0bc700b581acc069e034d067280c140da2066d0059819f40c6600e1835f806e40d8100d985118155c0b2a0ae306348020e14ee0da0800ec014408ae0ddf0507810dc09e60e870512800840f5a08e1045a821ac053a) (ReplayFast.packedGroup 1 0x5d61cee02cf00b982074031a00ad00db8065c0336012b805f803ce125600588071c1b2c111208b1046582abc0d0e015d035781a94109e077d038881f7c131e))))
def a9 : List (Nat × Nat) := [(10,0x7003301920c004e02440f807002400e0030010), (13,0x3f41f20f10680324160070), (14,0xf907883801980c905082440f807002400e4030010), (23,0x4001fe0f907803a01b00d4066031417009e04401e00e0018), (40,0x7c83241820a104881f00e0018), (65,0x7e83e41e40ed07483241840a2), (104,0x3fc1600af053023811a02e), (107,0xff07e83e41ee0f406102f014409e04e024811407c), (108,0x7e83e41ee0e907003501980c906102e016a0a204e01f00b8034), (112,0x7bc0fe04f), (113,0x2000ff07f03f01f40f407803801b40d406803301940c803f41ec0f007303901b00d406803301920b805a827813809904402100fe0700308120082036), (118,0x16007002000c205c02b814009e020), (121,0x9702b80dc03e01e80c005e026), (127,0x8003f41f40f907b03d41e007e038010407e037), (129,0xe807203601ae0d40660324184088043815409a048), (130,0x7e03a01840b8054828812408a04401f005c028), (134,0x5801e00e006b02000e006102e014009e020), (143,0x7b03781ba0db06c035c12c056), (149,0xa004b81800ae04001b808203e01800bc04c020), (159,0x3fc1f40ec075832815e06a), (170,0x5801e00e8070034019209904402000fe07002a8134090020), (179,0x7e03b817c0b005502980f802e), (186,0x78038018c0c005b829c12c091044021c10007f03801840b80500278104060020), (213,0x7c83c01d009904401c0082031), (231,0x4001fe0fd07603801a80cc05d82700f805c)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1db076583cbc169e0151044e8066c0462018d011380ae60956045b072e81772000f06070453814c410b6089f0451808f414f6087103b381f1c0e62079d038182b3c141e086f03e281d940e0200070415801ac0fea02d5016b80d7c09fa084307978029c1d96089d05a780544042200c9054880a7c131e08f304d28097c16d2024f040882524035e092705008287c0bb202af84dc806d6087e045a80d7c2f4400b601b500d7800cc1bdd029f812282f4a00d7085b04158255c113e08a3011e821c40ece07c7039881e740e060acf043781f140eca070104a5806a405b2091d005d83cbc06f200c7044e8331c008a08f304c780914059e0bd48003c229c10b6089f0451808f410e2076703e381cc40f3a07030567821bc0f8a076503808288c06ce035b03fa8210c129601a900538076c017a0f2f0063803340422089d01028001c00d601178662801f412020a928035c00c4004e0811000ac092c15bd000781ce80e641422024b05b4827dc134a032b04c7801ac07b20081016582d0a00070e2d06ef8000c002a073d038e81c840e5e071b037781d040e66073b02798125414f60611000380dd4004a072b070880abc053e0a2105b38151c074e0429039a80a6c0e6e015d06348152c0aa60d75057283244022d029b82aa83702004b0611027980a8c0b5e0557039383884011a0a0903914001e002a073d000181d040c220a7b027981cec0e66072f039081c741c5a0007070880abc0536029f051082d9c0a8e0439021481cd4004a073700ae831a40aae054b02a981c9c1aea0ae503a181c9419220173008b80e9c0476095704a4802b4031a00c580cd80312022f072503a181d041442073b039981cdc02ba0c6902a98155c0e6a071d024a81cbc0e420ddf005c8033c16fe0a610638812bc136e039702ba80d240e72029506ad82604132a0ad901f84033e0e860725005c81cec02e60733039b805740dde071b039781c840e3a0ddf011b83aec0466022300ed807640e52073901bd8040c04fa098f014a8264c13220dc30500400960e820a21030881c74092a04f3039d81bbc0e3605550631816bc0e86023700674001e002a073d000181d040c22071d024a813cc0e760733039781c841bbe0e2d039580094057209b304df826ec138209bd000381cdc02ba04af0164810e408520735008b80a54067e055702a5815640aa6072706ad800641326037103918282405b50371839581c9c12ae073b00ae81cbc0e42094b048e807a400e2074300cc835d41e9a05fb01a0c15bc0e71033f839d81ccc0e6e015d039e81d040c220a7b027981cbc0e420c6905ae816e413de0a2305448151c1ab60a6b0530837a414950117839d81ccc0e6e015d039581cf40e820611039781c8406d20371039381c8c12ae094b00f481d0c022e054b02a98164c05ff0d7502fd4045e0e76072b01b481c9c12ae0733039b8057406e2072304a5807a40e86073d03a08184414f60495027981bbc0e36072f0390831a416ba09ef02dd8151c1aea05e504b282e540b6e011704c740b260c220a7b027980fbc17460afd0531831a400a3055306384001e0e76072b001281cf40e820611038e8125409e606ef038d81cbc0e420ddf02aa82c2c0e4e09570028810e408520735000380a540b5e0263011e8263c04b60e3500cd802ec129609490391809fe16d60724812dc1ce407a201fb823a807e6089a0bb68003c1cf41bbe071d024a8014408520735021c81cac0e4e095703a0815540e7600250308813cc0dde071b039781c8406e2028b03918252c123a000704c7823cc076603f106c0806f40b6e0a6500f481d0c0ade0cae80f4c08ec03a3017300a5406f60e56072304a581cec047a00bb00cd8031c031201fb06644001e0e3a0371039180d840e52073d06ef8125400a20429039a810e40e56072704ab81d040aaa073b00128184414f604f3037681cb40e3e0719039781c84000e0743008b816dc0ad2056d00de8151c0bfa09ed06e2816f407620d5880dec29ec1aea05e504b280ec416b601a384fa81782029700bb0094c066c03190117839580dc40e46094b039d808f40b3a00bb060b8036603360e348003c23d4123a094b01b88255c0aaa0025024a8377c04760173005d8066c018e018b00c6804a402b601630565800c4008a01fb0003401460e7a07410308829ec09e606ef038d81cbc0e4203ed01f78008417460afd01d98281419f20c6b05318263c0e4a0743053580f2c003b01bb02964005600060ddf07168194400a20457000a800740fbe071103be822240f5208e704588237410ce0375024a8036402ea08cb00ae80644037a0257008b810ac04b608bf070c820dc165a055705118263c0b5e05b3030a8181411d2017300c68067c03460233070d8051611d20173047a820dc0f52077b0387809e40aea0577046a835bc0296081d073b80b2407ae0145065382c6c05ee034104f280cba037b08cb03d48125406ea08dd0458822240efa071103ef8377c039a008d041b82cb40aae098f071b83c84117e08d507a68067c0346023300de407361112077d038881f7c10020a07016d82e7416ad01bd86ef806440f520375024a816bc0c0a08e9030a816cc07de03ed0465822c41112077d03bd81c3c0e2207df004380234109e08370596815d40aee0a2304c782abc11aa08f5071b82674134203d704d1827740296016d045f80514065e011506b78329c06820197856f8207203230e13070b405d60f52049501ba822240efa071103ef8377c0aaa00e3012d83864106e0b2d05118099c1616098f05cd809e41002008704274038e0f520495044481df40e2207df06ef80fb407de03b304c782e7413420801058580234106d00d983d48125406ea029d00288219c11ba08b10473822240efa071103ef8115c0cba0683035c81b4c0cb604f10280813fc09ca06bb033382004012a008704a5802340d9a084f0338820dc165a055704c781b1c04f20b0b014a8232c04d2015d0329803640b6a0615030281b640dae08e900718045c085603e5071e805d4117d) (ReplayFast.packedGroup 2 0x19b01188063409560d81022d82b4c087e0243019fc26e4131e0a1f016bc277c196902cb842d8255c113e0897008a808f410e2076703e381cc40f3a07030567821bc0f8a076503808252c035202d9048e807a401760d8100638293c165e0cc7047e823cc078102c984538216c113e08a3011e822940ece0703051180d9c06b607f50421806a4014e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xa7b03988283c112e079d03b381c0c10e207c703038229c000e0899008a805cc0592082b04ab80b2c0fea02d501af813f410860f2f00538076c1bd60d67044e82d3c1022) (ReplayFast.packedGroup 0 0x371842181724069301db01144001e10b6089f0451808f4114a))))
def a10 : List (Nat × Nat) := [(1,0xe0066032413807c0380120030010), (3,0x4041f00f407883a41c00d806a83401980c806002e413c09c04b02500f804801c0080030010), (10,0x3b819e0be057829812202e), (14,0x7f03bc1d40e606702b80fe02f), (18,0x3f41f20f106c03241700900440104072010), (40,0x8003f41f20f507783b01cc0dc06102f014407c), (53,0x7c03a41c00cf06403001720b403f81340900380148080030010), (98,0xb0820008203e01e00e0060020), (103,0x7f03bc1d80e807203801b00d406603241820bf05e02e01600ae04801e40dc04f0240080030010), (108,0x14107002000f206102b814009e020), (113,0xf907803a01aa0d006482440e004802080e4030010), (139,0x9b04a016c0a804401d80d004802100f807003701800a404c02200c004802000a), (148,0xa0838010006102f01700a0020), (162,0x5f82ac14e07f03e41ee0f407803241780b805b82c012208e044021c10007003081540a004f02080d0030010), (165,0x70030010006102f01700a004101e00e0060020), (186,0x1fa0f907803a01aa0c905082440e004802080e4030010), (200,0xf9078032412208803c81c0082039), (203,0x3c01dc0be05302380e002e), (209,0x4001fa0fa07a03b014a07c), (215,0x12e05701fc0f207502100f806e03501800bc0540220090038014004), (218,0x7a03701b60d806b8354128054), (222,0xf9070030015009004401e40b805002400f00700240100060020004), (230,0xf907803a01a00c905c02641220880380120050010), (232,0xe006002000fe06102e014009e04101e00e0060020), (244,0x7003000fe06102e014009e04101e00e0060020), (252,0xe806b83541a60c904a822010e048), (253,0xe806f03601ae0d5064831812c095044021c0ac048), (301,0xe806f03601aa0c904b02541200880438158090010), (319,0x7403081700a9051024812008a04400b8050010), (333,0x8003f41f20ec06a82fc17809e04e024811407c), (335,0x35c19e0a604b0244110087), (343,0x7a03701b00d706a82e813c09c04a0248114054), (348,0x7e83d01d80d806b835417809e04e025012408a03e01ec0ba054), (356,0x3f81f00f407603a41c00d806a83201800b905a827813809904a01f00bc0500268120070020), (357,0xfd07a03a41c00d806a83301900c005c82500fe07902781200700350148080030010), (363,0x3b018a0bc05d82c015e085), (383,0x4001fe0f607903c41c80de06102f814407e), (415,0xfd076036818a0c205802bc14409e04e0248114086), (416,0x1fe0f907b82400ac010), (420,0x17e07f02000fe07a03c81b807c037), (440,0x17e07f03f41f60c805d82d810007f03c81b809003e)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x76905a7806e4036601ad00cd808c4019a021102a28107c031a0227063a8056c02c60ab9060e80704037e0c2506268312417b60be106cd8086c12220061003f8020416960903000f400ce0e62079d01538216c053a02ab01f8820ac12ae08a1038181d9c114a033f044f8228c047a0a7b043881f1c159e0a0f00198054c035202630146809ac131e0245012f827ec13ee0d7304a5824740176019b0063808c40196041f00388227407b2029f073b83a64059e02c50408826e4008a00ad00fa807ac18ea00fb02a2805ec0a3a04750114811240b9205dc8019c0fc4105608a1038181d9c114a033f042d8227c1146023d053d821c40f8e073103ce82b3c141e084300538076c169e019b011880334042200c9020f822740066054505ba814440a3a081103b4805ec006a0281003e8009c006e0b8303fa400d608fa029507628098c07b2098e8019c22741146084300ed8216c014e070303b382294067e023d053d821c40f8e073103ce82b3c141e086f03e281d940e020c75055c8109c04f6028104c7801f411e609a5012f82da4049e081104a4800cc006a01af0492837ba084f047d056780a5404c6098f012280f64053e025f074c8297c13f609e904dc83b140986022702e4817740892047102c582a2c14760ab1028180b04073103f1845081c0c0ece08a5019f8216c113e08a3011e81d940e020c0d060982f6414f6087103e381cc40f3a0acf050781f141446026700348054c1132017300f882274029e0f2f020f80764082e0c7500cd808cc1022054505a78147c016200b30115830ac17b60be106cd81774093e09b901f2c0c0404b309df0558407c608fa0bba80a9c216c113e08a3011e821c40ece07c7039881e740e060acf04508283c0352029500a9811f4113a0f2f020b8204418ea0b7480d4c216c113e023d043881d9c0f8e0731038182b3c04f2027d04c782274134a014f05b48105c1021006983ce8099c1446085b044f808f40ece0703043881f1c108600a700ed82d3c033600cd020f8227408fa0295013d82d2c131e007f04ed82e1c00d203328003c000c0e620e2d03ce80a9c10b6089f0451808f4114208a5053d80aac053a087103b381f1c0e060acf05078225c10de07c503b281c04050e028f00038157c0a9a056102ad820ac12ae02b9012c8095c087a042d044c807c4114e0607063182acc1aea09e7050f8151c137201a90450821c40f8e08a706ba8151c1146085b042180de41ae204fd0525825a40a0a0a330301817f407bb01e3005480f3e1d92020480f8c2284114a0a7b03988283c113e087103e380f3403e202d3830380b0e1aea054680f8c227c02e608a101e68216c105609570451808f40eca0767038181c04181a0c13043881f1c0e62079d05678283c114a086f03e280b0c06be07f504a58247403d200bb00ad8058c03360231006581b84183a018b00398069403e201a70612836240446022705ed806b412fa095105f0831341b36021a8161c216c1056095704518228414f6087103e38210c06f200a706b381da4102201b902a38175c1ad202d3016183964140102b98450829ec0e620a0f043881f1c057208a7030383802057308a3042d8228414f6073105078227c10e207c7015c82264022a017301e68151403720ae5040882524015a013d042d820ac12ae089f011e802ec10e2076703e381cc40f3a07030567821bc0f8a0765038081da41086035f077281b840fe903cd842d820ac12ae08a3011e821c40ece07c7039881e740e060acf043781f140eca070101e0806a606be07f504a5806a4079306e1005d40f061056085b0451808f4108603790053813f4169e0211055c40ae61056085b044f8228c047a079d045080ecc00d607f501af813f410860ab9005383b22000f000303ce838b40516028f04508229414f60731015380aac053a0a0f044b81d9c0e060007012c8095c087a042d044c80cfc057208a6819fc181c072d02b9844f805cc10b608a3011e822940ece070303e380ae410560957019f80d7c0fea094b048e807a4017604ab00ae836040336045b020f82274087e09b9050f8177414360cb505008295c0579033f842d820ac12ae089f00b98228c047a08a503b381c0c10e207c7042180de4014e01db06f58359c169e081100cd808c4083e018d044e812ac1b02045b0569810fc0582033e815cc216c113e023d045281d9c0e060a2301ad8210c014e01db05a78066c0462041f071980634044e02b9044e4001e0006079d071680a3c050e073101538216c113e08a3011e81d940ece0703038083034182608a10452829ec0556029d043881f1c159e0a0f044b821bc0f8a000702a2804f4114e03b3044c804540372017303b48210c06b6035f041581fd412ae094b005d807a40336023100ad8058c03160c1d06c483b94044601ed037040ece11420a7b03988283c027a08a702a28216c113e08a3011e821c40ece07c7038182b3c0a220b75028e81424102200ad05a78066c0462041f044e80ecc108601db03b4805ec1d8a02cb81ec8106c059503b3856780ce4131e08f304d282cfc04be0a4b020e8106c073f057b023740ce6048a03d9014f8097c1d32033b019a80ce413f609e904dc811bc156204c302e48089205ab0811043881d9c0f8e0731038182b3c06ce035b03fa8210c004e0b45002a80a7c049e02cb84c780b26134a025e8003c000c0f3a0e2d014580a3c050e073101538216c113e08a3011e82284114a0a7b015580a74141e089703b381c0c000e0543016a822640592082b01cb8229c03720173016581da40fea035f042140e5e18c60371850f837b20593089f008a82284114a0a7b03b381c0c10e207c705118380c05920173045340b56114208a5053d81cc4141e0543052c8216c113e08a3011e821c40ece07c703ce81c0c159e0e97028e814240a3608a70408802b4169e019b01188107c113a0371003581fd405aa035f027780a7c10860a4b04c781da4088209a500bd8097c0836047481b8c229c114a076703818288c06d6035b063580dc41371) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x8f500b98216c10560957011e821c40ece07c7039881e740e060acf0452821bc0f8a0765038081fd4129606e10662807b4059e0dd304088090c15a50035842d81cc4169e00bb0059802b412960e6f0408835cc057e024305e54007e113e0173008a8216c1146023d03b281d9c0e06070106068304c114208a5053d821bc0f8a07c704218029c03b6) (ReplayFast.packedGroup 1 0x353082b042d8229414f6073105078227c10de07c503b281c040486025f04fd827a413ee05db06b9814c41ac602f6801bc08c4018e))))
def a11 : List (Nat × Nat) := [(3,0x7c03801aa0cc05c82700f807002400e0030010), (15,0x3f81f00e006803201800b605802700fe07c038013c09a04801c00d4040018), (25,0x1f00f407003541a00cf06402e014209c03f81f00e004d02400e0030010), (26,0xa003401900c005c02dc16008804382000fe04801e00e0040010), (27,0x14107f03d01b80c806002dc1680b0054027813808703f81f00f2068030816409e04801f00e0030010), (52,0xfd07a03801aa0c806002e016c0b504401fc0f204d02400e0040018), (169,0x3e01d80e006a834019e0c806002e016e09403f81c009a04801c0080030010), (212,0x3f81e80f107483801b80d506803201800b805b82d015e0a6044021c0fe07c03c814009e04801c0070028010), (248,0x6b83541700b704c8250110018), (300,0x1f40be05e02ec1640af), (348,0x3f41f00f207203801b00d506803201800b905a027813809603a01c009a04801c0080030010), (353,0x4001fe0f207883b01d00e406102c0144070), (356,0x340160091047022010a010), (357,0xef06b834019e0c706102c01440920488228110010), (361,0x3fc1fa0f207883b01d00e406102c0144070), (362,0x12e077835c1a00cf06402e416a0b0057026412c06e02400f8060010), (412,0x17e07f03f41b00d706a834019e0b905b82c013c09c04b024812208a044021c10007f037015807c010), (415,0x1fe0fd07a03c41aa09e04e024811407c), (440,0x4001fe0fd07a035417a09e04e024811407c), (459,0x4001fe0fd07a03c41aa09e04e024811407c), (463,0x7983781b00d706302dc12c056), (473,0xfd07c03a01c00d806a834019e0c806002e413c09c04c82580e004d02400e0040010), (480,0x1f00f107483201800b905b02d00fe0740308120070020), (484,0x1800b4054022010007903a01a009004202080f007003501800a404402000c004802000a), (486,0x3e01e20e906403001720b403f81d00c204801c0080030010), (487,0x3e018008003c81d80e806802080f8070020), (494,0x7c03dc1800bf04001e40e806802080e006e020), (498,0x3e817c0bc05d82dc16a0af), (504,0x7c03d01c00d506803201800b805a827813807f03e01c009a04801c0080030010)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xacf04508283c10de07c503b281c0403da019b010880324083e0e3300c78080c03fa089d008a805a402f6017900eb8074c0442021f063a809f411320b75003582044001602f704a480914049e01a7002a8015c131e00290492823cc1559003980538076c17220b4e8009c000c000e089b0398838b40f3a02a7042d8227c1146023d0155821c40ece07c7038182b3c11420a0f044b8004c04ae043d02cb838cc01a6019b05a78029c108601ad001c820ac12ae01c3005d83aa412960c75015f400e6014e0843044f8225c1136015d0452829ec10e2076703e381c0c159e0a2300fa831a4131e0537021b4004e000608a3044f8001c11360151044b805740e620e2d03ce80a9c10b6023d04508229414f602ab043881d9c0f8e070305678283c10de07c503b281c040072084300f68066c042200c9020f838cc031e089d008a805a402f60179013e8226400d6000b0129809140496024f04c78204411e6094900568004c105601c3068a807f403ae01d3010f831d400aa0057017b800a4124a01a705564004e1446026104ed807d406660a0106c38249c14720b328005c226401920731050781d9c0e06086f03e281d940e02087103e38097c121a09f704d28263c11ea03d9014f835cc1cee042101678252c1022051d00568016400aa092b04918002c15f60af50009830ca00d7079d044e809f41146089f00a881cc4054e085b011e80aac10e2076703e381c0c159e08a1050780a3c06b6035f041581fd40386006b01018151403ba02cb0237407b6113e0897044d805740e6202a7042d8228c047a02ab043881d9c0f8e070305678283c169e00b300568204403160899008a8165c1c6600d300ce806b403da025301218263c03ea082b06bb8255c1afa00bb04ec8089e129607f480fac09841d7d01ed844b804540e6207670381821c40f8e025f04f4827dc134a0d7b04c7406b610b6035b01af820ac175a07f480c5c283c0a36024b05b4801fe13d202f4801cc228c113e089b00a88225c02ba073101538216c047a076503b381c0c0e020c0d060982f64114208a5053d80aac053a0a0f03e2821c40f8e00a700ed83b2c169e0c7500cd808c4042200c902a2804f4083e0e3300c78080c113a011500bd805e4038608990615820ac16ea051d05ed8288c04520be106cd81774095e0a2f001c82c1c131e006381228018607b20424801cc1cc4054e085b040882524050e02d48003c000c0e620e2d03ce80a9c10b6089f0451808f4114208a5053d80aac053a0a0f03b381c0c10e207c700038229c0c0e0c63055980cfc128609e7050f815340ac2055b04dc835d40a860547012b810f4085a0c75044c800e41086006100cd808441c6a0205044e81614006d0061842d82d3c0176039304a48007a007308a7042d8227c1146023d001a82d3c03360211071a80814113a01e3001bc12fc0c05003580548028c003f02f504084001e000e00030398838b40f3a02a7042d8227c1146023d015580a7410e2076703e381c0c159e08a105078225c114a003702af815340ac2055b04158255c003e0257021e810b41132003502158227403e2026301358263c007201ed05a7400e610e207c70056810dc15ca0810801ac227c02e6082b042d8228c047a076503b381c0c0e020c0d060982284114a0a7b03ce81f1410e207c704218029c169e019b01088107c031a018b05488227402b601630245831d4183a0c2505ed82f8405a6085b04218029c169e00cb0066808c403b6082b04ab822940f3a07670381821bc0f8a07650380821c40f8e0d6703b48089c102201b900d68366c1ad20035014a8098c04d6098f003880b04123a07f4801ac09ec0502098f003f801f411e600630030800e41876021a800fc000c0e620e2d03ce80a9c10b608a5001b8157c1056095702b08001c113e08a3011e8228414f602ab014e821c40ece07c7038182b3c141e0897000f807d41132011502158227403e2026301358263c006a01ed8065801c4124201ec80fac216c10560957044f8228c047a087103b381f1c0e62079d038182b3c11420a0f00a98098c04d6098f0122800d404be00cb04fb801c403db091d06b94007e114a055f04158158410b6089f0451808f411420a7b043881f1c108600a700ed82d3c04220205063a81514027a001f044c814440a120d34801bc001c00060731071681e74054e085b044f8228c047a076503b381c0c0e020c0d060982284114a0a7b015580a7410e207c705678283c112e033f00198095c087a042d044c805cc073a042b044e807c404c6026701358263c10560957021f80bdc1296091d005d807a4033602310065812ac02b6016300c5801c4183a01ed00fa836241b3a0037040880b1415a5043f844f81cc4085a089900b9810f40e060767045280cfc10b6023d053d8283c10e207c7029d814cc18ea043705a78066c031a018b02558176c16ba0037050f813bc09c604398673826e2086f00b30056839c41021042b842d8227c1146023d03b281d9c0e06070106068304c112e0f2f020f831d40336019d017b82d3c0853094b0213c02ec127e093d04ac80fc616aa0d89060e40e76113e0173042d808f40eca0767038181c04181a0c13045281f140f8e084300538076c0ed20b4f06ce806e403360231040880634044e04ab00b183074184a0bdb05f08366c0bba09e7050f806a6073a02f48019c22840e060767045281cc40f3a029d019f80a9c10b6089f0451808f40eca070106068304c14f602ab043881f1c159e0a0f01f8820ac12ae0033044c8045402e6001f00d481514037202f704a582474017601e900cd808c40196015b00b18107c03160c1d044e8362403e2022301358359205ef07670381821c40f8e02bf85af81fd20353089f00b98045410b6082b04ab81c0c0ece08a5019f8228c047a07650380830341826087103e381cc40f3a0acf0507831d41e5e089d013e807c404c6026b04c7800d40336018d00c5812ac02b60163060e83624006e02c500d4820441ba60d6700ee806ce069a034f00d7c28440735) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x304518227c000e089b00a881cc41c5a079d01538216c047a076503b381c0c0e020c0d060982284114a0a7b015580a7410e207c705678283c112e001300e2800e41086000b021e810b41c660ea9044c8066c033a0c7505a7806b4085202f68005c1cc40f3a02ab01538216c1146089f011e8226c02a2003904218225c02ba087103b381f1c0e06) (ReplayFast.packedGroup 1 0x2d30a0f062e82d74144604af0515820ac038600290054c2d3c00d7019b0108838cc03fa043d063a804f2005308a700548028c0bfa0013828b820420017))))
def a12 : List (Nat × Nat) := [(3,0x3e01c00d506602700f807002400e0030010), (5,0x3e01c00cc04e01fc0f807002400e0030010), (9,0x1fe0f1077832009002e), (15,0x77032017c0b0055023809002e), (20,0x2000fa078837819007e024010407e037), (25,0xf807a03801aa0d006402e014209c03f81f00e004d02400e0030010), (26,0xee06402c015408e024010407e037), (27,0x8003fc1f40f6077036c1ae07e), (28,0x3e018008003f81e40e805802080e006e020), (48,0x6f035c1a00cf065023810e04e), (49,0x6f035c1a00cf065024410e04e), (53,0xa083fc1f00f107603801900b004882000f207403801840b00550268120070020), (63,0x3b817c0b0057823811a02e), (84,0x1fe0f807883b01c00c806002c012208003c81d00e006102c015409a04802080f8070020), (180,0x10007f83f41f40f807a03c41d80e006a03301900c004f027012409104502000fc07c03c81c00c205c02c015409a04802080e006e020), (197,0xf1068033c17c0af048822005c010), (212,0x7f03b81800ba05b02c015e0aa04f023807c02e), (214,0x2800c806002e416e0990400120070020), (215,0x3f81800bf05982b813c03e), (217,0x3f81ec0c005c02dc15c0a604f025807c036), (250,0x1880b504c8244110085), (275,0xc80540120082031), (379,0x7403201700b70580220090028), (462,0xfe07a03b01c00d5064030016c0b004f027011c07f03e01e40a004f0268120070020), (504,0x57d0a6033019009e04e01fc0d8061028013c09a04802080fc03800c), (531,0x2be85302800cc064030013c09c04001fc0c2050027813409004101f80e0060020), (540,0x3f41f60e607203081740a204f027012408a)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xddf015482b6c091a0cc3065082cf4134a09fb04ff8283c1d0e02db038a81e0c0fca088f03f3821ac18ee0b01031180e8c19b20cdb01d2823d41a9e024704618150c06da0821027d8214c03720805005c80f66128e002701cec015405eb005f066240b6e0006043306ef80aa415b6048d066183284167a09a504fd827fc141e0e87030b836c40a8604e102768001c19b203a505a0827240bee006b00ad8073c1602098f04ce8266407ea029701df809b40dce02d5837280b3e0aca0a4502964073e149207e305548159202cb048d066183284133a099901fa80a5c077e01638371809b202b7061705c28176c19f60a150551401ae0c2e048d02198128c19c60031820e81372000f0cc3042e83af4133a0ce106818218200070e2d0001822840f8e0871038181d9c0f3a073104528225c113e0a0f056780a74054e0a7b042d8001c0c22003101ba838ac1056055705118176c0bc201650518831a413720a19058e400c6000608a104528001c0c220731071681e74054e085b053d80aac053a087103b381f1c0e060acf05078227c112e003100ad8226c02ba006b045382acc059e019b006380b4c11320f4d044e815bc02c6054b02a9835d40c0604bf00e7826e202c7079d044e81214114a061100b1816da05a70a0f021683a5a059f08a70450822940c22085b053d821c40f8e02cf02ab8152c0aa6082b06ba8151c09ea04df02c881fd415de060104a582a6c072a00af040840b3e113e0897044d80574114a0611042d829ec18d20b5d04a1827d4095e0a2b0165836ac129607f5027a836f2059708a700148210c0726027b82b8817fa00d70003044f8225c0e620e2d03ce80a74055602a70003800c402b6089b00ae82284114a0611042d829ec10e2076703e381c0c159e0a0f011d801ac033600c700f98063400420543027a8137c0fea094b00b18155c15de082b02848255c04af08990113c045403d10163844f8225c1136015d04528184414f607670381831a414460a1f00b1826e2031b089f021e810b402f3006900c64058e1056079d044e81214114a0611043881d9c0f8e0731038182b3c10de07c503b281c0409ea04df027b813ac0fea0ce704a58247416ba0cc70020828b4145608f3047d8263c04da027b014a8166408e5006b842d8227c04760897044d80574114208a50308829ec10e207c705a7801ac015a0c6904088155c0a960553041582b9412ae0547005d813d4044d015b8450822940c22085b03b281d9c0e06070106068304c14f6087103e381cc40f3a0acf05078227c0aaa01790453808ec04ae019b011880b2c087a042d044c805cc031a04ab00ad8058c16ba05db060e8287c1b1209b902e38089403720547026f813ac19cd02cb80cd8227c1142070303b38229402f208a7011d815540f3a04890308829ec0e620a0f043881f1c00420543027a8137c09ee04eb015f82264022a017300c6812ac16ba02c582ed80b0619ce0e4c815fc1fd41296079d043881f1c0a36051d028482044149600ad01338009c1b7e08428133c20440fea00c90063821c40ece07c7039881e740e060acf043781f140eca0701002a8331411fe0a92812bc1c0c0ece08a500bc8229c0aaa048903088216c14f6087103e382d3c00d600a702ed831ac1086049f01b0826e40b5e022182df8171403db04df02758292a00630003045082294000e06110398838b40f3a02a7042d829ec0556029d043881d9c0f8e070305678283c113e0897011e800c4114e0179044d8087c1c66019b00f68152c0aa605a10161407b6113e0897038181d9c114a08a700bc8226c02ba0ab303088317416ba094304fa812bc145601ec810fc228403ef0a0f021e804541d2e089880f6c216c169e00bb00148252c108607f501b08067609ea02da80bcc1554067d0031800182284114a0007030881cc41c5a079d01538216c14f60a0f044f8225c10e207c700188155c0aaa054b02a9816841056089b00108151c12ae015d00a8810f4085a0ae5044c8372410210031800181cc41c5a079d01538216c113e023d045082294000e0611053d80aac10e2076703e381c0c159e0a0f044b821bc0f8a07650380800c41136015d06348250c13f60a2304158070c00d6019b0719810f4022a0021044c813d409ee0b6903fa83cfc0dc1006b84fa8250c10b60b4f005d8029c015a094b0421820441a7e07f48018c000c0e620e2d03ce80a9c10b6089f011e82284114a0007030881d940ece070303808303418260a7b015580a7410e207c705678283c112e0489019f800c400420257021e810b41132039d01b080bdc0b72094b02ba82274083e019b00ce8109c169d003183ce8122410b6089f011e822940c220a7b043881d9c0f8e0731038182b3c10de07c503b281c0409ea04df027b813ac0b5a07f504a5801ac0176019b00638107c113a0031013e807c41616026304158263c123a06e10022807dc059e00fb014f801a602e608988018c227c10b6023d03fa8252c0176019b020f82274018e087103b381f1c0e62079d038182b3c10de07c503b281c04108600690415824740dc20cc70022807dc11e60031007d8263c02e6027b0054c0a7c1131006b845281d9c0e06087103e38250c12ae0c6b04158339416390007800181cc41c5a079d01538216c114a08a104518001c0017008f07134001e00060731071681e74054e085b044f8228c047a08a10452829ec0556029d05078225c0ece070300038226c02ba015100058229c0c0e0ab300548210c00d60c5d06af8177c038a09b90515805a4087a0e3300cd80854169e020301c9816140bfd016984518228414f6089f074b804f411320c75008a83aa200d708a3044f8054410b6023d0450829ec141e09430511820ac0386017904088252400d600ba8054c229c1146089f044d8054410b6023d04508229414f60a0f044b805a4038a017904088028c01510179845182284141e089f074782dc4087a0c750754405a6114a076703818229c156608a103038228c113e089b00a88225c02ba085b011e829ec02d1) (ReplayFast.packedGroup 3 0x215c33cc16b10429811c8109e014e042580ed82b0a0843061706ef810cc091a0cc30251813640bb60c7102af8158411f206f703a481f0c0fc60a9903dc82f14047a094b04ab8247404d606e106878061e030e00ba816dc006c1c4500078001810cc1bbe02a9056d8123419420b3d04d2827ec141e0e87016d8001c10d60c7704778188c19b603a505a08090406fe04ed05bd8137409b60b2500b24001e05b6000302198377c05520adb02468330c19420b3d04d2827ec13fe0a0f07438185c1b620543027c8138409da04fb000380e8c19b203a505a080d741392015b020e8073c1602098f063c8091c133a0999063d8340c1919041d82468328418c6006a816dc000c0866))
def a13 : List (Nat × Nat) := [(1,0x70033013807c0380120030010), (3,0x1f00f1066032413809904881f00e004802000e0030010), (5,0x1fa0f1066032013209103c8120082039), (24,0x10007783841b80d8068033c14008f), (52,0x19c0c803f81840be048), (53,0x3f81fa0f107783b01d20e106a83241780ae050026411e08804201f0090018), (84,0xd7064029812c091044021c09c048), (173,0x3f41e80f107603a41c20c906102fc17809e04e024811407c), (177,0x1c20d406282d013809504902100c2045), (178,0xe407083501a00cc06482d014009c04c823c1100870420184090018), (180,0x3fc1fa0f807003401900b004001d00e00550268120070020), (188,0x5801c00ce06402000fe06102e0140090020), (195,0x2800e106002000c205902080f0070030), (198,0x5801e20e0068832012208003f8170090020), (206,0x7c83c41700b00548290110028), (231,0x3f41f00f507203501680a3), (246,0x3e41e40f107503a41840a2), (251,0x1fe0fd0788320122070030814409a048), (271,0xff07e8320122070030814409a048), (272,0x7e83ec1f20f107483081760a2), (275,0x7003000fe06102e013c09a04101e00e0060020), (299,0x1c00ce06403000fe06102e013409004101e00e0060020), (307,0x14106402b815006e034012007c0380180098030010), (317,0x8003fc1f40f906f02f816e07e), (351,0xa084001f20f407883bc1cc0e406c033c1900a803f81e00d004802080e0030010), (352,0x3f41f60e6072030817a0a204f027012408a), (354,0x4001fa0fb07a03b01cc0e406e030814409e04e024811407c), (357,0x2000fa07c83c41bc0c803f012008203f), (359,0x7f03e01ea0ef07303901a80ce05a02b80e806e), (361,0x1fe0fd078833c122070), (362,0x3f81f00f507783981c80d406703141680ae04a81d008a015), (365,0x3e41e20d006482c014007c0380120030010), (378,0x9782a0110068024010807003001480980440180090040014006), (462,0x5702a011006e034012008403e01c00c005e02901300880300120080038014006), (492,0x2b815008803701a009004201f00e006e02f01480880300120080038014006), (526,0xfd07883bc1d80e907083541920bc057028013c09c04c823c11408804201f0090018), (528,0x3f41f00f107783b01cc0e407083541920c005e02c01500a004c81f00d004802080e0030010), (530,0x7f03e010007f03c81b80d005e02c00f8070037), (531,0x7f03e010007f03c81b80d005e02c0104070037), (532,0x3f81f007f03c81b80d005e02c0104070037), (533,0x3f81f00e606c02f816a0a3050026412a08803f81e406c018)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xee10747835d40e4e072504ab8070c0dc20a9b0051802bc08ea07288000c377c09f204ed027d813cc0e7e006b039b81c74055a072b03918252c05620741037681cb40e3e0719011c8000412860a23005d837740e4e013703704000609e6073f038e80ab40e56023906ef813e409da04fb003581cdc0e46094b027080ac40e820a7b030b81bb40dde072d038f81c6c0e32072f0390810cc18e20b8502538071404de098f0479800040a9e045b03934000609e6073f0395808e409f2072304a5813ec09da06ed039681c7c0e32072f03908377c19ee0ae504b4814240a1a0725039a802b4169e0cfd006380324040a0cc900eb8074c1252091f002b800041559026f839b81cac0e46094b039f81ccc0dda072d038f81c640e5e071d06ef823d41e42073900a6807f4041602110109802ec18e60253849b8010200d7071d015681cac0e46094b015881d0414f60617037681cb40e3e0719039781c8409460c6b05ae8250c1446054d02b081c9c1aea06e1003581d0a000f0003021981a741bbe064b034a81b4c0ca2065b034681b0c141e0e87000381d1c0f1a079b03cf81eb40c2e0a7b036d836c40a8604f90270813b409e604fb03d581aec04a6065f059d82b6c160209fb04f4826940d3207a106388263c178e049d02538128c048202470121826741336099904dc81abc0d4a07a3067d819340cd60791064881a2c0cc60659068182abc0da20b85035f8123c08fe04d5026781a1c038a06ab035481e940d6e06b50362834a41a8e026f015280c8c0f5e0d7501c0c0dfc09090323811c802b403b2017d024482b0a054b065f03678199c0db60679034080e8c074a0c51019280c8c062a037f01c0819c40caa066f036b819f40c6d026f83d18351c0f560d2900e281b140d5606bf03c78251c0d4a06bb03678199c0f5a079b03c681d1c0cf206d3032d81a0c054a06d503d783b841aea067303c9809bc150e091d032a819bc18fa049f833a818e2054b079703d581eb40f36078d011c802b403b2017d0561834541dc207928129c001c0f5a0a7b00018185c1b6204f303d5813ec09da04e1027c810cc141e054303cd81e340e8e0ddf074380acc056e02a503cb833ec061e07a30245808e404a6047d02698177a091707ad053d8185c0a86030f03d181e3c0f2e094b03cc81e2c0f36078d03a281bcc0e8e07af077083a3c1aea079303c88255c038606e100618028c015e0795023ac15e40bfe04d105bd8287c18e1025386ef813e409da04fb027981eac056602b702198283c1d0e079b03c681d1c0f5a02a5067d80c3c0f460797053d8185c0f3e0239023e8177c170a049d04dc8122c04a60449023a8263a0917079b03c68283c1bbe025f0220827a409130d7502fb81216150e0ab0823ec1e3c0f2e094b03cc81e2c0e8a06f304a18288c0176098d03c9411d61bbe04f90276813ec09e607ab018781e8c0f1e079704a581eb414f6079903c581e6c0f1a0745037982e14038a045903c98116e12ae03c8822cc29ec0a9e09db0227c33dc089b0a6f0500411261302099d0681411060f560797011c81e8c0f3e079b03c681d1c1bbe0e87012f827a4134a098f068180f2c07a209a303d081e940372014d00ec805f41b3a0ac306eb81e42061f078f03cb8252c0f5a0a7b030b81e640f16079b03c681d140de604a3063582d7412860a2302a6815840f260d75037081ebc00d70239005d4001e1bbe000302198283c1d0e0b3d024680aa413fe09fb04d28328419860adb016d8001c00d607e7045a831dc16020db901238090c133a09990461813e409c204ed027d80fd416b2044101878188c1a9e054306488337419be0cd68220c22d419860d03046740c3e05520adb050783a1c167a09a5063b8266416b2029301bc81f940fce024103c1832840e2a0c0d06098056c17b60be1041d8255c052e0243041082c041186099d0123823d411d6090d04ff8113c089a0453013580c3c0a8604d9026e8110411de0d7502f3817b416f6044584b580c340a9104418475808f419ea05f5046c8374c06230587023840c3e100a083b048e8255c1e7e082105f78223c0fca0783038a818340c4a08ef00568318401820c3500638032c0dc209230662801d4037e01c10013800ac1d260067018880c3c087f0c0905fe83014086f0bf701dfc300c030b0ba705f6823c202b70bd90612830ac121e0c1c8035c000c08660a0f015480b6c000e0ddf056d8123419860ca1059e8269413f609ff07438185c1b62054302768061419b2006b01148056c086e02d504c7831fc039e07b501698107416b102d5866183284133a099901fa82d64052e03bf036f809b202b70ddf02198283c1d0e048d015482cf4134a0cc3056d827fc13f6006b0114813b409c2015b016a8262c0fa607cb00e781ed41a060b59020d8107616920e948035c185c091a04330251801ac083a042d825e81372030b0ddf000182cf413fe061706d8813ec09da04e1027c810cc141e0543015480b6c000e0adb02468330c194209a504fd83a1c084202290216810dc087e098b00e781fac16b202d30747806141d29043f830b810cc091a0cc306508263c18e2099d04cd82664093a03f5075a82d640526029704dc80efc1aea03790136815e4150e06dd021ec0e2c0695043785c2831740fd60cfa8216c377c00060433050783a1c091a02a9059e8269419860adb04ff827ec05b60007030b8150c1b6204f90270813b409f6042101148056c05aa098b03e981f8c0f960a9905548073c1a06094b05ac8106c1d2a00bd074780616169207b4805ec06e40fc6023904c58328c05e2042b00538076c040a023501088088c017a018500c0c060409b502d586ef82b6c19860ca1074382c04131e024304ce8266407ea0b59014b80efc04da06e7037480b5204530ca104e18090416b2029705538263a02b70b8502f58185c0bb60a31027d813840866048d06618328402b60cfb04dc8262c0fa607e303e5817241a060239020d83a540372042b00538076c04520235055f410ae0fc607bd0678810ac154d) (ReplayFast.packedGroup 2 0x94b039f81bbc0e36072f039081c741bbe02390056809bc169e098f00638084411e60cb3010283324029a01db048e81ce40e520727013e801ae06b60af28000c001c0006071d015681cac09f2072304a5813cc0e7e06ef039781c840e3602a103a0833ec09f604ed027080ac414f60617037681cb40e3e071902198377c0a86006b039b800040e86))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xf00618031c019a0116802dc240400f9000f839281ccc127e09370495824f41992005f007e8016400b600f500078100c0e6901d784a583424040901d3839b81cac0e46) (ReplayFast.packedGroup 0 0xf81c5833dc0aca072904b481414004e01e302c483c84131e08f30130835f40772))))
def a14 : List (Nat × Nat) := [(0,0xf107483301920b005082700f807002400e0030010), (3,0x3c41980c904e02440f807002400e0030010), (7,0x3fc1f40f807b83d41e40f107703b01d20e607203501a00cc06483081800bf05d82b81540a80520288132092048023011408803c81d00d005c02a813409004202080f807003001780a404402000c004802000a), (45,0x13605b01d807c03801b8098012007), (53,0x6c02dc16a09904b022010a018), (94,0x4001fc0f807783981c20d806a034019c0c2060028c14009c04c823c11008403f81d00d004f02080e0060018), (173,0xba057d0510278138022), (192,0x10007083601a00a003f81800be04f), (194,0xdd8689), (233,0x7c03601a80d006603241800bc05402400fe07403401700900380178080030010), (235,0xf806002a010007903b01d00d004101f00e0052026), (276,0xd806a030814009f04e026412208f0450220108018), (297,0x9402a00d003d01c00c0052008), (311,0x1f00d406803301920c0054024010e08003a01a00b804801c0080030010), (362,0xe406c03501a00cc064830414009c04c823c1100870420120082018), (391,0x1f40f107783901c20d506002a013008803e01e40d004801c0080030010), (392,0x6c035c1a40c605b82580ee056), (401,0xfa07c03d41e20ef07203081780bb05502880fe07903701a00b0057027810407002f), (448,0x7f83e81ea0f306082f01760aa), (479,0x38b1a241c8064), (526,0xce06102b812e08f045021810802f), (533,0x1fc0f807303601a80be051828013809904401fc06c018), (534,0x8003fc1c20dc06c034014009f), (539,0xe2c65f07203080c8042), (542,0x7f83d81760b7059029812c036), (543,0x3b518d41e40e60720308174072033019008403a), (544,0x7f03e01de0d806a03401980c906002c013009104701fc0d004801c0080030010), (546,0x3e81ec0f407983481760b7), (548,0x6c03501a00cc064830811e088043815409a048), (550,0x3bc1d80eb05e02c014808c), (551,0x7903c41de0ec07483241840bc058029014408c), (556,0xfd07a83c41de0e906483081780b50580288118085), (557,0xc005a02a011008003c81d00d0048021010407003501800a404402000c004802000a), (574,0x3f41800bd054026011008003c81a00aa04801c0080030010), (578,0x3e81ea0f305f02f01760aa), (581,0x7d03c41cc0e407083401800b0054028413809804502200fc07c03c81c00d004801c0080030010), (591,0x8003fc1fc0fd07e03ec1f40f807b83d01e00ef07703b01d60ea07483a01ce0e607283901c60e207003701b40d906b83501a60d0066032c1940c80638310036)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x737039f8377c0e3a048d003e81c9c038604f903918247411e604fb02198007407620183014980a5c06ba001903948076c0402020b010783324045f093100384060e0866071d024681cfc0762072706ef8271c138a04db01d2808ec10e9001d83a0829ec1442072102708185c0e5e04ed06388128c0e6e073f06ef81c74091a007d03938070c09f20723048e823cc093a04fb037781c6c08660cfb04dc82e140aca0a45000e8264c13220a0104ef8284c0e4a0b4d01d28251c06ba023906648034c0e51001d83918377c0e3a007d039382474130208f3039f833c4052e072906c980074074a094b011c8332401a7020b05484007606fe0a1301be832d40e4a0cbf000e401f606ca0ac68007c0004000e0741053d8000c0c2e071d024681ccc0e5e072102198377c0d2a06c301398060c07da03ef02a082e8c14c6094104f1828141412000f007a80edc132a007d03a1837141dc20d7505c28152c1789007d839281cac0e3a0ddf0246810cc07da0995067881ca40146067d03918009c052e0291032a80edc13020d1b0333819ac07de0a6303418197c0e820617033c8196c037606bf003e8045c12ae00d304e3809dc04ea04db039c836ac03ca0d8c8069c0da40ce6072906a281d0414f607210246810cc07de0a63030b81cbc18e204a70357819dc093a03ed000781cdc01a60685035281af40db606ad037781c6c0d3a064b0369819440d1a09b906c980c9419960465023380a0408d6046301e981b44170a0699039a81ad40d960657035381a840d1201c902a58168c178e06310362835d40d9a06d70322401f60e4a01bb039181c7419e20729001381cac01460741053d81c840c2e072f063881274052e0291037781c6c0e7e0bc5011c8076c1dc202a104e3809dc04ea04db003e81ce4045e016d065d40a8613720399019282ac4062a0b8480c1c1d040c2e071d024681bbc0e36072f0390810cc1bbe04f90279813ec0542094304f3827d413f60a23050f82f1400f2098f007a8060c09460403021681d0a00f30727039581c8c1296073f038e8377c11e6004f039b8070c00f10183827981cfc0e560239027c81c74091a0ddf03a080a8414460bc5050f8279c12860535027d8185c0dde071b039781c840866098f007a8128c09b204dd00c182dec080609cb025d812dc139a0735039c806e403b20cf500a782b0c0e4a090b017d4100e0e3606ef03a08185c0866071d02468128c09ba0b7b026c813cc0e7e0535027d813840e5e072106ef833ec13720b5d0258834d408a60dd502868376407e902a18395813e40e46094b029a813ec09e604ed027081d0414f60617038e812340e5e072102198377c08420c71039b803d411e602a103a1837141dc20d7505c28154400f102a1847981cac09f2072304a5813cc0e7e04fb03a0829ec0c2e071d024681bbc0e36072f0390810cc1bbe02390150833ec0ba603b106598082c19fa0cc90053824dc123a0729065883772054308f3039581c8c1296073f038e812340e820ddf05c280a84038a00a7003c81ca4077302610678409ce000e072b000081d0414f60003030b81c74091a072f0390810cc1bbe054305d282bf4128209ef04f8827b4140a04e10276813cc09f60725039f809cc0e860cf906e281cdc01ea0b8504798071400f20b590130833c40e5200a301dc812f4138a05fc803cc1c8c0e3a072706568247400f20cc881dcc26040e86073f039181cac0e3a0b590130833c40e520d930013812d409b60603011e8160c03ad0273827981cfc09f6072b03a0829ec0c2e071d024681bbc0e36072f0390810cc1bbe00ad011c80a8419f6027304798013c19fa0737065980ec602a2014d026d80ac6096e07388139c1c8c0e56071d024681d040dda06ef039681c7c0e360719039781c841bbe098f007a809cc09460b5902ed81c9c0ac209570370803020543073f0395808e40e3a048d03a08377c170a0c6b039b8071401ea08f3067e8081403b607290678809840e4e0cad04ab8347a01eb0737039981bbc0e36072f039081c741bbe098f068182684019b0b5906ad80a5a00030003000381d040c2e06db038e812340d5a0a7b039981bbc0e36072f0390810cc0d3a067906ef8192c0d2a06d303288196c0d1a06c3015880ab40542065d0341800040d7a03ed01f78150417460afd05318250413c609ed0502828240cd60725033381c8c1a36000f035281cdc01a60685006681b540e860ab3028a8141c0a320c5d03688177c0d320735057781afc01ea0d4902878127409a204a7026b82f1c0c6206cf039f835d4130209950339826e40d6a06af035b8071415060a8705428074c0caa06c50365817fc0cde06a101e980e3c07160689033e819dc06f20641014a8078e050206568066c1c840e5e0741030b829ec08660ddf038e8123407da03ef05318003c0e6e0725039581ccc0dde071b0056806ec01ea0c710557812741302099504dc80c94170a00cd008b82ca40a96055905778255c123a0a9b06ba81424019601d3003982ef40e5203990032c0194156100cd839081cbc0e82071d02468377c086603ef053180c940e4a072b005681cfc04720b4f00668084403c503258535833a203c7072b039f808e40e4a01bb039081cbc0e820617053d810cc1bbe071d024680fb407de0a63000781cdc170a01c500f181594148a0a870558817dc0a5a0ccb039c80a96029a0ab480f1c1c940e5600ad053181d040e5e0721038e8153c0a1e0a4b02848074c03c602a5055880c240602072900138020603b600808152c2844171e039880f1c0c94063e02950558809f4073101d3839a81cbc195d01178393803f606d20b22807ac294c076e0c5d04c780f2c18a9000f825180ec418e1000180038000c0e3a02ad039580a8405620741053d8185c091a0733037681bbc0e5a071f038d81c640e5e072102198377c09f204e10276813cc09f60cfb039181cfc1296000104f7827c413c609ed0502814d40bbe0b85063581c94093a04d1025381cdc137201c500e981d0c0c0605fd054180e3c001d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x6ef03a0812340c2e0a7b00008003c1c220a2105b38150c05b604f90270813b409f60723063881274094600f50479801f40e4e091d000c81d0c1d1e051906e2835341aea072505c281ca4128e0027054182a1c1992005f002c826e4070e0b8c802cc0dfc074a0ab1005180076124e0058800cc1d0414f60a210390813840c2e072f0276831c40946) (ReplayFast.packedGroup 1 0xf84448221c19d60b8504b3828fc148204e7054e8302c10020c0700138300c00ce0bed050c823c418a5000785d382fda00030ddf0001810cc000e071d039081cbc0e36))))
def a15 : List (Nat × Nat) := [(0,0x1e20cc06482700f807002400e0030010), (3,0x358197c184042), (7,0x31a83f41e80f007603a41c80e106a83401920bc0500270132091047822010e07c03901c00d406402400e806602f0138088030012), (14,0x9702b815606e01f00c005e026), (50,0x7d02f81780bb05500dc06a033), (60,0x7c03601920c005a02a01480a0048023010a06802400e0030010), (62,0x6c030416a0a004c822010a018), (64,0x13605b01fc0f203e01c00dc064026), (102,0x3601a80a004e026412c0900440210030010), (105,0x12907c02000fe07903a01a006e035), (122,0x6c03501a00cc06482801380900420120030010), (126,0x1fa0f905a826410a034), (139,0x3f41f20990480214068010), (233,0x3981ac0ce063824010c010), (241,0xcb835c132097), (279,0x9a02d00e803801a80c4048014), (338,0x17807c02000fe07903a015c0aa038), (344,0x1c20df04f82400ac010), (402,0x7e83ec1de0e607203081760a2), (476,0x6c02dc16a0a004c822010a018), (513,0xf107783a41c20d506483001740aa0500278138095048021c0f804801e00e0030010)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1b7002a8015c1236090501be81ddc110607ff04c6820d206fb0ddf017d83cfc0176031300cd805cc02a20dd3067a803ec03ba0f3d0207828cc1e49035d838381dac0f9a087703fc82634105d031384078205c0ea207b3037c81fb4131a0808817dc21a40fe606ff03ae81efc10ae0865040682184104e094700a883d2a0543061b030380ea4075e0cfb027d813b409f2098f047a829f41bbe02a1001583cfc016e08c1040f8200c11da083900db802b4123a0b4f015e80324025f0a0104938015a016f0f3f06ef802dc11a20807047181fa411260787038b8208c107a015107a8402de1e7e0ddf01c38019c015a0b4f006480df4036e038f002b81c340eee07d9044181ffc106a092b04c64019e10360809040a8255c071e00ba8015c21a40fe606ff03ae81efc10ae0865042f8203410c2086d04138251c02e6015100db8070c1b06091d00018344403fa093f04958256c12aa02bd000b808540416020d01078084c186e0a0100978063c198a0057055b825fc02b2002b005b82a94187e096905998019a05430531030d8181c07520cfb027d813e411ea0a7d06ef80a841e7e0205046f8222c0e26077f03f082304103e08030476805cc036e00ad06ce82d3c018e00c9066280c4c00ae0027014a8249c124a0851050080c9c063205dd01a78101c0afa053e8102c377c0542035d01028234411c608c501c782d3c014600af042a80d6c06aa02fb014a40e3e02a2019b010880db403fa010f00e280624095a05dc8102c377c06ba02a1079f823d4015a0b4f00638084401920313014a80df4036e0055002b8249c14020327018c81774094209b9055880e64070e038f03ff8009c069e01dd055f404de026e020481c7c05cc06d90387878a8232206fb0211045e822e402a20ced01b6807fc1176017b80bd80c8603ba0f248189c0d6c0732036f00db8015c124e0a01019080c4c0bba0ab1058640dbe0e0e076b03e6821dc0ff205a5042340d760542081b04118205c102a017300a883b2c1016035b014a80db4169e00b301ae40db602a2019b01088063c03fa04ad01b2c07140bb902a184348219410be080d0430821b402e6015100db8000c107e035b014a80a840172035d81aa80bee0602031b04dc80b66094205dc8150c2b0c03ba0e068001c02d408490001832881a5400060001045081f1c10e2070303b381e740e6208a5044b810ec141e0acf059e80aa40c2e0a7b0580815040a8609fb04f48269415b60699044c82964131e0bc7012082674048e099b04cc8090c0d16064d0331819ac10220c91017d80c54092208a30150813bc07860687071482284114a0a7b03e3821c40876061705078150c0a820a59027781c0c0ece0c71024e826e4064a0b8503ce82b3c05520315026a81adc099e04910451831d40902089d03548124c05b2036d01d182d340646037f045340b660cf2089b0451807140d8a07c704388229411420a7b05078150c0a820a59027780c940da206b5063a81aec1a520d47035581b3c0d4a06bf032c81d9c0e06098f036d8197c0f3a0acf032581a740da6065b034681b0c0d06085b019181b54114e0ed906ba819cc055a0a8305438195405320d85033780d7c05b2038f033b819940cfa0642818ac1e7416b202ad014b40bee14f6061702518318c05b70c55063840ab61056076705508226a054308a3063a8226419220a59045281d9c0e0607f506cb8140c05270c5d062a4000600060ddf000080a040e7a071d03a0812340c2e0291039580ab41c22036f059c40a460546073f01ba8009205030ddf021a809ac0fbe071103be822240f5208e7024680aa415b60277070e80974134a098f04cc82d64052e0e09013a409de1c4a0e14813ac219c0f520b5901498387c1bed026b821a8377c141e026b067f8006405b6027303d681eac0c2e0db1027c81e3c0136009501d181e5a04e70ddf059d82694086a0019056d8283c1d0e048d06508330c04ea062301b780a4c0746099901398263a04eb0ca104d28283c1c160b5904cc8263c1d7a027383f1802541531026b815480acc0f5a0797030b829ec1b62000f827c813cc0f1e009503d5400061bbe0003000081f7c0e22077d044481ea40e7a08e7024680aa4086a0cff056d80064001e0a0b030e80974134a098f050682674133203f50124c33bc052d000f8001800040e7a043506ef81ea405520adb0246822240efa071103ef8003c131e09a5012e8280c103a0d1700e08092404c303ed01f7826541a190249839e81ea405520ddf021a8269404ba0a0704008280c103a094104798219c00320adb067f8123411ce088903be81dec110e07dd038781c440fbe005903098140409ca0183041b8255c123a0cc700638136c1b560de10056802bc049208e905748080615de00ee80e0c1df40e2207df04448263c0f52048d04e580944083204b301fa8265419e20d07014b4060e06d20ac6802cc1cf4086a0ddf03d480aa415b609a5012e8280c103a0d1704f68013c11960a0704008250411e60867024681dec110e07dd03878239419060183002c80704106e0bc500edc24741b4e0d3a80e0c23a40f5202a9024681df40e2201f505ac8293c1a8609c306a8812e4156601bf852c8365200b308e504008207411e6086703d481dec110e07dd0387808e400b10183847282004103a08f3043381cf40f5202a903bd8221c0fba070f030f8182411d20059805680164109e0cf101308373c00bf0957041b40166015a01db001383c14026e01d68007c000410ce0ddf039e8000c0f5202a9021a8006415b60cff02468239c0ef6088703ee81c3c11ea0db9050682674048e099901228090c094603f505ac80a5c117e081d0527820dc08a6026b04a48255c0bb60ceb06968184c0c3e04e70274823a411ca080100db802b4123a00c1006380324019606e106628015c00ea01bf00e0824941246000e800cc27bc13f6025c8007c1f740fbe077b03be81c440e1e0c0d06098090402b60bdb05f081ea4091a043504ce80fd405520999014b8114c149e0243040e8003c11cd) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x45b03fd4019e00ce08168087c1fcc0dfe075d03df8215c10ca085f040682184104e094700a882474190202bd05008284c016e023702ff805dc09960d33063e80d2c107d00b780c78043c0311002b847a8377c1daa00b700154081614fa0ee1076a80812038f0ddf01fa80ea419860cfb027d813e4131e08f5053e8181c0c3602a104a18288c143e05d904dc8245405f60f3f005d8031c046200c900658015411be088b038981dfc0fc208c1040f8200c119a08ed041c805cc1ba60cc500db802b4123a022504b88015c198e097904928248c002e021b00388071c1899005586ef80bec1e7e00bb002a82344100e07e9044981e1c0e2e098d041e401561bbe02fb079f802ec062600c901c3802b406ba) (ReplayFast.packedGroup 0 0x6260ed607cd043b81fe4105e01510791405de10f6076f038481f441062))))
def a16 : List (Nat × Nat) := [(0,0x33013807c0380120030010), (1,0x7f03e010007f03c81b80d005e02c00e006e02f), (7,0x3c41d20c904c0104072018), (12,0x1a00bd0500244110010), (21,0x7f03f41f40f807603901c00d406703341920c606002f01680b005702a014409e04c825811808a04382100f80790340120088038010006002000e), (42,0x3f81f00ec07003701b60d4068033819a0c906303001680ae0540278132096046021c1000790340120078038010006002000e), (44,0x1fa0f807803a41c20c9060027010a07002400e0030010), (47,0xf005a01c008203d), (51,0xfd07d03e01d80e006a033819a0c005e02d015c08003e01e40d004101c00c005c020), (91,0xb0038010006102e016009e020), (135,0x10007f83e81f00f607a83b01c80e006d03601a80d206703181800bc05d82d01640b005702a014c0a204f025811808804201e40e806802e01200800380100060020006), (151,0x9703b01780b0057029011806e01f00c005e00e), (155,0x17807c02000f207603401640aa038), (187,0xd406002d015008804001e40e806802a01200820380180080030010), (189,0x1ae0c904c821c0fe07903b81840be056), (193,0x7c836016a0a004c822010a018), (196,0x7c03381680a804402000f207403401840aa04e0240104070030017806002000a), (223,0x4001fe0fa074839c1bc07e), (224,0x1e00e106f83401920ae050023c110086038012003000e), (227,0x8083f41f00f107483801b00d006703341920c606002c015c0a6051027813809904b024811808a04201f0090038010006002000e), (237,0x3c015009904a822010a07903801a00aa048021010407003501800a40440180090040014004), (256,0x1fe0fd07c83b01d40e606102f014409e04e024811407c), (258,0x7e83e81f00f107783981c80e006c035019c0cd06483181840c005e02d41600ae054029814409e04e026412c092046022810e07c03c81a0090038010006002000e), (292,0x10007e83b01b00d506282f014009904b02200f8018), (304,0x3c01d00d8068032415c0a004c823c11008604281c0090018), (309,0x1e20e106482440f807002400e4030010), (313,0x7c03c41c20c9050026412207002400e4030010), (314,0xf006c030014009604401c0072018), (315,0x1fa0f006482c414008803800e4030010), (320,0x1c20c904e02440f807002400e4030010), (328,0x1fa0f106c03241320900440104072010), (329,0x1fa0f407883bc1ca0ce05e02b813c09c04902280f806e), (342,0x3501900b404e0254108048), (364,0x7e83e81e80ec06d833417807c), (365,0x2000fe07e83bc1d80e606e03381840bc05702880f806e), (381,0x7c03801a80c005a02b815008804001a009004001e00e0030010), (394,0x1b00d406402801380960440210090018), (400,0xde06b832413208703f81e40ee056), (434,0xfd07d03b01b80bc03e01e40ea055), (438,0x14107e83e81f00ec070033417808003e01e40d006102f0154070020), (439,0x2500ce05b02a011006802701200700300178060020006), (451,0x1fc0e006a03381920c606002b813c09904b02000fe07902a0104070020), (455,0x14107e83e81f00ec070033417808003e01e40d006102a813c070020)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xf2f00ae80454191501b981c781774169e04ad005683c1c103100c380008269c1bbe0bab02178283c1d0e025f00e3800ac0006048702418125c051202a70155826f414fa04f90270813b403720ed5030d808f405a60e8f02a181c340eee07d9044181de4110a07ff04648206c11a605d1079f83b841ba20d7504cd820d4074a095700e18247415060a8700878030c18fa02a080dcc0004141e01c7001580fac090e048304d38377c175602ab02178097c137a0e87053e806e40ec60a290442821f41102041101ae83cbc112a02d3055980e9410f201c50112406e600020a0f00e3800ac07ce03eb027c8269c1bbe0bab021783a1c04be000301478121c09060497014680a24054e02ab04de8192c0ca2065b0346806e4040a08f7037881d2c0ec2077103a781d5c0627094b01894081609f209a706ef82eac054e02ab02178283c04be09bd07438263c19f60245012183cfc040a0399038681ddc0fb2088303ff80c4c10690399879f829f41e7a035d078380e64074a01c50112806260312081481d2c181c18ba03a385ae8287c161903998462820f4070f01c30112408161e7e0ddf0464820c41172017700bf8255c18de0607005d82d74033604ad005b406e609da04e105078071c14fa042f04d3806e40ef2077503b880d741e0e020480dcc288c0d16065905078071c0d060a7d02178269c0d86098f07018091c133602450121819340cc6066b00bf806e4117a08e301bec206c11a6035380ec80c1e02fa0d9c80dcc1b640d0e06bb0355819e40cba0a7d034e80d740d5e01b90112823141e0e08ba80dcc1a640dae0cfb03688288c09f20667027081a940d520655036781ae414fa06d300e28070c0d8e05e102ee819c40652032d02988128413ca06c104dc8133406020a11018480c1c0d6a0677033f819b419ee058f0223825a40a0a03fd036581a840d1e063c80bfc0e1c11a1000381478121c0906049701448283c038e02a70155826f414fa042f04d3821641d7a086504308218c1336024501218217c101a016b01a98209c0386017f009e815140742086d00dc83154044a0eff06498000c095a00b9041f8103c06aa034d053682a2c15e1017f84318217c06a6082700e1821940ebe085900e3829f409f204ed067d80fac0fe6091d063e820fc06ba0225076a8186c046e054306ba815e402fe034f01c582a1c137204a105ae40d76095a015d020640d4e10ca016b03af82164038e0a7d05118380c1daa086d0797833b41e0e01d900db808d4095a0ac306cc8103c081a00b9041f80eac07d6035501a683d7406060a61015ec29b4149501c7853e818441621002b86ef80004085e0cc304d382eac054e02ab05078097c137a0e87053e800ac131609d104ea823e4148606f703a481d340f8607e3054c82aec0fb607c1076d8252c12860a23050f802ec0f7209b901088071c09f603ef009e83d74170207eb020d8321c1d2a015100e1806e400720203065181ef403ba02f101a980a1c069501c781088377c198601c707558321a038f04a1053e8377c07520b8105d0813e4146a06e1002ac15840386045e8015c377c0002042f06618269c175602a701558283c04be09bd0743829f40056098904d4826ac135a075f03bc81e04052a023d002a813ec07da03ef009e83d7407560c7f05318106c0eda01b900b98328c0ed20ae5017880bbc0eb6034b01ad825d40af60ad8802ac1e040ef209a706ef810bc141e025f05d580aac054e075f011e801540ee2015104d5826a4052a09ad04c48330c137a0e87053e8071c0eda035d01f680fbc027a0f5d01d5831fc14c601b9015e83cc41d960ca304ba80bc405de0ad9023480d2a06bb077103af81e04047a076103a581bc411ee0ddf027c8138409da074f04a580af40eae031384ab8070c079102bd83af81e04047a098901ad83cc4040b0ef103c44071e0f02077100a881d7c047a0989050783a5c04960c7f065e83cc4169e035b010882af40ead005583c081de4135e09a9053e80ea4170204a9023081174082603f5027d810340dd604150754804540ed9002b86ef80004085e0cc304d382eac054e02ab05078097c137a0e87053e81b4c0d86098f04ce8091c1336099901228090c1c6203f5027c813b409f60cfb01d48071c0a86002b04a18288c143e09b9025082d7400aa088b038981dfc0fc20869040f8200c119a0839079f80724021e0565054d82a0c150e00a300578081200ab04a106ef80fd4075e068501d4819341986065d015e83cfc00aa0ed5011e835d40e1a077703ec8220c0ffe0835040d8154415060a870189401561e7e04a106ef80fd407520cc3053e802ec00aa021106ba8154415060a8500bb807f402a2014d0193c11c411a502bd848a819cc0d4a06d1035d8199c0cd60699033181b3c0cf20683035c829f40c960651032d81a340fe60865042f8203410c20827017d80544192201c5048e83b54046e06bf0362815940daa0a83054382a140cde006700b5831f40d660675041f80d2c069e03930145819f40caa02bd02f981024093502bd835081b2c0d620659034581ab40d3a06930207828cc07f60479034781aa40c91006782388218a005709a702178283c1bbe0e8705d58097c137a02ab01538330c131e099d01238266c133202450121838c4038e03f501d480ebc19f604fb02768138409f20a7d02f08177c095a04a104dc800ac1116071303bf81f8410d2081f0401823341e7e0067041c8255c123a01c9015e8159414020a8305438284c021e0a9b005180816069608508087c2474171100678460832441bbe0bab0153821a411be02ab050783b841daa08ed029683c7c14de0851050080d6c064e02948015c29f40bbe04a104dc812b40bc2098f047a8377c040a002b06ba8154415060a8705428043c1e7e0067011e81c340eee07d9044181ffc106a081b04ab80c4e0dc20a9b005180a86015e034b04264019e1e7e006700bb80624044a070d03bb81f641106083504ab802ec0dc207fe8112c0544043701fd00c7c0854016d0189845e81c1c0311) (ReplayFast.packedGroup 2 0x1b9046d8201c0fd2089303c381c5c10460d47069480e640b9e0a1904dc828dc081e015d07a680454032a019f00d08085402120cc70020807fc028608fb009940e660d8e06d9035d819e40d9e0683032e81ae40da606d101c781774169e04ad02058101c014600af035781a4c0d2202a1833a808160cfe063480dcc06e40b9e0a1904dc828dc081e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xad005980d3410150109835f832240d660a230342819ac0d32064d036b81a940d5206ab032a81a740c960651032d81a34038a01c3033882e6c0652032d033383cfc1242) (ReplayFast.packedGroup 0 0x15d825680574169e040f0763829b40a5a0a6100998208c10aa0143805780d320267))))
def a17 : List (Nat × Nat) := [(1,0x7e83c41c00d906683241440a104e026412208f04502100f807903801a0080038), (21,0x7e83e01e20e006c032413809904882100f807002400e0030010), (42,0xfd06e03601aa0d206201e40ea035), (51,0x7b03601a40c606002580ac040), (97,0x1fa0f107483801920a204e026412208403e01e40e006802400e0030010), (132,0x1f00e3069832c10107f03f41f00ec07003581a80d0067033418a0c005c02d415c09e04e025012408c045022010007c03c81d40dc06803081600aa04f0240110082038010006002000e), (135,0x5041680a804401d00d0055024010807803801a80c005202200c004802000a), (153,0xf605c02b814c09603f810407e036), (161,0xf605c02dc14c09602080fc06c02f), (174,0x2800fe07e83bc1d80d006703341800b8057029812c08c04001b80c205d02a8104070020), (191,0xfe070035019c0c9063030015c09e04c825810007902a0104070020), (196,0x3e01c00ce05a02b815008804001e40e806802a813809004101c00c0030010), (199,0xbc838010006102e016009e020), (227,0x3f41f20f10668324160070), (258,0x8003fc1fc0fd07e03ec1f40f807b83d01e00ef07703b01d60ea07483a01ce0e607283901c60e207003701b60da06b83501a60d0066032c1940c806383100be), (269,0x7c038010007903a01a00c205c02c013c070020), (274,0x7c038010007903a01a00c205c02a813c070020), (336,0x8003fc1fc0fd07e03ec1f40f807b83d01e00ef07703b01d60ea07483a01ce0e607283901c60e207003701b40d706a034c1a00cc06583281900c7062017c036), (350,0x3c81de0e6072032c1840a2), (387,0x3f818008003f81d80ae04f02080e005e020), (393,0x6002d015008804001e40d0055024010808203801a80a404402000c004802000a), (403,0x7b03801b00d206302580c0056), (425,0x3f818008003f81e40ae04f02080e005e020), (430,0xfd076034019a0c404601840ba055), (446,0xfe07003581800ae04001fc0f20600278104070020), (451,0x7c038010007903401840b805502780e006a020), (465,0x4001fa0fa07a033417a09e04e024811407c), (466,0x3fc1fa0fa07a03c419a09e04e024811407c)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7f3048e83c020057000104d38377c175602a704368283c038e0ed5000180eb403ea082704328215c0f7e075d037f823cc0556042f012f829f416d2024d042f805cc05da04f90270813ec005607f301ab80cec036e0947048e80fd410c20cc701b9812a4172e011101e9803a205db054501f980fb40a26048301b9400ae134e0ddf05d580a9c085e0b69042f821b41daa03ad00fa8209c10ca098704c18261405560a0f012f826f41d0e0a7d027c8138409f60cfb01ab80fd40056033b0430812a4172e037300278098c16fa0f0304fa80bb406f10373842f8261c13020ad9043140cee06ba03868176c21841d160c6b04dc814c41d19002b841381fcc123a0ed50432826f405da02e5001580cec05290357843683b5410ca049702418121c10c6086101ae83c1a0677082704c98099404c60a0104308250c02a201c30687400ae10da0ed504328260c051e028b01bc80cd41afa033b04fa82ac4137204a102068104c1e5e0a33051a811cc10c5000380008283c038e09a706ef82eac054e02ab02178097c137a0e870001800ac11be078103f18223410d2098f01238266c13320245012182304103e02310046820e41db208ed00b7805cc1daa023580db802b401720d6e8118c200c06e60207827c82e0a02df081f0434823b4015a0087004b82144036600c380f38161c11ad00bf84608237c11da017301118235a017309490116808c4013b00570024c24ac017d002b800180004141e01c704d38377c175602a702178097c137a0e87053e800ac144a013d02a280e840092008f00448025401320ac5048c8263c1336099901228090c1c62039b05c181fe40fda0483005681fc41922034701e1806ca0093042f05128269c175602a701558283c04be09bd0743829f41d7a086504368266c133202450121838c410be080d01468125c0906048701478324402e6086301e182184016a009100248209c0732009c805ac2e0c0fe5009d84368218c03b2020700dc808d4017200b5006180d5c107d002b85078071c054e02ab04de829f4085e04f90270813b402de002b076a83b6c0c36009d02a1821640fe60ee100f7c0244104d002b827d813e4141e01c7053e810bc03de0089004a8026409320e05054c81fec0ffe074f03f88288c02a2098f067d8380c133a099b04cc809140486080703fc81fb4015a01b700b9800ac037201d900ee81ff40393048300e4407be09f604f905078071c14fa042f04d3821640ebe0ebd03e08219410c207f3067d826741336099901228090c02a2009b00458024410be080d041f8209c1db2086d0015807bc090603eb043180d7403b2037d805b808ce042a020680f7c217c10ca086d00b9820fc052a01ef00ec8218c0447058700e4407be02e601b705118081c03720215005c802dc06aa04ad00f2c0c6c0bb901c9879282c1408e101b985558081a0057017300db8288c02a201ef00e281774095a04a1005b826e40466030101d88088a0007000105078071c134e0ddf05d580a9c0556042f012f826f41d0e0a7d001580a24092e0483024380a3c000608df03c081f8c111a086904668235c131e099b01228090c1182081f00b5806e4027a03a1047683674015a01e500f3806cc10a101b980008071c10d20949044681f840efe071303f181e04111608df053e8377c09f204ed027d80fac19f6080301ae806e41daa061b01d283b640a86083906ba8255c03920a8305438043c153600a301a7821420373086904a4822340fc60781046f802dc03360b4f005d802b41286095704768380c1071000380008283c038e002b02438120c092e09a706ef82eac054e02ab021783a1c14fa000304c582a64157607c1076d81f5c0fa6094b04a18288c017607b901088070c03fa0203027d807640267013d063f4000e000209a706ef82eac141e01c7001580a3c090e0483024b80a34051202a70155810bc04be09bd0743829f4000604fb0512804f40a8a03a101db805f40266098f064e831fc0ef20753065e8076402da01bb07a9404ce085e04fb05128269c1312099d01238266c048a03f300bf80eac07ce01eb0196804cc19220c8900dc81da4038600b300568367403ba01d900d98212a03d7037d045e404ce03d6013281f3c236c10460c7904a480e6c07fa085501e180d34069e00af00d740f0e14c201e10296829140b19039b85c18201a02670039019683244191200b306ce802b403ba01d907038212a01670819040580764040602350111802cc078601328196c22ec03b202f080f5c288c14fa01c500e1807ac1736032d079f80f9c10460c79040380ff410aa030104dc812840bba0ce5053080d34015e039a81fec3b1c004e03fb86f882d3a07cf0a23053e80bc419220c8903b483674101608190180826e4094205dd051b8171c081e022b8115808cc083d02f1822582054117600ad00b683d4a02fb0a0f05b98090c0a3e02f1017783a54131e0c9d063f805f4135a076901aa81d6a076f0a7d04d383af410ca08610431821b41336024501218076402da085f040683244076e082700e18080c046a0d990111820fc0172034d01e1c0d5414c20a8b02c640ede10c608650436805b403b203990101808d41b3202230061820fc076300b901aa40e66144608630432821b402da01d903af807140386032d0061808cc1e9a00b702568103c0bba015d850c80426146e09b88061c21b41b320223041f802e40606034d0530816320007000104d38377c17560a0f00e3800ac051e048702418125c051a0289015380aac085e025f0743829f40d8600030061828941b62013d02a280e840212098904d681de40eea0789067683cc41d96021105a7832f4072202ef01aa404261bbe042f05128269c175602a701558283c04be09bd07438263c133a024704cd809140486068b01f9805fc075e015d064a80424191201b904ab8070c03fa0211005d8252c17060f3e80dcc2024107a083300d0c07641b39015d845e8206c11a608e306488076402fa0c968084c198c0cb20a7d064a83244021201fd01128084402b9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x28b06be82484085e028f01fa813ec09f20a0f012f8093416d2002b00fa8261c130201c7015380aac137a0e87053e8255c01220173019d83a9409520b9705d083cbc022a00eb079c80f4c0216019f008983a0a0123098704c0823cc1d020e9f074e400ae1bbe0003000080eb403ea098104d382eac054e042f05078097c137a0e87041380214005602d3074783b72010b098704c18261401260091004281fcc1c1a083e8015c0004134e0ddf05d580a9c10da0a0f00e383b54000603ad00fa8209c10ca0981047980aac085e025f04de829f40222085f076e80bb4005604f9027d80a1c06760861025483c0c172d011186ef8283c04be011101c3c151406af041b01f9404461bbe0bab0153813e409f6) (ReplayFast.packedGroup 1 0x10b84ac83074185a0bdd05fd83004156203350186803ae15ca02f88049c0004000603ad06ef8269c1756))))
def a18 : List (Nat × Nat) := [(1,0xfd078838019209c04c824410807c0380120030010), (21,0x1fa0f1070032413809904881f00f20700240100030010), (36,0xa0030010004101f00c0056020), (66,0x3c41920c0058022811008503c8100072035), (72,0x1a00ce06002a012208804282000d004e02401040780380120080030010), (73,0xfd07883a41c00c905c82bc13809904882000fe07c03c81c00c204801c00d4030010), (78,0xa004b81800ae04001b808203e01800bc04000e), (89,0x3f81f00ef06b02e015c0a604b02000fe07903a01b80bc05802080e006c02e), (90,0x3a01800b80530220080028), (92,0x2fe0c005702000dc04101f00bc04000e), (95,0x3f81f00e006c03381920c605b827813209604381e00ee056), (97,0x1f00f705b81fc0f0077), (117,0x3c81e20e406102f81600af055029814402e), (132,0x3ec1960ba04f027012408a), (133,0x33115f41f40f1072030817c0bc05c82dc1680b005782a814409e04e010407a03a01a00b804401e), (153,0x1e20ec074034016008a04302100fc070), (174,0x3ec1960b304f027012408a), (183,0x3f81f00c0057029813c09603c01dc072029), (190,0x3f81e20ef07603a01ac0c906103001700af051025812208f04502101000790380104070020), (208,0x7f030010007f03c81780ae04f02080e005e020), (220,0x7f03e010007f03c81d80e806e03401780b003e), (228,0xfe07b03801ae0ce064831813c09904b021c0bc056), (242,0xfd07d03b01b80bc05a82cc12a07c), (245,0xfe070035819c0c005702000fe0790300104070020), (247,0x1800b403c8100072029), (259,0x3c41920b80548298110028), (273,0x3f81c00d806b83381920c605b827813209604381dc0bc056), (277,0xfe07002000fe07a03c81d80dc06102f015c09a020), (280,0xf8078832414c09904401e0072028), (281,0xb083e010007903b01d00d0058), (282,0x7f030015c08003f81d80bc04f02080bc04000e), (374,0x7883b01d00d006703241880c005802bc13208804281c0090040), (376,0x3f81e20ef06b03381800ae04001fc0ec0610270104070020), (406,0x3f81e20ef06b03381800ae04001fc0f20610270104070020), (413,0xfd07c03b01c00d0066831011808003c81a00c205502780e006a020), (427,0xef074034019e0c9062023c110048), (441,0x3981ac0ce063830010a040), (446,0x7c038010007903b01d00d006102e016009e020), (451,0x7883b01d00d006783241880b004782200e0048), (461,0x3f81d00b805302200fc028), (481,0x1fc0f807b83bc1ac0ce05701e40dc057), (499,0xfe07c03c41de0e806b03381800b8057029813c09604402000fc07902080e004000e), (509,0x6002b810006e02080f8070030017809804000e), (510,0xfe06002b810006e02080e006e03001780a404000e)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8eb027981254011303ed071882c22000b000104d38377c175602a70001821ac11c2089103f381e140556042f050783a1c14fa06c3011e80224000a013d00ca8263c022a03ad00fa820ea032b09a706ef82eac054e086b027c82014129604fb0507810bc1d0e00890470808f4111e07e503c181c540556025f04ce8065410760957005d81b840386030d846780be6075202f3824380fd2032b042f06ef8269c141e025f012182084048a08c304cc8266c133a04f90402813ec09e60e8705d580a9c10d600890470808f4112207e703c280aac137a0a7d00ca80fd4092e0483024380a3c11b208cf01268214c05e6039305a78066c016e0f4d00b0c0584081902f3827d813cc14fa035501a680c0c06020585067b826e403fe03f9010a83d340821019582178377c134e0a0f012f8090c1042066b01228230c0d3202470326826740d16099904cd82eac054e086b027c82014129604fb027983a1c011208e1011e822440fce02ab053e81a740c9606d303288196c0d1a03af01d480fac0d0a06a5046781ab402a20195035482364049a085301ad80a5404d20653017781b5405e6019b0108802dc1e9a01ff00b081614081e034f018b80c6406060a010539833da05e7067500b581acc1a8e0d29011e813cc09f6015100c4819c40cb20663035d81b3c09f206670276819e40db20683032e81ae4169e00bb01c98250c0cfe035501a680c6406360303018281614140206c7067b835d40cda01ff0538829cc0d820215036881a440c860f4d034940bbe047a0285805683b2419d9024d84a5808f41c9200a3001383422032b03a9046780fac085e0ddf04d38283c04be02430410809141186099904cd8267409f604f905d580a9c10d608e1044881f9c0f0a02ab04de83a1c14fa0195042980d6c0b02034f01a680c0c0602039304dc833dc169e03f9025f8066c1e4a047907a68067e145a040e80cac23d410d6080504a58223c0fca0783038a8377c1d6200a30774833120313095700e18053608f600ba8044c22440fce078500448025401320853070682012000b09a706ef82eac054e086b0470808f4112207e703c280aac085e0a0f012f826f41d0e0a7d00028263c075a01f5041d804541b6203ed02d4818aa022b0ddf027c813ec1cfd00058477821ac11c2023d04ce82664048a024304618208402e60d9d00ec80774039208d88001c0004134e0ddf05d580a9c0556042f05078097c137a0a7d00e38000c11e6098104c380eb403ea00050434820e4022204f904018023401620ed5016983a3c1909011182a280fcc07da041b05318120c11820101856c8235a0163086904ab81f840efe071304458377c09f204fb0401800ae12960f348002c377c0006000101d6807d4130e098104c182614141e01c704d382eac054e02ab02178097c137a0e87053e800ac01260005030380b4c027a0e8f074282acc0a8605d1027c813b409f60f3f01d2835d4047a05510752802c403110093829c813e40931000580008283c038e09a706ef82eac054e0ed500158000c075a01f504c38260411e602ab021783a1c14fa0005014380a24050a03ed06be813e409f6092100888024c02020ea5074083a9c0122015101ae8031c0e0a0cbf078383a22022304fb027c823cc1bbe070d03bb81f64110608e303ff81f2412960f2c8080c10bc1bbe09a705d580a2407da04fb027c80a9c1daa02ab050783a1c14fa0093005840246105e095700484024e09f604f904d38377c175602a7076a80aac085e0a0f0743812a4172e0ead079783ce404fa0f288002c0004141e01c704d38377c175602a7076a800ac000603ad00fa8261c130202ab02178097c137a0e87053e8024c000a054501f9822dc07da0a63020d827640906048702e8809441e7e08a901ed8044c065a084900808255c06ba01e88002c269c1bbe0bab015383b54075a01f504c38260411e6098304c280aac085e0a0f012f826f41d0e04f9027d833ec1e7e0005038681ddc0fb20883037e82324103605d103ff820d403860cc1068840286029a08d28002c13ec09f209a706ef82eac054e0ed501d6807d4130e0981047980aac085e0a0f012f826f41d0e0a7d00888036c197e0251005080a2c1afa09f504908044c12ae00910058812a4000a0b968089c20240012082e8002c3cfc12ae0091005d800140012019b00638032c1ce90111827c83cfc09f609a706ef82eac054e0ed50155810bc141e0e87053e8053c01ba0ead03f48224c0f0e071704118201c107a0d19046840376029e0f070797812b4081900db86ef83ce41e79009380008283c038e09a706ef82eac054e0ed500158000c075a01f504c38260411e609830155810bc04be0a7d05b48024c0a8a03f3045b80fb40a2602f301778248413b2049702418121c051e03db04548212402260111056c8036c11a6035d006e4044e130e098100e28070c1d820ad904174037607b6095d050783a1c00720111056c80374016e034703ea81c2c0ee60b6c8088c283c1d0208bb0753807641721009380008283c038e09a706ef82eac054e0ed500158000c075a01f50155813e409f60093038681ddc0fb20883037e823240ffe0313041a4024e09f604f906ef80004134e042f05b48283c038e0bab015383b540056000301d6807d4130e0981015583a1c14fa00a1004983ab4016208c48050c13ec09f20ddf01d6807d4130e098104d382eac054e02ab02178283c1d0e0a7d0050820bc016204870085c098c052900b187528054406ba00b700ca8066c152900a1827d813e41bbe03ad00fa8261c130209a705d580a9c0556042f050783a1c14fa09570050835f4052a092102438024406760ea48050c255c130e098101328098c1d4a015100e180cec1a1e091d03fc4024e1bbe000102178283c1d0e000304c182614130e09a705d58097c137a0cfb027d813b409f2002b01d6807d411e601c7015380aac0516037906be827d413ca09210049820a40df6075503db81fbc17ea0c0d04a58304c198e00c705a7802ec072200ad0050802c40215) (ReplayFast.packedGroup 2 0x78d03a383a1c14fa04f9067d81e3c0bbe05e10635812b4094207a304dc80454189e0095004580e9c06f60794808ac1eac038a07a700a8813e40f1e04fb03cc81e2c0f36078d03a281bcc0e8e0a0f06ef808940f42024b012281e44131e09470479811641a2207928002c115c0575000386ef80004085e0a0f07438269c0006078503f382244000a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x3a7054382a0c128e0009004d80ddc156202510493823d41336099901a58009c05ea0bd08045c1eb4134e0ddf05d5810bc141e025f04de800140c320a21015a81eac0f36) (ReplayFast.packedGroup 0 0x4c1784047a0237025081ebc137202d3074780dfc1c06051906ba81e840f22))))
def a19 : List (Nat × Nat) := [(1,0x3c41c00c904e026412207c0380120030010), (2,0x70030014209e04e0260122018), (4,0x4001fa0fa07c03c41de0ec07203741a00cd06103041780b0054028813c09c04c024812208f045022010207c03c81c00d0061024010805202200c004802000a), (21,0x30015008804001a009004202080f007003501480880400180090040014004), (68,0x3a01b00d006683241840b0051024812208c0450220090010), (69,0x3e01e20ef074838019a0c904e026012208003e0120030010), (72,0x1a00ce06002d0150091044021410006802701200820380120080030010), (73,0x3c41920c205a02c012408a04401e4082039), (80,0x1c00d603c81800b2055), (88,0x1f00f1074832418008003c01200700350100060020004), (109,0x3e01ac0c906103001680ae054026412208a04302000f2068030815809004101c0080030010), (110,0x7e83e01d80e0068033418808c04001fc0f2068030815c070020), (128,0xf8073035819c0c706102180f004f), (133,0x6c035417009904b022010a018), (136,0x7c03c41d80e806803241880c2058026411e08804301e00e0048), (137,0x19c0b4057023c06800f), (166,0x7c030010007903a01a00b004101e00e0060020), (176,0xec068033418808c03081740aa04c), (196,0x7c030010007903401600aa04101c00d4060020), (207,0x76036c1a60d0066832811804c), (294,0x7c030015007903401840ae04101c00dc05e029), (322,0x7c030010007f03c81a00c205702080e005e020), (375,0x3e018007f03c81a00c205702080e005e020), (377,0x6a83401920c60620264110048), (380,0x6a834019a0c90630264110048), (390,0x1f80d0066832418c09904401f00a8048)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x941047381dec110e07dd038780d6c05c2028d02438232c0312032902ae8158c03fa020b010883314169e0e43011b40b8611ce077d03888237410ce08d50177823a41566023d0540810bc07da03ef071b80eac075209a3045f808dc1196038f05a740b7e090601c581e880fba00db000300048384410ce08dd011e8280c103a0a0704f6827bc128207a9044481df40e2207df0000810bc1bbe0c83003682b6c1a0208cb00a880aec16ca098f01208266c1332024500e2822fa0577080103bd8221c0fba070f07a8820da038b0c8304008219c11ce0a8103d481df40e220b59024182354049a084f01ad80a64038a02df01a780c04063602ba816fc213c11ce0a8103be81c4414b6035906a880d54149a0301015dc2c341a59021380e1807f416620213063940ade047a00ad0676806dc19ea020d810683192038b023d0474802b4036e0c928036c000c190600090708827b411ba07a9044481df40e2207df06ef80004134e02ab00368263c075a0b0f0728835f200db0009012a8000c0f5202ab014e8320c1c220867046e808f4140e080105018207413da09e304f782504000208e7054081df40e22042f06ef8269c038a08d500a780bbc049a006d04748213c15660279015b81034095204a10465826e40312038b055880c04106d02b781d580f841aa20a5f05a1407160906021c8004c000c11ba0001047382a040f52088903be81c440fbe042f06ef8269c04ba025f014e80aac054e0867000482394092a0089027f807141002008d01ba8021c106e0b2d04278288c0aae098f00778091c1336099901228090c11d208bf040e808ec0567017300568026c0469008982178269c011101c5800181ea411ca049501538219c0556029d00008239c1502088903be81dec110e07dd038781c440fbe042f06ef8269c0a0204ff027282004129601c504c7823cc075a0ae100fa80fd40c2a023b041b823a4123a0ab306638031c153602b301258378c0b6a05590577836a4072a026506a180a52049708e901258106c0832081d015ac02bc0bf902b381458167c1afa09f50077409ae009e09f506354071609fe050103d48125410ce08e7054081df40e22042f04c082674048e099b04cc80914048602f9045f807140c2a023b047482acc04a20d27014a8167c074600ee8128c288c171501c5840e8219c1002094b03d480714106e0d2704ab82474052a00bb01b08031c109e0045801380112038b081d04338252c11ce077d038880da4144605570077823a402e601b700568367407fa084f004dc15dc03650009800181ea4000209a706ef810bc04ba02a7043380aac04be08dd047382a041112077d038881f7c0cb6023d00e28026c0012098f01d6807d407e608b701f6820dc13b20497024a8121c051e095707238232c1ca6041101ae8066c082a01b1805b822fa001309a702178097c04ba02a700e28219c11ba023d015580a7411ce0a81034e819440d1a08f504ce8091c1336099901228090c1c620009034580fcc05f20699045f80a34092e0495024180a3c075e03ab04658195411aa068500d880b8413ea09d7041b8255c03860e5300cd80844016e020302568077c03c20d2d042780d3c042b0a8702b2406c611aa0867040e825241b9608cb03358193411ba023d03bd8221c0fba070f033382004042a083704ab8070c0312091d07298069c034a021100648032c0406007100ef8075403c20017042780d34155a0393002bc249403620056810ac237411aa016b03598232c1a8e0d29047381df40e220ab3036881aa40d9e06ab0352819640cc606bd033c8219c047a06d90341819740d720a81032581b4c0d860a23010a819c4046e067d05a78066c042200b7007d812b40d2606b106968158c0d8a020300ec8077c03c206d5033a8213c069e063b011cc0c140cd9023784738288c11aa08cb03be81c4415660a81044481f7c014600af042780d3406aa057f02bc80c0414960b2b04dc82454094203f902ef8178c0935021584738288c10ce08dd011e82a0412ae01c307298066c042200b70101812b403be01e106968213c03ff031f01a74071610ce088903be81c440fbe0095004c8385c10020df704eb82c3c15ba02de804dc000c190607a900008269c1bbe042f012e80a9c10ce08dd011e80aac1112077d038881f7c0136098f047980eb403ea083704ab80454009e0d7d0465809941ca2019580e1836a2022b08f3043381dec110e07dd03878248413b2080104a583a8201370003047381ea4000209a706ef810bc04ba029d03be81c4401360ab3064180a9c10ce08dd011e80aac04be0a8104ce8266c133202450121822fc05f208cb008a813fc0b4e05a104d881782022b08dd017c8232c02a20867040e8252411ce077d038882acc1906023d054081f7c03120837051180454071e09d701b382d3c01760a010051802bc1256084f01a680d540b020585018082ccc11aa01ff04dc80fe402d602150250803ec081d011584008320c10ce08dd011e8239c15020a23008a80fd4092e0483024380a3c11aa08cb012680d74071e084f005b82d3c0726021501a68161403fd011584738288c19060867046e808f4150203ab01d48354411960a5b01c782d3c014600af042780d6c0699009b864181ea4134e0ddf021780974054e0867046e808f40556029d012f822240efa071103ef823a40012098f01d6807d4013604ff05704026e075a0c83043382374047a0a81006e8394411aa0d7d02418294413b2008b81fa829741aa1000984748219c11ba023d04ce82664048a0243045f8207402e60d9d00ec80774039208d48001c0004085e0ddf04d3829f4141e0bab07438097c137a0003059e809ac056602b703a381e340f3607ad03cb812940c2e01c7054b8150c0f5604f90270813b409f60cfb0245831c4061e0239023e81e8a0007000104d38377c1756042f05078097c137a0e87053e8000c0e8e06f303a281e340f36078b03cc81e9c0f5a01c703d5800141442061902a182d9c14b204f90276813ec19f6008b03c78002418e1) (ReplayFast.packedGroup 2 0x20300908051a0343086700d0823a204170003046e8377c0002042f03d4801b405be08d500a780bd41196000907088219c047a0a03040e8281c1282020b015d40bd6075202e1824380fb20417000303d4800241c2208dd04338281c10020ddf0000810bc00da02df046a8280c103a024d0427809e4055602ef047480a74029e08f5011e827b413de))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x9a3045f805ac03420121042780d6c052a023705a78066c042200b70256834b40ac6031b01018051e03c2034e8090c05ac029e023d00518077c169e019b010880524016e) (ReplayFast.packedGroup 0 0x486029e02f504658219c047a08e7054080fb407de0e3701d58268407ae))))
def a20 : List (Nat × Nat) := [(1,0xf1064827012207c0380120030010), (4,0x1c00c9058027012207c0380120030010), (34,0x12805401a007003701800bc052024), (43,0x9702b80d604f01f00c005e00e), (54,0xf8074838019209c04881f00f207002400e0030010), (68,0xe806c03341920c205802881240910450220090010), (69,0x7c03c01d20e406c03401920c405402200e0048), (77,0x7f03e41800b805b82b814c09e04b01dc07c036), (138,0x1e00c0052822010a08003801a009003c01c0080030010), (144,0x7c03c01d00e006c03581a00cd06483001780b504f0270132091044021c0f807903801840ae04801c00bc040018), (163,0xb805b82c814c09603c81dc0ae036), (202,0xf907803a41920b404401e40e0055024010407003500c0050020004), (208,0x7f03c018008003c81c00bc05702780e005e020), (216,0x2c00f0070033810007003081700b0020), (226,0x7403601ae0d0064822010e048), (255,0xf607a82e016e0b5053025806c035), (261,0x3e01c00c9050827012208703e01e40e006802400e0030010), (262,0xbc82b80dc03e01e80c005e00e), (265,0x1f00d4054022010007903401700b0055024010807003501800a40440180090040014006), (266,0x3e01ea0e406a02d0166074), (283,0xff07803901ac0d406682e016a0a604f027012c07c038010407e02f), (284,0xd982dc16a0b3), (293,0x4001f40f0067831c12208f03f01c008203f), (296,0x3fc1fa0fa07c83b016a07c), (309,0x4001fa0fa0760354192099046022010a07c), (345,0x1fc0f906002e016e0ae053027812c08003f818409e04101b00bc04000e), (346,0x10007f83e81dc0de03f010407e02f), (347,0x1f00c005701fc0f2068030815c09e04101c00c005e00e), (349,0x1f00f005a02a011008003c81c00d005802a812008203801800bc030010), (367,0x74035c1a00c904c822010e048), (368,0x7403541a00c90620264110048), (378,0x7403541a00cd0648264110048)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5b300778185411d201e706ce40106000607a9001182394092a000904f78000411ce0a8102178377c09e204e5002082b6c19d6004b84cc83504052d004180018008c11ca050104c081ea4092a00090503820041406081d07088219c13de094100008239c1502077d03888377c053a02ab0055820dc008200c7054d802b4014608e90427803bc06c2027902aa82d1a0083000300048281c1002002304728140401560837048e80954130208f503d4812541406081d070882504000208e7054081df40ef6088703ee81c3c085e0ddf04d383314198e004107218009c11f6084f01b0809e416de029501f0809b40952004b0206402ae00120255000181ea40556029d047a8008c11ca0a0704008280c103a0e110433827bc128208dd00008239c1502077d03bd8221c0fba070f03888377c06d205570077823a4047600ad05a78031c198a0e43001382c9c109e08d5013c805b41cfa01b3045f815dc1b3900238001800241c22086704f681ea41112077d038881f7c0002042f06ef8269c0046049500558263c11e603ad05878013c1afa03ed041b8232c04ca01948055c000c0f520023024a80004085e0ddf0055802be15b60db904cc8367a0157000300048384410ce00af041b8255c130207a900118125411ba023d050182074140e09ef04a08000411ce0a81044481df40e2207df02178377c053a02ab005d8031c01560b63017a80fbc05be08bf06938268411aa016b014a806840b4600ee8055c000411ce0a8103be81c440b5a05a10077802aa015f000303d48008c092a000907088219c11ba023d050182074140e09ef04a08000411ce0a81044481df40e2207df02178377c06d20557003b80a74055600ef0474802b4169e00c7005582d8c05be08bf046a805ac034100ab840e8219c11d200ad047a820040f52077b044381f740e1e0ddf06418166c198a0e4300138213c013f027900d9401de15b6006d84cc82d620047000300048384410ce08dd011e8281c10020a03040e827b412820001047382a040f52088903be81dec110e070f038881f7c085e0ddf04d3801b405ea08cb003b80544131e08f301d682c3c1afa03ed01ae820dc05760265069d8120c12ae01c300d380664041e00cb009c823541b9e0203005d804b40262009f00558008c0282011900c98310401e200d4803bc000c00020ddf021781ea400da02f5046581a940d7a06cf00048384410ce08dd011e81b640cf20a0704008280c103a0d1b0333819ac0d0609ef04a081ae411ce0a8103be81dec110e07dd038781c440d3a064b0369819440cb6068d0361823d4130202df0354823541a52014f03558351c00ee065f056d8345c0482099d04cd82664048a064d034580fcc0cb20699045f80ebc07560dcb00b581a140d66020b055981b4402420673041b80aec1a4e091d00e18069c034a0655014c81b1406f201df033a8015c015a00af036a819fc02b20d2d02b282a1c1506034a80acc12b408160407035781a4c01830691031a4005e12ae00bb00cd8032c016e007100af80564002e0ac0802bc070c12ae0d15006080754019200cb00388005c00ae0aac80efc028c03be0d148090c1acc1b960659032f823540d5208cb03528207410ce09ed04f78250411ce07a903be81c440c96065b00f080a6404d20653011b804840512028d013880c6c069e030581ac80d5204e309ed04f782a0404e1028d818e8051c1a29028985408009c03be0d13068a8158c04e30d2d019781284045b030104dc404860cfa08e703be81c44156606d103268351c0d560d29036781b640cf2081d068d819ac10ce0683054081b4c0d86067704278009c03be0d13068a8158c0ce206c7069680484065d020b80b58219c047a081d0474802b403b20d6f00db8374c045a0c6480f0c1acc1b96064d06a381aac1a5206cf036c819e4103a0d1b03358219c0d0608e7054081df40e2206d30361809c406b60655033b8213c0146002700ef819f41aaa0d15068982acc0ce20563036881b1c1a5a032b0090c12b40942040b020381abc13720693034880c2401cb066d0323401de00060ddf0000810bc0f52006d016f8235405ea08cb06a382374029e06ab069481aa4130208f5035281af40d9e000907088219c047a06d9033c8281c10020a03040e8346c0cce066b03418278c13de0941035c8239c1502077d03bd8221c0fba070f038881a740c9609a70369819440cb6068d036180a7405560255032e8193c041601a700d2801dc0ce6083706938255c123a01c3032a802ec0d8a019b006380844019602030038801cc03b201df00ea8005c0daa08e9033a8213c18b20aad0559834bc04f200470368826e40cb20e43025082dbc1cfa0e3f035880f5c0d3208bf03498103c081a068906e5805ac01ca03af01ef81acc0d1e068506e6401de00060009050382004041601a7012a8193c0f5202ab014e823741bbe00010217801b405be08d500a780bd4119606cf07088219c047a0a03040e8346c0cd609ed04f1827bc128208e70540822240efa071103ef8269c02420289014680a3c0cb2030f036a823a403c20675042780c7c066a0699045f8372c00ee0b6f01ef80d74016e019b05a7808dc059b055d05ad401de11ba0ddf03d480b7c11aa016b03598239c0efa0711055981b440caa065d000080bd411960d4700a781aac1a5206a9047a81a940d7a0867011e81b640cf20801033381a0c0d72088903bd8221c0fba070f03ef81a740c9606d303288196c0d1a06c307218268c059a068b01f980ebc075606850525801dc0ce2032901988158c06020305019e81b141372066d033f8128407f206b1057b401de1566014f011e82a0412ae091d00e1802ec033600c7006583d34016e004702568316411f6040f003b80fe406cf0d2f04dc40cd6085e0e7d01e580c5c059a03f30199c0eac1495031f84f6827bc0633030302a780cca062f09690189c1484160501e180518077c03c1030f80568076403c30b4f068a808440652014982b18080a024307a9015580a7411ba042f016f8048411a9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x9ef04a082374000208e70540822240efa077b044381f740e1e071103ef810bc1bbe08f504c08010416c602f501f780b7c1b7208bf04d082354053a02ab00b5802ac106e0d2704ab82474052a036104278028c004e0bd700638032401960047062c823ec00ea007104bb8156401de08e9011d836da015708e504338239c0efa071101b48155c0b5e) (ReplayFast.packedGroup 1 0x1d61b520cc702ac8031c1b5600ad0051823a4109e007183028011e0ae2004181b0816d2004f000303d48008c11ca049500048281c10020a03040e8384410ce))))
def a21 : List (Nat × Nat) := [(11,0x1c00c005a02000e806102c015409e04202080e8070035018009004402000f0048014006), (17,0x38019209c04881f00f207002400e0030010), (19,0x38019209c048821c0f807002400e0030010), (32,0x8003e41ec0f406c02dc132078), (35,0x8003fc1f20f406c02dc132078), (37,0x3c01b00d4050027013208f044021c0e0018), (43,0xf806002d015c08003c81980c805802b815409e04202080f807003501800bc0480220090038014006), (54,0x6c02d4140099047822010e018), (56,0x7f83f41f20f406c02dc132078), (58,0x3f41f20f007483601920c005a02a013208803c01c00d0061024010808203c01c00c005e02901200880300140090040014004), (59,0x1b00d005a8280132091044021c030010), (79,0x7f03d81800b805b82b814c09e04c821c07c036), (87,0xf906c03401920a004c824411008703c8120030010), (96,0x8003fc1fc0fd07e03ec1f40f807b83d01e00ef07703b01d60ea07483a01ce0e6072038c1c40e006f83701b60da06b83501a60d0066032c1940c806383100ca), (114,0x8003f81fa0fc07d83e81f00f707a03c01de0ee07603ac1d40e9074039c1cc0e5072038c1c40e006f83701b60da06b83501a60d0066032c1940c80638310032), (164,0x2f00fd07c03d416a08003c81d80b0038), (239,0xf806002000f205802b815408203801b80d406002f), (261,0x7f03c01800ae03c81c00c205702780e006000e), (278,0x6d02dc16a0b304f027012408a), (358,0x3f41d00e506202d4148064), (386,0x7f83dc1700b7059029812c036), (393,0x3fc1d80eb067833415409e04e024811406a), (395,0x1fe0ec075833c19a0aa04f027012408a), (396,0x7e83cc1780b805b82d4148094), (399,0x3f41e60b805b82d4162094), (409,0x7903a81cc0cd06483141840a2), (435,0x3fc1f40da05e02dc15409e04e0248114033)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x76703e381c0c159e0a0f0218829f4114a09a705118276c03ea0e0305008293c077608a7044d805441d96084301ad8028c10220949005680624169e0b0701088396a0147085b044f8228c047a015107658210c06b607030380830340ece07650609821c40f8e09df04f080b9405ce09b9048a8025404fa089d0783833b402be0211060e802661b120b4e804ac0d54069a03030013c296c14950009800181e74000209a7043881d9c0f8e070305678228408620a0f012e80a9c10b6029d012f829f4114a024304cd809141132000900478228c0c22037502a1838ac1922002704154023e012a0099004781fd41bf2082a8004c000c000208a10218821c40ece07c703ce81c0c159e09a705078097c048a089904cc8266c048e0243012e80a9c0556029d059e8227c14fa08a500048184400420543027a8137c192207f5004d82acc0a0e0aef01d24026e10b6081104a48229c047600ad00b98367407fa084301b08026a004f0021026f818440a860a23076c8312c1651000980018000411420431043881d9c0f8e079d038182b3c134e0a0f012f80914113202430408826641336099d012e80a9c10b602ab014e82cf4113e0a7d0451808f40012082b04ab8009c027a08a7004b805cc1b3a028f00ec80774191e089c8013c000c0f3a000104d3821c40ece07c7038182b3c11420431050780974054e085b059e8227c053a02ab012f8090c133609990122822641146000904158255c10220949053e8229418ea008d044d8021c012e028f00134025e10b6023d04088229c015a017306ce8359c03ba01b3042140236047a015100c44009e0006079d00008269c10e2076703e381c0c159e08a102188283c04ba028b059e8227c053a02ab01538097c0486099b04cc80914113208a300048091c133a0a7d04528009c010f0607019f8150c0ab60dda8013c228c18ea085b044f808f41022094904158255c01760211044c8229c056e03cd00b9836741ace089d00e18077410860e790264811ba0013085b011e82044114a0871045083b64114e00ad00b9806dc1b3a076900ee8210c06b601b28001c0004134e0ddf02178000c0f5208e7054080024050202a902468129415b60019012e8280c103a0d1700138184c0bb604dd02aa8012c0381007584cc80a5a004f09a706ef810bc0f5202a9012e83844091a088903be81c440fbe002304c780eb400b203ec8011c269c1bbe042f012e8281c1c220adb03d4801dc133a0bc5017c835020013000100018239c150207a9044481df40e2207df02178377c134e000904f7827b41c220a070433820040046008d00438025c1c2a0277041b803f4109e0495014e8155c131e0917019780c04137204a102ee8170c146e0da1020980fbc075603d506724008e000600090503820041406081d07088219c13da0941046e8239c0f52088903be81dec110e07dd038781c440fbe000102178377c134e0023047281254004e098f047980eb4161e0d7d01f6820dc04ca050104ab8247400e9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x23d053e8229410e207c7014380a3c0516035f00d681fd4033602110065824740156089b00a88070c016e0203003980d7403ba03bd0513402ae0a26050b0479829f4167e04a9058a80eec1a6a0ae504fa81184151a05dc803dc288c00f500a7842d8249c05d6081106fa82524015a01bb01278317c169d00a3800181e74000209a7043881d9c0f8e070305678228408620a0f012e80a9c10b60b3d044f8228c047a000904c7823cc0556029d012f8229418ea00a30415800ac13b204e300558226c02a2008d00e18252c129201fd0408808441d1e0d3f05a78229c014e08428015c216c12ae086f03e281d940e02002b03fa402ae11e60263059f82f240a0500a384508228c18ea085b044f808f410e2) (ReplayFast.packedGroup 2 0x19c000c1142079d0218821c40ece07c7038182b3c167a0a0f012e8097c055602a700048263c14fa00a302a2804f4114e08a5014e8216c113e08a3011e8029c00f60b69044c8147c02e6076900398144c0a1604a901dd834d40066040c8039c210c10b6082b04ab8227c1146))))
def a22 : List (Nat × Nat) := [(1,0x64827012207c0380120030010), (4,0x4e024410e07c0380120030010), (17,0x1f00f006c03341920a004e024410e07002400e0030010), (19,0x3dc1e40ea07483901840a2), (21,0xc806002a011008003401200700350100060020004), (25,0xf806a833415e09c04882300f807002400e0030010), (57,0x7c03c41de0e006803341900c005c82d015e0a104c823c11808804281fc0f804f02400e006c020), (58,0x6c0280132094047822010e018), (61,0x3f41d80b505802a8118085), (67,0x3fc1fa0f107603541a00c2058028813c09c04902280f8070), (70,0x3e018007903401840aa04101c00d4060020), (71,0x6402c014c08803c8120082039), (74,0x7503a41c80c205f02e016e0b5053028812c036), (75,0x3f81900c005c02b814c09e04b01e40c204f02400f0070020), (76,0x2d385001900c004f02000fe05a0240104070020), (77,0xfe07c83201800ae0530278132096037018409e04801c00a404000e), (81,0x1f00e904e02440f807002400e0030010), (83,0xef064030015609e048823c10c08003f8120070020)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1969 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1969 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1969 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1969 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1969 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1969 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1969 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1969 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1969 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1969 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1969 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1969 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1969 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1969 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1969 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1969 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1969 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1969 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1969 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1969 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1969 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1969 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1969 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1969 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1969 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1969 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1969 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1969 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1969 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1969 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<1969 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<1969 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<1969 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<1969 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<1969 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<1969 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<1969 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<1969 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<1969 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<1969 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<1969 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<1969 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<1969 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<1969 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<1969 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<1969 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<1969 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<1969 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<1969 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<1969 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<1969 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<1969 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<1969 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<1969 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<1969 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<1969 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<1969 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<1969 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<1969 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<1969 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<1969 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 64, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<1969 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg62 : ∀ i : Fin 64, outRef (3968+i.val)%2≠0 → outRef (3968+i.val)/2<1969 ∧ newAt (outRef (3968+i.val)/2)=(3968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg63 : ∀ i : Fin 64, outRef (4032+i.val)%2≠0 → outRef (4032+i.val)/2<1969 ∧ newAt (outRef (4032+i.val)/2)=(4032+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg64 : ∀ i : Fin 64, outRef (4096+i.val)%2≠0 → outRef (4096+i.val)/2<1969 ∧ newAt (outRef (4096+i.val)/2)=(4096+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg65 : ∀ i : Fin 64, outRef (4160+i.val)%2≠0 → outRef (4160+i.val)/2<1969 ∧ newAt (outRef (4160+i.val)/2)=(4160+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg66 : ∀ i : Fin 64, outRef (4224+i.val)%2≠0 → outRef (4224+i.val)/2<1969 ∧ newAt (outRef (4224+i.val)/2)=(4224+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg67 : ∀ i : Fin 64, outRef (4288+i.val)%2≠0 → outRef (4288+i.val)/2<1969 ∧ newAt (outRef (4288+i.val)/2)=(4288+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg68 : ∀ i : Fin 64, outRef (4352+i.val)%2≠0 → outRef (4352+i.val)/2<1969 ∧ newAt (outRef (4352+i.val)/2)=(4352+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg69 : ∀ i : Fin 64, outRef (4416+i.val)%2≠0 → outRef (4416+i.val)/2<1969 ∧ newAt (outRef (4416+i.val)/2)=(4416+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg70 : ∀ i : Fin 64, outRef (4480+i.val)%2≠0 → outRef (4480+i.val)/2<1969 ∧ newAt (outRef (4480+i.val)/2)=(4480+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg71 : ∀ i : Fin 64, outRef (4544+i.val)%2≠0 → outRef (4544+i.val)/2<1969 ∧ newAt (outRef (4544+i.val)/2)=(4544+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg72 : ∀ i : Fin 64, outRef (4608+i.val)%2≠0 → outRef (4608+i.val)/2<1969 ∧ newAt (outRef (4608+i.val)/2)=(4608+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg73 : ∀ i : Fin 64, outRef (4672+i.val)%2≠0 → outRef (4672+i.val)/2<1969 ∧ newAt (outRef (4672+i.val)/2)=(4672+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg74 : ∀ i : Fin 64, outRef (4736+i.val)%2≠0 → outRef (4736+i.val)/2<1969 ∧ newAt (outRef (4736+i.val)/2)=(4736+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg75 : ∀ i : Fin 64, outRef (4800+i.val)%2≠0 → outRef (4800+i.val)/2<1969 ∧ newAt (outRef (4800+i.val)/2)=(4800+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg76 : ∀ i : Fin 64, outRef (4864+i.val)%2≠0 → outRef (4864+i.val)/2<1969 ∧ newAt (outRef (4864+i.val)/2)=(4864+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg77 : ∀ i : Fin 64, outRef (4928+i.val)%2≠0 → outRef (4928+i.val)/2<1969 ∧ newAt (outRef (4928+i.val)/2)=(4928+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg78 : ∀ i : Fin 64, outRef (4992+i.val)%2≠0 → outRef (4992+i.val)/2<1969 ∧ newAt (outRef (4992+i.val)/2)=(4992+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg79 : ∀ i : Fin 64, outRef (5056+i.val)%2≠0 → outRef (5056+i.val)/2<1969 ∧ newAt (outRef (5056+i.val)/2)=(5056+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg80 : ∀ i : Fin 64, outRef (5120+i.val)%2≠0 → outRef (5120+i.val)/2<1969 ∧ newAt (outRef (5120+i.val)/2)=(5120+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg81 : ∀ i : Fin 64, outRef (5184+i.val)%2≠0 → outRef (5184+i.val)/2<1969 ∧ newAt (outRef (5184+i.val)/2)=(5184+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg82 : ∀ i : Fin 64, outRef (5248+i.val)%2≠0 → outRef (5248+i.val)/2<1969 ∧ newAt (outRef (5248+i.val)/2)=(5248+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg83 : ∀ i : Fin 64, outRef (5312+i.val)%2≠0 → outRef (5312+i.val)/2<1969 ∧ newAt (outRef (5312+i.val)/2)=(5312+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg84 : ∀ i : Fin 64, outRef (5376+i.val)%2≠0 → outRef (5376+i.val)/2<1969 ∧ newAt (outRef (5376+i.val)/2)=(5376+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg85 : ∀ i : Fin 64, outRef (5440+i.val)%2≠0 → outRef (5440+i.val)/2<1969 ∧ newAt (outRef (5440+i.val)/2)=(5440+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg86 : ∀ i : Fin 64, outRef (5504+i.val)%2≠0 → outRef (5504+i.val)/2<1969 ∧ newAt (outRef (5504+i.val)/2)=(5504+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg87 : ∀ i : Fin 64, outRef (5568+i.val)%2≠0 → outRef (5568+i.val)/2<1969 ∧ newAt (outRef (5568+i.val)/2)=(5568+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg88 : ∀ i : Fin 64, outRef (5632+i.val)%2≠0 → outRef (5632+i.val)/2<1969 ∧ newAt (outRef (5632+i.val)/2)=(5632+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg89 : ∀ i : Fin 64, outRef (5696+i.val)%2≠0 → outRef (5696+i.val)/2<1969 ∧ newAt (outRef (5696+i.val)/2)=(5696+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg90 : ∀ i : Fin 64, outRef (5760+i.val)%2≠0 → outRef (5760+i.val)/2<1969 ∧ newAt (outRef (5760+i.val)/2)=(5760+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg91 : ∀ i : Fin 64, outRef (5824+i.val)%2≠0 → outRef (5824+i.val)/2<1969 ∧ newAt (outRef (5824+i.val)/2)=(5824+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg92 : ∀ i : Fin 64, outRef (5888+i.val)%2≠0 → outRef (5888+i.val)/2<1969 ∧ newAt (outRef (5888+i.val)/2)=(5888+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg93 : ∀ i : Fin 64, outRef (5952+i.val)%2≠0 → outRef (5952+i.val)/2<1969 ∧ newAt (outRef (5952+i.val)/2)=(5952+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg94 : ∀ i : Fin 64, outRef (6016+i.val)%2≠0 → outRef (6016+i.val)/2<1969 ∧ newAt (outRef (6016+i.val)/2)=(6016+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg95 : ∀ i : Fin 64, outRef (6080+i.val)%2≠0 → outRef (6080+i.val)/2<1969 ∧ newAt (outRef (6080+i.val)/2)=(6080+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg96 : ∀ i : Fin 64, outRef (6144+i.val)%2≠0 → outRef (6144+i.val)/2<1969 ∧ newAt (outRef (6144+i.val)/2)=(6144+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg97 : ∀ i : Fin 64, outRef (6208+i.val)%2≠0 → outRef (6208+i.val)/2<1969 ∧ newAt (outRef (6208+i.val)/2)=(6208+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg98 : ∀ i : Fin 64, outRef (6272+i.val)%2≠0 → outRef (6272+i.val)/2<1969 ∧ newAt (outRef (6272+i.val)/2)=(6272+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg99 : ∀ i : Fin 64, outRef (6336+i.val)%2≠0 → outRef (6336+i.val)/2<1969 ∧ newAt (outRef (6336+i.val)/2)=(6336+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg100 : ∀ i : Fin 64, outRef (6400+i.val)%2≠0 → outRef (6400+i.val)/2<1969 ∧ newAt (outRef (6400+i.val)/2)=(6400+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg101 : ∀ i : Fin 64, outRef (6464+i.val)%2≠0 → outRef (6464+i.val)/2<1969 ∧ newAt (outRef (6464+i.val)/2)=(6464+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg102 : ∀ i : Fin 64, outRef (6528+i.val)%2≠0 → outRef (6528+i.val)/2<1969 ∧ newAt (outRef (6528+i.val)/2)=(6528+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg103 : ∀ i : Fin 64, outRef (6592+i.val)%2≠0 → outRef (6592+i.val)/2<1969 ∧ newAt (outRef (6592+i.val)/2)=(6592+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg104 : ∀ i : Fin 64, outRef (6656+i.val)%2≠0 → outRef (6656+i.val)/2<1969 ∧ newAt (outRef (6656+i.val)/2)=(6656+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg105 : ∀ i : Fin 64, outRef (6720+i.val)%2≠0 → outRef (6720+i.val)/2<1969 ∧ newAt (outRef (6720+i.val)/2)=(6720+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg106 : ∀ i : Fin 64, outRef (6784+i.val)%2≠0 → outRef (6784+i.val)/2<1969 ∧ newAt (outRef (6784+i.val)/2)=(6784+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg107 : ∀ i : Fin 64, outRef (6848+i.val)%2≠0 → outRef (6848+i.val)/2<1969 ∧ newAt (outRef (6848+i.val)/2)=(6848+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg108 : ∀ i : Fin 64, outRef (6912+i.val)%2≠0 → outRef (6912+i.val)/2<1969 ∧ newAt (outRef (6912+i.val)/2)=(6912+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg109 : ∀ i : Fin 64, outRef (6976+i.val)%2≠0 → outRef (6976+i.val)/2<1969 ∧ newAt (outRef (6976+i.val)/2)=(6976+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg110 : ∀ i : Fin 64, outRef (7040+i.val)%2≠0 → outRef (7040+i.val)/2<1969 ∧ newAt (outRef (7040+i.val)/2)=(7040+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg111 : ∀ i : Fin 64, outRef (7104+i.val)%2≠0 → outRef (7104+i.val)/2<1969 ∧ newAt (outRef (7104+i.val)/2)=(7104+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg112 : ∀ i : Fin 64, outRef (7168+i.val)%2≠0 → outRef (7168+i.val)/2<1969 ∧ newAt (outRef (7168+i.val)/2)=(7168+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg113 : ∀ i : Fin 64, outRef (7232+i.val)%2≠0 → outRef (7232+i.val)/2<1969 ∧ newAt (outRef (7232+i.val)/2)=(7232+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg114 : ∀ i : Fin 64, outRef (7296+i.val)%2≠0 → outRef (7296+i.val)/2<1969 ∧ newAt (outRef (7296+i.val)/2)=(7296+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg115 : ∀ i : Fin 64, outRef (7360+i.val)%2≠0 → outRef (7360+i.val)/2<1969 ∧ newAt (outRef (7360+i.val)/2)=(7360+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg116 : ∀ i : Fin 64, outRef (7424+i.val)%2≠0 → outRef (7424+i.val)/2<1969 ∧ newAt (outRef (7424+i.val)/2)=(7424+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg117 : ∀ i : Fin 64, outRef (7488+i.val)%2≠0 → outRef (7488+i.val)/2<1969 ∧ newAt (outRef (7488+i.val)/2)=(7488+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg118 : ∀ i : Fin 64, outRef (7552+i.val)%2≠0 → outRef (7552+i.val)/2<1969 ∧ newAt (outRef (7552+i.val)/2)=(7552+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg119 : ∀ i : Fin 64, outRef (7616+i.val)%2≠0 → outRef (7616+i.val)/2<1969 ∧ newAt (outRef (7616+i.val)/2)=(7616+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg120 : ∀ i : Fin 64, outRef (7680+i.val)%2≠0 → outRef (7680+i.val)/2<1969 ∧ newAt (outRef (7680+i.val)/2)=(7680+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg121 : ∀ i : Fin 64, outRef (7744+i.val)%2≠0 → outRef (7744+i.val)/2<1969 ∧ newAt (outRef (7744+i.val)/2)=(7744+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg122 : ∀ i : Fin 64, outRef (7808+i.val)%2≠0 → outRef (7808+i.val)/2<1969 ∧ newAt (outRef (7808+i.val)/2)=(7808+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg123 : ∀ i : Fin 64, outRef (7872+i.val)%2≠0 → outRef (7872+i.val)/2<1969 ∧ newAt (outRef (7872+i.val)/2)=(7872+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg124 : ∀ i : Fin 64, outRef (7936+i.val)%2≠0 → outRef (7936+i.val)/2<1969 ∧ newAt (outRef (7936+i.val)/2)=(7936+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg125 : ∀ i : Fin 64, outRef (8000+i.val)%2≠0 → outRef (8000+i.val)/2<1969 ∧ newAt (outRef (8000+i.val)/2)=(8000+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg126 : ∀ i : Fin 64, outRef (8064+i.val)%2≠0 → outRef (8064+i.val)/2<1969 ∧ newAt (outRef (8064+i.val)/2)=(8064+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg127 : ∀ i : Fin 64, outRef (8128+i.val)%2≠0 → outRef (8128+i.val)/2<1969 ∧ newAt (outRef (8128+i.val)/2)=(8128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg128 : ∀ i : Fin 64, outRef (8192+i.val)%2≠0 → outRef (8192+i.val)/2<1969 ∧ newAt (outRef (8192+i.val)/2)=(8192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg129 : ∀ i : Fin 64, outRef (8256+i.val)%2≠0 → outRef (8256+i.val)/2<1969 ∧ newAt (outRef (8256+i.val)/2)=(8256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg130 : ∀ i : Fin 64, outRef (8320+i.val)%2≠0 → outRef (8320+i.val)/2<1969 ∧ newAt (outRef (8320+i.val)/2)=(8320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg131 : ∀ i : Fin 64, outRef (8384+i.val)%2≠0 → outRef (8384+i.val)/2<1969 ∧ newAt (outRef (8384+i.val)/2)=(8384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg132 : ∀ i : Fin 64, outRef (8448+i.val)%2≠0 → outRef (8448+i.val)/2<1969 ∧ newAt (outRef (8448+i.val)/2)=(8448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg133 : ∀ i : Fin 64, outRef (8512+i.val)%2≠0 → outRef (8512+i.val)/2<1969 ∧ newAt (outRef (8512+i.val)/2)=(8512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg134 : ∀ i : Fin 64, outRef (8576+i.val)%2≠0 → outRef (8576+i.val)/2<1969 ∧ newAt (outRef (8576+i.val)/2)=(8576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg135 : ∀ i : Fin 64, outRef (8640+i.val)%2≠0 → outRef (8640+i.val)/2<1969 ∧ newAt (outRef (8640+i.val)/2)=(8640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg136 : ∀ i : Fin 64, outRef (8704+i.val)%2≠0 → outRef (8704+i.val)/2<1969 ∧ newAt (outRef (8704+i.val)/2)=(8704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg137 : ∀ i : Fin 64, outRef (8768+i.val)%2≠0 → outRef (8768+i.val)/2<1969 ∧ newAt (outRef (8768+i.val)/2)=(8768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg138 : ∀ i : Fin 64, outRef (8832+i.val)%2≠0 → outRef (8832+i.val)/2<1969 ∧ newAt (outRef (8832+i.val)/2)=(8832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg139 : ∀ i : Fin 64, outRef (8896+i.val)%2≠0 → outRef (8896+i.val)/2<1969 ∧ newAt (outRef (8896+i.val)/2)=(8896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg140 : ∀ i : Fin 64, outRef (8960+i.val)%2≠0 → outRef (8960+i.val)/2<1969 ∧ newAt (outRef (8960+i.val)/2)=(8960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg141 : ∀ i : Fin 64, outRef (9024+i.val)%2≠0 → outRef (9024+i.val)/2<1969 ∧ newAt (outRef (9024+i.val)/2)=(9024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg142 : ∀ i : Fin 64, outRef (9088+i.val)%2≠0 → outRef (9088+i.val)/2<1969 ∧ newAt (outRef (9088+i.val)/2)=(9088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg143 : ∀ i : Fin 64, outRef (9152+i.val)%2≠0 → outRef (9152+i.val)/2<1969 ∧ newAt (outRef (9152+i.val)/2)=(9152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg144 : ∀ i : Fin 64, outRef (9216+i.val)%2≠0 → outRef (9216+i.val)/2<1969 ∧ newAt (outRef (9216+i.val)/2)=(9216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg145 : ∀ i : Fin 64, outRef (9280+i.val)%2≠0 → outRef (9280+i.val)/2<1969 ∧ newAt (outRef (9280+i.val)/2)=(9280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg146 : ∀ i : Fin 64, outRef (9344+i.val)%2≠0 → outRef (9344+i.val)/2<1969 ∧ newAt (outRef (9344+i.val)/2)=(9344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg147 : ∀ i : Fin 64, outRef (9408+i.val)%2≠0 → outRef (9408+i.val)/2<1969 ∧ newAt (outRef (9408+i.val)/2)=(9408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg148 : ∀ i : Fin 64, outRef (9472+i.val)%2≠0 → outRef (9472+i.val)/2<1969 ∧ newAt (outRef (9472+i.val)/2)=(9472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg149 : ∀ i : Fin 64, outRef (9536+i.val)%2≠0 → outRef (9536+i.val)/2<1969 ∧ newAt (outRef (9536+i.val)/2)=(9536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg150 : ∀ i : Fin 64, outRef (9600+i.val)%2≠0 → outRef (9600+i.val)/2<1969 ∧ newAt (outRef (9600+i.val)/2)=(9600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg151 : ∀ i : Fin 64, outRef (9664+i.val)%2≠0 → outRef (9664+i.val)/2<1969 ∧ newAt (outRef (9664+i.val)/2)=(9664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg152 : ∀ i : Fin 64, outRef (9728+i.val)%2≠0 → outRef (9728+i.val)/2<1969 ∧ newAt (outRef (9728+i.val)/2)=(9728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg153 : ∀ i : Fin 64, outRef (9792+i.val)%2≠0 → outRef (9792+i.val)/2<1969 ∧ newAt (outRef (9792+i.val)/2)=(9792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg154 : ∀ i : Fin 64, outRef (9856+i.val)%2≠0 → outRef (9856+i.val)/2<1969 ∧ newAt (outRef (9856+i.val)/2)=(9856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg155 : ∀ i : Fin 64, outRef (9920+i.val)%2≠0 → outRef (9920+i.val)/2<1969 ∧ newAt (outRef (9920+i.val)/2)=(9920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg156 : ∀ i : Fin 49, outRef (9984+i.val)%2≠0 → outRef (9984+i.val)/2<1969 ∧ newAt (outRef (9984+i.val)/2)=(9984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<10033) : outRef i%2≠0 → outRef i/2<1969 ∧ newAt (outRef i/2)=i := by
  by_cases he0_78 : i<4992
  · by_cases he0_39 : i<2496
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
  · by_cases he78_117 : i<7488
    · by_cases he78_97 : i<6208
      · by_cases he78_87 : i<5568
        · by_cases he78_82 : i<5248
          · by_cases he78_80 : i<5120
            · by_cases he78_79 : i<5056
              · have h := routePg78 ⟨i-4992,by omega⟩
                rw [show 4992+(i-4992)=i by omega] at h
                exact h
              · have h := routePg79 ⟨i-5056,by omega⟩
                rw [show 5056+(i-5056)=i by omega] at h
                exact h
            · by_cases he80_81 : i<5184
              · have h := routePg80 ⟨i-5120,by omega⟩
                rw [show 5120+(i-5120)=i by omega] at h
                exact h
              · have h := routePg81 ⟨i-5184,by omega⟩
                rw [show 5184+(i-5184)=i by omega] at h
                exact h
          · by_cases he82_84 : i<5376
            · by_cases he82_83 : i<5312
              · have h := routePg82 ⟨i-5248,by omega⟩
                rw [show 5248+(i-5248)=i by omega] at h
                exact h
              · have h := routePg83 ⟨i-5312,by omega⟩
                rw [show 5312+(i-5312)=i by omega] at h
                exact h
            · by_cases he84_85 : i<5440
              · have h := routePg84 ⟨i-5376,by omega⟩
                rw [show 5376+(i-5376)=i by omega] at h
                exact h
              · by_cases he85_86 : i<5504
                · have h := routePg85 ⟨i-5440,by omega⟩
                  rw [show 5440+(i-5440)=i by omega] at h
                  exact h
                · have h := routePg86 ⟨i-5504,by omega⟩
                  rw [show 5504+(i-5504)=i by omega] at h
                  exact h
        · by_cases he87_92 : i<5888
          · by_cases he87_89 : i<5696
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
      · by_cases he97_107 : i<6848
        · by_cases he97_102 : i<6528
          · by_cases he97_99 : i<6336
            · by_cases he97_98 : i<6272
              · have h := routePg97 ⟨i-6208,by omega⟩
                rw [show 6208+(i-6208)=i by omega] at h
                exact h
              · have h := routePg98 ⟨i-6272,by omega⟩
                rw [show 6272+(i-6272)=i by omega] at h
                exact h
            · by_cases he99_100 : i<6400
              · have h := routePg99 ⟨i-6336,by omega⟩
                rw [show 6336+(i-6336)=i by omega] at h
                exact h
              · by_cases he100_101 : i<6464
                · have h := routePg100 ⟨i-6400,by omega⟩
                  rw [show 6400+(i-6400)=i by omega] at h
                  exact h
                · have h := routePg101 ⟨i-6464,by omega⟩
                  rw [show 6464+(i-6464)=i by omega] at h
                  exact h
          · by_cases he102_104 : i<6656
            · by_cases he102_103 : i<6592
              · have h := routePg102 ⟨i-6528,by omega⟩
                rw [show 6528+(i-6528)=i by omega] at h
                exact h
              · have h := routePg103 ⟨i-6592,by omega⟩
                rw [show 6592+(i-6592)=i by omega] at h
                exact h
            · by_cases he104_105 : i<6720
              · have h := routePg104 ⟨i-6656,by omega⟩
                rw [show 6656+(i-6656)=i by omega] at h
                exact h
              · by_cases he105_106 : i<6784
                · have h := routePg105 ⟨i-6720,by omega⟩
                  rw [show 6720+(i-6720)=i by omega] at h
                  exact h
                · have h := routePg106 ⟨i-6784,by omega⟩
                  rw [show 6784+(i-6784)=i by omega] at h
                  exact h
        · by_cases he107_112 : i<7168
          · by_cases he107_109 : i<6976
            · by_cases he107_108 : i<6912
              · have h := routePg107 ⟨i-6848,by omega⟩
                rw [show 6848+(i-6848)=i by omega] at h
                exact h
              · have h := routePg108 ⟨i-6912,by omega⟩
                rw [show 6912+(i-6912)=i by omega] at h
                exact h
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
          · by_cases he112_114 : i<7296
            · by_cases he112_113 : i<7232
              · have h := routePg112 ⟨i-7168,by omega⟩
                rw [show 7168+(i-7168)=i by omega] at h
                exact h
              · have h := routePg113 ⟨i-7232,by omega⟩
                rw [show 7232+(i-7232)=i by omega] at h
                exact h
            · by_cases he114_115 : i<7360
              · have h := routePg114 ⟨i-7296,by omega⟩
                rw [show 7296+(i-7296)=i by omega] at h
                exact h
              · by_cases he115_116 : i<7424
                · have h := routePg115 ⟨i-7360,by omega⟩
                  rw [show 7360+(i-7360)=i by omega] at h
                  exact h
                · have h := routePg116 ⟨i-7424,by omega⟩
                  rw [show 7424+(i-7424)=i by omega] at h
                  exact h
    · by_cases he117_137 : i<8768
      · by_cases he117_127 : i<8128
        · by_cases he117_122 : i<7808
          · by_cases he117_119 : i<7616
            · by_cases he117_118 : i<7552
              · have h := routePg117 ⟨i-7488,by omega⟩
                rw [show 7488+(i-7488)=i by omega] at h
                exact h
              · have h := routePg118 ⟨i-7552,by omega⟩
                rw [show 7552+(i-7552)=i by omega] at h
                exact h
            · by_cases he119_120 : i<7680
              · have h := routePg119 ⟨i-7616,by omega⟩
                rw [show 7616+(i-7616)=i by omega] at h
                exact h
              · by_cases he120_121 : i<7744
                · have h := routePg120 ⟨i-7680,by omega⟩
                  rw [show 7680+(i-7680)=i by omega] at h
                  exact h
                · have h := routePg121 ⟨i-7744,by omega⟩
                  rw [show 7744+(i-7744)=i by omega] at h
                  exact h
          · by_cases he122_124 : i<7936
            · by_cases he122_123 : i<7872
              · have h := routePg122 ⟨i-7808,by omega⟩
                rw [show 7808+(i-7808)=i by omega] at h
                exact h
              · have h := routePg123 ⟨i-7872,by omega⟩
                rw [show 7872+(i-7872)=i by omega] at h
                exact h
            · by_cases he124_125 : i<8000
              · have h := routePg124 ⟨i-7936,by omega⟩
                rw [show 7936+(i-7936)=i by omega] at h
                exact h
              · by_cases he125_126 : i<8064
                · have h := routePg125 ⟨i-8000,by omega⟩
                  rw [show 8000+(i-8000)=i by omega] at h
                  exact h
                · have h := routePg126 ⟨i-8064,by omega⟩
                  rw [show 8064+(i-8064)=i by omega] at h
                  exact h
        · by_cases he127_132 : i<8448
          · by_cases he127_129 : i<8256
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
          · by_cases he132_134 : i<8576
            · by_cases he132_133 : i<8512
              · have h := routePg132 ⟨i-8448,by omega⟩
                rw [show 8448+(i-8448)=i by omega] at h
                exact h
              · have h := routePg133 ⟨i-8512,by omega⟩
                rw [show 8512+(i-8512)=i by omega] at h
                exact h
            · by_cases he134_135 : i<8640
              · have h := routePg134 ⟨i-8576,by omega⟩
                rw [show 8576+(i-8576)=i by omega] at h
                exact h
              · by_cases he135_136 : i<8704
                · have h := routePg135 ⟨i-8640,by omega⟩
                  rw [show 8640+(i-8640)=i by omega] at h
                  exact h
                · have h := routePg136 ⟨i-8704,by omega⟩
                  rw [show 8704+(i-8704)=i by omega] at h
                  exact h
      · by_cases he137_147 : i<9408
        · by_cases he137_142 : i<9088
          · by_cases he137_139 : i<8896
            · by_cases he137_138 : i<8832
              · have h := routePg137 ⟨i-8768,by omega⟩
                rw [show 8768+(i-8768)=i by omega] at h
                exact h
              · have h := routePg138 ⟨i-8832,by omega⟩
                rw [show 8832+(i-8832)=i by omega] at h
                exact h
            · by_cases he139_140 : i<8960
              · have h := routePg139 ⟨i-8896,by omega⟩
                rw [show 8896+(i-8896)=i by omega] at h
                exact h
              · by_cases he140_141 : i<9024
                · have h := routePg140 ⟨i-8960,by omega⟩
                  rw [show 8960+(i-8960)=i by omega] at h
                  exact h
                · have h := routePg141 ⟨i-9024,by omega⟩
                  rw [show 9024+(i-9024)=i by omega] at h
                  exact h
          · by_cases he142_144 : i<9216
            · by_cases he142_143 : i<9152
              · have h := routePg142 ⟨i-9088,by omega⟩
                rw [show 9088+(i-9088)=i by omega] at h
                exact h
              · have h := routePg143 ⟨i-9152,by omega⟩
                rw [show 9152+(i-9152)=i by omega] at h
                exact h
            · by_cases he144_145 : i<9280
              · have h := routePg144 ⟨i-9216,by omega⟩
                rw [show 9216+(i-9216)=i by omega] at h
                exact h
              · by_cases he145_146 : i<9344
                · have h := routePg145 ⟨i-9280,by omega⟩
                  rw [show 9280+(i-9280)=i by omega] at h
                  exact h
                · have h := routePg146 ⟨i-9344,by omega⟩
                  rw [show 9344+(i-9344)=i by omega] at h
                  exact h
        · by_cases he147_152 : i<9728
          · by_cases he147_149 : i<9536
            · by_cases he147_148 : i<9472
              · have h := routePg147 ⟨i-9408,by omega⟩
                rw [show 9408+(i-9408)=i by omega] at h
                exact h
              · have h := routePg148 ⟨i-9472,by omega⟩
                rw [show 9472+(i-9472)=i by omega] at h
                exact h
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
          · by_cases he152_154 : i<9856
            · by_cases he152_153 : i<9792
              · have h := routePg152 ⟨i-9728,by omega⟩
                rw [show 9728+(i-9728)=i by omega] at h
                exact h
              · have h := routePg153 ⟨i-9792,by omega⟩
                rw [show 9792+(i-9792)=i by omega] at h
                exact h
            · by_cases he154_155 : i<9920
              · have h := routePg154 ⟨i-9856,by omega⟩
                rw [show 9856+(i-9856)=i by omega] at h
                exact h
              · by_cases he155_156 : i<9984
                · have h := routePg155 ⟨i-9920,by omega⟩
                  rw [show 9920+(i-9920)=i by omega] at h
                  exact h
                · have h := routePg156 ⟨i-9984,by omega⟩
                  rw [show 9984+(i-9984)=i by omega] at h
                  exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<10033 → wantedMask (newAt (0+i.val))=get4 s23 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<10033 → wantedMask (newAt (64+i.val))=get4 s23 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<10033 → wantedMask (newAt (128+i.val))=get4 s23 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<10033 → wantedMask (newAt (192+i.val))=get4 s23 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<10033 → wantedMask (newAt (256+i.val))=get4 s23 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<10033 → wantedMask (newAt (320+i.val))=get4 s23 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<10033 → wantedMask (newAt (384+i.val))=get4 s23 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<10033 → wantedMask (newAt (448+i.val))=get4 s23 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<10033 → wantedMask (newAt (512+i.val))=get4 s23 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<10033 → wantedMask (newAt (576+i.val))=get4 s23 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<10033 → wantedMask (newAt (640+i.val))=get4 s23 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<10033 → wantedMask (newAt (704+i.val))=get4 s23 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<10033 → wantedMask (newAt (768+i.val))=get4 s23 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<10033 → wantedMask (newAt (832+i.val))=get4 s23 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<10033 → wantedMask (newAt (896+i.val))=get4 s23 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<10033 → wantedMask (newAt (960+i.val))=get4 s23 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<10033 → wantedMask (newAt (1024+i.val))=get4 s23 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<10033 → wantedMask (newAt (1088+i.val))=get4 s23 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<10033 → wantedMask (newAt (1152+i.val))=get4 s23 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<10033 → wantedMask (newAt (1216+i.val))=get4 s23 (1216+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<10033 → wantedMask (newAt (1280+i.val))=get4 s23 (1280+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val)<10033 → wantedMask (newAt (1344+i.val))=get4 s23 (1344+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val)<10033 → wantedMask (newAt (1408+i.val))=get4 s23 (1408+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val)<10033 → wantedMask (newAt (1472+i.val))=get4 s23 (1472+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 64, newAt (1536+i.val)<10033 → wantedMask (newAt (1536+i.val))=get4 s23 (1536+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg25 : ∀ i : Fin 64, newAt (1600+i.val)<10033 → wantedMask (newAt (1600+i.val))=get4 s23 (1600+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg26 : ∀ i : Fin 64, newAt (1664+i.val)<10033 → wantedMask (newAt (1664+i.val))=get4 s23 (1664+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg27 : ∀ i : Fin 64, newAt (1728+i.val)<10033 → wantedMask (newAt (1728+i.val))=get4 s23 (1728+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg28 : ∀ i : Fin 64, newAt (1792+i.val)<10033 → wantedMask (newAt (1792+i.val))=get4 s23 (1792+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg29 : ∀ i : Fin 64, newAt (1856+i.val)<10033 → wantedMask (newAt (1856+i.val))=get4 s23 (1856+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg30 : ∀ i : Fin 49, newAt (1920+i.val)<10033 → wantedMask (newAt (1920+i.val))=get4 s23 (1920+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1969) : newAt i<10033 → wantedMask (newAt i)=get4 s23 i := by
  by_cases he0_15 : i<960
  · by_cases he0_7 : i<448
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
    · by_cases he7_11 : i<704
      · by_cases he7_9 : i<576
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
          · have h := newPg10 ⟨i-640,by omega⟩
            rw [show 640+(i-640)=i by omega] at h
            exact h
      · by_cases he11_13 : i<832
        · by_cases he11_12 : i<768
          · have h := newPg11 ⟨i-704,by omega⟩
            rw [show 704+(i-704)=i by omega] at h
            exact h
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
  · by_cases he15_23 : i<1472
    · by_cases he15_19 : i<1216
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
          · have h := newPg18 ⟨i-1152,by omega⟩
            rw [show 1152+(i-1152)=i by omega] at h
            exact h
      · by_cases he19_21 : i<1344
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
          · have h := newPg22 ⟨i-1408,by omega⟩
            rw [show 1408+(i-1408)=i by omega] at h
            exact h
    · by_cases he23_27 : i<1728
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
      · by_cases he27_29 : i<1856
        · by_cases he27_28 : i<1792
          · have h := newPg27 ⟨i-1728,by omega⟩
            rw [show 1728+(i-1728)=i by omega] at h
            exact h
          · have h := newPg28 ⟨i-1792,by omega⟩
            rw [show 1792+(i-1792)=i by omega] at h
            exact h
        · by_cases he29_30 : i<1920
          · have h := newPg29 ⟨i-1856,by omega⟩
            rw [show 1856+(i-1856)=i by omega] at h
            exact h
          · have h := newPg30 ⟨i-1920,by omega⟩
            rw [show 1920+(i-1920)=i by omega] at h
            exact h

end C6NextNew
open Replay ReplayFast C6NextNew
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
