import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
  let v : Nat := (if page < 11 then (if page < 5 then (if page < 2 then (if page < 1 then 0x2b7cad52af8aa62b50abd2a943b315343b22b4cabc2a903971838acb2aecab32a8caba2a8816e05b457d05b016b05a857b2ae412e150012c14f454c15285492ac0aad2a8025f2a7c4050594164100c4020eb81270ec03ac0eac396097825209441b106c01af053414b05281490494124 else 0x2bbcac2190c644191473f1d04aeb2b60ad02b04aaf2aa45e017a470c17785ea1c3470b167c5a8169879315c4ad72b3cac02aa0ae6127c4a9126c4aa12744a810e043b10dc6da10e86d80fb073b1ad831b0c3c6d50c443101bec30c0c34abf09386c61a3c266098cac51a5869303d868a) else (if page < 3 then 0x154054212b843d10343b70c7c26906f0135285ca802874a7f287ca812a3ca7727789dd2a489cd26ac9a929f4a7b24b4a581a986a51aa486d21b06a41aa06a724249b526d09b3217c99124ec9042154903220483e20ec83a2bc4aee2ba4ada2b10aab2bb4ad92b44ac319b465a197465e else (if page < 4 then 0xae82b50ac82a90a9c2a60a7c29e0a682990a4c2920a442900a3c28e0a2028209f027b09e827909e027709d827509d0271029009a0264098025c0960248091021c0831f5c7c81efc7b11e747991e5c7911e407791d747541d387451d0871f1af468419bc65f1924611182c5eb16a4583 else 0x155852b14a852714985241488521148051f14605171458515145050e143450c142c5091420507141841d105841510503c30f083820e0437f0df83770dd83750dd036f0db836d0dac36a0d943640d8c3620d843600d7435c0d6c35a0d643580d543540d4c3520ce43380cdc3360b002bd))) else (if page < 8 then (if page < 6 then 0x1b086bf04cc6b804c068d1a2c68902a00a61cac09d1b706d7027051c142850514103690cc832e0cb416f0598151053c14c03d0090020407401c834f05a0161038008f0200b082c147631d8472a1bb46eb1ba06e31b8864f193064b189862317005bf16e05ae164858d16245881564557 else (if page < 7 then 0x28fca3e29cca3d29d088628e4a3828dc862215084a210483c18407b71ed47b41608581160054f1a846a0153869f15047811dfc53114bc52e1e3852d1e0077e103040b1d243b60ed069d1a6c3b51cf069a0e6072d1c9c7260e1c37d1d3037c1cf437b1cb01bb06e86db06e46d61b501b8 else 0x185459500646ac00103120c942280f2419c24d0671243c67419f01a806740d225c47851cb85321cd07040a946b4180878d021007809a091025ec267029c09e15104e302800121a709ba26e4a9326e0a602a44a90267099e2908a412900a8b2a3094024fca7e297c93e29f0a5e29e8919)) else (if page < 9 then 0xbe856b15947741f147d0194c7751eb83000c2096d2610a0d27c05e605dc178066c2261be8444079c1a11bf4324017000613f8054001432a01b806b01a4010003c00b002800900203bc10844220f403d11f507cf1ce07391d18b071abcb011734aff1578afe2bf4afc1f107711dc86f6 else (if page < 10 then 0x23a8605181060a23c49a5268c9bf23b09d3274848f1a0860619a494927c49c3271094c2714a13248898326147af1dcc7ad257498627c8a2219544941dd86c816606190f8862a12383e3175448c173c94825288d92514a00275094725688e728089d5285096216685960bec599165c56a else 0xac5ca15e88ab15e05730e306c70fc46f91354b020e3812321c84a11eec89322dc3ee2c247680ba04a70fd80f91394996136c05602c08fd1e9839b1bf020913e4672276c89706185d8012c8fa061c5f700f022908bc2d9071c7d902541f1249442c10c843319b863f19209a627e88e8)))) else (if page < 17 then (if page < 14 then (if page < 12 then 0x27801a0095c19325bc8c005f411013801be1c604a6079473619042e91a50b031a447331e187201b845cc18505031574594154472518806281944b061c840ad0558158139ca1c1c7468c07a82481f0c3c61290a2501c033b0224a2f22fc5020c9c30a1b10182190849712584ab0d28716 else (if page < 13 then 0x1f4c17f237470923541da1a385db108c53309ac7081cc45c91de869923300001df077b09b48cf27a0a64298c97523dc3730ff839e044437a0d3004d008c878222c8d013d04f800444f513d859321986f41f686cd240858b219c045124803f128c65802ac1ff02180fc277c094026c1a3 else 0x288097c29a4956226c98c2228a0924dc8fe225487621f487921c493324d49b122cc22403f8a2d28b88c527bc97f25e88d11ff49ce25f89cb2a0c938224486f22b42600954a61240498f2a5c65c0c6842801f471b00a013118c47b00e2c7ce137889e19d420e083c3d4181c72f1ee4389)) else (if page < 15 then 0x1a146f318a46522c000a1290c536073823b08d8100063c18d063846017f01a4180c5790fe43f8198c7500e4419219f46780ff43fb067c19e06885390ea039019e45fd17f86011c7022308b40fd05e4101042c4dd13844e607881e307c814107d41c2087c07b289ca2823188c323fca21 else (if page < 16 then 0x22f89eb12786ce1d646350b3831619b04ad02ec13d14f841c188855803040ae04dc8c902f40be21300882858a2a285451323604270c742be1da452c23c888e23048bb26007580f3c7301df48342844253275c8d623947cd29d49c027dc7ba0e2838d131c4c5130c4c212f44c01a1ca33 else 0x77c02d0628424056c23306fc53a07701ed0ffc23019dc39f0c545a30fbc5da12181590bac953252c12f19c0970175c17b0654a6a17186760b4417008941460ea41450b2c31308b82dc25d863309281ee28f035621342ea144409328b03e5198423525e03da218ca2b286c8420d44435))) else (if page < 20 then (if page < 18 then 0x1fc88a02288858216881429188f42290a4a23cca4e292c9bc075831918201d50d202420e7431413dc26c1ab804004185f007b049300d82410510041079823a07d019400a4031076018b048823801d4155085449a081c03e01cc17e054c4b201f07d5133415c05f0638085c19a072c510 else (if page < 19 then 0xebca301ea01b2223c7ef0de48f520ac81a0c707aa25cc9c61f747e61b3082f1f807fb1f7c7fa1b409e320a8972228c7f32298a49271ca531fac801227c83320c8a471b808151fc07ff209c80020907f420d89c91fc47ed208c8221ff87ee228482520989c81f9489d05d0a482040811 else 0x12b002701383f005501570fcc8120c987cb23080b802e43a0097401702d43781494349121c3f40ca07e701fc9dc043c707254005113cc4950b9473701546e61bb01de1e1059b0d7c3860d7869e04e002f14a418122f40220c183012c1003508208940e3c0ac1b3c1cc0b0c81b1fa092e)) else (if page < 21 then 0xe207921e207b21f047321e8079f1ecca652998a6729a096c2a24a7008502020428109279c6ff254802e1ba48061de06a31b946ee1b907e9289095112644cf18843eb154821028042f11aac7e116d470624287fc1bdc89a0e4c84321f08dc1ac42ef24803d20b685e1011c1982794a6d else (if page < 22 then 0xc5c1fa12800ed201480b1ba803a1dc00331bc89770bb44d800d09a709bca3119ec56815540581e947d62c287770f7c0a202387a701688b6106c8e61a88a340c782c61dbc7a226249881eb09ca23e453426909c114c07101e907ca26a05ff18005e20b4c2d50b50003279876b22e8787 else 0xb0b12004820b784830b8c0b713f09ea01402e11c3c3d61db81d00da02e00bfc34e01f82060a344881da85f10bb02e600080b308ac2df02c801323c040712048ed02d0076085826e00580770bdc3bd0b3c02c21a8535078092a)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 11 then (if page < 5 then (if page < 2 then (if page < 1 then 0x1d47a302b443d28b891d0ab4018016448328b801b19dc4240af4a2e28b8a2e28b8a2e28b893e1048a2e1ac0787014c30c152800002ac1a01d748b624700a7015004f245c0ac196043b25680a21f840a106941b709440a60e6438810e40a00e682ae1e1443a210c4882118771065c417 else 0x28b8a2e28b8a2e28b804e0a98a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b80250ab0a2e28b8a2e28b8a2e28b8a2e28b831f28b8a2e28b8a2e1b3c09228b8a2e28b807728b83921b64a2e28b8695152c01928b8a2e000ca2e0ae82bc28b883e28b80ae28b8a2e28b8413) else (if page < 3 then 0x28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e0a9484128b8a2e28b8a2e004ca2e28b8a2e28b807428b8a2e28b88ef28b8a2e28b8a2e28b8a2e28b8a2e253ca2e28b8a2e1e80a2e28b828628b84ce28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e else (if page < 4 then 0x28b8a2e28b8a2e28b8a2e28b8a2e0a88a2e28b8a2e28b8a2e28b8a2e1c2ca2e28b8a2e28b8a2e28b8a2e0814a2e28b819128b8a2e28b8a2e28b82ca28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e else 0x28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e))) else (if page < 8 then (if page < 6 then 0x28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e else (if page < 7 then 0x28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e else 0x28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e)) else (if page < 9 then 0x28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e0830a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e else (if page < 10 then 0x28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e else 0x28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e)))) else (if page < 17 then (if page < 14 then (if page < 12 then 0x28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e else (if page < 13 then 0x28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e else 0x28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e)) else (if page < 15 then 0x28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e else (if page < 16 then 0x28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e else 0x28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e))) else (if page < 20 then (if page < 18 then 0x28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e else (if page < 19 then 0x28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e else 0x28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e)) else (if page < 21 then 0x28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e else (if page < 22 then 0x28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e else 0x28b800228b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e28b8a2e)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 11 then (if page < 5 then (if page < 2 then (if page < 1 then (0x2761379d84be7611f9d84466e12f9b847e6e111ee03901b805fb80e406e027e406e02700bcd425f3508fcd4223c80d404a015ec06e035019cbc25b2f08fcbc23b2f088cb423f2d088eb01d80ac017ac05e02b005eb01d80bc057d80bc05600bec05a02b005de02d015802fb01780b40572908fe901c80a4013a4072029012f202901280279014809c04b9c06e02f013e701780a404fb80bc0520278f84763e1198f8446f80fc03e00f8e8446d80ec03e01bb601f00d802fb00f806c0176c03e01d00df601f00e806ec80e4032017e4032017004d701b807c02f5c03e01900bee01f00c805f500e806402b3c05e01f007cf00f804401f7807c02200f9a02d00880366807402200db403a011006da01d006802e6804401a00bb402200d005f402200d005c900c804401348064022009,0x972095c09460930091a090408ee08d808aa087c084f08390823080d07e007b3079d07870771075b0745072f070106d306a50678064b061e05f105db05ad057f0552052504f704c9049c04860470045a042c041603e803ba038d035f0332030402d702a9027b024e022101f301c50198016a013c010f00e200b40087005b002d0000) else (0xbc85c6f211ff206902c80e7c81dc0b2039f207703480e7f81dc0ce057fe07903b815ee2161b884bee212db8847ee2119b88447f81bc09e02ffe06f03580bff81bc0d604fe206f02780bff81c40de02ffe071037813f881bc0d604fe206d02680b7e81c40da02de206d03580b7e81c40da06bf207103480a6c212fb084b6c211fb08446be147fe05f027807ff817c0b601fbe05b027807ff81840be01fc205f027807f0817c0b601ffa05d0268077e81840ba01dc205d0268077e81840ba04dc205d02d8077081740b604df206102c8067c81840b2057c205902b8127881840a2011e20510268047881840a204de205102780470814409e011e2061028813e8813c092011a204f02680469e11fa703380dc05e028013c09400ecf02f813c0977c09e04b023e7814409e00fa204f023803e96125c7033813c08f8e057027811f1c092047003e3815c092047,0xa540a3e0a2809fa09cc099e09700942092c0916090008ea08d408be089008620834080607d807aa077c074e072006f206c406960680066a0654063e062805fa05cc059e05700542051404e604b8048a045c042e040003d203a403760348031a02ec02be029002620234020601f0018c015d012f010000d200bc008d005e002f0000)) else (if page < 3 then (0x29c04f4a0259f00fce80766c0372e01791008c7803e3401b12009fb075836c177fe0fb075836ff41f60eb05dfe83ec1d60dbff07e83ec177fe0fd07d836fe41ee0f5074ff83e41ee0d7ff07783ac15fe20ef07582bffc1e20ef075fe83b41d60adf90748324153d20e706482a7fc1c20df06dfe83841ba0dbf90708364133f20e106c83279c18e087023eb831c10e047e706b831c08fce0cf063821f5c19e0c7043e4831c10e047e7064831c08fae0c9063811fd416a0a504af582ec15e0abeb05d82b4157d60af05682aedc1520a7043da82b41520a5db05d8274137b20b904c82575c16e097043da8274132095c9054824411392099044821f24122089043d48244112087bf85c6fe161bf853efe12fbf847efe111be8586fa12fbe84b6fa11ffa07b03680f7f81ec0b603bfe07b03580eff81f40f603b,0x9be09a90994097f096a09550940092b0916090108ec08bd088e085f0830080107d207a307740745071606e706b80689065a062b05fc05cd059e056f0540051104e204b304840455042603f703c80399036a033b030c02dd02ae027f0250022101f201c30194017e01680152013c0126011000fa00e400ce00b8008a005c002e0000) else (if page < 4 then (0x1e00900380194021e00e004801c00c0010f004801c00aa010e005d02400c003a0087802d812007001b00438016c09003000d8021e00ac04801c0058010e005602400c002c0087802a012007001400438015009003000a00219c090027008c0217409001d008c0216c09001b008c0215c090017008c02158090016008c02150090014008c021e009c04801c0038010f004c02400e00180087802400e0013008480194026010e00480180026010ce0480138026010ba04800e8026010b604800d8026010ae04800b8026010ac04800b0026010a804800a00260109c0480070026010ce039813800be00ba03800e800bc00ba03000e800b9c0ba02700e800be00b603800d800bc00b603000d800bc00ac03000b000bc00a803000a000b9c09c027007000b3007300c0017fc0fff607bf703bf881c7bc0dfda06deb035f481a79c0cfc2061df02fee81776c0b7b2059d702be88147240937e03fbd01edd80eee407366033b1018d780beb405b5602b,0xb650b290ae00aa40a5b0a1209c90980093708ee08a50869082d07f107b50779073d06f406ab066f0640060405c8058c0550051404d8049c0460043103f503b9037d0341030502c9028d02510222020d01f801e301ce01b901a4018f017a01650150013b0126011100fc00e700d200bd00a80093007e00690054003f002a00150000) else (0x3801740a803000e8051e007002a808f800c0055011f803380e004e011f003380c004e011e7015409c023ba02a80e80479c0ba02700e8047f80b603e00d8047c00b603000d8047e00ae03800b8047c00ae03000b80479c0ae02700b8047740ae01d00b80476c0ae01b00b80479c0ac02700b0047740ac01d00b00476c0ac01b00b00475c0ac01700b0047c00a803000a0047740a801d00a00476c0a801b00a00475c0a801700a0047e00e004e01c00c001cce04e013804601cb604e00d804601cae04e00b804601cba04c00e8046018ae04c00b8046018f00380194027fc0e003f0180027e00e00380180027c0065030004ff819c07e027004fe019c078027004f380ca04e009f003380c004e009f802e80e003a009f002e80c003a009e702e809c03a009f802d80e0036009f002d80c0036009f802b80e002e009d7019405c013e0057018005c013ce057013805c013ba05700e805c013b605700d805c013fe05601f8058013f005601c0058013e00560180058013ba05600e8058013b605600d8058013ae05600b8058013f005401c0050013e00540180050013ba05400e8050013b605400d80500139c03280700279c09c02700700277409c01d00700276c09c01b0070027fc09003f01cc021f80f004801f00e0010,0xeb20e690e3a0e0b0dcf0d930d640d350cf90cbd0c810c450c090bcd0b910b550b190add0aa10a650a2909ed09b10975092c08f008b40878083c080007d107950759072a06ee06b206830647060b05cf05930557051b04df04b00474043803fc03c003840348030c02d002940258021c01e001a40168013900fd00c1008500490000)))) else (if page < 8 then (if page < 6 then (0x2e81340974a06501a80b404e026012ec8124013a40b204992047004e9024811ec812408f44092047ca005aa005ca0559a005ca04daa04d92005cc0475808e7011ca023cc027b009dc0275009cb015802eb00d802e5803401758034017b006802e3809c00f28016a005d002c80163009c600b9802e60078c00b3002f02377ec4358fe03c01c007c0380183c01c00730380183f81c007e0300157c019c070032813b8019c073030013b8019c065030013bc019c07002a813b8019c06002a813bc017407303800ebc01c00ba0380180075c00ba0328180075e00b603981c006de00e005b01c00c0036fc07802b80f80700177802b80e607001778038015c07003000bb801740ae03000e805dfc0ac03f01cc059e00e005601c00c002ce005d02b00c003a0167002d815806001b00b3c01c00a80380180051e00ba05401c0074028,0x9fa09d9098209610940091f08fe08dd08bc08a808940880086c085808440830081d080a07f707e407d107bf07ad079b077a075a0739071906fa06d906c606b406a30692067f066c065a064806350623060b05f305aa056e053204f604ba047e0442040603ca03810345030902c00277023b01f201a9016d012400db009200490000) else (if page < 7 then (0xf706b831f7c1ae0c7f706c835f641ae0c7db06be4831c113d20c9063ec832418fa20c9063e3829c10f4e097043e3823c10f8e089043cb822410fcc067ec0e7dc0e7d40e7ec0d602bde06b015ed03580afb819c04fdc0ce047de067023e9033809f4819c08f9404bb40cba40cbcc047ac0479c047cc0cf94047ac0cb9c0cbec0b601bba05b00dfb02e816fb815c02f5c08e017ee057023df02b811ec815c02fdc0b2057b2057023d500af502add02ad902af3009db009f302dd7009db02bd5009f302aed0268036e813401bb40ba04da204d006ed0288136e814409b3409600d,0x6fc06da06b806960674065f063d061b05f905d705b505930571054f052d0519050504f104dd04bc049b047a04590438041703f603d503c103ad039903850371035d034903350321030d02ec02cb02aa0289026802470226020501e401c301af019b01870173015f014b01370123010f00fb00e700c600a500840063004200210000) else (0xc400b401a5f805600b2aa021800c004d3404c0246402a0130090022009002800c004d340510278047f81f40f606603201580a80220094b80dc03e01800bc04c00eba00ba04c00e80312c01e00c005a02300675836c17c0bc05d82a81357e04001fc0e604f01f7b02f81700b7053025afc08003f81e80ec05701f5f810007f039817807d2c03280f006002d0064b00d8030016808c0191002380c0040011006001e000e106e035c18e0a0d34065d34055aa8023ddc6c502d015b7817c09f6809001a0043881440937004001c40dc0650187f037819ee80260030005f002ef027803fd817c0b805b82c812d0007083781b00d00505f027803f901a80cc05a02b0017901a80cc05602700166c07601f00e006e03201358010006102f01700a0020e7067015809c005aa800a00300133815c08ff60eb055f783ac157f60ef075f683ac157da0eb065fd83b41d7de0ed075f3831c14fee0e7053fb839c18fde0e7063f4839c18fee0e9073f5839fec1b609bdf06d826fec1be0dbdf06d832f741b609bfb06e836f741b60cbdf06e836f5c18e097,0xc8c0c670c420c100beb0b7c0b4a0adb0a840a4509fb09a5095b091208bb0871082707dd0786073c0724070c06f406c206a106720651060705e605b405a30582053904ef04ce0486043e03e7039003540322030102df02bd029b027902570235021301f101cf01ad018b016901470132011000ee00cc00aa00880066004400220000))) else (if page < 9 then (0x310148047c80e4053880bc05302079030c081f40f30207f03efd01e80ee040fa0618103e81c710178047880c40230005f02f01700b00505c8286fc173720b1ed617e07f01d80dc06102f00be20050014808002200e0064400a002f010004401c00c9601b005e02d01180325c03b01780b404c00ebe051027dd004f008803d1e02f00f804001f00b003a5806b01e00c005a0240066f028813f901a80cc06402d01580a80220097203501980c80540260120044004e406a033019004401200500180092703901a80cc0640117203201680ac0540260120024004e405a02b015004401200500180090903901680ac0540095740c8054026012000947032015009804800245c0c805402601200097701100480140060025a404401200500180092b011004801400600249c04401200500180091b011004801400600243404401200500180096a013809800e0062d415fc13801cb4c09c00e5a82bf8260031698130018ed60fe03f76b07e01f3771b141ac056dd80d602b6ee36283680b5bb0d8ba68190048d34673c400ae0176202fcdf805400a2fc1746e816a6d315ffb583e00f1c08dda0e00306ef0700183581a6c19c04e,0xd860d660d450d250d030ce10cbf0c9e0c7c0c5a0c3a0c190bcf0bba0ba50b900b2a0ad30a7c0a3209e809c70995093e08e708c6085707e80779072f06c00651060705bd0573052904df0495044b040103b7036d032e02fc02d702a50280025b0236020401df01ad0195017001580133011b00f600de00c600ae0089005700320000) else (if page < 10 then (0x1620ad048fa031e406302031f10588247c41620a9b105782a6c415e0adb10578246fc16e0aff105882bff01d807e0407ff80c7f01ede82d413b7a0b1bd05a82b6f41760adfd05e8277f417a0adfd05e82ee8413a099b1050de8286040fe071810388186040f2071bf057827efc1437e0b1bf05eff01f80eff80fc03f0207f030e7832c09e04bf406a02df4076035e406e019f203901bfe03700ff901c8067f80fc05ff80bc03fc406202fbd0568276f417609da104e82468413e09dbf05d82defc1760afe105082778414209fe10508247fc17e0b7ff05f82bffc17e0bbff05f827fe80f405b880bc05b880b4023e80ec05bc406202de406e029,0x7cd07ab079807850770074e072c070a06e806c606a406820662064d063a0627060505f005ce05ac058a056805460524050f04fa04d804b604940472045d04480433041203f103cf03a0038003600340031f02ff02de02bd029d027c025a0238021601f401d201b0018e016c014a0128010600e400c200a100810061004100200000) else (0x57e08802400e204f018008001c00c00262005d82b405d3a03980f807803b01564831c17e0910474e80b603e01e00ec06402a96019407803001680ab771a6c027bc09e04b8f017809e02f010007c035bb009d6003e81840bc05002680836219cf771b140274e037017809e04a0248038013a00bf0488238111bb8d8a05f027807f771b140e7b80bb050027413408cd706382f814009f0474e807c03b0118074035d00e07b141fc0e003f01822004f02480a403e011be05700fce807c03c01d808c0355c08e007b002000c205e02a8083b817c0b005782a814d6003081780aa0500105a604e021c03e01b0026502d015802400a0036e02f014009d04d0253f81e007e0384600b00490148080032016d34061028813e3c05e02d80ec04001f0074e015809a022ed617e07f03e00e604f01f4001e20ee074034015f780b005682a814808c88013c09a02f0100044019dac2fc0fe03b01b80c204f017d7e0480040009e20ee074038412310028013c05e0200088032e007f038819409e030aa812e08f01b80bc030017808003e00e0024b80fe06e01800bc04c00e9701fc0dc03001780a801d1c02a80b403a01188014005a01d008803bb583f81f00819a00ec06e035002c0017807c03c01c00c004001f00d003ae416a099f405a01df407601dfa03d00ec080f7d01cc080e6e416e0a9f905c82d6c4152091,0xfb30f330f010eb70e7b0e240dda0db50d940d3d0d250cce0cb60c910c2d0bf10bb20b8d0b440afb0ab10a990a5a0a1009ef09a50984093a08f108a7085b081307ca079b0744071206bb068c063305e905a0054904e304b10475041e03d4034702f00299025c021201e001a30126010400e400c400a3008e007b0066004400220000))))) else (if page < 17 then (if page < 14 then (if page < 12 then (0x2000f1077032418e0b0bf012c05600ec06002a0120032b809e02200f804801f1c02a808003a01a0064001c20d7068031c141dc0be05802bc14c08eafc11007802a012007102780c0040012007003220090038818409e01f0088022c007103081780b00500104780fe05e00f805802200ebf838010007103701b00c205e02c0142c008003081700b605000fc780bc02f010007c02c00ef0073036c19c070033015ae007103701a00a00398003881b80a004f02680b403e011ddc673064016809e047dd869bd88059026011f5883ac1ac06602d015b6201975881680ac054d880ce02a013afc82b805d7e4168034b52022ba20a80145d105600b2b015002c0146c434d8152e816c03a01b62105b00db1082e8075bb8d63ac41ac05602a6c4002dd01f40f406102f014007c03b018007c02200e005dd01e80c205e01f00f007602f00f8038017b102c007103081780b00208003fc1dc0eb06f02ef621a680e2051ce049023e2108f02e816c03e010007c03a0190075f909702e815c07103701ac07c00eed610007b03a01b00b803c5d0057026005c018bf02000fe07a037013c03f0007f83e81ce0c705f6c42aa03380a80048e017007802000e804e3805c01e008003a0058003fc1f40f607702fbac17c0b0057829811d740b4e022ba012e03f81b806002f013004b1002ec062011a204f025c700aa03c00e80440197003881b80d805001cd8012207103081580a004f026807ec0080030815c0a004700feee36281fc0be01f8f017807c02000f804f7719cc19c04f,0x11a2115810f210a9105f10150fcc0f320ece0e770e200da20d4b0cf40c9e0c540be40b980b800b4e0b020aea0ab80a860a610a3c0a2409ff09da09ab098609570932090d08f508c308ab0807077d072406da06a8068706070594053b04fc04a5045b041c03d20388033e02f502d0026a0238021701cd0183011200bb007c00320000) else (if page < 13 then (0xed60f6077037814207eee06f035c19e0b0050024402000ccf0580274123d08e0607f037819009f9e0b004c8247a11c0c29c071032017809e04a023004401dd08e060c7035012408fd08e0606f032013c05f74013801cafc023afc0cf05f8230024010e8470303881bc0c804fd8a0e606b01c80cc06402d015b1003b819e0be05802a805dd08e0606a0330193a11b141c00c703301900c0056023e7824411f5f8aaa012e8470307501a80c9d08e060e60330192bf0240024010cf057823e000f107703a019e0b0f1068833f841a20cfff070837019e0a0d10678247c00e004e024004fb59d08e0617009d03fc1f60f005d02000e2064028013c07c03b019006bb59d08e060ff07d83c0174071032014009e03b019008003e01a00b5a608c02600b0020009802339833809e0138f01fc0bc02000f804f1c13c08703f81c409e04c011007c03401100273036c19c09c043013804400a0026c02e014009904b0222000f006b83381940bd056824011900078035c1a20ce05002433812202c0116ee34d955419005a027811c045a80cc064026012004400a0030013381900ac016008bc419c02c0117883ac19c0ad04880b3c41d60c705782b410f9cc19c0c802776b07f03f0103bb81ac0ce0270132d0130095d6067032015804e01677031c17c0b0057821eaa04b80dc06701f00bc05a00e0026ef07001fc0f406e02f01700b003e00feee362955023c09e02f00f806e02000f80380097e03f81f40f406e027807efc07f03d01c40bc04f01dd700178010006102f016c0a003e01e00e006002000f803b901680ac03a00e006c00b10017808002200e0060022000f1075832418e0b0bf012c05601f40e2030002cd016807301e0016fc04b015803b01800bc04800c,0x140013b41344131512c9129a120d11c111751150113810ec10a0103a0fe10fa20f2f0f0d0ee80ea90e6a0e380e160dcc0daa0d880d4c0d2a0cee0c060b2b0ad20aa00a5609bf094f09060895083e080f07a9073a06fe06cf0686063d060b05d9059a0578052f04e6047303f30359030202ab029601f2019d014600fc00a300660000) else (0x10007e83e81d80dc05e4001c20de06e03401410007083781b80d80687f03801be0d6067027bb01780b005682a8119d00b805802a414c0a4d0058028012208e0464001f20f40740360171f40de06e036c19409abc05c02d41640a404a6e02f014009d04d0232e014009904b0250111d00b805802a414c088b805802a414c0a40446802c01400910470222f81780bb05902a8135f40be05e02ec15409afa07703b01d60ca0556f02f814009f04d023a5c06e01780a804c00e88014002200e0060022000ff07b03b81bc0be8003fc1f40ee06f02fbb817c0b005782a811d0007883b81d80d00584001c20de06e03601410007083701b00d00507803801a20ce06402433815c09e048023c10dfc0f0077839819c0aef107083701ae0a0fd07583841b60adff07d03d81dc0deda05d027813809bdc04e826812808cd00488238118088de04f826812c08eaa804f00f803eaa00bc02200fff07d83dc1973809804ad602a014bf80f807af6b0bf03f00fe06e02f00eec008003081780b0050008df809602b009a03c01780a804801d880140022005b801c40dc06503081433813c08703f81c40a004f026008803e0110058012aa021808e009e806ee33985f810007f02f013c07c037fc05f82040e3bb8b4e013e060fc03e70237685801c005e02e01600a0020d0054828012208e046f4233985f810007f03c81b80d405e02d00fa7810007f03701780ba05b02780f804001f0076ee362847813c07b03b817807c02000f803b7705801c009c04001840bc050011008003a019e005702b0150060018eee3628157771a6c0e742013,0x1251120711bd1173112a10e11098104f10050fbc0f730f2a0ee10e980e4f0e060dbd0d740d2b0ce20c980c4e0c040bba0b710b270add0a930a4a0a0109b8097c0940090408c8088c0850081407e207b00781075f073d071b06c2066b05f805c8057e04da04a8042803f903d403af033c02f3026601cf014200a8005f003a00150000))) else (if page < 15 then (0x13808d8c04ece40b601b67205d00eb391887800c004e002ed833c1960c89401a006e030014809804910024811c060020008803a5c06702380f806002f0074b80dc06b01f00bc05a00e88013c06002000880300111c02e00f004001d00a00323803c01000740340140064700b802000e806802800caf01800be05a02b013803d7003881b80d806802800c25806c01e00c005a02a0065c010007103701b00d00309d01e807c03c01d80c80553a03d00f8076032015006a7403e01e00ec06402a00d5f010007d03a01b00b803cbe02000fa07a03a01b00b91c02e00f004001d00d00523805c01e008003a01a0065f810007f03d01d80bc03ebf02000fe076037017807d3a03d00f807803b019006a7407a01f00f007602a00d4b00d803001680a804800c9600f006002d01500900192c03600f006002d01200325806c01e00c005a02a0124d80ec03e01c00dc0640168c016007002000c80580297e04001fc0f406e02f00fae008003881b00d00500185c010007103701a00a0030b802000e206e03601400617004001c40dc06c03401425c03e01800bc0540260074b80dc03e01800bc05400e8800c004001100700300111002800c0040011007003220050018008002200c0044400a0030010004401c008b001840bc05c02c01400416004001840bc0580280082c008003081780b805801047807c02000f806802c00e8f017804001f00d005801d1e02f00f804001f00d003a5406a01d00b805600a8f017807601f00e803a20050014806402200e9700f806002f011803a200f005400800220058003fc1d60db06782fbfc1fa0eb06f033c17dce0c705f02c015e08eee07382f815e0a90477a02f01700b50520252000fd07d03d01b80bc,0x13b513a1138c13671342132a12fb12cc1275121e11c71170111910c2106b10140fbd0f660f0f0eb80e610e0a0db30d5c0d050cae0c570c000ba90b520afb0aa40a4d09f6099f094808f1089a084307ec0795073e06e70690063905e2058b053404dd0486042f03d80381032a02e00296024c020201b8016e012500dc0093004a0000) else (if page < 16 then (0x1d60be05782b414c08e8003c41dc0ec06782c36283f80c805f027807eb807c03001740b404cbf01fc0f4076037017af007f03c81a00b00378f01fc09e01f00d0046e007f03881b009e011bf01fc0ec06e02f00f6fc07f03b01b80c201f8b015806c01800b801a3405a01d007003600a9202900c80340140096b807c02e816809801cbb01e00ee06602b00dad00780348198090028a301980ac04e024001a10048014006001200686013005801c006802bb81bc0d0065031811d2603300b80500270034980cc036014009c00da00a9050024410f7807601f00e8016000ff07d833c1770007f83e819e0beff078836c19e0bb9601f40e202d011e782c014009d048da02b013404401db801c40ca061008f4107802400e0010e820fe07001f80c1d08dda0e0030008fb81bc0ca06302473c1600a00488233ac17a0af053023bac15e0a6050823bb815e0aa0530286fc07f03981b80bd7401fc09803f0063800ca06002d015b6283f80fc07303273035819c0c80437f03f01f60da05d55400f804401ffe0f106702bfc419e099048e782b4140091fc06701f3fc1be0d7bb05782b6e816c0b3d62073aa8013d62013b0820007c03c01c00c00413704000f807803801800825e08001f00f00700300104b410003e01e00e006002088820007c03c01c00c00411f04000f807803801800833808d9c0c6,0xf950f4c0f020eb60e6c0e220dd80d8e0d440cfa0cb00c660c1c0bd20b880b3e0af40aaa0a600a1609cd0983093908fd08c208850848080c07cf07930758071b06dc069d065e062205e605aa056e053204f504b6047a043b03ff03c3039103620333030402e202c0029e027c0264024c023401dd0186012f00d80081002a00150000) else (0x7602f00e006e02000f804c01d550220071027808002200c002554088014009e03001000440191e02f016c09e02f010007c03b2e03f813c06002f01680380172e03f813c07603001780b401d55022005001800740320110074b015807103580ec05a024e206e03081780920110075e01b80c804c01f00c803a7407f03e80f807603200d4b80e206e01f00bc05400ebf01fc0ec071037017807d1e02780f804001f00d005ae008003881b80d804f008dc010007d03881b80a002d8003081540a003c00e806afc08003f81e80c204f017d800e206102e013c04001f8f01840bc03b00f8038017c40c204f02680bc03e0118003f41e20eb06e036c13b0007f83f41d80db05e0276e0080038812406002f004df80fe07a038817809e03e8003841bc0db068031c1417e04001fc0f405e02780be20071028008002200e00670015809a0220100074019fe0f107583a01bc0db0687883ac1a00af053023805d7e04001fc0f206702f00fa3c07f02d813c03e01d008cb80fe04f01800bc05a00bf403b01900bc05a02600747c09402a00d003801800b8f81d80bc05802b811802d1102500a803400e006002e3809c02e00b403a01a008d8010006102f017009e0119701fc09e03001780a801d6003e81840bc04f00e8047ec1ee0f1070837819e0a0bf02000fe06e02b813c06f4e03701780a004a023003a3c05e01b807c03200e8003841b80d7068031e7403e01e00ec054013d006382c0140091043c4009e04d016807c0232c03600f006002d011cb00d803c01800b400b0007f83d81d60de05f58010006102f01240337c04001f40ca05c01e4b80dc03b01780b401d00070836c1b00d00504d806e032013007c0338e0be05802bc154087ff07883ac1bc0db05f4001fa0fa07603701778e0b005002441180879b01d807c037013004ec007f030813c09a01d,0x151714b5144f13e91385132112bd1257120011ab115610ff10a810510ffa0fa30f4c0ef60e9f0e480df10d9c0d450cee0c970c400be90b920b3b0ae50a8f0a3909e2098b093408df0888083107da0783072c06d5067e062805d1057a053004e6049c0453040903bf0375032b02e10297024d020301b90170012700dd0094004a0000)))) else (if page < 20 then (if page < 18 then (0x19009d046821b2013a091046e402b413a08dda04f0270136087da05d0278136087db04f826c10da20cb064788344190091d10640237741a20c8e10688320123c20dd06d8323c41c20d10647e03b41d40c90564b80fe04f01780a802200eb001fc0c205e02c0140023580a803880c65c07f03700bc04c0110077f03d01b80bc03e01d808003e013c4255409703fc17e06e01800bc01d1f03b01780ae04f024806402d6004001fc0c205c0278046bf82a01300390115a82aa8240024010d6067306401236296982220e005c028013c08804001780a0037010007c01c004ba05a6077033c17c0af054024405a0290120030011d08e0617e0b801fc0e206402f014009e03e0186c434d9698aa809c03f81840bc02000f806401dbb8d8a17e07f02000fe06e03081740b203e00fcb815c072037019007603701800bc02400e00274238184b80fe07b03b81b80c8030017803ab80dc04a01f00c005e02a00d003801800bddc6c52aa04780bc037010007c01c0048002f00f8078038018008003e0160077501e80dc06c0358128076030017803ae80f405e01f00f007603200f807401dc008003081700a004f01d807c03a00caa806e02f014005e01f0088038018004aa8110048014005a029010004401c004e004001840bc050024811c0600110077002000c205e028012408e03000880334d058010006102f013c02200d004d5409702b80dc03b01b80c005e00eac04801b007802d010004401c005bc05001f00ec05a01f00880380171f04001fc0d604f01800bc03e00efe07a03701840bc05c028013c03fbb8d8a11e02f00ec06e02000f803abf04780bc03b01b808003e00e0024e024007803000e806802200c002ce02040bc05c00f807403400e0065e02800f805a01f00d004401c00b8003700f006e03001780a8052020e004001840bc05c02800c0022005ed66ef07883ac1b60bc04081ff881b80c205e024811c0600209702b80dc03b01800bc01c00be206102f017009e0110070032f008003f81e40d005702380e222080030815c0a003e00f803b700f807803001780b404600caa81100280134052020008803b881b80d805001f00bc05a023,0x18ad187e184f182017e417a8177917571728170616e416b516861657161b15c4156d153e14e71478140513a1134a130b12cc129a11cc1125108b0ff10f570ebf0e320da80d280cab0c2e0bb10b340ab40a3409b7093a08c7085407e4077507040695062205af053f04cf046003f00380031a02b8025401f2018e012a00c800620000) else (if page < 19 then (0x1c08d8a6210b003c019e0c805f81780b4050010007c02fe20e7064031c17fc0c1ce0c806382840e155010e02d0088037b01c20db065032012208cde04f825811a086c904e01380270007883b81d60c8048f5832017e0ad0437d02f81760aa04e821bb597401fc0f107583841b60c805681b00aa011f006d8338192070ff070836c1a00c80504001fa0fa06e032015bb80d004e8244110086eb06502ec13a08e046021b58032409c04cfa06d82f01760af0436802f41220880437702ec1600af047021b401600a0048822010ddc0be05782b411c086d340c90264001e20ee0740320161d60c805e02c015a0868003841bc0db0680320141960c8046d5823410dda0c8046f6832c191da0eb06402b7c41da0eb06447823410d5608f0436482b0138090046f5832c190086db065832010dd60db06583232009b5609b0434d823410d3608f0437582ec156086af04f823c10dd60ad055821b2015a08d04375836c196086fd076832015b5a09d046821ab412208d0435d82b4156086af05682ac10d5e091047821b2012208d0436402b412208dbb05782ac10dd60af055821bc41da0c8056e502a813408e046021bb01b80d006503201190c00bdd0658322ec13a09b0436d8274136086,0xe390d850d490cfd0cbe0c680c2c0bfd0bb30b770b2e0a940a580a0f09c5097c092608f408ab086f082607dd0794076f072506dc068506630641061f05fd05ce059f057d055b051f04f004c10492047d045b0439041703e803b9038a035b032c02fd02ce029f02700241021201e301b401850156012700de00950080005e002f0000) else (0x6ec02f807ebf02400dc05001f00bc04001b007002c009880afc55406702b812008702f813c07c02c00f80680220048f03381900be047021c07c022010007c03555010e06e02500f805e02d00d004401c00bafc0ce06402f815e090047021c0dc056028013c09402000d004801c00b8f033809c03e010007c035d60da06402c015a09e04d821a000e106d035c19c09e04701fc09c02d011804bb584001c20da06b833813c08e03e7f83e81d60de05f02bc14c08ece043017c0ac04e011007c024006ce064815809c022009001a3c0ce01f008003e01a00b7423819a681c20de067032017c0a004301fc0c806002d013804402000f803f3810c05602700880240060026702f810e04e011007c01e006ce04381380279c05a02b013804788019c0c805f81fc09c03b010007c0270007583381900bf057827410c07f027808003f9cc2000fe075838019c0c805d02d815809d04a821807c01f00d67208003f81d60ce06402bc13a086033013c05a012dc05f02ec16e0aa04e82601180868003ac19c0c804e82180cc04f0090016000ff07b03ac1bc0afbc03700f806402800e0046730730338190066032013f7419c09dd360fe07e03c01cc0e0067027812008603301700ac04f02600b40400120025f806b8338154086016008bb599c81d60aa04e821807e01f9700bc04601f008eb106703240cc056ce043019c09c0120026ee06b03240ac04eeb070035819c0600276e01800bc04c02000f804c01dfc0ce03f01978199c8b4c0c7050027c11803d016df019c0c805e027413408c03280b40273405e82740ca013db067032018e09d046819408e02d009ed83381920c704e82440cc047ce04e02400d405a027813005a00d0056b03381900ac04e024009c00d00255506702b815809e04e024009e0238801c409e02f00e8044019dc0af055029811d8e06a033019009e04c0238088014004b801c40dc06502780c0023d04e046ed0b0040019e0ad05001c80b604f02680bc023da8e8269bba012e08f01b80bc03e01800bc04001f00900380091e02d813c07602000f803b841900bc050027413408cdd8013d34005d606730648132aa02b010e06c02800f006002d015008002200ec805f824411c0880087603841a00ca064027410db80bb0500274118086ed06402fc13a09a,0x1a271a02197518b41829179c16b4165d15fa156214ef148c141c13c6136f127a121711b41185114910c910310f630ebc0e4c0dce0d840d2f0cd60cb40bbf0b660b000ac30a840a3b09fc09b30951092208af083107f4077707140697062705b4055d052104a4044d0399037402cd02760220020801f001be012400db0085003c0000))) else (if page < 21 then (0xd360fe03f004fa003a80d5d001cc066ed47410397f03e00fc078d8a0fe03f01900b4056ed40f003901c3a083c00e4070e86072e106f833ffc1be0cff1077833ffc1de0cfe106f827fa81cdb40d68f83f81e008003801980bc04f01800bc03e00ec4217008f03f81e00ba030815809e03e018008003e00e88018409e030010004401c0088803c01c006002780c00400110070022000f106e836419e0b0ce60fe07801f80a204f80038419e09daa811f037014007c02f010004401c00d00240019c0af04882180cc0600274001fe0cf05f024410dfc0f00408187fc18e0be05d82bc13a086023ff03380fc06602b013b3983380cc04efe06701f80b40560274001e00e1068033819009d046021a000ff073837818e0be8003c41c20de06702778019c07f030017c09c01f8882000e206e03081780a004d0180082000ff06782f8074036ddc6730b002000c205e02e81640339e0be05780b0051bb8c4211e05d015809e02000f803a000ff06782f816fc0cba011107802d4134099030817809e03e01800b4052020008eb03398130091700b60500278132094044021bc01c00ae037818009e02ed8a0f007001bc0c8060027c001e20ed07482fc1600a004e82681320968003c419e0be057823810d9e04e8003c41dc0cf06502a41193403a00d406402400a5a82b013a099046021efc16a0ad05482981119e0af04e82473809e049ce411e070832015a05e02d813c03e011dc05a8274134099ba05a804c006220050027813405e01d008ff03c00de04f017df82aa04b819e0ae05002440dc03e01780380091c07e83b01d60bb056828407801d0064001e20d906482c3c41c20d1,0x12f812c612a1127c1257122811dc11aa11781160113e111c10fa10d810b610a1108c0ff40f400edc0e5e0e140dc80d980d0b0ca70c5d0c2e0bcb0b820b500b070a960a4c0a0209ac092e08e40871083507c2078506b70685062205cc057304e80491047c042503db03920349031a02f80278023c020a01b3017700dd005f00220000) else (if page < 22 then (0x5f808003f81580a004e013c0231e07002e816c06002f013c07c023010007c01dfc0e002f813c03f00010007c00f9c0bb04e824410d0007f83781b60ce04e826810d00073037819c09d04301980c004ee805540a704b815c09e02f014009e03e01800bc04001f0070013811bb41b80cf05f8182fc15502200f106782fc120050010004401c004fc03e013a000f9070833c141b1425e0bf027812403e011d8a160078037419009d038014009e020b4c554097833817e06e02f013c06002f00f806002400e00278833c17e0a9ba00f106782fc024010fd070837819e0bfce617e07c03c01cc08003f81c00bc03eba20cf05f00c405374419e0be01700a3a0155029c12e04f01780a004f01800bc05602000f8013f819e0a905081f80e1f80f804081ffb51c0fb59c0c19e0b00408187dc1cc0d606502a80f2071030814006002900cf0306b03380d404e002dd008003c41a00c705f02f01760b0056027012007001d00c005a020002c001e20ee064031c1600910386ed0b003981c007203501980c805e028013009002201000137816e0a004f823b2018e0b0056828013a09a046021808e01ccf05f02bc140091ed6100076037018e0bb03e011ffc1e20e106b032018fd042e007203881b80d0061008c001e20ee06782c01400910087f83841ae0cf0588183e01e00780387f83f419e0a1ff078833c143c0c1e00708003c419e0ad8003841b80cf048f03011e782f815e0a9cf05f02bc15be00eb038008fa001fc0de04ffc07801f00e1fc0fc03f01f2000f10678324153d042e00f004001c80dc06802800c3b505c01e008003901b80d0050018740037813c05f0007f02800c004f01680740230007f01fc0e404f01680740230003f81c80c804f01680740238e07203301900a8048023808802400a0030012000fd078834019e0b0fd07083781a00a003078835819c0c8057827c11dd000d4066,0x159b1535149d1461143113f51391132012521206116c114a110d10b410340f730f440ef80ebc0e3c0dfd0dbe0d0a0cc10c920c7a0c2e0b970b4b0a6309ff093e09020878083c07d6078d072706c3067a064b061c05ed05c80598055b0543051404e504b604840455042603e90376030302d1026d020901a5010e00c4007b00250000) else (0x57e2aa85802200fe07883b819e07e030817809e04c00f804401a0098003f81e20cf03f018005e022010007e000fe078833c0fe05e011008003f1f08003f815807f030817809e02f011008003e0118003f819e05e017008003fbb82fc16008803f80fe07103701840bc04f010007c02374023e09003881b80bc050027811804402000f804800dac0120061028813c0450007c83c41dc0e906782c33997e0afc11008003c419e06102c80b804001f00880137705f82c011007f01fc0dc06102f013c06002000f8047c00fe072037813efc047c1580a804000f806002000e8066000e106782bc0c1740b5057e08f84001c20cf02800c004001100774208f83f81e00e003f81800bc04f01f00c00275f8220100078833c16209002800b804001f008c001e20cf01880b8023740b5011f080038419e020009d7e088024009e030010004800b7e07002000fe06e03001780ac04f01d80dc04001f0075d004800880211e08003f819e02000ff0237683f41a00cf0500183a11c0c2fc17007801fc0c205e02780f8061ac0ce607103701840bc04f017807c023ac0ce611002780b405201f008da01d008803801b009002800c004afc090037018409e03e0178080036012007001b8183f81e008003f81900bc05002780f806002f015003a3c10006782e80c005e02b00bc04602000f80468c0cf04001980c205e02b011c060011007001a3c10006782e80c005e02b00ec04401f00d804801c0060024001c20cf058024777188417405600f806ebf84781740b604e026009e03e011008003f9e0b705782463c0cf05782440bc05601f008003e00e00347817409c02f015809e022010007c03600e002ff01fc0e206102f015c09e03e00f803ae80240024010d8a55407801fc0ac04f01f00c004001f00d804400c004c4211e05d015809e02000f803800b7e02000fe056027009e023008da8080038419e01c00c6c534d83c01c007f038015809e01f00d80478195501e007f02f013c07c03001000440180048003c419e0be057821fb5008e3c03e010007c02600e80038419e099,0x17af16d4165615e5154014e914351381133512de122a1176113a10ba107d0fe30f490eaf0e650dff0d990ce70cb50c6b0c120b850b050a9f0a30099608e2084a07b206f306b6066a05dd05ae0523048b040e03dc032802b5024f0203017600dc0092007a00300000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1459 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<2827 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank) i else 0x4000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000100004002400000008000000000000000000040000002400090000000000080022200
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<2828 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<2828 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<2828 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<2828 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<2828 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<2828 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<2828 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<2828 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<2828 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<2828 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<2828 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<2828 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<2828 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<2828 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<2828 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<2828 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<2828 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<2828 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<2828 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<2828 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<2828 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val)<2828 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 51, refAt (1408+i.val)<2828 ∧ rawSeed (1408+i.val)=rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1459) : refAt i<2828 ∧ rawSeed i=rootMask (refAt i) := by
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
theorem seedOk (f : Nat → Bool) (h : ∀ j<2828, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1459) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<2828, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1459
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x41100a4c287c02930b5d00a4c00ec02930a0900a4c2ce40293005f00a4c06140293001700a4c183c02930af900a4c0ec40293088d00a4c16fc0293087700a4c1724029304db00a4c20bc0293005300a4c0fec029304a900a4c118c0293077700a4c1054029305dd00a4c101402930a5300a4c193c02930a6d00a4c0ac40293056900a4c1a14029305bd00a4c06040293052100a4c044c029307b100a4c29bc029300eb00a4c00d40293017b00a4c212c0293074900a4c06c40293035500a4c2a0402930a5f00a4c29e4029303cb00a4c111c029300f300a4c1314029306df00a4c23e40293037700a4c066c0293038900a4c107c0293068f00a4c1bec0293032700a4c20a40293033100a4c101c029301490156c1f54055b053d0467403ce0c9e00f38536803ce15d200f38542803ce080e00f38210803ce01e603f28145c287c05170b390145c2d74051700170145c12a40517003b0145c2824051704630145c017c0517082f0145c02d4051705cd0145c06140517060f0145c2be4051705950145c2cec051704090145c1974051703fb0145c0ec4051702cf0145c21dc0517088d0145c0b2c051700530145c0b440517021f0145c0ab4051704050145c0a2c09730419025cc10440973056903bb4118e0226046383d88118e14de046380758118e00be046385558118e099a046384338118e109e046381e582302051705950145c10240517065d0145c287c05170a090145c06140517060f0145c12a4051700170145c017c051700370145c281c051703fd0145c12840517066f0145c17e4051502ad808980ab60f6202ad853780ab600be02ad814d80ab60ef202ad814c80ab610ce02ad842780ab6082a02ad846080ab6080a05dc8145c133c051704c50145c2824051701130145c1ec4051700370145c0a2c055b050b0156c1334055b04750156c29c4055b02ad0231c29f408c70155050240a2e002e028b802f80a2e105e028b80c080a2e1412028b829080a2e0226028b83d880a2e14de028b825480a2e01d6028b804a80a2e02f6028b842580a2e0e92028b80d880a2e06aa028b836f80a2e14be028b847c80a2e0796028b80cd80a2e1182028b822680a2e080a028b819680a2e0832028b82ee80a2e0b5e0826810fc192c043f0185010fc183c043f005f010fc00dc043f0a6d010fc294c043f0b01010fc1254043f0aa7010fc2c8c043f066f010fc1abc043f0a0d010fc281c043f0ae9010fc2a14043f079f010fc1f4c043f019d010fc118c043f04df010fc1aac043f06ad010fc1d8c043f0703010fc00640b9d00b5850f802d616ba00b5801d802d6141200b5859c802d6022600b583d8802d614de00b58254802d6002e00b58236802d6043e00b58206802d6082200b583bb802d6082a00b58145802d614da00b58327802d6016a04b9818c812e60d0204b982b9812e615d204b98542812e6056204b98568812e6159e04b98451812e60d1e04068145c1054051705dd0145c03ac051700330145c10140517028b025cc2aac0973052f025cc0c34097304cd0431402d615f200b5850f802d6167200b585ae802d6002e00b58254802d6007600b58504802d6016a04b9832e812e608da04b982e6812e6006604b98529812e6160204b98215812e6084e04b9825c81596099a05658555815960562056582de8159600060565851581596012e0a0a8001c0264000700030391412e6002e04b9802f812e6141204b9846e812e608da04b98089812e60f6204b980c2812e60c1e04b98254812e601d604b98019812e60e9204b98451812e606aa04b9852f812e6134204b981e5812e6000a04488145c1054051705dd0145c11b4051700eb0145c00cc051704030145c101405170a590145c16f405170aab0145c28ac051704cd04284087e16ba021f82368087e143e021f801d8087e1412021f859c8087e0226021f83d88087e14de021f82e68087e0952021f82ca8087e0812021f810f80a2e0cba028b85a082d1a043f0a1f010fc005c043f005f010fc2374043f08e3010fc11b4043f0173010fc044c043f07b1010fc0614043f060f010fc12a4043f0095010fc00dc043f0033010fc2be4043f03b1010fc0b3c043f02cb010fc014c043f02d1010fc22cc043f052f010fc1824043f0b09010fc15fc043f0565010fc0fd4043f0a71010fc1774043f0a81010fc1014043f0339010fc0d54043f0a53010fc1fdc043f0749010fc1fbc043f066f010fc11d4043f0899010fc1634043f0333010fc10fc0ff100b5802f802d611c600b58236802d6030a00b58307802d6012a00b58019802d6076200b58165802d605a200b58297802d60c1200b58584802d60aca00b58158802d60b7a0a2a801dc173400770b5d001dc06140077060f001dc12a400770a1f001dc005c00770b39001dc03240077005f001dc06b400770a69001dc2aa400770b61001dc108c00770b63001dc087c007700b5001dc1034007705c9001dc104400770489001dc1ddc00770415001dc29fc00770997001dc2a440077076b001dc0fc400770a81001dc18640077003b0145c2344051705cb0145c13dc05170ad3055a402d60ca200b58534802d6167600b5827b802d60f4200b5833d802d6150e00b58329802d60f5e00b58337802d6153200b585aa802d608e200b5805a80a2e14ee028b805581c72043f0b5d010fc2d84043f0b63010fc108c043f0acf010fc0ac4043f05bd010fc2aa4043f0a69010fc287c043f0017010fc2ce4043f00c9010fc0254043f005f010fc00cc043f0af9010fc11b4043f009d010fc1174043f016f010fc087c051704090145c16540517040d0145c1724051704110145c2074051707770145c105405170a2b0145c2cc4051709970145c1dbc051705cb0145c2a44051708270145c12e41439021f850f8087e002e021f804e8087e08ba021f82368087e14b6021f82118087e030a021f83078087e0952021f80bd8087e16ca021f810f80a2e05160b67832e82d9e14f20af085b2c29a416cb0a1f05b2c207416cb000705b2c2d940761) (ReplayFast.packedGroup 3 0x4110029c1ddc00a704150029c177400a704050029c061400a7060f0029c017c00a70af90029c0ec400a708770029c172400a7005300a4c12540f3d005381458014e081a005382088014e143e005385ae8014e0076005385048014e16720053802f8014e030a0053800b8014e0c1e0053857c8014e0762005384468014e0b7e0053843b8014e0b92005384178014e00a60149816580526095201498231805260eee0149820a805260bba0149820280526160201498529805260c9e0149805a805260226014983d8805260b9a0149801b805260a560149821580526084e014980a4808060a16020182668080608ea0201853880806040202ad853e80ab6166e02ad80aa828120293028b00a4c10340293))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x53820a8014e0bba005382028014e14da005383278014e14a6005385808014e00a601498468805260cba0149824a805261646014982158052615d201498542805260f3e014982808052615a2014982e48052611a60149828881e1200a70a1f0029c2ce400a70b5d0029c005c00a704a90029c00ec00a70a090029c118c00a7028b0029c103400a7) (ReplayFast.packedGroup 1 0x53850f8014e1672005385ae8014e002e005382548014e0076005385048014e08c60053805a8014e0b9a005381458014e081a005382088014e0eee))))
def a0 : List (Nat × Nat) := [(1,0x88013c092030010006402200e), (29,0x8003f81e20cf02f008804001f), (41,0x4001fc0cf03f81800bc030011008003e012), (90,0x2000fe06781fc0c005e011008003e011), (121,0xed6100070833c14007f03d81dc0cc0640300150044012), (271,0x5d02d4155023e100070833c122087037018007c02f010006801c00c), (561,0x1c0c23e0f003f81b80bc04f01f00c005e00e), (1458,0x2bf05802200fe078833c0fc06102f00b403e011006802400c004)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x41a801dc195400770491001dc2c1c14410019850f8006616720019802f800660032003b81de800ee07a2003b8061800ee0176003b857d800ee0846003b85a5800ee159e003b8582800ee0c1e003b8158800ee0b9a003b82b0800ee0ad2003b83bb800ee0822003b8209800ee081a003b8254800ee16c6003b82ca800ee1682003b829f800ee0812003b805a800ee0cba003b8295800ee092a0a06800cc2ce40033005f000cc287c00330b5d000cc005c00330019001dc0b7c007702dd001dc2c14007706d9001dc03940845001985ae80066030a001983078006609520019850f80066002e0019859c8006601d6001980648006600be0019801d8006614120019800c803ce084600f3829f803ce159e00f38253803ce10d200f38158803ce07e200f38079803d6149600f5804d803d610b600f58350803d60a9600f582f7803d60e6200f58399803d6061200f5817c803d606ae00f581a7803d607f200f583418112a01e70b5d0079c12a401e70a1f0079c00ec01e70a090079c005c01e70b390079c017c01e700190079c14fc01e704a70079c0fc401e704230079c2b3c01e702b10079c21a401e700eb0079c03cc01eb031b007ac1a0401eb0a7f007ac090c01eb0567007ac29e401eb0ae9007ac16bc01eb011d007ac132414ed00f385ae803ce095200f3850f803ce007600f38504803ce002e00f3859c803ce00be00f3800c803ce0a7e00f38253803ce07e200f38211803ce159e00f38158803ce10d200f38075803ce012a00f3805a803ce01e600f58325803d601ea012382068048e0822012383bb8048e082a012382b48048e14aa012382ee8048e0d06012384cb8048e0aaa0123824a8048e166e0123808e8048e08de0a98808ec2a4c023b0731008ec0d3c023b03570540403d6143e00f5859c803d600be00f5804a803d616ba00f5801d803d6003200f5800b803d6095200f58504803d60a7e00f5805a803d601e600f58434803d6094e00f582e6803d6030a00f58307803d615f200f580bd803d60b2a00f58204803d60cba00f581fd803d6076200f58165803d6059e00f5810f803d6055200f582aa803d60f7e00f582e2803d60b5e0ad48079c282401e700170079c12a401e7053f0079c21a401e704a70079c108c01e705cd0079c061401e7060f0079c05ec01e70b3b0079c080c01e708d10079c103401e70a790079c104401e70ad50079c29540eed00b58211802d6159e00b58158802d60b7a00b58253802d60b9a00b580c2802d60c1e00b58019802d6143e00b5804f802d608ba00b58528802d60cba00b58204802d60b2a00b58206802d6082200b583bb802d60ad200b582aa802d614a600b58580802d6085600b58213802d6141600b58001828aa00330a1f000cc2d740033003b000cc282400330185000cc183c003304a9000cc005c00330b39000cc044c003300c9000cc2be400330019005ac12ec016b084b005ac014c016b0187005ac13f4016b046d005ac11ec016b0489005ac129c016b0aab005ac0ac4016b00b50079c197c01e7064b0079c03cc01eb0681007ac084c01eb069103dc403ce0cf600f3833b803ce0c9600f3832f803ce155600f38158803ce0b7a00f38089803ce0f6200f38538803ce097600f382e6803ce019200f3850f803ce01e600f58206803d60b9600f582e4803d6082200f583cf803d60eee00f58233803d60d3600f582e0803d601ea011d81fd80476123a011d832e804760d72011d8213804760246011d840a8233a01eb011d007ac04bc01eb06b9007ac1b9c01eb0913007ac054c01eb0151056d403ce0b7a00f38089803ce0fda00f3825d803ce034200f382e6803ce019200f3801b803ce02f600f382ca803ce0cde00f38506803ce081200f38400803ce0d1200f3840a803ce0cba00f382c7803ce0a7600f38515803ce07f600f381d8803ce118e00f383bb803ce0a8a00f38208803ce081e00f3808e803ce0d7200f380b7803ce0e9a00f3841c803ce0d1a00f381ad803ce07a600f3807a82a02016b05bd005ac12ec016b0b57005ac2cec016b071f005ac0ed4016b040d005ac2314016b0411005ac15a40eed005380648014e0976005382a58014e0226005385048014e0fda005383d88014e14de005382548014e002e005380758014e00be005380bd8014e166a005382908014e1146005381588014e06aa005385408014e14be0053804d8014e10b60053858b8014e0796005382f78014e152a005383988014e0d1a005382268014e05f2005381848014e0ae603f8800cc287c00330b5d000cc00ec00330a09000cc06140033060f000cc12a400330017000cc2ce400330113000cc02d400330053000cc061c003304f9000cc13ec003304fd000cc11ec00330489000cc129c0033084b000cc006401e706810079c076c01e7079f010e400660226001983d88006614e6001985558006614e2001983a480066012a0019801b8006615f20019800c803ce03fa00f38202803ce050600f38144803ce0cbe00f38325803ce0cf600f3820c803ce0bba00f38128803ce0ad200f383bb803ce082200f38206803ce0b2a00f38204803ce0cba00f381fd803ce023a00f382a2803ce0d7200f380b7803ce122600f383a6803ce12a600f38181803ce108e00f3817f803ce065a0826800cc2aac003302b1000cc06bc003305cd000cc044c00330035000cc287c00330a53000cc2c0400330b23000cc2cec003301f3000cc2344003301ef000cc07ec003301ff000cc077c003301dd000cc1034003303fb000cc104400330777000cc15a40033069b000cc07dc0033012f000cc1414003300f3000cc1314003303e7000cc05d400330365000cc049c003306e5000cc107c0033012d000cc0c9c003303cf000cc00640e7100f38574803ce01e6014980d182b6a00a70a1f0029c2d7400a7003b0029c282400a70b390029c044c00a707b10029c29bc00a705cd0029c12a400a700170029c118c00a702b10029c014c02930b4700a4c15cc02930b4100a4c10540293040d00a4c1ddc0821) (ReplayFast.packedGroup 4 0x16b05cd005ac0064016b012f005ac048c016b0a67005ac287c016b0af9005ac2aa4016b0aad005ac00ec016b060f005ac1744016b0413005ac1034016b03fd005ac1ddc016b05bf005ac1654016b0415005ac1024016b00f5005ac05cc016b0015005ac02d4024f009d0093c2294024f03b10093c1974024f05830093c15cc024f00330093c0324024f02b10093c2d14024f0b530093c2b3c024f0acd038f402d6143e00b5800c802d614ce00b58556802d6007600b58307802d6081200b5807a802d6002a00b58209802d60eee00b58554802d60ba200b581fe802d6081a00b58091802d615f200b5805a8049e024e0149801b80526012e0149804c805261456014982de805260f2201498201805260cba01498529805260c9a014981fd805260cde014980ce805260a8a08328097c123c025f07cf03e64049e0032012785338049e155a0127801d8049e0c1e012782048049e01ea012785a18049e143e0127800a8049e1552012782e88049e07fa012782068049e02460127857c8049e016a012780198049e1692012783938049e044e012780038049e0cba03b08091c0644024704af0091c13a4146d00f58295803d609ee0ab48079c25e410f500b58204802d6003200b5801d802d6082600b583bb802d60ad200b58307802d615f200b58581802d60e2e00b5832e802d607f600b581d8802d60a8a00b58014802d6005600b58529802d6051a00b58201802d60f96))
def a1 : List (Nat × Nat) := [(12,0x10007f033c04001f), (29,0x10007f83c419e0af), (41,0x8f83f81e007f030817809e030017808804001f), (90,0x8003c419e05e017008804001f), (121,0x554088021c0a004f01800b4040011), (122,0x2bf04001e20ee0678280020004), (142,0x3b51d002e00f004001c80e206e02800c0056027), (145,0x10007f833c07e01f), (151,0x8003fc19e0bb)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x71100a9c104402a70a0d00a9c16fc02a70a1900a9c1d1402a704b502e740546154601518555805460562015182de8054602a2015380148054e05920153822f80a020283001d00a0c02d40283001900a0c04bc0283012300a0c287c0283014100a9c183c02a7065500a9c124402a70a2f00a9c2a8c02a70aa100a9c052402a70b3b00a9c192c02a7012705264052602920153846f8054e0996015381768054e05d2015381718054e05820153838b8054e0e1a0153804e8054e11160153819a8054e110e015385888054e0baa015382088054e1456015382078054e07fa015383bc8054e0ef6015382408054e090a078680a4c16e402930aab00a4c0714029301bf00a4c0ac4113d0141800c8050602460141838b8050602ee014182ca80506003a0141805a805060b9a0141809780506143e0141857c8050602f6014181fd805060762014182a28050610b2014182df805060ef201418208805060826014182b4805060caa0141824880506142a014185518050615420141809380506146e0141859d80506081e014181fe80506032a0141830a80506104a0141823f805060902014184588050605620141850680506145a014185558050607fe0141826580506096e0786800ec02d4003b0019000ec048c003b0a1f000ec0524003b013f000ec1654003b001d00a0c1024028303c500a0c1ad40283001500a0c14ac0283065d00a0c02dc0283068100a0c089c02830491055e404fe025e013f8533804fe14d6013f8206804fe0822013f82e8804fe0eee013f82df804fe1696013f8248804fe082a013f83e6804fe145e013f8550804fe0daa013f856b804fe0bba013f82e0804fe0b92013f856c804fe0902013f8202804fe090a013f83c2804fe159e013f8555804fe08de013f8264804fe0842013f8203804fe02c2013f80ae82982003b0149000ec02d4003b05cd000ec0064003b012f000ec287c003b001d009fc0c64027f02d7009fc0c6c027f02d5009fc0b64027f0315009fc263c027f0b41009fc08cc027f0a6f009fc1eb4027f0403009fc089c027f0241009fc1014027f0573009fc159c027f0491009fc2b3c027f05af009fc19140f99001d82ca800760812001d80a4800760066001d805a800760032001d853380076003a013f8160804fe057e013f8162804fe0c1e013f85a5804fe0922013f8551804fe1542013f8386804fe0372013f80dd804fe11960656800ec1654003b0409000ec1974003b0019000ec299c003b0a6b000ec2be4003b03fb000ec0074027f052b009fc197c027f064b009fc049c027f04c3009fc1314027f0563009fc19ac027f081f009fc047c027f094b03dd4049e14ce012785358049e0f9a0127836a8049e0d62012783ec8049e02820127809f8049e14c60127838582982016f0b23005bc2a9c016f04c3005bc2acc016f07cd005bc0e1c14c1001d805a800760292001d8019800760b2a001d8204800760cba001d80a9800760826001d83bb80076024e001d857c800760762001d850f8007602e6001d800e802de080600b78147802de037a00b782de802de16b200b7843e802de08d600b783b7802de00120a2a800ec2be4003b03b1000ec0064003b012f000ec104c003b05bf000ec00a4003b0777000ec15a4003b0037000ec00cc003b0a67000ec29ac003b01b3000ec287c003b064f000ec294c003b0b01000ec19bc003b05a5000ec143c003b0005000ec1d34003b087d000ec0674003b0aab000ec0a44003b064d000ec1bec003b02b1000ec29cc003b0aaf000ec19fc003b037b000ec16f4003b0421000ec06bc003b041f000ec02dc003b001d00e1c235c14550153857c8054e07f60153800c8054e14ce015385358054e0922015383e68054e0daa015383588054e02a601c382958070e09de01c3830d81eea02a70b4b00a9c2be402a703b100a9c006402a7012f00a9c287c02a701bd00a9c054c038702c900e1c00a403870849014d406f607ea01bd804f806f60bba01bd855581012024f05950093c1024024f065d0093c2be4024f03b10093c0524024f00330093c02d4024f05cd0093c0064024f012f0093c287c024f044f0093c049c037b015300dec289c037b01bd00e1c14ac03870b2300e1c2a9c038704c300e1c2acc038707cd00e1c0e1c14c101bd8097806f6082601bd82df806f6143e01bd8513806f614a601bd8337806f60a1e01bd83bb806f6082a01bd82ee806f60c9e01bd82b8806f6089e01bd801b806f614ce01bd8535806f6036601bd85a4806f6000a01bd8235806f6107201bd83a6806f6155601bd8148806f606b201bd80ce806f614e201bd8539806f60c9a01bd837d806f615de01bd853e806f60cfe01bd81bd806f60e160a6080a9c2be402a703b100a9c0fec02a7001900a9c048c02a70a6700a9c29ac02a70b4b00a9c124402a7040300a9c1f3402a706d500a9c16f402a706b100a9c054402a7052b00a9c13bc02a7061b03dd4054615420151850f80546112e015185198054607fa015182a980546110601518208805461456077680a4c17340293001900a4c04bc0293012300a4c287c0293058300a4c052402a306b500a8c005402a305fb00a8c197402a308d100a8c13bc02a30a1500a8c2c7402a30677058f40526003201498091805260b06014980978052615f20149838b8052608a6014980a8805260292015382ca8054e081a015382088054e0ba2015382df8054e0922015385928054e145e0153800f8170202a3001900a8c04bc02a305b900a8c183c02a30b4b00a8c124402a3040300a8c070c02a30a2f00a8c227c03790149800c805260246014982c18052608120149832e805260e2e014980978052615f2014981fd805260762014982a28052600520149852980526051a014983bc80526080601498248805260ad20149845e828da024f01490093c1024024f065d009340526143e01498177805260b72014983078052616960a248093c287c024f03fb0093c0ec4024f05450093c00a4024f0a530093c1de4024f02990093c28940ad1) (ReplayFast.packedGroup 4 0x55806480156003a0055850f80156013a005582a38015602e60055857c8015607620055800c80156025e00558209801560b7e00558014801560eee0055807580156012a0055803d8015600660055805a801560246005583e68015603620055802a8054e0f86015382658054e10fa015382358054e0be20153842d8054e0bde015380048054e059a015380028054e0596015382db8054e05f6015383ab8054e14560153821f8054e087a015381b18054e0b7a015383f28054e14de015381588054e0626015383348054e0cea015382ab8054e156e015381a682c9a00ab0a1f002ac027400ab0413002ac1ddc00ab00c9002ac01ec00ab0033002ac2aac00ab02b1002ac16f400ab005500a9c002402a702cb00a9c28ac02a7074500a9c13f402a7050b00a9c1c8c02a702fb038f40156155600558158801560b7a005581488015614e20055850f80156013a00558209801560eee005580648015600f6005580198015614d60055836b801560e4e0055827c8015609fa0055838f801560e8a0055817d8015600aa015385158054e14fa015382b58054e0e12029280a8c2be402a303b100a8c0fec02a305cd00a8c006402a3012f00a8c048c02a30a1f00a8c195402a3049100a8c1f3402a30aa100a8c049c02a301b100a8c065402a3064b00a8c2cec02a3015100a9c21f402a7016f00a9c001402a7000700a9c0b2402a702cb00a9c19bc02a70a3300a9c0ff402a7))
def a2 : List (Nat × Nat) := [(14,0x80033c0c005e017008804001f), (42,0xaa811f080033c17c0ae02f00b804402000f804401c004), (91,0x2000ff070833c122060), (147,0x4001fe0d006782f811c087), (159,0xba211f08003fc1e00cf03000f805c020), (160,0x1740aa811e080033c0bc02e011008003e00e), (164,0x4781e00ba05b02b015006102f013c07c02000f804401c005), (168,0xba055409d04402000f006782bc0bc022010007c01c004), (222,0x1e00e0030014409e011)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x19000ec0234003b0a6b000ec299c003b0491000ec1b54003b01af000ec2a84003b0341000ec0d0c003b0a81000ec0d14003b003b000ec29c4003b0aa3000ec237c003b0a2f000ec1f34003b02e1000ec0b74003b012f000ec048c003b001d0039c029c00e700730056c0784015b01e30056c07a4015b01e70056c1204015b04850056c1e34076d008d8248802360caa008d832580236024e0a4c8039c287c00e703410039c0d0c00e70a810039c0d1400e700190039c00ec00e70a710039c007400e7009b0039c29ac00e70a670039c124400e706d50039c1f3400e700a70039c06bc00e70aa10039c2a8c00e708df0039c28bc00e70aa50039c0ac400e705bd0039c0b8400e702dd0039c04bc00e701230039c023400e702570039c1de400e70a370039c097c00e704810039c2cc400e7007301db40236154a008d8158802360b7a008d84c98023600aa008d82b48023607a6008d844f80236110e008d812e8023616620254802ac0b8400ab02dd002ac1ddc00ab077b002ac104400ab040f002ac0ff400ab0481002ac121400ab078d01db400760032001d824880076145e001d8097800760246001d850f8007616960afc8004c0064001301230004c287c001300b50004c007400130009002ac005400ab03c3002ac023400ab00550056c0c54015b07910056c1a04015b05830056c01ec015b00c90056c03ac015b00ad00a0c104c0283022b00a0c073c0283077700a0c132c028305ef00a0c16240283079f00a0c28ac0283021500a0c0be4028304830399402b60d0200ad816c802b605ae00ad8097802b6092200ad855e802b60f9a00ad8550802b6039a00ad80e9802b6036200ad824281d1a00ab0a1f002ac005400ab06b5002ac05c400ab05cd002ac17ec00ab08d1002ac124400ab064b002ac049c14990009800e80026016a0009800c80026025e000980918002600120055816b8015605b2005582c18015600f6005580568015609220055802a805060f9a0141855080506081a014180d8805060b9201418208805060b7e0141824281d1a015b00190056c048c015b00090056c160c015b00eb0056c01ec015b00750056c0c6c015b0a6f0056c0b64015b02d70056c0074015b00b50056c04bc015b0a670056c29ac015b0a1f0056c104c015b022b0056c08a4015b02230056c1ddc015b04cb0056c026c015b04150056c15cc015b02b10056c19a4015b00a90056c1f34015b06bf0056c124c015b01af0056c0884015b087f0056c200c015b05090056c162c015b05e30056c2084015b03570056c0d3c0cc5005582ca8015608120055800c801560246005582c18015601d6005580648015600f60055801980156063600558537801560d02005583c88015605b2005581598015605ae005580978015614ce0055853580156143e0055824880156157a005583e680156145e00558551801560daa0055859d8015616ae005580d780156014e00558418801560e3e0055802a802b60f8600ad8235802b60be200ad82bf802b605f600ad8455802b6061600ad8515802b60ae600ad83bc802b6056200a9832382b3a00ab022f002ac084c00ab0481043f40026003a0009805a800260b9a0009800c80026025e000980918002614ce0009853580026143e0009857c80026001200558206801560822005582e8801560eee005582df801560922005583e680156145e00558550801560daa0055856b801560b82005582e48015615b20055824080156090a00558053801561176005583c280156003e0055858880152014f04cb0053c11e4014f04710053c2ac4014f0a9b0053c0574014f0161053040156090a00558240801560ad20055850f8015608a6005584c98015610b20055844f80156003e005581d88015605620055858d801561556005584688015609960055804d801560f0e005583c7801560a8e005582ea82cc2001300b50004c0064001305950004c10240013065d0004c0504001300330004c002400ab060f002ac195400ab0491002ac2a8c00ab070d002ac2cec00ab064b002ac049c1499000982ca8002608120009832e800260032000985338002614d60009857c8002607f6000980048015616760055832f801560c960055809380156098600558262801560ac60055833580156103e0055808f80156129607ba8004c02d4001305950004c10240013065d0004c0504001300330004c01ec001301510004c104c001307770004c2be4001303b10004c0fec001300eb0004c0324001300950004c0074001300190004c04bc00130a1f0004c05ec001301730004c0274001305470004c0154001304c10004c1314001300a70004c1f0c001304cb0004c21f4001305f10004c216c001305ef0004c05bc001300090054c0b34015300050054c0674015302fb0054c19bc01530a2b0054c1bac015305bd0054c1e54015308f70054c0ac401530a6f0054c0ddc015306750054c161c0b7500a782ca8029e081200a7832e8029e028200a7805a8029e006600a7803d8029e02a200a7802a8029e098a00a782618029e098200a782328029e019200a7800e8029e143e00a7804e8029e0a8e00a782098029e0eee00a782b48029e0ba200a7857c8029e076200a781fd8029e003200a780978029e14ce00a785358029e155600a781488029e056200a782de8029e014e00a9822f802a60dae00a98393802a6081e00a980b6802a609f200a98418802a60e3e00a980ce802a6033200a9817d802a6146a00a98515802a60b4a00a983ee802a60ad600a98056802a60c7200a98220802a6052600a9820d802a606d600a980548054e02c2015383808054e0dce015385588054e02be06be8053c2aac014f02b10053c16f4014f04c50053c1304014f0a1f0053c0274014f07770053c15a4014f00c90053c299c014f0a6b0053c05ec014f016f0053c0024014f00050053c28ac014f098b0053c19bc014f0ae50053c1bac014f08f70053c0ddc014f019b0053c0e44014f041f0053c177c014f097f0053c1afc014f00a700a9c06bc106d) (ReplayFast.packedGroup 3 0x1f0039c197400e705c10039c102400e704110039c10340b2900558249828ba003b0aa5000ec0ac4003b05bd000ec0d04003b0343000ec2a04003b0345000ec0b84003b02df000ec0064003b012f000ec048c003b0a67000ec29ac003b0a1f000ec1244003b003b000ec1f34003b0a2f000ec2a8c003b0aa1000ec1b54003b0a71000ec06c4003b08df000ec06bc003b008d000ec007400ab0033002ac01d400ab007b002ac032400ab0073002ac029c00ab009b002ac216c00ab071f002ac0154016b00ad005ac078c016b01e9005ac12140eb100ad804d802b60be200ad8424802b605f600ad8185828aa00ab005503bc401ce05c20073816e801ce16960073812c801ce04da0073824080eda003b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xb58004802d6002e00b5800c802d6024600b58229802d60e2e00b582c1802d6030a00b58307802d60b9a00b5802a802d6025e00b5857c802d602f600b58039802d60b7e00b583bc802d6146e00b58208802d60ad200b58412802d6081a00b582ca802d6081200b58506802d60cba00b58580802d6080606148039c00a400e70b250039c0ec400e7) (ReplayFast.packedGroup 0 0x2d6143e))))
def a3 : List (Nat × Nat) := [(4,0x40019e05e017008804001f), (14,0x80033c15e05e011808003e00e), (42,0x8003fc19e0b7), (57,0x8f040019e0ba05b01800bc03b011007c036017009003800c004), (70,0x10007f833c15e091), (83,0x1fe0fb07b83c0102061), (84,0x74238185c02740ff07d83c017408003881900a004f01f00ec06401a), (86,0x6b0339844012007103081740b204f010007c02200e), (90,0x11e080033c17c06002f008804001f)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1df81858077e05f601df80ef80786038601e1832e80786081201e182ca80786081a01e18208807860eee01e18515807860b7a01e183ca80786056201e185558078601be01e184cd8230a03bf003300efc149c03bf018500efc183c03bf05c100efc1dec03bf041100efc28ac03bf040d00efc16f403bf059500efc0ac403bf040900efc2aac03bf065d00efc037c14a101cf850f8073e006601cf82938073e00be01cf800b8073e003201cf802a8073e024601cf85338073e15f201cf85548073e028201cf80e78077e082201df82e08077e03be01e1832e80786081201e182ca807860b9201e182e5807860072045880efc00cc03bf052700efc11b403bf005f00efc061403bf060f00efc0fec03bf03b100efc03cc03bf02cb00efc171c03bf003903964073e08da01cf802c8073e006601cf80c28073e0c1e01cf81fe8073e081e01cf82428073e009201cf80038073e103a01cf82ba8073e0aa603f680dcc02d40373007b00dcc017c0373001900dcc057403730a6b00dcc299c037306d500dcc06bc037307cd00dcc06c40373000900dcc06140373060f00dcc17340373005500dcc04bc0373012300dcc287c03730af900dcc06e4039f01dd00e7c073c03bf0b1500efc234403bf040d00efc0ec403bf041100efc16fc03bf05c100efc00a403bf004f00efc070c03bf04fd03a24077600f601dd803a8077603ba01df82df8077e046601df82088077e081a0b4080eec0b6403bb02d500eec0b5c03bb074700eec142403bb050f00eec1cec03bb022d00eec294c040901cf80048073e08da01cf857c8073e003201cf83e68073e14d601cf85338073e0daa01cf80ae8073e016a01cf80dc8073e006601cf80c28073e0c1e01cf850f8073e002e01cf82e68073e025e01cf80918073e039e01dd82df80776082201dd8206807760b2a01dd8204807760cba01dd804c8077601be01dd82bf80776013e0a50804cc16fc01330411004cc103401330779004cc287c01330aab004cc0a6c013302b1004cc2d24013305bd004cc025c0133009905154073e001201cf82368073e15f201cf800c8073e0f9a01cf85358073e14ce01cf836a8073e02ba01cf805a8073e037201cf80758073e00f601cf802f8073e036201cf80c28073e0c1e01cf850f8073e002e01cf82e68073e00aa01cf80978073e024601cf80dd8073e037e01cf82068073e082201cf83bb8073e082a01cf80e18073e0cba01cf80e28073e01be01cf84cd8073e118601cf81b18073e0d0601cf82018073e14a601cf82158073e0a1e08b680e2c1054038b05dd00e2c11b4038b005f00e2c00cc038b018500e2c183c038b0a1f00e2c2aac038b02b100e2c1014038b05bd00e2c1a0c038b0b0100e2c29c4038b042700e2c2a44038b000300e2c230c038b02e705154070e030a01c383078070e002e01c381d88070e115201c380148070e009e01c3806f8070e152201c383ab8070e06c60a7080dfc11b4037f005f00dfc0614037f05cd00dfc287c037f059500dfc1024037f065d00dfc22a4037f044f00dfc037c037f0a9100dfc2d24037f02ab0538406ee08da01bb802f806ee030a01bb8307806ee0b9a01bb850f806ee0b8201bb8208806ee081a01bb82ca806ee081201bb832e806ee076201bb8446806ee089e01bb806f806ee1692029480dcc01d40373005f00dcc06bc037306b100dcc287c0373001700dcc01540373012f00dcc048c03730a6700dcc29ac03730aa900dcc2ab40373082b00dcc0504037301b900ddc0544037702d500ddc0b640377022d00ddc084403770481039d406e603e201b980f6806e603f201b980fa806e60072045880a8c100c02a305bd00a8c017c02a3003300a8c061402a3060f00a8c057c02a3059500a8c102402a3065d00a8c0ec402a3015100dcc1de40373028700dcc2cc404fd015f82068057e0b92015f82e58057e0822015f859881dda02a3018500a8c1a1c02a3001700a8c223402a3002900a8c013c02a3044f00a8c225c02a3072d00a8c0a1402a3003902e3402d6003200b580ae802d614d600b58533802d60daa00b583e6802d6001200b580c2802d60c1e00b5850f802d6002e00b582e6802d600aa00b58091802d615f200b582c1802d608a600b5805a8054602a2015f80538057e02be01b9842c806e602a601b9846880ec202bf015100afc02d402bf0a1f00afc002402bf001700afc006402bf012300afc1c5c02bf058300afc057402bf018500afc183c02bf012f00afc2be402bf017b00afc16fc02bf077900afc28dc02bf041100afc15a402bf040d00afc165402bf040900afc197402bf0b2d00afc185402bf00df00afc2aac0561015382368054e030a015383078054e002e0153842c8054e1326015381d88054e0cba015382048054e0b2a015382068054e0822015383bb8054e0b82015382b48054e003e0153844f8054e0a86015381588054e15560153806f8054e02a60b3280aec197c02bb064b00aec049c1499015380c28054e0c1e015383ca8054e0baa015384618054e019a054a80a8c02d402a3001900a8c048c02a3058300a8c29ac02a30a6700a8c1b5402a307cd00a8c1ac402a301b100a8c002402a3018500a8c183c02a30a1f00a8c005c02a305cd00a8c015402a3012f00a8c2be402a30aa900a8c050402a3015100a9c16fc02a70a3700a9c104402a7082500a9c103402a703fd00a9c103c02a70a0d00a9c165402a7048900a9c00e402a707a100a9c102402a70b3b00a9c197402a7009d00a9c22c402a703b100a9c016c02a7004b039640546143e0151800b8054608a6015182c180546030a01518307805460b9a0151842c805461326015181d8805460cba01518204805460b2a01518206805460b920151820880546091201518024805460b820151841280546003e01518213805460a86015183d08054611a20151804e805460b960151801c805460e5a0151841d8054600b6015180668054606c60151840e805460aa6015182a381112028304f500a0c2a5c02830a1d00a0c251c0ff9) (ReplayFast.packedGroup 4 0x77e037201df805a8077e01d601df80648077e00f601df803a8077e006601df800c8077e14d601df85338077e0daa01df80d78077e0f9a01df83588077e036201df850f8077e001201df800b8077e00aa01df80978077e024601df82368077e013a01df852d8077e0a4e01df80ef8078605ae01e1818d8078605b201e183c88078614de01e180f0807b6014e01ed8418807b60d4e01ed8455807b6061601ed817d807b60ae601ed8515807b6056201ed83bc807b6155601ed8054807b601be099a80f0c1e4403c30a1f00f0c2aa403c3014100f0c078403db077900f6c086403db0b3101074078605b201e1816a8078605ae01e183ab807860e8e01e18024807860a1201e1839d8085a03bf0a1f00efc02d403bf003300efc002403bf01b900efc027403bf052700efc11b403bf009500efc017c03bf018500efc183c03bf001700efc006403bf012f00efc048c03bf0af900efc05ec03bf01df00f0c16fc03c3041100f0c103403c3059500f0c102403c3065d00f0c0fec03c30af100f0c294403c300f300f0c037c03c303fd00f0c2aa403c3029d05384077e016a01df80648077e037201df850f8077e013a01df82a38077e006601df80048077e0a4e01df800b8077e08da01df852d8077e01d601df803d8077e00be01df800c8077e14d601df85338077e0daa01df83e68077e0d6201df80d88077e030a01df83078077e00aa01df80918077e15f201df80e78077e014e01df84188077e0d4e))
def a4 : List (Nat × Nat) := [(76,0xb5057e08f84001e00cf05d01c00c003a018008002200e), (90,0x8f040019e0be02f008804001f), (160,0x2000f1077033c1940a9), (168,0x8f83801740b605602a00c005e02780f805e02200f8048022006), (169,0x8f03c016c080030817809e03b017808804001f00b8048022006), (174,0x10007f833c17c091), (175,0x35817442200ac054013c03e011), (220,0x80033c17c06002f008804001f), (221,0x47c2000f006782d80c003b01b00bc044020009004401c006), (223,0xba011f08003c019e06001d80dc05e022010004802200e), (225,0x55409d04b81e007a02780f807603701800bc03e006), (226,0x33996a0afe11f08003c019e07003000ec06e02f010004802200e), (231,0x23e100078833c19405402800ec05e022010007c024011), (238,0x2d4047c2000cf05d02d80f407603000f8040013), (239,0x80033c17c05e011008003e011)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x15382e68054e0b060153838b8054e012a015382df8054e0b86015382088054e104a015382068054e141a0153833b82cea012b0713004ac00a4012b03b1004ac1974012b08d1004ac1f1c08550073805a801ce143e00738004801ce002e007382e6801ce00320073802a801ce025e00738091801ce00e6009580198025600be009580648025601d60095804a8054e0f22015380a980716038601c580e2807b603da01f183bc807c6046a01ef806f82cca03db031100f6c0c6c03db046d00f6c061403db060f00f6c005c03db01cf00f6c29c403db00df00f6c266c03db085700f6c26d403db086f00f6c1cac03db003d00f6c0144089501c5804e807160f2201c580b9807160ef601c581178071610b601c58056817ba038700eb00e1c017c0387003700e1c00640387005500e1c04bc038701c300e2c071403db05bf00f6c08cc03db041100f6c1034168101c5818d8071614de01c584c78071608da01c5850f80716002e01c5800c80716024601c580e78071614e201c5806f80716133601c584da807160e5601c5801e8071600a201c5833180716056201c582028071615de01c5834b8071614a601c580ce80716085201c5828781672038705c100e1c08b40387041100e1c103416810153804a8054e0f220153818d8054e05ae015380398054e00be015380198054e0012015382368054e016a015382618054e143e0153800b8054e0b9a0153800c8054e00aa015380978054e0246015385338054e0ca2015385548054e15c2015385438054e0ca6015380af8054e16aa015385a08054e0132015380908054e02a601c383bc8070e043201c385988083a02a7001700a9c073c02a70a7900a9c108402a7040700a9c11c402a7047300a9c12c40a29012183c8804860ef60121810b804861662020c804cc0c6c01330a6f004cc263c01330233004cc08fc01330405004cc086c0133067104084025600e60095804a8026600be009980048026608da009980c2802660c1e0099850f80266002e009982e680266003200998097802660246009980bd8026602a6009982df802660ef20099820880266082a00998206802660b2a00998204802660cba009980908026603720099804c8070e03be01c3804e82bc20373003300dcc06140373060f00dcc037c0373009f00dcc294410f90121800c80486025e012180a9804860b7e0121820880486081a012182ca8048608120121832e8048600e6012180198048602e60121805a804860012012180c2804860c1e0121850f80486002e0121857c80486024201b9804e82bb202a7007300a9c03ac02a700c900a9c025402a7007b00a9c017c02a7000900a9c11b402a700b500a9c130c02a7018500a9c183c02a70a1f00a9c005c02a7001900a9c015402a7012300a9c2be402a7015300dcc02740373054700dcc06e4038701c500e1c070c03db065d00f6c102403db059500f6c103403db041100f6c1ddc03db041500f6c073c03db01df00f6c037c03db099b00f6c215c03db086f00f6c223407ed01df85558077e14e201df815881a0a039f0a9100e7c1cac039f03f100e7c0144039f003d05404070e030a01c383078070e002e01c380bd8070e115201c380e18073e15e201cf806f8073e06c20a7080e2c00cc038b001700e2c1174038b009500e2c017c038b046d00e2c0614038b060f00e2c05ec038b05c100e2c1044038b040d00e2c1654038b040900e2c1974038b0af100e2c2944038b00df00e2c0a5c14e101b9800c806e614ce01b98328806e6155201b98543806e60ffa01b980e7806e6128a01b981d28239202a7007300a9c03ac02a7007b00a9c017c02a7003300a9c002402a7046d00a9c02d402a704c300a9c130402a7046500a9c287c02a7001700a9c173402a7001900a9c015402a7012300a9c2be402a7012100a9c06ec02a701bf00a9c103402a7041100a9c1ddc02a7015100a9c197402a701c500a9c037c02a7009f00a9c204402a7072b00a9c0fc402a7045d00a9c1c8c02a705c900a9c060402a7017f00a9c00e402a7016f00a9c05b402a706f700a9c172c02a701a900a9c1b9c02a701a503af40546002e0151846c8054603860151806f805461522015181b0829c2024304c50090c130c024300550090c04bc024301230090c29ac02430a1f0090c194402430aa90090c2b84024301510090c193402430a5701df401ce001200738236801ce02e60073805a801ce098a00738261801ce08ca007380c2801ce0c1e0073850f801ce002e007382e6801ce00320073802a801ce025e00738091801ce14ce0073857c801ce02f6007382c1801ce0e2e007380bb801ce00e6012182df804860ef2012182e1804860822012182b480486104a0121820680486141a012182ca80486160201218204804860cba012181fd8048607620121830a804860a8a012181648048605620121820180486159e0121856680486013a012185968048610f60121806f80486119a01218555804860242015384c081ff200e70a1f0039c002400e700170039c006400e701230039c114c00e701750039c1c5c00e701770039c160c00e700b50039c131400e704c30039c061400e7060f0039c173400e700550039c04bc00e70a670039c2be400e707130039c00a400e7007300a9c0ec402a7065d00a9c102402a7042b00a9c165402a7040d00a9c104402a7077700a9c170402a7056900a9c209402a7089f00a9c109c02a702b100a9c2b3c02a70acd00a9c054c0373065300dcc288c0ff900b5850f802d6001200b5800b802d60b9a00b5800c802d600aa00b58097802d6024600b58533802d614d600b5857c802d60f9a00b5836a802d6036200b580d7802d602ba00b5805a806e600be01b9803d806e6037201df80ef807b6167601ed8206807b6082201ed82df807b60b8201ed80f0807b611a201ed816b807b605b201ed843f807b60a12074680f0c103403c3041100f0c16fc03c3018500f0c183c03c30a1f00f0c005c03c303b100f0c16d403c304fd00f0c121403c301c300f0c2aa40b91) (ReplayFast.packedGroup 3 0x1f18091807c6143e01f181d8807c602a201f18014807c6009e01f1827e807c608f601f18244807c6094e01f183aa807c60b9601f182e4807c6155601f18031807c60f3e01f18202807c6079e01f18529807c6160201f18096807c60d5e06ec808fc1314023f04c3008fc1654023f0b3b008fc1024023f065f008fc192c023f0563008fc1ee4023f065d008fc05bc023f03fb008fc19f4023f081f008fc047c03e30a6100f8c1dcc0f7501ed80c2807b60c1e01ed802a807b6143e01ed82e0807b6082201ed8206807b60b2a01ed859d807b6081201ed805b807b60cba01ed814a807b601be0a0680e2c2aa4038b0adf00e2c2b84038b040d00e2c1724038b05cb00e2c1044038b045900e2c00e40b81))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x77700f6c105403db05dd00f6c131403db0a1f00f6c005c03db05cd00f6c015403db012300f6c071403db01ed00f8c07c403e708d100f9c02dc03e7079f00f9c101403e705c900f9c2aac03e700df0408407c6081a01f18208807c60eee01f1820a807c60bba01f18262807c6098201f18232807c6030a01f18307807c6025e01f1802a807c60f2e) (ReplayFast.packedGroup 0 0xf6c29ac03db0a6700f6c061403db060f00f6c047c03db040d00f6c104403db))))
def a5 : List (Nat × Nat) := [(57,0x40019e05e011008003e011), (74,0xb5011e06782c014005e01d807c036012008003800c004), (76,0x12e07002e815806002780bc02600e), (90,0x40019e0be02f008804001f), (143,0xba00ee06f033c17e022009004000c004), (144,0x11005b02b015004f01b007c026011), (168,0x1884aa813a09703fc1e00bf02780f807603701800bc03e006), (169,0x47819e0ba05b02c014005e01f008804001f008003800c004), (220,0x55408f81c409e03e017808002200e), (225,0x2d4047c2000f006782fc0c002f010007c026011), (226,0x4b82000f106782fc16c03b017804802000e), (231,0x740097013c07c03b01b80c005e00e), (239,0x3a09a6c1e0070), (240,0x1744aa813a097040019e0ba03d01840bc03e01b80bc03e006), (246,0x27412e08003fc19e0bf03000ec05e02200f8048020006), (247,0x6b033981c40c205e02780bc03e011)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2bd0023c0064008f00550023c048c008f07cd0023c0574008f01b10023c2c54008f01e70023c20ec008f040d0023c078c008f04110023c2aa4008f07770023c29c4008f05690023c129c008f089f0023c017c0e1d003d800e800f60012003d800c800f6025e003d801e8011e04ca00478046807a2007b001d001ec0024007b0019001ec0154007b0123001ec299c007b0a1f001ec007c007b04c3001ec1314007b0491001ec1744007b0263001ec0794007b065f001ec192c007b0ab5001ec1e7c007b07c7001ec19dc007b0b23001ec1ee4007b026b001ec096c007b024b001ec091c007b0269001ec1a44007b0483001ec0094007b001b001ec132c007b0b4d04324007e05c2001f816e8007e057a001f816f8007e00aa001f85338007e14d6001f83e68007e0daa001f80ae8007e0362001f80d78007e03ca001f858a8007e03ce001f85508007e15ae001f82e48007e0902001f82428007e076e001f803f81d62003b0009000ec2a94003b02b1000ec16f4003b0341000ec0d0c003b0a81000ec0d14003b0019000ec0154003b012f000ec048c003b0a1f000ec0054003b001d000fc26fc003f005f000fc016c003f00cd000fc114c003f003d000fc1314003f0047000fc1de4003f05c3000fc1054003f0569000fc007c00e705dd0039c2b9c00e703d30039c28ac00e7081d0039c266404bd0047801e8011e098a004782608011e08ca0047850f8011e002a0047800c8011e0246004780048011e003a004784df8011e00be004782298011e02ea0047838b8011e02ee004780668011e00b6004782368011e154a004781588011e05c20047816e8011e025e004783898011e008e00738436801ce003e00738590801ce165200738208801ce013a0073852d801ce081a0073822e801ce02da00738205801ce0cde007380b7801ce141a00738375801ce0c72007380ce801ce033207208023c0024008f001d0023c26fc008f005f0023c287c008f00150023c1c4c008f09930023c00f4008f00190023c048c008f04530023c0334008f005b0023c2a94008f02b10023c16f4008f03450023c29bc008f00550023c1dec008f024d0023c1054008f05690023c294c008f05dd0023c2b9c008f03d30023c1ef4008f0a2b0023c0ca4008f009d0023c14bc008f030b0390400f6143e003d800a800f60032003d8091800f60012003d800e800f6137e003d802f800f608a6003d838b800f6019a003d803e800f600ee003d8552800f60562003d8170800f605ba003d8097800f614ce003d8535800f60daa003d80d7800f60072003d83bc800f6146e003d82b4800f6003e003d81db800f61652003d81e9800f60a0e003d819a820c200730019001cc1f34007301b1001cc2a94007302b1001cc0b84007302df001cc015400730123001cc287c00730993001cc00e4007b0759001ec1dec007b0473001ec15a4007b026f001ec05840835001d800480076143e001d800a80076003a003d80b9800f6154a003d8158800f60b7a003d8170800f605ba003d800c800f600aa003d8097800f60246003d8533800f60ba2003d8209800f604ca003d8131800f6081a003d83bb800f610da003d82b4800f60b4a003d844f800f61602003d8019800f6008e003d803a800f600f6003d8064800f604d2003d804e800f60072003d801e801ce04d60073842d801ce015a05ee801ec130c007b02dd001ec0b6c007b0ae1001ec194c007b0b43001ec094c007b01a503b8400e605c20039816e800e605be00398533800e614d6003983e6800e60daa003980d8800e6035e003983ac800e60a1203b68004c0064001300550004c04bc001301230004c287c00130af90004c002400730185001cc005c0073060f001cc02d4007304c3001cc131400730073001cc054c00730037001cc017c0073007b001cc00f4007302d3001cc0b5c00730039004cc074c0133079f004cc1f1c013307b9004cc086401330207004cc05bc0133051103b2400e615f20039800c800e600120039805a800e600e600398091800e6025e0039802a800e6143e0039800b800e6030a00398307800e6098600398262800e602a60039802f800e600f60039801e800e605ae00398169800e601d60039801b800e60b9a00398533800e602fe0039804c800e6007201cb80e48072e039601cd832f807360c9601cd83e3807360cee01cd82b1807360f7201cd80b68073602de01cd84e580736085a01cd828781d920397031b00e5c29bc0397079100e5c06140397060f00e5c005c03970b3b00e5c14ac039701d900e5c076c03970b5700e5c10340397040900e5c129c039700df00e5c132c0397073300e5c1a5c039709b500e5c16a40397034f00e5c198c056101c9850f807260b8201c980e880726045e01c98208807260f3e01c9806f80726102203fc801cc1314007304c3001cc2ad40073003900e840266143e0099804c807260f3e01d680bfc0b5c02ff02d300bfc294c02ff0b2300bfc193402ff01c900bfc067402ff050f03a74054600be015182e680546143e0151859d805461682015183cf80262007304c5001cc130c00730aa9001cc2b8400730ab5001cc0734007301cb001cc00e408b1003d8262800f60986003d80c2800f60c1e003d850f800f6002e003d82e6800f600aa003d8097800f614ce003d8535800f6023e003d8206800f60822003d82df800f60b82003d80e2800f603da003d801e8054611a20151832f805460c96015183cf805460f72015182e4805460d220151822c80546007205ca801ec0154007b040d001ec1044007b05c1001ec04bc007b05bf001ec1ddc007b0415001ec1314007b04c3001ec1194007b0185001ec183c007b0a1f001ec005c007b0123001ec299c007b0a6b001ec0ec4007b01e1001ec0544007b0029001ec013c007b01b1001ec13f4007b047b001ec1224007b04a7001ec1d54007b06bf001ec172c007b05c9001ec077c007b0063001ec1e7c007b0a91001ec0f3c007b06d9001ec04b4007b017f001ec00f403e306f500f8c0e5414f5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x980048007605ba001d817080076003a003d801e8011e002e00478023801ce0b86007380f4801ce10da007380ae801ce049200738261819da008f0a1f0023c00f4008f00170023c0074008f00090023c2a94008f02b10023c0d04008f03430023c2a04008f03450023c0b74008f02bd0023c0ad4008f02df0023c0064008f00550023c2be4008f00470039c130c00e704c50039c01cc00eb005f003ac1b6400eb01c5003ac037c14e10073850f801ce002e007382b7801ce012a00738205801ce081a00738208801ce0eee007382e0801ce113e05688023c287c008f003d0023c005c008f001d0023c0024008f0aa50023c0ac4008f03410023c0d0c008f0a810023c0d14008f02e10023c0b74008f) (ReplayFast.packedGroup 2 0x8f04130023c1994008f06550023c17d4008f03ad0023c0e7414c5003d8535800f614ce003d836a800f60f9a003d8327800f60c9a003d81df800f6070e003d81bd82982003b0a1f000ec02ec003b05c1000ec1dec003b0413000ec15a4003b0b4b000ec100c0ac10009800c8002600aa0009809780026143e))))
def a6 : List (Nat × Nat) := [(4,0x100067817804001f), (14,0x40019e0b602f80d805c01f), (15,0x10007f833c17c03e01d80b8046010), (28,0x4e826c11e080033c17c03b011808003e00e), (30,0x2000ff070833c17c0a0), (35,0x31003ec1ee0ee06782f816002e), (168,0x5d008f840019e0ba050018005e022010004c02000e), (228,0x4b81e00cf05b0280076036017804c02000e)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x910002c115c000b03d10002c0154000b012f0002c2be4000b00210002c1584000b0a310002c15a4000b04110002c1dec000b040d0002c1654000b04090002c1974000b03b10002c22a4000b00290002c013c000b08bf0002c016c000b007d0002c1c6c000b0005000dc1c8c00370175000dc006c00c704290031c05b400c704250031c1ba400c701250031c0ffc00c704b50031c018c0ea90021850f800860012002181de80086003200218091800861606002182e680086003a002182368008600720021826280086030a00218307800860176002180488008608ae002181e88008600aa002180978008614d60021857c8008605620021820180086159e002185298008616020021856e8008615d20021858f800860d2a00218203800860cba002182398008608ee002181d88008600520021802780086111a0021845f800860e360021802d800860f1600218002800860e460021801082c320073001d001cc002400730551001cc287c007303d1001cc0ef400730019001cc04bc0073015d001cc00e400e70073003ac0b7c00eb02bd003ac0b7400eb0aa5003ac2c5400eb06d9003ac0ac400eb040d003ac017c00eb0a310208401ce003a007380c2801ce0c1e0073800c801ce02ba0073801c801ce0a560073850f801ce00120073805d801ce07a2007381de801ce00aa00738097801ce0246007382e6801ce167600738206801ce0822007383bb801ce0b7e007382e0801ce0ad2007382b0801ce056200738201801ce0aae00738529801ce16020073801e801ce163e00738340801ce155a0073802f801ce11a2007383e0801ce094e08a8801cc007400730a1f001cc0024007303bd001cc00640073012f001cc01cc00730aa5001cc26fc007302b1001cc017c00730077001cc01f400730561001cc00e400eb056903bc401ce003a00738236801ce0032007380ae801ce030a00738307801ce143e00738004801ce01760073822b801ce07a2007381de801ce00aa00738097801ce02460073857c801ce0b9a00738039801d60b7e007583bc801d60b8600758208801d60ad200758206801d60ac2007582ca801d6080600758204801d616020075801e801d61692007581f7801d60d020075800d801d60cba00758432801d613fa03b08039c173400e7001d0039c11b400e700190039c29ac00e70a670039c1b5400e701af0039c1f3400e701b10039c061400e7060f0039c287c00e700090039c02ec00e700bf0039c154400e704570039c0f4400e703bd0039c015400e7012f0039c048c00e70af90039c01cc00eb0033003ac017c00eb01dd003ac117400eb088d003ac294400eb0543003ac197400eb0409003ac165400eb040d003ac104400eb0777003ac170400eb0569003ac230c00eb0561003ac1e5400eb0403003ac294c00eb0b01003ac14dc00eb0427003ac000c14550073800e801ce08da0073800c801ce0f9a007380d8801ce030a00738307801ce0012007382a8801ce143e00738048801ce08ae007381e8801ce077a0073802a801ce025e00738091801ce15f200738581801ce00e6007582b0801d61462007582b4801d60822007583bd801d6081a007582ca801d608120075832e801d6076200758454801d6005200758027801d6117e0075802d801d600fa0075838d801d6000a00758391801d60eae007580ba801d6003600758214801d602da00758031801d6084a00758269801d607fe00758092801d60a2606e88039c287c00e700090039c0ef400e700190039c048c00e70b030039c1f3400e701b10039c007400e701850039c183c00e700bb0039c0f4400e700550039c04bc00e70af90039c0ac400e704030039c294c00e70b010039c00f400e70b1f0039c2abc00e7065d0039c1a5400e703b10039c11cc00e700290039c013c00e7088d0039c01f40e89001d850f800760012001d805d800760032001d85338007614d6001d857c80076012a001d855280076003a00738039801d6167600758046801d602ba0075805b801d60c1e007581138047a00e70a1f0039c002400e700bb0039c006400e701230039c103400e704110039c174400e70073003ac00ec027d001d800480076012a001d8552800760032001d80978007600fe001d803a80072012b0a1f004ac02ec012b09ff004ac0ac4012b0405004ac1584012b0b4b004ac15a4012b07770209401fe143e007f805d801fe0b7e007f83bc801fe0826007f82b4801fe1696007f82018158200eb05cd003ac287c00eb0009003ac02ec00eb0457003ac0ef400eb0019003ac29ac00eb04c3003ac131400eb0491003ac174400eb0413003ac103400eb0777003ac01cc00eb0595003ac15a400eb0409003ac158400eb02b1003ac100c00eb064f003ac193400eb03bf003ac2d2400eb0a57003ac11ac1555001d82e68007602e6001d800c8007600aa001d800480076003a0075850f801d601760075822b801d6077a00758097801d6024600758533801d614d6007583e6801d60daa007580d8801d6035e0075803a801fe0066007f80ee801fe0d46007f803f802560ac2009582b4802560eee009582088025608260095820680256154600958550802560b2a009582078025607fa00958204802560cba08b0803fc0ac400ff0403003fc2c0400ff0b4b003fc00f400ff05d1003fc2abc00ff0aad003fc103400ff0695003fc2aac00ff05a5003fc11bc00ff0473003fc11ac00ff04b303c2401d602e60075850f801d600120075805d801d601220075822b801d6077a0075800c801d602460075857c801d6160600758039801d6082200758209801d6081a00758551801d61542007585a5801d60b2a00758207801d607fa00758201801d60812007582b0801d60cba007582dc801d607f6007581d8801d61162007584bc801d6005200758026820d200e70a1f0039c002400e700bb0039c154400e703bd0039c006400e700550039c04bc00e701230039c28c400e704030039c294c00e70b010039c2d2c00e705d10039c103400e7066f0039c16ac0b49) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x695000dc101c00370a57000dc11cc00370477000dc070c003701bb000dc12c40f090005800e8001608da0005801c80016098a0005850f8001600120005805d8001608ae000581de8001600320005802a80016025e000580918001614d60005858180016000a001b82df8006e0ef2001b82e18006e0822001b82b48006e081a001b82b08006e0b2a001b81588006e0806001b82048006e159e001b85298006e1602001b856e8006e15d2001b832e8006e0cde001b81f78006e0d2a001b82038006e10e6001b82598006e0a1a001b823b81e1a000b0a1f0002c0024000b03bd0002c0064000b01230002c2c0c000b001d0002c11b4000b00390002c1314000b04650002c0614000b060f0002c1544000b) (ReplayFast.packedGroup 2 0x370005000dc17340037001d000dc11b400370039000dc1314003704c3000dc287c00370009000dc02ec003703bd000dc006400370055000dc048c00370a6b000dc2be4003702b1000dc100c00370acf000dc193c00370add000dc193400370ae9000dc0efc0037))))
def a7 : List (Nat × Nat) := [(2,0x4782000cf011008003e011), (13,0x377840019e03b011008003e011), (14,0x10006780b804001f), (28,0x10006782f804001f)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4f839f8013e0716004f84078013e0352004f850182612000f00050003c2be4000f00310003c001c009f01910027c27cc009f02d70027c00e4009f001d0027c1ddc009f07a50027c104c009f049b0027c1de4009f00090027c00a4009f002d0027c1544009f03b10027c0bb4009f098d0027c17540801003183c1800c60f02003182de800c60802003181eb800c6131a003182e9800c60ace0031800e800c607f60031809e800c6028a0031849981882000f00050003c2be4000f02b10003c001c006309df0018c1e940063001d0018c0b5c006302d50018c013c0063003104f24013e0f22004f82008013e082a004f83bb8013e0822004f81128013e05ae004f81698013e159e004f83c18013e0f02004f82c18013e0c7e004f82718013e09ca004f82748013e0846004f83bc8013e0f46004f85248013e0afa004f85558013e0412004f84b98013e07fa004f80068013e0eca004f820b8013e005e004f81e68013e05ee0724800ec00e4003b065d000ec1ddc003b0409000ec1044003b040d02ca4001e0562000785678001e000a000783c08001e15f20007800380076033e001d800e8013e0f22004f81128013e1606004f82008013e097a004f82748013e082a004f82118013e0ef2004f851f8013e14c6004f80ad816c2003b0551000ec067c003b0acf000ec1e0c003b0781000ec00e4003b09e9000ec279c003b0777000ec0db4003b0369000ec0514003b0147000ec1044003b0413000ec2984003b0a63000ec1034003b01a7000ec1654003b0ac9000ec1024003b065d000ec0ec4003b0019000ec1de4003b016b000ec006c003b09eb000ec27e4003b04bd02114006609d200198014827ca000f02b10003c2b3c000f01730003c0014000f07830003c1e04000f0af90003c0024000f00210003c00e4000f07770003c1de4000f04110003c104c000f00190003c15f4000f05910003c1034000f04030003c0ff4000f05950003c1024000f065d0003c0074000f04e30003c139c000f04bd0003c108c000f07a30003c2aac000f00a50003c22bc000f00070027c229c009f08930027c06a4009f00d50027c06741575000780528001e0042000782048001e0cba000783c18001e0f02000781d88001e07f60007800d8001e000e004f809e8013e028a004f838c8013e1092004f820b8013e065e004f80638013e0802004f82a5816ea00730783001cc189400730a45001cc0ebc13cd001980108006615f2001980028006600120019820880066082600198206800660b2a00198204800660cba00188010c0b5c004302d5038c400660822001985678006602e600198002800660f06001983c08006615f20019800c800860f32002182c88008607fa0021800e8008609c60021825e800860846002183d180086155600218010800e607f60039834e800e6149200398160800e6114e00398394800e6036e003980d4800e601aa00398017800e60b36003980ce82aea004307830010c1e040043036d0010c0da4004301450010c051c00430a610010c298c0043016b0010c053c13d5001d856780076000a001d83c1800760f02001d857c8007613e6001d822980076065e001d800d800760582001d815f8007605da001d817780076131a001d81d980076038e001d8394800760802001d85318007614de001d8088800760baa001d82dd800760cb2001d819b8007606fe001d81be8007606a6001d800e80086102e0422800ec0f240fed001b80bb8006e07f6001b80a28006e028e001b82a28006e14c2001b85318006e0946001b809a80faa00330783000cc1e04003301c1000cc1de4003303fb000cc04f40c49000983c18002609d20009829c8002613e6000985818002608a60009801480026065e000984f3800260c4a000983bb80026082200098206800260b2a00098204800260cba000981d88002605da000984c6800260baa04008002c287c000b00190002c04bc000b00090002c0ef4000b03d10002c27fc000b05510002c02ec000b001d0002c00e4000b04c30002c00140037001b0010c0b7c004302bd0010c0b7400430aa50010c1b64004302b10010c10140043005f0010c28c400430b230010c10440043040d058a4006e000a001b801c8006e098a001b800e8006e143e001b80048006e0176001b81de8006e0032001b80978006e0246001b857c8006e0b9a001b800d8008600be0021803d800860042004f82b08013e0ad2004f83bb8013e0ef2004f82088013e03da004f820680542004304c50010c130c004301850010c183c00430a6b0010c0ac4004304030010c155c00430acf0010c193c00430a530010c2c0400430b230010c2b740043064d0010c2ba4004303bf0010c14ac004306950010c101c00430a570010c10ac004304270010c1434004304770010c1f04004304ad0010c129c0f09001b80028006e0072001b82618006e003a001b80c28006e0c1e001b850f8006e0012001b805d8006e0aa2001b81de8006e0032001b802a8006e025e001b80918006e14ce001b85358006e15f2001b85818006e023e001b82068006e0822001b85188006e0806001b85298006e1602001b85918006e163e052a8002c0074000b0a1f0002c0024000b00bb0002c1544000b09ff0002c0ef4000b00190002c0154000b012f0002c0014003702dd000dc0b8400370aa5000dc26fc003702b1000dc10140037005f000dc01dc00370561000dc28c400370b01000dc15a400370411000dc1dec0037040d000dc20340037040b050640016003a0005823680016143e000580048001601760005822b80016077a0005800c80016025e000582e680016000a001b800d800860b7e002183bc800860822002182b480086081a002182b0800860b2a002182018008608120b48800dc00140037005f000dc173400370039000dc007400370a1f000dc0024003700bb000dc0f44003703bd000dc006400370055000dc20440037001b0010c1584004305690010c1ddc0043077b0010c10440043040d0010c0ff400430aa90010c070c037d) (ReplayFast.packedGroup 3 0x781003ac126400eb03db003ac298400eb014f003ac28fc00eb0af5003ac298c00eb036d003ac0da400eb016904f54013e15f2004f80028013e0f02004f83c18013e010a004f80148013e0a86004f82748013e0562004f80398013e002a004f80438013e009e00758031801d6080600758585801d6097600758315801d607c600758242801d608a2044c8039c121c00e7046b0039c18ac1555004f83c08013e0e52004f802b8013e01ce004f80888013e00c6004f85558013e0c56004f82758013e009e00738242801ce0e82007380c08202a00c7084f0031c027c00c703610031c29bc1191004f83c08013e138e004f824c8013e07b6004f85308013e0c56004f82758013e147a004f85008013e090a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4f10048c0664012304cb0048c247c012309190048c1bac012306bb0048c14c4012306f70048c119c012304d30048c06a40123061f0048c2834012307350048c04dc012300ab0048c0694012306f10203401fe00ce007f802b801fe058a007f80c1801fe090a007f8438801fe0f0e007f81dd801fe0046007f8301801fe141e01b4803ac271c00eb) (ReplayFast.packedGroup 0 0x48c12940123))))
def a8 : List (Nat × Nat) := [(2,0x80033c04001f), (3,0x8f040009c02e011008003e011), (4,0x23c0ce02f0138076022010007c01c006), (12,0x47819c04e01d808003e00b), (13,0x1698aa80c705f02ec15e04700f806c00c004), (14,0xaaa0ce0270088024006), (16,0x23c05e010007c02600e), (24,0x6ee0670138044006), (28,0xce60ce0270088024006), (39,0x6ef3629a6c2fc170096040017c0af04e81fc0bc05a02a013c076024011008003e01b0090044018008), (49,0x1c0c2fc17003f81c40c805e02780f8060011), (57,0x70306700c4044011), (58,0x8003fc1c20ce05f02bc13a09a), (63,0x11106e027413408003881980b405902b00f8076030016808002e005), (72,0x3b59740b50170080037015e0ad04e826810c07103081640a0030)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5cd0058c066c0163083f0058c0cd40163002b0058c013c01630a610058c0ec4016304350058c0cec016301430058c0514016301390058c1974016307150058c298c016309110058c18b40163042b0058c25b4016301670058c1e74016306230058c122c016308130058c042c0ae900758021801d6000a00758158801d600e600758567801d6000e0075800a801d60f06007583c0801d6010e00758042801d61426007580b9801d615f200758208801d6081a007582ca801d608120075832e801d600ea00b18271802c6097a00b18211802c60f4600b18555802c6015600b181fd802c6058200b18161802c605d200b18176802c605de00b1859f802c6009e00b18017802c600ae00b182ea802c6145600b183bc802c6149200b182be802c6085200b181fe802c6114e00b18302802c60ece00b180d4802c6033a0aba8055c1e0c015707810055c021c015700850055c284c0157036d0055c0da40157013d0055c0514015701470055c24cc01570a610055c298c0157019b0055c056c015705d90055c267c01570a2b0055c04d40ef1009983c1802660f02009981b68026606d2009980a280266028e009985308026614c6009980a78026602d209ea803ac102400eb065d003ac104400eb02b1003ac2b3c00eb0015003ac001400eb0783003ac1e0400eb0087003ac021400eb0a13003ac05cc00eb0af9003ac1c5c00eb0177003ac006c00eb02c1003ac0b1400eb02e9003ac0bb400eb02ef003ac2cfc00eb0057003ac044400eb004f003ac175400eb0a2b003ac1de400eb057d003ac0ff400eb0075004cc100c013300990055c108c015707a30055c2aac0157088b0055c18140157019d0055c1e7401570abb0055c058c015704d50055c06a4015706df0055c06040e8500998177802660976009981f1802661516060a803ac0ff400eb02e9003ac284c00eb02ed003ac1e0400eb0783003ac021400eb0087003ac0bbc00eb004f003ac175400eb0a2b003ac1de400eb0057003ac00bc00eb02c3003ac0b0400eb0177003ac026400eb07a3003ac01d401570aab0055c10a4015706050055c1444015707670055c1e74015708190055c0674015701630055c06a4100d009981fe8026605d2009985098026605da009983c0802660f060099804280266010e0099817780266009e009982ea802661456009983bc8026602220099820680266159e009980b980266084600998048802661556009982758026614020099804c802ae158e00ab826782bfa013302e9004cc284c013302ed004cc1e0401330783004cc0214013305d5004cc28ac01330779004cc05dc01330179004cc271c013304a3004cc12640133060b004cc11a401330541004cc1b2c01330535004cc04a401330503030f4013e0f06004f83c08013e062e004f80cd8013e14de004f85308013e02860658800dc006c009f03b10027c0fec009f07790027c00ac009f013d0027c0514009f01470027c233c009f05d905314010e000a004381588010e00e6004380038010e002a004383c18010e0f02004380438010e010a004385098010e0b9a0043857c8010e031a004382748010e1326004383898010e0e2e004382298010e02ee004380148010e0a86004380278010e0eee004385888010e0762004382178010e0cba004382048010e0856004382ca8010e081a004382e88010e012a004383d18010e00ea004385558010e08060043804f8010e0996004380218026610920099804c802ae0b9200ab83ed802ae126600ab8172802ae061a00ab8185802ae027600ab809e802ae027200ab8544802ae076a00ab8531802ae123200ab8530802ae06c200ab81ae802ae021e00ab80ad802ae02d200ab8491802ae0dba00ab83a8802ae02aa079c804cc132c0133009f004cc021c0133081d004cc0fdc0133099d004cc152c013300d9004cc034c013300f103984010e09960043804f8010e07620043832e8010e0812004382ca8010e086e004383c08010e0f06004380428010e0a86004380438010e14260043802b8010e018e004380738010e0a96004382f78010e1062004382ea8010e07ee004381848010e0162004384678010e1472004381858010e0e6a004383ce8010e02760043809e8010e0272004380d58010e14c6004385308010e121e004380b48010e12460043836e8010e02aa004382e48010e090a0043839f8010e0f0e004380218026601f607e0804ac0054012b04e9004ac1c5c012b0029004ac2be4012b018d004ac0014012b0781004ac1e0c012b0085004ac2c44012b03b1004ac1974012b0409004ac1654012b05cd004ac1c4c012b042b004ac1ddc012b0993004ac150c012b0177004ac0ac4012b0073004ac2b3c012b0087004ac284c012b0423004ac025401330403004cc0274013304bb004cc0264015707270055c02ac016b081d005ac0c2c016b062b005ac2354016b00f1052e402ae010e00ab81fb802ae133a00ab818f802ae01c200ab808182282013304bb004cc031c01330111004cc152c013303e3054440256138e00958567802560f020095824c8025607b6009585308025600fe0095855580256013e0095806d80256099a00958048802561092009580b7802560dd60095826c80256094a009583ce802560d52009582e480256023608608048c039c012301110031401fe0f06007f83c0801fe010e007f8275801fe1402007f8407801fe1406007f84e4801fe0732007f81cb814ca009f00290027c05dc009f04e90027c0014009f02b10027c01cc009f0acf0027c1e0c009f07810027c021c009f00850027c1734009f01730027c2be4009f04110027c104c009f040d0027c1654009f066f0027c1024009f09c70027c1974009f03b10027c0b04009f02bf0027c0b14009f02ed0027c16e4009f098d0027c2cfc009f00570027c031c009f00e70027c0444009f004f003fc108c00ff07a3003fc2aac00ff009f003fc01d400ff0403003fc132c00ff05ef003fc01fc012303fd0048c13c401230091004ac186c012b0147004ac056c14c5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x3fb005ac2924016b009f005ac1974016b0537005ac10ac016b0409005ac28ac016b0027005ac1654016b05d5005ac1724016b051d005ac00bc0a3500b183cc802c60ad200b18002802c600e600b18567802c60f0600b183c0802c6000e00b18043802c6010a00b18509802c615f200b18211802c6016200b5805a803560cba00d58204803560b2a00d582e48035601a600d580bc80356165e00d5848380356027a00d580a280356028e00d58467803560bb20a628069c173401a705370069c10ac01a70a2b0069c1e54151900b58042802d607f600b58589802d606da00b581b4802d6028e00b58275802d60b2e0a628058c2b3c016304230058c1e64016300730058c1e0c016307810058c021c0163) (ReplayFast.packedGroup 2 0x2d60f0600b583c0802d6010e00b58042802d6142600b58174802d605da00b58177802d6145600b5802781752016307990058c001c016300150058c0014016307810058c1e0c016300850058c284c016305cd0058c2be4016300b1005ac1e8c016b00ab005ac2aac016b))))
def a9 : List (Nat × Nat) := [(13,0xb4c55406382f815e06602b012008e03a00f806c00c004), (33,0x37784782000be02f00ec05c022010007c024011), (39,0x70306701980c805b), (58,0x6ef31004782000be057817805c022010007c024011), (63,0xce610007883841b60ce05782800c804f), (72,0xe0611103f81c40c805e02780f8060011), (74,0xdde62108f04001fc0af02f013c076022010007c024011), (76,0x1fe0e106702f815e087), (85,0x1fe0ce057821c09e03a), (88,0x70333984782000be05d82bc07c03a017008804001f00d8048022004), (90,0x703339833809e005), (105,0x33995fc2000fe04e01fc0ac04f02400b4044011)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7470067c24b4019f01950067c1aec019f04030067c0624019f09d50067c12ec019f060d0067c062c0781006783c18019e0f02006780438019e010a006785098019e027a006780a28019e028e006784e48019e119e00678175816ea008701730021c1034008705950021c10240087065d0021c0fec0087036d0021c0da4008701470021c298c008705970021c1ffc008704f30021c13ac008703fd0021c2aac0087097902f9400060066000180b980006000a000183c1800060f020001857c800060062000181588000600e6000180008010e05660043818d8010e0d020043811c8010e13ba004385378010e0036004380c98010e05ee004383b78010e05e2004382d68010e02e2004383928010e0cb2004380b78010e0732004381cf8010e0286004383838010e133e004384aa8010e134a0043826f8010e1262004384e381baa00370791000dc100400370311000dc174c00370239000dc1a0400370315000dc0c6c00370319000dc0ac400370557000dc044c003700eb000dc1e0c00370781000dc105c00370973000dc0dc40037036f000dc04ec00370139000dc271c00370667000dc1b2c00370353000dc0d440037034d000dc100c003707ed000dc2adc0037023d000dc1e8c0c91000180028000615f200018018800060562000180398000600660001801c80006003a000183bb800060f4a0001820880006081a000182ca800060002001b81608006e057e07288000c0014000307830000c00cc000307a50000c1dbc00030acf0000c044c000300fd0000c05cc000307810000c2be4000303fb0000c0db4000303690000c04f4000301450000c051c000304170000c298400030a630000c10040003019b0000c165c000307b50000c1ffc000304f30000c13ac000303fd0000c103c00030aab0000c25e4000308b10000c1ca4000301950000c029400030001000dc26dc00370425000dc02640037080f000dc108c0037014b000dc12f4003704cd000dc101c00370841000dc11f4003700cf000dc22240bb1000780028001e0f06000783c08001e15f2000780038006e010a001b80438006e002a001b800d8010e0322004385818010e00ea004382488010e09da0043824d8010e0086006780618019e017e006782118019e13660067853a8019e0b72006782b48019e0eee006782088019e081a006782ca8019e08120067832e8019e07f6006782cf8019e028e006781eb8019e132e0a7a8021c005400870b030021c0014008707810021c1e0c008700850021c1c5c008701770021c010c00cf05b90033c2c6400cf0067006ac0ac401ab0581006ac0f4c01ab099303bc4019e002a006783c08019e0f06006780428019e1622006782088019e081a006782ca8019e0812006784e38019e02e6006780398019e016a0067859f8019e0ef6006783bc8019e00ce00d58412803560a2e00d581e380356141e03fe8021c0054008700050021c1e0c008707810021c021c008700850021c284c00870af90021c0254008700290021c010c01ab03b1006ac28c401ab065d006ac104401ab0409006ac10340b29009583bc802560b7e0095820880256081a009582ca8025608120095832e8025607f6009581d880256027a009580a280256028e0095801580256119e009582ec8298a00870af90021c00a4008700950021c0ec4008704110021c19740087040d0021c16540811001b80038006e002a001b80028006e0f06001b83c08006e010e001b85098006e00360043816b8010e0636004383208010e0042004383f98010e0eee004380cf8010e0826004380588010e08460043853f8010e14f20043820b8010e02760a7a800dc001c00370015000dc001400370783000dc1e0400370087000dc021400370a13000dc05cc00370af9000dc01d400370043000dc067c003703d1000dc115c003700c3000dc023c003700bf000dc02c4003709b3000dc29d4003705b9000dc15a400370777000dc10440037040d000dc165400370409000dc1974003703fb000dc0ec400370369000dc04f4003709f5000dc00a4003500b1851f802c614c600b180ad802c6102e00b18369802c606fe00b180b48298200870af90021c0014008700070021c01d4008700150021c1e0c008707810021c021c008700850021c010c016305810058c1ddc016304110058c1034016305950058c10240163065d0058c02ac016302ef0058c16e40163098d0058c157c016303d30058c107c016309930058c0dfc016301430058c0df4016301450058c04e4016307790058c298c01630a7b0058c205c016309110058c273c016309970058c108c016309c30058c2a2c085100ab82c0802ae0eee00ab8208802ae002a00ab83c1802ae0f0200ab8043802ae010a00ab8509802ae02f600ab81d8802ae07f600ab81b6802ae06d200ab809e802ae028a00ab80a3802ae126600ab820b802ae083e00ab820e802ae14c600ab853d802ae0d0600ab82eb802ae0b3e00ab80d3802ae0ffe00ab82cb802ae132e00ab8537802ae063e00ab8331802ae07fa00ab8275802ae12f200ab8538802ae013e00ab834f802ae111600ab8211802ae01320404803ac1e0c00eb0781003ac021c00eb0085003ac284c00eb060f003ac174400eb0413003ac103400eb0777003ac165400eb0409003ac197400eb03fb003ac04f400eb0145003ac051c00eb08cf003ac16ec00eb02eb04e44010e008600758002801d6056200758039801d6159e00758003801d6002a007583c1801d60f0200758043801d6010a00758509801d60b9a0075857c801d600ea00ab83bb802ae0b7e00ab83cc802ae016a00ab8058802ae09c600ab825e802ae084600ab83d1802ae015600d5855580356120e00d581fd80356149200d5804f803560cba00d5829b80356085600d5820480356145600d582ca803560f2a00d582e480356001a00d5828d80356005e00d5802b803560b1a00d581f082a22016300050058c001c016302b10058c01d4016307770058c02d4016300430058c16fc016300150058c02c40e2d) (ReplayFast.packedGroup 3 0x730067c010c019f04110067c1ddc019f00670067c0fec019f065d0067c241c019f00850067c069c019f00d50067c150c019f002d006740356097a00d58039803560f0600d583c080356010e00d580898035601d600d5801980356133a00d5803180356103a00d5831582aaa019f00050067c0004019f00670067c243c019f018d0067c0ac4019f0acf0067c108c019f04bd0067c01cc019f00150067c1e04019f07830067c0214019f0a130067c044c019f007b0067c066c019f01050067c2984019f06110067c0dfc019f037d0067c0e04019f01390067c2aac019f062b0067c13ac019f01590067c2504019f01830067c034c019f04850067c1b44019f06cf0067c271c019f08ff0067c28f4019f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x7f8089801fe01d6007f8067801fe14c6007f809d801fe0286007f8467801fe14c2007f83ca801fe0b76007f8537801fe063e007f8175801fe063a007f832d801fe0cf2007f8031801fe0206007f8555801fe12f6007f803f8185a019f02b10067c2b3c019f04230067c2be4019f00050067c0004019f07810067c1e0c019f00330067c0054019f) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x7f8567801fe0846007f825e801fe15f2007f8002801fe0f02007f83c1801fe0066007f8000801fe002a007f8039801fe0086007f8208801fe0eee007f8042801fe1426) (ReplayFast.packedGroup 0 0x1fe0562))))))
def a10 : List (Nat × Nat) := [(0,0x23e10005f02bc0bc04e011008003e011), (3,0x47820002e011008003e011), (13,0xdde11f080033815e04e024007c026011), (33,0x38197e02200c705f02bc09e0470180088040012008803800c004), (51,0x339833810e04f), (58,0x33815c04f0170088024006), (63,0xdde11f08003f817c0af02f00ec04402000f8048022004), (74,0xc705d01980ac04802380e804401f00d804800c004), (85,0x377155019c0be057817809e02200f804400c004), (88,0x2000ff06f031c17c0af), (106,0x70308f83380fe06a032017809e02200f8044014004)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x10060c12440183001b0060c1604018302b10060c2b3c018304230060c01cc018305570060c019c018309070060c1054018300070060c00cc018300150060c01fc018307830060c1e04018300870060c021401830a130060c03ac018301a70060c0354018302e70060c149401830a2b0060c077c018309bd0060c18ac018309d7006940136002a004d83c1801360f02004d8043801361426004d80218013602f6004d83bb801360ef2004d820880136081a004d82ca801360812004d832e8013607f6004d81d88013606da004d81b480136027a004d80a3801360052004d849980136082e004d85318013614f6004d84cb801360846004d831e8013603be004d8315801361086004d80ca8225a00370af9000dc001400370043000dc00040037049b000dc124400370007000dc00c4003702b1000dc2b3c00370423000dc013400370791000dc006c018302310060c1004018301930060c10540183077704ec4013615f2004d8002801360086004d8000801360922004d8018801360562004d8567801360846004d8039801360aae004d824d80136098a004d8260801360322004d8003801360226004d80758013600b2004d8019801360f06004d83c0801360072004d800e801360ef2004d83d2801360ede004d80568013607f6004d802680306027a00c180a280306028e00c180cf803060aa200c1805e80306018200cf820b8033e14c200cf85318033e147600cf82008033e109a00cf83ca8033e0bb200cf80ca8033e11ce00cf81a88033e069a00cf85558033e099a0a948056c0b04015b02bf0394401360062004d8158801360f06004d83c08013607f6004d81d88013606da004d81b480136027a004d80a280136028e004d820b8013614c6004d8200801360f2a004d85378013600ea004d81d780136065a004d832c801360692004d81a580136009a00ad8315802b60c3a00ad8555802b6026200ad8433802b60356099e8026c0134015b0485039e401d614c2007580cd801d6056200758567801d60f06007582dd801d60bb2007581a9801d606a2007583a4801d610ce0075844880a82008704130021c1ddc00870043003ac190400e9004382098010e0eee00438112800e2000300070000c00cc000300050000c1e0c000307810000c2be4000300010021c067c008700b10021c010c015b0a130056c021c015b00150056c030c015b007f0056c108c015b09b30056c1fec015b05690056c1ddc015b04110056c1034015b05950056c1024015b00690056c1974015b031b0056c29fc015b0a790056c105c015b013b053d401a60f06006983c0801a607f6006982cf801a6028e006981eb801a6132e0a7a8021c0014008707810021c067c008700b10021c00cc008707830021c2be4008700310021c0ac400870acf0021c01cc008704230021c02f4008700c10021c28ec008700430034c0c6c00d307910034c1a0400d302390034c277400d3001b0034c29bc00d304010034c064c00d309e303b74010e000a004383c08010e033e004380588010e15f2004380188010e0562004385678010e08460043805e8010e1476004380398010e0aa2004383c18010e00720043800e8010e13ce004384f48010e0eee004383d28010e1266004381b68010e06d2004380a28010e028e004382088010e0ede004381fc8010e14c2004385318010e0802004384748010e0f6a004382cb8010e0ffe004382dd8010e0dfa004382758010e07fa004381508010e032a004384bc82122000300070000c00cc000300050000c1e0c000307810000c000400870a130021c0214008700150021c01fc008700430034c1a0400d306410034c1ddc00d304110034c01a4015b05730056c105c015b03f90056c04f4015b01390056c2074015b05370056c2984015b03fd0056c271c015b04a50056c2404015b091f0375401a6063600698537801a60f06006983c0801a6010e00698075801a6056200698034802b60f4600ad8058802b6155600ad83cd802b614c200ad80a7802b6071a00ad8201802b60b4200ad83e18196200d300730034c2b3c00d301130034c03ac00d307830034c1e0400d304230034c12f400d300690056c0e64015b03970056c04ec015b00ab0056c2aac015b05250031402ae09d609508034c2b3c00d304230034c01cc00d306410034c1ddc00d304110034c0c6c00d30a6f0034c1a0400d307830034c1e0400d300870034c042400d300eb0034c01a401570a630055c1964015705250055c2aac0157062b0055c13ac015706070055c0564015709410055c060c0157061b0055c1b3c01570aff0055c243c015708ef0055c26b4015706d10055c24b4135d007f83c1801fe0f02007f8043801fe010a007f8160801fe057e007f82dc801fe131a007f8351801fe0e52007f804f801fe090e007f8039801fe0c56007f8158801fe03be007f820f801fe02860a7a8021c001c008700010021c001400870af90021c010c00ff0581003fc02ac00ff0777003fc197400ff0411003fc102400ff040d02ca4010e000e004380008010e002a004380028010e0f06004383c08010e010e004380428010e0192004380198010e02e60043857c8010e0562004380398010e0086007f8208801fe0eee007f803f802b60f4600ad8058802b6155600ad83cd802b6013e00ad8530802b6033600ad81c6802b6029e00ad82d0802b6080600ad8531802b610b600ad82f7802b60bb200ac803fc2be400ff0005003fc001c00ff0001003fc1e0400ff0783003fc00cc00ff0015003fc0ac400ff0073003fc010c00ff0411003fc1ddc00ff0067003fc0fec00ff065d003fc102400ff0595003fc241c00ff0433003fc2b3c00ff0087003fc021400ff0a13003fc173400ff0423003fc01fc019f05bf0067c1e64019f09110067c1724019f081d0067c034c019f0a2b0067c271c019f04a30067c240c019f09bd0067c1b84019f08ff0067c0624019f09830067c1264019f04d30067c100c019f04270067c2744019f009d0067c1c44019f05c10067c1f5c10d9) (ReplayFast.packedGroup 3 0xc180d881b72009b00050026c001c009b00330026c006c009b00150026c01fc009b07830026c1e04009b00870026c2be4009b00430026c0004009b04910026c0134018300c30060c108c018309b30060c1fec018305690060c01a4018307770060c1974018304110060c10240183040d02ca40136000a004d8003801360066004d800d80136002a004d803f8013615f2004d8021801360002004d824d801360922004d80c8801360226004d8075801360f06004d83c080136009a00c182c08030600ce00c181588030607f600c185678030600e600c1832e80306084600c180608033e14c600cf81cc8033e072e00cf809d8033e015600cf85558033e0a4a00628060c2be4018300050060c010c0183))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xc18039803060cb200c181a480306069600c1829280306048a00c18315803060c0e00c180ac80306128200c18242803060e7a00c18367803060e8e00c180c08030611e6) (ReplayFast.packedGroup 0 0xc1853180306063600c185378030605b200c1816b803060f0600c183c080306010e))))
def a11 : List (Nat × Nat) := [(0,0x8002f815e02e011008003e011), (13,0x40009c02e011008003e011), (33,0xce05700b8044006), (38,0x40005c022010007c024011), (52,0x1da8d88554067019800c004), (58,0x3779ac42fc0eb06b033817807f02f015809c03e), (63,0x88033809e022010004401c005), (85,0x2000f107703a01900af), (86,0x220030010004401c005), (96,0x38185c027412c080039819c0b005781fc09e03e01d8088026011)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7809e8001e0072000780188001e08da000780098001e0952000780038006e0982001b800d801360672004d83b6801360b5a004d81d78013600be004d808a80136082e004d8004801360802004d83bc80136055e004d803a80136091e0a74800dc001c003704c5000dc001400370781000dc1e0c00370af9000dc000400370185000dc183c0037001d000dc0fec00370147000dc298c00370145000dc29840037013d000dc0ec400370031000dc0ac400370acf000dc11b400370013000dc013400370033000dc0164003700eb000dc1dbc00370417000dc100400370795000dc29bc00370659000dc0d1c00370349000dc0d2c0037001b0067c18ac019f061d0067c0a9c019f07c30067c0a8c019f06c10067c1a64019f075b0067c1cd4019f00dd0067c0654019f0967021140136000e004d8002801360f02004d83c18013615f2004d800080136030a004d830780136003a004d81fd80136028e004d853180136034e004d80a28013614c2004d80cd801360072004d83bb801360822004d8206801360b2a004d809e801360062004d815880136159e004d8236801360026004d82548013613e6004d8229801360012004d80bb801360a8a004d8197801360ef2004d84c080136138e004d82ec80136091e004d80b580136100e004d8200801360846004d83118013607ae004d81ec80136082e004d8226801360ede004d808880f8a000f00050003c1e04000f07830003c2be4000f00010003c0614000f060f0003c0074000f03fb0003c051c000f0a630003c04f4000f01450003c2984000f09350003c066c000f00390003c1ddc000f04110003c1034000f05950003c24cc000f00310003c0ac4000f0acf0003c11b4000f00130003c12a4000f00070026c108c009b01690026c0134019f033f0067c0ce4019f076d0067c16b4019f03af0067c1114019f005f0067c0334019f09f30067c0024019f01770067c1514019f07790067c271c019f04a30067c1bbc019f03eb0067c053c019f03a70067c100c019f0abb0067c11c40a95004d8002801360f06004d83c08013615f2004d800080136030a004d830780136003a004d81fd80136028a004d853080136028e004d8531801360062004d815880136159e004d8003801360846004d80b480136027a004d81d88013608da004d800980136009a00cf80198033e00b200cf80758033e0ede00cf820b8033e080200cf83ca8033e14de00cf832c8033e068e00cf81a48033e069600cf800d8033e0c5600cf830e8033e054e00cf83e18033e054600cf80a78033e0d8200cf83698033e0f3a00cf80d58033e08de075a8026c0014009b07830026c1e04009b0af90026c0004009b01850026c183c009b001d0026c0fec009b01450026c2984009b01470026c298c009b00310026c0ac4009b0acf0026c001c009b04230026c05a4009b013d0026c24d4009b019b0026c00e4009b07770026c1044009b040d0026c1654009b046d0026c004c009b04a90026c27cc009b04530026c0024009b01770026c1514009b032f0026c1de4009b09c70026c1764009b04a30026c1bbc009b04010026c0fac009b014f0026c105c009b03a70026c100c009b02f10026c2aec009b047104574001e000a000783c18001e0f020007857c8001e0002000780c28001e0c1e0007800e8001e07f6000780a28001e14c2000780cd8001e028e000785318001e027a000784998001e0072000780188001e0562000785678001e08da000780098001e0952000780d98001e000e004d819f801360672004d83b68013606a6004d82d68013606a2004d81d780136088a004d802f80136022a004d82308013610ce004d83a4801360542004d800480136053e004d823a801360c46004d84a0801360ef2004d80a682aea000f00050003c1e04000f07830003c2be4000f00010003c0614000f060f0003c0074000f03fb0003c051c000f013d0003c0ec4000f00310003c0ac4000f046d0003c004c000f00070026c00cc009b00590026c03ac009b076f0026c105c009b04010026c1e54009b0a6f0026c1964009b03470026c0d24009b034b0026c006c009b062b0026c0a9c009b00dd0026c13340eb5001b82368006e12f2001b802581d0a000f01b30003c0014000f07810003c1e0c000f0af90003c0004000f01850003c183c000f001d0003c0fec000f01470003c298c000f01a70003c0514000f0a610003c066c000f00390003c1ddc000f04110003c1034000f05950003c04f4000f00310003c0ac4000f0acf0003c11b4000f00130003c12a4000f09f30003c114c000f00090003c05dc000f05450003c0cbc000f07790003c271c000f05d90003c128c000f016b0003c1004000f03eb0003c0f5c000f03d90003c105c000f03a70003c1134000f076f0003c201c000f03610003c0d7c000f01110003c188c0e9500018002800060f06000183c08000615f200018021800060002000782488001e0036000785098001e010e000780268001e0182000780618001a0183031b0060c1e0c018307810060c108c01830a7f0060c29e4018304170060c04ec14f50007857c8001e000a000780218001e00020007824d8001e0036000780268001e0c82000783bc8001e0636000785378001e0f06000783c08001e010e000785098001e0322000780038030601d600c180608033e073200cf81cb8033e027600cf80558033e082e00cf85a78033e0ae600cf846d8033e056200cf80818033e00e600cf83318033e0a4a0aaa8060c2be4018300050060c010c018300010060c126c0183001b0060c0134018306410060c1de4018304ed0060c1dec0183031b0060c0054018307830060c1e04018300870060c021401830a130060c1244018304c50060c130c018301910060c001c018301130060c03ac018300c90060c01ec018300590060c00cc01830a630060c29ec018300c10067c0ac4019f05730067c105c019f03710067c0dbc019f01390067c181c019f0a610067c29c4019f0b4f0067c203c019f04cd0067c2d6c1679) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x782368001e0026000782548001e000a000783c18001e0f020007857c8001e00720007800e8001e0eee000781fd8001e0762000782088001e027a000780a28001e028e000782068001e14c2000785318001e0b2a000780cd8001e000e001b80cf8006e0aa2001b800c8006e0066001b802f8006e0ede001b83b68006e082e001b82ec8100200330781000cc1e0c00330147000cc298c0033013d000cc051400330a61000cc24d400330185000cc183c003304a9000cc27cc00330019000dc05dc00370545000dc1de4003709c7000dc05ac0ddd000780028001e0f06000783c08001e15f2000780008001e030a000783078001e003a000781fd8001e028a000785308001e0336000780a38001e14c6) (ReplayFast.packedGroup 2 0xf00010003c11b4000f00130003c12a4000f00050003c1e0c000f07810003c2be4000f00310003c0ac4000f0007000dc0c6c00370791000dc08e400370b03000dc29bc00370401000dc00cc0037005f000dc1dbc0037076d000dc105c0037013b032c4001e0002000780c28001e0c1e))))
def a12 : List (Nat × Nat) := [(0,0x20002e011008003e011), (3,0x20004e011008003e011), (12,0x19c8b4c11e06f033810e04e017808003e00b), (96,0x1fc0ce03f0198090013)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7770020c1604008300670020c0ac4008309070020c118c0083062b0020c060c0083076b0020c034c00830b5f0020c0354008309c70020c100c008305430020c1264008306c30020c066c14c10029802f800a60f06002983c0800a6010e00298042800a6030a00298307800a608da002980dc800a607f6002981d8800a6028a002980a3800a6107a00298530800a60c5605e4800dc001400370783000dc1e0400370007000dc021c00370085000dc284c00370001000dc06140037060f000dc11b400370013000dc12a4003705cd000dc2be400370717000dc05dc0037004d000dc105c0037001b0014c1304005304c50014c0104005300290036c160400db00670036c0ac400db03fb0036c2b3c00db065d0036c108c00db048f0036c025400db07130036c10ac00db09c70036c23fc0dd5002980c2800a60c1e002983bb800a60052006d8208801b61522006d8206801b6132e006d82ca801b60846006d8204801b60926006d8247801b60ef6006d844e81de2008300010020c004c008304a90020c1c5c0083004d0020c006c008300050020c1e0c008307810020c001c008300870020c021400830a130020c06140083060f0020c11b4008301730020c2be40083017b0020c06cc008300e50020c010400db0a630036c00a400db00670036c272400db09070036c1b1c00db03fb0036c25bc00db09390036c150c00db065d0036c18b400db09930036c034c00db00950036c23fc12c100298254800a60e2e002980c2800a60c1e002983bb800a6082200298206800a60b2a002984ca800a608120029832e800a6076200298571800a60052006d8412801b60ef2006d824e81dea0083004d0020c05dc008300010020c06140083060f0020c0014008307830020c1e0400830af90020c051c008300410036c0fec00db07770036c197400db04110036c102400db040d02ca4013602ee004d8002801360f06004d83c080136000e004d804380136010a004d800080136030a004d8307801360026004d82548013615f2004d809d80136027a004d809c8013614c6004d853d80136120e004d81fd8013614c2004d80d3801360862004d832e801360336004d8204801360a86004d82ca801360892004d84ce80136081a004d829b801360f8a004d8208801360fd2004d83bb80136082a004d82b4801360b02004d8011801360f56004d857a80136029e004d82018013610ae004d80ef801360c56004d840e801360092004d82428013600f2057a8011c025c004700e50011c1ec4004701110011c045c0047045d0011c0c040125001b80038006e000a001b83c08006e003600238011801360b02004d8033801360562004d8567801360846004d80158013614c6004d83d48013606fe004d81be8205a005707830015c1e04005701430015c28fc005705a10015c0e3414c10023800d8008e000a002380038008e14260023820b8008e0002002380098008e09520023838b8008e02ee002383c18008e0f02002380438008e010a002380c28008e0c1e002382368008e15f2002383bb8008e0822002382068008e0b2a002382048008e0cba002381fd8008e0762002380a28008e028e002382a28008e0052002381678008e0056002385308008e14c60023853d8008e138e002383bc8008e126a002384cb8008e0946002380b58008e07d6002382118008e0dde002380998008e074e002380a78008e07fa0023855d8008e091600238011801360692004d83d680136013a09888011c004c004704a90011c1c5c004701850011c183c004703b10011c0b24004704170011c17740047046d0011c008c009b087b0026c0274009b04030026c1014009b06830026c29bc0cb1002385318008e034e002382548008e0e2e002380c28008e0c1e002381d88008e059e0023820b8008e0bba002384998008e08a60023802d8008e018e002382918008e0e5a002382278008e1586002381878008e0d060023821d8008e0806002382388008e0f0e0023838f8008e00da0023801181faa00370005000dc001c00370a13000dc105c00370001000dc004c003704a9000dc1c5c00370177000dc1e0c00370781000dc021c00370085000dc06140037060f000dc173400370173000dc2be40037017b000dc006c009b00670026c241c009b06c70026c0fec009b065d0026c1024009b05950026c1034009b04110026c0104009b0a630026c2724009b09390026c150c009b09930026c21e4009b05bf0026c10ac009b08ff04b04010615f20041800080106030a0041830780106000a004180038010600ce004181fd801060cba0041849980106142600418515801060f2a004180bd8010602e60041836380106120e004182c0801060562004180d980106082e004183c1801060f020041804380106010a004182368010600260041825480106028600418530801060b760041849b8010605d600418224801060082004d8026801d615560075804f801d6099a00758393801d61656007580b7801d60302090a8026c1e04009b03970026c0e64009b05810026c0ac4009b00670026c06cc009b07830026c0214009b0a130026c06b4009b062b0026c2544009b097b0026c034c009b04df0026c271c009b08ff0375401060aae004180728010608da0041802d801060122004183b5801060c5601de800dc000400370007000dc0394003701b3000dc004c003704a9000dc1c5c00370177000dc001400370783000dc1e0400370087000dc06140037060f000dc11b400370173000dc2be400370777000dc10440037040d000dc165400370995000dc10240037005b000dc018400370115000dc1974003707b1000dc0fec003703b1000dc051400370147000dc151400370029000dc0b3c003702c9000dc27f400370a61000dc298c00370a7b000dc271c00370779000dc15fc00370769000dc065400370a79000dc128c003703eb000dc077c003703ab000dc0e9c0037062b000dc2154003706cf000dc2aec0037048b000dc188c003704f5000dc1d040037078b000dc0104081d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x1b82368006e0026001b82548006e030a001b80b98006e15f2001b80bd8006e003600298019800a600b20029802f800a6005200418020801d60cba00758204801d60b2a00758206801d60822007583bb801d60b0200758033801d6056200758363801d6159e00758211801d600ea007984de801e602760079809c801e6145600798531801e614c20079829b801e60a5e0079840e801e6124600798480801e602de007982e4801e6124e090a803ac1ddc00eb0581003ac0ac400eb0557003ac019c00eb0781003ac1e0c00eb0085003ac284c00eb0185003ac183c00eb0417003ac233c00eb0795003ac013400eb0493003ac123c00eb05c1003ac16fc00eb006d003ac050c00eb097d003ac16ec00eb01df003ac0bac00eb00df0461401b600ce006d83c1801b60f02006d8043801b614c6006d84e4801b612de006d8316801b60092006d8242815d2009b07810026c00ac009b0a630026c1ea4009b037f0026c0df4102d0041802f801060066004183c1801060f020041804380106010a004180c2801060c1e00418236801060372004181fd801060762004180a280106028e00418530801060bca004183158010600960041807980106089e072a8014c006c0053005f0014c0014005307810014c1e0c005300070014c021400530a130014c0004005301850014c183c0053046d0014c004c005304a90014c2be4005301b30014c0394005300290020c1974008304090020c16540083040d0020c10440083) (ReplayFast.packedGroup 0 0x1b80028006e0f06001b83c08006e000e001b80438006e010a001b85098006e0002))))
def a13 : List (Nat × Nat) := [(13,0x4000bc022010007c024011), (17,0x19c07f039817809e04d017808002200e), (21,0x10007f839c19c0be), (38,0x2000ff067032017c086), (54,0x19cc2580e6067032017e04f01d80c005e022)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x782de8001e0802000785828001e05c20007815e8001e0f06000783c08001e02f6000784998001e082e000783108001e05e6000781788001e06ee000781bf8001e0286000781be8001e028a000785318001e121e000784e68001e08460007825e8001e000e004180b8801060036004184f98010600f6004180648010611c20041813b8010613da004184f78010610d600418130801060f320270800dc1e0c00370781000dc2a94003702b1000dc24cc00370621000dc051400370143000dc298c00370939000dc16f400370401000dc105c00370081000dc276c00370177000dc009c0037090b000dc23fc049d0007825e8001e000a000780008001e0f06000783c08001e0102000784ed8001e0682000785228001e0eee000781708001e05be000780038006e0066001b803d8006e0ede001b827e8006e0b22001b82bb809c2000f04bd0003c0014000f00010003c1e0c000f07810003c0204000f09db0003c0bc4000f03410003c2914000f07770003c27cc000f05390003c009c000f02710003c093c000f05910003c2bcc000f01a10003c12ec115d00018002800060f06000183c0800060002000782548001e0026000780038006e1426001b80438006e00360041815c8010606320041818d801060d02004184c7801061606004185378010600660041802f8010600f600418075801060082005180cf8014601860051805d80146018200518028801d606e2007581b7801d602760075803c801d6077e0075832c8101200a307930028c0c4400a3031b0028c0c6400a307830028c1e0400a300870028c021400a30a130028c105c00a306310028c014400eb05c5003ac0ac400eb0403003ac051400eb0147003ac199c00eb0557003ac2ae400eb009300ef401060002004182548010600260041800d801061606004180758010600f60041802c80106000e00418002801060c82004183c98010606220041818d801060632004183c1801060f020041804380106010a004185098010608da00418020801d6027a007580a2801d6028e0075820b801d60c6200758530801d614c60075853d801d60b8a00758158801d614f200758333801d600ea009780608025e0126009785558025e0c56009780478025e009207788049c11b4012700df04cd4023e091e008f80b48023e126a008f83c18023e0f02008f80ab8023e1282008f84048023e0dba008f81c18023e0302008f855d8023e09160574803ac001400eb0781003ac1e0c00eb0007003ac021400eb0041003ac051c00eb0087003ac006c00eb0319003ac0c6c00eb0145003ac0c4400eb0a13003ac04f400eb0417003ac171400eb0667003ac298c00eb0a61003ac24d400eb0793003ac18c400eb02b1003ac190400eb0777003ac104400eb040d003ac000400eb04a9003ac004c00eb0b03003ac1a0400eb046d003ac06cc00eb00e5003ac01d4011f04630047c0684011f0a010047c23a4011f062b0047c2504011f0a8f0047c2424011f09ab0337401060002004182548010600260041800d801061606004180758010600f60041802f8010600660041818d8010614de004184c7801060d02004181888010606320041815c80106000a004183c1801060f020041800380106010e0041850980106030a00418307801060082008f80608023e00a2008f81b88023e06de008f809d8023e0272008f85318023e14c2008f80d38023e101e008f803c8023e0896008f832c8023e103a008f82028023e0c56008f842b825a200f30781003cc0dc400f3036f003cc1e0c00f30139003cc298400f3080f003cc04ec00f30a63003cc069c00f30373003cc021400f30173003cc0b9c00f307ad003cc027400f307c3003cc117400f30969003cc05bc00f3062b003cc181c00f30845003cc269c00f304df003cc0e3c00f303830375401460c82005183c98014606220051818d801460632005183c1801460f0200518043801461426005180c2801460c1e005182368014612660051820b80146009a0051831880146091e00518158801460ef2005182ab801460092005183158014603be0051806f8014610d2005184cd8014600a2044a8024c012400f304850410401060002004182548010600260041800d801061606004180898010601920041801980106000e00418002801060c82004184c7801060d02004183c980106063200418236801060f06004183c080106036600418072801060082007981b8801e606de0079809d801e6027200798530801e6101e0079803a801e60562007985a88101200eb0001003ac001c00eb00e5003ac06cc00eb001b003ac0c6c00eb0a6f003ac12a400eb0013003ac2c0c00eb0319003ac001400eb0783003ac1e0400eb0087003ac021400eb046d003ac118c00eb0659003ac18ac00eb07ad003ac060c16bd00418072801060366004183bb8010608220041802f80106142600418236801060f060041820b801060c62004181588010608c6004183158010603060041843a8010615fe004183bc80106138e0041847f8260a00370005000dc1e0c00370781000dc001c00370087000dc021400370a13000dc00040037046d000dc004c00370af9000dc006c0083019f0020c0f44008300c30020c023c008300bf0020c02ec008300290020c1ddc008305810020c019c008302b10020c100c008309070020c2b3c008305430020c108c00830041003ac26f400eb0371003ac0dbc00eb0a2b003ac1bec00eb09c7029b401060eee004182c0801060562004182ab8010600ce0041848380106082a004183c1801060f020041804380106030a00418307801061266004184e480106009a004184ce801060726004181cc801060736004180a18010612fa00418247801060d7e004185308010603be004182df801060362004180b08010611720041806881e72005307830014c023c005304570014c0f44005301850014c183c005300130014c12a4005301730014c10440053040d0014c1654005304090014c1974005303fb0014c0ec4005309fd0014c27dc13f5) (ReplayFast.packedGroup 3 0xf82f78003e0192000f80638003e08a6000f84248003e1382000f80078093a00eb0005003ac1e0c00eb0007003ac000400eb0aa5003ac0ac400eb0781003ac04e400eb09b9003ac0cbc00eb05bd003ac257c00eb02db003ac0b7c00eb04bd003ac17b400eb00c9003ac044c00eb0051003ac098400eb04870020401460f0600518552801460562005183c0801460272005184dc80146065a005181928014614c20051809d8014614c6005182de8014612be00518278801460f32005183038014604e20051813c80146014600518266801460bde005181f28014604ee00518080801460d820aea8020c0164008300330020c0044008307270020c0c140e85000780028001e0002000785528001e0562))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xf83c18003e000e000f80008003e154a000f81588003e0f02000f809c8003e1372000f81928003e065e000f809e8003e0276000f85318003e121e000f85308003e0b7a000f84af8003e0682000f85228003e0ada000f81a28003e14de000f85828003e00ea000f82118003e0f46000f82488003e04f2000f80588003e0146000f80a78003e0f7a) (ReplayFast.packedGroup 0 0x3e000a))))
def a14 : List (Nat × Nat) := [(0,0x100011008003e011), (3,0x80032015e05e027008003e011), (7,0x8002bc0bc04e010007c02200e), (13,0x67032015408e027008c03e01b), (20,0x188019c05f02780bc04402000f8048022006), (32,0x11f02680c005a02a012008002200e), (36,0x27403e01d80bc05a013), (40,0x2fc16008003381920af05681fc0bc04e01f008c040011), (71,0x76b09604001fe0f1075836c19c0c805d819406002d), (73,0x2e0071032813c05e011)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9782c08025e0eee009782088025e081a009782058025e002a009783c08025e0f06009780428025e1426009785828025e0cda009781a28025e067a0097815e8025e056a009780b98025e02f6009783638025e00a2009785878025e0856009784928025e1422009783898025e088a009781398025e1236009784858025e11e6009784828025e126e009784118298200a309c70028c23fc00a304990028c260c00a306eb0028c1de400a304d903544004e000a001380038004e14260013820b8004e0bba001380008004e154a001381588004e0b02001383bb8004e0822001383c08004e0f06001380428004e068a001385378004e0682001381a18004e1502001385828004e082600138009801460846005183d1801460922005180ef801460056005180268014601620051804f8014614c6005181b68014606d2005180a2801460132005183db8014602b6005183ff8014614c20051820f801460f7a005184cf8014607fa005180b4801460706005182e2801460a8e005181d3801460dfe00518065801460f92079c8009c000400270aa50009c0ac4002700050009c001c002705810009c1ddc002704130009c284c002704170009c1044002700150009c1e04002707830009c0214002701b30009c12f4002700130028c00cc00a3007b0028c044c00a300970028c0db400a303690028c051400a301470028c298400a3041f0028c298c00a305c50028c1edc00a300510051c0ff4014704f10051c189c014701310051c250c01470a9f0051c1bdc0147009f0051c05bc109100518552801460562005182c0801460eee00518208801460306005180288028e161e00a380bb8028e025600a383bc8028e090a054e804bc06cc012f0aa5004bc0ac4012f0581004bc1ddc012f0411004bc2c14012f0345004bc05cc012f0781004bc0044012f03fd004bc13c4012f0799004bc2464012f0925004bc1de4012f00970051c298c014707a90051c24e40147094f0051c250c014703770051c18dc014704d70051c1e9c01470159036e4025e124a0097848c8025e09e2009781cc8025e072e009780078025e01560097837b8025e169e0097849081aa200230aa50008c0ac4002305810008c1ddc002304110008c0d04002302bd0008c1e0c002307810008c060c00230011004bc2c3c012f09d3004bc2404012f0a63004bc050c14c1001380d98004e0002001385528004e0562001380028004e000e001382c08004e0eee001382098004e14260013820b8004e0822001382068004e002a001383c08004e0f06001380428004e0fe6001380bb8004e0026009781b68025e06d2009780a28025e028e0097820f8025e14c6009782e28025e0f6e009780288025e07fa009782788025e0f32009780988025e1286009783bc8025e0dee009783898025e11f6066e8028c2a9400a302b10028c160400a307770028c104c00a307b70028c1ed400a304110028c2c1400a302db0028c0b7c00a307830028c1e0400a301830028c121c00a30b0f0028c271c00a306eb0028c05bc00a308ef0028c251c00a308430028c2a7c00a3009f0028c212400a300570028c1f2400a305fd0028c2aec04e5001380038004e0fe6001380bb8004e0366001380028004e14260013820b8004e1266001380008004e154a001381588004e0b02001383bb8004e0822001382068004e002a001383c08004e0f06001380428004e0682001381a18004e1502001385828004e068a0013819e8004e057a0013815a8004e0022001381fe8004e09e2001383cc8004e1232001384928004e0ef2001384c98004e0e26001381e98004e088a001383378004e0bb6001382528004e157e0013837b8004e0932001380d48004e121a001384908004e04f6001385a78004e03be001383118004e0d520013804e817aa00230aa50008c0ac4002305810008c1ddc002304110008c0d04002302bd0008c1e04002301830008c2c3c002309c70008c274c002308ff0008c298c002303990008c0e7c0023000f0008c1bac002304c50008c1344002307b30008c24f40e0d000f81cf8003e0732000f82608003e09be000f83838003e127a05488003c0004000f0aa50003c0ac4000f05bd0003c0014000f07830003c1e04000f04010003c001c001f02670007c004c001f046d0007c26fc001f005f0007c016c001f076f0007c105c001f01390007c26e4001f05510007c0cbc0bcd000780028001e00020007813a8001e0ba6000785528001e0562000781a08001e0f06000783c08001e000e000f82a88003e0b0a000f820f8003e148e000f80a28003e0272000f824880132000f00010003c2a94000f02b10003c16f4000f0b050003c05cc000f00050003c1e0c000f07810003c001c001f03730007c0dbc001f013b0007c04f4001f01390007c257c001f0a630007c2984001f090f0007c248c001f000f0008c05c4002300750008c09e40023046b0008c028c002300110028c108c00a304910028c056c00a300b10028c255400a3038f0028c098400a30079048540046012e00118002800460002001183c080046000e001181b98004606de001183c1800460276001185318004600ea0011813c8004608d600118552800460562001182de8004612be0011825e8004613e60011802c800460192001180898004600a20011813080046002200c7806b80f7a012f0001004bc2a94012f02b1004bc16f4012f0007004bc257c012f0005004bc1e04012f0373004bc0dbc012f0783004bc04ec012f0a63004bc01d4012f0279004bc028c012f046b004bc003c012f0171004bc04f4012f0139004bc2984012f0923004bc243c012f0173004bc05dc012f090b004bc01e4012f0261004bc1e64012f091f004bc09c4012f00250127401e602de007983c1801e6154a00798158801e60f020079809c801e6137200798192801e614c2007982de801e612be007981b7801e606e20079816d801e605be007980c1801e601ae0079849d801e60e8600798065801e60bde0079813b801e60932080e803ac05640a65) (ReplayFast.packedGroup 3 0x9782028025e012e009981b68026606ce009980a280266028e0099853080266083e0099853180266126a00998474802660b8a009981918026606420099850d8026607fe0099804c8028e07fa00a384a18028e0d8200a3826e8028e0f3a00a383118028e0d5200a383098028e04e600a380d88028e026600a3836e8028e0dbe00a383628028e093a00a3850b8028e12d600a383bd8028e081e00a380838225201330185004cc2a94013302b1004cc160401330777004cc104401330b05004cc0f54013302db004cc1e0c01330781004cc060c013309a3004cc1264013304e1004cc26440133016f004cc251c01330601004cc221401330273004cc122c1575009780d98025e1266009785528025e0562))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x9782b78025e02ee0097808a8025e019a009780358025e00c20097802d8025e08da009782548025e030a009780028025e14260097820b8025e0bba009785528025e0562009782c08025e0eee009782088025e081a009783c08025e0f06009780428025e160a009781708025e05b60097816f8025e02e6009780bd8025e0366009780728025e16a2) (ReplayFast.packedGroup 0 0x25e000e009780098025e0002009784df8025e00be))))
def a15 : List (Nat × Nat) := [(3,0x100027008003e011), (7,0xe706382f415e086), (8,0x2000fe067032015e08602780b4046011), (9,0x40019005e017008003e011), (40,0x3b599c82fc0e1067032013a09a04301fc0dc05e), (58,0x2000f107583a01a00af), (60,0x100067032412008d03881780a004e01800b4046020), (75,0x40019007f02f008003e011)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x723002ec05b400bb0527002ec01f400bb0077002ec01ac00bb0061002ec0174012f04a9004bc27fc012f00bb004bc1014012f00bf004bc0f44012f0411004bc1034012f040b004bc1e0c012f0085004bc284c012f0341004bc0d0c012f0a81004bc19b4012f0345004bc0cf4012f02e1004bc0b6c012f02bd004bc0ad4012f0173004bc24cc012f0417004bc1114012f0323004bc0c7c012f0321004bc286c012f03ff004bc025c013b0145004ec051c013b0a61004ec2ae4013b0a63004ec24d4013b0169004ec23a4013b01df004ec1bbc013b0177004ec0274013f03fd004fc2594013f079d004fc027c014707790051c04ac0147042b0051c14340e9d009f82398153a013b0343004ec0aec013b0881004ec269c013b07c9004ec06a4013b04e1004ec214c0f39009783bb8025e0822009782068025e0816009783368025e05c20097816e8025e02f6009780268025e08ca009782628025e0926009782478025e0ef6009783bc8025e101a009785068025e1452009780928025e085600978012815620067049100584004e0002001385528004e0562001380028004e000e001382c08004e0eee001382088004e0f02001383c18004e010a001385098004e068a0013819e8004e057a0013815a8004e02e6001380bd8004e0026003381b9800ce06de0033809d800ce027a0033809c800ce14c600338530800ce083a003380cd800ce1246003380198025e0826009783638025e137e0097802f8025e00b6009782b78025e02ee009780558025e012e009d81fe80276124e009d84858027602de009d8297802760a4e009d822280276013a009f804f8028e080a00a3813e8028e029e0844804bc0004012f0aa5004bc0ac4012f0005004bc001c012f0581004bc1ddc012f0033004bc104c012f09bf004bc0334012f005b004bc1e04012f0783004bc004c012f0139004bc2984012f019b004bc0214012f041f004bc1074012f036f004bc0dc4012f0a13004bc0f54012f0345004bc0cf4012f02bd004bc0ad4012f0173004bc05ec012f0183004bc2074012f09a3004bc176c012f0445004bc271c012f031f004bc025c014500ab8003802ae000200ab8552802ae056200ab8002802ae0b0200ab83bb802ae006600ab8209802ae137e00ab802f802ae0ade00ab80bb802ae022a00ab8066802ae00b600ab8236802ae0f0200ab83c1802ae010a00ab8009802ae027200ab820e802ae14c200ab809d802ae14c600ab809e802ae06de00ab81b8802ae082200ab8206802ae081600ab800a802ae160a00ab8336802ae084600ab8072802ae16a200ab8202802ae101e00ab8262802ae099e00ab824c802ae161e00ab8215802ae124e00ab8389802ae07d607788019c0014006707830019c1e04006700130019c04f40067013b0019c298c006701390019c2984006709230019c000400670aa50019c0ac4006700070019c02140067041f0019c10740067036f0019c0dcc006703710019c1604006707770019c10440067040d0019c102c006700150019c0d1400670a6f0019c2c140067066d0019c01d40067090f0019c25a40067009f0019c11ac006700330055c108c015704910055c05a40157015b0055c02c4015706dd0055c16640157014f0055c0e0c0157038f0055c06a4015707bd0055c02ac018f03fd0063c13c4018f07990063c2554018f01550063c1de4018f093f0063c1e74018f00c70065c10ac019707130065c0324105900c782068031e081600c782528031e0dd600c7835d8031e0a6200c782338031e09a600c782138031e0c3e00c7809b8031e025a00c783788031e081e00c785658101a0157046b0055c02ac018f081b0063c063c018f04850063c25740ef100ab804f802ae00ae00ab8065802ae103a00ab82ed817ba006700070019c004c006700050019c1e04006707830019c04e400670a610019c0dbc006703730019c04ec00670a630019c01d4006709690019c027c0067013d0019c243c006700850019c1074006703710019c000400670aa50019c0ac4006705810019c1ddc006704110019c0054006703450019c06cc00670b4f0019c02ac006700330063c0324018f00eb0063c044c018f08490063c2d6c018f07f10063c05bc018f04050063c06a4018f080f0063c133c018f04d10063c1264018f06f70587402ae097a00ab80d9802ae000a00ab83c1802ae0f0200ab8009802ae027a00ab809d802ae14c600ab8487802ae06de00ab81b9802ae00ea00ab809c802ae14c200ab8491802ae06e200ab8000802ae154a00ab8158802ae000e00ab82c0802ae0eee00ab8208802ae081a00ab800a802ae02f600ab838b802ae02ee00ab80558031e07fa00c782788031e0f3200c783bc8031e0e2600c783378031e138e00c782528031e123e00c7804b8031e0dee00c7837c8031e074606ee8055c0014015707810055c1e0c015701390055c2984015709690055c1334015700070055c0004015703450055c2d3c015701b30055c027c0157013d0055c04ec01570a630055c248c0157019b0055c0dbc015703710055c2a94015702b10055c1604015707770055c1044015700850055c284c015703410055c0cf4015702bd0055c0ad4015701730055c05ec015701830055c178401570b0f0055c254c015704450055c271c0157031f0055c025c015706f90055c27140157016503774025e093206ca8009c000400270aa50009c0ac4002700050009c001c002705810009c0054002707810009c1e0c002700850009c284c00270b050009c24cc002704170009c177400270013004bc26fc012f005f004bc0334012f056f004bc05dc012f00970055c108c015700990055c0514015701470055c29840157041f0055c298c015709350055c05a4015705c50055c176c0157031f0055c028c0157014f0055c23a40ddd00a381a28028e14de00a385528028e0f7a00a3804e81a4a01330777004cc10440133040d004cc0134013304c1004cc13140133048f004cc1de401330713004cc19bc013309c7004cc23fc0dd5) (ReplayFast.packedGroup 3 0x18002800060f06000183c08000602f6000180b9800060002000785528001e160a000781588001e000e001382c08004e0eee0013800980056033e001584ff8005608ae001580618005601760015821180056080a00158019800560826001584df8005600b6001582938005602de0015800a8017606e2005d81b7801760276005d809e801760272005d81df801760df6005d8531801760d8e005d853080176098a005d81c480176070e005d81c2801760da6005d81d58242a002b0007000ac005400bb0001002ec2a9400bb02b1002ec001400bb0581002ec1ddc00bb0781002ec004c00bb019f002ec2c1400bb00c3002ec108c00bb0033002ec104c00bb046d002ec115c00bb09bf002ec016c00bb))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1380188004e0562001383c18004e0f02001380cb8004e06f2001380a18004e06fa001385318004e034e0013849c8004e121e001384858004e02ee001384f98004e0226001380038004e08060013825d8004e07c6001385378004e0ce60013820b8004e0802001383c88004e13c2001381dc8004e06a6001381a881fb2000f04950003c23ac077d) (ReplayFast.packedGroup 1 0x4e0002001380028004e0c4a001383bb8004e0822001382068004e16760013848a8004e122e0013825e8004e15f2))))
def a16 : List (Nat × Nat) := [(0,0x80008003e011), (3,0x2000e106f0360190091), (9,0x4001ae0c805782180fe05e027008804001f), (25,0x10007f837818e0af), (76,0x19c823c10007f833819009a043017803e00e)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x13b0016c298c005b05bd0016c257c005b013d0016c293c005b04ef0016c245c005b090f0016c02cc005b04bb0016c15e4005b06d10016c1c74005b01ab0016c04640fd9002780028009e0012002785528009e0562002782de8009e0802002781a28009e14de002785828009e0002002780f58009e05c20027816f8009e0ada002783c18009e0f02002784998009e082e002783108009e05e6002781788009e0102002781bf8009e06f2002780a18009e06fa002780a28009e13b6002780038009e14c6002783de8009e0172002780098009e0032002782118009e102e002780c88009e091e002784b78009e13e6002781388009e04c20027803d8009e090a0576800cc12f4003304bb000cc27cc003300c9038f4004e0f06001383c08004e154a001381588004e0b7a001382008004e082e001380408004e13b6001384998004e0c42001380a28004e005a001380138004e04e20013857b8093a001300010004c0014001307830004c1e0400130af90004c00c4001302b10004c0054001306250004c1ddc001304110004c1034001305950004c2cec001306330004c004c0013060f0004c104c001304a90004c00240033019f000cc15440033000b000cc100c003300b9000cc02f400330a43000cc00d4003309dd000cc0d9c00330369000cc051400330147000cc007400330987000cc298400330a63000cc0ec4003309df000cc202400330169000cc012c00330019001fc2aac007f06d3001fc017c007f01ab0434400d6000a00358004800d60aa20035857c800d60062003583c0800d600020035800a800d60c4a003583bb800d6082200358206800d61676003580cf800d6001600358201800d6017a0035805c800d6148600358009800d6082600358254800d60c66003584f4800d6009a0035816b800d6091e003584f9800d60ef20035803d80122001704950005c23ac001705f70005c253414c1000980028002600020009857c80026002a00098312800260eee0009820880026081a0009859d800260c66000980098002608260009824480026095200098307800260b2a0009849980026006200098158800260f06000983c080026006a000980358002613ba000981b38002606d2000980a280026028e0009800e80026130e000985308002614c6000981d88002613be000980cd80026126a000980b480026034e000980258002600ee000984db800260012000b801b8002e00b2000b802f8002e0e5a000b83958002e0356000b84b88002e0da6000b85558002e0706000b81c78002e0996000b803e8002e0852000b82a28002e0016003f8288800fe1072003f83b2800fe0e82003f81f0800fe0a2a003f817e800fe00ca003f80be800fe007e0089804481f9a00fb04a1003ec23f400fb06eb003ec137c1009000984ef8002613ba0009800e800260762000983c1800260f02000980a28002614c2000981b480026095200098312800260eee0009820880026081a000982ca800260012007d84fc801f60032007d83bc801f602ee007d82a2801f60706007d8250801f611fa055c803bc125400ef08eb04b3401ae006a006b8002801ae15f2006b8000801ae002a006b8312801ae0eee006b8009801ae0826006b8254801ae0c1e006b8208801ae081a006b859d801ae0c66006b8026801ae07f6006b8247801ae003a006b83bc801ae0b06006b803d80122006b0005001ac0004006b0af9001ac0054006b0625001ac1ddc006b0411001ac1034006b0b3b001ac18cc006b0013001ac104c006b0489001ac183c006b0595001ac00c4006b02b1001ac2b3c006b0783001ac1e04006b017b001ac108c006b00350035c277400d703670035c0da400d701450035c051c00d7001d0035c261c00d70a630035c0ec400d709df0035c012c00d7006b003bc1be400ef0019003bc017c00ef051f003bc06ac00ef00dd003bc25c41555006b83c0801ae06d2006b81b3801ae0952006b824a801ae11d6006b840f801ae0d72006b827b801ae11fa006b8555801ae0a8a006b806e801ae10d2006b802f827ca006b0af9001ac0014006b0031001ac0ac4006b0acf001ac108c006b0001001ac0054006b0625001ac1ddc006b0411001ac1034006b0b3b001ac18cc006b0013001ac104c006b0489001ac12a4006b060f001ac1654006b0557001ac1e0c006b0781001ac0fec006b001d001ac0b4c006b02d7001ac0c6c006b0791001ac1a04006b0239001ac160c006b0a6f001ac1004006b00350035c00dc00d7007b0035c032400d700eb0035c105c00d700490035c0bdc00d702f30035c19cc00d702f10035c16b400d702f50035c08c400d706430035c038c00d706590035c2bdc00d703990035c0e5c00d702090035c144400d7074f0035c067400d7006b003bc100c00ef04bb038f401ae11d6006b8365801ae0a52006b80a5801ae0a320a948009c0004002700050009c2be4002700150009c1894002707770009c10440027040d0009c2cec002700310009c0ac400270acf0009c1e04002704ef0009c0174002704230009c004c00d7019f0035c02f400d70a3b0035c125400d708eb0035c17dc00d7094d0530401760f02005d8248801760056005d80268017614c6005d81b68017606d20596800ac00c4002b02b1000ac1e0c002b0781000ac0dd4002b036f000ac04ec002b013d000ac04e4002b0a63000ac241c002b0a61000ac069c002b0ac9000ac0fec002b063b000ac0074002b09c7000ac258c03a9001380008004e000a001383c18004e0f02001383128004e0eee001382088004e081a0013859d8004e09de001380098005606da001581b38005606d2001580a380056130e001582cb8298a002700010009c0014002706250009c1ddc002704110009c103400270b3b0009c13bc002707810009c2be4002709170009c245400270013000ac1ea4002b0399000ac0e7c002b000f000ac1c1c002b0959000ac267c002b04c5000ac1de4002b0931000ac1bcc002b09d9000ac23b4002b001d000ac1bac002b03fb000ac1f44036d) (ReplayFast.packedGroup 3 0x7830016c04e4005b0a610016c26a4005b024f0016c2a94005b02b10016c16f4005b095f0016c15b4005b03450016c29bc005b03710016c0dbc005b00350016c1ef4005b00b30016c26e4005b032d0016c0c94005b032f0016c1544005b013b0016c298c005b013d0016c0dd4005b095b0016c12f4005b002d001fc099c007f04bb001fc1c74007f00c9001fc0464007f09f3001fc179c007f03e5001fc05dc007f0025001fc05c4007f01b1001fc09c4007f0579001fc24ac0dbd0035824a8203a005b00090016c0014005b00010016c07ac005b03410016c009c005b07810016c1e0c005b01390016c2984005b09a90016c093c005b0aa50016c0ac4005b09b90016c0cb4005b03250016c1544005b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xaa50012c0ac4004b09b90012c0cbc004b05510012c04ec004b0a630012c04f4004b03750012c0dbc004b095b0012c27cc004b05e70012c05dc004b00250032c05c400cb02710032c15e400cb092b036f400fe09de003f848b800fe121e003f80ad800fe092206d08016c0024005b00050016c0004005b01eb0016c0d04005b00270016c1e04005b) (ReplayFast.packedGroup 1 0x4b04a90012c0d04004b07810012c1e0c004b01390012c2984004b09a90012c093c004b))))
def a17 : List (Nat × Nat) := [(4,0x100027008804001f), (5,0x2000e106f032018e091), (9,0x338190091027008c03e01b), (10,0x19c0c90270088020006), (12,0x19c07f03081780b0050027008003e01a), (18,0x23c0fa067032412204e017808c04001f), (19,0x100064013804001f), (22,0x10003f813804001f), (26,0x2000e106d83601a0091), (31,0xff07582bc122086), (46,0x2000ff06703201600af), (59,0xff070836c190091), (62,0x3701900c704e8268122087)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1770038c025400e307130038c10ac00e309c70375400b615f2002d8002800b60012002d8044800b61426002d820b800b61266002d8000800b6004a002d8319800b60f06002d83c0800b6010e002d8211800b60186002d8016801c606da007181b3801c606d2007180a3801c600ce007184c3801c614c60071853d801c60eee007180d3801c6082200718206801c60b2a00718204801c6006e00718307801c600860071800b801c6091200718037801c60ade0071802f801c601d60071843b801c60762007184ce801c60cba00718292801c60d02007180ef801c611e20071827b8207a00df07810037c05dc00df05450037c271c00f9003782778165a005b0af90016c0014005b00010016c0024005b00250016c2454005b09070016c0224005b04230016c12f4005b0a130016c105c005b09330016c18cc005b07830016c1e04005b00870016c0214005b002d001bc183c006f0043001bc0fec006f0017001bc1224006f00e5001bc01c4006f009d001bc00dc00df005f0037c032400df00eb0037c044c00df03f10037c1dac00df0a810037c267400df05250037c077c00df08f10037c13dc00df0ac50037c0e6400df0a630037c01ec00df09390037c250400df04bb0037c14b400df09090037c212c00df019d0037c271c00df071d0037c01bc013f02d3004fc0b5c013f020b004fc14440e9d006f82e6801be0872006f832e801be0a86006f8215801be066e006f8288801be0a2a006f807c801be00de07e2804ec0394013b0017004ec0fec013b0907004ec12f4013b0933004ec18cc013b05cd004ec1e0c013b0781004ec021c013b0085004ec284c013b0583004ec15bc013b065d004ec1024013b0595004ec1034013b0411004ec1ddc013b0581004ec233c013b0403004ec1e54013b04bb004ec025c013b0443004ec21e4013b0539004ec10ac013b0af7004a4025e05d6009782a58025e0c5e0097806681daa00e300090038c039400e300050038c2be400e300010038c009400e306330038c122400e300170038c0fec00e309150038c241c00e304bd0038c284c00e304170038c24cc00e305cd0038c1e0c00e307810038c021c00e300850038c125400e308eb0038c17dc00e30a610038c1ea400e3019b0038c24dc00e303990038c0e5c00e306310038c25dc00e305290038c0ac400e301a90038c2aac00e30a410038c118c00e304cd0038c160c00e305e70038c10e400e3065d0038c150c00e3042b0038c18bc00e305110038c1dac00e300ef0038c045400e3078b0038c1d6c00e308670038c01c4012f00f703f14022614260089820b802260f06008983c080226010e0089804280226159e008984cb8022605620089853d8022602860089853080226083e008980cd802260b7200898318801a2005b0af90016c0014005b00010016c0024005b00250016c2454005b04ef0016c245c005b00270016c284c005b04170016c18cc005b07830016c1e04005b00870016c05ec005b002d0044c0324011300eb0044c044c0113006b0044c0ddc011301430044c298c01130a7b0044c24e40113090f0044c242c0113007b0044c0204011309590044c1b44011309d7035e402060976008182a5802060b8a0081825e8020607d200818537802060356008180ac802060b46008180ef8020609060081842d80206166a00818199802060562041a803dc177400f70783003dc1e0400f70087003dc101400f70403003dc15cc00f70683003dc160400f70a6f003dc1ddc00f70659003dc104400f702ef003dc103400f703fb003dc165400f70409032e401ae097a006b848a801ae09de006b848b801ae004e006b8509801ae082e006b82ee801ae0f02006b80bd801ae14c2006b83d4801ae0df2006b849b801ae0732006b81cf801ae0e0e006b84be801ae133e006b8262801ae1262006b8379801ae11da006b8377801ae0362006b8427801ae1556006b80ef801ae080a006b854e801ae097605a28016c12f4005b0af90016c0014005b00010016c0024005b00250016c2454005b04ef0016c245c005b00270016c241c005b09330016c1e0c005b07810016c021c005b00850016c284c005b05830016c00b400d701430035c298c00d701a70035c24e400d7090f0035c242c00d701770035c1c5c00d703c50035c1ad400d703c30035c022c00d7062f0035c197400d703470035c0d2400d705430035c102400d705950035c103400d704110035c1ddc00d705810035c0ac400d704030035c019400d70aab0035c23c400d701590035c25040d9d0065825d80196097a006583978019602360065807880196109e00658199817a2005b04bd0016c160c005b09150016c13bc005b09170016c009c005b09070016c1734005b07830016c1e04005b00870016c0214005b0a130016c05ec005b0a610016c1ea4005b06f90016c066c005b09370016c0e64005b039f0016c003c005b07070016c150c005b09590016c267c005b04c50016c24c4005b06f30016c0654005b08ed0016c1bbc005b06eb0016c06c4005b002d0032c1c5c00cb0b190032c025400cb03fb0032c1c4c00cb042b032e400b6082e002d8499800b6078a002d835a800b60786002d81fb800b60c62002d818f800b6114204028013c1254004f08eb0379400960b9a0025859d80096081a00258208800960eee002582c0800960c82002580338009605620025846880096016a03fa8004c0004001300050004c1e0c001307810004c15b4001300090012c0b7c004b02db0012c0d04004b03450012c2a94004b01eb0012c2c14004b0a450012c29bc004b02b10012c1ddc004b05bd0012c1044004b00270012c0dc4004b036f0012c04ec004b013d0012c04e4004b095f0012c298c004b0a610012c26e4004b09a90012c1544004b03250012c093c004b00350012c1ef4004b00b30012c00b4004b04230012c05a4004b003f0012c099c004b00250032c016400cb00c90032c1c8400cb071d0032c028400cb03070032c0c1400cb050b0032c25a400cb045b0032c18a40d49) (ReplayFast.packedGroup 3 0x60f0050c0fec014301910050c241c01430a130050c105c014309330050c1e0c014300870050c017c014300eb0050c0284014701430051c25f401470a610051c066c014706310051c0ac4014704030051c2aac014700df0051c027c0147076b0317402860f0200a1802680286098a00a1804a802860c6600a1824880286008600a18244802860c1e00a1826180286120e00a1850980286082e00a18499802860f0600a180438028614c600a1853d8028600f600a180d380286133a00a1804f8028603be00a180ab82b12013f00df004fc132c0795009584758025612ce009582fb8298200e300170038c173400e307830038c1e0400e300870038c021400e30a130038c160c00e3056f0038c197400e3))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x95820b8025615f20095800080256004a009583c1802560f020095848a80256009a009580c88025609820095826280256092200958247802560c1e009580218025607f60095800b80256012a00a180508028e00e200a3805f8028e017600a38201818c2014307810050c0134014304c50050c0254014306330050c1244014300430050c12240143) (ReplayFast.packedGroup 0 0x95801680256000a00958004802561426))))
def a18 : List (Nat × Nat) := [(4,0x80013804001f), (18,0x19c0900278088020006), (19,0x1c20c8058024411c08c), (22,0x2000fe064008804001f), (27,0x1d60be057829812208e), (50,0x1fc0e206e03601a00c205e02d814009e01f), (53,0xbf03f81ac0ce06402bc12208603f817809e01f), (55,0x2d30338190091043807c036004), (56,0x2aa847819c0bc05d028011805e02780f805e022010007c00c004), (61,0x69b073038019c086030013c044006), (64,0x3a09a6c2fc1700b003bc1d60da05781fc0c205e02780b404001f), (68,0xed40ce064013c044006), (74,0x2000c8043008804001f), (75,0x8003701980c205e02a813009003e01780b4044020007002800c004), (78,0x4781c00ce064024410c07f02f013c05e022010007c00c004), (79,0x5c00e2065030813c06002f)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x36f0025c1e0c009701390025c2984009700350025c04f40097013b0025c298c009709230025c0dd40097095b0025c0dcc0097017b0025c13bc009709170025c01d40097003f0025c243c009705790025c1ae4009709690025c292c009706f90025c1b440097016f0025c24bc0097009b0025c0ea4009703eb0025c1bbc009707790025c0674116900378016800de057a00378000800de001200378002800de154a00378158800de0b02003783bb800de082200378206800de162a003781a2800de14de003783c1800de0f0200378043800de068600378540800de160a0037816e800de05be00378042800de142600378499800de082e003782ee800de00a200378025800de06da003781b3800de06d2003780a2800de028e003784c3800de14c20037820f800de14c60037801b801760bb6005d82e2801760826005d800b801760146005d836c8017600be005d803080176019a005d808a801760ade005d80bb8017600ba006b83de801ae0b66006b802c801ae04fa006b80ab825c200bb0369002ec0d9c00bb040d002ec102c00bb066d002ec125400bb08eb002ec23a400bb081f002ec1ae400bb007d002ec061c00bb04ff002ec05bc00bb042b002ec0ff400bb051101f640146033e0051805d80146001604048025c0024009700050025c00b400970aa50025c0ac4009705810025c1ddc0097004b0028c104c00a300170028c284c00a304170028c0af400a300010028c104400a3040d0028c2c5400a307830028c1e0400a300870028c0d0c00a30a810028c0b7400a302df0028c014400bb004d002ec130c00bb005d0035c017c00d706d90035c06ac00d700df0035c2b1403bd005d8028801760012005d800280176005a005d8552801760562005d82c0801760eee005d8025801760826005d800b801760132005d80bb815ba00a300090028c001400a3002d0028c2a9400a302b10028c160400a307770028c012c00a304130028c005c00a302bd0028c000400a304110028c103400a30b150028c245400a30a130028c105c00a305dd0028c102c00a30b050028c19b400a302dd0028c0b7c00a307810028c1e0c00a300850028c108c00a300e50028c1b6400a3005f0028c018400a300cd0028c043400a301150028c15bc00a301770028c016400a304050028c125400a308eb0028c002c00a30051002ec17dc00bb042b002ec298400bb07a9002ec107c00bb0937002ec23a400bb038d002ec0e6400bb0397002ec171400bb0977002ec14a400bb031f002ec0c8400bb027d002ec06a400bb04a7002ec133400bb005d0035c0ff400d709650035c1e7400d7050d03a9401760a22081a802cc108c00b300e5002cc005c00b304a9002cc05ec00b304bb002cc217400b3052d002cc152c00b3068b02e24012e005a004b815e8012e0002004b80048012e000a004b85528012e0562004b82c08012e0eee004b82088012e081a004b858a8012e122a004b85098012e082e004b82ee8012e068a004b85378012e0f06004b83c08012e010e004b81a18012e1502004b85828012e02f6004b82778012e122e004b802e8012e004e004b857d8012e0846004b83de8012e00b2004b85318012e0f52004b8025801ae1272006b8487801ae06ee006b8064801ae01d6006b8089801ae1216006b84f8801ae07fa006b84e9801ae0102006b84ac81af200b304bb002cc245400b30917002cc13bc00b30027002cc2bec00b30a13002cc105c00b30933002cc1e0400b30783002cc021400b30143002cc1c1c00b3097d002cc107c00b3006b002cc077c00b305db002cc046400b3009b038f4012e000a004b80048012e1426004b820b8012e0bba004b80168012e068a004b85378012e057a004b80008012e154a004b81588012e0b02004b83bb8012e0822004b82068012e162a004b848a8012e122e004b82778012e004e004b83de8012e160a004b802e8012e0846004b825d8012e097a004b857d8012e1266004b82058012e0cda004b819e8012e056a004b83c18012e0f02004b80438012e010a004b80bd8012e14c6004b83d48012e1272004b84878012e06ee004b81bf8012e06f2004b84858012e02ee004b84f88012e0e2e004b81fe8012e0786004b80458012e13a6004b82158012e0d7a004b82888012e10be004b84ac8012e088a004b80ac8012e015e004b854f8012e10b6004b82418012e0232004b80788012e0f1e004b83a48012e0e66004b80c58012e034a004b807b8169a005b00050016c1e0c005b07810016c0024005b00870016c0214005b00010016c2be4005b00250016c18cc005b002d0025c0dc4009703750025c0dbc0097013b0025c04f4009701390025c26f400970a630025c241c00970a610025c069c0097019b0025c26a4009700350025c14dc009709530025c262c009700a10025c1ddc009700bb0025c10440097040d0025c16540097066f0025c10240097004b002cc183c00b30043002cc0fec00b3099d002cc122400b3065d002cc1a0400b30957002cc13dc00b304a9002cc160c00b30969002cc03ac013d004b81ba8012e06de004b84ad8012e09de004b848b8012e121e004b83718012e0af2004b835c8012e0d02004b84978012e0cba004b81f58012e07f6004b83e881de2005b00050016c2be4005b00010016c0024005b00250016c18cc005b07830016c1e04005b00870016c0214005b0a130016c24cc005b04170016c0224005b002d0025c02540097036d0025c0d9c009703690025c0514009701470025c019c009709870025c298400970a630025c29ec009707770025c066c009700770025c069c009700370025c10440097060f0025c010c0097040d0025c12a4009700170025c1224009705950025c10240097006f0025c27e4009700590025c017c009700eb0025c0284009700a30025c20440097072b0025c1de40097004b0047c0ec4011f099d0047c1974011f009f0047c023c048900a380d58028e01be00a384b88077a014305dd0050c1014014304030050c1eb4014306830050c29bc0cc5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x17816e8005e068a001783368005e154a001785828005e14de001781588005e0b02001783bb8005e0822001782068005e08160017858a8005e006e001781b88005e06ea001781b78005e02760017809e8005e0272001784ad8005e14c6001785308005e083a001784d48005e006a001782158005e0f7a0017805d8005e0096001782098005e09520017800b8014600a2005980b48016600b2005d802f801760db2005d8387801760356005d806f80176030e005d82ff825a200b30017002cc15bc00b30713002cc05dc00b30779002cc123c00b3092b036f40146002e0051805d80146084600518072801460db20051802f80146019a0051808a8014610020051802c8254a009707810025c0dc40097) (ReplayFast.packedGroup 2 0x9850f800260efe000983be800260eea0009811b80026054a0009814f8002605460009820180026137600098537800260ba600098018800260a9a06608002c131c000b09290002c2994000b04970002c1b6c000b055b0002c23d414c100018002800060f02000183c1800060002000980048005e010a001780438005e005a0017816f8005e057a))))
def a19 : List (Nat × Nat) := [(0,0x40004001f), (2,0xe106382bc13e086), (4,0xe0043018009c022), (80,0x1a6c1c006a03301800b4056)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x370022c1974008b07910022c1004008b04170022c0bc4008b08ad0022c05bc008b09a50022c271c0dd500378255800de09760037850f800de0efe003783be800de0d66003781fd800de0a9a00378041800de082e00378200800de0f2a003782ea800de14de00378175800de0a960037832d800de019a0037807181daa005b0a1f0016c1894005b07770016c1044005b040d0016c0004005b04550016c1df4005b0a650016c125c005b002f0016c1ea4005b002d001bc1234147d002d850f800b60c4a002d83bb800b60822002d8206800b60002002d822a800b6092e002d8532800b6005e002d8530800b611d2002d8366800b60332002d84a6800b611ce002d8499800b60c42002d8158800b61556002d80ca800b60f52002d80d1800b60336002d80d0800b61676002d8006800b60826002d8236800b60c1e002d82ca800b60812002d83bf800b6005a00378195800de0ec200378521800de018a0037806e800de099a0037801a800de056e003783ef800de05ee0037817a800de0e6600378073800de01d20037807f800de0e4600378321800de02e2003780a5800de15820037811d800de0fea077a801ac11b4006b0a1f001ac1dfc006b065d001ac2784006b06b3001ac1a74006b02c7001ac1c8c006b005b046e400be143e002f83be800be0bee002f8473818d2005b04970016c2994005b0a1f0016c1894005b07770016c1044005b040d0016c1dfc005b09330016c2984005b06210016c23d4005b09370016c2534005b08e90016c0ac4005b01950016c239c005b06ef0016c2b3c005b0aab0016c06c4005b04230016c0374005b04cd0016c12ac005b07370016c0454005b011b0016c1ccc005b02f50016c105c005b04010016c1e44005b065d0016c164c005b02c701fd40036143e000d8312800360eee000d820880036081a000d859d800360002000d822a800360efe000d83be800361252000d826380036009a000d800280036002e000d80cb800360ab6000d80a18003606fa000d81c080036099e000d8268800360d02000d824f8003614c6000d84ba800360d6e000d84a7800360cde000d849c80036121e000d80bb800360c5a000d8006800b60da2002d8243800b60a22002d80ac800b60742002d844d800b60d92002d8484800b613c2002d80ce800b607ba002d8017820ca002f077d000bc0014002f0009000bc131c002f0929000bc287c002f0625000bc1ddc002f0411000bc1034002f0b3b000bc1654002f0933000bc2984002f0621000bc1ea4002f0a83000bc23d4002f0937000bc0ac4002f0399000bc0e7c002f000f000bc1c1c002f0705000bc2aac002f0a4b000bc1b24002f0acf000bc01cc002f0955000bc267c002f04d1000bc103c002f00a5000bc108c002f062d000bc0604002f0911000bc2524002f09b1000bc1b6c002f0779000bc0e0c002f04bf000bc2424002f06eb000bc06a4002f066f000bc0034002f075d000bc015c002f00ed000bc1e24002f0725000bc01140e69) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x6250022c1ddc008b000d0022c104c008b060f0022c1044008b040d0022c2cec008b077d0022c012c008b0aab0022c25ec0089004b82368012e143e004b83128012e0eee004b82088012e081a004b82ca8012e0812004b83bf8012e014a004b806e8012e111e004b820b8012e0802004b83c88012e0cba004b801a8012e0a9a03fa8022c00b4008b00090022c12ec008b077d0022c287c008b07a90022c0e5c008b03990022c0e4c008b09330022c1884008b02b10022c1894008b07770022c1044008b040d0022c0004008b04550022c2984008b08f50022c066c008b0b3b0022c0034008b04130022c11b4008b060f0022c1654008b04090022c1dfc008b062b0022c2544008b01830022c137c008b) (ReplayFast.packedGroup 0 0x22c1884008b02b10022c1ea4008b002d0022c0024008b))))
def a20 : List (Nat × Nat) := [(6,0x80032015e0900430138044020), (11,0x1fc0d606402bc13e0900430138044020), (22,0x8003841900900430138044020), (23,0x4001c20d7064028012004e), (26,0x57e04301fc0dc056028013805e0220100048022004), (27,0x1c0caa80ea06402180fe06102f016809c02f0168080022004), (34,0x80035819c0c804802180fe05e0270130044020), (37,0x6402180fe071030817809c02f0110080022004)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1460 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1460 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1460 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1460 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1460 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1460 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1460 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1460 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1460 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1460 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1460 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1460 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1460 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1460 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1460 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1460 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1460 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1460 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1460 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1460 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1460 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1460 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1460 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1460 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1460 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1460 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1460 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1460 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1460 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1460 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<1460 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<1460 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<1460 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<1460 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<1460 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<1460 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<1460 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<1460 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<1460 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<1460 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 46, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<1460 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<2606) : outRef i%2≠0 → outRef i/2<1460 ∧ newAt (outRef i/2)=i := by
  by_cases he0_20 : i<1280
  · by_cases he0_10 : i<640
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
      · by_cases he5_7 : i<448
        · by_cases he5_6 : i<384
          · have h := routePg5 ⟨i-320,by omega⟩
            rw [show 320+(i-320)=i by omega] at h
            exact h
          · have h := routePg6 ⟨i-384,by omega⟩
            rw [show 384+(i-384)=i by omega] at h
            exact h
        · by_cases he7_8 : i<512
          · have h := routePg7 ⟨i-448,by omega⟩
            rw [show 448+(i-448)=i by omega] at h
            exact h
          · by_cases he8_9 : i<576
            · have h := routePg8 ⟨i-512,by omega⟩
              rw [show 512+(i-512)=i by omega] at h
              exact h
            · have h := routePg9 ⟨i-576,by omega⟩
              rw [show 576+(i-576)=i by omega] at h
              exact h
    · by_cases he10_15 : i<960
      · by_cases he10_12 : i<768
        · by_cases he10_11 : i<704
          · have h := routePg10 ⟨i-640,by omega⟩
            rw [show 640+(i-640)=i by omega] at h
            exact h
          · have h := routePg11 ⟨i-704,by omega⟩
            rw [show 704+(i-704)=i by omega] at h
            exact h
        · by_cases he12_13 : i<832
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
      · by_cases he15_17 : i<1088
        · by_cases he15_16 : i<1024
          · have h := routePg15 ⟨i-960,by omega⟩
            rw [show 960+(i-960)=i by omega] at h
            exact h
          · have h := routePg16 ⟨i-1024,by omega⟩
            rw [show 1024+(i-1024)=i by omega] at h
            exact h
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
  · by_cases he20_30 : i<1920
    · by_cases he20_25 : i<1600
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
          · by_cases he23_24 : i<1536
            · have h := routePg23 ⟨i-1472,by omega⟩
              rw [show 1472+(i-1472)=i by omega] at h
              exact h
            · have h := routePg24 ⟨i-1536,by omega⟩
              rw [show 1536+(i-1536)=i by omega] at h
              exact h
      · by_cases he25_27 : i<1728
        · by_cases he25_26 : i<1664
          · have h := routePg25 ⟨i-1600,by omega⟩
            rw [show 1600+(i-1600)=i by omega] at h
            exact h
          · have h := routePg26 ⟨i-1664,by omega⟩
            rw [show 1664+(i-1664)=i by omega] at h
            exact h
        · by_cases he27_28 : i<1792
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
    · by_cases he30_35 : i<2240
      · by_cases he30_32 : i<2048
        · by_cases he30_31 : i<1984
          · have h := routePg30 ⟨i-1920,by omega⟩
            rw [show 1920+(i-1920)=i by omega] at h
            exact h
          · have h := routePg31 ⟨i-1984,by omega⟩
            rw [show 1984+(i-1984)=i by omega] at h
            exact h
        · by_cases he32_33 : i<2112
          · have h := routePg32 ⟨i-2048,by omega⟩
            rw [show 2048+(i-2048)=i by omega] at h
            exact h
          · by_cases he33_34 : i<2176
            · have h := routePg33 ⟨i-2112,by omega⟩
              rw [show 2112+(i-2112)=i by omega] at h
              exact h
            · have h := routePg34 ⟨i-2176,by omega⟩
              rw [show 2176+(i-2176)=i by omega] at h
              exact h
      · by_cases he35_38 : i<2432
        · by_cases he35_36 : i<2304
          · have h := routePg35 ⟨i-2240,by omega⟩
            rw [show 2240+(i-2240)=i by omega] at h
            exact h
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
          · by_cases he39_40 : i<2560
            · have h := routePg39 ⟨i-2496,by omega⟩
              rw [show 2496+(i-2496)=i by omega] at h
              exact h
            · have h := routePg40 ⟨i-2560,by omega⟩
              rw [show 2560+(i-2560)=i by omega] at h
              exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<2606 → wantedMask (newAt (0+i.val))=get4 s21 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<2606 → wantedMask (newAt (64+i.val))=get4 s21 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<2606 → wantedMask (newAt (128+i.val))=get4 s21 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<2606 → wantedMask (newAt (192+i.val))=get4 s21 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<2606 → wantedMask (newAt (256+i.val))=get4 s21 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<2606 → wantedMask (newAt (320+i.val))=get4 s21 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<2606 → wantedMask (newAt (384+i.val))=get4 s21 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<2606 → wantedMask (newAt (448+i.val))=get4 s21 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<2606 → wantedMask (newAt (512+i.val))=get4 s21 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<2606 → wantedMask (newAt (576+i.val))=get4 s21 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<2606 → wantedMask (newAt (640+i.val))=get4 s21 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<2606 → wantedMask (newAt (704+i.val))=get4 s21 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<2606 → wantedMask (newAt (768+i.val))=get4 s21 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<2606 → wantedMask (newAt (832+i.val))=get4 s21 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<2606 → wantedMask (newAt (896+i.val))=get4 s21 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<2606 → wantedMask (newAt (960+i.val))=get4 s21 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<2606 → wantedMask (newAt (1024+i.val))=get4 s21 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<2606 → wantedMask (newAt (1088+i.val))=get4 s21 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<2606 → wantedMask (newAt (1152+i.val))=get4 s21 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<2606 → wantedMask (newAt (1216+i.val))=get4 s21 (1216+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<2606 → wantedMask (newAt (1280+i.val))=get4 s21 (1280+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val)<2606 → wantedMask (newAt (1344+i.val))=get4 s21 (1344+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 52, newAt (1408+i.val)<2606 → wantedMask (newAt (1408+i.val))=get4 s21 (1408+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1460) : newAt i<2606 → wantedMask (newAt i)=get4 s21 i := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
