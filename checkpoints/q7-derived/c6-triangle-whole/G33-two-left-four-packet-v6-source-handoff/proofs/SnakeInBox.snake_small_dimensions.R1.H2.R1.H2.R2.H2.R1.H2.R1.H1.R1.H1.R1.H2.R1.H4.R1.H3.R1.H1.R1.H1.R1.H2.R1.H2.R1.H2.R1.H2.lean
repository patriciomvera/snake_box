import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
  let v : Nat := (if page < 10 then (if page < 5 then (if page < 2 then (if page < 1 then 0xb542d20a1099c0a0c28226689980a0099708008f123c01cf24581ce24441cb24408f24a0431b0c7032c0c892800ac42b40be027609cc662198427249fc1f307d85a907001bc15f01e2078c1e40a581ec061037b0dd03720be42f20bc42f009642570958255086821906981a4068019e else 0x1c8871532b471f1c78daf18ec63431b86393628c6b12dc4af12c84b133d84ac12b8c9e4b852890d98c2d30c028c0a2cc870a1cc800758c2a30a01d230952e04b592c94ae52884b7d2d54ae12871920984193d2de2bf92d24b152b54aa52840d208fd0d243550d3d2b44aa12830b348e7) else (if page < 3 then 0x36dce744c4d3102df4e662ddcd923650e5d4c3d3084bd92e34b652bc4abd28b2b84add2b68ab12aacaad3468abe3470a06280ca0e32d0a0d32c8a0c39bc97731d097631c8c7139593074be92f54b892d84b2d2bb4ab928a20d083f20e883620d47f734047f434107f53418800340c6b2 else (if page < 4 then 0x2f2d0b62d84b662d910902c70b1d2c789f13f649682598fa31ed87bd1ee86e31b9465c3f3cfcd3f3061818786191868f754214f72115845a3f10fb83ed4fb408fcf953d84f604c553124b992dc4afd28e3024c084c452e54b6d2be4a34bf02fb8bed371927e36a4b9b2e70bde36d4bdf else 0x353cc192ff0be02e48b022bd0a0f268891d23e884d201c72619c063d16d04ba0c0c28f08c01de3d20f4546bcf353ccd19f466119746692633c3cf0c3c3518845fd1804968ebf3af8e7b39f11484978e6b398ce6039851234950e1a38510df43791fd351503e40f51f4403cce834d4fe0))) else (if page < 7 then (if page < 6 then 0x182860717c85ee17ac5e817885dc17585c816f056015705571504538149851a143c50013bc4e11140449111443f10e041910444080ffc3f30f9c3d30f103b30e8417705c013e04a8123045c10c03f80d600051b2308cf523d38f3e3c7cf193beced73a44e8239d4e67397ce243774d73 else 0x2988a5e2964a54292ca272878a1427a09e527809dd275c9d426dc9b126a495e256c957255494f253093a24b492223688d723488cc22dc8ac226088921f87aa1e987a21e7879a1e547781dd076d1d987571d3c7451b586cd1b286c61b086ad1aa46a51a806961a3c68819e8612183c60d) else (if page < 8 then 0x364c30132bc2ff321022f08b8c6f08b0c29057414332c014231c0c63227088021d887514a44e4135428609dc25b07441c3070410303280af02b01c906a010203240ad4d3934c4d2d3463c80f033bfcee53b7cea23a7ce9b3918e443900e39334cbbc2edcbb42ebcba82d30b0f2c0ca65 else (if page < 9 then 0x10cd0248850aa44cd131497d25d44491bf495525641f521a485921441bd219485521331e4c1f485d1e74720fd33f44fbc3edcf633d7cf693b84edb26849a0267cc8f246491c39608f938f0e35233c8c739648c638ece3219b0c8e36c866d36c0c8c36b85b1362cc39156454736d8545 else 0x8302ec0bb82af01f43580b2c353016cd0e129cc000c9403f2da8acf0c4c2d811f035440201a9010803e0150cfc054d21d2388d0b46a804e017448d0d1c3140d7489b3194e5b1f8d20343ac0b044d50ec030d0ef058459f0e28620035c0ea04fc152051014c23fc0f620dc83b00981e5)))) else (if page < 15 then (if page < 12 then (if page < 11 then 0x26309030b94208081c24f092c246064c6f01bc8621188c391134ce953b64eda38a8e6c38a0e531f50f4c4d44d7e3140c512d9d3442cd4b692f413432a413422858a922c9534125a9340249896c27dd33f4cf533c4cecf1533b4bd22c989f938c5345009c03647c4cf1313c4c30d410fb else 0x127c479123c4a8439118943c918446147db0f40de02ae0e192810d123ae4ec9281503f20586f410c446c3d08f3739a119138147be1e0cd360a540371b8080f2b4c8390d306de1b6c6dd1b906dc4764cf50e20e51363c32348802d138982d62ad004f33ec4c201f800e21c04d2002c01c) else (if page < 13 then 0x43c50f33b48e1f43610f44674bd52dc47eb388d0f945b51a046c5242490d26649112673228b2827f863118c862b2a60a992a7c7e42a510c3431902c43010d9426d0c2435502f49c1271463924543692682074a0027e84a327fca0927f462e25d097525bc96d3884bd33888ed0129447d else (if page < 14 then 0xc0999021c4820140ac727ec0480994351372c3562070dcd206030d12904b6282c2be0d688021eec32945c109e1c0870c1c38bfa2e1d09c45c5176427d26f40c8ae92ba0af240d113b1bd86ff2114846211c84c1fa0c172120aea2e20bf445cd0c545c916b431d18c425d09840a502e else 0x1d90753e20ea93a9404b206d02b3168f8606b43353484e301ea0062012436311e045b011c6a31c64aa500ecded301871d1bf02bf0a782a9377c3272b54adb2b5c93632a42a50af4a400ca0acc3f88d1106c0fb0127865025f8a071b446df3ca50441854e790aa803a3ce44760c28483))) else (if page < 17 then (if page < 16 then 0x3b286eb261451d260c97d20b8d7d3bb0569322430b0cbca0a190848a314d01f0808be9129882906b90bf319c33f159d34a0d643260bd121f3148d8d48782c83eb40ae020447e0c648e13eb8bfe4d4032e237426118dcfab0cd87ff191022b0714d4120901d812e419c06b02623ea90a8 else 0x3860d0c20410e91c10e6900c8e1512cd1a10e00a102a5ce0438a4f493938c351280e1743347122a880a50210e1c2c88ab90220cfd099826334dc7fa2aa84b44604f2d109027c0a4c27b1b640453eb0ab20980c4d0d78fe30c4088e09042c93d4c1b51f88fb1486c5031c4c0341da4aa9) else (if page < 18 then 0x45601e01bf86e13c2c5c7368cacd3bad1ab31ccac62b48d0911b4bfd33dc82f1c606f330ecccd20cd0a334580ee46951a701807bc01847364058cb61a7047b19f84bb0f6504012f007340483d821cc8721ce120141412023d6504f2be52463d5ce6a462c6b61b9cd331f4c48533cca9d else (if page < 19 then 0x1c9c35c1c947031ca00702b40a2b0da0ce51c1c7053014ac82ab008934347233da8a96335cf08392404d48710e04860a112848a4628d84f203bcc5d2adccc220c0c593cb8a502abcf2f209ccc320846e90d88831205080e0dfc6ea3cb049d34743604488c750c545cd0d006e8014cd0a else 0x4d5048c01184891c905531c5c6fa)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 10 then (if page < 5 then (if page < 2 then (if page < 1 then 0x49e127803a417d49e127849e12781439278361d27849e127849e004d49e127849e127849e0f5349e12780cf927849e12783644d8c03a86803d8833b49e01ad3b780010dc07cf1ec02941f541d7391cc972e687e54044c4038f40422d2ce8439f111d44782ff2d94b6800010713570f54 else 0x49e127849e127849e127849e127849e127839a127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e082049e127849e127849e127849e004b49e127849e0efa49e127849e127849e12780d392781d5127849e12780cf527849e127849e127849e1278) else (if page < 3 then 0x49e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e1278 else (if page < 4 then 0x49e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e12783ce927849e127849e127849e127849e127849e1278 else 0x49e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e1278))) else (if page < 7 then (if page < 6 then 0x49e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e1278 else 0x49e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e1278) else (if page < 8 then 0x49e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e1278 else (if page < 9 then 0x49e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e1278 else 0x49e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e02f749e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e1278)))) else (if page < 15 then (if page < 12 then (if page < 11 then 0x49e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e1278 else 0x49e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e1278) else (if page < 13 then 0x49e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e1278 else (if page < 14 then 0x49e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e1278 else 0x49e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e1278))) else (if page < 17 then (if page < 16 then 0x49e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e1278 else 0x49e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e1278) else (if page < 18 then 0x49e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e1278 else (if page < 19 then 0x49e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e127849e1278 else 0x49e127849e127849e127849e127849e1278)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 10 then (if page < 5 then (if page < 2 then (if page < 1 then (0x4b015806c01e00c005a02a0064b015806c01e00c005a0240066b01780ac017ac07602f015f602f015802f580b405600bd603b01680af580bc05a02bbc05a02b005f602f01680ae500a803400e00600290130023480a404e025e4052027012e7017809c00f9c06e02f013ee02f013801f380bc052027bc052027003ee02f014809f501680a404b1f088c7813c03e010007c03401600747813c05e010007c03401600747813c05e01f008003e01a00747813c05e01f008003e0160074742231c04e00f004001d00d00500191c04e017007802000e80500197403a01b006db00f806c017d807403600bb601f00e806fb00f8074037f00e806c01719088c60130038010006402c01400446013005801c00800320160045701b807c02f5c03e017003fc032017003ea01d00c805620090018008002200e006002220090028008002200e00600222009002800c002200e00600222009002800c004001100700322009002800c004001100700221c08e027007802000f005001a780bc03e00f9e02f008803ef00f804401f3405a01d006cd016804401b3403a011006da01d0088036d00e80340173402200d005da011006802fa011006802e480a4022009920190088026480a401200792019004801e48044012007c8044012007,0xeb70e530def0dc10d930d660d380d0a0cdc0caf0c820c1e0bf00bc30b950b670b3a0b0c0adf0ab20a850a6f0a0b09a7094308df08c90865080107d307a50778074a071d06f106db0677061305e505b7058b055e04fa0496043203ce036a030602d802aa027d024f022101f301c60199016b013e011200e400b60088005a002c0000) else (0x1f40c205d00ee102e813403bf40c205d026fd02e816c03b840ba05b00efd03081740b7e40c205900ce102c8124033e40c2059024e102c815c033e40c205902be102c815c093c40c2051008e10288134023c40a204f008e1028813c023c40c2051027d102781240234409e04d008e1028813c09b4f097d3c2234e03701780a004f025011801d9e04f025811f3c0a204f023eb027812c0176c09e04b005eb02d813c0973c09a04b005eb02781340979c09e047003e3819c092047c702b812408f3c092047003e7027812408f41097d0425b41094d0423f41088cec25f3b096cec23f3b088ce817403e01e00ec06402a00d4e817407a01f00f00760320154e817407a01f00f007602a00d4dc25fd80dc06a0339784b65e12997847e5e11d9784465c0ae01f00c005e02a013003a5c0ae03700f806002f015009a5c0ae03700c005e02a013003a5c0ae03700f806002f015003a5c0ae03700f806002f013003a5a11f9684765a1119602b007803001680a804800c9602b00d803c01800b4054024,0xbf50bc70b990b6b0b3d0b0f0ae10ab30a850a570a2909fb09cd099f09710943091508e708b9088b085d0847083107cd079e076f0741071306e506b70689065b062c05fd05cf05a1058b0575055f05490533051d050704f104db0477041303af0399036c03560340032a031402fe029a023601d2016e010a00f400de00c800640000)) else (if page < 3 then (0xfe07d03d816ff81f40f606bbc85c6f2161bc03e010007903b01a00b0038f207703a81a7f81dc0ce037fe077033815ff81e40ee057fe07903b819ee2161b8853ee213bb884bee212db8847ee211db88446e00f004001c40dc06c03400c2e00f004001c40dc06c02800c2e00f004001c40dc06802800c3f81bc09e02fde06702780bf781ac09e02ffe06f035813ff81c40de02ffe071037813fe81b409a02de206d02680b7e81c40da02dfa0710368137e81b40d602dfa06d0358137881b40d602dfa07103681af881a4092029f207103481274819c092029f20690338127881a40ce049f2071034819ec214fb08506c213bb084bec212db084a6c211fb08476c2111b003800c205e02e01600a0020b0038010006102f01700b0020b0038010006102f01700a0020b0038010006102f01600a0020b0038010006102e01600a0020fe05f027807ff817c0ae04fbe05b027807ff817c0b604fc205f027807ff81840be04fc205f02d807f0817c0b604fae03700f805d02d015009801c,0xbd40ba60b780b620b4c0ae80aba0a8c0a5e0a300a0209ec09d609c009aa0994097e0968095208ee088a082607f807ca079c076e0740071206e406b60688065a062c05fe05d005a205740546051804ea04bc048e04780462044c04360420040a03f403de03c803640300029c023801d401a60178014a011c00ee00c0009200640000) else (if page < 4 then (0x3e817c0bc05d82a813403afb05d82cc1377c0b805b82c814c09601b7b02f81700b7059029806dec0be05c02dc14c09601b7b82dc166097f405c02d41640a404a00d3d01780b50590290128034f405e02e016a0a404a00d3b01780b005682a811802ceb05d82ac117d00b805802a414c0a40147402e01600a90530220051d20b90548226f814009f04d025811c01ede05f028013e09a047007b7817c0a004f825811c01edc05e02741340940460073701780a004e825011801cda04f0270136092045006aec13e09b045dd827413608b9f04e826c117b00a004c825812808800c6c02e014009904b0250031b00b804c825812808800c6c02e014009904a02200316e09f04b821edc13e09904bcf826412e087b0050024411c08c0440043401600a00488238110010cf04f823c1175a09d046822eb412208d045ce824411a08bca055026811c08c045802aa4132091044d4824411208799048822410f7f0b8dfc2c37f097dfc25b7f08fdfc2237e07f02000fe07a037017807d7e07f02000fe076037017807d7d0b0df425f7d096df423f7d088df01f808003e81e80e806c01e5f01f808003e81e80d805c01e5f01f808003e81d00d805c01e4081f40da05dbd843ef40fa03f01f00f6072035016af40fa03e01ec0e406a02d00eaf40fa03f01ec0e406a02d00ebf81ec0d603bfe07b035816ff81f40f603b,0xfba0f640f350edf0e890e330e040dae0d580d020cac0c7d0c270bd10ba20b4c0af60aa00a4a09f4099e096f0940091108bb0865080f07b9078a075b072c06d606800651062205f305c4056e053f051004e104cb04b5049f04890473045d03f90395037f03690353033d032702c3025f01fb01cc01b6015200ee008a005c002e0000) else (0x3440a37e03fbd01edd80eee407366033b1018d680b6ac0574e027a5012d080867c03f3a01d9b00dcc80665c02f220118d006c5802e240130e0078003fc1f40f607702f80fd0007f83e81dc0de05f01fbfc1f60df05fc001fa0fa07a037017807c8003f41e80ec06e02f00f9fa0fb07682f7fc1f60eb05dfe83ec1d60bbff07e83ec177fe0fd07d83ae000f907b03d01b00b803c7c83d81e80e806c02e00f10007c83d01d00d805c01e3e41ee0e905cff83dc1ce0b7ff07c83dc16ffe0f907b839e000f107703b01a00b00384001e20ee0740340160070fc07683a81c80cc05601b3f01e00ed072033015806cf107683ac15bfa0f107683afe81dc0ec075832815406af807803a41cc0e406401a3c01d20e60720320150068f807483981c80c805401a3c41d20e7054fc83c41d20e78003841bc0dc06c03400c10007083781b80d80500183fc1be0cf04ff0837c19e09fff070837c19fe00e0068833019009002878834419e091e1068833c123e20e1068833fb81bc0d0067832818c08eee06f034019e0ca047013b7c1a20cf027f5833c19608b,0xc9a0c850c700c5b0c460c310c1c0c070bf20bdd0bc80bb30b9e0b890b740b5f0b4a0b350b200b0b0af60ae10acc0a750a1e09ef09980941091208e308b40885085607ff07a90752072306f406c50696063f05e80592053c050d04de0488043203dc03860357032802d1027a024b021c01ed019701680139010a00b4005e002f0000)))) else (if page < 7 then (if page < 6 then (0x1aa0980398063c01aa09803800635417409801d00635416c09801b00635416809801a00635415c09801700635415809801600635415009801400635413002300c6a827813001e00c6a827013001c00c7e03540f8013f806a81e0027e00d5038004f5419c04e009ea82e8074013d505700b8027aa0ac016004f54150028009ea827803c013d504e0070027aa09800c004ff81aa09003f0043e01aa09003c0043541200730087803541200700086a82400ca010d505d0240074010d505b024006c010d5057024005c010d50560240058010d50540240050010d5048008c021aa09e0480078021aa09c0480070021aa0980480060021aa0900098043f01aa07c002fc03540f0005d505d00e800baa0b401a00175415c02e002ea82b0058005d505400a000baa09e00f001754130018002ea8240020005e3831b8e046808207fc0fffa07dfb03dfc81e7dc0efe2071ef037f681b7ac0d7d2069e7033f081877c0bfaa055,0xb0d0ade0aa20a660a2a09ee09b20976093a090b08cf089308640835080607d707a80779074a071b06ec06bd068e0652061605e705ab057c0540050404c8048c0450042103e503a9036d033e030f02e002b102820253022401f501c6019701680152013c0126011100fc00e700d200bd00a80093007e00690054003f002a00150000) else (0x7e035415c07c0177c035415c0780176a82b80e602ef006a82b80e002ed5057019405daa0ba05700e805daa0b605700d805daa0b405700d005dfc0d505601f8059f80d505601f0059f00d505601e0059aa0ac03980b3c01aa0ac03800b3541580650166a82e815803a0166a82d81580360166a82b815802e0167f035415007e0147e035415007c0147c03541500780146a82a00e6028f006a82a00e0028d50540194051aa0ba05400e8051aa0ae05400b8051aa0ac05400b0051fc0d503f008ff01aa07c011fc03540f0023f006a81c0047aa0ce027008f5417403a011ea82b805c023d505600b0047aa0a8014008ff81aa09e03f007bf01aa09e03e007be01aa09e03c007b5413c07300f78035413c07000f6a82780ca01ed505d027807401ed505b027806c01ed505a027806801ed5057027805c01ed5056027805801ed5054027805001ed504f008c03dfc0d504e01f8039f00d504e01e0039aa09c0398073c01aa09c03800735413806500e6a82e813803a00e6a82d813803600e6a82d013803400e6a82b813802e00e6a82b013802c00e6a82a013802800e6a827004601cd504f027003c01cfe06a82600fc018fc06a82600f8018f806a82600f0018,0xdef0db30d770d480d0c0cdd0ca10c650c290bed0bb10b750b460b0a0adb0a9f0a630a2709eb09af09730944090808d9089d0861082507f607c707980769073a070b06dc06ad067e0642060605ca059b055f053004f404b8047c0440040403c80399035d032102f202b60287024b020f01d30197015b011f00f000b40078003c0000)) else (if page < 8 then (0x39815ee813401bb40ba04d9a04b006ed026812f4812401364092009d2059024c90238026c812408f9400b3400b9409b2400b94093340939808eb011ce023940479804f6013b804e580ac0175806c017580340171c04e0078e017003ce017003ca005a8017400b20058c00f60078c00b3002d8017811bbf621ac7581a772f192ff81f80d503f01f3f81f00d503f01e3f01f00d503e01e3f81aa07e039fc03540f0073fc07803540f8070f807803540f0070f006a81cc0e1fc0d503f0197f01aa07c032fc03540f0065f006a81c00cbaa0ce032813bf01aa0ba03e00ebe01aa0ba03c00eb5417407301d78035417407001d6a82e80ca03af006a82d80e0036f006a82d00e0034d505b02d006c034fe06a82b80fc02e,0x8a2088e086d084c082b080a07e907c807a7078607650751073d07290715070106ed06da06c706b406a1068e067c066a06490629060905e805c705a70594058205710560054d053c05290517050604ee04d604be04a6046a042e03f203c303940358031c02ed02be028f02600231020201c6018a015b011f00f000b40078003c0000) else (if page < 9 then (0x12e05701c80dc06401f00ec06e030017808802400e00271c0ae04ffe07c03dc1e40e606b7d02f81760b2055026bec1d60abed07582afec1da0ebef07683afa41ce0a7e9073831fdc1d20e7eb073ea8257d41abba0d5d906aea824fcc1abb60d5d706af503681980cb045012b981ac0c8063821808dca0d5d5066ea83272c13608bab04d822f2c11a08b9b046822e5c1120878f044821e2c10fec0e7d40e7ec0d602bde06b015ed03580af681ac0979c08e027ee067013f7034819f28097a8197681979808f3808f5819f2808f9819738196d812c037ec0b604bf605f02ddd02d806fd81740b7740b604bbe05d02dd902b805fb81640af640ae047e6013b6013e605bae013,0x821076f074c070306ba0698067606540632061005ee05cc05b705a2058d05780563054e05390524050f04c6047d04680453043e041c03fa03d803b603940372035d03490335031402f302d202b10290026f024e023a0226021201fe01ea01d601c201ae019a017901580137011600f500d400b3009200710050003c002800140000) else (0xc804c02401120860046602b013808d04500333015809c04802340191c01e008003a0130065f81fc08003f81900c205902b815009e04c01f00880092e03f813c07c03b01800bc05a00e9600f006002d01180325c07f02780f806002f015003aaa013c03e00f0026c506d03580fe05f027dc010007f03881a009e030008df810007f039813c07d3c08003081780ae05001f008003e019007554088014006002d010006402200e0025e01f008003f81e40d005801c00dee00f006782000e206502780c38010006102f0140092047018008002200e9601940780300168032c008003e81840bc04f0100074023e00ae04001c40dc06c02800f806002f015003b7817c0a004f825811d1002380c0040011006001eaa044012005001800b4052020008803800955022009002800c004001d00c804401c004aa802f008803c0099cc1980c8038814409fb40d602d015800ba681ab550047bc0be04f8003fc1f40ee06f02faaa04b815c06e01f00c005e02d014803800955009e02f007801220050027813406002d010007c0232e05700f806002f011803a20090024811c060020008803a5c0ae033811c07c030017803a5c0ae03700f806002f011f1c09e049fe06f033f1825c06e03580bc05a01fe3839c19fc20de06a8340141e005f007683a81c80cc0564001c20d50680283681ac0900080016000e106f0354141e00da06b02480e0005d604f026012e08600b5f027803f541700a004c8258031b40d604c006000bb40d604e007000bb40d605d00e800be40da06b02480b4056002f203501980ac04e002ed035819c04e002cd80ec03e01c00dc064026da04f013803c005b002000c205e02c01400416004001840bc05c0280082aa002800c00488024009e0300100044018008,0x142413db1392134912ff124d11dc1192112e10ef10a3103f0ff50f6b0eeb0e7a0e160d8c0d420cd10c3a0bf10b9a0b0d0a800a4109f509b909a109890968091e0891085207e1078a072606c2066b0648062705d005ad05710560051704da049e0461041803cf03ae0365032902ed02b1025b021301d70180014400ed009600640000))))) else (if page < 15 then (if page < 12 then (if page < 11 then (0x16107501e80dc06c03581280552f07301d80dc068033811804d6106601b00b805002681280196106401a00b005002481180112f06401a00b0050024811801161045012805401a00700300172f045012805401a007003001711045012805401a007003001711043011804c016007002000f6a0afe09c00e5a604e0072d415fc130018b4c09800c5802aa824812001200857e2aa8248025da8e7e0f207801c80e1da8e820f203974307901cba11c0c1d40e40350193a01c5c1d406ae8470307303900cc064e80717073019ae8169c13c01eed60fe03f73e38bec506d03580b4056ce60cc0640130091a701980c8026012325188416c036c94623c940ba05b00e806d92016c036c9462105d00eb2418871117e415c02ec445fbc440b405700d005d88015c02ec445f905a00d31017e6fd1744150028bf45d3bf40ac05400b00517e0150028bf45d105600b2fc1746e816a6d41606d315ffb583e00f1a7419c04ec900ba01d62005a00d2fc02b0059c58dda0e4032672324d54043001800955011400a00271819dc60274001aa0d00500180098048fe07d03d81980c805602a00880252e03700f806002f013003ab01500a5,0xd7d0d190cb50c510bed0b890b250ac10a5d09f909c709a20970094b08ff08cd0881084f082a07de07ac0760072e06fc06d706bf06800641060205d005b8057905540522050a04d804c00481045c042a041203e003c8038903640332031a030202ea02d202ad02880263023e021901e701cf019d016b0155013f00e8007900220000) else (0x610108046100c8046100f8047880c40230005f02f01700b0050404173720a1bd05cdf82e70808403faa0d0067828012006000f004377835419e09103801900c1dac2fc0fe03b01b80c205e017f883841bc0d5068018381835419e09103901b409a02de106a833c17e060027f883b81d80e106782c00e1d041e00d503874108083c80e406d02680b6000e106a833c123e007103601840bc05c028013c05e0208f02780bc05b02780bc04001f00eeef06a833c16009104601800215f81aa0900087f83e81e20de06782f80fdd041f80d503e71707e83b01aa0bb03e01c80e006afd07603ac1aa0bbdde0d5067827c122060e106a833c13e09a047007b7784001aa0cf04f81c00c004f00f71c19e04f88014005e02000880380195500dc05e02800bc04001f0088038018004e106a833c18e09d0458072c00e006a81780b8058028008c041d04dde170079035419e09f03901b80d806002800c2c007103081780b80500104b807602f016809801daa0b104e822c039aa09d047822c039aa0ab04e822c039b809d04d025011801cd505e028013a08b00e71c1e40d5067832ef814409f3c09600fe80717035019bb59d08e060f107483900fe077032015e3c05e01f008003e0160076ee36283681ad2c03580f006002d0120033a11c0c1c806a03301925806b02680f006002f0168033a01c5c0de04f017d5409701b80ce03e01800bc05a00e0026f028813f901a80cc06402d01580a80220097203501980c80540260120044004e406a033019004401200500180097b03901a80cc0640115ec0e405a02b0150025900a804c024008802400a0030012ba022009002800c004,0x12e312c212a2128212611217120111ec11d711c211a1113e10e5107f10360fd00f870f310eff0ea60e690dec0d7b0d150ce30c8d0c5b0be80bac0b600b0a0a970a740a1d0990093a08c9082207cb07810745070906cd0684063b05fe05dd05bc058a050a04b30481042a03de037a033b02bb029a022b01bc014d010300b9004a0000)) else (if page < 13 then (0x1620a1bd050c081fc0e302071030df82dc13f7e0a1bf05eff01f80eff80fc06ffc07e01f8103f8186020a18082c6020bd8082fe020f1070c041f20e18083e41e30107e8386020fd078e7832c09e04bf203901afa035016f203700cf901c806708084033f80dc05ff80ec05ffc07e02ffc05e01fe2031017de82b413b7a0bb04ed082741234209f04edf82ec13fc20a104cf0828413bc20a104ff082841230107f83e6020ff07eff82fc1770107f8387fc17e09f8083fc1e34004000f80780380180083e80f405b880bc05b880b4023e80ec05b7007802000fa071037014005bc406202de4052019e406e029f2039014e202f014e202d014c081e40c3f407a03b8103e8186040fa071c405e0118403a011,0x881086c08570835081307f107dc07c707a6078507640742072c0716070006ea06c706a40681065e063b060c05eb05cb05ab058a056905490529050804e804c704a504830461043f041d03fb03d903b703950372034f032d030a02e802c5026e024d022d020d01ed0189016801480128010700e700c700a500840062004000200000) else (if page < 14 then (0x53825c07203701900bc050027812807c03001780b404401200700280099201fa0fa04f826805e02d015d5409701b809e03b01800bc05a0048003f81e40a003f813c06002d00e8046aa04b80fe06701800bc05a00e0025c01e007f038819c0a00490185c00fe071028013c09a030016d5409704780dc05e01800bc04001f00700125c07f02780c005e02d007002e5c07f03700c005e0260075f81fc07f03981b80bd2e03f81b806002f015003bf810007f03d01b80bc03e01e00e0060020bf03f80fe07a03b01b80bdfc08003f81e40dc05e01f00f006e0300104400a002d00e804401d7003f81f40e204f0168046e00f004001fc0e206c0278047f010007d03a01c40dc06802e00b63809c02e00ec04001f00e80325c0ae03701ac07c02f016803afc07f03b01b80c205e00ff0833c17c09f04b023803d0005e01f00f0070030010007c03400eb905b82d6e416e099f405a01df407601dfa03d00ec080f7d01cdc82a4133f20b905afc82e416ff20b904cc041fa0f9b10568247d018f203181018f882c4123e20b1056c201f00ee101080771010f2021f404302021fc07601f8101ffe021fc063f80e7f01efe82f416b7a0b504ede82ec16b7a0b1fd05e8277f417a0bba104e82668413e099a104c82468413e091,0xea30dbd0d570ce40c660bf30b8f0b2b0a9e0a3a09e30999094208b8086107d7078d073606d2066205fe059a054304ed0470044e042c040c03ec03cb03b603a30381035f033d031b02f802d602c302b0029b0279025702370216020301f001dd01c801a801930180016d015a01470125010300e100cc00aa00880066004400220000) else (0x5a604e021c03e01b0026e02f014009d04d02538e0e7043ff03c00fc070fe07802440fc070aa812f04f01b80bc057028013c07c02000f8038009c008003081780b005001f00f00700300106f033c17c09f04d02473983981b40d604e02480ac048e3833c10f2e08801fc0a004f017808002200e003c780bc05b01d808003e00ee8071703f81bc09fda8e060f20720193a083f01e409e03e007ac0024812008003881b00bc05002780bc04001f0080012bf047812405e01f00ec06e02000f8038009d08e061700a7039010007102f014009e04d02500c001d55022004f02680c0040019008e8033c16009f04882200215f82c209e04901b80bc030017808003e00e0027030b804041e40f00720384138050027813406001cb002000c205e02e014003b7e07f02000fe07a02f013c05f55022005002780c00400110060012000e106e033c13e0700305f81fc08003f81e40ce05e01f76b0be03f00fe06c02e016c03b6003f818409e04d01000778013808003081700a004f01d807c03a00c9e02f017007602000f807401c00c88013c09a02f0100044019bbc2020eb03901c00c80609e03381780a004f02500c005e02000f806801d7007801e40e206e0338140061da8e7e17007903c010007203701a00a0030e8217008083c80fc06e03381400619201720360146a815809baa060028013c05e0230100044019d041aa04e02680bc04601c0066a833c15c09103e018005d1e04f017805e02000f806801dd08e06170078039010007103601900a004f01878833c1400910470232000e106a833c140060027da8088035414009c048014006002000e003800faa0ba04f026c115bbcba05a606a833c10e04f01100840239202740ba01900bc05a01a97033c09e04b01f00c005e02ae820f106a82740da04d016f41075835413a08b03e00735417e09d0458073a083c41d80d504e81f3c41c20d5048ea831c1400990438063c41dc0ea07403901a00cc05802b00d910028013c05e0200088032aa04400a002f0100044018004fd07d03d01d80dc03e4700b602d00e80500231e03f816c09e01f00e804401d0007f03c814004f01800b403a011,0x1887183b17f217cf17a0176416bd163315ea1584156114e3148c144d140e13c2130e128111cd1167111110770fd00f790f150ea20e4b0de70d810d2a0ca00c300bd90b800ae90a8509f809850953093108c1085b080507a1070706be066705cd0591051104b8045403fb03a20366031a02eb02a2022501ce0168011f00d500710000)))) else (if page < 17 then (if page < 16 then (0x70307903c01c8070ba009c04900727407301f00f007602ac9013a05d00bc05a0139d016c07c03c01d80c80552c03280f006002d0155800fa06102d814009e020ddc0d502d015b7703540e7bb8d36013de04f025d701b80a003b01800bc05a01d008803ae8047813c05e01d808803a00eb803c010007d03881b80a002d8f017809e02f010007c0356003e81840bc04f00e8047770354098048ef067823e500a803400d406002d0148022f80fc04001f40ca05c01e5800e206102f014009e04d0178046c007d03081780a004d01058412006e02f014009e04a018008002200e003ea82ec14009f04ee10288126b810006e01d80e006002f016808001dbb81aa013d886739702b80dc03b01780b401d1e02b80f804001f00c803afc15fc15809c008803776035777035419004c0246102f815f771b141ab1c030816c07601d0066a82f01580a004e82401153809001e00c003a01a0088038018005d4066032016c0980480110012fc04b015803c01180740232e01f00bc046011007703079008f6813c09c04d82481157e07f01fc0f407102f013c07dd00e071e04f017807601f00e803abf02480471e030817807c03b00f80380176004001840ae05002780673017a0bb046822a9c11e03701780b6050027811807c02000f803af815c03f3a01f00f007602300d5c0100071028012406002f004c780bc037010007c00f7004001c40dc0650285c410007f03701840bc05702800f80415c08e007b802000e20650308046f016009e03e01c008003e019004001e3e0ae02780f806002f015008002200e003e2009702b80dc030016809801c00bcc056024011a08ad505d828013a09a,0x130312c41292124811fc11a5115b110410d210ad108810670fea0f840f200ec90e720e400e1e0dba0d630cf20c9b0c030bc70ba60b290b040aec0a950a3e09f209da099b097a0955090b08b5083807d6077d0733070e06c50661064905f205cd0569051204d6043e041d03d3036f032502db025d023c01f2017600eb0078003c0000) else (0x10007f03c01aa0cf0307f035413c07e02f813f5415c09e04e026012005e0118082000e106a833c141bb81fc0f006a833c10004e01f00bc03bc7078035410c0700354b823c0d504e02600fe072037017809e03e01800bc04001f0088028009aa0a70307803540a204f008c001fe0f6070835419e0bed504f013c05e022007f0307f03c01d40d5057027810007d028013c06002ef006a824006202fd5067828011e060e0610006a82e00fe07703501938183f81aa07ef006a81c00d4066ddc0d5067819c09e047d504f0270042011f106f035419e060e383841aa0cf04eea81a80cc06402b013809001dfe06a827807e02fafc1c706782480ae004ba01c706a833c0d40640110013801aa060d505a8290142034e006a818005fd08e0655409703900c804f01f00ec06002f0026ee06a81c40a204fed674238185f825c0e405f02f017609a03701900bc03e01d00c005e00e005f4238184b81c806e03200f805e029007002f77071c1aa04fddc0d502f813c03fd08e060e4037819009e02fddc0d5028813c0230007c83a01aa0b88003f41e00d505e02b00f9aa0cf05002400f80600278043c41aa0cf04f01c005e02d00e802f3984401aa09002780c005e0200088038019aa0cf04881c005e02d00e802f5419e091046021c0399ccafc0d504f0248122071037018409e030017807c03200e0026f036814009f04e025812408e0457803540de04f017e782b809e03001780b404001f00e8038017c80d606603200b40560260122c20fe04001fc0dc06702f00c005e00ee106782c012208e046554088014009a030014808002200e9601f40e2030016808f281760aa04e824411c08b0055701b807c03c01800bc05a0230066402a01200890435e00f003fe02000fa06c02e016c07602f016807fac1940bb04e823811808bcbe0d58f017807c02000f804ec008003081780a004d00ed5409701b80ce04f01f00c005e00a002622057027805c01ebf03f810007f03d018409e02f,0x168d164315fa158a154d14cd1483139d137b133f12e8129f11f811bc1180111a10e810ac106010240fe80fab0f480f0c0ec00e5a0e380dfc0dcd0d330cf40bff0b720b400b010aa80a690a2c09d5097209020875081207c906fb068b064f05c5056204e4049b042803de037b030b02cf02af023201dc01c4017a012300a300640000)) else (if page < 18 then (0x6a82bf4e071c1aa007ba016006a82c014008e04602000fa06102f013c04001dba00d5055822c039dac2000e706a82e00f1aa0a104880780319cc1aa07903081678199cc2e00f8078035419e080033014009e030d8a0d5039c001fe0fa07b03b817ddac1e20ee07602c00d2067024f410b803c01aa080033814009e0490186730bf05c01f80f006a82000fe07203381780a0030d8a0d5030817c09f7401aa09000870332405f82000e606a82000fe06a032017809e03ece60d5030814409f9cc2c00d503e81840bc05002780833985801aa07f03e818409e01dba00d505e02e814009e00e70307303540c8057023f3035419c064027580100079030815c0a0020ff07c83a01aa099e383981aa064027ea82400b804f01e00c004001d002c001fe0f607903901bc0cf05f4001fe0fa07903901c20cf05f5d2050827404401e00800137817c0a004f827413208e00f5d2070828404401e0080012e803c81e20e106782f812402200f67827c12408fba20e106a833c17807203681375419e0cc05082740c002e00e6ef2e8035419e0a0027808804201c008dd006a827412206101100840397401aa0cf04e824009e04d017008804201c0095d008003c41d80d506780880210007883b01aa0cf048dd22aa827804401e0095d00e3824810c06700900133c124091047dfa08003c41d80d506781800580220085d22d4808ae8169c045748b4e09e011007bc81e20ef072033fc81740b4059824bfc1e40ef072033e7c13a09b0437902d81680b30497902e816c0b304900cbc81d40e607249022810dc708003c01aa0cf05e02b013807c0357f03ec1e40ea06d02eb5413804e00e6a82f01580a004e82400399cc1aa0ce027dd006a827803dfc0f2058813c05a01d008ff035419e09e04e02400fc050027df81fc0fc07c03540fe07602f013c07c02f,0x14f714e214b013fc13bd1371133512f6125c123711ed11871107106010210fef0f480f090e960e300dd70d8b0d4f0cf80cbc0c7f0c0f0bab0b470aee0a8b0a3209bf0990092a08c7084707e1074706e10697064b05f205c30543051e04f904ba047e0442040603d7039b0352032303010283023a020b01b50183015100fb008b0000) else (if page < 19 then (0xd506702b403bd40ae03d01b80d806b02500ec06002f0076a82b410201dd505680b803b0106a82b403b9ccba00fe07c03c01aa0be058028010007f03c81c40c005702780f80440120026730b803e01e00d504001e40e206e02780c3841aa0be04701fc07e02ea701ec0dc05b028013c08c00efe06a82700fc04efe07e03e01e00d504001fc0d404e01780777703f81e00d5040013807c02f00ef030bf03f81f00d504001fc0ee07203501780b403ee06170078035410007903881b80d405a0280130061fc0fc07c03c01aa08003f81f00e206a02780beaa04b80fe06e033813c09603001780137703540fe05f027ea82b40c201df1073035419e0ad050027011a0878083c41aa0cf05681f806202fe800d504e01a809d0007c83c41aa0a903c69c06a8196fc05841aa0a804f01b80bc02f011008001c004d3867306ac001fe0f6077033c13f0007f83e41e20e706adf02000f106a82c010007d03581700780310175f82f00f106a82b40d406101880bafc17808083c41aa07d035018405daa04e0174700b803c01000740271c02e00f004001d002f4007303540cc048bf03f80fe07a03881840b602fd504e01680ac04eb001c40c205e02e013c041aa05a02b0123f41e20d505681f35415a07c03800bb8b835415a07c037813c05fd041e20d505681f35415a07c03881840ba05a0278124041c0cd3a57e06a815c09daa0ad03881b80c205d02780c0041aa0ad050027412201ce0616106a81c40dc06d030817809e049018003b7703540e206e030817409e020d503881b80c205d027813405e020d503881840ba04f0118083540e206102e813c04000fb5057f06a82b414009100e74107f83c01aa0bb05601f3540e206102e813c040011e060d503881bc09fc0c2fc0fe06a81c40dc06b030813c05e00eff07c83a01aa0a9ed65f807f83540e2069024f103701840bc050024808002200ed504401840be04f01400880319202e20d504e826c0dc05e02780b404000eba010106a82b012001cd5027808802200f0026ee06a81840be04f,0x1750172116971668163916091507147a142413c0138412fa128711e0113910a210220fe30fb40f440ee00ea10e570e320d980d730d290cdf0c470bd60b650b430af90aaf0a700a0c09d00979094a090e08d20879083a07bd0771070106b8061e05b8054804f2049c044303ea0394035502c8028c023301c4016100d40088003f0000) else (0x7422e895501c80d506783301900ad04f02400c805702780bc04001f00e804001d5501aa0ad02b807402355023c09e02b80bc04001f00e80380095502000d506782000c806002b813c0980480178074023aa0ad0328077540ca013d5056813803baa0cf04f026012006402700bc04001d,0x37f027d023101b100fd00ce00ac007d0000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1224 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<4948 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank) i else 0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010002091000000200040010000000000100080800000008001a0014000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<4949 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<4949 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<4949 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<4949 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<4949 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<4949 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<4949 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<4949 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<4949 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<4949 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<4949 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<4949 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<4949 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<4949 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<4949 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<4949 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<4949 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<4949 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<4949 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 8, refAt (1216+i.val)<4949 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1224) : refAt i<4949 ∧ rawSeed i=rootMask (refAt i) := by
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
theorem seedOk (f : Nat → Bool) (h : ∀ j<4949, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1224) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<4949, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1224
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xe383fe8038e063600e3816b8038e05d600e383228038e114e00e382928038e0aba00e383e28038e0ada00e382988038e0ac600e3829e8038e0a2200e383e48038e0f7600e382a68038e076600e380868038e107606f08002c0994000b095d0002c2134000b09770002c25e4000b097f0002c21e4000b05d90002c09a4000b06330002c18dc000b09830002c21ec000b086b0002c001401c704050071c0f5401c703d30071c100401c702b70071c0b5401c702d90071c24d401c706030071c191401c700dd0071c002401c700550071c015c0049000584c18001612ba000584268001612ee000584bf8001610f2000583198001612f200058132800160bb200058134800160c6e0005843d8001610d6000584c3800160cfe000582f98001612f60005822e80016089e000582288001608b60005822c8001608a6000584c6800160e66000584c880016000a00e384438038e066600e3815e8038e0a4a00e382ae8038e0c0600e382988038e0a7a00e382888038e0f9200e382a58038e0f7600e382a68038e01ba00e380068038e076600e380ae8038e032e00e383d38038e0eca00e3841d8038e007a00e381488038e10b200e384508038e125a00e381088038e0bbe00e3814c8038e01f200e3819c8038e051a0748801ec1f24007b07bb001ec0ecc007b07a7001ec1174007b0453001ec1ffc007b0157001ec23a4007b0289001ec20dc11e1000584bc8001612ba000584268001612ee000584bf800160bb20005843c8001604d200058319800160c6e000584c180016131a000584c8800160e66000581328001610f60005843580016130e000584bd8001608ba000582278001608a20005822d8001608b20005822980016000a003d8141800f60b4a003d8262800f60222003d8086800f6107a003d842c800f61106003d8410800f60a9a003d81d9800f60ffe003d8433800f60f92003d83b2800f60a22003d829e800f60a62003d8292800f6121a003d8471800f602ae003d80ae80032000b09790002c2574000b084d0002c25dc000b097f0002c1764000b08790002c09a4000b06330002c18dc000b09830002c2634000b09910002c1ccc000b02650002c21ec000b086b0002c261c000b067f0002c19f4000b06750002c17cc000b08710002c09c4000b080b0002c0eb4000b05450002c14e4000b045d0002c113c000b04510002c116c000b04590002c114c000b003d0002c238c000b05250002c14c4000b053d0002c1444000b07c90002c152c000b054d0002c1754000b00990002c069c000b00050071c190c01c7060f0071c219c01c702c10071c082401c708a10071c22a401c7022f0071c08a401c7021d044a4001608a60005822e80016059e000582ae8001611c600058292800160a620005829e800160a22000583e4800160f76000581d9800161076000583b2800160546000583228001611fe0005822f8001608b6000584238001601160005816480016000a00e3812c8038e0f5608428002c114c000b045d0002c0b3c000b055d0002c238c000b05250002c14c4000b053d0002c1444000b07c90002c1eec000b03b30002c20ec000b02a30002c0ae4000b06450002c113c000b04590002c1434000b04830002c2014000b04410002c00c4000b00050071c017401c700610071c155c01c7049d0071c13fc01c702c10071c0b1c01c701e70071c11ac03ed003d84bc800f60c8a003d84ae800f6109a003d84bb800f612fe003d82ec800f610f2003d8134800f60c66003d831b800f61306003d84c6800f61322003d8399800f604ca003d843d800f610d6003d84c3800f608ba003d8227800f608a2003d822d800f608b2003d8229800f60c06003d8071800f60baa003d82ce800f600a2003d83f8800f61042003d8265800f6007a05e581d981796001a05e5824181796012a05e58018817960de205e5817f817960aba083a8071c25e401c706030071c257401c7084d0071c25dc01c7097f0071c176401c708790071c09a401c706330071c18dc01c709830071c263401c709910071c1ccc01c702650071c21ec01c7086b0071c261c01c7067f0071c117401c7044f0071c114401c704530071c015c01c701990071c003401c707df0071c152c01c709350071c0ecc01c705110071c1e9c01c707650071c14f401c705310071c149401c708a50071c159c01c704d10071c09fc01c7086f0071c038c0bcb05e503a7c22840e9f092d03a7c08440e9f05df03a7c0a640e9f00f903a7c21840e9f028d03a44134609a2074f81df80092001b03e50006c0374001b074f0006c0094001b000d04c9c000c090509918399826461016099181d6826460a8a0991829c826460a5a099181328264610f6099184538264608be099182278264608a20991822d8264608b2099182b1826460aca0991828f826460c060991800f82646115e09918452826460ad209918292826460a620991829e826460a22099183e4826460a96099182a68264601ba0991800482646021a099180128264600ae05d4843dc23fc10f7045d043dc1eb410f70321043dc21ec132303b3041e426361306098d84ae82636109a098d84bb8263612fe098d843c826360c6e098d83198263604d2098d82ec8263612f2098d81328263611fe098d84c682646131e09918190826460f32087a84c7c1594131f001f04c7c180c131f045f04c7c158c131f051f04c7c202c131f03ad04c7c1514131f053904c7c14b4131f044f04c7c1144131f08a704c7c22bc131f08a504c7c15a4131f064504c7c1494131f07c504c7c14c4131f005704c7c14f4131f051104c7c20bc131f001704c7c152c131f00dd04c7c002400490565840581596075a056582a2815960a72056582968159608be056582b28263e057e098f845381482131b045d04c6c0ffc131b055d04c6c261c131b098304c6c2574131b084d04c6c25dc131b097f04c6c21e4131b063304c6c09a4131b05d904c6c25e4131b044f04c6c1144131b045304c6c131c131b086b04c6c2634131f08e304c7c263c0579) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x95f0160c1d440583074b0160c05f410bd01e783e08079e08a601e781f18079e0a2601e782a78079e08ba01e781d48079e0aa201e783bc8079e074a01e7809b81ce2032f00dd00cbc13ac032f015900cbc1bd4032f013700cbc10dc032f051d00cbc157c0b4100f98405803e6075a00f982a2803e60a7200f98296803e611fe00f98429803e6097600f98453803e601f201978088821f201f30467007cc117c01f30463007cc1f8c01f306f1007cc098c01f30563007cc1df40ad900e3804a8038e00ae00e381f18038e07ca00e384058038e075a00e382a28038e0a7200e382968038e08be00e3822e8038e08b600e3822c8038e08a600e381348038e0c6600e3831a8038e0c6e00e381838038e0612) (ReplayFast.packedGroup 2 0x71c007c01c704b30071c142c01c707c10071c114c01c703e30071c144c01c700dd0071c117401c700950071c057401c701a50071c038c032f087900cbc0a74032f065b00cbc18a4032f066100cbc197c032f082500cbc079c032f064700cbc13c4032f04e900cbc065c058307ff0160c0e840583039f0160c0ecc0583))))
def a0 : List (Nat × Nat) := [(2,0x35415a01d), (6,0xaa8110048013c092030010007402200e), (30,0x6730b804001e00d506782e010006e028013c092030), (113,0x111070835409e04901800bc038011), (124,0x12e08f03f81aa0bc05002780dc04f01800bc04001f00e004801c004), (616,0xaa8110048014006002000e806402200e), (690,0x55506a8240024010), (1085,0x6a8278138098048013c046020), (1223,0x2aa835413c098048015c09e02f011008003a012)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xf10058c0df4016302f50058c1aec016306870058c073c016301cb0058c16a4016304450449400de0f8200378229800de07c600378289800de01ba003781f0800de07ca00378002800de11fe00378405800de075a003782a2800de0a7200378296800de050200378233800de08be00378231800de003e00378071800de0bfe003780bd800de00ae0037804a800de023a003780ed800de006e00b1831d802c60d0e00b1801d802c6016201018322804060e56010184048040609760101813180406114e010182d58040604b6010180de8040611260101812a804060202015180788054601d20151817f805460ad2015182b1805460b7a015182868054602a201e780a98079e008a058c8080c23fc020304bb0080c0a14020300050080c0a04020304630080c04540203011b0080c181c020304150080c24bc0203010100f3c023403cf03cf02c0402c6050a00b18176802c601e200b1808a802c60cf200b18303802c6066200b1849980cda007708e5001dc0424007707c9001dc221c00770511001dc14940077053d0298400de000a00378071800de02f60037808e800de03b600378320800de0076003782ff800de096600378285800de08be0037822e800de0b5200378449800de016200378141800de120200378083800de11ca00378084800de0766003783e4800de0f5a00378430800de0a220037829e800de0a6200378292800de110e00378452800de117e00378313800de03be00378462800de04be003780e4800de0ace003782a0800de001200378078800de0ca200368058c118c016300050058c038c0163017b0058c0474016301db0058c1904016304670058c1df4016302630058c117c016305a90058c224c016301a50058c0254016300b100f3c015c03cf05ff00f3c007c03cf00dd00f3c1f8c03cf02f900f3c209403cf090b00f340be608be02f9832080be6000a02f982d480be6112602f9812a80be60f8202f9822980be607c602f9828980be60d5a02f9816a80be60a2202f9829e80be600f202f9829880be6125e02f980aa80be60a4a02f9830380be60fe602f9844380be6090e02f983e880be601d202f9828c80be60fe202f9832480be60c1202f981d980be60c4602f9843080be604ee02f9831280be60c4e05f6816ac1f2405ab08dd016ac1eec05ab092d016ac1e9c0765007981f1801e607ca0079847f801e608be0079822e801e608a60079829e801e60a6200798292801e6110e007983e8801e60a3200798324801e6097600798045801e6011a00798452801e600f202d5803b80b560a3e02d5824180b560ac602d5820380b560f9602d582ae80b56076602d583b280b560b2e02d5821880b5600be02d5803180b560bce02d5839a80b560c4a02d58313817da03cf07c100f3c114c03cf03e300f3c144c03cf054f00f3c12cc03cf050b00f3c0f9403cf08ff00f3c117c03cf045d00f3c116c03cf045900f3c209403cf07ff00f3c177403cf034500f3c0e7403cf02e500f3c0cc403cf03b300f3c158403cf08bf00f3c1f4403cf059b00f3c0e2c03cf07c900f3c192403cf047f00f3c144403cf008b00f3c023403cf054100f3c01e403cf067700f3c072403cf05a100f3c135c03cf043100f3c08540bcd01db82ff8076e003e01db806e8076e07c601db80028076e08be01db822e8076e08a601db83fe8076e063601db82928076e0aba01db82988076e0a7a01db82888076e0f9201db83dd8076e11ca01db81d98076e11ba01db83d38076e107601db84968076e1216031880bdc001402f700e300bdc17fc02f7001f00bdc1f0402f7045300bdc0f8c02f7051300bdc037402f703e500bdc097402f7046700bdc118402f7002700bdc009402f702c100bdc096c02f7025700bdc002c02f7000300bdc0fcc02f7000900bdc05ec03b701cd00edc0c2c03b702eb00edc1b04039501cd80028073608ce01cd8231807360c8201da80bdc096c02f7028500bdc001402f7046700bdc118c02f7067d00bdc05ec039b063b00e6c0774039b068700e6c098c039b02ed00e6c0bc4039b010900e6c1cac039b012100e6c0454039b067900e6c182c039b02fd00e6c25540601017b82f9805ee000a017b847f805ee1016017b81d6805ee0a8a017b829c805ee0a5a017b8233805ee08be017b8230805ee0612017b83fe805ee05ae017b8175805ee114e017b8484805ee0a4a017b8342805ee039a017b82b6805ee0a62017b8183805ee04be017b82b1805ee0a7a017b8322805ee0b3a017b8241805ee0a22017b804c805ee0242017b81e6805ee11ba017b84978023201c7001f0071c12cc01c7050b0071c037401c7025d0071c213401c700e300bdc05ec03cf087900f3c09a403cf063500f3c18dc03cf002500f3c002405d5017b8426805ee01c6017b8259805ee0a16017b82f0805ee003e017b806e805ee11fe017b8405805ee075a017b82a2805ee0a72017b8296805ee0bea017b814e805ee0cca017b8334805ee0c52017b8330805ee0cbe017b8432805ee104a017b80cb805ee0582017b834d805ee0bfa017b82fd805ee05aa017b80bd8079e061201e7818e8079e114e01e7809b8079e03ce02f980ab80be602ca008a816ac0c7c05ab0339016ac0c1405ab0213046240b060cd202c1833280b060bea02c1812e80b0608ce02c1823080b0608c602c1801380b06004a02c1812d80b0604ae02c1800480b0603b602c180e580baa03cf03e500f3c117c03cf05fd00f3c17ec03cf017b00f3c0b5c03cf085b00f3c15b403cf02eb00f3c1b4c03cf056300f3c071c03cf01c500f3c0c4c03cf00610287405ee0bf6017b82fe805ee0d4a017b812e805ee08ce017b822f805ee08c2017b8231805ee0b52017b80ed805ee1126017b812d805ee0052017b812b805ee0f2a017b81f9805ee07ea017b80e5805ee02f601e781768079e060201e782718079e0da601e780e480be2032f025d00cbc119c032f046100cbc118c032f031900cbc076c032f025b00cbc16fc032f002900cbc17f4032f025700cbc072c05f9) (ReplayFast.packedGroup 3 0x37801b804060a6a0101829d80406067e01018187804060a7a0101829280406120601018288804060f92010183dd804060202014b84268052e1176014b843c8052e1172014b814e8052e0c52014b83308052e0cbe014b81608052e0702014b81bc8052e06fa014b80ae8052e029609728080c0014020308ff0080c00dc0203030f0080c1904020303e50080c0cfc020309030080c03740203025d0080c17fc020300b10080c040402a3011d00a8c009c02a3002500a8c096c02a3000900a8c073402a30687017a4040611fe0101829a804060a7a01018288804060f920101847280406050a0101846e80406022a0101833c824c2016308ff0058c0c3c016304670058c117c016304610058c03bc0163))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5450080c14ec020305250080c0c3c0203033f0080c0b7c020302ad0080c11440203084d0080c22ec020305e10080c21e4020308650080c0a74020306670080c18a4020306610080c197c020303810080c0de40203037d0080c25c412e900378002800de11fe00378405800de075a003782a2800de08a2003781f2800de09660037806e800de0a16) (ReplayFast.packedGroup 0 0x80c23fc020305350080c14f4020305110080c22240203080b0080c0eb40203))))
def a1 : List (Nat × Nat) := [(27,0x1aa0ad0278124060011), (29,0xd504f01840be04f), (60,0xc9017e09703c41aa0bc058028013a06e0308178092030017807801c006), (88,0x35417806102c812405c01c), (113,0x6a818009e04901800bc038011), (128,0x1aa06002b813c05c01c), (203,0x11007803541780b805001c00a0030017807002200e), (230,0xd5056828013a08c), (352,0x22010106a8140092030010007002200e), (362,0xce6160078835415a06102f014009e020)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x49900bdc110c02f7050b00bdc17bc0da500298002800a6006e00298075800a6109a002980f3800a602a20029800f800a604ba0029822f800a602f600298134800a60d3600298350800a60bfa002982fd800a605fa00298320800a6039a002982d4800a604b600298449800a600520197812b8065e032e0305844380c1603a2030582b380c1605de08a480e8c119c03a3046100e8c071403a102ff813480bfe08ba02ff83e480bfe111202ff83dd80bfe076602ff83d6822e2032f01e700cbc007c032f046700cbc113c032f045100cbc1184032f052500cbc14c4032f053d00cbc1444032f07c900cbc2224032f054b00cbc1eec032f08ef00cbc21e4032f073300cbc22f4032f03b300cbc17d4032f065b00cbc18a4032f066100cbc197c032f01db00cbc072c032f030500cbc065c05ff0301017fc05bc05ff06dd017fc06bc110102fd834d80bf604d202fd842680bf603ce02fd822f80bf608ba02fd822780bf608a202fd822980bf60ffa02fd842d80bf60a4a02fd829880bf60a7a02fd828880bf60f9202fd844480bf60a9602fd83dd80bf6042602fd843c80bf60e6602fd81d980bf610b202fd832d80bf60c5202fd832f80bf603b602fd83aa80bf6063e02fd818e80bf6035e02fd80b78220203cf045f00f3c113c03cf045100f3c09fc03cf086f00f3c036c03cf066100f3c152c03cf04a500f3c144403cf063500f3c14f403cf07fd00f3c14c40a49017b8405805ee075a017b82a2805ee0a72017b8296805ee08ba017b80bd8079e076601e783d68079e114e01e780758079e109a01e780a88079e003e01e7801b8079e04ba01e780028079e08be01e782278079e08a201e780138079e078201e7812d8079e03ce02fd83fe80bf605ae02fd82b680bf60a4a02fd82b180bf60a6202fd829e80bf60a2202fd82a580bf6002202fd83ad80bf6090602fd817580bf60c6e072280f3c18d4039901db822d8076e08b201db81418076e09da01db84308076e0c5201db82508076e0c6601db831a8076e060e01db83cc8076e021a054c80bdc03ac02f7084d00bdc054402f7001f00bdc097402f7000500bdc117c02f7045b00bdc116402f7059b00bdc20e402f707c900bdc009c02f7051100bdc096c02f7053d00bdc14c402f7052500bdc1ff402f7063500e6403ae02a200eb800f803ae006e00eb812e803ae000a00eb8405803ae075a00eb82a2803ae0a7200eb8296803ae08be00eb822e803ae089e00eb8228803ae08b600eb822c803ae08a600eb82ff803ae01c200eb8075805ee0612017b83fe805ee092a017b818d805ee05ae017b818b805ee114e017b8292805ee0aba017b82b6805ee0a62017b82b1805ee0a7a017b8288805ee0f92017b82a5805ee0f76017b8472805ee03b6017b81d9805ee023a017b841d805ee004e017b8008805ee07f2017b83e98120a01d700e10075c17fc01d701510075c007c01d700370075c097401d700050075c119c01d7045d0075c113c01d704510075c118c01d706410075c079c01d705110075c14f401d705310075c149401d7017b0075c1f7c01d705490075c0ecc01d703af0075c1e9c01d707ad0075c0ec401d708a50075c23bc01d708e50075c157c01d700eb017ec048405fb011d017ec009c05fb025b017ec073405fb01dd017ec18ec05fb0263017ec1f8c110d00eb83d3803ae01c200eb82ff803ae050a00eb812e803ae08ce00eb822e803ae089e00eb8230803ae08a600eb817c803ae0ffe00eb8496803ae0c0e00eb83f9803ae022a00eb849a803ae01d602fd807680bf60a3a02fd82b380bf60d7602fd832e80bf60d0e02fd80e780bf6039602fd84aa80bf6088a0812817cc17fc05f30915049b405ee03ce017b8288805ee0a7a017b8298805ee0a4a017b8320805ee01c2017b82ff805ee02a2017b800f805ee000a017b847f805ee0f82017b8233805ee08be017b8231805ee08a6017b81f4805ee07ce017b8399805ee0a26017b8200805ee0f7a017b80bd80be600ae02f9804a80be6023a02f983ea80be6125e02f9804780be6114a02f9828f80be60ac602f9837880be6110e02f9831d80be60b5202f983be80be6039a02f983e880be60a1a02f9813180be604b602f9828c80be6018e02f9803b815c2011f03dd0047c0f6c011d017b8399805ee0f7a017b80f3805ee0a22017b829e805ee0a62017b8292805ee0a46017b8320805ee01c2017b82ff805ee050a017b80a8805ee003e017b812e805ee000a017b8233805ee08be017b8231805ee004e017b80bd80be604b602f981fe80be6114a02f980e680be603ba02f983d180be60c7602f9834380be604c602f982b480be6110e02f9807680be60e5602f980908046a03cf064100f3c038403cf05ff00f3c054403cf001f00f3c00dc03cf025d00f3c001403cf080b00f3c0eb403cf054500f3c14e403cf052d00f3c119c03cf045d00f3c113c03cf045100f3c118c03cf07c900f3c152c03cf07bb00f3c239403cf03b300f3c1eb403cf01db00f3c048403cf011d00f3c009c03cf017b00f3c096c03cf01cd00f3c077403cf063b00f3c098c03cf07e304514076e0f9201db83dd8076e076601db84728076e01c201db82ff8076e08ba01db82298076e05aa01db83eb81ffa02f7045f00bdc1ccc02f7040100bdc147c02f7056300bdc038402f705ff00bdc054402f7001f00bdc097402f7075b00bdc009c02f7056700bdc096c02f7068700e640546006e0151812e80546000a0151847f805461016015181d6805460a8a015182338054608be015182278054608a201518230805460a6a0151829d80546055a0151816f80546067e01518187805460a7a015182928054612060151828880546114a01518444805460a960151828f805460e660151806d80546116a015182b1805460202015180a580546023a015183ad80546004a0151840d8054605ea0151812b80546069e01518343805460d8201ca80a5c23fc0297053500a5c14f40297051100a5c1f24029708e500a5c23740297093100a5c2454126d) (ReplayFast.packedGroup 4 0x1f30029007cc069401f3015d007cc025401f30057007cc001401f30037007cc03ac01f3084d007cc079c01f30151007cc007c01f304c9007cc119c01f3045f007cc113c01f30463007cc1ff401f30641007cc073401f305a9007cc1df401f3025b007cc224c01f30263007cc05ec01f30731007cc229401f3051f007cc0c1401f3050b007cc21e401f3029d007cc196c01f30629007cc198401f3065f007cc209401f3010b007cc0ecc01f307ed007cc1efc01f30339007cc0fa401f307d1007cc03e4110d010b84308042e0662010b80878042e02160934819cc13240673045f019cc113c0673045b019cc1164067307ed019cc166c067307bf019cc158c067307c9019cc0fa40673050d019cc1444067300c7019cc15c406730077028c40cc6104a0331822e80cc608a6033183d380cc610c2033183ff80cc60b9a0331832380cc609d20331837680cc61102033183a880cc609c2033182ae80cc60862033180be8165a060b045f0182c224c060b07fd0182c015c060b044f0182c1144060b083f0182c11f4060b077b0182c0ecc060b07330182c24d4060b08cf0182c1524060b04050182c0fac060b03af0182c158c060b03b10182c1434060b01db0182c032c060b05710182c1f8c060b00770182c221c060b07d101c44065e04ce019781098077a02f708ff00bdc1a6c02f705fd00bdc17ec02f704bb00bdc221c02f708a500bdc159c02f7070f00bdc071402f701d100bdc0a8402f7))
def a2 : List (Nat × Nat) := [(20,0x2200d5056813c060011), (71,0x4b815c06e01800bc04600e), (117,0x1aa0ad030813c060011), (124,0x17401aa0ad050013c060011), (133,0x38185f82e012e07f03f01f00f006a833c10004f02400c005e00e), (165,0x16006a82b40c205002780b8040011), (168,0x1aa0ad02780c005c011), (203,0x38419e0be050027c12c08e), (232,0x35414009f04c822010e018), (237,0x1c0cd8a0e106a817c09e01c), (243,0x3841aa0510278120038011), (380,0x5801aa071030817809e011), (382,0x1aa09c030013c0900300178084038011), (383,0x19ccba00d50278084038011)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3d10058c1f44016305970058c0af4016305ed039e40116006e0045801480116000a0045847f8011608ba0045822980116109a00458022802c60c8200b18492802c60b5200b18162802c6059600b18167802c611c600b1815b802c6054600b182ae802c60a4a00b182b2802c60a6200b1825f802c60a1a00b1829e802c60a2200b183e4802c6111200b183dd802c6106600b18392802c6076600b1814c802c6053a00b18314802c60cc200b1832f802c6107600b180ed802c605a600b18433802c6059a00b18168802c60c8e00b184b9802c602ca00b180d7802c6011a00b183d4802c6110200b1803d802c602fe09668022c2134008b00370022c00a4008b00050022c23fc008b080b0022c0eb4008b05450022c14e4008b052d0022c117c008b045d0022c116c008b04590022c114c008b03090022c1ff4008b04950022c0c3c008b031b0022c0b5c008b03170022c0aec008b08a70022c1494008b055d0022c1c44008b06b70022c2464008b05310022c2094008b03190022c158c008b053d0022c190c008b04bf0022c1444008b07c90022c2224008b07bb0022c1764008b08650022c082c008b05d30022c0ecc008b05c70022c0a74008b06290022c197c008b01c10022c06ec008b08530022c0c74008b08930022c1434008b09730022c06cc008b01650022c2104061500378014800de000a0037801b80116109a0045831a801160c6202ba801bc0014006f045f001bc02c4006f00370022c0114018b07fd0062c2224018b05250062c1444018b053d0298402c6000a00b18014802c6005600b18134802c608ba00b18229802c6016200c5831e803160c7600c5816580316059e00c5847180316056e00c5815180316057e00c5801d8031610d600c5815e803160aba00c58292803160aca00c58298803160a7a00c58288803160f9200c5846f803160f7600c581d980316107600c58062803ae0ffe00eb816a803ae024200eb809381bc2018b04530062c00a4018b00b10062c18f4018b02cb0062c0014018b002b0062c1174018b02cf0062c1574018b08e30062c1494018b05310062c14f4018b05110062c1f24018b07bb0062c0ecc018b083b0062c237c018b080b0062c0eb4018b05450062c14e4018b052d0062c0afc018b08a70062c1484018b063b0062c0af4018b06450062c1a1c018b02b90062c21ac018b003b0062c0a8c018b02850062c09a4018b045f0062c113c018b04510062c19e4018b07610062c249c018b04e70062c045c018b07330062c248c0a9500b18002802c6005200b18015802c604d200b18405802c6075a00b182a2802c60a7200b18296802c608be00b1822e802c608b600b1822c802c608a600b18184802c60ffa00b1824a802c6063600b1818b802c6057600b18453802c60a4a00b182ae802c60d0200b18341802c60ada00b18298802c6007600b18435802c6060e00b18175802c60a7a00b18288802c60f9200b1846f802c60f7600b181d9802c6107600b183ab802c6105200b1816a80c62008b00050022c00a4008b002b0022c19fc008b06690022c1174008b04530022c190c008b060f0022c00dc008b02bb0022c0c64008b030b0022c0834008b08b10022c2284008b022f0022c08a4008b021d044a400de0d620037834c800de000a00378014800de005600378134800de08b60037822c800de0c7a0037831d800de0d0e00378471800de056e00378151800de057e00378433800de007600378435800de057a0037815c800de0a4a003782b2800de0a620037829e800de0a22003783e4800de11be0037816a800de09ce00378090800de0a9a00378028800de0b3a00378022800de006204828015c23fc0057030f0015c18f4058900298002800a611fe00298405800a6075a002982a2800a608be00298227800a608a20029822d800a608b200298014800ae0d32002b8353800ae0d62002b8359800ae0c06002b829a800ae0a76002b8156800ae05be002b819f800ae061e002b829e800ae0a4a002b8481800ae114a002b8320800ae0a22002b828f800ae0f92002b8444800ae0ac6002b801b800ae0a96002b806e800ae005600b1845d802c60c7600b18343802c6016200c580a58031611ca00c581938031605ea00c5809080316001200c583c48031609ce00c5802880316090600c5802281532005708ff0015c00a4005706030015c14d40057053d0015c1444005708890015c17e4005703790015c00ac018b084d0062c19840e49002b8231800ae000a002b847f800ae0052002b8301800ae061e002b8320800ae08ce002b83be800ae04c6002b8156800ae08be002b816f800ae1016002b81d6800ae0a8a002b829d800ae0a4a002b819f800ae114a002b828f800ae0ac6002b82d4800ae0a1a002b80e6800ae04b6002b829a800ae0a7a002b8288800ae089e002b8228800ae006e002b82a5800ae01ba002b83e4800ae1206002b82fc800ae06f2002b8353800ae04ba002b80a5800ae11ca002b808e800ae035a002b8096800ae02f2002b801580316128e00c581f780316019a00c580698031608720574801bc00a4006f0603001bc17e4006f0931001bc23fc006f0379001bc0014006f030f001bc1ad4006f06b1001bc09cc006f06a7001bc1144006f0733001bc036c006f0101001bc052c006f00fb001bc06b4006f0179001bc067c006f0947001bc0314006f013f001bc2524006f057b001bc19a4006f025b00e6400a6000a0029822f800a6089e00298228800a6006e002980a8800a6003e00298075800a6109a00298014803e600ae00f9807c8042e04d2010b83198042e0c6a010b831b8042e0ffa010b81838042e05d6010b82928042e0c8a010b82988042e0f8a010b829e8042e0e66010b82a58144201f30029007cc069401f3015d007cc025401f300eb007cc213401f30151007cc007c01f30037007cc03e4021705250085c14c40217053d0085c1444021707c90085c2224021707bb0085c21e4021703b30085c0a740217065b0085c18a4021706610085c197c0215) (ReplayFast.packedGroup 4 0xcb80148032e006e00cb80228032e000a00cb84928032e08c600cb83208032e08ce00cb83be8032e04c600cb81518032e0b5200cb815b8032e0aca00cb82868032e018a00cb80588032e02ca00cb80938032e08a600cb822e8032e059600cb84718032e0a4a00cb82988032e0a7a00cb82888032e0f9200cb83dd8032e076600cb83b28032e0f4e00cb846f8032e111200cb847f8032e058a00cb825f8032e059e00cb82ae8032e08be00cb84498032e039a00cb812d8032e089e00cb82288032e08b600cb822c8032e0fa200cb81648032e00ee00cb82b98032e01a200cb80668032e019600eb8063803ae0b2e00eb82ad803ae0a9a00eb82a5803ae01d200eb8075803e60d4200f98326803e611d200f9815c803e60d5a00f98450803e6045200f980e8803e611d600f9812b815da01d7045b0075c116401d700290075c238c01d705250075c14c401d7053d0075c144401d707c90075c153401d700450075c03a401d708e50075c237c01d702850075c237401d702d50075c046c01d7092b01664031611fe00c58162803160c9200c5832280316059200c583e880af2016304530058c0b2c016308ff0058c0b140163045d0058c0b3c0163055d0058c238c016305250058c14c40163053d0058c1444016307c90058c1eec016303b30058c20ec016308e50058c237c016302a30058c0adc016305650058c12fc016308470058c0234016302c90058c01ec0163))
def a3 : List (Nat × Nat) := [(20,0x6a82b409e011), (21,0xd505080b8038010), (27,0x6a82b414204f), (34,0x6a82b40c004f), (88,0x97035414009d048018409e03e018006802000b), (98,0x1aa0a004e824007e010), (101,0x1aa0ad04f827409e030)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5d801b801761126005d82d48017604d2005d812c80176008a005d82dd801761092005d8014801761286005d800280176111a005d822f80176006e005d84498017608ce005d8231801760c82005d80de8017603ba005d80ea801760a12005d82568017600ee005d8288801760a32005d8324801760b52005d831e8017604e2005d82d8801760b5a005d80f68017608ba005d822980176112a005d81148017610ce005d81458017610ea005d823880176050a005d82268017604c6005d831d801760b5e005d82278017608a2005d822d8017608b2005d802e801ee0782007b81df801ee0952007b8251801ee0912007b8016801ee01ce007b802b801ee041e007b8028801ee05060204803bc0a7c00ef02a1003bc117400ef044f003bc114400ef0453003bc1f2400ef07bb003bc23bc00ef03b3003bc157400ef006b003bc155c00ef08d7003bc030400ef073302a5401ae089e006b8228801ae07c6006b81f38152a00bb0029002ec00dc00bb0509002ec001400bb088d002ec190400bb0271002ec117c00bb0893002ec16c400bb01bd002ec16b400bb01ed002ec117400bb0453002ec12b400bb0895002ec08a400bb028b002ec21d400bb0679002ec250c00bb05a9002ec18f400bb0867002ec11c400bb0285002ec119c00bb0463002ec077400bb01d5002ec113400bb0263002ec18ec00bb05af002ec23fc00bb044f002ec114400bb053d002ec146400bb0531002ec192400bb0525002ec238c00bb0887002ec039c00bb001d002ec083c00bb0205002ec0a0c00bb0051002ec026400bb0161002ec12ec00bb078b0427401160a120045822f8011608b60045822c8011606860045828d8011605c60045824680116129e0045847e80116090600458288801160ac60045829e801160a3e00458298801160a4a08a4801bc1424006f076d001bc1dec006f0393046a400a6000a0029847f800a61016002981d6800a60a8a0029829c800a60a5a0029822f800a608ba00298227800a608a20029822d800a608b200298229800a600520037801b80116008a005d81428017600ee005d8184801760ffa005d824a80176061e005d818d8017605ae005d818b801760576005d8453801760a4a005d82ae801760d6e005d848c801760a62005d82b1801760a7a005d825f801760a22005d83e4801761112005d846f801760f76005d8472801761156005d81d9801761076005d803d801760906005d8286801760376005d8393801760386005d818c801760cf2005d83218017600ba006b8493801ae022e006b82eb801ae025a006b80b5801ae1246006b82a5801ae07ee075c802ec23fc00bb030f002ec0c6400bb0643002ec19e400bb0257002ec114c00bb0317002ec117400bb031b002ec157400bb045f002ec1ff400bb0525002ec14c400bb053d002ec144400bb07c9002ec1eec00bb03b3002ec20ec00bb08e5002ec237c00bb044f002ec114400bb069b002ec1a9400bb064d002ec0bac00bb01b5002ec0c2c00bb005d0035c022c00d7009b0035c035c00d701650035c01ac016307290058c04e40163054b0058c0fdc0eb9007b822f801ee000a007b803b801ee05ae007b801b801ee0052007b815d801ee1016007b81d6801ee0a8a007b829c801ee0a5a007b8184801ee114e007b848c801ee0ac6007b822d801ee08b2007b824a801ee008a007b81dd801ee0a1e007b803d802c60c9a00b182f6802c605d600b18183802c6036201d0803dc001400f70029003dc00dc00f70077003dc0aec00f706b7003dc117c00f707fd003dc149400f70531003dc14f400f70511003dc222400f702d7003dc202c00f703ad003dc151400f70539003dc14b400f70309003dc229c00f70919003dc158c00f7045b003dc116400f70495003dc0eec00f7050f003dc02c400f70453003dc0c5c00f708ff003dc0c3c00f7045d003dc0c6c00f7055d003dc1f2400f707bb003dc0ecc00f7083b003dc011400f708e5003dc237c00f704bf003dc0a1400f7044f003dc114400f7007b0062c0c64018b06790062c249c018b01170062c175c018b012d0062c05ac018b09230062c152c018b03f703ae401ee000a007b8014801ee006e007b803b801ee0576007b835b801ee08be007b83fe801ee0a4a007b8298801ee0a7a007b8288801ee1112007b816b801ee1016007b81d6801ee0a8a007b829c801ee0a5a007b8184801ee114e007b848c801ee0ac6007b822d801ee08b2007b824a801ee0776007b8287801ee0162007b8415801ee04b2007b8229801ee062e007b847f801ee061e007b822e801ee0636007b82ae801ee0f92007b83dd801ee0766007b841d801ee1156007b8022801ee11ca007b846f801ee097e007b8106801ee12b6007b816a801ee0382007b8234801ee0242007b8093801ee088a007b82ad801ee0de2007b803d80316060e00c5837480316104e00c5810a821820163045f0058c0aec016308ab0058c23fc0163030f0058c190c0163060f0058c0c640163030b0058c0834016301b300e0401de008a0077801b801de005200778002801de11fe00778233801de08ba00778231801de08a600778320801de124a007782d4801de0efa00778162801de11c60077815b801de054600778131801de0a4a007782b2801de0a6200778286801de0a7a00778288801de0f9200778444801de11be007783dd801de11ca007781d9801de0f4e00778062801de016200778353801de0d6a00778433801de11420077816a801de125a00778090801de0252007783f1801de057a007783e8801de05920077803b8032e014600cb814b8032e030200cb84ac8032e10c200cb810a8032e0c4e02508058c00a4016300370058c0014016309250058c0314016300450058c238c016305250058c14c40163053d0058c1444016307c90058c2394016302a30058c1904016305a90058c0adc016305650058c1434016308ff0058c0b14016304bf0058c118c016304670058c1df4016302630058c02c4019700990065c032c019b02bd0066c17b400a1) (ReplayFast.packedGroup 4 0x176000a005d82848017608be005d801b801761126005d812c80176008a005d82568017600ee005d8288801760a7a005d8298801760a2a005d822e8017608a6005d844a801760516005d81328017612ae005d82ee801760cfa005d8334801761122005d80a2801761286005d8014801761092005d807f801760532005d833c801760d96005d8134801760be6005d830f801760a4a005d82328017608c2005d84b6801760c8e005d84b580176029a005d843b80176052a005d811d801760766005d8144801760f5a005d836d8017602b6005d82158017602be005d849f8213a0053045f0014c00dc005308930014c0964005300450014c0174005308790014c09a40051005d822f80176006e005d84498017604b2005d8022801760a12005d842b80176111a005d822e8017608a6005d825680176112a005d8145801761286005d814e801760cb6005d8314801760cc2005d832f8017612d6096c8014c0014005305090014c117c005300370014c224c005302590014c0114005304ad0014c01dc005305110014c14f4005305310014c1454005308570014c2234005306cb0014c250c0053061f0014c14940053029f0014c18cc005306310014c18dc005309810014c238c005304210014c0fac005304290014c10b4005309850014c0054005308a50014c01f40053051f0014c0214005305630014c135409050005822f80016000a00298014801760a12005d84a180176111a005d8150801760c82))
def a4 : List (Nat × Nat) := [(2,0x1aa0ad), (20,0x3841aa04e), (27,0x35410e04e), (34,0x6a833809c00a), (46,0x1fc0f006a828409c01d), (53,0x19cc1aa065), (59,0x339871c1cc0d5)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x893002ec096400bb0045002ec12b400bb0077002ec144400bb053d002ec14c400bb0515002ec187c00bb0525002ec117400bb0453002ec225400bb028b002ec0a7c00bb08ff002ec09a400bb005d0062c2234018b063d0062c18ec018b08e30062c221c018b06450062c0074018b00c50066c033401a303e30068c12e401a3084f0068c0254097500cd84a180336000a00cd82848033608be00cd801b80336112600cd812c80336008a00cd82568033600ee00cd8288803360a7a00cd8298803360a2a00cd822e803360b4e00cd802e80336111a00cd822980336112a00cd82d780336019a00d1812d80346101a00d1828c8034600da00d1830d803460a4a00d1831e8034611c600d1800c80346018a00d1801480346109200d1830f80346051600d183ef80346076600d183d3803460f5a00d1838b80346114a00d1842780346053200d18303803460a3e00d183fa8034610a200d180cd80346126a00d1807a81f62019b00c50066c1424019b045f0066c00dc019b08930066c0964019b00450066c12b4019b00770066c1444019b053d0066c14c4019b05250066c0174019b088d0066c18f4019b08e30066c250c019b063b0066c221c019b001d0066c09a4019b00290066c2124019b00050066c1454019b061f0066c1174019b04530066c2254019b028b0066c0a7c019b00cd0068c009c01a304b90068c135401a300e50068c1f7c01a3050f0068c0ecc01a307ad0068c229401a3084f0068c147c01a3098502b140336018a00cd82848033608be00cd801b80336112600cd812c80336008a00cd82568033600ee00cd8288803360a7a00cd8298803360a4a00cd802e80336111a00cd831e8033611c600cd84a1803360c7600cd844380336003a00cd832280336000a00cd828a803360c3e00cd822e8033608a600cd844a80336051600cd814f8033611fe00cd804280336012a00cd83d780336096e00cd84278033607c600cd826e80336127a00cd831081c5a018b05090062c117c018b00370062c224c018b02590062c0114018b04ad0062c01dc018b05110062c14f4018b05310062c1494018b005d0062c2234018b063d0062c238c018b09430062c18ec018b08870062c0074018b06450062c1a1c018b02690062c0014018b05150062c187c018b045d0062c114c018b08950062c0a2c018b029f0062c23fc018b044f0062c1144018b03c10062c0efc018b03e50062c0fa4018b02a50062c00b4018b05490062c015c018b00950062c0ebc018b07c50062c12dc018b03b10062c23bc091d005d8134801760cd2005d84a1801760052005d842480176000a005d82848017608be005d801b801761126005d812c80176008a005d82568017600ee005d8288801760a7a005d8298801760a2a005d830f801760a4a005d822e8017608a6005d844a801760516005d8132801760d96005d84ab8017600ba00c580658031601fe00c5806280336078200cd81df80336077200cd825480336127e00cd803d80336009a00cd814680336116200cd8016822ca018b09430062c00a4018b08490062c1174018b04530062c1424018b045f0062c00dc018b08930062c0964018b00450062c12b4018b08950062c0a2c018b02650062c255c018b005d0062c032c018b06070062c03fc018b08a10062c0a44018b00050062c01dc018b05110062c14f4018b05310062c1454018b06cb0062c19fc018b02690062c19a4018b05250062c0a7c018b044f0062c0314019b028d0066c10a4019b01490066c22c4019b02310066c213c019b08e30066c09fc019b07ad0066c1ec4019b03b30066c0494019b07bf0066c0fb4022500cb833e8032e0cd200cb82328032e08c600cb82e68032e044e024a8062c0014018b05090062c117c018b00370062c224c018b02590062c0114018b04ad0062c01dc018b05110062c14f4018b05310062c1454018b06cb0062c0994018b02690062c250c018b00290062c2124018b061f0062c1494018b045d0062c114c018b08950062c0a2c018b02990062c181c018b00b10062c0304018b08a50062c213c018b051f0062c2614018b07d90062c1374018b05630062c2144018b01990062c0054018b04830062c24e4018b02cb0062c2044018b06810062c221c018b01050062c01040e5500c181ee8030607b200808058c250c016300290058c2124016306070058c0a64016300050058c14240163045f0058c00dc016308930058c0964016300450058c12b4016300770058c14440163053d0058c14c4016305150058c1b2c016302650058c1494016300870058c04940163019b0058c2504016307d90058c064c016308ad0058c026c016307bd0058c105c1271009b84a18026e0052009b84248026e08ba009b82298026e0a12009b822f8026e006e009b84498026e04b2009b80228026e095a009b844a8026e0516009b814f8026e0ea6009b808c8026e0f9e009b82048215200bb045d002ec114c00bb0509002ec117c00bb0037002ec224c00bb0259002ec011400bb04ad002ec225400bb028b002ec099400bb0957002ec001400bb0077002ec144400bb053d002ec14c400bb0515002ec1b2c00bb067d002ec09a400bb0675002ec19a400bb0943002ec00a400bb0849002ec187c00bb0525002ec169c00bb0451002ec177400bb0891002ec19e400bb0299002ec03fc00bb0145002ec08ac00bb005d004dc0a6c0137089d004dc01ec0137009b0058c02b40163019b0058c1f64016301930058c213c016302970058c0f7c016307a30058c0894016302510058c147c016301eb0058c0854016305530058c1c740163003f028c4026e08ba009b82298026e08be009b801b8026e1126009b812c8026e008a009b844e8026e1286009b80028026e0a12009b82568026e00ee009b82888026e0a7a009b82988026e0a2a009b830f8026e0a4a009b844a8026e0516009b82d38026e1032009b84278026e0fea009b81378026e00da009b81128026e048e0388803dc1b2c00f703c1003dc0f1400f7093f003dc021c00f9) (ReplayFast.packedGroup 3 0x2590066c0114019b04ad0066c01dc019b05110066c14f4019b05310066c1454019b061f0066c23fc019b045d0066c113c019b07ad0066c12ec019b03b30066c1a54019b07bf0066c006409e500c5808e80316012a00c584a180316005200c58424803160bfe00c58002803160a1200c5822f80316006e00c584498031604b200c5802280316095a00c5803b803160a2200c5829e803160a6200c5828a803160c3e00c582928031608ba00c5822980316112a00c5814580316053e00c581508031611fe00c581f1803160f9e00c5805f8031607da00c58427803160f5a00c5825d80316076600c5834e803160fe200c5826f80316081e0112802ec250c00bb0005002ec142400bb045f002ec00dc00bb))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xd184498034604b200d1802280346095a00d1803b803460a2200d1829e803460a6200d182928034608ba00d1822980346112a00d181458034604fa00d1834e803460c8a00d18323803460f1600d184438034610c200d1843a80346042a00d1831280346113a00d1812380942019b09430066c0014019b05090066c117c019b00370066c224c019b) (ReplayFast.packedGroup 0 0xd184a180346005200d18424803460a1200d1822f80346006e))))
def a5 : List (Nat × Nat) := [(46,0x35414204e), (61,0x5601b00b8030016808003a005), (77,0x2c00d504001980c805e02e013804001d), (88,0x12d06a81f40d805c027008003a004), (96,0x4b015806c01e00c005a023), (98,0x4441aa04e024804401c004), (101,0xe820f1075835414207c), (102,0x9704b01aa04e024008c02200e), (104,0x38185c01aa0bb032813807e011)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5310062c1494018b001d0062c238c018b08ab0062c0174018b045d0062c2254018b05a70062c250c018b07270062c1774018b00c50066c1924019b06450066c0d04019b08870066c07ac019b01d700db403160f8200c5822980316084200c58289803160a1200c5822f80316006e00c584498031604b200c5802280316095a00c58212803160aaa00c581ef8031607b600c581ec8031607ba00c584a180316000a00c5803b803160a2200c5829e803160a6200c5828a803160c3e00c5822e80316112a00c5847f8031608ca00c5823180316012600c5804e80316015e00c5804080316103200c58146803160b9a00c582e4803160e0e00c5828c80316052e00a4805fc117c017f0037005fc224c017f0259005fc0114017f0509005fc12b4017f0077005fc1444017f053d005fc14c4017f0525005fc0074017f08e3005fc22ac017f005d005fc250c017f0029005fc2124017f0005005fc1454017f061f005fc1174017f0453005fc2254017f028b005fc169c017f029f005fc2294017f084f005fc147c017f03e3005fc0f9c017f041d005fc10a4017f042d005fc2614017f0851005fc24f4017f07df005fc158c017f0935005fc0ecc017f0483005fc2044017f03c9005fc0f2c017f004f005fc0e24017f01eb005fc205c017f088d005fc1b2c017f00f7005fc02fc018b06a90062c096c018b07270062c06dc018b05dd0062c098c018b01d70062c19e4018b08870062c1914018b00550062c0264018b01990062c140c018b014d0062c2184018b09170062c0a640fb100bf8002802fe0a1200bf822f802fe006e00bf8449802fe04b200bf8022802fe095a00bf803b802fe0a2200bf829e802fe0a6200bf828a802fe128600bf8214802fe085a00bf8027802fe071200bf822e802fe0b4e00bf8455802fe08a600bf844a802fe03d600bf840b802fe111a00bf8365802fe005200bf8424802fe0c3e00bf8292802fe017e00c58443803160bda00c5832280316020a00c582ce80316011204dc805fc0014017f0943005fc1424017f045f005fc00dc017f0893005fc0964017f0045005fc12b4017f0077005fc1444017f053d005fc14c4017f0515005fc10a4017f042d005fc013c017f0389005fc107c017f045d005fc1074017f03e3005fc24f4017f055f005fc0174017f0029005fc2124017f061f005fc114c017f0895005fc23fc017f07d1005fc075c017f0639005fc2234017f0771005fc1b2c017f00f7005fc0854017f04dd005fc25b4017f009d005fc066c017f0647005fc1d24017f0093005fc09140df9004f830f8013e0c36004f80368013e0b66004f804e80202003b0509000ec117c003b0037000ec224c003b0259000ec0114003b04ad000ec01dc003b0511000ec14f4003b0531000ec1494003b0943000ec013c003b04cf000ec0074017f0421005fc2614017f08a5005fc147c0ac5001d84a180076000a001d82848007608be001d801b800761126001d812c80076008a001d82568007600ee001d8288800760a7a001d8298800760a2a001d829280076009e001d800e802fe110e00bf8073802fe0a3200bf8036802fe0c3600bf8324802fe0c3e00bf822e802fe08a600bf844a802fe051600bf814f802fe054200bf83e0802fe0a2600bf8427802fe07b200bf81ef802fe084a00bf83d6802fe0f4600bf82aa802fe076600bf8062802fe0fbe00bf805f803360fe200cd83fb80336015a00cd804180336000a00cd82848033608be00cd801b80336112600cd812c80336008a00cd82568033600ee00cd8288803360a7a00cd8298803360a2a00cd82338033608c600cd812d80336002a00cd83e180336113605aa8062c250c018b00290062c2124018b05ff0062c0014018b05090062c117c018b00370062c224c018b02590062c0114018b04ad0062c01dc018b05110062c14f4018b05310062c1454018b061f0062c0a7c018b07330062c0064018b00e50062c1ef4018b04090062c1cbc018b04f30062c03f4018b012502dc4013e1286004f80148013e1092004f82ff8013e04ba004f80028013e0a12004f822f8013e006e004f84498013e04b2004f80228013e095a004f803b8013e0a22004f829e8013e0a62004f828a8013e0c3e004f82928013e08ba004f82298013e112a004f81458013e053e004f82278013e009e00c5825c80316018a00cd8427803360f5a00cd81d9803360f7e00cd800c8033601ca00268062c250c018b00290062c2124018b05ff0062c0974018b00050062c1424018b045f0062c00dc018b08930062c0964018b00450062c12b4018b00770062c1444018b053d0062c14c4018b05150062c187c018b029f0062c013c018b04b90062c1494018b045d0062c114c018b08950062c169c018b04670062c116c018b04630062c1164018b04210062c1074018b04290062c254c018b09850062c2294018b093d0062c0ebc018b051f0062c0ec4018b08510062c158c018b054d0062c120c018b04d50062c096c018b00150062c2234018b07170062c16bc018b080d0062c16ac018b02990062c181c018b00f50062c1464018b089b0062c203c110d004f84a18013e0052004f84248013e0bfe004f80028013e0a12004f822f8013e006e004f84498013e04b2004f80228013e095a004f803b8013e0a22004f829e8013e0a62004f828a8013e0a4a004f822e8013e08a6004f844a8013e0516004f814f8013e00ae004f80428013e012a004f80ae8013e018a004f80668013e114a004f84278013e0a3e004f81f38013e130a004f84288013e0fbe004f82b18013e126a004f81d98013e0906004f81e48013e0796004f82d98013e0712004f80688013e01ce004f84438013e020a004e8073c117c01cf00370073c224c01cf045d0073c114c01cf05090073c096401cf00450073c12b401cf08950073c07ac01cf025d0073c017401cf00050073c01dc01cf05110073c14f401cf05310073c145401cf05a70073c114401cf07d10073c22fc01cf01d70073c223401cf01b70073c005409f5) (ReplayFast.packedGroup 4 0x3460f8200d1822980346017e00d18210803460a2600d182848034608be00d1801b80346112600d1812c80346008a00d1825680346084a00d182aa8034600ee00d18288803460a7a00d18298803460a4a00d1800e8034611c600d1845580346019a00d1802e80346128600d18002803460a2a00d1830f8034608ba00d1844a803460b4e00d184468034611f200d180dc803460e2e00d1840b80346036e00d18393803460a3200d18131803460bba00d18324803460f2e00d1805682062019b005d0066c0014019b05090066c117c019b00370066c224c019b02590066c0114019b04ad0066c01dc019b05110066c14f4019b05310066c1454019b027b0066c1b2c019b05a9044640316017e00c582138031608ba00c583e08031608a600c58210803160a2600c582848031608be00c5801b80316112600c5812c80316008a00c5825680316084a00c582aa803160abe00c5803b803160a2200c5829e803160a6200c5829280316003a00c5847180316128600c58002803160a2a00c5830f8031611fe00c580628033604b600cd82238033609e600cd804e80336097600cd813e803360c8a00cd832380336110e00cd82a880336042a07708062c1f04018b04530062c02fc018b04210062c144c018b05090062c117c018b00370062c224c018b02590062c0114018b04ad0062c1094018b05550062c01dc018b05110062c14f4018b))
def a6 : List (Nat × Nat) := [(14,0x6a8138022004), (39,0x5601b007602f016809804800e), (95,0x6a8138044004), (98,0xd502700f001c004), (102,0x35409c03d), (104,0x6a8138038004)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2790011c0f940047044f0011c1144004703e90011c152c004705110011c14f4004705310011c1494004707df0011c0ecc004707a70011c23fc004702ad0011c0014004702ab0011c187c0047045b0011c1164004704a30011c12a4004703eb0011c0efc004703c10011c00740047045f0011c1ff4004709050011c1c54004707170011c18fc004701d50011c222c004701ff0011c09a4004706350011c18ec004702470011c00b4004708490011c00ec004708610011c214c004701a50011c181c11c1001d80028007608be001d822e80076089e001d82288007608a6001d8284800761286001d801b80076053e001d84498007604b2001d802280076095a001d844a8007600ee001d8145800760a22001d829e800760a62001d8292800760a2a001d830f800760052001d84248007600ba001d800e8008e0782002381df8008e0786002381dc8008e07ca002381f48008e0952002384528008e0fbe002382a48008e0a3e002381d98008e075e002384948008e07620023849a8008e11de002382478008e0866002380118021e11c6008782ff8021e005a008780268021e012a008783828021e0b66008784468021e05620087831f816a20047001d0011c0f94004704510011c113c004703e90011c1524004707df0011c0ecc004705090011c117c004700370011c224c004702590011c0114004704ad0011c01dc004705110011c14f4004705310011c1494004703b90011c22940047051f0011c24a40047045d0011c114c004708950011c0a2c004703af0011c0ec4004708ef0011c123c004707a70011c12a4004703c50011c0f04004700cd0011c250c004700290011c2124004700050011c14540047061f0011c169c0047029f0011c23fc004708ab0011c008c010f04b70043c025c010f009d0043c020c010f007d0043c09bc010f006d0043c0a34010f02b10043c1724010f08170043c1734010f088d0043c03fc010f06a9049f4008e003a002381f28008e07d2002383ef8008e0766002382848008e08be0023801b8008e11260023812c8008e008a002382568008e00ee002382888008e0a7a002382988008e0a4a002384a18008e04fa002383248008e0c8a002383238008e0562002384438008e10c2002380eb8008e042a0770800ec1424003b045f000ec00dc003b0893000ec0964003b0045000ec12b4003b0077000ec1444003b053d000ec14c4003b0525000ec250c003b07c1000ec1174003b0453000ec0074004708e30011c02fc004704210011c1094004704270011c144c004705550011c157c004700230043c09f4010f06490043c1914010f06470043c0d04010f08870043c1544010f01d70043c08540ee1002384a18008e0052002384248008e01a2002383548008e0f82002382298008e017e002382108008e0a26002382848008e08be0023801b8008e11260023812c8008e008a002382568008e084a002382aa8008e00ee002382888008e0a7a002382988008e0a4a0023800e8008e11c6002384558008e019a002380028008e0a2a0023830f8008e08ba0023844a8008e0516002382d38008e11fe002380738008e01f20023812d8008e09e60023840a8008e024a002381478008e00460087843a8021e041a008781028021e0506008780438026e0b9a009b807f8026e0c0e009a8043c1174010f04530043c1424010f045f0043c00dc010f08930043c0964010f00450043c12b4010f08950043c1964010f022704584008e019a0023805f8008e000a002382848008e08be0023801b8008e11260023812c8008e008a002382568008e00ee002382888008e0a7a002382988008e0a2a002384a18008e0c3e002380738008e01f20023812d8008e09e6002380438008e015a0023847f8008e102a002380688008e018a0023822e8008e0f5a002381d98008e0f82002382298008e0842002382898008e084a002382aa8008e084e002381ef8008e077a002381ee8008e0a4a0023800e8008e11c6002384558008e0052002384248008e112a002381458008e05220023833c8008e029a002384b48008e01ca002380588008e0b9a0023848b8008e04820023828c8008e014a002383dc8008e007e002380c58008e031a00228058c250c016300290058c2124016300d10058c1aa4016300050058c14240163045f0058c00dc016308930058c0964016300450058c12b4016300770058c14440163053d0058c14c4016305150058c03fc016301450058403e6128600f98014803e6109200f98068803e60d5200f983e0803e608a600f9805f803e6084200f98289803e60a1200f9822f803e6006e00f98449803e604b200f98022803e6095a00f98212803e60aaa00f9803b803e60a2200f9829e803e60a6200f98292803e6003a00f98471803e6115600f9802e803e6000a00f9828a803e60c3e00f9822e803e6112a00f982d3803e60e4e00f980db803e60bba00f9823a803e608ee00f98075803e601fe00f9840c803e6028a00b08075c119401d704630075c1c1c0b9900e780688039e08ba00e7805f8039e0f5a00e781d98039e0f8200e782298039e084200e782898039e0a1200e7822f8039e006e00e784498039e04b200e780228039e095a00e782128039e0aaa00e781ec8039e07ba00e7803b8039e0a2200e7829e8039e0a6200e782928039e003a00e784718039e115600e780668039e00ba00e784a18039e005200e784248039e000a00e7828a8039e0c3e00e7844a8039e051600e782d38039e04c600e782238039e089600e783938039e0bba00e7833c8039e12d200e7844e8039e01ca00e780408039e103200e781468039e0b9a00e781208089201cb07c10072c114c01cb00bf0072c108401cb05130072c142401cb045f0072c00dc01cb08930072c096401cb00450072c12b401cb04250072c155401cb05dd0072c250c01cb00290072c212401cb00d10072c1aa401cb03df0072c001401cb00770072c144401cb053d0072c14c401cb05150072c02b401cb071d0072c245c01cb00ff0072c05140161) (ReplayFast.packedGroup 3 0x2383ef8008e07660023822e8008e08a2002382278008e0a92002381d78008e0762002384778008e0aba0023841d8008e0a96002382888008e0a7a002382988008e0a4a002380028008e05560023830f8008e08b60023822c8008e0946002382548008e078a002381df8008e0782002381da8008e050e002382118008e112a002381008008e03d600238011800a604ca00298365800a60c02002983da800a609f600298016800a6119a00298131800a6010a002980d2800a6082a002980db800a600fa00298265800a60fba002980df800a6051a00298112800a6110e0029814b800a6048e002983cc800a610c2002980b881b920047045d0011c114c004702870011c2254004701eb0011c108c0047))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x378002800de05560037830f800de08b60037822c800de094600378254800de078a003781df800de07820037822f800de0052003783fe800de0c7e00378445800de04d20037831d800de005a00378443800de012a04ae8014c1b2c005306010014c16640053008500164008e08a60023800e8008e07d60023847f8008e055a002381f28008e07d2) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x3783ef800de07660037822e800de08a200378227800de0a92003781d7800de076200378477800de0aba0037841d800de0a9600378288800de0a7a00378298800de0a4a) (ReplayFast.packedGroup 0 0xde08a60037800e800de07d60037847f800de055a003781f2800de07d2))))))
def a7 : List (Nat × Nat) := [(14,0x1aa04e), (17,0x35419e0bb048022c0ce005), (20,0x12006b01800b404801d0088038018008), (27,0x38c0d505d82400d6005), (117,0x74107d03b01aa07c)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x43800e8010e000a0043847f8010e08ba004382278010e08a2004382298010e1076004380168010e0f8e0043803f8010e012a004380578010e0ff6004380528010e0a22004380218025e012e00c584178031604d200c582ff80316109a00c580718031610f200c582ed8152a012f0005004bc0aec012f00970062c2134018b06350062c222c018b0665043c4025e056e009782b28025e0f92009780938025e0132009780118025e003a0097822d8025e08b2009784728025e11be0097804b8031604ce00c582f6803160ed200c583ba81532012f001d004bc237c012f07c9004bc2394012f02bb004bc1744012f028d004bc202c012f03ad004bc1514012f0539004bc14b4012f045d004bc1eb4012f08a7004bc1e9c012f0023004bc0014012f045f004bc114c012f02bd004bc231c012f08bf004bc222c012f0665004bc19cc012f068d004bc1a2c012f05cd004bc0514012f08dd004bc0b34012f064d004bc2284012f0569004bc08c4012f020304624010e0f92004380028010e00da0043830d8010e08a60043800e8010e1076004380168010e00fe004381468010e11fe004383e38010e024e0043806b8010e015e0043804b8010e012a0043804c8010e0c92004383d38010e00460043822f8010e08a20043822d8010e08b2004381328010e09f6004380588010e056e004382b28010e017e004380628010e057a004380618010e117e004384728010e11be004383dc8010e11ba004382a68010e01d60043814b8010e0146004381318010e008600cd8241803360a1a00cd83c68033601a600cd832b80336086a00cd80db8033608ee055a8062c0994018b045b0062c1164018b02670062c1b64018b07a50062c262c018b040f02a64030e109a00c3822e8030e0f5a00c383d38030e004600c3800e8030e101600c381d68030e0a8a00c3829c8030e0a5a00c384618030e0bd600c384198030e041200c380a281772017f001d005fc09a4017f06a9005fc1aac017f0833005fc2134017f05eb005fc0514017f02090166402c6003a00b18300820ba014b08ff0052c1f1c014b00af0052c0254014b00990052c1174014b03b30052c1eb4014b00230052c0074014b045f0052c14f4014b07f90052c14c4014b05250052c238c014b08a50052c147c014b05630052c026c014b07e90052c1694014b086f0052c0384014b07e70052c2134014b05e10052c099c1181009b800e8026e010e009b83848026e01ba009b80708026e03ce084c8043c1174010f03b30043c1eb4010f001d0043c09a411710077822e801de0766007783d6801de003a00778035801de0596007781c4801de0a220077830d801de0a7a0077826e801de0a6200778042801de005a00778292801de0b1e00778370801de004e00778134822e2006f03b3001bc0074006f0005001bc114c006f083b001bc00b4006f0037003bc025400ef005d003bc186c00ef006d004140176003a005d840580176075a005d8164801760a32005d829f801760a22005d829880176105e005d8292801760c0202fe801bc114c006f001d001bc0ecc006f083b001bc00b4006f045d001bc1eb4006f07a7001bc008c006f0005001bc23fc006f080b001bc0eb4006f045f001bc113c006f0459001bc1f1c006f02e1001bc0b24006f0519001bc14fc006f0511001bc14c4006f07c9001bc1494006f08a5001bc147c006f0563001bc0114006f0695001bc1a6c006f069d001bc1914006f0647001bc1664006f0083001bc01f4006f082f001bc221c006f0861001bc156c006f0597001bc09bc006f006f001bc0a34006f011d001bc0574006f08bf001bc0854006f089d001bc11a4006f0483001bc1434006f0255001bc030c006f0201001bc1154006f0207001bc0894006f027f001bc0904006f0737001bc1734006f0037002ec051400bb05c3002ec239409b50045822980116003a0045841d8011611fe0045836b801160b220596801bc0074006f02ff001bc117c006f07fd001bc1f24006f0453001bc0ecc006f083b001bc1e9c006f0005001bc1664006f0083001bc01f4006f055b001bc165c006f006f001bc2014006f050d001bc1914006f0717001bc221c006f0145001bc170c006f00e1001bc239411b9002d800e800b611fe002d8405800b6075a002d8042800b6013a002d83e3800b60592002d828c800b60a7e002d8288800b60a62002d8417800b60a4a002d830080bfa0047001d0011c0014004708ff0011c11740047044f0011c1144004704530011c0f04004703c50011c0f94004703e90011c0fac004704a90011c0ab4004702ab0011c152c004707df0011c15240047061f0011c1444004703b30011c0ebc004703b10011c23bc0047055d0011c20ec004700230016c1464005b061b0016c01b4005b07c70016c027401050023822f8008e076e002381dc8008e07ca002382278008e08a2002381f48008e0a96002382888008e0a7a002382988008e0a4a002384528008e0a3e002382b18008e08ba002382a48008e075e002381d88008e11de002382ae8008e0fbe002381d98008e0f4e0023847f8008e055a002380028008e05560023830f8008e08b60023822c8008e0946002382548008e07d6002381e28008e0786002381df8008e07820023800e8008e0b82002382298008e006e002382ad8008e0b2e00238011800b61126002d838f800b6005a0045802680116010a00458022801760d96005d8466801760e0a005d803e801760996005d8146801760b92005d82e68017601fe005d80a280176031e005d839f82622008b03c10022c0efc008b04a90022c116c008b04590022c128c008b08ff0022c0ab4008b00050022c0aac008b061f0022c00b4008b00570022c1144008b07830022c0f94008b044f0022c0fa4008b054b0022c1444008b053d0022c14c4008b05250022c1524008b03af0022c0ec4008b001d0022c119c008b045f0022c118c008b07fd0022c18fc008b07b70022c16ac008b06350022c18ec008b02630022c2124008b08870022c23940fc5) (ReplayFast.packedGroup 3 0xa584a680296109200a582b380296046e00a580708029611ca00a5808a8029601e200a5807681dba0097045f0025c14c4009705250025c221c009708bf0025c0854009700970025c1ff40097045d0025c114c0097089d0025c119c009704650025c077c009701e10025c071c009702630025c159c0097004b0052c00bc014b05170052c1b3c014b01f30052c07bc014b01f50052c199412990097831d8025e03be009780f08025e0392089a8021c00740087045d0021c19240087061b0021c01b400870043004bc1574012f0403004bc0ffc012f02cf004bc1fec012f0935004bc02a4012f00dd004bc1b84012f0027004bc17fc01c5004380368010e0c36004383248010e00ee004381d98010e0f4e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x378288800de0a62003782ae800de009a0037804a800de023a003783e4800de0a4a0037801b80296114a00a58135802960a3e00a582b180296008a00a5813e802960d2a00a5834d802960d3a00a58322802960c8e00a5832580296110e00a58430802960a8600a5845f80296113a00a5810a80296012e00a58025802960cd200a58319802960d0a) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x378011800de003a00378405800de075a0037822f800de08b60037822c800de08a60037803b800de008600378170800de05920037828c800de0a7e003781c6800de00ba) (ReplayFast.packedGroup 0 0xde08ba003781d9800de0f5a))))))
def a8 : List (Nat × Nat) := [(17,0x6a833c120005), (22,0x25a0d505d02400dc03001780b401c00c), (27,0xdde0d506782e812003001780b401c00c), (34,0x3a11c0caa812e06a819007c03001780b401c004), (37,0xc405a608e03fc1aa0cf05f02dc1480a001e008003c00c), (67,0x1bbcba00d50678084038011), (75,0x37817c0b704f827411c01e), (77,0x1bbcba0554088035419e02f00e0044018004), (88,0xce611006a824006002f00e804401c00c), (95,0x6a833c12006d016808403a010), (97,0x70306a833c12006d03000b403c010)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x118167800460aba0011815b800460aca0011816580046008600118471800460a4a00118298800460a7a00118288800460f92001183dd8004607660011842380046015e0011800280046058600118036800460c360011801b8004604b60011840580046075a001182a28004608ce001182308004608c60011815d800460b56001184458004604c6001182f8800460cca0011834880046014e0011843c800460a660011842480046013e00118326800460bda001181638004605720011815e80046038e01ce8005c0074001700050005c202c001703ad0005c1514001705390005c002c002305150008c149c002305310008c14f4002305110008c004400bb0601017f4004608a6001180118004600860011801b8004600ee001181d980046003a0011822e80046000a001180058004606d2001182ae8004606c6001183248004606ca0011822f8004605ba001183d6800461016001181d6800460a8a0011829c800460a4e00118452800460a3e001182b180046108e0011809380046012a0011804c800460a2a00118298800460a7a00118288800460f920011800f8004604b60011823380046089e001182288004608c60011800b80046061a001184828004600ba001182d5800460e4200118286800460c76001180088026e1116009b843c8026e0a96009b83458026e1092009b806e8026e06da009b847282372002f001d000bc113c002f0451000bc0034002f001702a540176000a005d828a801760a62005d829e801760a22005d83e480176003a005d82338017608c6005d8186801760b56005d81318017603a6005d8192801760e56005d80848017603b6084c8005c1174001700230005c010c001700370005c01dc001703b30005c1eb40017001d0005c007c0017025b0005c202c001703ad0005c119c0017045f0005c113c001704510005c118c001704530005c003c001700190005c00540017000b002ec0e2400bb02e1002ec146400bb053f002ec0e3400bb0315002ec144400bb0531002ec157400bb05ab002ec1f2400bb054b002ec149400bb083b002ec037400bb00e3002ec229400bb0087002ec239400bb051f002ec158c00bb0483002ec143400bb0003002ec074c00bb0025002ec221c00bb0057002ec02540de1000b801b8002e002a000b800c8002e001e000b80118002e0086000b803b8002e0766000b800e8002e003e000b812d8002e11fe000b84058002e075a000b82a28002e0a72000b822e8002e089e000b82288002e08a6000b802e8002e0a4a000b82988002e0a7a000b82888002e0f92000b80358002e0a96000b84778002e0eca000b806e8002e01c6000b82ae8002e050a000b82ff8002e11ca000b841d8002e0f8e000b84858002e012a000b80938002e0ffe000b80128002e0582000b80058026e07e6009b82978026e022a009b83058026e12aa051c802ec01b400bb061b002ec192400bb045d002ec0ecc00bb07ad002ec007400bb001f002ec23fc00bb0467002ec117c00bb0463002ec114c00bb08a5002ec1ff400bb0087002ec147c00bb05ab002ec098c00bb005d004dc158c01370407004dc0f5c01370985004dc1574013700a7004dc20ec013700af03e34017608be005d83fe80176003a005d82868017600ba009b80e98026e110e009b801d8026e0f32009b80868026e01c60934803bc007400ef001f003bc096c00ef0005003bc23fc00ef04c9003bc119c00ef045f003bc116c00ef0463003bc116400ef07ed003bc166c00ef07c9003bc144400ef053d003bc146400ef0531003bc192400ef0525003bc145400ef000f003bc186c00ef006d003bc006400ef0015003bc1f7c00ef07fd003bc038c00ef05ab003bc17fc00ef0901003bc098c00ef005d003bc158c00ef051f003bc229400ef04bb003bc02bc0f2d005d813180176003a005d800f8017611fe005d8241801760a1a005d83c38017603a6005d83f18221a006f0043001bc0074006f0005001bc23fc006f04c9001bc117c006f045b001bc1164006f005d001bc007c006f0037003bc1fb400ef059b003bc1f2400ef0511003bc14f400ef0519003bc14c400ef0649003bc149400ef0515003bc186c00ef0077004dc158c0137051f004dc2294013704f3004dc027409750077822c801de08b600778021801de003a0077802e801de003e0077801b801de0b36007783e4801de0a220077828c801de000a0077829e801de0a620077828a801de00da0077830d801de0a4a00778324801de0f8200778229801de0762007781d7801de12a600778289801de1072007783f7801de11fe00778232801de08be0077822e801de08c600778263801de00ee009b802b8026e010a009b804a8026e0152009b808e8026e00fe009b83e38026e09ea009b81468026e098a009b84128026e0b26009b82af8026e0aa2009b83128026e013600a583f38029604ce00a5845f80296042a00a583138029610b200a582e7802960fc200a5814b802960b9a00a5812580296014600a5833e8029604c601e0804dc0a3401370005004dc11640137045b004dc166c013707c9004dc14440137053d004dc14c401370515004dc14940137001d004dc20e40137045f004dc1ff401370719004dc1c4c013707df004dc038c013705ff004dc181c013707f3004dc121c013700e903f8401de003a0077800f801de004600778002801de0e1200778370801de04d2007782ff801de120a007783928213200bb0043002ec008c00bb001d002ec116c00bb0459002ec238c00bb02b7002ec159400bb0525002ec12fc00bb0531002ec00dc00bb053d002ec166c00bb07c902884010e000a0043830f8010e0c0602c2801bc1174006f03b3001bc1eb4006f0023001bc0074006f0005001bc202c006f03ad001bc1514006f0539001bc117c006f0453001bc00dc008702c30021c0d94008705150021c0b74008705270021c0da4008703630021c14c4008708a50021c1574008706490021c14f40087051f0021c1444008705630021c211c008700950021c02c40135) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x10d02a640176109a005d8471801760a4a005d8298801760a7a005d8288801760f92005d83dd801760766005d83d380176059e005d8002801760586005d822e8017604ce005d8319801760186005d82f58017604fe05b68008c114c0023000b0008c0b24002306490008c0074002300230008c1174002302cf0008c1574002302b70008c1594002302cb0008c010c002308e30008c1494002305310008c14f4002305110008c1f24002307bb0008c0ecc002308470008c05940023083b0008c1e9c002300050008c0b0c002302690008c004400bb00bf002ec1aa400bb06ab002ec17ac00bb02bd002ec09fc0b6d001181348004608a6001180058004605920011832480046003a001180118004608ba) (ReplayFast.packedGroup 2 0xef0453003bc192400ef001d003bc117400ef02cf003bc157400ef02b7003bc159400ef02cb003bc010c00ef08e3003bc149400ef0531003bc14f400ef0511003bc1f2400ef07bb003bc0ecc00ef0847003bc026400ef04bf003bc116c00ef0459003bc0af400ef098b003bc1e9400ef))))
def a9 : List (Nat × Nat) := [(5,0x1aa0cf05d024005e011), (8,0x1aa0cf05d024005e021), (11,0x19ccaa811006a824006002000e804401c00d), (27,0x1aa0cf05d024005e00c), (33,0x6a824006202f), (46,0x17006a833c13e0900370180060010), (59,0xd504f024007602f0100074020004)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x63f002ac16a40f6d0047804a8011e003a0047800f8011e000a0047822f8011e0036004784268011e10f20047814e8011e0cb6004783308011e0cbe004784378011e008e00558288801560a7a00558298801560a4a0055828a801560dc207fc8023c06ac008f01650023c0074008f045b0023c1164008f07c90023c1eec008f08ef0023c0ecc008f08610023c23c4008f04ed047340106000a0041822f801060a4a0041828a80106002a07fc800dc02540037001d000dc00140037045f000dc17fc003700e1000dc1c2c00370013000dc14440037053d000dc14c400370525000dc14540037001503fe4004e003a001380708004e0bfe001380d58004e024e001382328004e08ba001382318004e08a6001383e48004e00d6001383dd8004e11de001384728004e0766001382ae8004e05f20013846e8004e0f4e0013841d8004e10c2001383ff8004e0b9a001383358004e0c8e001380d18004e0cb2001383448004e052e024c8008c002c002300430008c008c0023001d0008c00140023080b0008c0eb4002305450008c14e40023052d0008c0a040023045d0008c116c002304590008c238c002305d10008c0adc002302bf0008c1594002302c30008c0b2c002302cf0008c1494002308a70008c12fc0023055d0008c14c40023053d0008c1444002307c90008c1eec002303b30008c0044002702850009c2394002708df0009c004c0037001b0020c0114008301270020c06ac008300410023c1f44008f00370023c15b4008f02d30023c1aa4008f066b0023c1d1c008f01150023c1214008f04f70023c03dc0a9900418471801060a4a00418298801060a7a00418288801060f92004183dd8010607660041802180106003a0041815b801060aca0041825f80106000a004181618010605960041822e80106059e004182ae80106008a0041804c8010611be004184728010608a60041841d801061016004181d6801060a8a0041829c801060a5a0041815f80106114e004182e88010608b60041822c80106057a004182f6801060fc6004183ba8010604c6004182a6801060f02004182ea815b2006f062b001bc0a6c006f001d001bc237c006f07c9001bc2394006f07bb001bc0ecc006f07a7001bc0014006f07d1001bc0854006f056d001bc1aa4006f08dd001bc1734006f0917001bc090c0b9d001b80098006e11c6001b82928006e0a62001b829e8006e0a22001b83e48006e0f76001b81d98006e0016001b822f8006e04fa001b83228006e0c8e001b83258006e057a001b84308006e058e001b845f8006e042a001b80ef8006e03c2001b80e48006e03ae08928009c0044002708e30009c1494002705310009c14f4002705110009c1f24002707bb0009c0ecc0027045d0009c0b3c0027055d0009c0074002700230009c0adc002705650009c12fc002702cb0009c0014002702c30009c002c002700430009c114c002706690009c19d400270013000dc011400370645000dc191c0037064b000dc0af400370861000dc0b1c0037089d000dc08540037094d000dc130c00370237000dc091c11290013833e8004e04d2001383348004e003a001384718004e0a4a001382988004e0a7a001382888004e11be001383e48004e11ca001383dd8004e0766001383d38004e08ca001382318004e024e001380d58004e11ba001382e68004e049a0013814b8004e0486001381698004e0cd608008008c238c002305250008c14c40023053d0008c1444002307c90008c1eec002303b30008c1174002302cf0008c15740023001d0008c008c002302b70008c1594002304bf0008c0b2c002300050008c0b0c002302bf0008c002c002300430008c23fc0023080b0008c0eb4002305450008c14e40023052d0008c116c002304590008c2134002300110009c004c00370633000dc18dc003708c3000dc0ae400370645000dc011400370099000dc09a400370823000dc1f1400370483000dc00c40037054d000dc010400a9001384268004e08a60013800e8004e05960013822e8004e059e001382ae8004e11c6001382928004e0a620013829e8004e0a22001383e48004e0f76001381d98004e1076001383d38004e00460013815b8004e0aca0013825f8004e000a001381618004e0086001382278004e08a2001384198004e10f20013814e8004e0c52001383308004e05a6001382ee8004e0c8e001382668004e0fca001380b280112002300050008c0aec0023063f0008c18d41115000b80218002e0046000b800e8002e08ce000b822e8002e08c6000b82298002e006e000b812d8002e00160011847180046056e001182b28004605960011816780046059200118292800460aba00118324800460a620011829e800460a22001183e4800460f76001181d980046107600118423800460132001180938004602ca001180088004e0026001b815d8006e0b56001b81318006e0036004784268011e00ba004780ed8011e0fc602bc800dc0aec003708e3000dc149400370531000dc14f400370511000dc1f24003707bb000dc0ecc003707a7000dc0afc0037001d000dc00140037080b000dc0eb400370545000dc14e40037052d000dc2394003708df000dc2374003707e3000dc1734003708c7000dc1a2c1115001380088004e08a6001380058004e0592001383248004e003a001380118004e08ba001381678004e0aba0013815b8004e0aca001381658004e0086001384718004e0a4a001382988004e0a7a001382888004e0f92001383dd8004e0766001384238004e02ca001380938004e01ae001380578004e1076001380028004e0586001380368004e0c360013825f8004e006e001382278004e08a20013822d8004e08b20013800d8004e0026004782a58011e09060047805e8011e00ee0047802e8011e050a004784728011e11be004780698011e0136004782a68011e01d20047808d8011e022a004780238027e0cf2009f83358027e0146009f81668027e10c2009f814b8027e0c4e009f810a8173a0137096f004dc106c0145) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x515003bc010400ef06e1003bc1d0400ef027f003bc21bc00ef00dd003bc038400ef062502834005e0c020017800e8005e003e001780218005e000a001784058005e075a001782a28005e0a720017822f8005e01620017800a8005e002e0077819e801de05ba00778293801de0ac6007784528147a00bb001d002ec007c00bb0043002ec001400bb080b002ec0eb400bb0545002ec14e400bb052d002ec117c00bb044f002ec114400bb030d002ec1ff400bb02d7002ec0c2400bb0525002ec229c00bb0531002ec15b400bb053d002ec158c00bb0511002ec017400ef082f003bc003c00ef0019003bc120c00ef054b003bc03740e45005d800e801760bfe005d807180bf200ab0005002ac099400ab) (ReplayFast.packedGroup 2 0x5d830080176003a005d800f801760dc2005d83a08017604fe005d84378017601ba005d8070801760a0e005d833082132008f000b0023c0154008f001d0023c0044008f001f0023c010c008f00230023c0014008f00950023c011c00bb005d003bc180400ef0017003bc144400ef053d003bc14c400ef))))
def a10 : List (Nat × Nat) := [(5,0xd506782e812002f), (8,0xd5067824005e010), (9,0x33984bc1fc0d505d818405e011), (11,0x19cc2200d504800bc03a011), (13,0x9783f81aa0bb04e018405e011), (27,0x19ccb5057f0b003fc1aa0cf05d828013e061), (32,0x5f806a827002200d), (35,0x25e0d5067828012002f), (42,0xd505d828013a090), (46,0x88035414002f016807402200c), (77,0x29c13a05d01b80b6050027812c08c03e01e00ec05400e)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x77841d801de000a00778232801de08c60077843c801de0df200778424801de11b600778335801de06da007780d1801de0d120077814b8093200bb0003002ec144400bb07c9002ec1eec00bb03b3002ec1e9c00bb0011002ec005c00bb015d002ec047400bb000b002ec010c00bb001d002ec117400bb0453002ec227400bb062b002ec017400ef0215003bc01dc013f029d004fc21e4013f04c3004fc2124013f0243004fc2394013f07e102e6401de0c560077822e801de08a60077844e801de003a00778035801de0f92007783dd801de076600778477801de0aba0077841d801de0f4e00778300801de013e0077843c801de098600778424801de048600778472801de09b605cc802ec114c00bb001d002ec000c00bb0511002ec01ac00bb07c9002ec1eec00bb03b3002ec117400bb08ef002ec157400bb083b002ec1d9400bb07ad002ec004400bb0017002ec057400bb011d002ec013400bb0057002ec180400bb0047002ec007c00bb000b002ec010c00bb0023002ec170400bb0005002ec202c00bb03ad002ec151400bb0539002ec119400bb0461002ec01dc00bb004b002ec149c00bb0015002ec1b2c00bb04f9002ec0174014b06f10052c0114014b069d0052c192c014b032b0052c027c014b08790052c2124014b00e10052c0454014b08f30052c1474014b02350052c1af4047d009f814d8027e0f92009f83dd8027e0766009f83d38027e003a009f822e8027e0c4a009f83178027e10de009f839b823c200730601001cc098400730001001cc00bc00710083824c8159a00bb0077002ec18ac00bb0453002ec007400bb07bb002ec0ecc00bb045d002ec23bc00bb055d002ec20ec00bb07ad002ec09e400bb0043002ec23fc00bb080b002ec0eb400bb0545002ec14e400bb052d002ec119c00bb045b002ec118400bb0459002ec22bc00bb0645002ec1cac00bb059d002ec175400bb04af002ec023400bb0263002ec097c00bb054d002ec156c00bb026f002ec263c00bb07c5002ec091c00bb01cf002ec17c403fd004b822f8012e114a004b84438012e0a3e004b83228012e1012004b82b181bc2000700110001c1804000700470001c002c000700550001c00740007001f0001c010c000700230001c0014000704670001c117c000704610001c14f4000705310001c1494000705150001c0104000706cb0001c0174000700570001c0134000700850001c13e4000704f30001c22940007051f0001c158c000700030025c18ac0097004b0041c0964010700a90041c120c010708870041c1914010700770041c1e4c0107059d0041c15040107025f0041c00c4010705670041c1b34039d0077800e801de08c200778231801de05060077801d801de109a007783148085a0097045f0025c00140097053d0025c14c4009705150025c1b2c0097004d0025c13e4009705250025c0214009704f30025c22940097051f0025c158c0097001d0025c23fc0097050d0025c208c0097006f0025c221c009700830025c22fc009702150025c09ac009701e10025c012c00ef0263003bc150400ef0571003bc192c0e35000380088000e003a000380118000e0086000380058000e008e0003802a8000e0a7a000382988000e00820003803b8000e01ba0003822f8000e0c02000380028000e0a2a000383658000e00ba000380268000e09f2000382928000e010a000382798000e114a0003828f8000e0ac6000383e08000e08a60003826e8000e0a260003808e8000e08a20003827d8000e003e0003847f8000e08ca0003822e8000e08c6000384428000e0e02000382fa8000e053a000383318000e014a000381338000e117e000380018027e1126009f82868027e00de009f83778027e00fe009f81d28027e0aa2009f81468027e0abe009f82c98027e0f0a009f80468027e04da009f83258027e0a82009f80e48027e032e009f80ef8027e03c6009f80fd8027e1092009f81418027e03fa009f847d8027e0e0e03aa8001c0074000700dd0001c007c000702590001c120c00070003004f40296003a00a5800880296003e00a5801180296110e00a584418029602aa00a58088816f2013f001d004fc02f4013f0441004fc198c013f029d004fc0474013f045f004fc099c013f08bf004fc075c013f05c5004fc078c013f01e1004fc2124013f025f004fc0a0c013f0115004fc15bc013f00f1004fc0184013f0567004fc071c0a810077822f801de0c0200778002801de0a7a00778298801de0a2a00778365801de00ba00778026801de09f200778292801de010a00778279801de114a0077828f801de0ac60077826e801de023a0077802b801de003a0077800f801de08ba0077803b8027e013e00a5839980296016200a5813380296117e00a5831c80296014a00bf8380802fe053a00bf805f8030e0a1a00c380eb8030e0b8a00c380f08030e109200c381418201a017f0733005fc0ffc017f0595005fc1f04017f0453005fc1374017f0513005fc0074017f0005005fc01bc017f06ef005fc01fc017f028d005fc0524017f0147005fc172c075500a5802b8029608be00a5836580296009a00a5827c80296010a00a5827980296114a00a5828f802960ac600a5839980296016200a5831c80296015200a48058c262c110d00a98315802a604ce00a9845f802a6042a00a980eb80782014b045f0052c1b2c014b004d0052c13e4014b00850052c13cc014b08a50052c147c014b05630052c0074014b08ff0052c1434014b08230052c01bc014b00c70052c221c014b05710052c22fc014b02150052c098c03c1009f80028027e0a7a009f82988027e0a2a009f82928027e08be009f822e8027e089e009f82288027e0fbe009f82a48027e0766009f81d78027e0762009f84778027e0aba009f80228027e04fa009f83228027e0c8e009f83258027e110e009f84308027e0a82009f845f8027e042a009f80ef8027e03c2009f80e48027e03ae0892803bc007400ef027f003bc21bc00ef00e1003bc036c00ef0507003bc19841099) (ReplayFast.packedGroup 3 0x5d83dd801760766005d80228017604fa005d8322801760c8e005d8325801761146005d8430801760a8e005d845f80176042a005d80548017603be005d80e48224a000700470001c0074000700110001c007c0007000b0001c010c0007045d0001c116c000704590001c114c00070003002ec144400bb07c9002ec01ac00bb0017002ec1eec00bb08ef002ec047400bb01a5002ec0ecc00bb055d002ec20ec00bb005d003bc218400ef0647003bc13b400ef04f1003bc1bb400ef0077004fc0a74013f01a3004fc0684013f043b004fc10c40b2d007783e4801de003a0077822c801de08b6007783dd801de076600778430801de09da00778323801de08a600778035801de08ba00778477801de0aba))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x380088000e003e000380058000e0086000380118000e000a000384058000e075a000382a28000e0a72000382968000e08be0003822e8000e00aa000380238000e0006005d8186801760ffa005d82b5801760636005d816b80176062e005d8184801760a4a005d82ae80176114e005d8298801760ada005d829e801760ac6005d8288801760f92) (ReplayFast.packedGroup 0 0xe003a))))
def a11 : List (Nat × Nat) := [(1,0xd5067828012002f), (28,0x8c00e006a01d00c8058022007), (37,0x5d009704781aa09e037017806002f011008001c004), (65,0xb4c0d505c028012c018), (84,0x3fc19e0bb050027c12408b)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x980028002605020009803b800260c760009834280026061a0009816b80026062e0009818480026063e0009817580026001e0009800c800260ed6000980048160a00ef001d003bc038400ef0285003bc09a400ef001f003bc001400ef08ff003bc202c00ef03ad003bc151400ef0539003bc117400ef044f003bc114400ef0453003bc214c00ef003b003bc01dc018705250061c149c018705310061c00640187053d0061c1444018707c90061c01ac0187054b0061c1eec018708ef0061c0fcc018703b30061c1574018708610061c20ec0187066b0061c1b5c018701150061c207c0b2d0077800e801de003e0077847f801de09760077812d801de04d200778002801de08ce0077822f801de08c6007783fe801de114a00778343801de0b560077828f801de0ace007780ea801de001200778037801de0ac600778272801de0a1a007781b7801de079a04f08037c101400df0401049a4011e00060047833e8011e04d20047833a8011e0cd20047800e8011e00220047800f8011e0016004780218011e0046004780028011e11fe004782338011e08be004782278011e08a2004782318011e08b2004782298011e008e006f8288801be0a7a006f8298801be0a4a006f828a801be00ee006f8070801be00de00c383fe8030e0c7600c383438030e007600c384438030e0c8a00c3805f8030e004e00c380128030e097a00c3812d8030e001e00c382d58030e04c600c380ea8030e0e5600c382868030e013200c3825d8030e114a00c3828f8030e0ace00c382b18030e001200c382028030e08020820805fc221c017f0645005fc117c017f07fd005fc010c017f0005005fc23fc017f0467005fc1144017f0463005fc015c017f0095005fc2024017f072b005fc1674017f04bb005fc098c017f08a5005fc0774017f051f005fc159c017f0783005fc158c017f0031005fc11040a1d006f800e801be01c2006f8002801be0a7a006f8298801be0a2a006f8292801be08ba006f8229801be113a006f800f801be11fe006f83e0801be08be006f800a801be0d96006f8370801be00ae006f8026801be010a006f804a801be023a006f827c801be09ba006f8279801be0a26006f8452801be0a3e006f82b1801be00de00bf8030802fe0a8200bf8058802fe042a00bf84a6802fe098600bf811b802fe048e08948058c00740163003b0025401be003a006f8262801be0b26006f83f08027a00c3064b0030c023400c3008b0030c01bc00c300610241401de000a00778023801de0a220077829e801de0a620077828a801de0a4a00778001801de04d20077833a801de0cd20077800e801de00220077800f801de001600778021801de00460077847f801de08be0077822e801de08c200778231801de08a600778426801de10da00778108801de043200778464801de0c6a00778319801de0c6e0077842c801de04fe00778123801de0ffa00778020801de110e0077843d801de104a00778370801de112a00778365801de0c8a00778411801de114a00778026801de012a0077811b801de01160077828f801de09f2007782a0801de00c2007782b18120a008f00030023c19f4008f06750023c19a4008f00110023c002c008f00430023c0074008f045d0023c1184008f04630023c114c008f07c90023c01ac008f07bb0023c23bc008f03b30023c1574008f07a70023c027c008f0047003bc005c00ef011d003bc057400ef005d003bc213400ef0211003bc086400ef08c9003bc216400ef027f003bc091c00ef07ff003bc156c00ef0605003bc04ec0e51005d800e8017611ca07e08023c002c008f00030023c19a4008f067d0023c1f24008f07bb0023c0ecc008f07a70023c027c008f080b0023c0eb4008f05450023c14e4008f052d0023c1174008f07ad0023c229c008f08ef0023c1574008f006b0023c09a4008f001d0023c0044008f001f0023c010c008f00230023c0014008f045f0023c011c00bb005d003bc18ec00ef0633003bc0c3400ef02d7003bc15b400ef0849003bc158c00ef08e5003bc029400ef01270022401760cd2005d833e801760f92005d83dd801760766005d83d380176013e005d840580176075a005d82a2801760a72005d82968017608ba005d83d680176114e005d822980176003a005d80358017611de005d82ae801761076005d813480176003e005d802180176000a005d822f80176089e005d82288017600ba0077803b802c6109a00b18071802c603b600b180f3802c60c6a00b182a5802c6061a00b1816b802c60ada00b1800c802c60ac605bc803bc007400ef0109003bc01dc014b001d0052c038411b9009f82328027e08c6009f82e68027e0486024c803bc202c00ef03ad003bc151400ef0539003bc14b400ef045d003bc1f2400ef07bb003bc0ecc00ef07ad003bc229c00ef0453003bc007400ef006b003bc23bc00ef055d003bc20ec00ef001f003bc010c00ef0467003bc117c00ef0463003bc048400ef011d003bc1d5c00ef072b003bc20bc00ef056d003bc098c00ef025b00ee4017608ba005d83e4801760f76005d81d9801760f5a005d83d38017611de005d82ae8017600d6005d833e8017604d2005d833480176003a005d800f80176000a005d840580176075a005d82a2801760a72005d829680176060e005d81928017605b2005d802e801de0c6a00778457801de109200778022801de01c20077801d801de024e08dc8023c1174008f07c90023c1eec008f03b30023c1eb4008f07a70023c19f4008f02690023c19a4008f001d0023c007c008f00050023c202c008f03ad0023c1514008f05390023c14b4008f06450023c192c008f0047003bc0c1c00ef02d9003bc18d400ef0687003bc22bc00ef0849003bc0bb400ef00e1003bc00ec00ef005d003bc0c9400ef04e5003bc047411b9005d82328017608ba005d8231801760ec6005d812180932008f045d0023c114c008f089d0023c19d4008f06690023c18ec008f02150023c2534008f03130023c130c008f02370023c091c1129) (ReplayFast.packedGroup 3 0x19829880102001f084d0007c0074001f001f0007c0014001f045f0007c038c001f030d0007c0b5c001f02eb0007c15b4001f01e70007c158c09c90001800180006109a0001831a8000604d20001831980006003a0001831b8000610f600018023800060cd20001843f8000605220001800880006003e0001801180006000a0001822f80006002e00018288800060a7a00018298800060a4a0001828a80006114a000183708000610620001828f800060ace0001806e800060002000f80378003e0ac604828004c09a40013001d0004c007c001300430004c0384001300270004c0094001300090007c0994001f00170007c0104001f05110007c14f40a610009800e8002601c20009813480026003e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x63b0007c16ac001f05110007c00ec001f02630007c14f4001f072b0007c14c4001f0525044340006000600018134800060022000180218000600460001800e800061016000181d6800060a8a0001829c800060a5a00018426800060c6a00018319800060c6e0001843d80006114e0001800780006002e00018000800660a2200198240800660a7a) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x110000c007c0003000b0000c010c000300230000c119c000304630000c0004001300e10004c0024001f00270007c0264001f001b0007c004c001f025b0007c0994001f) (ReplayFast.packedGroup 0 0x300470000c000c000302690000c00740003))))))
def a12 : List (Nat × Nat) := [(0,0x11006a833c12002f), (35,0xff06a833c12002f), (46,0x1b142c00d503e818403a011), (48,0xaa812e05701b806e03001780b401c004), (55,0x354090013), (79,0x1d042000ff06a82f017607c), (82,0x33985801aa07d0308178040011), (88,0x5d009704781aa09e037018406002f011008001c004), (95,0x5d0088835417809e04c02400bc02f010007001c004)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x13829d8004e0a4a001381328004e120a001380018004e08a2001382308004e08c6001384268004e1176001381088085a000708ff0001c0004000705350001c14f4000705110001c1f24000707bb0001c202c000703ad0001c15140007053b0001c1494000702c50001c008c000700050001c1144000703810001c000c002702650009c2414002700870009c00440027011d0009c004c002b084d000ac22ec10f10013847f8004e0a6a0013829e8004e0a22001383e48004e003a0013822c8004e08b6001382768004e0cd6000e8008c23fc002302c50008c14d40023053d0008c14440023000b0008c117c002302df0008c0cfc0023080b0008c0eb4002305450008c14ec002305250008c22940023051f0008c158c002300050008c0d7c0023061d0008c0074002309030008c119c002304610008c1394002304d30008c0094002302f50008c0d3c002302570008c1a1c002306c100e54003e050a000f80028003e11fe000f84058003e075a000f82a28003e0a76000f82928003e04ca000f84828003e058a000f829a8003e0a7a000f82888003e0016000f82298003e08ba000f81bb8003e0f92000f83dd8003e0766000f83b28003e0f4e000f800e8003e014a000f817c8003e022a000f81bf8003e06f2000f84798003e0d16000f83898003e1116000f81138003e0be6000f847b82252000708ff0001c0004000705350001c14f4000705110001c1f240007001d0001c11640007045b0001c0e04000704ed0001c0b140007000b0001c117c000702df0001c0cfc0007080b0001c0eb4000705450001c14ec000705250001c22940007051f0001c158c000700230001c240c000700050001c0d7c0007044f0001c11440007030f0001c1804000700090001c04740007000f0001c152c000700030008c0a140023066b0008c0454002301170008c03a4002300f702a64000e0046000380008000e11fe000381628000e0702000380028000e06be0003800e8000e067e000384818000e0a6a0003829e8000e0a220003822f8000e05be000384058000e075a000382a28000e0a76000382928000e114a0003828f8000e0ac6000381878000e00120003802b8000e0006001181338004602ba0011822e80046109a001182f0800461182001181bc8004610fe0011836f800460cb6037e8001c23fc0007030f0001c117c000702df0001c0cfc0007080b0001c0eb4000705450001c14ec000705250001c22940007051f0001c158c000705350001c14f4000705110001c1f240007001d0001c240c0007000301934003e11fe000f80008003e058a000f80028003e06be000f800e8003e067e000f80118003e1206000f829a8003e0a7a000f82888003e08be000f816f8003e1016000f81d68003e0a8a000f829d8003e0a4a000f84528003e0a3e000f82b18003e061e000f80048003e02ba000f808e8003e00ae000f83008003e0016000f83e48003e0c3a000f822e8003e08c6000f83a38003e0de6000f84268003e0bc2000f81bc8003e0cc2000f83a68003e000608c08005c00740017044f0005c1144001700dd0005c036c0a9500098300800260c3a0009800e80026089e00098228800260dc2000980068002601b6054a8001c19b4000706010001c0074000704590001c116c000704ed0001c1674000700510001c1c0c0007077f0001c15340007003302874000600460001800e80006000a0001840580006075a000182a2800060a72000182968000608ba000180218000600160001813c8000600220001800f800060006000183348000604d2000180238000600020009802b80026012a000980d2800260012000f84268003e10fe000f831a8003e0c66000f831b8003e10b2000f84298003e10f6000f81418003e001e001380aa8004e0dd6001380258004e0aba001382928004e0a4e001382988004e0a7a001382888004e0f92001383dd8004e0766001383778004e00d6001380228004e10e60013816c822ba001f00030007c008c001f000b0007c09e4001f00110007c011c001f00010007c0024001f084d0007c18cc001f06350007c0074001f08610007c220c001f03b3041c40026034a0009808e8002601aa0009804a80026010a00098026800260cfa00098134800260cd20009800e80026003e000980218002601c2000980048003e001e001380838004e12020013843080eca001f001d0007c0014001f04650007c118c001f07e10007c003c0027036f0009c0db4002706470009c05540027066b0009c09340027029700d14003e003a000f83f08003e05f2000f80708003e003e000f80028003e0f82000f82328003e08ba000f82318003e08a6000f800a8003e0d96000f82798003e09f2000f826e8003e0a26000f80078004e074a001382a88004e0ef2001381d58004e0abe001381258004e044e001381468004e0ab200138038801fa001f02850007c0074001f08ff0007c0a04001f06470007c0554001f06eb0007c1bbc001f066b0007c1b5c001f06ff0007c0454001f01a30007c0684001f04190007c102c001f02970007c161403110009814280026034a0009808e8002601aa0009804a8002604d20009802180026003a000980028002611fe0009840580026075a000982a2800260a72000982968002605020009822f800260012000f81868003e05ae000f818d8003e062e000f81848003e063e000f84538003e0c8e000f80aa8003e0dde000f80838003e0cd6000f82b68003e0dae000f837f8003e022a000f80d18003e0342000f82b18003e12c2000f820c8003e0816000f814b8003e0a0a000f82c380622001301a50004c02540013067d0004c09a4001306690004c17cc0013001d0004c0014001308ff0004c202c001303ad0004c1514001305390004c1174001304530004c18ec001306870004c214c0013003b0004c02fc001305250004c149c001305310004c14f4001305110004c1f240013006b0004c1eec001308ef0004c0ecc0013055d0004c1d94001308610004c20ec001305e70004c1b5c10c5) (ReplayFast.packedGroup 4 0x3001d0000c0014000308ff0000c202c000303ad0000c15140003045f0000c008c000300010001c14d40007053b0001c0b7c0007033f0001c0b140007035f0001c14f4000705250001c240c000705110001c2294000707c90001c147c000707bb0001c158c000703b30001c002c000700030004c003c0013030f0004c00240027011d0009c057400270013000bc2134002f0629000bc0844002f0879000bc2164002f067d000bc0de4002f0913000bc0054002f0605030c40056000a0015847f80056106a037e8009c1804002708ff0009c14d40027053d0009c14440027000b0009c1f24002707bb0009c0ecc002707a70009c00740027045d0009c114c002702850009c23940027005d0009c0be40027037f0009c0de40027062d0009c0044002708950009c252c0027037d0009c182c002708f3008a40046044e00118120803aa001f00030007c23fc001f00010007c14d4001f053d0007c1444001f07c90007c1eec001f03b30007c1e9c001f080b0007c0eb4001f05450007c14ec001f05250007c0b14001f00230007c0074001f00050007c1174001f04530007c0994001f09050007c021c001f00110007c0474001f00130007c2394001f00a50007c0be4001f000f000ac0dfc002b0379000ac182c002b0713000ac0df4002b0227000ac252c1129001380028004e11fe001384058004e075a001382a28004e0002))
def a13 : List (Nat × Nat) := [(0,0x35419e090), (8,0x1d041fe0fd07883ac1aa07c), (10,0x2000f006a82f00f802e)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8f30009c05b40027074b0009c1a5c02ed000781448001e0cd60007800e8001e11fe0007829a8001e0a7a000782888001e11be000783e48001e08b20007822d8001e09da000782298001e08ba000781bb8001e0f76000781d98001e0eca0007822f8001e05be0007819f8001e1016000781d68001e0a8a0007829d8001e0a4a000784528001e0a3e000782b18001e06f6000782ae8001e000a000781af8001e055a000782278001e08a20007844a8001e0ab60007810d8001e043a000780a78001e06fa000781a78001e11e6000783088001e090e000780bc8001e02ee000782cf8001e0e66000782a68001e0a96000780648001e0306000782bf8001e00ea000782418001e000e0013805e815e2002300010008c002c002308ff0008c0024002303810008c19ac0023001d0008c14d40023053d0008c1444002308df0008c1f24002304590008c116c002304ed0008c1eec002303b30008c1194002304610008c0de4002300130008c244c0023037f0008c0044002b0295000ac1ae4002b0015000bc17c4002f0689000bc005c0033023f000cc0dd4003301af000cc0a4c0033067100d04004611fe001180028004606be001181bc800460c2e0011829a800460a7a00118288800460f92001183dd8004607660011800e8004612260011846f8004606fa001184798004612e6001180b58121a001300010004c23fc001300030004c21340013000b0004c0024002306250008c18b40023001301bf4002600020009800180026109a0009800580026003a0009847f800260a6a0009829e800260a22000983e48002611ca0009846f80026089e000982288002608b60009822c800260012001181bc800460cf20011800980046002a00118008800660be20019818780066002e001980b5800660b6a0019808a80066100e0019807b800660a960019807481532002f08ff000bc0014002f035f000bc0de4002f0617000bc14d4002f053d000bc1444002f07c9000bc1eec002f03b3000bc0074002f0913000bc1174002f037b000bc1574002f0377000bc0004002f044f000bc1144002f0453000bc1ca4002f003d000bc178c0a950013847f8004e0a6a0013829e8004e0a22001383e48004e0f76001381d98004e003a001381bc8004e12260013833c8004e11ca0013846f8004e000a001381af8004e0fca001380b582372002308ff0008c0dfc0023068b000a4002e11fe000b84058002e075a000b82a28002e0a76000b82928002e067e000b822f8002e0d52000b845b81ff2001300090005c0074001708ff0005c14d40017053d0005c1444001707c90005c000c0017084d0005c2394001708df0005c1174001704530005c22740017045f0005c0b7c0017033f0005c202c001703ad0005c15140017053b0005c1494001708a50005c147c001705630005c00140017035f0005c0ab4001700010005c22ac0017025d0005c1144001702910005c1abc001707270005c0834001708b10005c096c0017022f0005c07040017028d0005c002c002302990008c18840023022d0008c11a4002304730008c11d4002300110009c17c4002706730009c23b4002704c30009c0854002703270009c17b4002704ef0009c2374002701210009c047c00270013000bc0dd4002f063f000bc1a3c002f079d000bc0c3c002f0371000bc111c002f00ff000bc11e4002f0049000bc2264002f002f000bc07d401050013834f8004e0fce001383d08004e0ffa001380dc814320023084d0008c181c0023001d0008c23fc002305350008c14f4002305110008c237c0023080b0008c0eb4002305450008c14ec002305250008c003c0023062b0008c189c002303750008c2364002303270008c0994002300ff03a24003e0512000f82278003e08a6000f84768003e0bee000f80f28003e0472021e8005c117c001700010005c22ac001700090005c0974001706af0005c0834001701c10005c095c0017045d0005c114c0017089d0005c0a440017022f0005c0a240017001d0005c23fc001705350005c14f4001705110005c1f24001700030005c2134001708e50005c237c001707bb0005c0ecc001707a70005c00140017035f0005c202c001703ad0005c1514001704670005c11940017037f0005c0044001708950005c252c0017046b0005c08740017037d0005c25340017034f0005c14040017060b0005c23cc001703270005c1834001705ed0005c121c001701230005c1f6c001705370005c1a4c001701f10005c027c001701ef0005c09d4001706cf044b40026003a0009847f800260a6a0009829e800260a22000983e4800260006000984268002611ca000983dd800260766000983d38002608be0009816f80026067e0009840580026075a000982a2800260a760009829280026114a0009828f800260ac60009822e8002606f6000982ae80026000a000981af80026055a000981bb8002600020009812e8002608ca000982318002608a60009833a8002604d20009833e8002600560009831e800260d0200098341800260d96000981938002605ea00098277800260012000b84588002e0016000f81bf8003e013e000f80658003e049a000f81ba8003e0ab6000f814b8003e0fce000f80398003e0d3e000f801f8003e015600a28005c0a340017001d0005c117c001708ff0005c0b7c0017033f0005c202c001703ad0005c15140017053b0005c1494001708a50005c147c001705630005c0ab4001703270005c13bc001705350005c14f4001705110005c1f24001708e50005c237c001700050005c11440017045b0005c114c001702990005c23740017022d0005c0484001704730005c11d4001707a50005c0dd4001701ff0005c098c001701d90005c014c001702590005c00c409050009833e8002604d20009800e8002611fe0009829a800260a7a00098288800260f92000984728002611be000983dd800260766000980028002606be000981bc80026002a0009833c8002612260009846e8002602d607e48001c0004000706290001c18c410f1) (ReplayFast.packedGroup 4 0x2700010009c00440027020d0009c1174002704530009c2284002706af0009c0a440027000b0009c0074002708ff0009c14d40027053d0009c1444002708df0009c1f24002704590009c116c002700090009c0e04002704ed0009c1eec002703b30009c0dec0027055d0009c0ddc002708b10009c08bc0027028d0009c0a24002700070009c11a40027028b0009c089c002705570009c0dfc002708dd0009c06b4002701790009c004c002b0015000bc218c002f0173000bc1af406e50015847f80056000a001581af80056001200158008800560002001581068005608ba0015822980056114200158148800560d5e00158117800560512001581bd800560aba001581bb800560a6a0015829e800560a22001583e4800560f76001581d9800560702001580058005611620015814680056000e00158234800560aae0015800e8005608b20015822d8005609da0015846f80056044e001581bf8005611ba001580d68005602f20015800980056052a001584aa80056069e0015830680056024600158258800560cd60015812e800561016001581d6800560a8a001580d0800560daa0015813e800560ce200158337800561006001581ba8005606e600158340800560eb20015835e8005604ae001582fb800560fb600158347814da002708ff0009c0e040027066b0009c14d40027053d0009c1444002707c90009c0074002704590009c116c002704ed0009c0df40027))
def a14 : List (Nat × Nat) := [(1,0x7f83841aa0cf), (3,0xf107503a41aa07f036018405c020), (4,0x7f835419e02e), (5,0xd5048818405c021), (7,0x8003fc1f40ee07483981aa0be05e02c0140089), (8,0xf006a833c0c202e), (9,0x10006a833c0c202e)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8ff0013c117c004f044f0013c1144004f04870013c24dc004f091b0013c2474004f09210013c247c004f00270015c0ecc005707a70015c00ac005f054b0017c1444005f053d0017c14c4005f05250017c1454005f08a50017c007c005f07c70017c159c005f05190017c1a0c005f09170017c03fc005f07fd0017c241c0f01002b822e800ae08a6002b844e800ae02d2002b80b2800ae02c2002b8003800ae0046002b800e800ae104a002b8001800ae0002002b8227800ae08b6002b822c800ae07ca002b81f1800ae01de002b8078800ae01d2002b81f6800ae07e2002b83b2800ae01a6002b828e800ae0822002b8317800ae0a9a002b83e4800ae0a22002b829e800ae0a62002b8292800ae114a002b8058800ae0ace002b8340800ae129a002b835d800ae11a2002b800d800ae046602208013c0074004f00030013c001c004f08250013c2484004f03b30013c246c004f01af0013c0594004f00df0013c19e4004f00230013c1174004f04530013c2184004f09110013c191c004f01a30013c0684004f06eb0013c1bb4004f078f0013c104c004f055d0013c10c4004f09350013c0f8c0b2d001f80d78007e02ca001f80018007e003a001f806f8007e0cf2001f80038007e104a001f80028007e11fe001f82278007e08a2001f822c8007e08a6001f83268007e0f3e001f83998007e003e002782438009e126e002780788009e1236002784908009e0a96002784108009e0f8e002781d98009e0a220027807a8009e0826002783d38009e0a320027848b8009e12760860800fc000c003f0679000fc0074003f00df000fc1e7c003f064d000fc001c003f0825000fc0a14003f0001000fc0014003f08ff000fc117c003f049b000fc00ec003f0107000fc040c003f08e5000fc2404003f07c7000fc1a04003f0935000fc1f24003f03b3000fc03c4003f0511000fc1e9c003f0861000fc044c003f053d000fc1464003f0531000fc245c003f07d1000fc1494003f00ff03fe40056052a0015801180056003a0015841280056003e00148012c0074004b07cf0012c03640fbd002380028008e0c3e0023832180d9a003f045d000fc114c003f0159000fc1e44003f0157000fc1cec003f0147000fc04f4003f0137000fc1f7c003f03b3000fc2594003f0597000fc100c0ab9001b82338006e08c2001b81308006e036a01ca800cc23fc0033008b000cc12d40033080b000cc0eb400330545000cc14e40033045f000cc16440033005f000cc158c0033052f000cc22940a3d0017814c8005e087e0017821e806520027045d0009c0e940027055102af4000e000e0003822f8000e0002000384558000e003a000380028000e11fe000383e08000e08ba000382278000e08a6000384268000e10e2000383188000e0e22000382ec8000e0416000380018004e104a001382fa8004e053a001383338004e0cb60013832f8004e09560013840e8004e04260013812d8004e10a6001380098005e06de001784308005e0696001781cd8005e074a001782a88005e0eee001781d58005e07520017830f8005e0c42001781d98005e10d6001782898005e0abe001780a28005e108a0017826c8005e0c32001780388005e02ca001780b18005e0ab2001782d08005e01160017803e8005e08d2001780978005e00be001781358005e0446001780f480d720027084d0009c000c002700070009c0004002706310009c082c002704ab0009c084c002708530009c117c002708ab0009c1764002706670009c20740027025b0009c0a0c0027025d0009c07040027065f0009c196c0027029d0009c17d40027001d0009c1c44002708250009c1784002708710009c23fc0027045d0009c1164002700110009c06ac002701a90009c06bc00270013000bc0054002f061f000bc12d4002f086b000bc1b5c002f008b000bc005c0033085f000cc0a1c00330063000cc017c0033047b000cc0e1c003301f7000cc0d540033025f000cc1114003301b5024e4005e0c420017800e8005e000a001782278005e08a2001783f28005e028a001782668005e02b60017803e8005e0a22001781448005e00d2001781358005e0a7a001780f48005e0a620528800ac0074002b0825000ac0014002b0515000ac0d9c002b036b000ac14c4002b0643000ac25cc002b0511029e4004e000e001380008004e0e22001380018004e0bb20013814e8004e0cb60013832f8004e0c62001381058004e0956001381418004e0426001384298004e0022001380d58004e003a001384128004e0b82001380028004e066e001381d08004e06da001382578258a0023001d0008c2094002301a30008c0684002306eb0008c002c002305cd0008c0e84002303a70008c258c002307a70008c05bc002301830008c0ecc0fe1000b83e08002e08ba000b82298002e02fa000b80bf8002e12ce000b81d98002e0fe2000b80b88002e02de000b81cb8002e0a3a000b82898002e0abe05a08004c1174001304530004c1f240013006b0004c1eec001303b30004c1e9c001307650004c17340013051d0004c05f40013074b02cb4001e08be000780008001e11560007800e8001e000a0007847f8001e08ba000782278001e08a20007822d8001e08b2000782298001e0a6a000781bd8001e06ee000781af8001e0a7a000782ae8001e0a22000783e48001e0f76000781d98001e0012000781c08001e09da000780038002e109a000b82f08002e0b8e000b82f48002e0e5a000b83888002e0bb2000b84b88002e1226000b82668002e0cf6000b830b8002e0fca000b832f8002e10d2000b80d78002e06fa000b82348002e0e9605568003c23fc000f05350003c14f4000f05110003c1f24000f001d0003c1164000f045b0003c0024000f03810003c13b4000f00050003c0d7c000f00010003c1174000f04510003c114c000f08df0003c002c000f00110003c1abc000f08a10003c0834000f00130003c1964000f037f0003c2374000f01ad0003c05e4000f09450003c0a2c000f01410003c001c0e19) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x2f83d3800be122e002f814c800be028a002f8115800be0b2e002f82ad800be096e002f8123800be01a6002f832b80892005700030015c1aa4005700010015c117c005708b703fe4007e02ca001f80038007e0046001f800e8007e104a001f80018007e08be001f80008007e1156001f80028007e11fe001f81418007e0936001f801d8007e020e001f80848007e11ca001f84808007e011e001f83408007e0f92001f81d98007e0a22001f84308007e0a7a001f83138007e0a62001f80ef8007e0a4a001f828a8007e114a001f800f800ae0f8e002b82b3800ae0a32002b80e2800ae015208928013c0594004f00030013c0074004f00df0013c19e4004f00070013c2094004f00010013c0014004f) (ReplayFast.packedGroup 2 0x2f829e800be0a22002f83e4800be0f76002f81d9800be08ba002f8477800be0aba002f8035800be000e002f800e800be104a002f847f800be1016002f81d6800be0f8e002f829f800be000e002f800e800be104a002f847f800be0dae002f8011800be011a002f8137800be08ba002f8229800be113a002f8001800be01be002f8002800be08a2))))
def a15 : List (Nat × Nat) := [(1,0x35419e060), (3,0x35419e02e), (4,0x3a119cc2fc0fe07e03e01aa08003f81ec0bc03e), (5,0xbf03f81f00d504001fc0fa07b03b81c80bc03e), (8,0x5f81fc0fc07c03c01aa08003f817807c02f), (9,0x3a083f81aa07e), (10,0xb803c01aa08003c81c40a002f), (11,0x2f808003e81cc0d803c), (12,0x97035415006e03380f806002f016804801c004), (13,0x1aa0b80548280132091), (15,0x5c42c00f006a833c0e205f), (17,0x78035406202f), (18,0x37703540c2051), (19,0xb885801e00d506781c40bc020), (21,0x5d006a833c044021), (23,0x310853825c0ff078035419e07102f00f805a00e)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x41822e801060ffe004181d9801060b36004183e4801060a220041829e801060a620041829280106114a0041828f801060ac60041825f801060056004181ce801060f82004181ca801060a26004182a7801060ac200418480801060046004184128010600020041847f8010608ca0041823080106073e0041801e80106047a0041811d80106052600418317801060eee004182f3801060c8e004180d5801060b220041836b8217a007b001d001ec1164007b045f001ec116c007b049f001ec0b94007b0345001ec114c007b045d001ec1ffc007b03b3001ec166c007b07c9001ec1444007b053d001ec14c4007b0525001ec2294007b051f001ec158c007b04bf001ec0014007b0367001ec008c007b0825001ec23fc007b0277001ec1af4007b0387001ec192c007b0061001ec02e40c450037800a800de000a003781d0800de005e003781cf800de0d720037841b800de0be208348017c0054005f03a10017c0074005f04590017c117c005f045b0017c127c005f00070017c0b94005f03450017c114c005f045d0017c1ffc005f03b30017c166c005f07c90017c1444005f053d0017c14c4005f05250017c2294005f051f0017c158c005f04bf0017c00ac005f07c10017c0e54005f05130017c0014005f03670017c1774005f00230017c2094005f00030017c0004005f04650017c1144005f04630017c182c005f00310017c049c005f002f001bc1bec006f0707001bc0e2c006f04a7001bc1a24006f0469001bc20d4006f0555001bc18b4006f06f703bb400c60c1600318012800c6003a00318480800c6090e00318469800c601de0031839981f7a003f0289000fc0054003f0345000fc1164003f045b000fc114c003f045d000fc1ffc003f03b3000fc166c003f07c9000fc1444003f053d000fc14c4003f0525000fc00ac003f039d000fc1f04003f0395000fc144c003f054f000fc1584003f0003000fc0094003f001d000fc2404003f0465000fc118c003f028d000fc007c006303a10018c1c1c006300370018c14740063060b0018c00bc006304870018c1214006300ef0018c0fec0fbd002f814b800be08be002f800a800be05ca002f81a2800be08b2002f822d800be08a6002f822e800be0ffe002f81d9800be0b36002f83e4800be0a22002f829e800be0a62002f8292800be114a002f828f800be0ac6002f800e800be0006002f8480800be000a002f81b3800be093e002f8003800be0046002f8412800be0002002f8093800be035a002f837d800be0716002f8121800be0ea20776800fc0a24003f0015000fc0d14003f0459000fc116c003f0453000fc1174003f07ff000fc0ecc003f059b000fc1f24003f0511000fc14f4003f0531000fc1494003f002b000fc0e74003f07c1000fc0e54003f0513000fc153c003f0561000fc000c003f0025000fc0074003f0901000fc0014003f0367000fc001c003f0825000fc0a14003f044f000fc181c003f0149000fc0504003f07bf000fc217c003f0135000fc0fc4003f0133000fc10bc003f0355000fc0454003f039f000fc243c003f01ad02f340056000e0015801180056003a0015841280056000600158002800560f8200158229800560cf20015806f80056003e001580b58005602b2001583c88005602ae0015800a800be051a002f8289800be0512002f8017800c6004e0031801e800c60c32003180a1800c602760031828a800c6006200418298801060a22053c801ec00dc0b990027822e8009e0a3a002781d18157a003f0003000fc0074003f00df000fc19e4003f0007000fc008c003f0825000fc1f04003f045d000fc114c003f001f0013c0564004f07910013c055c004f00150013c0a34004f05130013c0a24004f002f0013c009c007b07e5001ec1734007b0037001ec1474007b03a302af400de08ca00378231800de0d7200378125800de0be208368018c11740063044f0018c1144006304530018c1f240063054b0018c1eec006308ef0018c04c4006303b30018c15740b2d002780028009e1016002781d68009e0a8a0027829c8009e067a0027828a8009e0a4e002780158009e0a6200278013800c60a22053c8017c0014005f045b0017c1164005f07a70017c0ecc005f059b0017c1f24005f05110017c14f4005f05310017c1454005f01470017c04f4005f044f0017c1e9c005f05a10017c0ecc005f013103df4009e00060027800e8009e01be0027833c8009e000e002782278009e08a2002783e48009e11ca002782438009e126e002781f88009e123e054a800fc000c003f0679000fc001c003f0023000fc0074003f0825000fc0014003f08ff000fc202c003f03ad000fc1514003f0539000fc1174003f0453000fc0594003f01af000fc007c004f00270017c09a4005f069b0017c1aa4005f04b50017c00ac005f05250017c149c005f05310017c14f4005f05110017c1f24005f006b0017c23bc005f055d0017c1eec005f03b30017c1d94005f002f0018c179c006308610018c068c00630031001bc14fc006f0033001bc022c006f06d7001bc10c40b2d00338405800ce075a003382a2800ce0a7200338296800ce114e0033800e800ce08be00338254800ce097e00338435800ce0fa2003382b6800ce05ae05628018c008c0063001d0018c2094006308ff0018c114c0063006d0018c0614006300910018c10c40b2d002f800f800be004e002f8003800be0046002f847f800be02ca002f800e800be104a002f834d800be096a002f8015800be0a4a002f8298800be0a7a002f8288800be1016002f81d6800be0a8a002f829c800be000a002f8293800be0a5a002f8453800be0006002f82f6800be0c9a002f8354800be0d46002f8134800be02d2002f80b3800be08be002f8000800be1156002f8017800c609520031825f800c610d60031810a800c60c4e003183b8800c604c600318018800ce0a7e00338036800ce014e003381eb800ce0ac6003382b6800ce118a05688018c000c0063045f0018c1f44006300370018c0b5c0ac5) (ReplayFast.packedGroup 4 0x11800e8004608b20011822f8004608b60011800a80046093e001180038004605ca001181a28004608a60011822e800460ffe001181d9800460b36001183e4800460a220011829e800460a620011829280046114a0011828f800460ac60011825f80046005600118001800461202001180028004606ce0011801180046104a0011800080046052a00118305800460062001180178004602420011809380046035a0011814c8004601620011837d800460d02001181c5800460fa20011818c80046105a00118286800460152001183bb800460c8e0010800fc0074003f0459000fc117c003f045b000fc0054003f049f000fc001c003f02e5000fc0d14003f0453000fc1174003f07ff000fc0ecc003f059b000fc1f24003f0511000fc14f4003f0531000fc1494003f08a5000fc147c003f0563000fc12fc003f002b000fc0e74003f07c1000fc0e54003f0513000fc153c003f0561000fc000c003f0901000fc0014003f0367000fc008c003f0825000fc0004003f0289000fc007c006f00370020c0a64008306070020c1884008300410021c00c4008701210021c049c008701ad0021c067c008700b10021c1bec008706810021c0e2c008707d10021c0c64008700ff0021c20b4008701910021c1434008701750021c02a40bcd0041800280106002a004181b380106006e004183108010600060041830380106003a0041822c8010608be0041822d80106093e004180038010605ca004181a28010608a6))
def a16 : List (Nat × Nat) := [(8,0x78035419e079), (10,0x78035419e071), (15,0x78035419e069), (19,0x3a083e01aa078), (24,0xddc16006a81e40c2020), (25,0x3541760a0017808803800f), (30,0xf9078035417208003800f005e020)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4181a8801060082030a801fc1844007f064f01784007e06b2001f800f800fe0c2a0300801ec000c007b0007001ec0074007b0005001ec23fc007b069d001ec1b14007b060b001ec00f4007f036b001fc0cd4007f038f001fc0c74007f07eb001fc168c007f006d001fc00fc008707c70021c02bc014500418364801060c920041800e80106000a004181a680106067600418191801060c3e0041843580106007e06d0801ec000c007b0007001ec0074007b08ff001ec1f04007b0453001ec1ac4007b060b001ec0d1c007b0397001ec009c007b038f001ec21ac007b0513001ec1564007b059304be400de000a00378228800de04b604fc8011c1174004704530011c0044004708a10011c1894004700010011c0834004702910011c1abc0047022f0011c22c4004702270011c22540047046b0011c00540047046d0011c117c004708ab0011c0074004704510011c116c004706750011c093c004707270011c081c004706570011c112408ad0015814c800560536001582328005608c600158126800560ce602528007c0004001f00110007c1894001f08b10007c0a34001f00050007c1194001f04510007c118c001f04530007c17c4001f000f000ac08b4002b00150011c0a6404990015822e8005608a600158008800560c4a001582f78005600020015810680056114200158148800560d5e0015811780056001e0015844a8005608d600158465800560506001584a68005612960015845880056000a001581468005608a20015811680056002a0023822f8008e11560023812e8008e0be6002380e08008e03ca002382f88008e04ee002380018008e050a002380038008e003a002384058008e075a0023822d8008e08b20023814b8008e04860023800f8008e006e00238011800f60a32003d81a0800f60926003d829f800f6065a003d8288800f610d6003d8298800f60bda003d846f800f611e6003d808a800f60712003d801782542006f0007001bc0074006f0005001bc202c006f03ad001bc1514006f0539001bc0cf4006f0527001bc14ac006f0363001bc0c94006f086b001bc00ac006f08d9001bc183c006f0649001bc1b24006f003f0368400be003a002f822e800be08a6002f828c800be071a002f8288800be0aba002f83e4800be1076002f81d981eea004700070011c187c0047045f0011c0004004708ab0011c0044004707270011c096c004700030011c0014004704670011c118c004706490011c186c0047006d0011c01fc004700b70011c02b4004706230011c028c004706a90011c17b4004702630011c1df4060d001f80018007e000e001f800e8007e000a001f847f8007e0f82001f82298007e06d6001f81a38007e072e001f80138007e066a001f81c78007e0c3e001f84358007e0a26001f82f68007e0b2607cc8007c117c001f00010007c22ac001f00110007c0834001f025d0007c1abc001f05f30007c0704001f05f10007c17bc001f045d0007c114c001f08a10007c0a44001f06250007c08bc001f08b10007c11a4001f047300074005608be001580008005611560015800880056041a0015812e800560d5e001582f9800560382001582f8800560bde00158312800561162001581468005608ba001582298005611420015814880056045e0015800180056000a00158228800560c160015830380056002a001f81d38007e045a001f84a58007e08e6000e800ac000c002b0607000ac182c002b06c5000ac1ac4002b069d000ac117c002b0001000ac22ac002b0011000ac17cc002b0727000ac096c002b05f1000ac1894002b08b1000ac0a34002b020d000ac1174002b0453000ac2284002b0291000ac1abc002b022f000ac001c002b001d000ac0014002b08ff000ac1f04002b0465000ac118c002b024d000ac089c002b0243000ac2254002b094b000ac11ac002b036b000ac0d1c002b0397000ac009c002b038f000ac2534002b0513000ac164c002b0559000ac01b4002b086b000ac1b5c002b009d003f40046000600118002800460f820011822e8004608a60011800a80046072a001181ce800460a26001182a7800460ac2001180088007e053a001f83358007e0c0e001f82a88007e0742001f800f8008e0be208348008c001c002300150008c0044004700230017c06ac005f01270017c0e7c005f03450017c1164005f045b0017c114c005f045d0017c1ffc005f03b30017c166c005f07c90017c1444005f053d0017c14c4005f05250017c00ac005f039d0017c1f04005f03950017c144c005f054f0017c1584005f00030017c0094005f001d0017c2404005f08250017c0004005f04870017c1214005f002f001bc007c006f0777001bc179c006f0647001bc068c006f040b001bc104c0fe1002f8002800be06ce002f835f800be007a002f832980e12003f0015000fc0044003f039f000fc18bc003f0007000fc008c003f001f0017c1174005f039d0017c1f04005f04530017c0e54005f05130017c153c005f05610017c1ffc005f03b30017c1774005f001d0017c2094005f04650017c1184005f023f0017c23dc005f02930017c08d4005f05550017c0e1c005f085d0017c018c0af9002381cf8008e003a0023822c8008e08be0023822d8008e093e002381728008e068a002382298008e08ba002383ff8008e0766002382cd8008e0f92002382888008e0a7a002382988008e0a4a002384528008e0a3e002382b18008e097e002381ce8008e0f82002381ca8008e0a26002382a78008e0ac2002380028008e06ce00238011800be104a002f847f800be08ca002f8230800be00c2002f81c3800be0d7a002f8017800de0aa200378317800de046a023e8017c0074005f04590017c117c005f045b0017c127c005f02e50017c0d14005f04530017c1174005f07ff0017c0ecc005f059b0017c1f24005f05110017c14f4005f05310017c1494005f08a50017c147c005f05630017c12fc005f00050017c0d9c005f00230017c2094005f08ff0017c191c005f06f70017c1b5c10bd) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x249000fc090c003f0023000fc17dc003f0269000fc18f4003f0683000fc00f4003f001f001fc00fc008300410022c183c008b00430022c1464008b03630022c0cb4008b03150022c0bec008b05110022c1b2c008b06450022c03cc008b08df03b94010e003a004380018010e0076004381428010e000e004380028010e11fe004383248010e00860045818680116060e00458175801160c36004580108011601e6004583e6801160b1e07728021c001c008706490021c0074008700030021c00ec008700050021c23fc0087045d0021c114c008706c90021c188c008700b30021c04ac008700310021c0ecc008707ad0021c21ac008707a50021c0c94008703330021c0cbc008707cd0021c15741075) (ReplayFast.packedGroup 2 0xac003c002b0001000ac0044002b0625000ac22c4002b028d000ac0834002b045d000ac114c002b08a1000ac0a44002b06af000ac08bc002b0003000ac0a14002b0007000ac0074002b0005000ac089c002b0895000ac252c002b021d000ac11ac002b094d000ac00ec002b0015000fc0a5c003f))))
def a17 : List (Nat × Nat) := [(7,0x7f835419e0b9), (8,0x3c01aa0cf), (10,0x7f83f41aa0cf), (23,0x1aa0ba037819007402f), (27,0x6a827011a08a), (33,0x35419e09e04e026010007901d80e0060020)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7c90017c237c005f07bb0017c0ecc005f083b0017c155c005f002f001ac1644006b0061001ac1a5c006b069b001ac0cac006b08dd001ac08d4006b0179001ac0cd4006b08f300bb400be0002002f8008800be0c4a002f8458800be000a002f8229800be051a002f8228800be002a002f8116800be08d2002f8239800be003e002f8197800be110e002f8292800be0a62002f829e800be0a22002f822e800be0666002f82ae800be0f92002f83dd800be0766002f82ab800be0046002f800e800be000e002f841d800be0006002f846f800be1016002f81d6800be0a8a002f829c800be0a5a002f8190800be05b2002f8457800be054e002f819b800be0076002f8106800be1142002f8148800be0d5e002f8117800be0512002f822f800be1156002f812e800be024e002f82be800be11ba002f8032800be00be002f8134800be0a1e002f8297800be036601c08011c1f24004707bb0011c0ecc0047001d0011c113c004704510011c235c004700bb0011c1ccc0a95001f814d8007e042a001f83138173a00370015000dc003c00370011000dc189400370003000dc001c0037001d000dc202c003703ad000dc11940037045b000dc118400370459000dc00ec0037001b000fc0a54003f0955000fc08fc003f0293000fc08d4003f001f0011c1464004703890011c0d04004704930011c14fc004703910011c0cb40047002f0011c14440047086b0011c14c4004705ed0011c237c00470951046e4007e000a001f82808007e003a001f80018007e0076001f80078007e0002001f80088007e0c4a001f84588007e051a001f80038007e08ce001f82328007e0c92001f800f8008e064a002381918008e0642002381958008e10d60023802d8008e0c26002382d98008e009e002380508008e00b2002382458008e06520023813a807ca003f0007000fc1924003f0015000fc000c003f001d000fc0014003f080b000fc0eb4003f0545000fc14e4003f045f000fc0084003f05ed000fc007c0047033d0011c149c004702ab0011c0db40047052b0011c0d84004708a50011c18240047060f0011c184c0047051f0011c188c004700b303af4007e0006001f82f68007e003a001f80038007e0042001f83248007e0002001f80088007e0c4a001f84588007e000a001f82298007e051a001f82288007e002a001f81168007e0516001f847f8007e0c3e001f80368007e0c36001f801e8007e0046001f82ce8007e0ed2001f83d08007e1012001f800f800d6006a003f8243800fe024e003f8094800fe024a003f8046800fe0126003f83fd800fe00fe003f83fa800fe02a6003f81e3800fe07820588801ac0074006b044f001ac1144006b0459001ac114c006b08df001ac1f3c006b00d9001ac1444006b0821001ac00d40a81002380038008e0c3e0023800e8008e00420023847f8008e013200238011800fe0b1e008c801ec0f64007b03db00274008e000e0023830f8008e0006002382f68008e003a002380108008e002a002380008008e0022002383128008e1162002381468008e08be002384558008e000a0023847f8008e1016002381d68008e0a8a0023829c8008e0f82002382298008e01120023804c8008e0166002380908008e00fe002380408008e0fea002380468008e0126002383118008e090a0023812d8008e0a26002382c98008e00ce002383938008e0b9a002382978008e0c7a0023807f81ff2003f045f000fc1174003f045b000fc1164003f059d000fc1da4003f040d000fc1534003f0491000fc1f24003f0511000fc14f4003f0541000fc14c4003f075f000fc1494003f08a5028f4006e003a001b80018006e0076001b80008006e0022001b83128006e1162001b80028006e08a6001b81468006e08a2001b800a8006e045a001b82348006e041a001b822e8006e1142001b81488006e0d5e001b81178006e0512001b80038006e11fe001b83e08006e089e001b810f8006e0036001f81b58007e068e001f81cb8007e0a3a001f80138007e066a001f81c78007e0c3e001f80368007e10d6001f82898007e0eca001f82c98007e0bda001f83228007e011a001f81d98007e0132001f80938007e004a001f82ce8007e0ed2001f82438007e081a07f0800dc007400370003000dc00ec00370015000dc003c00370001000dc00440037020d000dc1abc00370285000dc001c0037045f000dc22ac0037025d000dc00140037001f000dc1c9c003701c1000dc006c0047025b0011c06cc004708930011c06e400470023001ec00f4007f0519001fc0d8c007f032d001fc0c54007f02fb001fc1444007f061f001fc1b2c007f05ed001fc1914007f00f3001fc237c0ee5003d8001800f6000e003d8002800f6007a003f8186800fe060e003f830f800fe0bda0042801ec0074007b0003001ec00ec007b0007001ec0014007b06a9001ec010c007b061f001ec0cf4007b036d001ec0c94007b086b001ec03fc0e850023800e8008e00060023801d8008e000e002383528008e0c9e0023817d8008e0606002381758008e05de002381768008e01fe0023843581d0a003f001d000fc000c003f003b000fc0054003f0001000fc0044003f0625000fc22c4003f028d000fc001c003f0005000fc18f4003f0683000fc007c004706b30011c1b0c0047064f0011c1954004708f50011c0bec004702f30011c0bac004702f70011c00840047006d0011c212c004707a50011c09ac0047008900404007e0002001f83418007e0c7a001f81348007e003a001f80018007e0076001f81428007e000e001f80028007e1016001f81d68007e0a8a001f829c8007e003e002380218008e0c3e0023819e8008e0a4e002381b68008e061a002381798008e10d6002383f38008e01fe002380798008e02420118800fc0004003f0683000fc18f4003f0269000fc0074003f0003000fc00ec003f0285000fc001c003f0005000fc1464003f0363000fc0cb4003f0315000fc0bec003f0511000fc187c003f06cb000fc1914003f00f3000fc237c0ee5) (ReplayFast.packedGroup 3 0x3583cd800d604be00358131800d60a9a003580ff800d60f8a0035833e800d60c7e0035824c800d605d6003582b4800d6092e003582b18262a005f045d0017c114c005f00110017c2284005f06250017c0004005f08b10017c0014005f028d0017c1144005f00150017c08b4005f04730017c007c005f001b0017c18ac005f08ed0017c0a4c005f001d0017c000c005f003b0017c11a4005f020d0017c0a44005f06af0017c08bc005f02890017c001c005f08ff0017c202c005f03ad0017c1514005f05390017c14b4005f03250017c221c005f03370017c0ccc005f02d90017c0a9c005f032f0017c0c84005f061f0017c1494005f055d0017c22bc005f086b0017c14c4005f053d0017c1444005f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x35801d800d608ea00358234800d6001e00358405800d6075a003582a2800d60a7200358296800d608be0035822e800d608b60035822c800d60f9200358035800d611be003583dd800d611de003581d9800d60aba003583d3800d60f5a003582ab800d60b9a00358453800d600460035846e800d6024200358096800d60b3a00358395800d61012) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x358010800d6002200358000800d60c4a00358458800d6000a00358229800d6051a00358228800d6002a00358116800d608e60035800f800d6003600358315800d604f2) (ReplayFast.packedGroup 0 0x358003800d6005e00358322800d60006003582f6800d6003a))))))
def a18 : List (Nat × Nat) := [(13,0x1fe0d506782e813c080), (15,0xff07d03c419e09f), (17,0xce60e606a819c0c8047), (23,0xff06a833c10001e), (26,0xce60ff06a833c10006e), (30,0x2b00d803b01780b404600e)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1b822c8006e08a6001b81b58006e068e001b81cb8006e0566001b81738006e0a3a001b80138006e06b2001b81d48006e0c3e001b82898006e0eca001b83b38006e0c8e001b80838006e0766001b82cd8006e004a001b83e48006e0a22001b829e8006e0a62001b82928006e0056001b84528006e0a3e001b82b18006e097e001b82608006e024e001b80d58006e022e001b82438006e0346001b80d08006e0826001b820581fc2002b000f000ac0004002b0011000ac0834002b045d000ac114c002b08a1000ac1abc002b0291000ac000c002b029d000ac19ac002b060b000ac181c002b08b1000ac08bc002b03a9000ac0eac002b021b000ac089c1129000f80008003e0022000f81068003e08ba000f82298003e1142000f83578003e0522000f80018003e000e000f800e8003e000a000f82328003e08a2000f82308003e0c4a000f84588003e045e000f81468003e0512000f800780056002a001b81168006e08d2001b81458006e08e6001b800f8006e00360021834e800860d6200218305800860c0e002181d380086056a002182e68008605d2002181b6800860692002180228008612aa0021811f800860f4e002184358008602a60021800c8008606b6002181498008607660021802f8008610ba057c800dc007400370003000dc004400370001000dc1894003708b1000dc001400370453000dc0a3400370451000dc00540037022d000dc11cc0037001f000dc00ec0037028b000dc003c0037029b000dc1abc00370007000dc006c004302790010c18ac0043002f0010c17b40043003f0010c00d4004301530010c163c004300450010c0104004306c70010c03fc004300210024c12140093061f0024c04840093019f0024c0cf4009303650024c0da4009305d50024c064c0093058700c34010608be0041822e8010608b60041822c8010608a6004183fe80106062e0041818d801060a4a004182ae801060a62004182cb801060a7a004181d9801060a22004182cd81f22004300150010c0004004300110010c1894004308b10010c0014004304530010c0a34004304510010c08b40043028b0010c001c0043001d0010c00d4004301530010c01140043058f0010c00bc004306450010c000c004305ed0010c0084008304730020c007c0083001b0020c09e40083003b0020c0a6c008308ff0020c1b1c008300ff0020c1214008301210020c049c0083019f0020c1754008304bb0020c005c008301930020c1f640083058700c3400d6000200358008800d60d5e00358312800d6001e00358458800d6000a00358229800d6051a00358228800d6002a00358116800d608e60035800f800d6003600358315800d6007e00358003800d6005e00358322800d6003a00358010800d611fe0035822f800d6006a00418288801060a7a00418298801060a4a0041828a801060c3e004183fe801060d96004180208012609760049804e80302008300490020c000c0083045f0020c00d4008305110020c14f4008305310020c1494008300010020c0044008306af0020c18940083000f0020c22c4008300050020c114c0083028d0020c1144008300150020c08b4008304730020c007c0083001b0020c18ac0083003f0020c1ff40083028b0020c0104009700450025c03fc0097002f0025c17b4009705150025c001c0097061f0025c010c0097001d0025c00840097003b0025c0a040097044f0025c1164009708a50025c147c009707570025c1d4c009707cf0025c0364009707b30025c162c009703ff04104012600060049822f80126006a00498288801260a7a00498298801260a4a0049800080126002200498357801260c4a00498007801261162004980028012608a6004981468012608a20049800a80126045a0049823980126003e0049800d801260c560049801f801260ffa00498145801260082004980228012601fe00498017801260bda0049828a80126000e0049830f8012600860049836580126003a00498010801260842004983ec801260332004980ce802c2008f028b0023c11a4008f07c10023c114c008f05a10023c24f4008f03e30289401160f8200458229801160b9a004581cc801160b4205128021c0014008702b50021c03fc00f50041800380106000a0041801a801060a220041829e801060a620041828a801060c3e0041829280106000200418008801060d5e0041831280106001e004184588010608a6004181468010608a20041800a80106045a0041823980106003e0041800d801060c560041801f80106000600418017801060bda0041821280106114a004182b58010600820043815a8010e01fe007a8020c0014008300350020c14440083053d0020c14c4008305150020c001c008300010020c0044008302910020c1494008304250020c2294008306af0020c18940083000f0020c22c4008304530020c0a34008304510020c00540083022d0020c11cc0083001f0020c006c0083062b0020c00fc0083056b0020c20b40083051f0020c187c0083002f0020c1914008300030020c17b40083001d0020c00840083045d0020c2284008308ed0020c0a4c0083003b0020c11a40083020d0020c08bc008302890020c117c008307570020c0104008704850021c03fc008705cd0021c0ba4008707a70021c158c008703b30021c120c008708050021c21740087006502be40106000a0041801a801060a220041829e801060a620041828a80106000e0041800080106002200418148801060a4a0041821280106114a00418357801060c4a004180078010611620041822980106051a0041822880106002a004181168010608e60041800f8010600360041831580106007e004182b580106105a0041828f80106083a0041830f80106005e004183228010608ba004184508010611da004181498010608d20041810680106045e004181448010600060041800e8010605020041822f80106019e004183e78010601b200418037801060b06004182b18010600ca004182be82012007f063d001fc18fc0bed) (ReplayFast.packedGroup 3 0x2f8231800be0256002f80d6800be0c46002f80d1800be04f6002f814b80932004300030010c0074004301070010c001c004301550010c191c004300110010c00040043020d0010c1174004304530010c2284004302910010c1abc0043022f0010c22c4004302270010c22540043021b0010c08740043001b0010c0a64004300150010c003c004304650010c116c004304630010c11640043059b0010c1f24004305110010c14f4004305310010c1494004305290010c00ac004306110010c00c40043012b0010c06b4004306230010c068c0043027b0010c0a5c0499001b800a8006e001e001b80018006e050a001b80038006e003a001b80028006e11fe001b83e08006e08be001b822e8006e08b6))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1001ac0044006b020d001ac1abc006b045f001ac22ac006b025d001ac1174006b05f1001ac19cc006b067d001ac09ec006b0693001ac1a24006b01c1001ac1b8c006b0623001ac227c006b0257001ac02d4006b01f9001ac1f6c0705002f8001800be003a002f8083800be000e002f80aa800be0c8e002f814c800be002a002f8007800be08ca) (ReplayFast.packedGroup 1 0x1ac1844006b0003001ac0074006b0107001ac001c006b0155001ac191c006b0015001ac003c006b))))
def a19 : List (Nat × Nat) := [(7,0x3fc1aa0cf), (10,0x35419e081), (13,0xf806a833c150078), (16,0x37704001fa0d506781fc060022), (23,0x16108003f41aa0cf03f80e0060020), (26,0x1fa0f606a833c17a0a805301fc0f206801800b4052020), (31,0x40017c0bb05c02c013a091), (32,0xd504e01a80cc01c), (33,0xfc06a81b00c2030016808003a005), (34,0xfc06a81f00d4066), (35,0x3a003ac1aa066)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x4981a98012606ae0049816d801260a5200498154801260a5e004982ae801260a6200498452801260ab60049829e801260a3e00498288801260ac60049846f8012611e60049825f80126022a0049809381b5a00770003001dc007400770107001dc001c00770155001dc191c00770015001dc003c00770011001dc117c00770001001dc22ac00770005001dc23fc0077080b001dc0eb40077045d001dc114c00770269001dc1a8c007706a9001dc00ac00770727001dc14940077025b001dc14c40077053d001dc1444007707c9001dc01ac007708ef001dc15740077055b001dc01c40077007f001dc0274007701a9001dc1b5c007701a3001dc00cc00770185029f400d6002200358000800d6041a0035822e800d608a600358450800d6052200358357800d6045e00358458800d6044e0035844a800d604360035810e800d6003600358308800d600060035800e800d6020e00358003800d602aa00358323800d6000a00358280800d608d600358237800d6050e0035814c800d605120035800a800d6001e0035847f800d608ce00358232800d608b600358231800d6006a003b8126800ee052e003b8447800ee1002003b8373800ee034e003b80d5800ee0ca6003b8365800ee0076004984258012603e2004980198012603fa0049836b801260f020040801dc000c00770007001dc00040077080b001dc0eb400770545001dc14cc00770311001dc0abc00770525001dc18f4007707d1001dc00cc0161) (ReplayFast.packedGroup 2 0x3580aa800d60c8e00358008800d6000200358106800d608ba00358229800d6114200358148800d60d5e00358117800d6116200358113800d6112a0035810d800d6043a0035800d800d6051a0035800a800d6050a0035847f800d61016003581d6800d60a8a0035829c800d608be0035801d800d6006a))
def a20 : List (Nat × Nat) := [(26,0x70308003f41aa0cf03f81840bc04f01800bc05a022)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1226 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1226 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1226 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1226 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1226 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1226 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1226 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1226 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1226 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1226 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1226 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1226 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1226 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1226 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1226 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1226 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1226 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1226 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1226 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1226 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1226 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1226 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1226 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1226 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1226 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1226 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1226 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1226 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1226 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1226 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<1226 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<1226 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<1226 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<1226 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<1226 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<1226 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<1226 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<1226 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<1226 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<1226 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<1226 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<1226 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<1226 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<1226 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<1226 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<1226 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<1226 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<1226 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<1226 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<1226 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<1226 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<1226 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<1226 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<1226 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<1226 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<1226 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<1226 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<1226 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<1226 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<1226 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<1226 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 64, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<1226 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg62 : ∀ i : Fin 64, outRef (3968+i.val)%2≠0 → outRef (3968+i.val)/2<1226 ∧ newAt (outRef (3968+i.val)/2)=(3968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg63 : ∀ i : Fin 64, outRef (4032+i.val)%2≠0 → outRef (4032+i.val)/2<1226 ∧ newAt (outRef (4032+i.val)/2)=(4032+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg64 : ∀ i : Fin 64, outRef (4096+i.val)%2≠0 → outRef (4096+i.val)/2<1226 ∧ newAt (outRef (4096+i.val)/2)=(4096+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg65 : ∀ i : Fin 64, outRef (4160+i.val)%2≠0 → outRef (4160+i.val)/2<1226 ∧ newAt (outRef (4160+i.val)/2)=(4160+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg66 : ∀ i : Fin 64, outRef (4224+i.val)%2≠0 → outRef (4224+i.val)/2<1226 ∧ newAt (outRef (4224+i.val)/2)=(4224+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg67 : ∀ i : Fin 64, outRef (4288+i.val)%2≠0 → outRef (4288+i.val)/2<1226 ∧ newAt (outRef (4288+i.val)/2)=(4288+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg68 : ∀ i : Fin 64, outRef (4352+i.val)%2≠0 → outRef (4352+i.val)/2<1226 ∧ newAt (outRef (4352+i.val)/2)=(4352+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg69 : ∀ i : Fin 64, outRef (4416+i.val)%2≠0 → outRef (4416+i.val)/2<1226 ∧ newAt (outRef (4416+i.val)/2)=(4416+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg70 : ∀ i : Fin 64, outRef (4480+i.val)%2≠0 → outRef (4480+i.val)/2<1226 ∧ newAt (outRef (4480+i.val)/2)=(4480+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg71 : ∀ i : Fin 64, outRef (4544+i.val)%2≠0 → outRef (4544+i.val)/2<1226 ∧ newAt (outRef (4544+i.val)/2)=(4544+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg72 : ∀ i : Fin 64, outRef (4608+i.val)%2≠0 → outRef (4608+i.val)/2<1226 ∧ newAt (outRef (4608+i.val)/2)=(4608+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg73 : ∀ i : Fin 56, outRef (4672+i.val)%2≠0 → outRef (4672+i.val)/2<1226 ∧ newAt (outRef (4672+i.val)/2)=(4672+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<4728) : outRef i%2≠0 → outRef i/2<1226 ∧ newAt (outRef i/2)=i := by
  by_cases he0_37 : i<2368
  · by_cases he0_18 : i<1152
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
      · by_cases he9_13 : i<832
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
            · have h := routePg12 ⟨i-768,by omega⟩
              rw [show 768+(i-768)=i by omega] at h
              exact h
        · by_cases he13_15 : i<960
          · by_cases he13_14 : i<896
            · have h := routePg13 ⟨i-832,by omega⟩
              rw [show 832+(i-832)=i by omega] at h
              exact h
            · have h := routePg14 ⟨i-896,by omega⟩
              rw [show 896+(i-896)=i by omega] at h
              exact h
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
    · by_cases he18_27 : i<1728
      · by_cases he18_22 : i<1408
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
            · by_cases he25_26 : i<1664
              · have h := routePg25 ⟨i-1600,by omega⟩
                rw [show 1600+(i-1600)=i by omega] at h
                exact h
              · have h := routePg26 ⟨i-1664,by omega⟩
                rw [show 1664+(i-1664)=i by omega] at h
                exact h
      · by_cases he27_32 : i<2048
        · by_cases he27_29 : i<1856
          · by_cases he27_28 : i<1792
            · have h := routePg27 ⟨i-1728,by omega⟩
              rw [show 1728+(i-1728)=i by omega] at h
              exact h
            · have h := routePg28 ⟨i-1792,by omega⟩
              rw [show 1792+(i-1792)=i by omega] at h
              exact h
          · by_cases he29_30 : i<1920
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
            · by_cases he35_36 : i<2304
              · have h := routePg35 ⟨i-2240,by omega⟩
                rw [show 2240+(i-2240)=i by omega] at h
                exact h
              · have h := routePg36 ⟨i-2304,by omega⟩
                rw [show 2304+(i-2304)=i by omega] at h
                exact h
  · by_cases he37_55 : i<3520
    · by_cases he37_46 : i<2944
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
            · by_cases he44_45 : i<2880
              · have h := routePg44 ⟨i-2816,by omega⟩
                rw [show 2816+(i-2816)=i by omega] at h
                exact h
              · have h := routePg45 ⟨i-2880,by omega⟩
                rw [show 2880+(i-2880)=i by omega] at h
                exact h
      · by_cases he46_50 : i<3200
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
            · have h := routePg49 ⟨i-3136,by omega⟩
              rw [show 3136+(i-3136)=i by omega] at h
              exact h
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
            · by_cases he53_54 : i<3456
              · have h := routePg53 ⟨i-3392,by omega⟩
                rw [show 3392+(i-3392)=i by omega] at h
                exact h
              · have h := routePg54 ⟨i-3456,by omega⟩
                rw [show 3456+(i-3456)=i by omega] at h
                exact h
    · by_cases he55_64 : i<4096
      · by_cases he55_59 : i<3776
        · by_cases he55_57 : i<3648
          · by_cases he55_56 : i<3584
            · have h := routePg55 ⟨i-3520,by omega⟩
              rw [show 3520+(i-3520)=i by omega] at h
              exact h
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
      · by_cases he64_69 : i<4416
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

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<4728 → wantedMask (newAt (0+i.val))=get4 s21 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<4728 → wantedMask (newAt (64+i.val))=get4 s21 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<4728 → wantedMask (newAt (128+i.val))=get4 s21 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<4728 → wantedMask (newAt (192+i.val))=get4 s21 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<4728 → wantedMask (newAt (256+i.val))=get4 s21 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<4728 → wantedMask (newAt (320+i.val))=get4 s21 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<4728 → wantedMask (newAt (384+i.val))=get4 s21 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<4728 → wantedMask (newAt (448+i.val))=get4 s21 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<4728 → wantedMask (newAt (512+i.val))=get4 s21 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<4728 → wantedMask (newAt (576+i.val))=get4 s21 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<4728 → wantedMask (newAt (640+i.val))=get4 s21 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<4728 → wantedMask (newAt (704+i.val))=get4 s21 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<4728 → wantedMask (newAt (768+i.val))=get4 s21 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<4728 → wantedMask (newAt (832+i.val))=get4 s21 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<4728 → wantedMask (newAt (896+i.val))=get4 s21 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<4728 → wantedMask (newAt (960+i.val))=get4 s21 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<4728 → wantedMask (newAt (1024+i.val))=get4 s21 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<4728 → wantedMask (newAt (1088+i.val))=get4 s21 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<4728 → wantedMask (newAt (1152+i.val))=get4 s21 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 10, newAt (1216+i.val)<4728 → wantedMask (newAt (1216+i.val))=get4 s21 (1216+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1226) : newAt i<4728 → wantedMask (newAt i)=get4 s21 i := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
