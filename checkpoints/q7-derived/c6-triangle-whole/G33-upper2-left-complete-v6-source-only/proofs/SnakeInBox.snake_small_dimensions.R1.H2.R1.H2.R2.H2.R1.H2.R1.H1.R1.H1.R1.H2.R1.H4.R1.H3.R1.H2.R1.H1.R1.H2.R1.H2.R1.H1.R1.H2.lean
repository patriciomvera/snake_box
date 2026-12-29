import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
  let v : Nat := (if page < 15 then (if page < 7 then (if page < 3 then (if page < 1 then 0x9a0262340c1f907e845207f41fb063818f13d41cd07304f407284f20724d0205801611144163058817e03fc10011e412e04b447404a845b052c1e4056014f07181c40b4c2d20b44120070c1c1008002108bc22908a022706bc1ad06b0002000c17805dc176045c11504501120444110 else (if page < 2 then 0x3460d0a13906e513a44e8139446911b446b11a84531a204541154456117845f11743cb0f307c23504d2a341c29f1a4c2aa3480d0608346860838214083c21208c8230064c1941bc01d71bb4d1434141661a1016705a81680408103041013d04f013b01a468e344cd040980261119c276 else 0x184861c185861425748df16305dd23e85e817648fc17a85da23f896923ec51a15608d3155455412944d4136c4d322a84d913484d822a033e0edc3bb0ee88f60ed08cc232cd2f34302c40b848b52210146050887605048733580d5c355cd4e3514d3d34b8d243464d0b3534d4434f0d2d)) else (if page < 5 then (if page < 4 then 0x2128977210084225ac83f210c96d27c4d682560810203880d2030817257c7e32010807255080825587c61f70d7435bcd673588d51351cd3f34c4d26346cd0e24787b01ea47ae1eac7aa1d0478b1e1c7931c087291cc87311cc08d722746b61b748af22b4d663540d4634c0d253434918 else 0x2ad0ab32fc8bed16cc5b92e0852b14b852d2becb9f2be04b612dc4b912e0b712b30aad2aacb7e2aa8b730d883690d942ce0b34af12c88ae62b94ae3066cacf2a7c10735f0d7b35e8d7735c0d6a3594d5f3550d4a3500d34349cd1d3444868219c8632188d7635a4971213c84c212c849) else (if page < 6 then 0x27689b426a89ae26b09ab25f8bcf32dccb82f34cba2ee4bbe2ee0caa258cb9b2e5cc93252c91f2d0c8ec245091324548c52c3cc98325c89e223c89220c483720d08332e947f21fd0b861f347d31f407cf1d947661dbc76a1d9cbf51c7471a1c64bef2fb8c0d2c0c6c41b246c51b1cab6 else 0x25e096f258495724948da22c086e215c844206c8091f747c51e587331bd86de1a9c69118a05ec15684fd137048311843c70b9c237077c189051ca7f29f8a6f29b8a6d29b0a5f2978a5d335ca54294ca512940a452918a262884a2328889fd27f0c3330c4cbf307ccaf27a8c043024c96))) else (if page < 11 then (if page < 9 then (if page < 8 then 0x12ac4a8128c4a0127849b1260495125848e1220449110844310f442a10744140fe83ed0f8835e0d7435b0d583510d383470cf43370cc032b0c9031e0c3830c0c102fe03dc0f403c40eb036c0ca02e80b531fc8722a3ca8a29d8a602970a472910a3d28cca0027e49f227a49e426f4984 else 0x1ce47161c547141c4470f1c347081c046fe1bf06fb1b0c6c21b046be1af46bb1ad46b11ab467e19f467c19d466a199865c196065119205ab16a85a3167c59b164858a162058315fc57915d457115b052914a05261490522148051c145c5161454514144050e143050312d44b412cc4ad) else (if page < 10 then 0x19786491908641107c3e30f783dd07441b306c41ae0500131048c118044c0c4023408a10040a0022c089365cd932988a4c2924a0e2830a0a27489d1273099a2660995264498b24f093b20bc82e20b482b20a4825207c7f01fbc7ee1f807cb1f287c91d687591d5c7531d3c74c1d1873d else 0x2bfcafd2b9cae42ae0ab12abcaa12a78aa41f10a3a28e0a371bd08bf223069027249c719e0677277c67613ec4fa25a0966120847f2224481221c480254093324c443825b0436255495124e493224c023608d48d508cc8b722d8198061c18421e4877041493803788d603748ac229c8a2)) else (if page < 13 then (if page < 12 then 0x6801a12d309102df408f31d4c741dc4b7c03c0c6f026cbde2694c4002ec4712bdc2e411e80c0029c75f03680f502740ed1dc069502f06190068888053812500d485b1cd0ce2203c80b3344cc6311ccf733d8cf533bcce73220cd93330cc92c9cb2632acad42b4cc942b44c852a64c8f else 0x211819506402a506f417105c0225088c222089822405c806b0abc2b0082c2a8014437f24003a3092c3aa00c426b00c07a420d403609381f608643840aa4b3333e40322f84bda013c165181804e03a49d41a0404701483330e4411b0a6c24f0adc7a6286479722987ff19749e104e81d3) else (if page < 14 then 0xb3c53114cc4bc12f8a3628b0a2d275c9eb276ca4d2a08a743674d9c251094536588a022848c736407f6363877b36346cc3630d8a3624a8b3620d863614d823600d7f35f8d7d298ca5926d49b623c08c820e47d51c7cd8f007402832c48f3269804c226c005252487116b492706a48c3 else 0x1590203009448f09a4216226857c07c819c01b000901740080f5c3d50018017004400f003800c002c10813b84ed11bc47011b81a20880221087c21d087021e05bc16e05b41a8069c1a506981a3069010b043810c042410d0428921248086f21148501ef08111ef87b11bac61f27e89fe)))) else (if page < 23 then (if page < 19 then (if page < 17 then (if page < 16 then 0x30b8bc726c4b912ec8bc32d78c5030bccfc33f4c603380bc933c85fe1c9c72000047261c904cb1b583a61b606d11b3c6d426e0a5a29d483a26e4a2f0ea03850e9037e0e503ab2f54c5b2f8cc593168c41171ca1c17dc53508082061d701e2078c02a186023e0a8452c24b82e21b188c4 else 0x204cc4b2ed0c4a3108c1a306cbb63070c5e2e38b8f2d40b5a2f90a3026dca2e2f18bc52f94c4331c083b2004a5b17489ba2fa4c4431c4c7e3374cde33c0cdf33c484122f07db1f647d71c945471f604cc1f587da13345cd133c4c213144c91df877f1e045cb1df4bb32ed4b552ebcc4f) else (if page < 18 then 0x7b4a8d0e9cc2309003bf1a0c1e921501ff15141b529f0a8017c42b2024c09e2d845e916d05b614bc76d09d4b933120b941508549152c8562fecb923000c013124c4e2e54cfb2d80b621ecc7b21ee8b642ff8c1914dc53d1884622188c6272ff0c182d8cc2d30b07fc173886c18907b4 else 0x1f4491b08001eb30d0a203308cc131e0b1a30a0cbd1e3c273054c7a714d81541ac84041b280581db076309d0b15182c35f17d81f11dac1f500b4a711da421b090838a31304ba01d03890e1c0491e7472100f872215f41be0a9897c0aac2410e385fd25f45f807805bd049837c08ec247)) else (if page < 21 then (if page < 20 then 0x2efc1e52f0071704748fd0a1097016a49972990a4e0e4c2b50e7ca612994a0b097863120f87280df428c0a2c3680e7824d24385c61410527154453e32d09991c4035516c45b000bc1e613b01ee08fc78229a854a3090c68212002e31b09902180a55285ccdb07502a714ecaf61dcc556 else 0x230ad51dd8c0a1d6c38609584de21602780dc046807f01ba135cac712fc4c60a187f30e605e6138c183254c13704d8135048415905680240a586040afc145186c3c511b012704a410f184011c1c6c5c803f0b702e70a0f016846301c804617ec5fc19ccb53130c89814f03c90cf01f0) else (if page < 22 then 0xaf467214a8b161b4c24819486541d78b0c067815708245cc100c1221728a7a0ff054d009c83c1e1477805fc5be1b906df139860d137c24409e472d1c6038f153016c211c29a0ea460904788a405902931188b2d36442b1318c26c08acac30a0c6030a405d11fe039732ec952081c9a9 else 0x10c3a502185ed20145dc0e08b370e04bd101201240ab429d194cb310a7023a090c0390ad82c515105461e643ee02dc790094c6022028c7a1724b3b18445b7018463f2a546e81bb06ea1a5ca971a646981ba46e71e0005c0f3caec085c3630eb48b8155c836011451907bccf808f444d))) else (if page < 27 then (if page < 25 then (if page < 24 then 0x18bc43e14c84bd1de87d419006cb1c786a924bc7df1cd47f520e056324a458903e4ca22e3095b25689592eb897325c895c0a442c129f48320a3811f0ef81bf14e8a1521e00cb073cc5d1b484d1175c7b70b18a66181ca69094062516fc20409481e12c382772ee8aa708543640ebc138 else 0x2e02ac17143782a0ca4f2a04a721c8c22a2cfc5f201d42b3135803c018c5db01902652bcc6db178c4e71d80191099c08e08e4b340a8020816b85682bd4c790d9c4c407003db2d7ca0900e8392097c39906d8396180443715f87de27540540154ab21dc855f27083880e2c3c81570629) else (if page < 26 then 0x2cb04021000c2726cca8e2dc860a3284bec3160bd9185c24901786921cb846624b026f05a40441a2401e01043fb1d8486d2eb4a571f385ac173c24c01d840b102848400605b203e019f21840f615208200528a8403305af16d40b620c0b5c2a94500067499c0d84a11268836a16ec5c2 else 0x26b49a416047621dd4b4627143dc26f82eb0bb09a116f076e2f38b4a30f4bdd32d4ca030c8cb3317cbdc2dacb902f6cc17269c45913c49e727a0c451f007c11168ce11a2868b2a4c47311c8a42290ccf327dcc8e13bc4f02a489f527d09f627949e60decbca284ca122850ac61320b56)) else (if page < 29 then (if page < 28 then 0xaecb451dd0c060db836c0db496228ac8c633280770d80b2a24fc5341a08d9a31d8b1d019c2c00b0cb592d08bbb2d003111ddcb440ba00710100bcb1e7c632268cb650dc489c2508adb2ca4b660dac3722d247a001e42012ff477c31ccbac16e05c00dcc36f0d0ca1f286ca1e28609c4 else 0x26a060029cc530184c379008c5de0ec47fb0ad04eb13846802c6c05021ac3050ae8b3c012c79c0b244c100dcbe632c8a862e344d00f402d02a2091112eca5809c8a8909b427128202ea112cc0b3190cb60dd86a832400a20c1c0e61664bb1267899d2d609b01b38b522d3cb8b23b8c77) else (if page < 30 then 0x11303662958926267ca7b2c0468705ac18532a4a1a29dc2852a1489f2da037700e098f0c40c160cb858016e818b217ca2a17e4cac09548060860add0a541e70ee425928a425b274c25c1fc40fd0f000fe0ec07a11e883b503ecac422642de0b982d40b5826e05cc0f330a815529c0a32 else 0x36782462c0824510d023831b4c61243c41e305442b30e0a0127582e9095cc1d06342cc33e8c3c289ca162bac3c101349a00f08a870658cb030ac626027c14c)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 15 then (if page < 7 then (if page < 3 then (if page < 1 then 0x33a424813481df0780438078c1e105dc178000033201005550888ad6088419c051c14810dc14a052415303a432b089c3e2011c4e721a07f104c81c804fc13606fc5a219e04ed0d7837f0adcb1805c017126601730a9c3712b3816e0e280e2038c22608c09b806dc9d8120c7c101189aa else (if page < 2 then 0x35d843012e069e12f44bb12e444c114044e1134439193443a10ec43c2db08762e80d760ee0d762684d760068287195c29208bc01707c464b07c81f807cc1f6231c46605f017d35d8231089407635d814d192414e054414f03a80eb03b012735d8acc1944ad9111c2380918247112825b else 0x175c5e1176c5d9161c8611544d7635d8d7609bc88535d811013bcd7622004eb35d8d7635d825e12104f635d822e174c6b11e8cb64145c32d08e81d40e3850008b42aa0a08d7608f02ae35d850535d8d7635d8d7635d802c16f05bb16e85b916e05b716d85b516d05b335d8d7635d8d76)) else (if page < 5 then (if page < 4 then 0x1f38b2a35d8d7606a057f35d825c15045bf235079a1e607971e58d7635d877335d8d7615dcd762b2075e35d86ca0bfc5be35d85c6259cd7630c43910e40d76228474c1d1474a1d1c7461bbc276008829e1ad43a535d8d760b6cb76208467635d820620785bd35d83a435d87c235d889b else 0x35d8d7635d8d762a44a992244a6f29cca711bccd7635d89fe0e1cae927fc7ba1b30d7635d8d7613ecd7627d4a6827e0a1d26d8a5e013401d35d8d76289cd7635d89c535d802b35d8d7635d85c135d8d7635d85f435d8d7635d8d7635d87ed1fb07e81f9cd7617008e41f4c7d01f3c7cd) else (if page < 6 then 0x2e94cab2e10b8b2e20b852d70d763164c4235d8d7635d8d7635d8d762cccb2535d8d762c0cabd2ac8d7635d8d7635d8a7935d8c7931e0a0635d8d762cb4bc22cc4b3035d8aff2e906b92bb4b9a2bc0aef2a90aa52ab4b9c2a98d762e64a7729d8d7635d8d7635d8a012e60a022814d76 else 0x35d84c235d84521f14d7635d8d7635d8d7635d8d7619385a135d8d7635d8d7635d8d7635d8d7635d8d7635d8d762bc4d7635d8d7635d8d7635d8c613180c553150c523144c3d30f0c3a2f90c3530d0c3330c8c243094cae3038c113040beb2fa8d7635d8d7635d8d762f14d7635d8d76))) else (if page < 11 then (if page < 9 then (if page < 8 then 0x35d83a335d8d7635d8d7635d849135d8d7635d8d7610b4d76039cd7635d8d7635d8d7635d8d7635d8d760d14d7635d8d7635d8d7635d8d7635d8d7635d8d7635d8d7603780db03640cc05c8d76029c24231a07f835d8d760e0cafe1e509c43070d7635d876b35d87ab35d80f035d8d76 else 0x35d8d7635d8d761b14d7635d8d7635d8d7635d8d7635d8d7635d8d7635d8d7635d8d7635d8d7635d8d7635d8d7635d8d761bf0d7635d828e35d8d7635d8d760e10af635d8d76221cd7635d8d76158cd7635d8d7635d8d762fdcd7635d8d7635d8d7635d871635d8d7635d8d761750d76) else (if page < 10 then 0x35d8d7635d8d7635d8d7635d8d7635d8d7635d8d7635d8d7635d8d7635d8d7635d80ee35d843235a4a8a35d882335d8d7635d8c1d35d895735d8d7635d8d7635d8d7635d8d7635d8d7635d8d7635d8d7635d8d7635d8d7635d8d76305cd7635d851e35d8d7635d8d7635d8d7635d8d76 else 0x35d8d7635d8d7635d8d7635d8d7635d8d762c9c79904303620190d7635d84d135d83a835d8d763344d7635d8d7635d8d7635d8d7635d803035d8d7635d84b31f5cd7605ecd762480d7625ecd763068d7635d8d7635d8d7635d8d7635d8d7635d8d7607988bb35d8bfb35d8d7635d8d76)) else (if page < 13 then (if page < 12 then 0x60c1840af82cd35d8d76316cc5a2ac0d763234bd735d8d762df0d762c849b9291cd761168d7635d829b35d8d760230d762ab8d761ef0d7635d8d7604d410b00bc7df1d5cc182dfc79532f8cb235d8d7635d8d7635d8d761fdcd7635d8b1235d8d7635d8d7635d8d7635d8d762becd76 else 0x1f2817e05e4d7606849b326c4a182858a1529eca172820bd5061429835d82932ebc35d35d83a208e438f087c250086c7402cc829916b823b35d836f0a44d7635d80292e28b7e2ec014c1724c7b35d8d7635d81dd0b2cd760af01020a0c22c0a807423018733091478c18882b301084ee) else (if page < 14 then 0x35d8d7635d8d7635d899735d8d7635d8d76318cd7611b0d7635d8d7635d8d7635d82d735d82d635d8cb610d4d7635d8d7635d82d935d8d7635d8d7635d8d7635d8d7635d8d7635d8d7635d8d762110d7621c0d7635d878035d8d7603bc7f5242cd7635d8d7623b01332784c220630847 else 0x35d8d762278c0b35d81fa3054a9b0754a2a35d8d7635d8d7635d8bd42f4cd7635d8d7635d8d7635d802024307121304453114491e0810205080c2010800202055c156055418b06281880624186061c0f303d40f403c4ad203c8d7635d8d7635d8d7635d8d7635d8d7635d8d7635d8d76)))) else (if page < 23 then (if page < 19 then (if page < 17 then (if page < 16 then 0x35d8d762d1cd7635d8d7635d8d7635d8d7635d8d7635d8d7635d8c4a35d8d7635d8d7635d8d7635d8d7635d8d7635d8d7635d876c35d8d7635d8d7635d8d7635d8d7635d8d7635d8d7635d8d7635d8d7635d8d7616b44ff2d1850b28e4d7635d802535d821e0a24a7035d8d76280c848 else 0x35d8a2435d8d7635d8d7635d8d7635d8d7635d8d7635d8d7635d8d7635d8d7635d8d7635d8d7635d8d7635d8d7635d8d7635d8d7635d8d7635d8d7635d8d7635d864828888ed35d8d7635d8d7635d8d7635d878f35d803b35d8d7635d8d762d68d7635d803735d8d7635d8c4e35d8d76) else (if page < 18 then 0x220cd7635d82880864b8130281cd3014592143c19830b4cca169cbf40bec08b35d857a29b0c442bb0aab35d8d7635d8d7635d8d7635d8d7635d8d7635d8d7635d8d7635d8d7635d8a4035d8d7635d8d7635d8d7635d8d7635d8d7635d8d7635d8d7635d8d7635d8d760678d7635d8d76 else 0x35d806307941cf35d8c0d32b4cac3178d762fa4ca71cac25835d87430a4013b287c3e92e88d762aa8aa10964b4317449d116b01dc1c3cd760764cc928e81ff04e836b2cacaa7019836a0d9cd761ce46d435d86d635d836435d8b8c35d8a2035d85132a345b207105232ba8d760870d76)) else (if page < 21 then (if page < 20 then 0x2b6c1c935d8d760438a9235d88e32ed09032d409860de42ad0e2c9922d5cbd80910d761f0cd760d7027409cc9fc0df822b225457b15f495935d850735d890615c43ae2910bba00a01ca1cf01d2324471e31244c02f94b2c1f301db2d2495d1f949892fd8d7635d8d761464d7629aca43 else 0xe4d761064d7627a8d7635d8d761f6c25f2a3c44b0788a7f35d8d76125449b1110b0035d8d7635d816835d811e0474d7635d814115cc01f09f85c80aa4d7635d8b56050810d113c0f635d806829e057e35d8d7635d8d76013cd76040c03f16c05b118ecd7635d8d761410d7635d807b) else (if page < 22 then 0x10cd7627c4a6d1a4c229185c6192b40a5f0d3cd7607b45820fa0d761438a5435d8d760a94d761c84d760590b2835d8d7612f0d7628dc5802cb86db29d49c114581541f2c22007ecd760aac58d052c27b0410d7635d829a2f3025535d8d7609ac22809e05c51e0c37535d8d7626ecb83 else 0x35d8d7635d8d762fd4d76072cb150d80d7611a0d7604f02851860afd0a109fd06642240a7c2af00cc5101cd4d7631f072c08d05c40d8435107e4b6217585ca0154d7635d8a232f18a2526fcd762708d762c50b0408cc05135d8bbe1c709f635d829635d8ac235d8d7635d8d7635d8d76))) else (if page < 27 then (if page < 25 then (if page < 24 then 0x27ecc43010402a35d8d7635d8d7635d8d7635d8d7635d8d7635d8d7635d8d7631749d235d8ac50d40aac35d8adf2bb8b34188c2a6317ccba01f4bb102409a514605c335d80b506c4c3b1a2c4a90d68d760e9cbde0ac0c4809e45ea2ca41e906881c535d825d35d89d6257c2ba35d811f else 0x35d829535d835735d8d7635d8d761b78d7635d803d2258d7612b078735d8abe16a00582b8c69416644ba1c2c17a2b1829d35d8a972da43b1278824b28bca5035d849c068cd762b54ad109803782124b8d161437409380a335d8d7635d8d7625609e31c4052c016c3690da0d762d34d76) else (if page < 26 then 0xd4c2570d50d7625787c635d8d7635d8d763170b7d09582512acc4111b704492da890735d8688094cd7635d83e11c30d7635d8ade0b209b71e40d7635d8c710fc0158004ca8935d8a461f98d7614549a604c465602d8d762a68d762fb4b260af455f28d85dc0fbc9d72ddca6a0d48576 else 0x1ce073b09b47e335d8d7635d8d7635d8d7635d82402a784b52ac4d7635d85ec35d8bee00c4d762434d7635d8aa00eacd761930711090425212fc7f02a882172f1032c243cb7935d81e715d0c072d7ca410d38d760548d7635d8d760ea4b820b0466935d89081e9cca22e4cd7635d8b8e)) else (if page < 29 then (if page < 28 then 0x35d8d7635d8d7635d8d7635d87e435d8d7635d8d7635d8d7635d8d7635d8d7635d8d7635d8d7635d8d7635d8d7635d8d7635d8d7635d8d7635d8d7635d8d7635d8d7635d8d7635d87dc35d8d7635d8d7635d8d7635d8d7635d8d7635d8d7635d8d7635d8d7635d8d76118cd7635d8d76 else 0x35d8d7635d8d7635d8d76314cd7635d8d7635d8d7635d8d7635d8d7635d8d7635d8d7635d8d7635d8d7635d8d7635d8d7635d8d7635d8d7635d8d7635d8d7635d8d7635d8d7635d8d7635d8d7635d8d7635d8d7635d8d7635d8d7635d8d7635d8d7635d8d7635d8d7635d8d7635d8d76) else (if page < 30 then 0x35d8d7635d8d7635d8d7635d8d7635d8d7635d8d7635d8d7635d8d7635d8d7635d8d7635d8d7635d8d7635d8d7635d8d7635d8d7635d8d7635d8d7635d8d7635d8d7635d8d7635d8d7635d8d7635d8d7635d8d7635d8d7635d8d7635d8d7635d8d7635d8d7635d8d7635d8d7635d8d76 else 0xd7635d8d7635d8d7635d8d7635d8d7635d8d7635d8d7635d8d7635d8d7635d8d7635d8d7635d8d7635d8d7635d8d7635d8d7635d8d7635d8d7635d8d7635d8d76)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 15 then (if page < 7 then (if page < 3 then (if page < 1 then (0x23c09e02f00f804001f00b003a3c09e02f00f803e01a00b003a3a1118e027007802000e806802800c8e02700b802000e806802800c8e02700b803c01000740340148e02700b803c010007403400c8e02700b803c010007402800c8d02680b401e00e006c02400a8d02680b403a00e006c02400ab603b00f806ed807c03600bec03e01b005db01d8074037d807403600bec03e01d00dfc03a01b005c642231804c00e004001900b00500111804c016004001900b00500111804c016007002000c80580291804c016007002000c80580111804c016007002000c805001164072019004c5812c05601b006002e01200345812c05601b007802e0120035701b807c02f5c03e017003ee01f00b801f700f806402ff00c805c00fa807403201588024006002000880380180088802400a0030010004401c00c8802400a0030010004401c0088802400a003001000440180089e02f007802ef00f803c0173c05e011007cf00f804401f7807c02200f9e011007801e7804401e00bf804401e00b86023009801c008003401400486023009802c00e00340140049a02d00e8036680b402200d9a01d0088036d00e804401b6807401a00b9a011006802ed00880340170804401200500100048018009080440120050018004801800924052011004c900c80440134806402200992029004801e48064012007a4032009003c9008802400f48044012007c8044012007,0x104a0fe60f820f6c0f080ea40e400ddc0d780d140cb00c820c540c270bf90bcc0b9f0b730b5d0af90a950a3109cd0969093b08d708730845081707ea07bd079107640700069c063805d405a60579054b051d04f004c204940468040403a003720344031602e902bc028e026101fd0199016b013d011000e200b400870059002c0000) else (if page < 2 then (0x4ec2333b088ce817403e01e00ec06402a00d4e817407a01f00f00760320154e817407a01f00f007603200d4e817407a01f00f007602a00d4e817407a01f00ec06402a00d4d816c03e01c00dc06402600b4d816c07601f00e006e03200b4d816c07601f00e006e02600b4d816c07601f00dc06402600b4d016803c01c00d406402400a4d016807401e00e006a0320124d016807401c00d406402400a4d016807401e00d406402400a4d016807401e00e006a02400a720350128057a80d4066015d406602500acc816407201b00d00660220094c816407201d00d80660220097603701a80ce5e12d97847e5e1119702b807c03001780a804c00e9702b80dc03e01800bc0540269702b80dc03e01800bc05400e9684765a1119602b007803001680a804800c9602b00d803c01800b40540249602b00d803001680a804800c9602b00d803c01800b405400c9602b00d803c01680a804800c9602b00d803c01800b404800cda03d0168037d01680ac01b2a05501a805c02c01580880152a05501a807402c0158088015ac07602f015eb01680ac017d80bc05a02b948466521119402a007003001480980480089402a00d003801800a404c0249402a00d003001480980480089402a00d003801800a404c0089402a00d003801800a40480089302980cc02e014009c0440069302980cc036014009c0440069302980cc036017009c044006dc05e027003ee029013801ef014809c00f2405201900680280128088009a80b40520258f84663e1118f027807c02000f806802c00e8f02780bc02000f806802c00e8f02780bc03e010007c0340168f02780bc03e010007c03400e,0x12df12c912b3124f11eb1187112310bf105b0ff70f930f2f0ecb0e670e030d9f0d3b0d0e0ce00cb30c4f0beb0bbe0ba80b920b7c0b180ab40a500a3a0a2409c0095c08f80894083007cc079e0771070d06a9067b064d0620060a05f40590052c04c804640400039c033802d402a7027a024d01e901bc01a60190012c00c800640000) else (0x16007001840bc05c02c01400416007002000c205e02e01600416007002000c205e02c01400416007002000c205c02c0140041840be05d02cd781bc07e030017c0b40560275781bc06002f81680ac04e00f7f02f813c03ffc0be057027ff02f816c03f7c0b604f00fff02f816c09ffc0c205f00fe102f813c03ffc0c205f027ff030817c0b7840be05b027d701b807c02e81680a804c00e7d030817403bf40c205d026fd02e816c03b840ba05b00ed601b007802c81580a804800c7902c8124033e40c205900ce102c8124033e40c2059024f902c815c033640ae04900ce102c815c033840b2057024d401a00700288138098048008610288134023c40a204f008e1028813c023c40c2051027d10278124023c40a204f026e1028813c09b4f08fd3c2234e03701780a004f025011801d9e04f023803f5813c09a04bcf063813c08f8e067023801f1c092047003e3815c0920479e049023801eb813c092047a084ee82137a084d68212fa084b682129a0847e8211da08466821119d84be7612d9d84a67611f,0xc210bbd0b590af50a910a6309ff099b096d093f091108e308b508870859082b07fd07cf076b073d070f06e106b3064f062105f305c505970569053b050d04df047b044d041f03f103c30395036703390323030d02a9027a024c021d01ee01bf019001620134011e010800f200dc00c600b0009a0084006e00580042002c00160000))) else (if page < 5 then (if page < 4 then (0x2f80fc04001f40e806c02e00f3e81ec0da05dfe07b02d80eff81ec0d603bfe07b035816fe81ec0b603bfe07d03d80eff81f40f605bfe07d03d81aef2141bc03e010007903b01d00d0058bc03e010007903b01d00d0038bc03e010007903b01d00b0038bc03e010007903b01a00b0038bc03e010007903a01a00b0038f207702c80e7c81dc0d2059bb03d80f007703901980ac036fe07702b80dff81dc0ce037fe077033815ff81e40ee037fe07903b815ee80f403c01d40e406402a00d3e81e40ea035b88586e214fb88506e213bb884bee212db884a6e211fb88476e2119b88446e00f004001c40dc06c0340142e00f004001c40dc06c03400c2e00f003881b80d806802800c2e00f004001c40dc06c02800c2e00f004001c40dc06802800c2e00f004001c40d806802800c2dc0ee03801bc0d406602700bbf81bc09e02fde06702780bf881bc0d602fb603b00f806d035019009802ce206d02680b7e81c40da02dfa06d03580b7881b40d602de206d0358136d00e803c01c00d20660320122d00e803c01a40cc06402400a3c81c40d2029f20710348127881a40ce049b08506c212fb084b6c211fb08476c2111b0038010006102f01700b0050,0xdd20d6e0d400d120ce40cb60c880c5a0c2c0bfe0be80b840b200abc0a5809f409c609980934090608d808aa087c084e07ea07bc07a60790077a0764074e07380722070c06f606e006ca06660602059e053a04d60472040e03e003b20384032002f202c402960268023a01d601720144011600e800d200bc00a60090007a00640000) else (0xb7054829c10f5e0a9053821edc15e0a9053da82b41520a5be050027c134096047007b7817c0a004f826811c01ea104f826c12f780a004e826812808c00e6e02f014009d04d0230039b80bc050027412808c00e5d827c13608bbb04f82741373e09d04d822ee014009904b0250110018d8050026412c0940440063601700a004c8258128018d805c028013209404400636413209704acc825c12a089b704f825c10f6e09904b821edc13e09904bcf826412e087b504e826412b600a004882381180880086802c01400910470230021a00b0050024411c0880086702b813c090047822801d9c0ae04f024011e0860076782bc11e08bcd056827411b9a09d046822eb413a08d045e6824411a08bca055026811c08c045802b24152099044d48264112087c6053025811c088043801afe17dbf85e6fe171bf8586fe14fbf8506fe13bbf84defe12fbf84b6fe129bf847efe11dbf8466fe111bf03f810007f03d01d80dc03ebf03f810007f03d01d80bc03ebf03f810007f03d01b80bc03ebf03f810007f03b01b80bc03ebe8586fa141be03f010007d03d01d00d805cbe03f010007d03d01d00d803cbe03f010007d03d01d00b803cbe03f010007d03d01b00b803cbe03f00fa07a03a01b00b803c,0xe640e350e060dd70da80d520cfc0ccd0c770c210bcb0b9c0b6d0b3e0ae80a920a3c09e609b709880959092a08fb08cc089d084707f1079b074506ef06c0069106620633060405ae057f055004fa04e404ce04b804a2048c04760460044a0434041e040803f203dc03c603b0034c02e802840220020a01f40190012c00c800640000)) else (if page < 6 then (0xf607703a01ce0c6053019a000e106f03701b00d00307083781b80d806802800c10007083781b80d80500182000e106f03701a00a00304001c20dc06c0340140060fe070037c1ac0ce04f017bfc1be0cf04fff837c1ae0cfff06f836c19fc20df067827ffc1c20df067fe837419a09dfd070837413bc20dd0668277f41c20dd066fd03781b80db06502680b5f20e106c8267841b20c904cfc83841b20c9f606f03601ae0c604b015bc01c00d10670320120050ee06f034019e0ca063023bb81bc0d0067832811c04eef067831c09fbe0cf063813f7c19e0cb027f603701a00cd06502300999e0cd065822fac19e0cd065ed833c19a0cbe806c03401920c604401233c18e087023e7832418e047be05e02ec1640aa04d00ebe817c0bc05d82c815403afa05f02f01760b204d00ebe817c0bc05d82a813403abd05d82ac1377c0b805b82c814c09601b7b02f81700b7059029806d720b7053825ef01700b50590290128034f405e02e016a0b205200d3d01780b805a82c8128034f405e02e016a0a404a00d2f81600af055029811c02eee05802bc1540a604700bbb817c0b005782a811c02eee05f02c015e0a604700bbb817c0af055029811c02eb105782ac14fd80bc05802b41540a40167602f01600ad0550230059d80bc05802b414808c0167682b41560a5bd05682ac14bda0b105682aebc15a0ab045dc02c01520a60520220051d00b805802a414c0a40147402e01520a60520220051d00b805802a414c0880145b82bc14e087,0x114010ea1093103d0fe60f8f0f380ee20eb30e840e550e260df70dc80d990d6a0d3b0ce50cb60c870c580c020bac0b560b000ad10aa20a730a1d09ee09bf0990093a090b08dc0886083007da0784075506ff06a9067a062405ce0578052204cc0476042003ca0374034502ef02990243021401e501b60187013100db0085002f0000) else (0x1ba05ddb02dec81675c0afa2051cd026e48126fc07f7a03dbb01ddc80e6dc06f6a035b3019d780beb405b5602ba9014d3809e9404b420219f00fce80766c037320199700bca8056440231e00f8d006c5802e240130e0078003fc1f40ee06f02f80fd0007f83d81dc0de05f01fa000fd07d03d01d80bc03e4001fa0fa07a037017807c8003f41f40ec06e02f00f90007e83d01d80dc05e01f3f81f80fb07903a817407afe07e03ec1e40da05d01ebf01f60f2075036817407afd07d83ac1b70007c83d81e80e805c01e2000f907b03d01b00b803c4001f20f607403601700788003e41e80e806c02e00f1f00f707903981ac0b603b7f03dc1e40e606b02d80ed0007883b81d80e806801c3c41dc0ec07403401600708003c41dc0ec06802c00e10007883b81d00d005801c3f81e00ef075039815c06efe07803bc1cc0ce05701bbfc1de0cf057f883bc19e0afff07883bc19fe20ed06682b7f41e20ed066fd03b81d80eb06502a80d5e20e906482a7e41e20e9054fc83c41d20c9,0xbcd0bb80ba30b8e0b790b640b4f0b3a0b250b100afb0ae60ad10abc0aa70a920a7d0a680a530a3e0a290a1409ff09ea09d509c009ab09960981096c09570942092d091808c1086a081307bc0765070e06b80662060c05dd0586052f04d80481042b03d5037e032802d1027a022401ce019f01700141011200e3008d005e002f0000)))) else (if page < 11 then (if page < 9 then (if page < 8 then (0x1e60e004c0180031e609802a8063cc17409801d0063cc16809801a0063cc15c0980170063cc1580980160063cc1500980140063f813007e0118063cc13002300c79827813001e00c79827013001c00c7e03cc0f8013fe03f0194027e6065009f983800c0013f305d00e8027e60ae017004fcc15802c009f9827803c013f304e0070027e609800c004ff81e609003f0043f01e609003e0043e01e609003c0043cc1e00900380043cc1200650087983801200600087982400aa010f305d0240074010f305b024006c010f3057024005c010f30560240058010f30540240050010f3048008c021e609e0480078021e609c0480070021e60980480060021e60900098043f81e607e002fe03cc0f8005f307801c000bc00730300017cc17403a002f982b0058005ce04f013803c005f304e007000bc706371c08d01040ff81fff40fbf607bf903cfb81dfd40ebe6073f1038f781bfb40dbd606be9034f3819f840c3be05f,0xb0d0ad10aa20a660a2a09ee09b20976093a090b08cf089308640835081307e407b507860757072806f906ca068e0652061605da05ab056f0540050404c8048c0450041403e503a9036d0331030202d302a402750246021701e801ac017d01670151013b0126011100fc00e700d200bd00a80093007e00690054003f002a00150000) else (0x3cc16c0ae01b00bbf81e60ac03f00b3f01e60ac03e00b3e01e60ac03c00b3cc1e00ac03800b3cc1580650167983801580600167982b00aa02cf305d02b007402cf305b02b006c02cf305a02b006802cf305702b005c02cfe07982a00fc028fc07982a00f8028f807982a00f0028f307802a00e0028f30540194051e60e00540180051e60ba05400e8051e60b605400d8051e60ae05400b8051fc0f303f008ff01e607c011fc03cc0f0023f30700180047e60ba01d008fcc16c036011f982b805c023e0057018005c023f305600b0047e60a8014008ff81e609e03f007bf01e609e03e007bcc1e009e038007bcc13c06500f79838013c06000f7982780aa01ef305d027807401ef305b027806c01efc05a02780f803400f7982b813c02e00f7982b013c02c00f7982a013c02800f79827804601ee004f018004601efe07982700fc01cfc07982700f801cf807982700f001cf307802700e001cf304e0194039e60e004e0180039e609c02a8073cc17409c01d0073cc16c09c01b0073cc16809c01a0073cc15c09c0170073cc15809c0160073cc15009c0140073cc13802300e79827813801e00e7f03cc13007e00c7e03cc13007c00c7c03cc13007800c7982600ca018,0xe160dda0d9e0d620d260cea0cbb0c7f0c500c140bd80b9c0b600b240ae80aac0a700a410a0509c9098d0951092208f308c4089508660837080807cc079d076e073206f606ba068b064f062005e405a8055f052304e704ab047c0440040403c8038c0350032102e502b6027a023e020201c6018a014e011f00e300a7006b002f0000)) else (if page < 10 then (0x33011d60239c0472808f3009ec0277009d40272c03600b9600d005d600d005ec01a00b8e027003c700b801e3803c00f1c012007b802400f28017400b20058c0273002d80178017811bbf581a77f81f80f303f01f3f81f00f303f01e3f01f00f303e01e3f81e60f003f01c3f01e60f003e01c3e01e60f003c01c3f81e607e032fe03cc0f8065f307801c00cbfc0f307001f80c1f80f307001f00c1f00f307001e00c1e60f007001c00c1e60e00328183f81e607e02afe03cc0f8055fe07982e80fc03afc07982e80f803af807982e80f003af307802e80e003af305d0194075e60e005d0180075e60ba02a80ebf81e60b603f00dbf01e60b603e00dbe01e60b603c00dbcc1740b601d00dbf01e60b403e00d3e01e60b403c00d3cc1c00b403000d3f81e60ae03f00bbf01e60ae03e00bbe01e60ae03c00bbcc1e00ae03800bbcc15c06501779838015c0600177982b80aa02ef305d02b807402e,0xaca0ab70aa40a910a7e0a6b0a590a470a350a1409f309d309b40993097209510930091108fe08ed08dc08c908b708a60896087e0866082a07ee07b20776073a06fe06cf06a00671063505f905bd05810552052304f404b8047c0440040403d50399036a032e02f202b6027a023e020201c6018a014e011200d600a7006b003c0000) else (0x19609b045d5826c1175608d045cd82341178e0a7043e3825c10f4e097043d3822410f2e089043c5821f980cfd81cfb81cfa81cf781ac057b40d604bee067023e5012ed032e9032eb011e7011eb033e5011df02d806ee816c037ec0ba05bbe05d02df702b805eb811c02fdc0ae047be05700bdf02b811ec815c02fdc0b2057ba055b2055b6013e605bae013e6057b6057e6055b6055ae055da04d006dd02680376817409b3409600dda04d025dd026812e940ca035016809804b0055902480264811c013a4092047b2049023d180cc056027012008e006ca0559a005ca04d92005ca049aa0499a049,0x73d071b06f906d706b506930671064f062d060b05f605e205ce05ba05a6058505640543052f051b050704f304df04cb04b70496047504540433041203f103d003af038e036d034c03380324031002fc02e802d402c002ac02980284026302420221020001df01be016701460125010400e3008c007800640050003c002800140000))) else (if page < 13 then (if page < 12 then (0x15808a036012807803001680a803400e006002eb811406e02500f806002f015006801c00c005ef833c11f0007f83cc19e0be027f982f81700b704b78016000ff07e83ac1bc0cf05f4001fe0eb06f036c19e0be8003c41d60d005f02c015e08e0177b02f81700b7059025ba083c81e0070002c001fa0fa07a03b0179b40d6048004000b0007083781b00d00504001c20de06d834019a0a00304001e20ec0740340161b60cf04f013803c005d604f026012e08600b7d02f81760b205782681177c09e00ffe04001fc0dc06102f015c0a003e010005f681ac09e00f0017681ac09800c0017ac19e0be05802bc11c08b0176d035817403a002ff03681ac07e002f002000c205e02e01400600200088017801b40d603000179c18e0be05802bc11c02e9b01d807c03801b80c804db409e027007800b6004001840bc05c0280082aa002800c004ce057023c4012004f018008002200c00446013005801c008003e019008801e5c0ae03901b80c803e01d80dc06002f011004801c004bf03f810007f03d01d809e03e9d04d817c0ba05b02c015e08e03d01d807c03c01d80e006e03201774038b83a81cd7807c02000f207603280e2f00f804001e40ec05501c7f03f01f60f2075036bf81f00f707903981ade60b3fb079fb83cfd41e7e60ebf3073ec835c18fe60dbf306bed835fb419a08ddd0668237b41ba0cde9064822764192089e906c83272418e089e9064831f981ac0ce064031c10d9a0c9,0x10c1102a0f930f710f270eeb0eda0e830e2c0dbb0d720d330ce90cad0c630bff0bb50b6c0b230acd0aac0a2209e609aa0947090b08cf0852081607c00769072d06d606a40683061f05ae04fc049803bf038d033602df0296024d02380223020e01f901e401cf01ad01980183016e014c012a010800e600c400a20080005e00150000) else (0x17c07e02000fa07a02a80f25406a01d00b80560220054680b403a00f006c02400a9701b807c030017809801d2e03f813c07c03001780b401c00bc8054026011208600464026012008904300233015809c04682280199809c048023411400cac04e024011a08a0066602b01380900468033301580900468228019900a804c0240112008bf03f810007f03201840b205702a013c09803e0110013f810007f03d017809e03e01d80c005e02d0074b80fe04f01f00ec06002f016803a5803c01800b404600c9701fc09e03e01800bc05400eaa804f00f803c0091c04e017007802d0100074034011d8a0da06b01fc0be04fb0038010006102f017009e020008fe02000fa074030814009a03c01800b40400110075c010007f03881a009e030008d540880140060029010007402200e0024f02000c205e02b814007c02000f806401d55022005001800b4040019008803800970078033c100071032813c061e60be05e02ec13403aaa814e03701780ae050027807c03601700700138010006102f0140092047018008002200ee004001840bc050024811c06002000880325806501e00c005a00cb002000fa06102f013c04001d008f802b810007103701b00a003e01800bc05400ede05f028013e0960476ee36283ceaa044012005001800b405202000880380090007883841b80d70504001e20e106c035c19e0a0aa804f008803c0091802b80e006a02000e8064011fc0e004001fc0f406e03081780b805801f0082aa00bc02200f0026d03580b4056002e9a032d54011d5409702b80dc03e01800bc05a0290070012aa013c05e00f0025a024006801088014009e04d01800b404001f008c4012005001800a4040011007001e5c0ae01f00c005e02300744012004902380c00400110074b815c06702380f806002f0075c01e007103701940a00308003c41dc0e806682c00e1f008003c81d80e206e02c0124070030e2051024df81fc08003f81b80ae04f01f00de5c0ae03700f806002f011ff037819eb80ec06e02b813c07c03801b80c005e026003cb00d803c01800b404800b,0x17c91772171b16c4166d15fc15b3156a152114d8148f144613fd13b41302126b11fa11b0114c110d109c10500fdf0f3b0ed70e570dcd0d4d0ce90ca00c060b7c0af20aa80a3709a00957093208a5085b080407c5076106ca068b064f0637061f05920553052404b3044203eb0387032302cc027501f801d70166010f00ee00570000)) else (if page < 14 then (0x169023801d6a0afe09c00e5a604e0072d415fc130018b4c09800c74307901cbb51d041e0070e860f003874238b83a81cc06a03374038b83a80d5d00e2e0e603376907f03e00fc078ed60fe03f76b07e01f3b51d0fb41d076283681ac05a02b6ee06d03580b4056dd86c5d3867306401234d0320091a70ce60cc02669a339e4805b00db2418871002b805d880bf37e0150028bf05d1b50581b4c57f9ae1000404ac242c84224c7e221c041eeee434bd28647910beefa169f6907f03f00fc07ced60f803c70237683800c1bbc1c0060d3a0ce02769a06601332402e8075880168034bf00ac016672324d54043001800955011400a00271819dc60274001fa0e106f034019a0a00306402a013c098048011004802200f00269a02601232015009804801100480140060026c507f01f80e606402b7303641ac0c7043011b1c17c0a004f826810e01ee003281800b405602a6e02500f806002f016806801c00c005d700f806002e81680a804c,0xb4d0b290af70ad20aa00a7b0a560a2409ff09b30981094f091008eb08c608ae089608570818080007ce07a90777075f073a072206fd06e506c006a8069006780653063b0623060b05f305dc05c505ae059705580533050104dc04b70492046d04480423040b03d903a70391037b0317029b0276020701bb0172011c00d300570000) else (0x5d004f008803d1c02d812c07802000e8033901900b4054026012004401f00b8048014004ba00fe04c01f80440188f017807c02000f805801d2c035813407803001780b4019a70ce604c02477037817c0b0057828013e08e017007a000e206e02801240600290100044019b60cf055027c11808b0057203501980c80540260120044004e406a03301900440120050018009c80c805a02b01500980480090013901680ac05401100480140060025740e405a02b01500254b03901680ac0540096402a0130090022009002800c004bb808802400a003001266022009002800c00493808802400a00300124a022009002800c0048b808802400a00300121a022009002800c004e604301d80dc068033811804c016007002000f6106d01e80bc05c02d81280351f06d01e80bc05c02d81280356106b01d80bc05802b811802d7f06b01d80bc05802b811802d1f06b01d80bc05802b811802d9808a03601700a004d02500a803400e006002ee20cc03601700a004d0250032fa0cc03601700a004d0250032c20cc03601700a004d02500323a0cc03601700a004d0250032220cc03601700a004d02500323e0cc03601700a004d0250032e20c803401600a00490230022c20c803401600a00490230022220c803401600a00490230022e208a02500a803400e006002ec208a02500a803400e006002e5a08a02500a803400e006002e5e08a02500a803400e006002e2208a02500a803400e006002e3e08a02500a803400e006002e52086023009802c00e004001efe086023009802c00e004001e5e086023009802c00e004001e22086023009802c00e004001e82086023009802c00e004001e3e086023009802c00e004001e24102c1a00508844050680142050f7c1940c6025011bde1cf82f817803e01e7b839f05e00f39e1b982e016403801973c37505c00e39e1ba82c8065ba0d2c160030dd06960aa0156440a001047f08003e81ec0f407702000f407603a01ba6b12b41dc06e,0x16971665160e1578152c14d51471143f13c2134512ef1280121111a2113310e9109f10300fe60f9c0f520f080ebe0e740ddd0d790d150cb10c4d0be90b520aee0a8a0a2609c2095e08fa0896083207ce076a070606a2063e05da0576051204ae044a03e60382031e02ec02ba026e022301f201a701760145011400e300bf00320000))))) else (if page < 23 then (if page < 19 then (if page < 17 then (if page < 16 then (0xbf05d82befc17609fe106f03601a00b1030708284133c20a104ef0828413fc20a1048ff82fc16ffe0bf057c041fe0f98083fc1fbfe0bf05dc041fe0e1ff05f827e020ff078d0010003e01e00e0060020fa03d016e202f016e202d008fa03b016f101880b790148067901a80a710148047c80e4053880bc053880b4053c40620298103c8186040fa0798103f81f7e80f40770207d030c081f40e3880bc0230807402384042011840320118403e011e2031008c0017c0bc05c02c01410105cdc8286f41737e0b9b9058e1010807fc41dc0ec070833c160070f003881b00c205e02e014009e02f01047813c05e02d813c05e02000f80763805c02d80ec04001d0064b00d604d01780b403a00cee05f02bc15a08e04580ba20050014808002200e0064400a002f010004401c00caa806e02f014005e02000f804401c00c0025800e206102f01700a0020b805001800b403a01a008803bd00f007603201780b404c00edc04e826812808c00e6b107981527812c01fce0b805802a41480880145b00f807003681a80c804c,0xc400c1e0bfc0bb30b910b6f0b4d0b2b0b090ae70ac40aa10a7f0a5c0a3a0a1709c0099f097f095f093f091e08fe08de08be089d087d085d083c081a07f807d607b50793077107510731071006f006d006af0665064f063a0625061005fb05da058405070496043f03e80392033b02e402570200019e013c00f300ce00ad00570000) else (0x7e039fd05e82d6f416a09dbd05d82d6f41637a0b5056de82ec15bfa0bd04efe82f415bfa0bd05dd082741334209f04cd082641234209f048de8286040fe071810388186040f2071bf05b827efc15e09fbf050df82c6fc17bfc07e03bfe03f01bc081fc0f3fc07e01f8103f8186020a18082c6020bd8082fe020f1070c041f20e18083e41e30107e8386020fd078df01f808003f81f40e805c01de7832c09e04bbe03f010007d03d01e40d8035fa03d01af901c80d7d01a80b7d01a8077d01d80d7901a8067901b80d6f00f804001f40f207602c00d7901b8067f01b807fc80e4033080740330807c03384042019fc06e02ffc07602ffe03f017fe02f00ff101880bef415a09dbd05d82768413a091a104f8276fc1760b7,0x8b708a408820860083e0829080707e507c307a1077f075d073b071906f706e206c0069e067c065a06380623060e05f905d805b7059505740552053c0526051004fa04d704b40491046e044b03e703b803540333031202f202d202b202920272020e01ee01ce01ad018d016d014c012c010c00eb00cb00aa00880066004400220000)) else (if page < 18 then (0x23805c01e007402801100676b07f03e01037003f81f40e204f0168047f41f40eb070836c15b1e04f01fc09e01f00d004401d7007802000fe071036013c0232805401a006e03001480980493c09c04081780b802000f807403400e0065f81fc07f03b01b80bc03d8e02700b803b010007c03a00cf004001f40f407103701ac0b80500180076f014007c030016807c034011007002ffc1f40ee073837816e07eff07d03d81dc0de03f5702000dc03e01e00dc06002f01500a40412e05701b80d603e01780b401dc20a100f004000b1007802a01200200088017b819e0be05782a81237e03f81d80dc06102f007f8419e09f04d025811c01ee106782f813e096047007b3416209d04d0250039dc0e705f02bc15208e01740017807c03c01c00c004001f00d003ae416a099b905b82d6e416e099f405a01df407601dfa03d00ec080f6c415a0a9b90548266e416e0a9f905c82a7e41720b5f905c82dfe41720998083f41f3620a9048d882b4123e80c79018c080c7c4162091f105882a7c41620ad8403e01dc202100ee2021e4043e808604043620af054d882bc15b620af048df82dc15fe20b1057fe03b01bfe03b00fc080fff010fe031,0xdae0d570d250cce0c850c210bbd0b590acf0a780a14098a090e08b8086f07e50781074506ee06a5064e05f805a2055905030486046404420420040003e003bf03aa0388036603440322030002de02bc0299027702550242022f021a01f801d601b4019401730160014d013a0125010300e100bf009d007b005b003b002600130000) else (0x62008083d016409401a5f82e00fe07802000fe07103701b00ce05e02870027010006102e014009e03b00f80740193c05e02e00ec04001f00e80380190007883b81d00d0057c001e20eb07403401600708003fc1e20eb07403781b60d08003fc1e60e106f03601a10007f83c41d60de06d82faf01600ad05502901190007e83e81e80f1056c001fe0fa07b03c41c20cfbf03f80fe07a03b01c409e02f9e03381780a004f02500c005e02000f806801d3003c01480740320130060022e00f003c81c40dc06702800c2c0071030814009e04d010007c03b3003c01c007403201300600232402e406c0289b02d80ec03e01b8098027920c705c02c01520a601457e0480040009d60bd057829811c02eeb057829814208e01747813c05e017808003e01a00778833c1400910470232c007103081700b605002780831c1600a0048823010e010f003881b00c205c02d814009e02f0106102f01700a004f01780a804c0200088033c41d60d005802bc14c08e0174400a004f017808002200caa811002800bc0400110060013f41f40f407603700f9d60be05782b414c08e0177802000e206e03601700a004d02500c00191e03f816c09e01f00e804401d0007f03c814004f01800b403a0118003f41f20ec06e02d7601920a90500264128018aa812e037013c07603001780b40090007f03c814007f02780c005a01d008c001fc0f2050018009e030016807402355025c07f03380c005e02d0070012e00f003f81c40ce05002480c2e007f038814009e04d01800b6aa04b823c06e02f00c005e02000f80380097003f81c40dc05002680c005be20de06782bc14009f04700b803d2e03f813c06002f01680380172e03f81b806002f013003afc0fe03f81cc0dc05e9701fc0dc03001780a801d1e03f813c03e01a008803a3807b02d80b403a011fe04001fc0f406e02f00f80780380180082fc0fe03f81e80ec06e02f7f02000fe079037017807c03c01b80c00410003e01e00c005202000c804401c00cde06782bc14009f04d007a2005001800b403a011003c700b802d00e80500231002800a4040019008803a20050016807402200e,0x1867181b178316f91689163f15e81584152d14d6148d144313ec138812f1128e122a11b91156112410cd107710450ffc0fb30f4f0f060ea20e4c0dcf0d460ce30c8c0c260bdd0b870afd0a990a2809de098809150897081907a6074206de065105ed057d051904c20478042103ca038002f6029f02150198014200eb00a1004a0000))) else (if page < 21 then (if page < 20 then (0x10007e83cc1c209dfc04001f40f406c02e014009a04a010004401c00c8003f41e60ec04eff03cc1c00ac04080b25c11003f814009e02f010004401c007fe07983800be05b027c780bc05b01d808003e00ebe03f010007d03981b00b9d041f80f204f01f003dd041f80f207001f00c10007f83f41d80db05e02740f90007e83e41d00d805a81e38818409e04d017808003e0118003881b80d605002680f8076030017803b3c0e206102e013c09a02d01000479f83f81f80f203f01f2000fd07883ac1b80db04e81f39f83f01e40f003e01c3b017807c03801b808003e0130074e015809a022bf03f810007f03701780b603bb801fc0e204f02680b6aa044009e04d0180080032011b883f810007f03701780b602000f803ac20fe04001fc0dc05e02d808003e00ed006782c013e0910440042e20fe04001fc0dc05b027807c0239806c02e013c09a04a016808002200e8003fc1e60cf04f813ec007103081700a004f010007ed403401920b004e024411c02100f8073a083f01e409c03e0072c008003081780b805000ece01680ac04d0110077bc1a20cfe820fe07903800fc060e820f207802b00e002ce820f207802400e001080837813e096045807b781760a004f825811601eaa8110038814009e02000880300091004801c40a00200088038019fc08003f81e80dc05e02e016c09403e00d7f038814009e02000f806802200cb805001680740340110075f81fc08003f81e80bc04f017c001fa0fa076037017607cfe04001fc0dc05e02e016c09403e01d8076000ff07e83b01d60dc056c001fa0f306e02eef80fc03e81e80e206c02e00f2aa04400a004f018008002200c0024001fa0f307602ee000e106e033c13e0700305f81fc08003f81e40ce05e01f76b08003cc1e20e106481e2000f1076034019e0af0387e83cc1d80dc9701b807c0300178098017fc07f03d01c40dc05e017809801d6003f818409e04d0100076020de057827c13408bee05782a814c0a10175f01f808003e81cc0b801d,0x16ed16b0160c15cf1586150814bf1468141113c51379131512be125c11d21162111610b210660ff70fc80f640f1a0eb40e360db80d620cf10c740c2a0bc60b460afa0aa30a5a0a3809ec09a00954090a08b4084107dd075306e4068f062b05d4054a04f304b6045203df03a2034b02e7028e0237020801b1014100ea00a000570000) else (0x4e024007803000e806802200e0060016b0138090046822aec15e0ad0177982f81780bb0556382f81600af055021c05d7e02580ac01e008c03a0119700f805e023008803a7403e01d808c03a01abf03f80fe07a038817809e03e8f02780bc03b00f807401dc20c906382c012208e0087f02000fe076037017804001f00d005ab013807d038816c05a02a010007403400c8f01840bc03e01d807c01c00bb002000c2057028013c033d00b805802a41480889c040017007c03c01a80c004001d00d00666c03e01b80c804c01f00cd3823c06e02f016c0a004f02300f804001f0077b02dc1640a604b00da2004f02480a403e011be05700fce807c03c01d808c0357004001c40a004901800bc0139cc1b406502bd8419e08003901c40dc05e02b81500a002000f801e000e206e03081780b604f025012404001f003c780bc037010007c00ff007801e20090038818406002000880380110007103281840400110070022c20ca04001c80e206e02f01680a8050027811806002200700280096004001fc0dc06102f015c0a004d02300f804000eb882000fe06e03081780ae05001f0082b810007b03881b80d605001f00bc01d5c08e007b002000c205e02a8082e008003881940c20119b02d80fe07901f00dc04c016a803401780a004f01f00e005202000f804400f1e030817809e03e00f805800f780b004f01f00e004001f00c802000f6003081780aa05001047c15c04f01f00c005e02a010004401c007ec07582ec1600ad04600b2b810007f03b01b809e03e01800bc04c01fca05a02b0048014006dc05e028013a09a04a7982f81760b7053026bf81e007e03873e2aa04b815c09002f014009e02f010007c0220048c0160092029010006402d55029c06e03581780ae05002780bc056004aa812f04f01b80bc057028013c07c02000f8038009c007103081780b005001f00f00700300107002000c205e02c014007c03c01c00c0041d08dda0e00320180047bc0cf05f027c134091b001840ae04f02680740339cc1b40570260122c00e0030816c0b0050027808003b74013c01e0097982f013e09a04800e8021fc07f038816c0a004f010007c02200c,0x18b7183a17fe17cf1793173d16e4169a165015ec1595153f14c2143813d4137d133412aa125311bb11721128110710bd105910270f820eeb0ea10e820e110dae0cd50c300bb20b350b140aca0a800a1c0985092108a5085b07d0077a06f006a8065f061605e7054004e9045c03b5032b02a10255020c01b50176010500d3007d0000)) else (if page < 22 then (0x16107f02000fe06e033817806002f0077981680ac023dc068027412208b04400738419e0b004882381197003c81c40d805001800a6aa04400a004d01800a40400110077103701b00a003e01800bc05a0239601f40e2030016808fb81760b0057823811602efa06d82f81780bb057822f281760aa04e824411c08b0055702400fe06102780f806002f013008002200e0045701b807c03c01800bc05a0230067f02000fe079037018407c03c01b80c003f3605b00f8070037013004ef007801ff010007d03601700b603b01780b403ffe0f6075837815607e8f017807c02000f804ec008003081780a004d00ed5409701b80ce04f01f00c005e00a0025f810007f037016c09e03bbf03f810007f03d018409e02fc400bb05680bbc00e206e03081780a00490180080013ae0c705f028013e09a00f4e80b603e01e00ec06402a96019407803001680abe81840bc05b02500f807803b015006ac007d030816c0a004f0104001840b805502800f003a01aae037014007603001780b403a0110075d008f02780bc03b011007401d7007802000fa071037014005bd80ad055029011802cb001f40c205e0278074023f808003f81f40e605e02e00f803b2805401a006a03001680a40117c07e02000fa06502e00f2e208003701840ae050027813404000eb001c40c205e028013c09a02f008d800fa06102f014009a020b082400dc05e028013c094030010004401c007c2051024cc02000c205e028012406e01900b0022b810006e01d80e006002f016808001de008003881b80b005002480c005202000c805b401920a9050024411db10ce72e05701b807602f016803bfc1e20de06d833c1771e02b80f804001f00c803afc15fc15809c00880374017e0910470223771b1423c05e01f00ec06e02000f803bf81f007f03c81d80d006102f016009e03e01c00822208003081780ae05001f007c01dbb8d8a17e07f02000fe06e03081780ba05901f007f7605f81fc08003f81b80bc04f01f00ec06f00071037014009e04901800a403e011ef06f833f0817c0af1c030816c07601d0064001c20db06c0340140060,0x181d179f1770171a16d1167a16071598154e14f814a2143f139b132b12a1124a122a11ad1164111a10c310430fec0f880f560ed90e830e2c0de20d660d0f0cac0c2f0bc90b650b1c0ac50a5509f1099a091c08ab085407bc079b071e06a1060a05c105a90552050904b20466042a03aa0306029501ee016100e400c200a100570000) else (0xe8455408f03cc0c805e01b808003e00e0027983c00e0021008ec434d155019e04e00269a0b003cc19e08003c81840b20500110082f00f804001fc0f206802c00dfa103cc0c805f027807e7810007f03881a009e01f00d0047841b80d0067827c13a0990477f027810007f03d01b80bc04f00f8068023fe0fa078833c13f55025c0ae03700dc06002f01680380091801c00d403a01900b004400f4e09d02e80dc05b028013c09604601f00f007602a0075601b007602f016809804800e9602b00d803c01800b4047c20cf05f028013e0960474b815c06e01800bc04600eaa8110048014006002000e806402200eaa8110048013c092030010007402200eaa811e04f015c05e02000f807401c004ea05701e80dc06c0358128076030017803a9c07b037016c0a004f023003bc010007d03881b80d605b02800c003be008003f81f40e206e03581700a003000ef802000fa07103281700a003c0184700b803c01000740271c02e00f004001d002df81fc07f03d01c40c205b017f103701840bc050024808002200e8881c40dc06102f01400920300105e01f008003f81e40d005702380e2000ff07d03d81dc0be9d02e80fa07a02d80f807602a00fff83e81dc0cf05f02bc13e08eb002000f206102b8140041bc0be050027c13a099047007afc04001fc0f205882bc09e02200e8012e8169c0453e09d04d821ba815c0ac0558228055d40ba05702b015602aea05d02b815608a0155b02b81500a7043009b9815c0a8053821b9816c0ae053821804dcc0b6054029c10c026ea05d02b015608a0155d02b81580ab04500aafc0fe03f81e40ec05e02780f805f7e07f02000fe07903701900bc05a02a013c09804801f004800974025c07f03700c005e02600975833c15e0a1047022e580ac03881ac07803001780b4019a00910470230110010c400bb01880468813c097b14d360f305d827c0e006002e8077cc17609f04e80eb62955023c0f304f017807602000f8038009e609c02601200391c02a80f003a0110066ee34d83cefc04401e60bc05682540a002000c804401db141e6013,0x17d8174b170f16c3163615d21586151614b3142913ed136d1309125711f4119d114710f010700ff00f700ee60e820e050d7b0d0b0cc10c770c130ba40b330ac20a780a0709a4094d08ea086a0845081607cd0784073b06f206b6066d062405db05920521045503ef03a6033502ec02ba0299022601ea015d012100d700b200250000)))) else (if page < 27 then (if page < 25 then (if page < 24 then (0x169c1c00ae03000b8045a6c1fc0f203f019002760413801cb0209800c5f905700bafc82d00696a4045744150028ba20ac0165602a0058028d8869b02a5d02d8074036b405700d005d88416c036c420ba01d5a704f008803dac41ac05602a5d027807401ed880058083fc1ba0da0667083781b80d60680320140098f807003641ac09802c7c03641ac0c804c0163801b20d606402600b1f80dd06d0330139f80e006e836813805cfc070037419809c02e7c03801b20d60640162b810003e01e00dc06002f01500a404000eb883f810007f03701ac0bc050027811807c00e8003fc1ec0eb06f02f80fdf40bb05902a813403a8f82000fe06e035813c06002f00f803b7017806e030017808003e00e003dc01e008003881b80d804f008cb815c06e01f00ec06002f007002ec0080030816c09e0490100077c41dc0e706803341600ad05481c33812408f2c05601b00780300168016580ac03600f006002d00d802ff01f60f20750368175f008003c81d80e206e02c0140070030014d8010006102f01400920198003f81e80dc06102f01700a004f00fdd105602a00e2031a701ec0d605e028013c08c00e8003f41f40dc06682b40f96004001840bc05702801240410007e83b01d60dc05d81f2fe06e02f014009e04a02480c00400110077f03c010007f03c81c40dc06702f0140043e40cf058827c13401e9602b00d803001680a803a00cfe071030814009e049010004401dc006102f01700b005000e806802200e0067982f81780bb045dd02780f405e01f00f007603200f807401dfa0f3076033413b2208f043cb015806c01e00ec06002f0168032b414009d0488238110010f307802f817009f03800d8023a681e60cf027811c044007,0x13b9136d132112fc12d712b2128d12751250122b11fc11d711a811791154112f10fd10cb109c108410470fe40f9b0f520f090ecd0e840e3b0df20d680cd00c790c300bb20b430adf0a6e0a0a099a0979092208be087507eb0794071706d80674061d05b9056204d7044d040403a0033102a7026b01e101a50183011200bc00590000) else (0x11c03e817004001d002cb815c07103700f805e02a0075fc1e60cf06482bc0fe071032013c076022010007ebf03cc19e0b00568280021d0c1fa0f305682040ffdac2000f306482e00f1c0c1fc0f303f70307e03cc0f97003e81c40dc06801800b6aa022805a011006f702f81600af053023bc010007903881b80d803e01e00c0052020c9057e09d04b817406e02780c005e02d0025f909702b80dc03b016803ac0071030815c0a004f00cd7e0bf81b80bc03e01800bc04001f0070012aa053823c09e03701780ae05002780f804001f0026c507f03c80c805f027807eaa05c413c06e02b814009e03e010007c0093c08002f00f8078038018008003e01600770833c1600ad05002441177007802000f207103701400530007f03c81b80c205e02b814003ffc0ba04001fc0f406e02f00f807803b015006bfc1dc0db05f02ec15e08e04580ba3407d02d00f40360120054001840bc05501f008003e0160075602400d803c01800b404001100700163c07f02f007c02c01100779038417c0a004f825811d2e05701b805e02a013003afc04b015806c0150084019bc0c705f028013e08700f4b81bc0ae050027c13406e01800bc04601ede057827c13a09a045c001fe0fa07b037817d9e0cd04e82441100108c015c092029010007c0334e03881ac0bc050027811801c00bc40100078833c15e0a0048804b841a00cf05782ac14e091e7e0f807903c00f0070afc554088024009e049018008003a00e00244009e04d016808003e011d881700a7046013007103701780a004f026012809202000c805801d00071037014009e04d016807c023780a003e01d80c005a01f0088038017500710278124070029013007c023c007103701840bc04902380c0041ac40b4013ae04f00b803d7e09f01d00db6201968413a02200f0040009c20a101100780200048003fc1e40ee075035819e0af053021e000ff07903ac1bc0d606782bc11c02eba00f206d833c17c0a0047022c04401edda10007e03c81a00cf05802040fe0720380192000fe07901fc0e404f01800b403a0118003f81e407f039019009e02d00e8046aa827804401e0095a707002780c002200f5a707702f815e0aa04700b8050022,0x191918cf186b17c6176d172116d516a31671161a15db15921508147b142213cb133e1297123e11b1112710d1106d0ffd0f660ef60e9f0e2f0db20d5b0d050cae0c550bff0b740b2b0ae10a980a4109d0096a091408c8083b07e407090699061d05ad053d051804e904ba04a20459041003920314029401fa017c00fe00bf00730000)) else (if page < 26 then (0x3fc1e40c704f824411dfc0f005a02b80ca04f01e00900279809c0270088027fa0f307882b6000e106e035c1a00c703076b07f03f01036809804ae9b0b003681ac07d03081780ac0500278083f01c00dd06d0332d01500a58003e41e60d805c4001fe0e106d834019a0a0b881fc0ec06e03081780b60500105a608803601700a004b02400a0030014808002200eaa80130025c41cc07603881b80ce046014809ae00f003e81c40dc050016c7813c04f01f008003e01a00b6b103981523c05e01f00dc03e0190074a006a02d0148098011bb8d8a55408f02780bc037010007c01c0049a02d00aa03c01c00d40495f822009002800b404000e00400136296982220e005c028013c08804001780a003e01b808003e00e0025b017807c03801b809804001f009f702f81760b7057824411c02ec420ba05b00ff801ba0da0660273e41ec0f407403600f1e80b50590290128034de04f827412c091043007bf81f40e206c03581780b804f01e007ed404401380980480140092030016808002200eaa812e03f81b80d604f01780b40093a05d01e807803b015004e740ba01f00f007602a009da82bf83781ae09f047021803c01c00c4e817406b02b015007803b015007c0140060026f02ec13e096048823803d5c005fa076836c19e0cd055026811600abf03f80fe07603881b80bc03ee820fe07901f800b8801f40bb05b826807a03a00ede80f807b03901a80b403af004802000e206e036013c0600200088038018008ed66ef08003c41d60db05e02040ffdac2580ed075833415803001680177813e096046822c03dbc09f04d025811c01ebc03b010007c03a005f305d828413403aafc0f306782b4140091d0054828012208e043f083781b80a004f8274134099046018003c01cdb06682a8134091047022c015fe0f2070833418e0a004e82440c1a00c705802801220870084001e20ee0758334122070e106e035c1a00c705001832418e0b00500244118010f206782ec14009f047007bc81bc0cf05f027c13a01e,0x170616bd164d161115e2158b1559153714aa146e144c140f13b8134712a0127b120a11b3114f112a10d310890ffc0fa50f320e570de70d840d520d160ccd0c840c2e0bb20b180aa50a4e09f7097708df08890874080407a0076106fb06a40600058d051a04d104880440040403b8036f02d80275020501af0158010200ac00560000) else (0x8003f41e40e106f03401400608003f41e40e106f03401980a00307903c419e0af050027c05c01ef2078835819c0c8057827c11c02ec400ee06782f81600aa01767824411fc58dda064afc55500970307503980d40660325802aa8240024010afc0900090042000f207083701a00a004f8183c81c20dd06c833c17c0a004f823803de40ee05f02bc15208e01779037c19e09fcf057823e000f107703a019e0b08003ec1ee0f207883841bc0cf05078834419ffe0fb07b83c8197e40ef06782bf841a20cf8003fc1dc0de06b82f8177fe0e106e033c141a20cf048c001c20d706782801330007083781b80cf0507803b41d40cc0564001c20de06e033c1400609c04c0254029b40ba04f027013601af807803a41cc0a80347c03c01d20e606401a3c816c0b4059f902e81680b30197902e816c0b30195a027012a014f2075039ab01500a50125a02b014a024d605b026012e086d605b027813009700b6b02d813c097043005be01ea0f205a01d3f01ea0f205a01d3f01f00f50797e03c01da0ea06601b330191b409e04e026c11401ada05d027013608a00d45021bf01e00ed06602b00d9f80ed075033015806cfc07803b41d40ac0367803a41cc0c805401a3e01d20e606402a00d169813008003081780a0049010004c023e40f1067832818c09fe060f2073833418e0a10387903c419e0a905081c3e41e40f10678334142070d805c02801320960447e02000fa079036017007c03c01a80c0040019ce06402b413a091,0x111c10b810470fe40f740f1b0ef90ed40eaf0e630e240df20d8e0d110cbb0c8c0c6a0c200baf0b8d0b510b220b000aa90a6d0a4b0a0109b7097b092408f508ac0863081a07eb07af07730744072206f306c40688063f05f605ba057e054f050604f104a8045f044a040103b8036f032602dd025d021401bb0172011c00d3003c0000))) else (if page < 29 then (if page < 28 then (0x1d08e0612e03f81ec0ee06e03200f806002f0074f824411fe40f106f033c15e0a10174001f20f1077033c153a00b005682a414009104700433c15e0a004e824411c010f1067828013a09104700436283cc0fe07703501900b5b141e60f003876037019e0cd065027412204cff079037c1afd08e06554097019009e03e01d80c005e004cf06602441180870086782c014009d048823b681ac06a03301900b4056ba009c00e57e011f40381c001fe0f6079037819e0be8003c81c20d7067828012208dd345540678330160091044818409e0220100013a11c0c2e014e04001c40bc050027813409403000774238185380e206402f013c09a04a023003bc419e0c904e8246000ff079036c1a00cf06482f811d0007903841b60cf04ef9033c17c0af054823ad3033c1600a004882380c202100879033c17c0af05680bbc81e20de067832818c08eafc0cf05f8230024010bf00fe07903b819e0be057828013e04f0110012bf04780bc03e01d80dc04001f0070012000ff06b834019e0c604ff030b803f81e008003881b00c805002780c35819e056026808a000e106f036c1a00c70500182000ff06b833c18c0be048eb833c1600a004c82440219cc1cc0da06b02700ac048e840ea07303580c805a02b6d027813809b04579033c17c09f04b024411ddc0de067832818c091cf058028012208c00879033c17c0b004f82440219e09f047f4238185c01e008003881b00c805002780c2fc15f81c20d006783240e20310027002700ac04d011008003a00c8003c81e20cf06482c0153e40e706f034019e0be05802bc05d0007f83a81bc0d706782fa020e106d035c19809cf206782f814009f04d023803d01079033c13e09a00f6782b414009100868032415a0a00488238021e20e1068033c1920910278043f41e40f106782c00e10007e83c81e20d006782c00e10007883b81d80cf05801c2000f1075833c19a0b003874238183a81cc064,0x1619157f155d150714bd145a140413ae1355132312c01291120411bb1172111c10f710df10c71070100c0f720ecb0e3e0e020d910d470cfe0c8b0c420bec0ba00b060a860a2f09a20966090208ab085507fc07a30767071106c8067f06290607057a050704a4044d03dd0386033c02d9028f025301fd019a015100ed0096003f0000) else (0x10007c83c81c20cf0500182000fc07981f80f806001f00c0041c0c1f807ced06682fc13a09a00e70237685801c005e02e01600a0020e066ef36284bc19e0bf039013c09202200f8048023b14c4255408f03cc17e05e010007c01c00a0026c5079817c09e01faa812e05d02d815c0ac03f813c074011ddc6c50bf03f810007f037013c07c03b01bd5409702b80dc03e01d80dc06002f0074e817407f03e80f807603200d5d01b807c03c01d80c005e02300d69b079808f401520a0048823811b3c04f017808802400f0025f9077033c17c0b004f01fc07f69814201800855407f02b810007f03701a40ce05e028013c07c030017803bc81e20ee068033c15e0a104755409703f815c08003f819c0bc05002780f806002f0070013a11c0c2fc17007f01fc0e206402f014009e03e0186ee36285380fe07b03b81b80ce050027803b7705801c009c04001840bc050011008003a019b4c55408f027813805e01f008003e0190070013cc1be0cf050ef834419ff00f307002040fff20f30700284131f00f305b00e4033e60ba043013809803a00979827809e012008803ff01f00f304081fe030f7419e0ca063013ee803cc130018e060f807981e3f81e40bc057027812403e01900776907e03e010207fd8869b2d3155013c09c03f81840bc02000f806401dfc0f205e02c015c08c01f00c803b7683e01e40f003c01c2e803cc12001200850804fe81e40f1075833c19a0ca0554001fe0fb079033c1770007f83f41e20de06b833e020cf0568244021a00cf064828012202c014708344193e40ce050018003c01c00c0017c818e0ad04e824408e01c0087423819bb809c005e1067828013e09d048818003de40e106782c414009d8003c81c20cf05002640c1e40e106782c41400990306782c013a0918003fc1e40e106b833c162060e0617007903c010007203701900a003001680a73c160099048f8833c140099048f083781b60d60680320140098d886b0066013a000ff07d03c819e0be,0x16b5165e15ed15c8157f150c146513cb138c130c127f11ff119b112b110610bd106710010fcf0f0e0eab0dea0d430cb60c1c0b820b530b310af50ab90a7d0a2709de09a20956092408f208830844079d072e06e206a3068e062b05e1058a054d04f704d50472040f03d0036d032402cd0277024801e4014a011b00df007c004a0000)) else (if page < 30 then (0xd360f3009e682fc1400910470220021c0c1e60e806c01e3cc0a300070837819e0cd04e81838183cc1c20cf05781fbb01c20d0066832813a08b9602b00e206b01d80c005a0249402a00ca030014809801155010c047004fe83cc1e20dc066ff83c41d80d006782c00e1c0c2000f3067827c0fdfc08003f81b80b603b010007c01da6c2000f306682040ff9cc1e60c80244001e20e106783341230107983c419e0cd04880436295501e607f03e81b80c805e010007c03200e0024001c20d0067827c13a0990380183cc1a00cf04e026012208d038013c042010f305f02f01760ae0567982c40e002e00878838419e0af050027c05c01ede05b827c13a08e00f70336283cc1e20e103f81b80bc04f026012005e0220088038015b142fc0f303f81f40dc06402f00fb4d83cc1e0070ed610007f03cc1e20e106481fc0dc05e01f00f006e0300104001fa0f3078838419b74023c0f305f02ec13a07f02780e80440110077030bf03cc10007f03e81b80c805e01bf030bf04b01e608003f81b80c805e01e00dc06002d0064041e608ae840fe079838010007f03701900bc056028013c07c037010003b881840bc05c028013c02200e0067030b803f01f00f307802000c805002780476284041fc0f303881b80ac05002780dc02200eaaa0f307801c3881b80c205b028013c0920110075d02aa83cc0cbc40dc06102f01400920110074041e60b704380dbcc1c0060009002800d6004001e40c20570280046e803e01e6078009002800da6c2020f303701800ae05002780dc023c0c2e00f307802000fa079032014009e030b803c00f2071033814009e030e8617007801fc0ce0500248047cc120010005001a020cf04882381119cc1e609c0260123cc15c04f00f803fcc15c090027803fcc15c04f008803ff015c07c027807c02400fbc03e01b80c804c01f00c803b4d058010006102f013c0400110068027f01e407c002f9033c17c0bb05802bee816981dc0cf05f02bc1580a804880b40520240060023f01e40ce03e7e02fc102071,0x1738171316bd167e1669161215c61570150c14b51483144713f113a5133512e912b7126d1216116f10fe1074102b0fef0f8c0f430e750e020dd00d0f0cc50c2b0bab0af70ad40a060997090a0870083e07cf079d073b06fe06b5065e0605058504f80494042e03f203b50376033a02fe02c2026c020a018a015b0112005e002f0000) else (0x32417e028012c07e03cc19e0be05d82e01600af04d02380fe03c01d00d405a02000880332403cc17a0bb03f013c05a01d008803bcc17c0bb057827c117920aa80fe07982f817003501780b403a01100779813c0273805001800b403a013008803a020f305dfe83cc19a0bbff07982f017604ff304880bc027e60bb05882b81593a03f81f40760138003fc1e60ee057f981bf3983cc19006a0335550798240024010f206102b814009a02d008803a000f1077034019a0adf304800bc03e00f0054781fe0f307803b80e000edd80f3f907883b819e0c90587e83cc1e20ee07601c3f41e20d0067833415e070f10678334140091047022ec008003081780b0050008d5400f804401e0048003a41c20de068033c13a060b002000fa06102f016c0a0011d360f307882040ffc80d4066032016c09c04c011002bcc19dfe0f106702c015f7e03f81e80dc05e010c400a0011002c401200500088038018008,0xada09be093e08f5085b083907d607b307840748071906dd06a00663064e060f05d0056e052404db0484046c042303da0384032e02d70298023401d001910122010d00d1008700570000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1956 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<3486 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1.c6MidBank) i else 0x1000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100001000000000001008000000008000490180000400400080000000000000001420200100021000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<3487 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<3487 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<3487 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<3487 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<3487 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<3487 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<3487 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<3487 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<3487 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<3487 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<3487 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<3487 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<3487 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<3487 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<3487 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<3487 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<3487 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<3487 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<3487 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<3487 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<3487 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val)<3487 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val)<3487 ∧ rawSeed (1408+i.val)=rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val)<3487 ∧ rawSeed (1472+i.val)=rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 64, refAt (1536+i.val)<3487 ∧ rawSeed (1536+i.val)=rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg25 : ∀ i : Fin 64, refAt (1600+i.val)<3487 ∧ rawSeed (1600+i.val)=rootMask (refAt (1600+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg26 : ∀ i : Fin 64, refAt (1664+i.val)<3487 ∧ rawSeed (1664+i.val)=rootMask (refAt (1664+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg27 : ∀ i : Fin 64, refAt (1728+i.val)<3487 ∧ rawSeed (1728+i.val)=rootMask (refAt (1728+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg28 : ∀ i : Fin 64, refAt (1792+i.val)<3487 ∧ rawSeed (1792+i.val)=rootMask (refAt (1792+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg29 : ∀ i : Fin 64, refAt (1856+i.val)<3487 ∧ rawSeed (1856+i.val)=rootMask (refAt (1856+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg30 : ∀ i : Fin 36, refAt (1920+i.val)<3487 ∧ rawSeed (1920+i.val)=rootMask (refAt (1920+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1956) : refAt i<3487 ∧ rawSeed i=rootMask (refAt i) := by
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
theorem seedOk (f : Nat → Bool) (h : ∀ j<3487, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1956) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<3487, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1956
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1fd877c807f6120201fd803d807f6118e01fd803c807f6069601fd84d3807f606fe01fd8044807f6122a01fd802f807f6018a01fd83ed807f60c7e01fd810b807f6030601fd8067807f6021201fd879f807f61e1201fd82cc807f60b2e01fd847f807f603fa0b0f842882c3e0cc20b0f858783d061b5a0f41834e83d060d9e0f41836583d060d8e0f41850283d061ce60f41879b83d0607020f4180b483d0602c60f4180b783d060dba0f41835483d060fea0d4a879bc3cb41e6f0f1f079bc3c241e6f059f079bc16741e6f0cf5079bc1b8c1e6f0d81079bc3afc1e6f0861079bc21241e6f0995035543afe10a20ebf81ce83afe1e3e0ebf86b983afe1e5a0ebf82cf83afe0b3a0ebf82cb83afe15aa0ebf810783afe04220ebf86d783afe03f20ebf80eb81bba1ce705a10739c16941ce7039b019b433d610a20cf581ce833d60dca0cf5867a839ce03e6021086f8c3cb41be305a106f8c16941be3063706f8c3b2c1be304cf06f8c0cdc18e10dad8796836b60b420dad82cc836b60b4a0dad82cb836b60da60dad854f836b6160a0dad832b836b61d960dad8267836b6066e0c708587c2144161f039d0587c3cb4161f05990587c165c161f039f0587c2b54161f07e10587c2c3c1b5b069d06d6c2a7c1b5b065706d6c083c1b5b021106d6c07e41be10b0f83d682c3e0b4e0b0f82d082c3e0b460b0f836782c3e0d960b0f836682c3e12fe0b0f841182c3e0fa60b0f836882c3e0d920b0f813d80aba03fb034b00fec231c03fb07db00fec007403fb063f00fec3cb403fb05a700fec168403fb059900fec165c03fb06a300fec2f8c03fb0bdd00fec1a7403fb06d300fec2a7c03fb0b0500fec195c03fb04cf00fec07f4161f07ad0587c0e7c161f097f0587c3afc161f00410587c125c161f03fb0587c09540bed01fd8784807f603fa0b0f83fa82c3e05d60d4a847fc3be411ff09a7047fc0dfc11ff0901047fc022411ff0915047fc017c11ff0183047fc3c2411ff0841047fc215c11ff08ff0587c2f74161f01fd0587c0bac1a9508ff842b823fe06e208ff8420823fe1df208ff84d3823fe06fe08ff8480823fe011208ff848a823fe118e08ff83ed823fe003a08ff8062823fe0cbe08ff831f823fe042e08ff80c1823fe019e08ff8796823fe1e1208ff82d0823fe0b4a08ff8330823fe11fe0b0f86a582c3e07020b0f817582c3e157e0b0f836382c3e0d960b0f836782c3e0d3a0b0f854f82c3e1d960b0f819b810fa11ff0841047fc168411ff05a5047fc23fc161f08590587c10e4161f01630587c2ae4161f0337021f423fe0b4208ff82d2823fe090a08ff80b1823fe157208ff819b8123203fb05a100fec169403fb04a100fec058c03fb0ab900fec0cdc0951005f84638017e0fb6005f800e8017e1df2005f84808017e018a005f832f8017e0c7e005f80678017e0112005f83dc8017e06c2005f879f8017e1e5a005f82d38017e0b4a005f81b68017e11fe005f879b8017e03fa005f81b88017e0ffe005f84008017e0ffa005f86578017e00be0b0f806482c3e06be0b0f85e082c3e06a20b0f853e82c3e122a0b0f860282c3e16d60432853ec1b9c14fb0441053ec1b8c14fb0b750040407f611fe01fd879b807f61e7601fd81b6807f61df201fd8480807f6018a01fd800e807f6118e01fd81a9807f60fb601fd81b0807f61e1201fd82d3807f60b3201fd82d2807f6171e01fd853c807f6056e01fd81af807f606a201fd86d6807f6017a01fd84d3807f6071601fd81bf807f6132e01fd80fe829f609960a7d80cf829f602b60a7d84ca812e203fb0ef900fec269c03fb036100fec231c03fb001d00fec240403fb00c500fec1f6c03fb00bd00fec18fc03fb021700fec166403fb059700fec07f414fb065700ce407f61df201fd84d3807f606fe01fd81b0807f6118e01fd800e807f6120201fd8062807f60fb601fd805e807f60a4201fd81c5807f6069201fd81a9807f614fe01fd868d807f6067e01fd853e807f60cbe01fd803d807f6160e01fd80dc807f60f7201fd879f807f61e1201fd854f807f617d601fd834e807f60d4a01fd8347807f60d9e01fd8365807f60d8e01fd859a807f60d8601fd86b8807f60b7e01fd8394807f6106601fd8164807f61aaa01fd86ad807f603fa0b0f825b82c3e172604c280fec3c2403fb0d5b00fec355403fb08fb00fec056c0965019d8796806760c6e019d82678067618e2019d80fe80676033a0b0f80ab82c3e1be2090e802fc3cdc00bf07b9002fc3cfc00bf0caf002fc123c00bf06cd002fc2fdc00bf0ed5002fc1b3c00bf06c7002fc1ff400bf069d002fc2cd400bf042f002fc2a7c00bf06c3002fc39c400bf0915002fc35c400bf005f0739423fe1e7608ff8463823fe1df208ff8480823fe018a08ff83ed823fe003a08ff831f823fe042e08ff80dc823fe030608ff803d823fe1e7e08ff8796823fe1e1208ff82cc823fe0b2e08ff8429823fe10c608ff843b823fe10da08ff843c823fe0bf208ff87a0823fe0d3a08ff8369823fe153e08ff8582823fe099e08ff8638823fe18e608ff83e1823fe11f608ff832b823fe1d9208ff8765823fe1d8208ff855c823fe109608ff8407823fe0d5208ff87a2823fe17ce08ff8217823fe08fe08ff86d1823fe11aa08ff8587823fe04aa08ff847f83d1e008203f687a2c203c1e8b084b07a2c0c3c1e8b0ed107a2c397c1e8b06c7050243d061e760f41878483d0610a60f4182fc83d0610f20f41843b83d0610c60f4183d483d06118e0f4183ed83d06003a0f41877c83d0612020f41806283d060cbe0f41808483d0601120f4183dc83d061e7e0f41836783d060d960f41835083d060d8e0f41859a83d060d860f4186b883d061e820f45836683d161ac20f4587a283d1e1e8e0f4981a883d2605660f49848a83d26053e0f49815183d260efe0f49854383d261e860f49831c83d260ae60d1a87a3c3c241e8f0d6107a3c21e41e8f06cf07a3c1a841e8f06cb07a3c21b41e8f087707a3c214c1e8f07a907a3c0db41e8d) (ReplayFast.packedGroup 3 0xdb81af8036e01f600db805e8036e018600db807a8036e071600db81ac8036e01b6043180f9810c6131a04318661810c203c3085100f0c0e7403c30f2d00f0c3be403c3084900f0c3c5403c307e100f0c083c03c30ebf00f0c0dec03c301e10248c1b8c09230ceb03564037e10a200df84218037e10c600df847f8037e10ee00df84298037e118e00df831f8037e06c200df87848037e087200df82428037e1b4600df879b8037e131a00df843e8037e071600df82488037e172a00df805c8037e06be00df806f82c3e053e0b0f83f082c3e061e0b0f8430812ca11ff0f09047fc166411ff0597047fc0e0411ff0169047fc058c11ff016f047fc352c11ff06a9036e407f60f7201fd81a9807f6003a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xdb81a98036e003a00db84808036e00f600db84638036e00f200db81a58036e011200db848a8036e00be00db80628036e0fb600db831f8036e042e00db80c18036e01fa00db80678036e021200db81b08036e1e1200db82d38036e0b4200db84288036e0cc200db80f08036e01be00db86a58036e150e00db82fd8036e05d600db82178036e053e) (ReplayFast.packedGroup 1 0x36e1df200db84d38036e06fe00db80fe8036e108600db84318036e11fe00db843b8036e10a600db83d48036e0f72))))
def a0 : List (Nat × Nat) := [(47,0x3cc17604f016807402200e), (109,0xf303f813c07602d00e806802200e), (206,0x36285f81fc0fc07981fc0da06402f017405a01d), (240,0xbf058028010007982e00fe064030817809e03c01d80c0040011), (254,0xf305e01fc09e02d00e806802200e), (1151,0x4001e60dc05001fc0be04f), (1342,0x4781fc0f304f01f80c804f01f008003400e), (1658,0x1dac2fc0fc03f81b80bc03b), (1750,0xce617e08003cc1b80bc03f819009e03e), (1784,0xd8a17e08003cc1b80bc03f81900bc03e), (1849,0x10007e83cc1b80bc), (1887,0x7420bf03cc10007f032017809e03b), (1947,0x5f82000fc079837013e07f032017809e03b), (1954,0x1e20e106782f81600af05001fc07e012)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x63832f8018e0c7e0063810b8018e0306006380978018e019e006380448018e0f72006381a48018e06c2006382cc8018e0b2e006381ce8018e01b6006381a88018e0252006380f08018e02aa006384288018e0cc2006380328018e00c6019d8217806760d3a019d8367806760d96019d8363806760efe019d814e8067617b6019d8624806761696019d832b806760716019d81bf80676131a019c8217c167c085f059d0217c1664085f05970217c1b4c085f0a9f0217c2c14085f06570217c1b7c085f04cf0217c1464085f0d810217c2184085f0f0d037840a761e12029d82cc80a760b2e029d814e810be0702042f832b810be02c6042f80b7810be153e042f836e810be0d3a042f8354810be0d9e042f83fa810be121206cc814ec2144053b0353014ec3cfc053b0f2d014ec3c7c053b0f09014ec3be4053b059f014ec1674053b05a1014ec1664053b05a5014ec165c053b042f014ec1a74053b06cf014ec1b2c053b06cd014ec1b1c053b0859014ec2cd4053b01fd014ec1b0c053b0d71014ec16fc053b05fb014ec2fac053b0b81014ec04b4053b029d02f4c1aa40bd306ab02f4c1b740bd30d8102f4c1b8c0bd30cf502f4c14640bd3039f02f4c39cc0bd305e90332c163c198d0519842881466073a05198796814660b3e051982ce81466041e051981088146603ae051980fc835ba053b0f09014ec20cc053b0851014ec0e74053b0f3f014ec3cb4053b0ef9014ec0e44053b0849014ec2b64053b029d028cc08440a330761028cc07e40a3105fb877c817ee0b3205fb82cb817ee0c6e05fb836f817ee053a06a88217c0e74085f07b90217c3cb4085f0f090217c3be4085f059f0217c1674085f05a10217c1664085f05a50217c165c085f06d30217c2a7c085f0b050217c3b2c085f06df0217c133c085f0e7b0217c3604085f06e30217c0a74085f06a90217c3554085f07f50217c0bac085f08390217c07f4085f09090217c1a4c085f05e90217c3484085f085b0217c11fc085f0ec706a440a76073a029d842480a761e2a029d856c8199203fb0da300fec1fd403fb02eb013a4055603c2015583dc805561e7e01558784805560b32015582cb805560d46015585f1805560756015585ee805560d3a0155836580556153e01558363805560cae0155859a8055602aa01fd8361807f60fea01fd8175807f61ae201fd8217807f6121201fd842d839ba03c30f3f00f0c0d5403c3017100f0c29b403c306a300f0c2f8c03c303ab00f0c1a7403c306cb00f0c2a7c03c306c700f0c07f403c30b3500f0c1b0c1ae10129806d804a606a20129802f804a6118e0129877c804a612020129803d804a6003a01298583804a60f0e01298266804a60fb601298062804a60cbe0129831f804a6042e012980c1804a6025e01298067804a60112012983dc804a606a60129879f804a61e12012982cc804a610a601298431804a610ee012980f0804a606fe012985a5804a60252029d866380a760b02029d824880a760942029d835480a7610a2029d833080a7600c6029d858280a761d52029d85c080a760dae029d800280a7600c2029d819f80a76090a029d878480a760872029d86d180a7604ea029d813b80a76150e029d81a680a76053a05fb81ad81c7a092308490248c058c137d01298431804a610a601298421804a60f52012981a8804a6073a0129879f804a61e5a01298784804a61df2012982cf804a60b3a012982cc804a60b2e01298217804a610a201298030804a600ca01298031804a6086201298502804a6180a01298363804a60b7e01298365804a60d9e0129834e804a60da60129854f804a6160a0129832b804a61d960129836f804a6099e0129821f804a61472012986c0804a605c201298096804a60dc601298690804a60daa012980948124618ea049186b781246109a09928218c218c086308530218c368c086302eb013a410be1e7e042f8784810be0d46042f85f1810be0d3a042f8365810be153e042f8363810be166a042f8361810be1ae2042f80fe810be17ba042f86d1810be05d6027480fec166403fb059700fec195c03fb07b900fec3cb403fb0ef900fec0d5403fb084b00fec24dc03fb0c5f036f4078610c601e1842980786108601e183d48078601b601e1802f807861df201e1848080786042e01e1806780786018a01e1804480786003a01e183ed807861e1201e182d3807860b3201e182d1807860b2e01e1847f8078603c201fd86a5807f601be01fd8543807f60bf601fd80fe810be0d46042f821a810be0d3a042f8623810be126e042f854f810be069a042f836f810be0bda042f80258125a03fb086300fec210c03fb08ff00fec21dc03fb085300fec231c03fb065f00fec18fc03fb036100fec3cb403fb085100fec198403fb006100fec2afc03fb042f00fec1b1c03fb029f00fec1b2c03fb035f00fec1b3c03fb00bd00fec1a7403fb038b00fec2a7c03fb098d00fec3b2c087d01e1843180786108601e1847f8078610ee01e18429807860f5201e1806d8078606a201e1802f80786118e01e1877c80786120201e1803d80786003a01e18583807860f0e01e1826680786018a01e183ed807860c7e01e1810b80786030601e1806780786021201e183dc8078606c201e187848078602aa01e18428807860cc201e180308078603c201fd821c807f6090a01fd86d1807f61e6e01fd813a807f6131a01fd8543807f6071601fd814f807f606be0b9480aac3be402ab059900aac165c02ab06a300aac128402ab069d00aac212402ab0ad900aac26fc02ab015500fec2a7c03fb077300fec2e7c0dbd00db802f8036e118e00db877c8036e120200db803d8036e003a00db85838036e0f0e00db82668036e030600db80448036e0f7200db87848036e0b3200db82cb8036e134e00db848a8036e06fe00db80fe8036e108600db84318036e11fe00db806d810c60d46043185ee810c60d3a0431854f810c601be04318250810c610920431856c810c602aa043183b9810c6173e06de806fc0bac1a95) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x1558367805560d960155836380556166a015583bf805560d86015580328055618ce015582478055610b2015580fe8055609720155855c805560d5e01558094805560f8e0155842f805560dd201558262805561ab60155844580556061e0155878e805561e320d208094c2b6402530b9f03474036e00c600db877c8036e120200db80c18036e019e00db879f8036e1e5a00db87848036e18e600db80328036e140a00db83638036e18ca00db877a8036e062200db821c8036e1e5e00db855c8036e0fd6043e8032c3c2400cb0da30032c1f9400cb09c70032c0bc400cb0847013a4018e00be006384638018e1df2006384808018e00f60063800e8018e160e006383c38018e099a006383ed8018e018a) (ReplayFast.packedGroup 2 0xdb80318036e00be00db82cf8036e0b3a00db878f8036e118e00db877c8036e120200db80628036e0fb600db800e8036e0c7e00db86b98036e0b6200db83708036e0cbe00db80c18036e01fa00db80678036e0f7200db87968036e1e1200db82cc8036e0b2e00db806d80556099e01558582805560c6e0155836e805560da6015585ed805560d3a))))
def a1 : List (Nat × Nat) := [(49,0x3cc0fe04f016807402200e), (50,0x1fe0f304f826809e01e), (109,0x3cc13405e02d013c07602d00f007402200e), (111,0x2000e106e033c14009f), (148,0x69a0b002000c205e02b814004001d), (254,0x1c20cf05f027c13401e), (535,0x33985f81e607f032016809e03b), (536,0x1c20cf05e827c13401e), (584,0x5800fe06102e014009e01d), (652,0x7030bf03cc10007f03201780ae03b)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x843014ec2114053b0847014ec3af4053b07eb014ec1f8c053b07e7014ec1fb4053b029f014ec15f4053b057b014ec09bc053b037f014ec2f64053b0375014ec0a74086b068f021ac0eac086b0eb7021ac1aac086b05c1021ac3ab4086b0187079040eae0f6603ab81aa80eae069203ab879f80eae1df203ab80df80eae037203ab80e680eae00fe03ab801d80eae0caa03ab826f83aa2053b0f2d014ec3be4053b0b05014ec2fac053b0ec9014ec1aa4053b04ad014ec28dc053b01cd066f4036e00f600db83d98036e073a00db87968036e1e1200db877c8036e0b3200db82cb8036e0c6e00db82678036e01b6029d80f080a761dea029d818880a760d52029d879780a76073e029d83f580a760fc6029d83f680a761cf6029d86f780a761c72029d866f80a76184a029d875680a76039a029d834780a7616760cf080f0c1f6c03c30ef900f0c221c03c30c2300f0c1ecc03c3035500f0c0d2403c30f3f00f0c32bc03c306cd00f0c120c03c3044900f0c2fdc03c306cf00f0c1e1c03c306c700f0c1a7403c304cd00f0c2cd403c306c300f0c35c403c30b0b00f0c16fc03c3008900f0c186c03c3003b00f0c00140ee500db831b8036e099e00db83ed8036e00f600db877c8036e110e00db86118036e0fb200db83d98036e06aa00db81a48036e1e5a00db87848036e0b3200db82cb8036e06c600db80558036e195e00db854e8036e01a200db80678036e01a600db80e28036e00fe00db84f98036e0c3600db801d8036e159200db836f8036e09be00db82938036e009600db806d807860bf201e181cf807860fd601e183f1807860fda0eb6806dc18dc01b704cf006dc3cfc01b70f09006dc0e4401b707f1006dc112c01b70e7503af401ee0f66007b83ed801ee1e7e007b8796801ee1e12007b803d8036e0bf200db83f48036e0fe200db83f78036e089a00db83518036e17c600db81d58036e092e00db82408036e0d3a00db83658036e153e00db87388036e177a00db80628036e0d8e00db86b88036e166a06c28062c1ecc018b0f2d0062c3be4018b07910062c005c0b7d007b8796801ee1df2007b82cc801ee0b2e007b81cf801ee0fd6007b83f1801ee1e76007b83f3801ee0fda007b8254801ee094a007b8351801ee0942007b8253801ee19be007b834e801ee02ca007b80e6801ee0da6007b859d833c200c707db0031c3cfc00c70f2d0031c3c2400c70ef90031c231c00c709010031c007400c707b90031c031400c701830031c06e400c7063f0031c197c00c7005f0031c018c00f7007b006dc1a8c01b70be3006dc12ac01b703ab006dc1a7401b706cb006dc1b4c01b70a9f006dc1b1c01b70b05006dc2cd401b704cf006dc1b0c01b70d71006dc036c03c300fd00f0c10d403c3079100f0c120403c30ef500f0c0c4403c304a100f0c3cbc03c30ab900f0c1fac095100fd8784803f61df200fd82d2803f6138e00fd85b6803f6073e00fd83f5803f60fda0eb6806dc3c2401b70ef9006dc169401b705a3006dc0e0401b70e71006dc239401b7077f006dc0c3401b709c7006dc0e7c01b707eb006dc1fb41d6d007b8031801ee1df2007b8480801ee0372007b8067801ee0fb6007b879f801ee1e5a007b8784801ee0b4a007b82d1801ee00f600db81c08036e01b600fd8472803f6062200fd8186803f6158200fd8632803f6091200fd8366803f60d8e00fd866f803f60d9e00fd8246803f60d3a00fd83f5803f6153e00fd84e3803f61ce20a04806dc018c01b7005f006dc231c01b707db006dc007401b70ef9006dc240401b700c5006dc197c01b7063f006dc03f401b700cf006dc3cb401b70599006dc165c01b703b3006dc31cc01b706e7006dc133c01b706e3006dc2c1401b70b75006dc1b4c01b7069d006dc1b3c01b706cb006dc1b1c01b70b35006dc1b0c01b70c67006dc036c03c304b900f0c27d403c30a85036e4036e088200db82478036e10b200db82cf8036e0b3a00db878f8036e118e00db877c8036e120200db80628036e0fb600db800e8036e0c7e00db86b98036e0b6200db83708036e037200db87968036e1e1200db83fa8036e1da200db80fe8036e098a00db81a88036e19be00db84d38036e0d5e00db81bf8036e107200de803dc018c00f7059f003dc167400f70f1f003dc231c00f70ef9003dc240400f700c5003dc1f6c00f7001d003dc18fc00f70d73003dc16c400f706e1003dc01ec01b70089006dc1ee401b70f09006dc055401b700db00f0c1e6c03c30a8300f0c055c03c3037f00f0c0784053b0441014ec12e4053b06af014ec1fd4053b0839006f407861e1201e180ce807860bf201e184e38078610a601e18739810fa033b07eb00cec1f9c096d00db877c8036e120200db80448036e02aa00db80318036e00be00db84638036e018a00db83ed8036e003a00db831f8036e037200db80c18036e06a600db81a48036e1e5a00db878f8036e1e1200db82cc8036e0b4a00db82d18036e01b6019d81a8806761a3a019d86a1806760afe019d82bc80676134e019d853f806760686019d80ce80786138e01e181788078616da01e181cf807860fd601e183f3807860fda01e18472807861d6e01e18188807860d5601e18560807861572048c80cec0dfc033b006300cec017c033b059f00cec1674033b0f1f00cec231c033b0ef900cec2404033b00c500cec1f6c033b001d00cec18fc033b0d7300cec16c4033b06e100cec197c033b018300cec04bc033b00fd00cec033c033b07b900cec0d24033b0f3f00cec3cb4033b0f0900cec1664033b059700cec31cc033b04cf00cec2c14033b06dd00cec1b4c033b069d00cec1b3c033b06cb00cec1b1c033b0b3500cec1b0c033b0d7100cec319c033b05bf00cec123c033b0a3900cec04b4033b051b00cec1a3c033b06a500cec0014033b019d00f0c12e403c30d5500f0c1fd403c30ed100f0c037c03c302c900f0c131403c3039f00f0c0e2c1945019d8796806761df2019d855c806761d5a019d8357806761dd604c480aac0d5414d9) (ReplayFast.packedGroup 3 0x4b84438012e0f66004b81aa8012e0fb6004b81a48012e1e7e004b87968012e1df2004b806d8012e153e004b85ed8012e0d3a004b83678012e0d96004b83638012e053a004b81b18012e153a004b80688012e019e004b803f8012e13e6004b830d8012e0076004b81a68012e09be004b80628012e1ae2004b83618012e166a004b87328012e15fa004b83478012e00960435852b810d612b604358368810d60fe205f6814ec018c053b00db014ec2a7c053b069d014ec1b3c053b06cb014ec1b1c053b0de1014ec305c053b07db014ec01ec053b0ef9014ec221c053b0c23014ec1ecc053b0f2d014ec3c7c053b0f09014ec1664053b06cd014ec3584053b0311014ec1fbc053b0f2f014ec0e7c053b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5a30025c165c009707b30025c01ec009708870025c012c00ff0381003fc39c400ff0a55003fc05ac00ff0165003fc239400ff0a9f003fc305c00ff06dd003fc36bc00ff0311003fc0c3400ff069d003fc1aa400ff06f1003fc1b3c00ff07e7003fc1b2c00ff06cd003fc1b1c00ff0a9d003fc378400ff01c5003fc27fc00ff0cdf073e4012e00f6) (ReplayFast.packedGroup 1 0x97039d0025c018c009707db0025c3cb400970f090025c3be40097059f0025c1674009705990025c16940097))))
def a2 : List (Nat × Nat) := [(37,0x3fc1e604f016807c02200e), (49,0x1e604f016807402200e), (98,0xaa80f302f00bc05a01f008803800c004), (126,0x38185c01fe0f304f819009e011), (170,0x23c05e01d807c03a00e), (206,0x10107f83cc0f8060), (240,0x1b141e60ae02f013c07602e016807c02200e), (469,0x171079838010005e02e013c07c03000f804401c00a)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x10f03f040e860742069681d1c0e8c0d2d069581d081a520d4703a3034a41a760d3a06d082e1c1a740d4504d3834e81b3a09a308050268c0d2409a30d8f0268c1a5c09a303a30268c2e1409a30587068040eb609a203ad826980eb609aa03ad875480eb6075a05c3837a8170e0d5205c385ed8170e0db605c3870c81aaa074f03a702e140b16058a0d208376c168c0ddb05a5047241bae1e1206eb82d181bae0b4a06eb861c81bae150e0b4082a9c34d40aa70f1f02a9c37740aa704cf02a9c18dc0aa70c1702a9c35cc0aa706eb02a9c154c0dd902c38161834820b67036902d9416de102605b68301c0d8c0c05064d85428193211e3089f04784238e102608e2847bc1ed416b9077181aa81dc20cb307b9032c419560f6e0654831ec1edc0c7908f582d1835720c330349030c41826073a060882f7c222c0bdd05b983da816e211e7084d05bb41926071e06488476c0d5411ed08e181c7823d2106b035d047941856069206148309c0d8c0c25083181a9823b20ba30363047040916048a05d082f1c0e0c0bc505bb81a4816ea00a7034f0029401c606a60070803cc0d4c00f1007781a9801da009b034d00264013e069a004e8037c13d400dd006d827a801b2011f04f900474036609fe00d8806bc13fc01ad015381bd8054a02bb037f00ae405ce0702017280bac0e0402e901dd81ca807720347038b00d1406560ab2019480cbc0e1c032d01d181c980742012f04fb004b4027e06ba009e80d9c0e3c036500bd81b0802f2036b038f00da4080e07360202807cc0db401f100f381b6803ca01f7036d007d408060736020080ffc0e6c03fd020781cd8081a0413039b0104407ae072e01ea80f1c0e5c03c501e981cb807a206ef07c3041a4004e09b20012800ac0d0400290025826d80092004f04db00134050606ee01408078c0da401e1007581a9801d200e7035300394084e073a0212810ac0e74042905b581ce816d2041f039d0107403de06da00f6807ac0db401e900e181b38038201cb036700724038e06ce00e28073c0d9c01cd00e981b3803a2017f0361005f402ee06c200ba8061c0d840185009d81ae802720147035d00514029606ba00a4805cc0d84017100c181b0803020143035d0050420860736083081c6c0e5c104101e781cb8079a03cb039700f24026e09f6009a804cc0d6c013100b181af802c20167035f0059406ae071a01aa8076c0da401d900eb81b4803aa01df0369007740166069e0058802bc0d3c00ad007d81aa801f200ab034f002a40846073a0210802dc0d3c00b501ad81c7806b2035f038f00d7406c6071e01b080dbc0e3c036d00cb81b18032a019b036300664032606c600c8801fc0d24007d003d81a4800f200730349001c400ee0692003a8102c0e6c0409017f81c1805fa02f3038300bc406060706018080bdc0e0c02f5017d81c1805f20107035500414021e06aa00868042c0d540109008181aa802020cfb04fd033e419ee09ea067a833fc0e6c0cfd0a6d81aa829b20c63083f03184240e0f6a090285e8c0d8c1ac9060f81c78183a0c23038f03084185e06c606168303c0d8c0c0d08e781ce8239a11bb0349046e417c605da05f082f9c1fac0be50bcd83f48354a11af0da3046b4176e0ffe05da82e3c0d8c0b8d08d581aa8235211a303630468416be07060d468152c0d9c054902a981b380aa204c3034f013040abe06d202ae8158c0da40561029b81b180a6a066f039b019b40cd6073603348199c0e6c066502f781c180bda05fb0383017e40bee070602fa8179c0e0405e5031581c680c5205270361014940a5606c20294814bc0d84052d028581ae80a12050f035d014340c9e072e03268192c0e5c0649033981cd80ce2049b0349012640a8606c602a08151c0d8c0545032981cb80ca206470397019140ade06da02b682d6c0e5c0b59056981cb816ba05ff0385017f40b5e06f202d6816fc0df405bd02ab81b380aaa054f03670153409b606a6026c811dc0d0c0475027181a9809c204df0353013740b2606ea02c88132c0d3c04c9026381a78098a0507035d014140a2606ba0288812fc0d3c04bd024b81a48092a049f03490127408d6067e02348160c0dcc0581038982b4832920573036d015c40aee06da02ba815ac0db40569030781c480c1a04ef0355013b409d606aa0274847cc0d8c1885068981a483c02066305a5019840cbe0b4a032e8196c16940659031f82d180c7a064305a3019040cee073a033a819ec0e740679029f81b180a7a063b038f018e40c6e071e031a818cc0e3c0631031781c780c5a05f30383017c40bd6070602f4816ac0ddc05a9024981a380922048f0347012340c4e071a031282cdc166c0d110633841f818ca0c8f036d032340cae065608f88472c0e7411c905df83fc83532074f05df01d34234e06a608d282eec0d340bb90bcb81b38330a0ceb0341033a419ce06820672852cc0da414b1067181a2819c20cdf03450337419b6068a066c8335c0d140cd5066981a2819a21663035f059842cbe06be0b2e8596c0d7c1659093d81cd824f21793035106a142aee06c20aba85e0c0e5c19890bbd81c38350216970387069f41e2606a60788858ac0d2416290b2b81ad82caa164f035b05934199e068206668592c0dec17a90b2381bd82f4a1643034d069642c3e06f60bd0855fc0db417810ab981ad82c921507034d0695427d606aa0c9a84d3c0e2c1a45095b81a88347a122b0351068e421f606be0b228419c0d7c164105ab82d2816aa0ff7037f05e641e6e06fe0bca83b9c0e0c0ff5076181c5834620ebf038b068b4199607160d14832dc0e1c1a25062f81c3834420c53037b05e4416a60b4605a8830fc17d40cb5061b82fa818a20bf705f50317417e60bea061e82f5c168c1ab103af81d7817aa0bd305a7069d416c60b4e0d388293c16841a5104c582d08349a0697034b06a24125e0b4e0d3c821ac0d2c1a6d029d81ac834ca01b703590698401fe0b420d24803dc3cfc00f70f09003dc378400f70a05003dc019400f709c7003dc099c1d79) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x32085e9c0ed41e510b8582fa83c4a16ef088b078342d761aea0e9885a0c0ed41c590b0d84338381a14f704d7067d427fe06920e2284cec0db4192d03b381d9832a2132f036d05864204e107209fe8402c3cec132d07e1879d826720e3b034906c740ec607620e88837ac3c241d0506db872683c220da3059706f5417a606c60a7a82d8c0d940bd1052781b2816c207270393029341316072604c48295c14ac19b504d5826a8338a0d9f0535060e41a5e0e3a07e08114c08a40fc1020b810581f8203db01ed03f040726039207e080c6c06340fc1011b808d81f820233011903f04045e022e07e0808ac04540fc10113808981f820223011103f040436021a07e08085c042c0fc10109808481f82021f) (ReplayFast.packedGroup 2 0x1a2e073a09188213c109c18050447822382ffa0d0b08b1049940fc607e2077881f3c0f9c17f9050d828681a120a5f052f0345423560da20bcc82c1c0d5411ad039986d182352072b058301d140cc6073203308197c0e64065d032d81cc80cb2063f0395018f40c86072a))))
def a3 : List (Nat × Nat) := [(9,0x4201100480140060012006), (10,0x420090028008002400c004), (18,0x43011804c016007001a00a), (19,0x43011804c00e004001a00a), (28,0x4400a00300100044018008), (29,0x4400a0030010004401c008), (30,0x4400a0030010004401c00c), (31,0x4400600200088038018008), (38,0x4580ac03600f005c024006), (39,0x4580ac03600c005c024006), (41,0x4600b00380100064028008), (42,0x4600b0038010006402c008), (43,0x4600b0038010006402c014), (44,0x4600b002000c8058028008), (45,0x46007002000c8058028008), (54,0x46813405a01d007003600a), (55,0x46813405a00f007003600a), (56,0x4700b803c010007402800c), (57,0x4700b803c010007403400c), (58,0x4700b803c0100074034014), (59,0x4700b802000e806802800c), (60,0x47007802000e806802800c), (61,0xba00ff079813c03c01c), (62,0x4780bc03e00f806802c00e), (63,0x3f01f00f5), (64,0x4780bc03e010007c03400e), (65,0x4780bc03e010007c034016), (66,0x4780bc02000f806802c00e), (67,0x47807c02000f806802c00e), (71,0x49014806401a00a004a004), (75,0x49814c06601b00b804e006), (76,0x4980cc036014009c044006), (77,0x49814c06601700a004e006), (78,0x4a00d003801800a4048008), (79,0x4a00d003801800a404c008), (80,0x4a00d00300148098048008), (81,0x4a00d003801800a404c024), (82,0x4a00700300148098048008), (88,0x4a80d403a01600ac04400a), (89,0x4a80d402e01600ac04400a), (92,0x4b00d803c01800b404800c), (93,0x4b00d803c01680a804800c), (94,0x4b00d803c01800b405400c), (95,0x4b00d803001680a804800c), (96,0x4b00d803c01800b4054024), (97,0x4b007803001680a804800c), (100,0x4b80dc03e01800bc05400e), (101,0x4b80dc03e01800bc054026), (102,0x4b807c03001780a804c00e), (107,0x4c816407201d00d8066012), (108,0x4c816407201b00d0066012), (109,0x2d01580a5), (112,0x4d00e803c01c00d4048014), (113,0x4d00e803c01a80c8048014), (114,0x4d00e803801a80c8048014), (115,0x4d00e803c01c00d4064024), (116,0x4d007803801a80c8048014), (117,0x4d80ec03e01b80c804c016), (118,0x4d80ec03e01c00dc04c016), (119,0x4d80ec03e01c00dc064016), (120,0x4d807c03801b80c804c016), (121,0x4e80f403e01d80c805401a), (122,0x4e80f403e01e00ec05401a), (123,0x4e80f403e01e00ec06401a), (124,0x4e80f403e01e00ec06402a), (125,0x4e807c03c01d80c805401a), (132,0x44410003e01e00e0060020), (133,0x46410003e01e00e0060020), (134,0x47410003e01e00e0060020), (135,0x47c10003e01e00e0060020), (136,0x4a410003e01e00e0060020), (137,0x4b410003e01e00e0060020), (138,0x4bc10003e01e00e0060020), (139,0x4d410003e01e00e0060020), (140,0x4dc10003e01e00e0060020), (141,0x4ec10003e01e00e0060020), (160,0x5400e00510270130090010), (169,0x5600f005902b0150090018), (174,0x5700f805d02d015009801c), (185,0x5780c005f02d015809c01e), (186,0x5780fc06002f81680ac04e), (188,0x58010006102e01600a0020), (189,0x58010006102f01600a0020), (190,0x58010006102f01700b0020), (191,0x5800c205e02e01600a0020), (192,0x58010006102f01700b0050), (198,0x58410003e01e00e0060020), (202,0x5a01d00780348198090028), (203,0x5a00f007003481980c8048), (209,0x5b00f806d035019009802c), (213,0x5b80e006f035019809c02e), (214,0x5c010007103601a00a0030), (215,0x5c010007103701a00a0030), (216,0x5c010007103701b00a0030), (217,0x5c00e206e03601a00a0030), (218,0x5c010007103701b00d0030), (219,0x5c010007103701b00d0050), (228,0x5c410003e01e00e0060020), (232,0x5d00f007503901900a8034), (238,0x5d80f007703901980ac036), (241,0x5e010007903a01a00b0038), (242,0x5e010007903b01a00b0038), (243,0x5e010007903b01d00b0038), (244,0x5e010007903b01d00d0038), (245,0x5e010007903b01d00d0058), (246,0x5e410003e01e00e0060020), (255,0x5f010007d03a01b00b803c), (256,0x5f00fa07a03a01b00b803c), (257,0x5f010007d03d01b00b803c), (258,0x5f010007d03d01d00b803c), (259,0x5f010007d03d01d00d803c), (260,0x5f010007d03d01d00d805c), (261,0x5f410003e01e00e0060020), (263,0x5f810007f03b01b80bc03e), (264,0x5f810007f03d01b80bc03e), (265,0x5f810007f03d01d80bc03e), (266,0x5f810007f03d01d80dc03e), (276,0x5fc10003e01e00e0060020), (282,0x18c0a604b0238110087), (285,0x1940aa04d023811808b), (290,0x3ac19e0be05802bc11602e), (291,0x19c0ae04f024011e086), (292,0x19c0ae04f024011e08a), (293,0x1a00b0050024411c088), (294,0x1a00b0050024411c08c), (295,0x1600a00488238118088), (303,0x1b00b80500264128088), (304,0x1b00b8050026412c094), (305,0x1b00a004c8258128088), (306,0x1700a004c8258128088), (310,0x1b80bc050027412808c), (311,0x1b80bc050027413408c), (312,0x1780a004e826812808c), (314,0x1bc0be050027c13408e), (315,0x17c0a004f826812c08e), (321,0x1d00b805802a414c088), (322,0x1d00b80548298148088), (323,0x1d00b805802a414c0a4), (324,0x1700b00548298148088), (329,0x1d80bc05802b414808c), (330,0x1d80bc05802b415408c), (331,0x1d80bc05802b41540a4), (333,0x1dc0be05782a814c08e), (334,0x2b01500a5), (335,0x1dc0be05802bc15408e), (336,0x1dc0b005782a814c08e), (337,0x17c0b005782a814c08e), (338,0x1e80bc05c02d4148094), (339,0x1e80bc05c02d4164094), (340,0x1e80bc05c02d41640a4), (341,0x1780b805a82c8148094), (343,0x1ec0be05c02dc1640a6), (344,0x17c0b805b82c814c096), (346,0x1f40be05e02ec15409a), (347,0x1f40be05e02ec16409a), (348,0x1f40be05e02ec1640aa), (349,0x17c0bc05d82c815409a), (352,0x1d00d8068032418c088), (353,0x6d833c1960c8), (354,0x75833c1960c8), (356,0x1d80dc068033419408c), (362,0x1e00e00688338190090), (363,0x1ec0de06c035c18c096), (367,0x1f40de06e036c19409a), (377,0x1fc0e006f835819c09e), (378,0x2000e106e03601a00a0), (379,0x2000e106f03701a00a0), (380,0x2000e106f03701b00a0), (381,0x1c20de06e03601a00a0), (382,0x2000e106f03701b00d0), (383,0x1ec0ee074039c18c0a6), (387,0x1f40ee07603ac1940aa), (393,0x1fc0f0077839819c0ae), (394,0x1fc0f007783a81cc0ae), (395,0x2000f107703a01a00b0), (396,0x2000f107703b01a00b0), (397,0x1e20ee07603a01a00b0), (398,0x2000f107703b01d00d0), (399,0xfe07b83981ac0b6), (400,0xf807b83981ac0b6), (401,0x2000f907a03a01b00b8), (402,0x2000f907b03a01b00b8), (403,0x2000f907b03d01b00b8), (404,0x2000f907b03d01d00b8), (405,0xfd07583841b60ad), (406,0xfc07d83a81b40ba), (407,0xfe07e03ec1b40ba), (408,0xfe07e03ec1d40ba), (409,0x2000fd07a03b01b80bc), (410,0x2000fd07d03b01b80bc), (411,0x2000fd07d03d01b80bc), (412,0x2000fd07d03d01d80bc), (413,0x2000ff07b03b81bc0be), (414,0x2000ff07d03b81bc0be), (421,0x270130095), (443,0x5f01f807f03e81d00b803b), (452,0x2f407c03d81a80b403a), (454,0x5e010007d03c81d80b0035), (457,0x3e01ea0b4), (458,0xe606b0338190086), (460,0xe106782f813e096), (464,0x19c046), (465,0x19c0c6), (467,0x4f013803c005), (470,0x70018009c005), (471,0x3a083c00e0005), (472,0x3f00f8005), (473,0x3a083f80fc005), (499,0x69b07f03c80fc013), (504,0x5d007f02600fc018), (531,0x5a707002780c001e), (538,0x2d0138095), (547,0x5a707002b80c002e), (587,0x2d81680b3), (610,0x3f01ea0b4), (616,0x56827412208e), (617,0xce4621), (618,0xaa8013), (646,0xe003281800b4056), (659,0x2e816c0b3), (661,0xd62073), (663,0x6c507f01f80e6064), (681,0x1d001d40e6), (692,0x2f008003c81d80ca038), (705,0xe1067827c134096), (717,0xe606c831c10c046), (724,0xfe07c03dc1cc0d6), (725,0xfe07e03ec1d40da), (726,0x2f008003c81d80aa038), (727,0x2000e106f037019e0a0), (728,0x2e81680b3), (729,0x9d04d817c0ba05802bc11c07a03b00f807803b01c00dc06402e), (730,0x5f810007f03d01d809e03e), (731,0x12e05701c80dc06401d80dc06002f011004801c004), (732,0x8c02600b003800f8064022007), (733,0x44009e0300100044018008), (737,0x19c817403a), (739,0x1ce0c705f02c015e08e), (744,0x4b80dc06b01f00bc05a00e), (749,0x1f40bb05902bc13408b), (750,0xd604f026012e086), (751,0x100070835c19e099), (753,0x4001c20de06d834019a0a0), (756,0x2ec15e0ad), (757,0x7f83ec1ee0cb), (759,0x8003c41d60d005f02bc11c02e), (760,0x2000ff075836c19e0be), (761,0x1fe0fd075837819e0be), (764,0x2aa013c05e00f), (765,0x2aa013c02200f), (769,0x1d80dc05702780f807003701800bc04c007), (771,0x25c06e01f00c005e023), (772,0xbf02000fe06e02b813c07c037), (775,0x2000f107703a019a0b0), (776,0x2e007103701940a0030), (777,0x4b80ce04701f00c005e00e), (778,0x440092047018008002200e), (779,0x25c03e01800bc04600e), (780,0x880140060029010004401c007), (781,0x2aa00bc02200f), (783,0x2aa013c03e00f), (788,0xf807003641ac0c8), (791,0xf807483981900a8), (792,0x1e20e106c035c19e0a0), (793,0xf107083701ae0a0), (798,0xb002000fa06102f013c03a011), (803,0xf305f02f017609a), (804,0x5c019e080038819409e030), (806,0x13c080030815c0a003e010007c03200e), (810,0xb0038010006102f017009e011), (812,0x8e02700b803c0168074034011), (813,0xf007483981900a8), (818,0xfc07803b41d40ac), (819,0xc80540260120089), (820,0xcc056024011a08a), (821,0xcc056027012008d), (822,0xac04e024011a08a), (823,0xcc04e024011a08a), (824,0xcc056027011a08a), (825,0xc804c0240112086), (826,0xc80540260112086), (829,0x23405a01d007803600a), (830,0x25406a01d00b805600a), (831,0x2f808003e81e80aa03c), (834,0xfd07c83b01b80b5), (836,0x2200500088038018008), (837,0x17e03f81cc0dc05e), (842,0x9c046), (843,0x86040011807c03c01c00c004c02000b0038010007), (846,0x19c816c036), (849,0x18c04e), (871,0xd62013), (872,0x3fc1be0d7), (877,0x3cc1be0a1), (885,0x8003fc1e60be), (886,0x7f83cc1dc0de), (890,0x3f019c07c), (910,0x6782b4140091), (943,0xfc07683a81980ac), (944,0xfc07803b41980ac), (952,0xee06f02f81600af050027c11c02e), (953,0xe106f03601a00b1), (964,0xdc04e826812808c), (973,0xfc070037419809c), (1008,0x7e83cc1b80bb), (1021,0xfc07003741b409c), (1026,0x7e83cc1d80bb), (1033,0x7e83cc1c209d), (1040,0x5f010007d03d01e40d8035), (1048,0x4700b803b010007c03a00c), (1049,0xba05702b015608a), (1050,0x4a00d003701800a404c024), (1086,0xea05d02b015608a), (1128,0x1dc0e705f02bc15208e), (1129,0xcd0588274134094), (1130,0x10007f83b81ae0bb), (1134,0x2200f00540080022005), (1136,0x5c010007f03881b009e011), (1137,0x15c08003700f006e03001780a8052020), (1138,0xff07d03d81dc0de), (1139,0x1fe0fa077039c1bc0b7), (1142,0x4780fe04f00f806802200e), (1144,0x13c09c04081780b801f00e806801c00c), (1145,0x5e01f007f03c81a00b0037), (1146,0x8003ec1ee0f1070837819e0a0), (1147,0x55408802400a003000e806402200e), (1148,0x25c06e01780a804c00e), (1153,0x220050014806402200e), (1162,0xda05d027013608a), (1182,0xfd07d03d01d80dc), (1197,0xda04f027013608a), (1227,0x7982ec13e09d), (1230,0x7982ec14209a), (1235,0xfc07803b41d40cc), (1274,0xde04f826812c08e), (1279,0x80833c15a091), (1324,0xf605b82c814c096), (1334,0x23c05e01d807c03a00e), (1341,0x66027009c013), (1345,0xd605b027812e086), (1372,0xe605b02a014e086), (1373,0xec05682a814808c), (1375,0xfa05d82c815409a), (1414,0x78833c132091), (1415,0xe006c8358190098), (1418,0xd00488238118088), (1424,0xd605b0278130097), (1425,0xf806c8358190098), (1426,0xf807003641ac098), (1427,0xe605b02b814e086), (1429,0xb605702a014e086), (1430,0xea05d02b815608a), (1431,0xea05d02b81580ab), (1432,0xea05702b015608a), (1440,0x2e803cc120010), (1445,0xf807803a41cc0c8), (1454,0x80833c122088), (1467,0x7f83c419c0af), (1474,0x2aa007c02200f), (1502,0xf807803a41cc0a8), (1504,0xf907b03d01d00d8), (1508,0xda05d027813809b), (1509,0xf405a82c8148094), (1512,0x1e40ee05f02bc15208e), (1513,0x2aa83cc120010)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x92886a9c1a4c1af9091f86d18247a1a9b036306bc4300606c60c00833bc203c0ced097981aa825e20cc3080f0330423de069208f683b8c0d8c0ee1013f809f83c9a1a9707bf07874351e0fae0ef086a2c0d541da10d43830583ab21a83081d0746434fe06da0e68869ec0dc41cbd0d3b86ad839621a7307db079e43156071e0c548647c0d0c191d0ca784628329a199707ff0665431f606c60c7c82cac16541c090d3782cf838a21a6b0353070d432ae073a0caa866ec0d5419b90d3383f38383217770f09070e42d5616aa069485a4c0e7416910b6581b082d92175f036105d742e5606c20b9485dbc2274176d0b7186d182dc21747038f05dd42e7e17460694859ec368c16790b39854282e7a15d708af06fb42ad60f960ab48561c0d0c15d50abd81c782af20a730539056142b4e073a0ad284e9c1ed413a50a6583f983762138b013904e24221e110e0a6484f3c1ecc13cd0a43843482ce2146707b70521428be06d20a3280b2c0594145d09df81cd8277a13d7039b04f5429460c160a508537c0e7414dd09d781ce8275a1a63038306db4259e073a096684d2c0e741349094f81aa8253a127f0f03049f426b6069209ac84a5c04e41295099b81cd8266a1a5b035306ce425ce0fc609728695c368c1b25094384458250a12c3038f04b04264e073a099284aec0d3c12b9096386ad8362a126f034f04b14249e071e092683c6c1f6c0f19091d8018824da0eeb07dd03ba400de006e091c83c5c1f640f15092583eb82492124307d70490434a6071e0d8683a7c20e41afd074d81aa835ea0e5b0343039641cae0686072a8397c0d0c0e5d072781a181c9a0e630343039841d0e06ea074283a0c0dd40e81073f81ba81cfa0e7b0375039e41ce606ea073881bec0df40e9d074b81be81d320e4b033f039241c8e067e07228390c0cfc0e41071b819f81c6a06f3037903a541d2606f2074883a3c0de40e8d073781b981cda0e6b0373039a41a4e10720692839dc0dd40e75073381b981cca0e530343039441c7e067e071e8693c0e0c1ad106518430819420cb308c7032c4195607060654832ec203c0cb9062d840c818b20c7b07bf031e423d6107e08f4830cc1f440c3106098427818220bdf036302f7404b6025a069482dcc0d3c0b710d2586ba83c5a1a470857077e4347e06ba0eee868ec0e3c1dd10d19876e83c221a2f07c707534345607060e7e8689c17d41cc10d0b81f08390a19ef059d0685432c606aa0cb08643c0e0c190d0cd983fc83842188b07f506224334e103a0cd88626c13d418990c63809c8318a198303550660432e607060cf6865bc0db419710c8b81b6832da191303490645430fe06aa0c3e862bc0e3c191108ad84568315a06cf03670669430be1a9e0c2e8683c0e3c1a0d0c79863c83c22190b03490642434461a9e0e208686c1fe41c250c6f83eb831ba19bf038f066f430a60f660c28861ac205c18690d0983f58389219d307e7067442d7e06c60b5e85d0c0e6c17410b6186d182d821a03036306fd42d8e06c20b6285d8c0d8417610b9d81cd82e721787039d05e142e0617020f0885d4c2aa417510b3b83e382cea15330817054c42b8e06d20ae28559c0e6c15650a9d81b182a7219030d630640433fe1aea0df4867dc35d41be50acd81aa82b3215f70353057d42a0607060a80857bc1f2415ed0aed83ff82bb213d308b104f4433ae0dd60dda852ec207414b90ce386e280e8a144f03610513427c6073609f0866dc36f4074509cd81a48273214d703490535433161b6a03a28641c219c1b650a7781b1829da18bb0da306d542bbe06920da484bac0e3c12e9096f83f1825ba12d307e704b44267e0fd6099e84d1c0e6c1345094981a48252212b3036904ac4263e071e098e84cac0e0c13290987844e8261a136308a306cd42646107e099084abc0d7412ad02ef81778365a12e307e704b84260606aa09b0849dc0d8c15dd093181b1824ea121f034906c642426073609808483c0d3c1261078182ad81e020f33002303cc41e0e06ba07828479c0e3c1b0908ef81c78360a0edb034303b641e86071e07a083cbc0d8c0f2d08ed8738831720d0f0355034341a060a7206808470c0e3c1e3108d986d18320a1063039d048742086072e08f282b5c0d541211056783ed8241a0acb003104764156610c208e0829bc0e7411dd050f844f820c206cb0167046c4091606c602448026c13cc0099004f82798013a00df03510037401b606a2006c8047c1374011d00d981b28036201af056b006b4054e0a6e015280aec14e402b901dd82b3807720347055b00d140656070e019480cbc1564032d01d182b28074209b3050f034a4025e06b6009681bbc0e6c06ed001381a08004a002b04d9000a40096068a00248013c0d14004d02d3816980e8a0f8b07c5041040e360f8a038c804dc0d6c01350099827d80262016304fd0058402ce09fa00b280fec0d5403f900df83fa8037a198700350791432a6071e0f1a8652c0e7c1dc50c9d841f83b7a1937035507674326610720ec481f1c0f8c1d510c9783ff83a1a192b0353073c4324e1e7e0e408633c38f4074504c18260838ba18870d0d01d1430ee06aa0c9c861cc099c18750c37864a83c22185b0dfd067f43096071e0d0885c4c2e2419250c1d844f83262182704c106164300e0fee0e1485ffc0d24186d0bfd82d28389a17b706eb070042e5e06aa0b9685d6c169417590b19841d837e215f30d75057c42b761ac20b18854dc0e7415b902ed817682a6a15e307d7057842f6606920de685eac35d41bc909bd81a9826f2143f0801050f428d60b320dcc84f7c35841b9509dd81b18371a11bf08df060942706098609dc8211c108c138109ed825b827b2136f043f04f7426d610be0a3481e7c0f3c13690477823b826da13c304cb04f0426e6097209b88507c1544141d09c784e383c221367035504d942f361b5203a284c1c0d241b4d096b841b825aa12a7036304a94254606c6095084a6c16541b29093381aa836421233036304c14235e1aea094c83bcc0e3c1b11) (ReplayFast.packedGroup 3 0xc8d80b08339a189f07e906274312e07060c8c860fc1e8c18950bb981cf83282176b0383060f42e4e10220bb885c3c228417690b3f81b082e1a03eb01f5059f42dce027a0eb885a7c0e3c169d0b45830582d12168f060b05a342d0e10c20b72858fc04f41725039781cb82d0a151f0a55054742b9e06c60ae6858bc0e74163d0af583e882bd2156f039b055b42bce0fae0af28557c1f5c162d013b809d82aba13b7081d04ed4278e0f6e09e286b1c1bac1b9d0d5d83db83722148b07b705224272e073a09ca8503c0e0c140d0989870f8367a12bf039d04c4404e60272095e86acc0d8c1b3109af809e826ba13330f0304cc426a60f6609a883cec0d540f39093583ed824d2125f07dd0497424a60fba))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x36d0733433f602e20e368673c29541c610ccd840e8333218670c33034a4308606ba0c208670c157419f90c53852a8314a193f0361064f432b606860cac8650c0e1419c1) (ReplayFast.packedGroup 0 0x5cb83db8172a0a6705330785435ee073a0ee486bcc3cb41d950d69809e83ac21acb))))
def a4 : List (Nat × Nat) := [(9,0x2100480140060012006), (10,0x2100480140040012006), (18,0x21804c016007001a00a), (19,0x21804c00e004001a00a), (27,0x4b80fe04f01800bc05a00b), (38,0x22c05601b007802e006), (39,0x22c05601b006002e006), (54,0x23405a01d007003600a), (55,0x23405a00f007003600a), (71,0x2480a403200d0050025), (75,0x24c06601b00b804e006), (76,0x24c06601b00a004e006), (77,0x24c06601700a004e006), (88,0x25406a01d00b005600a), (89,0x25406a01700b005600a), (107,0x2640b201d00d8066012), (108,0x26407201b00d0066012), (111,0x100070837019e09f), (150,0x5380dc05e028012808c00e), (156,0xb001c40c204f026808003e01d), (157,0xb001c40c205e027813405e011), (159,0x1e40c205702680b402200e), (169,0x2b007802c8158090018), (174,0x2b807c02e816809801c), (178,0x4780c204f01f007c02c007), (202,0x2d00780348198090028), (203,0x2d007803801a40cc048), (209,0x2d807c03681a809802c), (232,0x2e807803a81900a8034), (238,0x2ec07803b81980ac036), (250,0x9d02e80fa05b01f00ec05401f), (254,0xe106782f813e09a), (290,0x1d60cf05f02c015e08b), (361,0x1dc0de068032818c08e), (374,0xff078836c19e0bb), (375,0x2000ff075035c19e0be), (434,0x2fc07f03b01b80c201f), (435,0x26805501e00e006a024), (443,0x2f807f03e81d00b803b), (444,0x5840ec05e02c015c08c016), (446,0x5840f405e02e016c09401a), (454,0x2f007d03c81d80b0035), (459,0xbc02000fe079034015c08e038), (487,0x74107802400e0010), (497,0xf30700180014006), (529,0x74107e02700f801c), (571,0x74107802b00e002c), (608,0x6ed07c03c00f0070), (620,0x28c06602b0138090006), (647,0x23805c01d807c03a00c), (665,0x3501980c805b027013004400a), (667,0x2fc07f03b01b80bc03d), (668,0x2000c205502800f003a01a), (684,0x2e007f03881b009e011), (690,0x23c07f027807c034011), (691,0x2200500168074022007), (693,0x1bc0cf057828013e09a), (714,0x3841bc0db0680320140098), (732,0x4600b003800f8064022007), (741,0xe004001840bc05c02800c0022005), (759,0x4001e20eb06802f815e08e), (772,0x5f810007f037015c09e037), (780,0x4400a0029010004401c007), (790,0x4600ae03801a8074032008), (798,0x5800fa06102f013c03a011), (808,0x5c00fe071034013c060011), (810,0x58010006102f017009e011), (812,0x47013805c0168074034011), (814,0x4b80fe04f01800bc05400e), (816,0x9701fc09e03b01800bc05a00e), (827,0x9701fc09e03001780b401c00b), (832,0x2b807c03001740b404c), (835,0x18e0be050027c134087), (841,0x3f41c20de0680334140060), (909,0x47c08c02600b0038010007), (911,0x44408c02600b0038010007), (912,0x4bc08c02600b0038010007), (913,0x5fc08c02600b0038010007), (914,0x4a408c02600b0038010007), (915,0x47c09402a00d003801800b), (916,0x44409402a00d003801800b), (917,0x4bc09402a00d003801800b), (918,0x4b409402a00d003801800b), (919,0x58409402a00d003801800b), (920,0x5c409402a00d003801800b), (921,0x4440d0058028012408c008), (922,0x5840d0058028012408c008), (923,0x5c40d0058028012408c008), (924,0x47c0d805c028013409400c), (925,0x4440d805c028013409400c), (926,0x4740d805c028013409400c), (927,0x5840d805c028013409400c), (928,0x5f40d805c028013409400c), (929,0x5c40d805c028013409400c), (931,0x47c0ec05e02c015c08c016), (932,0x5fc0ec05e02c015c08c016), (933,0x47c0f405e02e016c09401a), (934,0x3c81e20cf057828013e02e), (935,0x3f41e40e106f0340140060), (950,0x1b60cf055027c11808b), (952,0x77037817c0b0057828013e08e), (954,0x4b00d604d01e00bc05a00c), (956,0xfd07903c419e0b0), (960,0x2d807c03801b40d404c), (961,0x1ce0b805802a4148088), (965,0x1e807603201780b404c00e), (966,0x1700a002d00e806802200e), (971,0x1dc0be05782b411c08b), (972,0x25806b02680bc05a01d), (974,0x8f01780b604f017808003e01d), (976,0x1e20ee076038419e0b0), (994,0x2f807d03d01e40d8035), (1040,0x2f007f03c81a00b0037), (1048,0x2fc07f03d01d80dc05e), (1091,0x4780c205e01d807c01c00b), (1110,0x1c20cf056828012208b), (1131,0xf1067828012208c), (1132,0x1e40cf05d828013e01e), (1135,0xe1050808803c010), (1136,0x1fa0f1068033c19a0af), (1142,0xd8a0fe032017c09e01f), (1143,0x2000f1075833c19a0b0), (1145,0x2000f107703b019e0b0), (1146,0x3ec1ee0f1070837819e0a0), (1147,0x2aa04400a003000e806402200e), (1155,0x1b00c90548280132094), (1156,0x2f808003e81cc0b801d), (1159,0x1a00c9056828012208e), (1164,0xee05782a814c0a1), (1166,0x4780fe05b027807c03a011), (1167,0x78837819e0af050027c05c01e), (1168,0x5c00fe071037014009a02d), (1170,0x5c00fe071028013c09a02d), (1171,0x5c00fe0710338140092030), (1172,0x2aa04b80fe06701780b401c004), (1175,0x2aa04b80dc04f01d80bc05a004), (1176,0x1d60be05782b414c08e), (1177,0x101079033c13e09a), (1178,0x8003f81e40a002780b403a011), (1179,0xf005201d00c804c018008), (1181,0x1dc0bb05802bc11c08b), (1183,0x1550220050017808002200c), (1185,0x3c41d60d0057829811c02e), (1188,0x18e0b00500244118087), (1189,0x5800e206102e016c09e020), (1190,0x101070835c19809c), (1191,0x4780bc02f010007c03400e), (1192,0xeb057829814208e), (1193,0xeb05e82bc14c08e), (1195,0x1920c705c02c01520a6), (1196,0x26c07601f00dc04c013), (1198,0xf007001d00c804c018008), (1199,0x3f81e80e206e02f00bc04c00e), (1200,0x5c00f2071037019c0a0030), (1201,0x3c41c20cf064824409e010), (1203,0x5f80fe07a03b01c409e02f), (1204,0x1fe0fa07b03c41c20cf), (1205,0xfd07d03d01e20ad), (1207,0x1fe0f107583781b60be), (1208,0x1fe0f307083781b00d0), (1209,0x3fc1e20eb07403781b60d0), (1210,0x2000f107583a01a00b0), (1212,0x2f017007602000f807401c00c), (1216,0x1bc0bb050027c12c08b), (1217,0xcf058028012208c), (1219,0x2c007f030813c09a01d), (1220,0x2fc15f81c20cf06481c4062004), (1223,0x2000f1076034019e0af), (1224,0xed60f30788384192078), (1225,0x5f810007f03c819c0bc03e), (1226,0x2000e106e033c13e070), (1228,0x2aa04400a004f018008002200c), (1229,0x5f00fa07a03881b00b803c), (1231,0x1fe0fd07603ac1b80ad), (1233,0x2000fd07d03b01b80bb), (1234,0x5f810007f03d017809e02f), (1236,0x3f81c40a004f00f806802200c), (1238,0x4400e2050010004401c00c), (1239,0x2aa04400e204f0100044018004), (1240,0x2000f2078833c1920a9), (1241,0x10106f027c12c08b), (1242,0x17003881940c2011), (1243,0x74107e02780f801e), (1244,0x74107f03800fc060), (1246,0x5a02b013404401d), (1248,0x73f07e03c00f8070), (1250,0x5800e206102e013c04001f), (1251,0x10007f83cc13e04f), (1253,0xb882000fe06e02d813c03e011), (1254,0x1a00cf058027c122088), (1257,0x155022004f02680c0032011), (1259,0x5f810007f03701780b603b), (1261,0x3b0178070037010007c02600e), (1262,0xf206782f815e0ad), (1263,0x4001fa0f107583701b609d), (1264,0x73f07f03f00fc07c), (1265,0x6781c40c205c027813405a011), (1267,0x1c40c204f02680bc03e011), (1268,0x1fa0f9074036016a078), (1269,0x4001fe0fd076036c17809d), (1270,0x74107e03800f8060), (1271,0xf206782f815e0a9), (1272,0x2f808003e81cc0d805c), (1283,0xb001840b6058028013c04001d), (1287,0x74237683800c0023), (1295,0xf305d82dc14c09a), (1299,0x1d80eb05d82c015a08c), (1303,0x4d80fe07901f00dc04c016), (1305,0x2000e2065030804401c008), (1306,0x100070836c19e09d), (1313,0x37817c09f04e826411c01e), (1314,0x8802400e2061018004401c008), (1320,0x5c010007102480c005e009), (1326,0x26c037019009803e019), (1330,0x4001e40e106b833c12208d), (1333,0x1c20c906382c012208e), (1335,0x5f80fe07a038817809e03e), (1339,0x18e0be05802bc154087), (1344,0x2000e106d83601a00a0), (1351,0x8882000c205702800f803e00e), (1356,0x23c05701f007c03200e), (1357,0xff07b03ac1bc0ab), (1358,0x25c06e01d80bc05a00e), (1367,0x9602b00e206b01e00bc05a00c), (1369,0x2f808003e81940b803c), (1370,0x4a015006801a80b4052008), (1371,0x4001fc0fa07302f017007c01d), (1374,0x5c010007d03881b80a002d), (1377,0x3281760aa04e824411c08b), (1382,0x1ae0c705f028013e09a), (1385,0x5f810007f03d018409e02f), (1390,0xeb06782bc14208b), (1393,0x26c03e01c00dc04c013), (1395,0x3700f807803001780b404600c), (1397,0x34015a0a9050024411c010), (1398,0x1f40db05e02ec15e08b), (1399,0x1e40cf05f02c013e091), (1400,0x12c03e81c405a023), (1401,0x3881b80d805001f00bc05a023), (1402,0x2aa04400a004d014808002200e), (1403,0x2e007903881b00a0029), (1404,0xe106782c012208c), (1405,0x1b80d004e8244116088), (1419,0xbf01fc0f207602f013c07c02f), (1420,0xf907883b819e0a9), (1423,0x3f81c40c204f024808002200e), (1436,0x58010006102b8140092020), (1437,0x2c0079030815c0a0020), (1438,0x3fc1f40ee06782f815e09f), (1439,0x9601b007803b01800bc05a00c), (1441,0x4f01fc0e2068027807c034011), (1442,0x8881c40dc06102f0124060020), (1443,0x3881b80c205e024808002200e), (1444,0x5f80fe07a03881840b602f), (1447,0x4001f40e206502e0140078030), (1450,0x5380f606e02d814008c00e), (1455,0x25c06e01800bc04600e), (1456,0x1c20cf05f028013e096), (1457,0x25806c01e00c005a023), (1458,0x1b007602f016809804800e), (1464,0x3841b80d0067827c13a099), (1465,0x3881840bc05c027804401c00c), (1472,0xd340f3027811c044007), (1475,0x7883b81ce0d006682b4152070), (1476,0xd00548280122087), (1481,0x9702b80dc03b01800bc01c00b), (1482,0x4b00d803001680a803a00c), (1483,0xf206782c413e09a), (1486,0x2000fd07603ac1b80bb), (1487,0x5380f606b02f014008c00e), (1488,0x2000fd07d037019a0ad), (1489,0x5c010007103701b009e011), (1492,0x2c00800308178092019), (1494,0xfc07d83a81b40ba), (1495,0x4b00d803c01800b403600b), (1496,0x25806c01e00c005a005), (1498,0x3881b80c205e024811c060020), (1499,0x58010006102d813c09201d), (1500,0x3b59bbc1e20eb06d82f010207f), (1501,0x33814006000f0070030005), (1505,0x2000ff07b03ac1bc0be), (1510,0xee06f032818c091), (1514,0xcf058028013a091), (1516,0xcf0660244118087), (1517,0x10007f83e819e0be), (1534,0x10007f83ec19e0bb), (1535,0xcf0668274122088), (1536,0x2d383b817c0af0550238050022), (1537,0xf2070833c16209d), (1545,0x73f07c03c00f0070), (1550,0x5e01d807c03a005), (1551,0x4001840bc05501f007c02c00e), (1552,0x38813c092038014809803e011), (1554,0xf2078833c1520a1), (1556,0x22004f02680b403e011), (1558,0xff079031c13e091), (1559,0x1c20cf05782ac14e091), (1561,0xa701c40d605e028011801c00b), (1562,0x23005702480a403e019), (1563,0x57e07982b4140091), (1564,0xde057827c13a08b), (1565,0xde04f825811a08b), (1567,0x1bc0c705f028013e087), (1569,0xf2078832818c09f), (1570,0x1e40e105f027c12c08e), (1573,0x7f83c81c20cd063828013a091), (1574,0x23407d02d00f403600a), (1575,0x7f83b81b60bb057823811602e), (1577,0x4001fc0f206e030815c0a001f), (1578,0x5c010007903881b80a0029), (1579,0x2000f107703ac19a091), (1582,0x1e40cf05f027c12c091), (1585,0x2c0071030815c09e019), (1587,0x4061ee832818c04f), (1591,0x2e007d03881b80d002d), (1596,0xafc0f305802b4140010), (1598,0x4b80e206e01f00bc05400e), (1600,0x1e40cf05f027c13a01e), (1601,0x1ae0cf0580264122010), (1602,0x1920c7058028012208c), (1603,0x1c20dc06b834018e0a0), (1604,0x1a00c70580280122087), (1605,0x27403e01e00ec054013), (1606,0xb881fc0ec06e030816c0a0020), (1607,0x36c19a0aa04d024411c08b), (1609,0xf304f013c02200f), (1610,0xed06682fc13a09a), (1611,0xf206782ec1600af), (1612,0xfd07983c41c20cd), (1613,0xde05b827c13a08e), (1614,0xf1070833c19a091), (1615,0x3b584b01da0eb06680c005a005), (1616,0xb881d80e206e0338118052026), (1618,0x69b079833410207f), (1619,0x18801f40bb05b826807a01d), (1620,0xfd07983c41dc0ec), (1621,0x5f80fe07603881b80bc03e), (1622,0x7d03b41b60cf06682a813408b), (1624,0x1bc0bb04f825812208e), (1627,0x27407a01e00ec054013), (1628,0x2000e106e035c1a00c7), (1632,0x1bc09f04e8258122086), (1633,0xf304800bc03e00f), (1634,0x2000ff06b831817c091), (1637,0x3b81760b7057824411c02e), (1638,0x5b0178070037013008003e013), (1641,0x23c05e01b807c03200e), (1644,0x1e40e106782c4132060), (1645,0x2000ff06b834018c09f), (1646,0x47809e03e010007c034016), (1647,0x2e007d03881b80a002d), (1648,0x7f03c01680ae032813c078013), (1649,0x1e40f106f032818c08e), (1651,0x3f81e40b0057023007c03200e), (1652,0x1fe0e106d834019a0a0), (1653,0x2000ff07b037819e0be), (1659,0xe060e7066831c142070), (1661,0x1e20cf0500274122010), (1662,0x3f81e40ae04f024807c03200e), (1663,0x19e0af0500274122010), (1664,0x1e40f106f033c15e0a1), (1667,0x1f20f2078833c19a0a1), (1668,0x1fe0fd07883781ae0cf), (1669,0x1e60ba043013809803a), (1670,0x2000f2070833c132060), (1672,0x19e0c90500244058028), (1673,0x13c04f017808802400f), (1674,0x2000f9079038419e0a0), (1675,0x2c0079030815c0a0011), (1676,0x2020f30788334122010), (1678,0x1fe0f1076034019e0b0), (1679,0x25006501800a404c008), (1681,0x19a0bf0488238110010), (1682,0x1e20cf066828012208b), (1683,0x4001e40e106e034014009f), (1684,0x4001fa0f2078834019e0b0), (1685,0x3c819e0be050027c13401e), (1686,0x3800ac04d011008003a00c), (1688,0x4001c20de06d834018e0a0), (1689,0x3fc1e40e106b833c162060), (1690,0x3c818e0ad04e824408e010), (1691,0x3e81e20eb06783341940aa), (1692,0x2700a002d00e804c02200e), (1693,0x3c81e20ee06782bc14208e), (1694,0x17e41dc0cf05802780fe03f), (1695,0x4e80fe07d01f00ec06401a), (1696,0x17806e032013007c03200e), (1697,0x1c40dc06102f012402200e), (1698,0x3c41c20cf057828013e02e), (1699,0x4b015807103580ec05a024), (1701,0x5800fa06102f016c0a0011), (1702,0x7903c41ac0ce06402bc13e08e), (1705,0x8003f41e40e106f0340140060), (1708,0x79039c1bc0d006782f81600af), (1710,0x2d3033c1600a004882380c2021), (1713,0x8003fc1b60d0067832417c08e), (1714,0x3700f807803b01800bc04601a), (1716,0x3881b80c205b027812402200e), (1724,0x36285f81e607f03e81900bc03e), (1725,0x4001fc0dc05b01d808003e00e)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa9f0118c2c1404630e650118c133c046306a90118c31cc046306570118c08c40a1302eb0284c35b40a130c710284c360c0a130d870284c1b1c0a130bf70284c36140a1300d30284c07140a1302230284c23ec0a130d790284c37bc0a1305050284c14240ab7055b02aec15740c030601076643616195e0d858365836160da60d8587328361617e60d85879f836161e5a0d8586328361617c60d8584cb836161b0a0d89837e835c21b0f0f0906c3c368c1b0f02eb06c3c35541b0f0de106c3c38ec1b0f0b7106c3c290c1b0f02e306c3c21041b0f0d2106c3c0b6c0bc90d858796836160d960d8586328361617f60d8585f183616132e041c86c1c3c241b070da306c1c0bac1b070f2d06c1c3be41b07036306c1c35141b07085906c1c37bc1b070cdf06c1c08bc1b070d7906c1c10041b070a43020e435b61e120d6d86aa835b610720d6d8409835b60d260d6d82f2835b607d60d6d816d83482199f059f0667c1674199f0d810667c1b8c199f0f2d0667c3be4199f08fb0667c2484199f05590667c1b94199f019b0667c204c199f0d6f0667c3a7416110231854f808c60b32023182cb808c6158a02318369808c6160a02318267808c618e60231832b808c61e12023183db808c60d52023186aa808c61cca023183da808c61106023181ab808c600c6023183ed808c606c20231879f808c60b3e023182ce808c6087602318204808c6140a023182ea808c6180a023181f6808c61b0202318409808c60d8e02318638808c61af202318111808c6045e023181188333e11f60ccf83788333e107e0ccf816e8333e1c720ccf85fd8333e11160ccf84c78333e061e0ccf818b8333e0ebe0ccf82c08333e05c60ccf83178333e05ea0ccf845e8333e107e0ccf816e8333e1e120ccf86aa8333e0b4e0ccf82ce8333e0b460ccf81bd8333e05b60ccf86908333e1dee0ccf85438333e12ee0ccf81c38333e0c5e0ccf84108333e08660ccf84468333e04f602ae85fdc2a7c17f7059905fdc165c17f706d305fdc2c1417f704cf05fdc31cc17f7065705fdc225417f7088305fdc3cb417f70ef905fdc167c17f7059d05fdc2fdc17f70e5705fdc17441add02dd82d080b760b4602dd845980b7605ba03268562c018c158b0f3f0562c3cb4158b0f090562c3be4158b05a10562c1664158b05a50562c168c158b05970562c01ec158b06c70562c1b2c158b04d30562c1b4c158b0a9f0562c2c14158b0e650562c133c158b0ac505fdc271c17f706eb05fdc10ec17f7040905fdc175417f70be105fdc10dc17f70c0505fdc1e9c17f707e905fdc1fbc17f706c305fdc1e1c17f70be305fdc319417f700cf05fdc071417f70bf905fdc225417f707b705fdc1aa417f70d5505fdc25a417f702e905fdc204c17f70f1105fdc0ca41d6d0bf983ed82fe606920bf9877c82fe613320bf9866882fe6002e0bf9801082fe60b7e0bf9861382fe6000a0bf982c083b82158b04cf0562c3cb4158b0ef90562c1664158b05970562c0e7c158b07e70562c1fac158b07ed0562c1f8c158b06a90562c31c4158b0e390562c37bc158b07b70562c2af4158b01cd0562c2cec158b0ac5036f41b6617f60d6c836ac2fe41ad906c58362835b2099b04cd036c41a9e0d4e06d48613c13340da9081d840e8333a0c17060b06134290614820694858ec0e74163905b381b1816ca16cf0361074242c4616220b66834bc0cfc0d2d0d7f81ce8395219cb035507194328e071e0ca28548c0d2419c90a8d81ce82a4202ef017705464293614aa0a4c84fec0e6c13f90a1581aa82852026b013506ea4286e0f660a1a851fc2a14147d065383db8194a0b6f0b5f02db4355e06aa0e4e866ac1f2c1c150cbd81a4832f219230353064843146073a0c508659c0db419650bc58407837fa1557039d05e242a8e06920aaa852dc0e3c1545016b80b58296a1817062306eb4292e10be0a4a8518c0d741461097d86ab8370212cb035504b241dee071e097c83a8c13cc0ef5074581cf8302a0cc7037503a240e16070a07508322c1f740cc5054182a0819120c5703830315418ee071e063a82fec0d0c0bf905ff81a1817fa18c308510736418160c0a0e528406c203418c10c6981aa8335218b7038f06344316606aa0c5a861ec0d5418b10c2b8283830aa178f0355061e42d5e06c60b5685cdc1f34178d0137809b82e6a171b035505c642e4607060b9085a8c0e3c16a10b9981c782e621757085d05d542dbe06aa0b6e8545c0e7415150ae583e382b921453081106f44285e06c60a2882b1c158c142d0a1381c18284a1423038305084297e10320a5e84f2c14241ba501a580d282792144b080d0512435f6071e0dba8533c0d8414cd09ab81c78368212f7035304bd425160f6e094484d0c0e741355093981c7824e21223039d04d041e460f6607908486c0e741221064381ce824320c6b07cb031a419060f6e06428310c1edc0c81060383ee81882012b00950301423ae071e08ea82ebc15040bad0d0f844583d12197f07c30760432d60f6e0e8a8624c20441cd50c2380b8832fa177f07db062442e9e0f6e0d0e85b5c0d5419690b5b83ed8308a16b307b905ad406a603520bbe85a9c0d5416b10aff83ee82daa15bf038f05a942aa610920ba68553c2aa4154d0ac181cd82b7a156303630560404ce02660ab08544c1f2415110ac783e082b1a154b0363055242b5e073a0afe8567c0e3c159d01a780d382b5a1527081d0549428b6102e0a2c851dc0694147509c3844f8270a13ef003304fb429fe103a0dbe8500c17d414fd09cf80b68273a13a3016d04e8404f6027a0a00851ec2a1414790a6981ce829a218230f2f06084251e071e09468607c167c181d0b37842282cda181b05990606424ae0fb6092a83cfc0e3c0f3d092d83ed824b2181307db06044301e073a0c0683b7c182c0edd068383ee81a0a0d2305f503484242e0fa2090a8325c3c0c0c95064f87818193a1acf035506b34193606aa064c8306c21740c1908f181aa823c21393037504e4423a60fb608e88471c0d8c11c5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xde100b7c265c02df05c300b7c3c2402df0da300b7c1ed402df0e3b00b7c226402df089700b7c225402df088300b7c0d5c02df036100b7c3cb402df0ef900b7c0e6c02df01f300b7c33d402df064500b7c089402df022700b7c08ac02df022f00b7c121402df08fb00b7c216402df0b7d00b7c222c02df030f00b7c31ac02df029f00b7c0d6c02df035f00b7c21f402df034300b7c099c02df05bf00b7c09dc02df0b8100b7c0d3402df025500b7c04b402df0b1100b7c1a7402df06dd00b7c076c01d9016982cc805a60b2e016980b7805a602d206dc8118c1edc046307b50118c225c046308830118c0d5c04630ac50118c018c046307db0118c3cb404630f090118c1664046305970118c1b4c0463) (ReplayFast.packedGroup 2 0xb7c1edc02df059d00b7c167c02df055300b7c26e402df06a900b7c05a402df0f3f00b7c134c02df06cb00b7c1b1c02df044f00b7c2cd402df06c300b7c35c402df0f1f00b7c1aac02df04b100b7c360402df06e300b7c2c1402df059700b7c166402df05c900b7c018c02df))))
def a5 : List (Nat × Nat) := [(74,0xec06e02b813c07c03801b80c005e007), (153,0x17104001b80c2057027813404000e), (154,0x3a11c0c2e014e04001c40bc04f026812806000e), (155,0x2fe06e02f013c094049018008002200e), (158,0xfe03f81c40b604f010007c02200c), (180,0x6ee07981fc0be04f), (181,0x53823c06e02d814009e04601f008003e00e), (183,0x19c81fc0f3070027c0fa04f016808402200e), (187,0x3771b142fc0fe04001fc0dc06102e816407c01f), (210,0x100071035814009a03e01d80c005e00e), (211,0x554097019c09e03e01800bc014004), (212,0x11f04001fc0d604f01800bc03e00e), (280,0x33983cc09e02d010807802200e), (366,0x10007c83cc1c2099), (450,0x2180ec06e034019c08c02600b0038010007), (614,0x35819cc190048), (672,0x155029c06e02b814009e01f00d805c01c004), (689,0xaa814e03581780ae05002780bc056004), (729,0x4e826c0be05d02c015e08e03d01d807c03c01d80e006e032), (731,0x9702b80e406e03200ec06e030017804801c004), (747,0x1fc08003f81b80c205702800f8040017), (766,0x2b80dc04a01f00c005e02a00d003801800b), (767,0x2b00d804a01e00c005a02a00d003801800b), (769,0xaa812e05701b807c02f01680a401c004), (770,0xddc6c50a701fc0f6077033814009e00e), (773,0x36205c029c11804c01c40dc05e0278130094049010006402c00e), (774,0xf803c81d80e206e02c0124070030), (784,0x1c008003081780a004902380c002200c), (789,0x3f810007f03d01b80c205e02e016007c020), (794,0xaa8110048014005a029010004401c004), (797,0x2b810007103701b00a003e01800bc05400e), (800,0x1c008003081780a004902380c002200e), (801,0x10007f03c81b80bc03e01e00dc060020), (802,0x3f810007f03d017809e03e01d80bc05a00e), (805,0x554088014006002d010006402200e), (806,0x80030815c0a003e010007c03200e), (807,0x5540880140060029010007402200e), (809,0x7e02000fa074030814009a03c01800b402200e), (817,0x2280d805c028013409402a00d003801800b), (833,0x6e02500f805e02d00d003801800b), (840,0x6402a013c098048011004802200f), (843,0x40011807c03c01c00c004c02000b0038010007), (851,0x673067033009c04c), (866,0x5a82aa8240024010), (874,0xaaa0980480060024010), (876,0xaaa09c0480070024010), (930,0x1bb41f80f2068033c16008103f81c80e0064), (936,0x1c80c805a02a013009002200f805c014004), (951,0x8003881b8092030014808002200c), (957,0x5f82e00fe04001fc0e206e036019c0bc050), (968,0xaa806e02f014005e01f0088038018004), (975,0x7103601840bc05c028013c05e020), (1030,0xafc17f037017806002f010007c01c004), (1038,0x36296982220e005c028013c08804001780a0037010007c01c004), (1137,0x8003700f006e03001780a8052020), (1140,0x5e02800f805a01f00d004401c00b), (1141,0x10007d03d01c40dc06b02e014006001d), (1144,0x9c04081780b801f00e806801c00c), (1157,0x8001f00f005202000c804401c00c), (1158,0x10007f03d01b80bc03e01e00e0060020), (1160,0x10007f03701780b805b02500f807601d), (1173,0x10007f03c814006002780b403a011), (1174,0x10007f03c814007f02780b403a011), (1180,0x10007103701b00b8050026812806000c), (1186,0xc205e02e014009e02f015009802200c), (1187,0x7103601840b805b028013c05e020), (1202,0x19c0bc050027812806002f010007c03400e), (1213,0x1c008003081700a004f01d807c03a00c), (1214,0x17e01fc0f206782f815e0a004f813c044004), (1232,0x10007f03d01b80bc05c02d812807c01a), (1237,0xe847030b802000e206c032014009e030), (1249,0x5a8068032416009c048823804201f), (1252,0x6c02e013c09a04a016808002200e), (1255,0x16107f02000fe06e02d808003e00e), (1256,0x17107f02000fe06e02d808003e00e), (1266,0xe847030a701c40bc04f026812808c00e), (1275,0x12e08801fc0a004f0178080022007), (1278,0x4001f40f406c02e014009a04a010004401c00c), (1280,0x9c04800f006001d00d0044018005), (1288,0x10006102f01600a003e01e00e0060020), (1289,0xe206102f01600a003e01e00e0060020), (1290,0x2aa04bc0dc05e02b814009e03e010007c01c004), (1291,0x23e04f01f00c005e02a010004401c007), (1293,0x39f155025c0ae04801780a004f017807c022004), (1298,0x15c08003f81d80dc04f01800bc04c01f), (1300,0xe847032aa04b80c804f01d80c005e004), (1302,0x5e02c013c07c03800f8064010007), (1304,0x1a00bc05002780f8070029010007c022007), (1309,0xae04001ec0e206b02800f805e00e), (1310,0x17104001fc0dc06102b814007c020), (1311,0xb002000fe06e030815c0a004d02300f804000e), (1312,0xb0832810007203881b80bc05a02a014008c0300110038014004), (1317,0x1c40dc06102f016c09e04a024808003e007), (1318,0xb0833c10007203881b80ae054028008003e007), (1325,0x2000e206e02c01400920300148080032016), (1327,0x13808002e00f80780350180074034019), (1331,0x13807d038816c05a02a010007403400c), (1332,0x8003f81d80dc05e010007c034016), (1343,0x57e08f0178076037010007c01c004), (1348,0x8003881b80a004f02480a403e011), (1349,0xdd817e04001fc0dc05e02780f8076037), (1350,0x7c01fc0f207603401840bc05802780f8070020), (1352,0x2d304401b00b805002580a0030014808002200e), (1353,0x6ee36284780bc03b01b808003e00e), (1361,0x5840dc05e028013c094030010004401c007), (1362,0x8003700ec07003001780b404000e), (1363,0x9804001840bc04901b806402c008), (1364,0x7f03d01b80c205e02e014009e01f), (1365,0x5c410007f03701ac0bc050027811807c00e), (1368,0x6e02800ec06002f016807402200e), (1376,0x8003e81b00b805b01d80bc05a01f), (1378,0x3fc1e604f016807802200e), (1379,0x7d03081780b604a01f00ec05401a), (1383,0x7103701840bc05002480c0040009), (1387,0x16104001fc0dc06702f00c005e00e), (1391,0x8003e81c40dc06b02d814006001d), (1394,0x1fc07f03c81b80c203e01e00dc06001f), (1407,0x55409702b80dc03701780b401c004), (1416,0x14e09d02e80dc05b027812c08c03e01e00ec05400e), (1422,0x5f810007f03c81b80c805e02d015009e04c02400f8024004), (1435,0x5f807f03c81620af027808803a004), (1448,0x10007f03e81c40dc06b02e014006001d), (1449,0x55408f015c05e02000f807401c004), (1451,0x1d407a03701b00d604a01d80c005e00e), (1452,0x554088024009e049018007402200e), (1453,0x5e02800f807602d00f804401c00b), (1459,0x5d02d303b819e0be05782a012202d0148090018008), (1461,0x5a82bf83781ae09f0470218038018), (1463,0x1fc08003f81e80dc05e027807c034011), (1478,0x17407a02f00f807803b019007c03a00e), (1480,0xc205e02e01600a001d00d004401c00c), (1484,0x1fc08003f81e40e206e03381780a0021), (1485,0x15c08001f00f006e02f01500a404000e), (1491,0x5a604c02000c205e0280124026011), (1493,0x1f007903b01c40dc05802800e0060029), (1503,0xac04801b007802d010004401c005), (1506,0x1d08e0612e03f81ec0ee06e03200c005e00e), (1507,0x25c0de057028013e09a03700c005e023), (1532,0x35819ccafc55408803cc09e02d010004401c004), (1533,0xce65f92aa04b81fc0f3057019009e030016808401c004), (1539,0x10007901fc0e406402780b403a011), (1540,0x10007f03c80fe07202780b403a011), (1541,0x1a68aa80cf06602c0122089030813c040004), (1542,0x5d006d833c17c0a0047022c04401e), (1543,0x10007f83ac1bc0d606782bc11c02e), (1544,0x10007f83b81d40d606782bc14c087), (1553,0x7f03e81c40d806b02e013c07801f), (1555,0x35819cc19804c), (1557,0xafc554088024009e049018008003a00e), (1566,0x10005e01f00f0070030010007c02c00e), (1572,0x55409702b80dc03b01b80c005e00e), (1576,0x2e810007f03d01b80bc03e01e00ec05401a), (1580,0xaa8171037015c0a004f01f008003e004), (1581,0x10007903881b80d803e01e00c0052020), (1584,0xddc6c50bf03f810007f037013c076037), (1588,0xddc6c52aa04780bc037010007c01c004), (1608,0x3841bc0dc050027c13a09a04c82300c001e), (1617,0x4802000e206e036013c0600200088038018008), (1625,0x4e80d605602a00f007602a00f802800c004), (1626,0x69a0b002000c205e027804401a009), (1630,0x16a022009c04c0140092030016808002200e), (1631,0x7030bf03cc0fe07d03701900bc037), (1639,0x38185c01e60f007081fc0e206402780b4038011), (1642,0x1c0c2e00f207802000e406e032014005a029), (1650,0x3621a6cb4c55404e01fc0c205e010007c03200e), (1671,0xf1070833c17c0af05001fc07e012), (1707,0x1698aa811e04e017807c02000f806401c004), (1715,0xf207083741b20cf05f028013e08e), (1726,0xe0617007f02000e206c032014009e030), (1727,0x3a11c0c2fc17003f81c40c805e028013c07c030), (1731,0x2e803cc1c20a004f8078038018)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xf09021bc3584086f07db021bc0d24086f0ef9021bc188c086f0b35021bc1b0c086f043703b1c060c0ec7018d03b1c3c0c0ec7003d03b1c08c40ec7063503b1c192c0ec7036b03b1c31b40ec70b0503b1c1b240ec70e3b03b1c099c0ec704cf03b1c224c0ec7027703b1c1ebc0ec7025503b1c22c40ec7069d03b1c07541c710437879f810de1e120437877c810de0722043782cb810de146e0437832a810de02f60437829d810de1b72043783b18057204d3041b0134c212404d301630134c02ac04d3016f0134c018c04d30f3f0134c166404d305970134c2e2c04d30269021bc1134086f0417021bc127c086f05c3021bc2f8c086f05cf021bc21c4086f0787021bc1b4c086f06cb021bc1b1c086f0b35021bc1b0c086f0d71021bc2fe4086f0183021bc06e4086f0655021bc0dfc086f098d021bc39cc086f038b021bc20dc086f05590764409a6083602698424809a602c6026980b7809a600c6026983ed809a61e7e0269877c809a60b3202698436809a60fc2026983ff809a61e7202698620809a60c8e026981bf809a6198e02698363809a604d2043782e5810de0caa04378365810de086e0ca98214832a6180a0ca985f0832a603060ca98269832a60f0e0ca9836182fe21717006305c5c15741717016f05c5c3cfc17170b8b0654c3104195306c70654c1b2c19530ca90668c1b4c09a50ca9879f832a600c60ca98620832a60d8e0ca98365832a601560ca983ff832a602c60ca980b7832a61e5a0ca982d3832a60b460ca98582832a6099e0ca98638832a6197e0ca985f2832a619520cd18204833461e860cd1868d8334605020cd1812c8296219530e650654c1ffc195308490654c058c195307db0654c3cfc19530ef90654c169c195305990654c168c195305970654c201c195309970654c2e3c19530c050654c346c19530c6d0654c0a04195309990654c0abc195301830654c23241953017b0654c33c41953014501f6431061bc20c4184cb828121717084905c5c058c17170f3f05c5c3be41717059905c5c165c1717044d05c5c12a41717049f05c5c170c17170be305c5c173c1717078705c5c1b4c171706cb05c5c1b1c17170b3505c5c1b0c17170d7105c5c2fe41717018305c5c2ab417170cf105c5c2ce4141100ab80b7802ae158a00ab8031802ae06c200ab879f802ae01a600ab80b1802ae109200ab805582e2e091e0b8b82ae82e2e0c020b8b852782e2e0b860b8b85f1812ca149f08070527c265c149f0ed50527c2814149f043f0527c0dc4149f06c70527c35e4149f06cb0527c2a7c09a5060182ce818060b3e060182a9818060846060186f08180608220601836381806101e06018365818061af20601854f8134a0abb043b02aec10740abb099702514123e1e5a048f84288123e19ea048f81088123e0dc6048f80f98123e097a0ebe8069c32bc01a70f2d0069c3be401a704250069c31cc01a704410069c115401a7048f0069c133c01a709970069c18dc01a70b050069c12ac01a70a9f0069c2a7401a704d30069c033c01a706cb0069c1b1c01a70b350069c1b0c01a70d710118402ae195e00ab80b7802ae06c200ab879f802ae1e5a00ab80b1802ae109200ab80558034e01a6055d8369815761cca055d82598157617c6055d8436815760fc2055d876a8157606fe055d8400815760ffa055d832a8157617ca055d8602815761836055d80c582bfa096706d30259c2c14096704cf0259c399409670caf0259c05bc096700630259c3cfc09670f2d0259c167c0967059d0259c1b2c096706cd0259c1b1c0967080f0259c378409670a050259c2cd4096709970259c1b0c096704a30259c127c09670d710259c1e1c09670bf90259c033c096705d10259c24a41add00d382698034e0b8600d383658034e10da00d383638034e1daa00d383fe82812015708490055c058c015707db0055c3cb40157059f0055c1674015707d90055c214401570ad50055c08440157020f0055c07e4015704b30055c133c015705c90055c134c015706cd0055c157401570a9d0055c02ac01a708b10069c034c0c030ac90300c38e40c03099306b7417260b3205c982cb81726153e05c9821781726149e06de82aec21240abb016302aec018c0abb0f2d02aec1b2c0abb06cd02aec1b1c0abb0a9d02aec37840abb018b02aec21c40abb065502aec0dfc1ce504b38796812ce1df204b382cc812ce0b2e04b3831b812ce0dba04b3854f812ce0a7604b38269812ce02f604b38366812ce03160a9c820dc05bc08370ac5020dc018c083707db020dc3cfc0837059d020dc167c08370553020dc3cb408370f1f020dc3c2408370ef9020dc166408370597020dc26e4083706a9020dc10e4083705c9020dc1aac083704b1020dc113c0837041b0259c18dc09670b050259c05a409670d810259c265c09670a9f0259c1b8c096705c30259c134c096706cb0259c1b1c09670b350259c1b0c09670d710259c08c4096700cf0259c085c0967055b0259c2184096708fd0259c12cc0abb0cf502aec14240abb06610366414261ab60509844581426061e0509878e8142611c20d208118c1f6c046303490118c00f404630cd10118c005c046300210118c16fc046300050347405be158a016f8031805be0fb6016f879f805be0b3a016f82cf805be0aa6016f878f805be1e12016f81ab805be112a016f83da805be0f6e016f8118805be09a6016f8365805be0d8e016f86f0805be1c76016f8502805be132e016f86d1805be1b0e016f82e1805be1372016f8354805be0d56016f8258805be02de0509825b814260ab605098111814260cc2050982428142610b205098521814261c9605098543814220ab7016902adc3cb40ab7059902adc165c0ab70ad502adc14640db9050983db814260d5205098582814261e5a0509877c81426044205098117814260a12055b82598156e1242055b82ac8156e0d4a055b81c582e2a0a1303610284c3c240a13088b0284c32a40a1308e10284c0a7c0a13038b0284c1a940a13035f0284c00841881) (ReplayFast.packedGroup 4 0x157041b0055c05bc01570ac50055c018c01570f3f0055c3be40157059f0055c1674015705990055c165c015700ab0134c09a40dd304bf0374c10940dd305cd0374c1b9c0dd30c730374c11540dd306e30374c133c0dd306370374c2c140dd30a9f0374c134c0dd306cb0374c1b1c0dd30b350374c1b0c0dd30d710374c08c40dd301830374c057c0dd304370374c132c0dd307bf0374c352c0dd30aad0374c05ec0dd30daf0374c050c0d1d0437825f810de0dce04378371810de02be04378438810de086e039a80afc167c02bf059d00afc165c02bf015f0374c2a141b5d04378373810de0b3a043782cf810de0aa604378370810de1e120437842f810de0f8e04378379810de0a1206e881cdc31cc073704cf01cdc2c140737045501cdc16740737059f01cdc154c073706e101cdc3c2407370ef901cdc19540737017b01cdc0dfc07370b7901cdc39cc073708b10374409a6083602698055809a602de02698031809a60fb60269879f809a61e5a0269877c809a602c602698424809a604d2039b83ec80e6e10a2039b856a80e6e091e039b810780e6e0b92039b826980e6e0d96039b836380e6e1bc2039b850280e6e0736043786b8810de0d860437859a810de15fa043780e9810de0a7604378228810de02f604378458810de0312043784fd810de07160b6281cdc21640737006301cdc134c073706cb01cdc1b1c07370de101cdc200c0737087101cdc0e6c086f0849021bc058c086f))
def a6 : List (Nat × Nat) := [(85,0xbf03cc1c004f016807802200e), (105,0x3f81e60ae03f00b404001e00e004802200e), (175,0xe840f303201840be04f), (183,0x3cc09e02d010807802200e), (280,0xd3457e2aa04400a002d010004401c004), (461,0xb003f81fa0f305e02000fc06102f013c040011), (525,0x7983800c004f016807802200e), (539,0x5801fc0fd07982bc13a07e030813c040011), (583,0xbf03f01e608003f817809e03b), (601,0x19ccc400f305701fc09e03a016807802200e), (644,0xfd07c83c419e0af), (685,0x70337705f81e608003f819009e03b), (686,0xf303280e803c01c), (740,0x19cc2fc0f303f816809e03b), (768,0x17e07e03cc15c09c03f81900bc01c), (1319,0xbf03f01e60bb05702b013a07f032017803c012), (1568,0xba00f305d8078038012)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd450129c216404a704cb0129c12ac04a7049d0129c287404a70a430129c1f7c04a708890129c1ef404a70cdf0129c101c04a7081f00e44051602de01458031805161e7e014582ce805160b3e014582a9805160b32014582cb80516028a025381348094e074a025382118094e1bc2025382058094e0832025383e18094e0d8e025385f98094e0f0e025383658094e0dfa025382698094e1ae20253854f8094e17f20253832b8094e042e02528134c051404d30f090134c02ac04d30d550134c0e0c04d3059d0134c167c04d305530134c1b8404d307f70134c09a4096704b302a8c31c40aa3043f02a8c133c0aa302eb02a8c05a40aa3025302a8c0e7c0aa30e3502a8c17940aa30ef702a8c0b641a4104b38134812ce096605518055815460fee055180b78154600c6055183ed815461e7e05518784815461df2055182cc815460b2e055183e1815460fbe055181298154607020551832b81546153e05518269815460d960551836381546140a0551862081546166a055186c3815461b460551864d815460b8605518361815460d3a05518428815461ae20551840f815460212064a8259c05140967059f0259c1674096705510259c1554096705570259c114c09670d6f0259c1f0c096704cf0259c05a404a5026980a2809a6044e02698134812ce0fb204b38428812ce096606e9827e81ba609fe06e9822981ba603e600f88259c1f6c0967016f0259c3be4096702170259c00f4096700210259c005c096702230259c09a4096706610259c1f640967003b0259c3c0c096702330259c08bc096700ab0259c1fdc096701450259c3cfc09670f090259c12cc0dd3064b0374c16fc0dd300050374c1a3c0dd30b050374c133c0dd30c710374c1f0c0dd308fb0374c07cc0dd30ec90374c19fc0dd3083f0374c1e1c0dd306e70374c2fe40dd304d30374c1b2c0dd306cd0374c1b1c0dd30d45050241b9e17e606e786aa81b9e070606e7836181b9e0df206e7876c82f82096707db0259c1984096700ab0259c018c09670f3f0259c3cb409670f090259c3be409670d710259c3014096706c30259c0bac09670b350259c1b1c096706cb0259c3194096704d30259c247c096706d30259c3acc09670b050259c184409670ccf02674127e0816049f85848127e17e6049f80028127e0dfa049f86b8816fa04d307db0134c05bc04d30ef90134c085c04d3003d0134c008404d302230134c3c2404d300ab0134c355404d305970134c1fdc04d30269024fc127c09670be30259c170c09670bdd0259c1e1c096704b30373c309c0dcf0da30373c0bac0dcf08590373c16040dcf02e30373c290c17ad0269800b809a61df202698781809a61e7e026984cb809a6085202698602809a60dd2026982df809a613ee0c1a8129c051404a700ab0129c018c04a703610129c3cfc04a70f090129c167c04a7048f0129c157404a702690129c094c0dcf083f0373c222c0dcf030f0373c106c0dcf075f0373c163c0dcf00df0373c10240dcf0a050373c2f740dcf06c70373c201c0dcf06cb0373c34f40dcf0dad02694094e00c6025380b78094e0156025380a28094e0dce025387848094e1ac2025383ed8094e0b3a025382cf8094e0aa60253877c8094e0de6025382048094e0846025382058094e082e0253820f8094e1612025383fa8094e05d60253842c8094e11f6025385f98094e1e860253831c8094e03720253868d8094e04a60cbc8379c1bcc0fff058103ffc05140fff00ab03ffc05bc0fff07db03ffc3cfc0fff0ef903ffc0b8c0fff076303ffc10a40fff0bdd03ffc10fc0fff043d03ffc1ba40fff08fb03ffc06e40079076383fb81d8e1e12076386aa81d8e0b2e0763817581d8e16e20bd68379c018c0de7016f0379c02ac0de701450379c1b9c0de7055d0379c1f6c0de70f3f0379c3be40de70d210379c1a940de703730379c2c140de70e650379c3b240de70b090379c133c0de70ccf0379c06e40de7003d0379c1ba40de7049f0379c170c0de70787061341ba60ffe06e9840381ba6132e06e985c781ba6180a0c6c8373c1f6c0dcf03610373c3cb40dcf0f090373c3be40dcf059f0373c0dd40dcf00210373c1d7c0dcf003d0373c06e40dcf09210373c106c0dcf041f0373c12940dcf0997021e4106e1aaa041b841f8263a04d300630134c157404d301450134c0d8404d30f3f0134c180404d30a4f0134c2f8c04d304b302e1405161e1201458055805161aaa014581c18051602de014580318051606c20145879f805161e5a0145877c805160b3a014582cc805160b2e0145841c8051610260145820480516074a014586f08051608160145820c805160fea01458175805160d8e014585f9805160f0e014582f2805160d2601458365805160dfa014586908051609a6014586b88051606e60145816c80516153e014585fc80516184e014586d88051608420145832b8051603720145810b8051612420145829680516109a014580e9805161bde014582e4805160c12014581078051617c60145860c8051610da0145868783b520157016f0055c018c015707db0055c3be40157041b0055c02ac028b021700a2c08b4028b022f00a2c00f4028b003b00a2c0084028b026900a2c058c028b084900a2c32d4028b065500a2c05ec028b0b0500a2c0dfc028b051700a2c133c028b0b0900a2c05140dcf0c710373c21c40dcf098d0373c39cc0dcf038b0373c20dc0dcf0559076440516160a01458267805161df2014580b1805161092014580bd8051606f6014585158051617d6014582d0805160b32014582d1805160b2e014586788051611f60145850480516028a06e7859d81b9e1bde06e7826981b9e1c7206e7836581b9e107606e7836381b9e064e06e78459838ea04d30ef90134c05bc04d307db0134c02ac04d302170134c00ec04d3003d0134c08b404d3041b0134c2b1404d300630134c3cfc04d304bf0134c109404d306e70134c31cc04d300d30134c10dc04d306e30134c133c04d304cb0134c057c04d30b050134c1efc1969) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x269827e809a609fe02698226809a60e0e026983ec809a610a20269838981c2a04a7029f0129c21dc04a707a50129c2cd404a70c010129c1b1c04a706cb0129c2fd404a70cc90129c2f8c04a70be50129c1f4c04a7082b0129c035404a707130387405be1006016f842c805be1872016f831c805be1a36016f843e805be0ae6029a80a2c2164028b0f0900a2c1694028b0311059e4034e18e600d3822a8034e099e00d3859a8034e0c6e00d383638034e153e00d3826981b2a015707db0055c3cfc01570f2d0055c3c2401570ef90055c018c01570ac50055c05bc015700ab0069c051401a704250069c110401a700d30129c1fdc04a708130129c368c04a709970129c0bac04a70c9b0129c0d8c04a7) (ReplayFast.packedGroup 2 0x94e0d6e025381b08094e1e5a0253877c8094e0b4e025382cf8094e0b420253868d8094e1d7a0253843e8094e0d820253814f8094e0536025383808094e0f4a0253843b8094e1126025381408094e0d7e0253814e8094e0d7a025381548094e0e320253838a8094e04a6))))
def a7 : List (Nat × Nat) := [(85,0x1e604f016807802200e), (105,0x2d383f81e607e), (162,0x7f83cc15e09f), (183,0xee07503781740af056027c13a08e), (297,0x5a71a583cc1dc0d0065031817c0ba057823811408003f812808c02d), (525,0xf1076038419e0af), (591,0xf304e01300380120088028012004), (883,0x57f080038419e09d038008803c018), (945,0x1e60e106e032013e09d)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x189832f80626166a01898363806260d9601898269806260312025d81f18097615b2025d878a809760a2e0e9680c4c07f4031300df00c4c0d440313037f032c4041610a2010583dc804161e5a01058784804161df20105856a804160b9201058269804160d960105836380416166a0105853a804161cca0105857e80416020a018980c4809760252025d852980976089e025d81a8807f204b708c7012dc3cfc04b70d71012dc1b0c04b70145012dc034c04b70361012dc096c04bb06cb012ec1b1c04bb0b35012ec29d404bb044d012ec114c04bb0221012ec1f0c091d025b879f8096e1ae2025b83618096e028a025b80698096e1e12025b82698096e17c6025b83698096e160a025b82678096e18e2025b83e18096e091e025b81168096e045e025b831e8096e11f6025b81f18096e1d66025b83fa8351204a7040b0129c2fcc0df9016f879f805be0156016f82fd805be1ae2016f8361805be1d22016f8649805be028a016f8069805be10b2016f82ec805be068e016f81b0805be1e12016f82cf805be0b42016f82d1805be132e016f8401805be02de025384dd8094e150e025381878094e1872025385218094e0c720253864d8094e1d660253868d8094e1d7a0253843e8094e0ae6025381518094e0f4a025381298096e0706025b84098096e1e22025b81948096e04b6025d83da8097607de025d85f981be204b70861012dc1f6c04b7025b012ec1f6404bb0851012ec123c04bb022f012ec08a404bb08fb012ec39140809025387488094e1926025387848094e02de025385438094e18720253868d8094e10060253842c8094e068e0253831c8094e0ae6025384cb8094e0b3e025381b08094e10fa025381518094e0f4a025382d08094e0b4e0253843b8094e11260253814e8094e0552025386798094e1e7e025382fd8094e1ae2025383618094e028a025380698094e061e025387598094e10c20253875e8094e1936025384dd8094e005a025382ec8094e0056025383ed8094e0692025387968094e1df2025382d18094e0b2e025381f18094e0f6e02538129809761ce6025d813680976068a025d8334809760b02025d81ba80976161e025d81938097604b6025d83ec80976091e025d810b809760442025d8116809760072025d832f809760c7e025d851580976159e0690812dc12a404b707df02204094e06c2025382cf8094e0622025384fd8094e05ce0d4880b7c324c02df080300b7c265c02df0f3f00b7c17ec02df0d7100b7c1b0c02df0e9100b7c051402df00d300b7c216402df078500b7c00b402df0f0900b7c04ac02df05d900b7c00ac02df034700b7c0d8402df059f00b7c05bc04a70e4b0129c0b3404a702cb0129c0bac04a703e30129c1edc04a708490129c1c1404a706b50129c094c04b70267012dc096c04bb029b012ec31ac04bb057b012ec211404bb0877012ec222c04bb026f012ec0c4404bb09fb012ec0b9c1a91025b86498096e1006025b87488096e10b2025b81a38096e1e12025b80958096e0f0a025b879f8096e0bf6025b86b88096e0d86025b80a28096e01a6025b84cb8096e0b3e025b81b08096e02de025b87258096e059a025b81658096e005a025b80158096e05d6025b81f18096e1092025b83db8096e0e0a025b835a8096e04a6025b81338096e04ee025b82b68096e0bb2025b83ed8096e0b3a025b82cb8096e0482025b82bd8096e0532025b81348096e1572025b86978096e117a025b812e8096e04de025b81388096e0f5e025b81bf8096e04b603a5812880e960caa03a5806d80e96045a03a580e680e9614c203a581c380e960ca203a5875980e96106e03a5858c80e96091e03a5825480e960fbe0440812ec324c04bb0803012ec3a4404bb0859012ec0d1c04bb0f09012ec04ac04bb0785012ec3cfc04bb05fb012ec35c404bb06c3012ec051404bb00d3012ec265c04bb059f012ec0d8404bb016f012ec392c04bb02cd012ec0b2c04bb002d012ec00ac04bb02eb012ec0f8c04bb0849012ec1edc04bb0705012ec1ad404bb0253012ec099c04bb0277012ec15b404bb0597012ec176404bb0241012ec15ec04bb0269012ec34bc04bb059d012ec2ae404bb08bd012ec0d7404bb0299012ec0d7c04bb05f5012ec1f6c04bb0ef9012ec168404bb05a3012ec210c04bb036f012ec21c404bb087b012ec036c04bb0311012ec1e2404bb025b012ec0974074b0a6101d2c0c9c074b03a5024cc263c0933038b024cc1d7c09330375024cc110409330851024cc123c09330221024cc08b409330229024cc2b24093300c1024cc2d8c09330a2b024cc3c5409330757024cc1a440933014b024cc023c09330823024c411061e5a044185f481106094e044184278190a074b038701d2c3cfc074b05fb01d2c35c4074b06c301d2c3a44074b0c9301d2c0514074b00d301d2c2124074b07b701d2c1764074b07db01d2c3cb4074b0ef901d2c1674074b0eb301d2c2d2c074b01af01d2c0dcc074b022f01d2c0734074b01c301d2c123c074b0a2b01d2c1e3c074b0ac901d2c1134074b04a901d2c05640d210311842480c461e12031182cc80c4606fe0311867780c460caa031182c780c46045a031180e680c46131e0311824780c461d660311847d812a204d30f3f0134c35c404d306c30134c051404d300d30134c212404d308030134c265c04d303610134c3c2404d305990134c095404d3027b0134c0ab404d3029d0134c09a4062308430188c21c40623087b0188c33cc062307890188c0dfc06230cef0188c19540623058f0188c08b4062301cd0188c263c0623048f0188c3acc062308fb0254409a60b4e026982d0809a604e202698154833ca048308030120c2164048302670120c09dc0483056d0120c3c240483059f0120c265c0483016f0120c0bac048305a70120c1674048305a10120c16640483023b0120c0a7c048302410134c1e9404d308450134c21dc04d308930134c222c04d30d490134c0a7404d30ab90134c27ec04d302a90134c095404d30cef0134c33cc1441) (ReplayFast.packedGroup 3 0x6090063c031c044302110110c244c15f9021b82d38086e0b46021b812c8086e05020a588082c3cfc020b0d710082c1b0c020b01450082c034c020b02690082c094c020b001d0082c231c020b07b90082c2164020b07db0082c0d84020b0f2d0082c3be4020b025b0082c0974020b0105010dc085c0437021b0110c0884059b022d0166c0624059b05bb0166c2c1c059b065f0166c18fc059b08390166c20dc059b03e30166c3acc059b0ad90166c2b3c0d1902698784809a6109202698430809a607c602698759809a60fea0d44812ec113404bb0be3012ec2cd404bb06cb036340626003a01898463806260f72018983ed806261e120189877c80626042e0189810d80626044201898116806260b76))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1d879d800761e86001d80c4800761a36001d810d80076003a00c7859a8031e0d8e00c783658031e09a600c785f28031e0da600c7854f8031e109e00c783048031e160a00c781088031e041e00c786d88031e099e00c780ec8031e0a0a00c7836f8031e03ee0d6e800ec0074018f08c70063c1f6c018f0f2d0063c112c018f065f0063c213c018f) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x1d8015800760bb2001d82fd80076005a001d8748800761926001d8019800761ae2001d842c800760d86001d80a28007601a6001d80b78007604a6001d813480076020a) (ReplayFast.packedGroup 0 0x1d879f800761e5a001d82cf800760b3a001d82cc800760b2e001d8055800760bea))))))
def a8 : List (Nat × Nat) := [(14,0xf302780b403c011), (269,0xf305b82bc13e087), (288,0x3cc1dc0ca05782b01540a704f827411c08b), (297,0x2bf83cc13801c), (302,0x2d383cc17403a), (308,0x55507982bc13e08103f80b8014006)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7b901f540e961df203a5836380e960d9203a58481838ea06230f090188c086c06230d1b0188c05bc062302690188c216c062303690188c368c062308610188c2e0c06230f0d0188c0c3c062306d30188c1e5c062304d30188c1b2c0d3d02e7879f80b9e1df202e782cc80b9e0b2e02e782e680b9e01a602e7863980b9e08aa02e7820380b9e08ce02e7836180b9e099e02e7800680b9e120602e786b880b9e160a02e7834d80b9e1702071e8063c216c018f0f090063c086c018f0d1b0063c05bc018f02690063c17dc018f02550063c0d34018f035b0063c0414018f0f430063c0514018f03690063c368c018f00330063c0ab4018f07970063c2a1c018f030f0063c30e4018f0b830063c0b9c018f06c70063c031c062306cb0188c31cc062304d30188c133c06230637054f40b9e069602e783e880b9e1e5a02e7877c80b9e0b4e02e782d080b9e0b4602e7871d80b9e1bc202e783da80b9e0faa02e7800680b9e120602e7802e80b9e014e02e780dc80b9e00aa02e7802d80b9e014a02e7804f80b9e18aa02e781bd80b9e008202e781ac80b9e070e02e785e580b9e178204928156c3cb4055b047d0156c11bc055b069f0156c2b54055b06cb0156c172409a50269842d809a61b46026983d2809a60f5602698156809a604ee0269831c809a60afa0269854380a7a02df021b00b7c346c02df085b00b7c3c2402df0da300b7c169c02df05a300b7c0abc02df07a500b7c1eac02df0c6b00b7c0a8c02df0a8700b7c15f40ad5010582d3804160b460105845d8041604f602ae8019c3cb4006704670019c116c006706c90019c2b54006706cb0019c172409a5002b800e800ae1d22002b8015800ce1a360033810d805ba00570f3f0015c17ec00570d710015c1b0c00570e910015c0514005700d30015c096c005705e90015c0974005708510015c22440057002b0019c00b4006700330082c09a4020b08590082c1764020b0f090082c368c020b0f2d0082c3be4020b05a10082c1694020b028b0082c1e5c020b02a30082c2a1c020b030f0082c30e4020b0eb30082c094c020b07b10082c1ee4020b08c50082c041405cf027b0173c0b3405cf011b0173c072405cf02290173c06c405cf00c70173c123c05cf038b0173c2cd405cf086f0173c29c405cf03390173c0d44130902cd81b580b360bee02cd812a80b36044202cd81f780b360faa04428110c1b0c04430bf30110c2cd4044306f90110c1f5417e10105879f804160bf6010586b8804160d860105812d80416005601058016804161d220105801980416028a010580698041604d2010581108041204b70bef012dc111416690221879f808860bf6022186b8808860d860221874880886028a022180698088610b2022187a18088604ba0221842880886045e022181138088600560221801680886006602218134808861e12022186d1808861e5a0221877c80886112202218145808860f2e0221854380886061e0221861c808861d6602218129808860f62022180d8808860f7202218462808860716022181148088606d6022181108096e1086025b84c28096e0af202948110c3be4044305fb0110c3a4404430f090110c368c044308590110c1e5c0443030f0110c3acc044307b10110c00ac0443002d0110c00cc04430f3f0110c35c4044306c30110c0514044300d30110c09a404430f2d0110c06c40443038b0110c06bc044303870110c184404430a870110c30e4044302530110c0a2c044308910110c3d0c0443025d0110c2144044305a10110c168c044305970110c0ca404430221012dc218c04b7086f012dc15ac04b70eb7012dc0d4404b704cf012dc29c404b70637012dc2cd404b70a9f012dc1b1c04b704d30365408860ada022183d780886052a02218434808861a5e0c3a80b7c007402df0e9100b7c3cfc02df05fb00b7c35c402df06c300b7c051402df00d300b7c00ac02df002d00b7c00cc02df026900b7c041402df022700b7c089402df085900b7c3c2402df0da300b7c3af402df016f0110c094c044309970110c200c0443025d0110c214404430221012dc13f404b704fb012dc13fc04b70445012dc112c04b70891012dc202404b707af012dc0dac04b700f1012dc171404b7034d012dc151c04b70277012dc2bf404b70351012dc07ec01e50221879f808860bf6022186b8808860d860221874880886028a0221806980886132e0221812e8088610a20221840180886045a0221801580886005a022180198088604d20221842c808860bb202218784808861b460221800e8088617e60221859a808860d8e022185f7808860d960221844880886101202218269808860f5e022183698088606d60221858280886099e022180c48088607c602218175808861026022186a280886148602218638808861d660221837c808860f82022183d8808860f6a022880c4c1b4c03130b0500c4c133c03130ef900c4c16640313059700c4c1edc0313065500c4c3c540313037f00c4c39cc03130c7100c4c33c403130aad00c4c050c1411016f875e805be1d22016f879f805be0bf6016f86b8805be0d86016f80a2805be01a6016f8015805be005a016f8019805be04d2016f8082805be045a016f8113805be10b2016f82ec805be1e12016f877c805be0b32016f82d2805be06a6016f83dc805be02de0189859a806260d8e018985f7806260d96018982f48062609a60189848a806260da6018980fe80626160a018981f180626099e01898515806260c7a018984df8062615b2018983c38062618e2018981bf8062617420c2680b7c0d4c02df014500b7c034c02df085900b7c3c2402df0ef900b7c166402df04fd00b7c13fc02df044500b7c399402df044b00b7c17a402df084f00b7c097402df091500b7c231402df0acb00b7c07f402df0afd00b7c04a407c50105879680416018e0105859a80416088a01058225804160bd2010583048041604ba0105856a82bf2018f0f2d0063c1b1c018f0bef0063c1b2c018f05e90063c134c018f0be30063c2b540b91) (ReplayFast.packedGroup 3 0x8a90188c1eec0623005b0188c1044062304570188c0104062308bb0188c2f9c0623087501534031e10b600c781b48031e1e1200c786d18031e1e7e00c7877c8031e028a00c7810d8031e1a3600c780828031e02de00c781ad8031e04d200c782fb8031e069a00c7812a8031e05ce00c781888031e018e040d810b81036074a040d83658103609a6040d8369810361cca040d85f9810360882040d85f68103617e2040d81f9810360f2e040d859a81036150e040d8187810360d86040d861c810361706040d86b881036081a044b83d8823da08830ef90220c3c0c08830d1b0220c3c2408830da30220c240c088306f90220c0fd408830d710220c1e5c0883069b0220c2a1c088306190220c30e40883))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x44b82df8112e1ae2044b83618112e04a6044b82068112e0f76044b85af8112e0f26044b859a8112e003e044b83638112e1d2e044b826981b2a08830f2d0220c246c088306790220c034c088308110220c271c08830f3b012e410360892040d85fb810360d8e0b348188c1ed4062302190188c085c06230ef90188c169c062305a10188c00ec0623) (ReplayFast.packedGroup 0 0x44b83da8112e0446044b810b8112e195e044b87968112e1df2044b80078112e0002))))
def a9 : List (Nat × Nat) := [(21,0x1e609f027807802200f), (25,0xbf03f81e60ba054020009e028), (99,0x7982dc15e09f02780b002200e), (130,0xf305f02dc15e0a9), (183,0xf305b82bc14c09f), (196,0xce616008003cc178080030817809e011), (272,0x57f0540260072022), (301,0x2d383cc15802c), (308,0x33c1720b7057829c13e08b), (342,0xbf03f81e60ba056020009e02c), (358,0x15fc1e60be05b82a013e039), (371,0x3f81e60a804c02180fc04f013005802200e), (392,0x17f07982dc15c0ad04e025005001900b004401c008), (466,0x17e02200f3054026002200e), (518,0x2d383cc15c02e), (544,0x5a709703cc13e04f01800bc04c00e), (549,0x2fe0f305702700320120088038014009)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x16386578058e10b6016381b48058e1e12016386d18058e1e5a0163877c8058e0b32016382d28058e0b2e016380678058e0316016380e28058e00760163801e8058e0682016381a28058e02c6040181788100616da04018032810060dda040183f5810060fda0401864d810061706040182bf8100613760401816781006164a040183fd81006035e040185d181006070e040181c5810060592040181608348202c70f3f00b1c3c2402c70ef900b1c165c02c7040700b1c12fc02c7045500b1c12bc02c70a6300b1c003c02c7000100b1c36e40d190051842d801460b4e005182d180146018e005181738014606ba0051845d80146055e005181ad801461a36005186578014606920051879f801461e5a0051877c801460722005181ce80146101e0051848d80146019e005180c580146038a005180288058e073e0163879d8058e055a016382008058e08a2016382178058e0f6e016380b18115e15a6045785748115e07fa0457801e8115e041e045782478115e1456045780bd8115e0a96045782918115e0a76045782518115e0a2e07668228c211408a308430228c0e7c08a3085b0228c0da408a30f2d0228c3c2408a301fd0228c20fc08a3057d0228c15e408a30b830228c0a5408a3038b05d1410be1e3e042f8355810be0d52042f8250810be0962055a8200c3cec0803039f0200c216c080303690200c3cb408030f1f0200c3be408030cf90200c20e408030b830200c184408030ba30200c0e2c0803098d0200c0dfc080303fd0200c1aac080306a90200c156c094103fd80b18195200a301c50028c062c00a300cf0028c0ff400a304010028c0144085f084d0217c38fc085f086f023c4100611760401842d8100606d2040182d0810060b460401819481006070e04018181810060ca20b828028c218c00a3039d0028c0d0c00a3085b0028c3c2400a30da30028c166400a305970028c014408030d550200c0bac080301fd0200c037c080305e50200c326c0803026b0200c2c8c080302ad0200c16040803086f05e74014606de005180c580146019e0051877c801460802005183da8014600760051808a8014608a200518028810be096a042f80b183c52080303f50200c1bdc080303ff0200c21cc0803086f0200c097408030163024740ff6073a03fd845d80ff6068603fd806380ff6195e03fd842d80ff61e7e03fd879680ff61df203fd81c880ff6171e03fd821780ff6055a03fd845f80ff60f5e03fd81ab80ff6100603fd83fa80ff6007603fd801e80ff61c8e03fd820180ff608a203fd820080ff607fa045781fd8115e07fe045781f58115e15aa045780b18115e1e2a0457859d8115e003e0457828b81d9a08a30ef90228c000408a303e30228c058c08a3014f078a4100e1df20403825a8100e08a2040382018115e1c72045782108115e02c60457826783942085f08bb0217c216c085f03690217c2184085f0b830217c228c085f07af0217c1fd4085f0e47072440d761a36035d842d80d760b4e035d82ce80d760b46035d859480d76055e035d83d480d760f5a035d845a80d76171e035d84e380d7608c6035d801980d76109a04668173c031c05cf0caf0173c216c05cf0f3f0173c3cb405cf0ef90173c169c05cf059d0173c168c05cf035d0173c10bc05cf07b50173c1f5405cf000d0173c240c05cf005d0173c033c05cf01830173c2d7c05cf04570173c0d3405cf02590173c016c05cf0d1b0173c2ca405cf02af0173c1e9405cf07a90173c1eb405cf08cb0173c271c05cf0ced0173c0b9c0927091b0249c245c092700910249c0d7c0927069b0249c35c4092706c30249c096c09270b350249c25b4092706c70249c08fc09270bf50249c010404a502e781ae80b9e1e7e02e7806980b9e05ce049383618124e0122049386b881a6a08af085b022bc3c2408af0da3022bc3cb408af0ef9022bc169c08af05a3022bc17b408af0399022bc296408af07ab022bc1eb408af08b5022bc0d6c08af0639022bc271c08af091b022bc19e408af0381022bc12e408af04c9022bc221408af014f078a410be10b6042f81b4810be1e12042f82d3810be0b32042f82d1810be0b2e042f837b810be1c76042f8363810be0d96042f8269810be0da6042f854f810be160a042f8267810be085e045787558115e04b2045787738115e0bda045781cc8115e14b20457832b8115e0f520457845a8115e07fe045787248115e06b6045780c48115e031604408217c1004085f059f0217c1674085f0e3b0217c1b1c085f06cb0217c134c085f06d30217c2c14085f04cf0217c3604085f06e30217c216c085f0f2d0217c3c24085f05a70217c168c085f0d1b0217c2ca4085f02af0217c1ea4085f07ad0217c22d4085f0b8f0217c271c085f0ee70217c23f4085f03fb0217c2b54085d0311800e80c4600560311806380c46195e0311879f80c461df2031182d380c460b460311810b80c460446031181888115e0fa2045784818115e07de0457837b8115e07ee045785f98115e08820457837c8115e06b6045780488115e1ae20457852c8115e04b2069a8188c088c0623001d0188c00ac062300c70188c216c06230f2d0188c169c062305a30188c112c06230311022bc17b408af0a59022bc1eb408af08bb022bc0d6c08af09c7022bc115c092704670249c1eec1235044b842d8112e0b4e044b82d18112e0dee044b81f98112e07ee044b845d8112e0f76044b81578112e06b604408188c096406230d1b0188c0d0c0623034d0188c088c062302170188c00740623002b0188c031c06230caf0188c3c2406230da30188c3cfc06230ef90188c1ed4062303110225c200c089702670225c326c089700650225c0b2c0897044b0249c1eec092707930249c00ec092703450249c00040927023b0249c16fc0927035f0249c35c40927065d0249c034c0d85044b83da8112e1df2044b85fb8112e08d2044b84048112e047e044b8581809c2062307b50188c085c06230ef90188c0d2c0623044b0188c00ec062303110249c1eec08d1) (ReplayFast.packedGroup 3 0xfd80ce803f607fe00fd8355803f6094200fd8258803f60fda00fd83e0803f60f6a00fd807e80bc61c7202f1840880bc6103601c880b1c3cec02c7001d00b1c00ac02c7031100b1c096402c7005100b1c216c02c705a700b1c168c02c700c700b1c0b9c02c7035d00b1c22ec02c702af00b1c0d6c02c70d1b00b1c0d0c02c7034d00b1c32bc02c70f0900b1c368c02c70f3f00b1c3cb402c70ef900b1c168402c707b700b1c058c05e3044b0178c110405e306790178c1b0c05e3087f0178c204405e30d710178c12ac05e30be30178c16fc05e302f10200c000408030c9b0200c00ec0803034b0200c1bec0803005d0200c2da412fd016383db8058e073e016381a18058e003a016380158058e018e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x35d007ec22ec01fb0d1b007ec0e7c01fb0f3b007ec03f402c7083900b1c20f402c707e700b1c132c02c704c900b1c101c02c7047d00b1c12ac02c707c100b1c206c02c707b500b1c114402c7081100e4403f61e7600fd81cf803f6003a00fd8015803f6062200fd812c803f600a200fd82ce803f60b3e00fd82a9803f61e3e00fd80b1803f61372) (ReplayFast.packedGroup 0 0x7ec007401fb002b007ec0c4401fb0259007ec014401fb00c7007ec0b9c01fb))))
def a10 : List (Nat × Nat) := [(40,0x17e07982dc13e09804301fc09e03001780b002200e), (126,0x4041e60b704f826012e04f01800bc03c011), (371,0xbf03cc16e09f04c013c06002f01600a402200e), (392,0xbf83cc16e09f04c013c03c011), (430,0x17e07982dc15c0a804f821809e028), (510,0x58010007f030817009e011), (513,0x5801f00f3070027013008003f81e009e020), (535,0xbf03cc1c00ba04001fc0c004f)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8950022c2184008b084d0022c38fc008b0ef70022c0bd4008b0b7f0022c130c008b00b50022c2a1c008b037b0022c022c008b0b190022c011403ef0a190232406fe1e1201bf8638806fe099e01bf831b806fe076201bf8582806fe16f601bf830f806fe08a601bf854f806fe09a601bf8365806fe0d8e01bf859a806fe0d8601bf8372806fe0dc601bf825e806fe1e5a01bf810e806fe044601bf85bf806fe0f6601bf84aa806fe186e01bf867f806fe08f601bf857f81b32033b052d00cec3cb4033b0f0900cec3be4033b05a100cec1694033b083900cec204c033b0de100cec102c033b09d900cec1b1c033b0b0900cec1b2c033b037300cec134c033b0d2100cec1b4c033b0ca500cec3ce4033b02e100cec3264033b0be300cec037c033b093d00cec2e84033b0ec900cec1024033b038b00cec103c033b07d700cec05b4033b01b100cec08bc13ad016384278058e1e5a016382cf8058e0b3a016381088058e041e016383048058e03b2016380188058e03ee016380a88058e0c6e016382678058e18e2016386b78058e1026041c80a8c3c7c02a3059f00a8c167402a30c1700a8c2a7c02a30d7300a8c134c02a306ef00a8c1b2c02a306e300a8c1b1c02a306e500a8c204c1bc1003182cc800c60b2e0031836f800c60dba0031854f800c6099e00318269800c618e200318365800c610260031836383782002f084f000bc3cb4002f0211000bc1824002f020f000bc0764002f00b7000bc0754002f001d000bc00c4002f0063000bc02d4002f0045000bc207c002d00b782cc802de0b2e00b780f8802de03de00b7836f802de182e0de2805ac02d4016f02dd005bc1084016f08130263402d607d600b5840981012002f001d000bc00c4002f0063000bc1ecc002f07db000bc3cfc002f0ef9000bc311c002f0c3d000bc0224002f00d1000bc06fc002f036f000bc1f7c002f082b000bc3c0c002f0c29000bc00ec002f003d000bc005c016b00b7005ac02d402a3049f00a8c156402a3065d00a8c1fdc02a3081300a8c130c02a3048d00a8c131c02a3049500a8c222c02a308b703d7405260d3e014983658052609a60149836980526160a0149826780526153e01498238805260f0e014982228052608ea01498427805261e5a01498784805260b2e014986bc805260c12014981568052618e2014986dc805261e720c26800dc3c2400370da3000dc1b6c00370277000dc0d4400370a87000dc392c003706eb000dc0e6400370355000dc3be4003705a7000dc167c003705a1000dc31ac0037029f000dc15f400370d1b000dc21f40037033f000dc086c00370577000dc15c40037027d000dc265c003702b3000dc1a8c0037024b000dc0a74003707af000dc0dac00370149000dc0d2c00370bcb000dc006c02a3002b00a8c007402a309f900a8c11f402a3047300a8c11b402a30bed00a8c103c02a3046b00a8c0fd402a307b700a8c213c02a307d100a8c240c02a3082900844006e0b42001b814e8006e0b4e001b81a58006e1796001b81dc8006e0782001b81e28006e076e001b81e58006e07aa001b874d8006e077e001b830e8006e118e001b80208006e109e001b840c8006e1092001b800d805460f9601518086801e20293036b00a4c1b6c02930f0900a4c2a1c02930e4b00a4c16740293059f00a4c154c02930f2d00a4c3be40293059700a4c22cc029308cd00a4c10d40293026300a4c0dec0293062900a4c16240293097700a4c052402a30b4100a8c0f1402a303cf00a8c0f5402a303bf00a8c0f4402a30ba500a8c07541755014982ce805260b3e014982a9805261e5a0149877c80526003a0149823e8052608da014985f68052608f20149823b805260fa2014980ea82eaa000305a70000c168c0003085b0000c00040293025500a4c23240bd9000181aa80006003a0001801580006018e000182d0800060b32000182d2800060b2e0001818880006000201498440805260f76014983d8805260d9a0149823480526090e014982448052609a6014984b580526153e01498246805260cae0d788000c0d54000303110000c00740003002b0000c031c00030caf0000c216c00030f3f0000c3c2400030ef90000c169c000305a30000c165c000300fd0000c1124000306cd0000c0fdc000304830000c1034000304d30000c1ed4000307870000c1b0c00030d710000c058c0003034d0000c096400030d1b0000c1a6c0003000100a4c00ec0293005d00a4c052402a302af00a8c0d6c02a3071f00a8c28e402a3011f00a8c36e402a304cd00a8c1604184d01498243805260b3e014982ce805260d9a01498269805260da60149858280526099e014986c0805260dc6014982418052608920149865780526073a0149879f805261e5a01498784805260722014982cb8052606d6014983d480526116a0149802a80526171e014982458052611fa014980a48054602a2019d8240806761b72019d856a81d9a02c7059900b1c165c02c7035500b1c007402c7002b00b1c031c02c706cd00b1c134c02c70a9f00b1c195c02c70bf700b1c216c02c70f0900b1c169c02c705a300b1c17b402c7039900b1c1ea402c708bb00b1c22d402c7048500b1c392402c703a500b1c060c031100fd8188803f610b600fd8015803f61e1200fd86d1803f6003a00fd8796803f61df200fd82d3803f60b4600fd8173803f601fa016382f68058e07320163852c8058e0f56016383d68058e11760163845a8058e08ba016381ad8058e0c72016384e38058e07e6016382318058e0f8e016381c08058e08ce016380a78058e1236016380c583c5201fb001d007ec00ac01fb0311007ec0b9c01fb00c7007ec32bc01fb085b007ec3cfc01fb0f09007ec3be401fb05a7007ec168c01fb034d007ec096401fb0d1b007ec0d0c01fb035d007ec22ec01fb02af007ec0d6c01fb0051007ec03f402c709c700b1c3b9c02c7040700b1c034c02c7045500b1c133c02c707b500b1c1b0c02c70b0500b1c35c402c705bf00b1c000402c70b8100b1c1c7c0075) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x1bf81c1806fe0b4a01bf85ed806fe05d201bf84b8806fe10ae01bf8349806fe05b20d2080a3c3c24028f0c7100a3c133c028f063700a3c0ec4028f0b0500a3c2dec028f06d700a3c1a3c028f0dd100a3c274c07a5008b80a38022e023a07468022c3c24008b0d550022c0e0c008b059d0022c167c008b05530022c165c008b052d0022c14d4008b019d0022c31c4008b06e50022c108c008b04bd0022c114c008b03b10022c133c008b06e30022c1fdc008b0db90022c18dc008b0b050022c2a7c008b06a50022c1a3c008b04d30022c1604008b02e30022c1b2c008b07630022c1b1c008b0a050022c2cd4008b016d0022c1b0c008b0d710022c2dec008b061f0022c06fc008b01630022c0e7c008b) (ReplayFast.packedGroup 2 0x3ef086100fbc204c03ef0de100fbc1b1c03ef06cb00fbc134c03ef06d300fbc2c1403ef04cf00fbc107403ef0f2d00fbc3be403ef05a100fbc169403ef0f3900fbc0b8403ef0be300fbc24f403ef0ba100fbc146403ef038b00fbc103c03ef022f00fbc1f5c036101bf8784806fe1aaa))))
def a11 : List (Nat × Nat) := [(0,0x4001e60b704f81fc09e011), (11,0xbf04001e60e105f02000fe05e02780dc05a011), (13,0x100079837c17c0b005782b013e096), (24,0x1e60e103e01680ac01c), (34,0x3cc1c207f03e016c06e01c), (69,0x8f81d80bc0570278124032016), (90,0x4001e60e103e01e0038018), (91,0x1e607f03e81ec0cc056), (126,0xf305b827c13004f01800bc03c011), (163,0xaa811007e03cc1e209d03e0120060019), (164,0x2fc0fe07982b010007f02f013c06e02c), (168,0x1b101e60e103e01a80cc01c), (177,0x2fc0f307082000fe07c02f013c06e01c), (206,0x1fa0f307081fc0b601c), (223,0x2000ff07e83e41e60e1), (251,0x2000fd079838419a07f03881780ae01c)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3b100a3c2c14028f03e900a3c114c028f0a9f00a3c134c028f06cb00a3c1b1c028f0b3500a3c1b0c028f0d7100a3c2dec028f059d00a3c167c028f055300a3c1b84028f05a500a3c168c028f096900a3c1abc028f016900a3c20fc028f05fb00a3c3554028f0f2d00a3c3be4028f059900a3c0dd4028f0d2100a3c07dc028f01470121c1fd4048707f70121c10fc04870de10121c2f3c0487001f0121c0bf4048707910121c1624048706cd0121c0c3c062d01f781ba807de1a4201f782cb807de08a601f78784807de1b7201f78638807de099e01f7831b807de076201f78582807de07d201f7854f807de09a601f78365807de0d8e01f7859a807de0d8601f786b8807de16f601f782ce807de0b3e01f782a9807de0dc201f782d2807de0b4601f784b4807de0d5e01f780b4807de107e01f782fd807de1e5a01f7877c807de150e01f78175807de1abe01f7878e807de087e01f78182807de098e01f7871a807de0f6601f78425807de08ca01f780e9807de041e01f7810b82bd2028f037500a3c3484028f059700a3c114c028f0f0900a3c36e4028f050100a3c31c4028f04cf00a3c18dc028f03b100a3c2c14028f03e900a3c2a7c028f04d300a3c1b2c028f06c700a3c2cd4028f06c300a3c35c4028f0b7b00a3c1674028f059f00a3c154c028f06e100a3c1694028f05a300a3c25a4028f06af00a3c05a4028f083f00a3c3554028f059900a3c1794028f05af00a3c0b6c028f02d900a3c1624028f0bcf00a3c38ec028f04c700a3c0c5c028f01d300a3c0c3c028f06cd00a3c203c028f07bb00a3c2c5c028f021700a340666107e019986aa806660f42019982f080666150e019982c481792023b0f09008ec31c4023b04cf008ec18dc023b03b1008ec2c14023b03e9008ec114c023b0a9f008ec134c023b06cb008ec1b1c023b0b35008ec1b0c023b0d71008ec2dec023b05fb008ec165c023b0069008ec1604023b06a5008ec36e4023b0f2d008ec3be4023b038f008ec2624023b011d00ccc066403ef051d00fbc054403ef05bd00fbc04b403ef012f00fbc072c03ef09d300fbc3a7c0169011d82cb8047608a6011d8784804761b72011d863880476099e011d831b804760762011d85828047607d2011d854f8047609a6011d8365804760d8e011d859a804760d86011d86b88047616f6011d82ce804760b3e011d82a9804760846011d83fb804760706011d837080476023a01f78502807de00f601f786c3807de0d5e01f784e9807de03720558808ec047403ef037100fbc212c03ef06eb0265404760f66011d87848047618e2011d8267804760c6e011d81d880476160a011d81f48047608a6011d854f8047609a6011d8365804760d8e011d859a804760d86011d86b88047616f6011d8796804761df2011d873e8047618b205588034c3c2400d30c710034c133c00d306370034c0ec400d30b050034c0fa400d304530034c2a7c00d304d30034c1b2c00d306c70034c2cd400d306c30034c35c400d30b7b0034c167400d3059f0034c154c00d304230034c1fdc00d30d550034c0e0c00d306e10034c3cb400d30ef90034c348400d306d70034c0dd400d302e30034c3bdc00d30d510034c1d8c00d302cb0034c1abc00d3043f0034c212c00d3061f0034c07dc00d304c30034c218400d30069008ec00c4023b011d0121c090c04c7047b0131c199404c70ef30131c37b404c706990131c0f4c04c708e90131c13bc04c707b30131c08c404c7012f00964090e1e12024386388090e099e0243831b8090e0762024385828090e07d2024382298090e153e024382698090e0d96024383638090e166a024383618090e1ae2024385bd8090e1e5a0243877c8090e0e3a024381218098e07a6026381648098e0f62026383d98098e07160263862c806c200d3059d0034c167c00d305530034c1b8400d30f090034c1fdc00d302e30034c354400d306af0034c130c00d308610034c31c400d304cf0034c18dc00d303b10034c2c1400d303e90034c114c00d30a9f0034c134c00d306cb0034c1b1c00d30b350034c1b0c00d30d710034c2dec00d30d550034c3cb400d300690131c1a7c04c7071d0131c090c04c703d30131c0b2404c709cb0131c0e2c1745006981f4801a608a600698638801a6099e0069831b801a6153e00698269801a60d9600698363801a6166a00698361801a61ae200698784801a6076200698582801a616f60069830f801a60b3a006982cf801a60aa600698370801a60fee00698171801a61aa200698357801a61096006981ba801a61aaa0069877c801a606c200698332801a61de6006986f6801a60d32006981e9801a600d208e880fbc0fa403ef045300fbc31c403ef04cf00fbc18dc03ef0a9f00fbc134c03ef06cb00fbc1b1c03ef0b3500fbc1b0c03ef0d7100fbc3c2403ef03b100fbc2c1403ef0b7b00fbc167403ef059f00fbc154c03ef042300fbc348403ef02e300fbc1d8c03ef043f00fbc187c03ef06e100fbc1fdc03ef0d5100fbc1abc03ef084b00fbc0e0c03ef0ef700fbc2a1c03ef06e500fbc1b8c03ef04bd00fbc355403ef0f2d00fbc3be403ef0c9d00fbc3c9403ef03d300fbc11ec03ef07b300fbc1f6c03ef023100fbc022403ef00cf00fbc04bc03ef0b7f00fbc248c03ef0c5f00fbc1a7403ef06cd00fbc00c403ef088d00fbc27cc03ef0ec302544058e0b3e016382ce8058e1026016386f08058e083a016383638058e0d96016382698058e0da6016385828058e099e016386c08058e0dc6016380b1807de083e01f784c8807de19320d2080b1c204c02c7042100b1c06fc02c7042500b1c067402c7003100b1c107402c7059f00b1c167402c70de100b1c1b1c02c706cb00b1c134c02c706d300b1c2c1402c704cf00b1c360402c706e300b1c3cb402c70ef900b1c168402c705a500b1c168c02c7086100b1c07dc02c70d2100b1c0b6402c70c7500b1c2f0402c707a900b1c22d402c7038700b1c161402c7033900b1c105402c706a300b1c0e2c02c701630131c08bc036d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x2b3826780ace0c6e02b381d880ace160a02b381f480ace08a602b3854f80ace09a602b3836580ace0d8e02b3859a80ace0d8602b386b880ace16f602b3837280ace0dc602b3825e80ace0b3a02b382cf80ace0aa602b3837080ace1df202b3825b80ace02be02b3842f80ace04c602b384aa80ace1aea02b3861b80ace09a202b3842b80ace06ae02b3843280ace1cba02b386f080ace0dd602b3821f80ace1ca202b3835780ace0c3e02b3842580ace030e0d568131c217c04c70f2d0131c3c2404c705970131c17ec04c707b70131c350c04c7068f0131c36e404c701330131c2e8c04c705250131c148416e5024384aa8090e0fe60c7880fbc3c2403ef05a500fbc0e7403ef0bdb00fbc0dc41cf9014787848051e18e2014782678051e0c6e014781d88051e160a014781f48051e08a60147854f8051e09a6014783658051e0d8e0147859a8051e0d86014786b88051e16f6014782fd8051e06920147825e8051e1aaa014782ce8051e0b3e014782a98051e0dc2014787968051e0722014782d28051e0b46014784b48051e107e014784508051e0d5e014780b48051e028e01f78352807de0d1e01f782c0807de1e4a01f78185807de00d201f78187807de0f7201f78366807de101e01f783dd807de16b201f78044807de019e01f78491807de019201f78502807de06be01f7806f807de000201f782c8807de093601f7814a807de0b6e01f78439812a2028f0c7100a3c133c028f0f0900a3c18dc028f) (ReplayFast.packedGroup 0 0x2b3878480ace18e2))))
def a12 : List (Nat × Nat) := [(52,0x8003f01e60e106401f00bc01c), (142,0x10007e03cc1c207c0388178038011), (163,0x3f01e60f107082b40f8011), (177,0x8003f41e60e103e01e00bc01c), (204,0x3c41d80e106783241600a0), (251,0x8003fc1f80f303e0180060020), (289,0x15f81e60e105802b4020004), (305,0x69a2aa03cc0e206102f013c044011), (345,0x4001f80f307002b40f8071)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb050011c0fa4004704530011c2a7c004704d30011c1b2c004706c70011c2cd4004706c30011c35c400470b7b0011c008c005b04c30016c00b4015b09550034c258c00d30c9d0690400b60b3a002d82cf800b60aa6002d8370800b61e12002d82d2800b60b46002d8011800b60986002d84b4800b60d5e002d8016801a6015a00698638801a6099e0069831b801a6076200698582801a607d200698229801a6153e00698269801a60d9600698363801a6166a00698361801a61ae2006985bd801a61e5a0069877c801a60b2e006982fd801a6028e0069823d801a6003a00698031801a606aa006983d9801a6109600698034804760462011d82c0804760112011d8097804760d4a011d862f836e20047002d0011c02b4004703830011c3c2400470c710011c133c004706370011c0ec400470b050011c0fa4004704530011c2a7c004704d30011c1b2c004706c70011c2cd4004706c30011c35c400470b7b0011c3c7c004704bd0011c35cc004706e50011c1b8c0047059d0011c167c004705530011c1b8400470f2d0011c3be400470023008ec17ec023b07b1008ec04740323006300c8c1ee40323069f00c8c07dc032306af00c8c21840323019100d0c123c034304a900d0c17a403430ad100d0c203c034309a500d0c28ec034306ef00d0c396c03430e5700d0c07140ca1019183dc806460f62019182fd80646069201918796806461df20191810b80646045e019185ac80646135a019185d1806460a4a068e8016c02b4005b0f090016c31c4005b04cf0016c18dc005b03b10016c2c14005b03e90016c114c005b0a9f0016c134c005b06cb0016c1b1c005b0b350016c1b0c005b0d710016c2dec005b04ad0016c12f4005b059d0016c167c005b05530016c1b84005b0f2d0016c3be4005b03910016c0e7c005b0ebd0016c3cec005b083d0016c20fc005b07e70016c0d0c005b04a90016c131c005b04c30016c1abc005b05bf0016c123c005b00230016c00b403230b8100c8c08ac0323022f00c8c1ec40323012d00c8c2e8c032301af00c8c3a7c0323051d00c8c15840323019103b5402b61e1200ad8638802b6099e00ad831b802b6076200ad8582802b607d200ad8229802b6153e00ad8269802b60d9600ad8363802b6166a00ad8361802b61ae200ad85bd802b60dca00ad8371802b6097a00ad85ba802b602d200ad8502802b6099600ad83f38271a004703b10011c114c00470c710011c133c004706370011c2a7c004704d30011c1b2c004706c70011c2cd4004706c30011c255400470f090011c1fcc0047071d0011c11ec00470b050011c0fa400470d710011c2dec00470f1f0011c12f400470d730011c1b94004706e30011c16740047059f0011c154c004706e10011c008c015b08950056c02b40343019b00d0c1abc0343018f00d0c08bc0343048f00d0c12a40343008d00d0c383c03430e0900d0c378403430819071d4066e1e12019b86ba8066e0fe6019b86aa8066e0b4a019b85ed8066e05d2019b84b88066e1aa2019b86e18066e152a019b82c58066e0b220d208011c3c24004707f30011c1c740047047b0011c1f5c004703830011c008c0337039f00cdc221403370861073e4008e1e12002383f98008e0e3a0023823d8008e0706002386388008e099e0023831b8008e0762002385828008e07d2002382298008e153e002382698008e0d96002383638008e166a002383618008e1ae2002385bd8008e0b32002380568008e0046019b830f8066e0bf2019b85028066e0d9a019b806f8066e1c2e019b84478066e179e019b82c88260a015b0f090056c31c4015b04cf0056c18dc015b03b10056c2c14015b03e90056c114c015b0a9f0056c134c015b06cb0056c1b1c015b0b350056c1b0c015b0d710056c2dec015b0f1f0056c12f4015b0d730056c1b94015b06e30056c1674015b059f0056c154c015b06e10056c3cec015b07e70056c12a4015b06af0056c123c015b022f00c74008e1e12002383f98008e0e3a0023823d8008e0fae002381c18008e18e2002382678008e0c6e002381d88008e160a002381f48008e08a60023854f8008e09a6002383658008e0d8e0023859a8008e0d86002386b88008e16f60023878f8008e097a002386b98008e0dca002383718008e0b3a002382cf8008e0aa6002383708008e03ee002383578008e031e002380e28008e045e002380dd8008e037a002380e58008e0386002382478008e0952002380468008e1c1e002387048008e1bc200238011838ea011b088f07994008e1e12002383f98008e0e3a0023823d8008e118e002381a98008e0fae002386ba8008e1aaa002386388008e099e002385828008e0b4e002382d08008e069e002381a58008e015a0023836b8008e0d1e002385508008e0046008d80d08023608ca008d814e802360172008d85e580236011a04948056c3c24015b07f30056c1c74015b047b0056c231c015b059d0056c167c015b05530056c1b84015b03830056c1f5c015b01f70056c1abc015b0c710056c133c015b06370056c0ec4015b0b050056c0fa4015b04530056c2a7c015b04d30056c1b2c015b06c70056c2cd4015b06c30056c35c4015b0b7b0056c3c7c015b04bd0056c35cc015b06e50056c1b8c015b0f2d0056c0dcc015b0d210056c0b64015b06ef0056c32ec015b019b0056c1b34015b088f0056c260c015b03450056c08f4015b00bd0056c02b40d3102d981b980b661a4202d9878480b660fe602d9838e80b6608f602d9846380b661aea02d986aa80b6607d202d9822980b6618e202d9826780b660c6e02d9854f80b6609a602d9836580b660d8e02d9859a80b660d8602d986b880b66076202d9879680b661df202d982cc80b660b2e02d985d980b66125202d9809680b660d9a02d9844780b66130602d981a280b661cc602d982c880b660efa02d9823280b6601be02d9836e80b66186a043e80c7c1f5c031f0f2d00c7c3be4031f059f00c7c1674031f09d500c7c06bc031f01b100c7c1a3c031f018f016cc066c0ddd) (ReplayFast.packedGroup 3 0x18b0056c00b4015b0d190056c31e4015b0c310056c3494015b047b0056c1b34015b06990056c1f74006d002d8638800b6099e002d831b800b6153e002d8269800b60d96002d8363800b61e12002d8452800b61c1e002d86f0800b60046002d825b800b6161a002d871d800b6102a002d86ba800b61a9e002d81d8800b6160a002d81f4800b608a6002d859a800b60d86002d86b8800b616f6002d8372800b60dc6002d825e800b602be002d82ce800b60b3e002d82a9800b60dc2002d82cb800b60d4a002d8605800b61b72002d85ae800b6152a002d84e6800b61416002d8375800b6087e002d80c3800b60d5e002d830f800b610960d568011c3c2400470c710011c133c004706370011c0ec40047))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xc710056c133c015b06370056c2a7c015b04d30056c1b2c015b06c70056c3c24015b03b10056c114c015b0b350056c1b0c015b09550056c2c34015b0e3b0056c008c015b04b70056c2c14015b03e90056c35c4015b0b7b0056c1b94015b06e30056c12f4015b015f0056c2294015b0e0f0056c3784015b0ef90056c2054015b08490056c3944015b) (ReplayFast.packedGroup 0 0x15b))))
def a13 : List (Nat × Nat) := [(17,0x7e03cc1c207c), (22,0x1f80f3078833012207c), (52,0x1e20e1067824409e010), (70,0xf305d82c4158091), (86,0x3f01e60f105001fc0f8010), (199,0xe8471734d05c01e608003f81c409e02d), (205,0x2bf04001fe0f30708244024010)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x52905ef405361e12014d8351805360d2a014d830a80536057a014d8770805360dae014d8269805361cca014d877f805360d96014d86b8805360d8e014d859a81b0a028f06cb00a3c0dac028f07cf00a3c20b4028f06c900a3c1a84028f08bf00a3c09e414c10143878f8050e1ae6014387968050e0b3e014382ce8050e0b2e014381088050e041e014380f88050e03de014386d78050e03ae06ee8097c3554025f03490097c0dcc025f0b590097c3484025f0de10097c3c94025f0a870788404761e5a011d877c804760372011d80e5804760076011d84cc804760c2a011d809680476000a011d8276816fa015b06cb0056c0dac015b08b90056c22cc015b08b70056c1b24015b03a50056c1a84015b07d10056c20bc0211002d8369800b609a6002d8365800b60d8e002d8784800b61df2002d82d0800b60b32002d82d1800b60b2e002d86a5800b6155a002d878a800b60d1e002d81bd800b616f2002d80a1800b6029a002d836e800b61c76002d8267800b61c72002d845980c9a0047059d0011c167c004705530011c1b8400470f2d0011c3c2400470ef90011c1684004705a30011c0fa400470c710011c1b94004704bd0011c114c004703b10011c133c004706e30011c18dc00470b050011c2a7c004704d30011c1b2c004706c70011c2cd4004706c30011c35c400470b7b0011c008c005b04b70016c057c005b002d0056c17ec015b07b70056c098c015b04c30056c02b4023b06af008ec2124023b011d0097c3c54025f037b0097c2de4025f04c70097c20ec025f03270097c22d4025f08b30097c126c025f0e3b0097c213c025f0a63075d40476023a012f8011804be096e012f82ce804be0b3e012f82a9804be0dc2012f8056804be0d5e012f8424804be005a012f83db804be1e12012f8638804be099e012f831b804be0762012f8582804be07d2012f8229804be153e012f8269804be0d96012f8363804be166a012f8361804be1ae2012f85bd804be0bf6012f8372804be0dc6012f825e804be02be012f8796804be1df2012f82d3804be0b4a012f80c1804be0316012f8116804be0462012f8247804be0d3e012f8254804be10e6012f8568804be1626012f815c804be101e012f81af80322023b0023008ec12dc023b059d008ec167c023b0553008ec1b84023b00ad008ec1abc023b0849008ec00b4023b07b7008ec3c24023b0c71008ec133c023b0637008ec0ec4023b0b05008ec0fa4023b0453008ec2a7c023b04d3008ec1b2c023b06c7008ec2cd4023b06c3008ec35c4023b0b7b008ec17ec023b06e5008ec1b8c023b04bd008ec057c023b0f2d008ec3be4023b011d0097c061c025f01830097c062c025f022d0097c08c4025f048f0097c1a7c025f04a90097c2b44025f0b130097c1ff4025f0923021f404761082011d83d3804760046011d825b804760b3a011d82cf804760aa6011d837080476015a011d8357804761092011d8016804760f6e011d87848047618e2011d8267804760c6e011d81d880476160a011d81f48047608a6011d854f8047609a6011d8365804760d8e011d859a804760d86011d86b88047616f6011d8372804760dc6011d825e8047602be011d877c804760b42011d82d1804761e2a011d81bd8047616f2011d81938131a015b04530056c31c4015b04cf0056c2c14015b03e90056c18dc015b0a9f0056c134c015b06cb0056c1b1c015b0b350056c1b0c015b0d710056c3c24015b03b10056c2dec015b06e50056c1b8c015b04bd0056c008c015b04b70056c057c015b002d0056c098c015b04c30056c1edc015b05fb0056c3cb4015b03910056c1694015b0b6d0056c0c34015b07e30056c2f6c015b043f0056c3cbc015b07e90056c1fc4015b06cd0056c12a4015b049b0056c1eec015b0b7f0056c03440b6d002d8011800b6096e002d8784800b618e2002d8267800b60c6e002d81d8800b6160a002d81f4800b608a6002d854f800b609a6002d8365800b60d8e002d859a800b60d86002d86b8800b616f6002d82d2800b612aa002d808e800b6005a00ad8265802b6015a0bda8016c00b4025f04c30097c008c025f03b10097c31c4025f04cf0097c2c14025f04530097c18dc025f0a9f0097c134c025f06cb0097c1b1c025f0b350097c0fa4025f06c30097c35c4025f0f090097c2dec025f04b70097c2554025f011d0097c0acc025f047b0097c217c025f06e50097c1b8c025f04bd0097c057c025f0f1f0097c35cc025f0ef90097c063c025f022f0097c0734025f048f0097c12a4025f008d0097c383c025f0e090097c3784025f0e3b0097c22741ca1011d8784804761aea011d842280476108e011d875e8047616ba011d86ae804761306011d811e8302a015b00230056c12dc015b002d0056c130c015b085f0056c3c24015b03b10056c114c015b0c710056c133c015b06370056c2a7c015b04d30056c1b2c015b06c70056c2cd4015b06c30056c2554015b0d750056c2c14015b03e90056c35c4015b0b7b0056c3cb4015b08410056c2154015b08570056c1f94015b07e90056c1fbc015b07f10056c0acc015b0e090056c3574015b043f0056c12a4015b06cd0056c3a3c015b049b0056c11ec015b0e3b0056c202c015b081f0552400b61e12002d81d8800b608a6002d8638800b6099e002d831b800b6153e002d8269800b60d96002d8363800b6166a002d8361800b612aa002d86a7800b607d2002d82d2800b6114a002d8016802b61a3200ad8056804760996011d85ed804761a3a011d82c98370a015b0c710056c133c015b06370056c2a7c015b04d30056c1b2c015b06c70056c0ec4015b04530056c2cd4015b06c30056c2554015b0f090056c2294015b0e0f0056c3784015b00230056c12dc015b0b0d0056c38ec015b08150056c2c14015b03e90056c35c4015b0b7b0056c1b94015b06e30056c12f4015b015f0056c3be4015b05990056c2124015b0e510056c08b4015b048f0056c12a4015b00ad008ec215c023b0863008ec2194023b099d008ec2e3c12b5) (ReplayFast.packedGroup 3 0x86b000fc1ebc003f0371000fc0324003f06cd000fc1fbc003f0859000fc2814003f0171053e4006609a600198365800660d8e001981c08006609aa00198311800661e5a00198784800660b2e001986dc80066003e0019800c806ee14aa01bb86f0806ee0d3201bb8502806ee188201bb861c806ee1b4601bb864d806ee0b8601bb8366806ee1892069c80d0c3be40343021700d0c00ec0343022b00d0c136c03430f2d00d0c06440343068f00d0c00640343051f00d0c16fc034304e10096406461df20191810b806460076019181158064609b601918796806460c2a0191800280646025a01918276816fa031f0a9f00c7c1664031f059700c7c3b84031f0a0900c7c1604031f06df00c7c309c031f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2230007c0874001f0f2d0007c1894001f06d30007c0684001f04d30007c1b2c001f06c70007c2cd4001f06c30007c08c4001f069f0007c0064001f068f0007c1854001f000f0008c001400230011000fc1a54003f0e3b000fc16fc003f06c9000fc2d64003f08bd000fc0d0c003f04e9000fc13ac003f08bf000fc3784003f0ebd000fc2024003f) (ReplayFast.packedGroup 1 0x1f04d50007c188c001f02170007c3be4001f003d0007c00ec001f0f030007c0d24001f))))
def a14 : List (Nat × Nat) := [(7,0x34d15502fe0f3018008002200e), (17,0x3f01e607c), (22,0x1a682c010007982000fa06102f0088040011), (86,0xc400f907982e410007d01f008002200e), (142,0x15502e20f302f013c092030010004401c004), (151,0x1740aa811008003c41d20e106782b40c004f02480c002200e), (161,0x7420bf03cc10007f03e81900bc03e), (163,0xc400e805682200f2039), (166,0x2aa84401e604e018008002200e), (199,0x33983cc098048), (200,0xaa817f0798178092030010004401c00d)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1d385f780616030a01d387a18074e04360d1a80c2c1b4c030b0eff00c2c3994030b0f0900c2c1664030b059700c2c2f84030b05d500c2c3014030b06c300c2c02a4030b001d00c2c35ac030b088f00c2c383c030b0e0900c2c056c030b056d00c2c0a04030b095b050f4056e0b2e015b868d8056e0bba015b85c78056e0f5205f68054c3c24015306a30054c1a54015302bf0054c0af40153069b0054c048c1dc10041842580106008200a9821481dfa0083080f0020c21440083084f0020c212c008303710020c3c24008300410054c2fa401530be50054c11fc015306cb0054c2b4401530f430054c1a7c01530d1b0054c006c01530b410054c0074015306a30054c0afc0d29001b87a18006e1a36001b879d8006e1e12001b86d18006e1a9e001b84478006e139a001b82b78006e00360cb08020c0dc40083084f0020c21440083080f0020c0734008306d30020c3bfc00830e650020c2cd4008306c30020c35c400830f090020c368c0083084b0020c169c008305990020c168c008305970020c056c008304810020c2f8c008305cf0020c05bc008302810020c1b2c0083069b0020c346c008302690020c17b4008300a90020c06140083004100e9c105c03a70c9b00e9c2a1c03a702cb00e9c1e5c03a7024100e9c1a7c03a7057b00e9c0a6403a7001d00e9c260c1681018584238061610c6018581398061610ca018580008280a008303710020c169c008305a30020c3c24008308510020c203c0083015b0020c12040083016f0020c0a0400830d1b0020c09a4008305ed0020c0954008303530020c0d2c0083084f0020c0734008306d30020c399400830eff0020c2cd4008306c30020c35c4008305970020c1664008305cf0020c1a6c008300a90020c2f8c008306cb0020c0414008306c90020c38ec008300070020c0d340083035b0020c220c008308810020c21fc0083004100c2c210c030b087700c2c0004030b0b4100c2c260c030b057b00c2c15e4030b0d7700c2c2a1c0ad500a98784802a60b2e00a9834a802a61a1600a9851c836e200830be30020c1b2c008306c90020c3be4008305a70020c1684008302a70020c1a8400830ced0020c01040153005b0054c0174015300a900c2c335c030b046f00c2c30dc030b089100c2c0a2c030b0b4100c2c25b4030b0345001c4056e06e2015b84278056e10a2015b84078056e039a015b83698056e1cca015b859a8056e0d86015b877f8056e160a015b84258056e110a015b84418056e0b4e015b82d18056e1e76015b86208056e02b60185868d8061604360185812c806160bee0185852c806160f4a018583d4806160f56018582bb806161daa018583518061600020c7880adc3c2402b70da300adc3be402b705a700adc169402b70b8f00adc09ac02b70f4300adc218c02b7087700adc21b402b7087900adc21cc02b7043100adc09dc02b7027500adc2afc02b70be700adc2fdc02b7002300adc1a7c02b706a900adc095402b7038100adc15ec02b7015b00c2c38ec030b05c100c2c260c030b004100c2c061403a7090505a04073609a601cd834e807360b8601cd836680736043601cd87a18346a028707bf00a1c056c028708c300a1c227402870ef900a1c17040287020d00a1c2acc0287018500a1c2d3402870c7f00a1c08b40287018700a1c0e0c02870f2d00a1c169c028705a100a1c1664028705a300a1c165c0287014300e6c073403a7020f00e9c35e403a706e300e9c07cc03a701f100e9c2a7c03a705c300e9c134c03a70f3b00e9c1b2c03a706c700e9c074c03af06dd00ebc02dc03af0afd00ebc133c03af055f00ebc264c03af01d900ebc2cd403af069500ebc38e403af069d00ebc1b0c03af08b500ebc200403af05ed00ebc35c403af0c7500ebc0c9c03af02af00ebc0d3403af0b0f00ebc15cc03af025500ebc1a6c03af016505024074e09a601d383658074e0d8e01d3879d8074e073a01d381c18074e1e5a01d3877c8074e0b4e01d382d08074e0b4a01d382d18074e0b2e01d382eb8074e03b601d380e98075e0a8601d7834e8075e0d5a01d7834a8075e116a01d784008075e0bda01d781938075e037e01d781578075e161e01d782b98075e04aa01d7868d8075e140a01d783bb8075e010601d7874a8075e06a205da80e6c3cb4039b0ef900e6c1704039b022d0108407161e1201c58707807161c1201c581a5807160d9601c58363807161c7601c586f0807161aea01c586a7807160b4e01c582d080716130601c5838e80716068a01c5873180716053a01c5803880716179601c5802081a8202970ef900a5c05ec02970aad00a5c07140297014b03474072e1e1201cb844e8072e0f4601cb82048072e1c1e03ba80e2c3be4038b059900e2c165c038b0b3b0678406f60b4a01bd8784806f617b601bd83f7806f610aa01bd8429806f60f4e01bd80e2806f6031601bd8067806f61df201bd82d0806f60b3201bd82d1806f60b2e01bd8748806f6037a01cb80e18072e1ab601cb84b48072e061a01cb868e8072e0d5201cb83768072e1abe01cb81c08072e039601cd83db807361e2a01cd82e080736007601cd801e8073606f601cd81bf80736196a01cd8193807361ce601cd871c80736004601cd859d833c2039707bf00e5c1f1c0397002300e5c38e40397030900e5c0c041a4101c382cf8070e0b3a01c383788070e09760d8080dfc1684037f05a300dfc0ca4037f05890193406f60b4a01bd8784806f617b601bd80dd806f610be01bd842e806f61d0201bd8354806f6037e0e3880ddc3be403770f2d00ddc18440377038f00ddc214c037707a700ddc1684037705a500ddc168c037701b100ddc06bc0377038b00ddc0e1c0377033900ddc0ca41d6d01a1877c80686073e01a183f6806860fd60eb6800fc0d8c003f07e9000fc1fc4003f0be3000fc312417c900198351800660d2a0019815f83bb20023022b0008c085c0023021d0008c3cb400230ef90008c1664002305970008c140c002306150008c2fac002306950008c05ac0dbd) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x5ed00e9c0abc03a7002300e9c0d6c03a7057300e9c346c03a701d700e9c368c03a7026b00e9c09d403a70abf00e9c07f403a7038100e9c15ec03a706a900e9c260c03a7014300e9c0ee403a7041100e9c1f6c03a501d783698075e1dfe01d787328075e1e1201d782cb8075e17c201d786028075e0bba01d783618075e015201d787048075e003a095480e9c0db403a7004100e9c3cb403a70f0900e9c169c03a705a500e9c368c03a7026b00e9c09d403a70abf00e9c07f403a7038100e9c0d7c03a706a900e9c050c03a700cb00e9c157403a7022306bc4010606e20041842580106109e0041842880106101e004180208074e0d8e01d383658074e17ee01d382698074e17c601d385f28074e0bd2) (ReplayFast.packedGroup 2 0x1d387968074e0b4e01d382d28074e04aa01d381358074e1c7601d3855f8074e104a01d3840c8074e06be01d3808a8032a030b036100c2c2004030b004100c2c3c24030b05a700c2c1694030b05a300c2c1b4c030b0a9f00c2c061403a70b0500e9c32bc03a70f3300e9c3b5403a707a900e9c218c03a7080700e9c21b403a7))))
def a15 : List (Nat × Nat) := [(8,0x1a6c2fe0f302b012407c030010007c02200e), (12,0x2aa033c09c009), (13,0x3cc17c0bb05782b013e091), (15,0x6212aa04b81fe0bf03700c005e00e), (32,0x3cc0fe03f), (84,0x6732aa03cc09c004), (161,0x3cc0fe07d030817807c01d), (165,0x16007982000fa079030817809e020), (173,0x3cc17c0bb05b8278130086), (194,0x19cc1e60bb05b81fc05a01e), (208,0x7030b804041fe0f3078019009e011), (221,0xe0617008003cc17e080038813c060011), (222,0x70337784bc2000ff079813c060011), (223,0x10007c83cc1920b8), (225,0x38183cc1e0070), (226,0x62008e03cc1600a00488170078020), (229,0x1e60b004f0184042010), (230,0x19c81e60be04f80e806c02e), (233,0x17401e60bb05b827c12e08b04000f807803501800bc04c01d)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x26b852a809ae041a026b81f1809ae0dba026b836f809ae1d66026b816e809ae099e026b854f809ae19be026b871c809ae09a6026b80e4809ae105a06a08120c169c048305a50120c020c04830adb0120c0d4404830d710120c176c0483040d0361408361e12020d86ad808360b32020d82cb808360702020d80b68083614aa020d8168808360dbe020d818780836153e020d826981b3203ef034300fbc1ecc03ef07db00fbc010403ef0f2d00fbc169c03ef059900fbc169403ef059700fbc008403ef008900fbc033c03ef0c4700fbc021c03ef091b00fbc05b403ef0a5500fbc0d4403ef06df00fbc176c03ef0a9f00fbc134c0d99002183ed800861df200218480800861e060021801e800860076002181ec800860042049e80c3c0614030f035500c3c2004030f004100c3c3c24030f05a700c3c1664030f05a300c3c165c030f018700fbc1ea403ef087700fbc201c03ef086d00fbc17b403ef02af00fbc008c03ef034d00fbc15cc03ef0d1b00fbc177403ef034300fbc382403ef05e700fbc0ee403ef0b4100fbc3a6c03ef0bd300fbc0f3403ef089f00fbc1b1c03ef0a4700fbc1b2c03ef04d300fbc2a7c03ef00a900fbc05c403ef077700fbc08741af1018780ad8061e1002018780c28061e006a018781aa8061e0082018787848061e0b4e018782cc8061e0b46018785c78061e0c8e0187876a8061e1a36018781a88061e12b6018780828061e0502018781578061e14b2018781b58061e0f4a0187845a8061e1192018784658061e0aea018787078061e07a2018781db8061e0c3a018783518061e17a6018781df8061e109a0187840b8061e1056018780b88061e0c3e018783e58233a02b7080100adc061402b7003500adc0d5402b70f2d00adc3c2402b705a700adc166402b705a500adc1a7c02b70bef00adc096c02b703dd00adc11d402b703a900adc1b2c02b706c300adc134c02b70d7100adc2a7c02b700a900adc05c402b7061f00adc061c02b70b4100adc023402b70e0900adc383c02b703f500adc056c03ef081700fbc3b6c03ef056d00fbc008c03ef095b00fbc21b4056d018780c28061e10020187801a8061e07ba0187812d8061e0d86018786b88061e0d3e018783658061e09a6018781d48061e01520187830f8061e02e2018780208061e0b4e018782d28061e0f66018780c3807de010201f78623807de06a201f781a6807de056e01f783d4817da030f018500c3c1ecc030f080100c3c00d4030f03dd00c3c096c030f06c300c3c35c4030f069f00c3c1b2c030f04d300c3c0ea4030f00a900c3c187c030f017100c3c2a7c030f047100c3c1e1c030f047500c3c0104030f0ef900c3c0224030f021d00c3c35e4030f002300c3c3ce4030f086d00c3c309c030f0ed500c3c2bd4030f010505f6400d606aa0035879d800d60b3e003582ce800d60b32003582f4800d610e600358657800d614f2003585c7800d60c8e003581af800d61a36003581a8800d612b60035819f800d6006a018780178061e15a2018782068061e090e018781ef8061e09a6018783618061e0da60187854f8061e1ae2018785828061e0152018782678061e030e0d808017c1ecc005f00410017c3cb4005f0f090017c3be4005f002f00fbc1eec03ef00c900fbc034403ef00cf00fbc159403ef003b00fbc0534003100358784800d603a6003581af800d6195e003581aa800d6008200358796800d61df2003582d0800d60b4a003585a0800d61d36003585e9800d60786003581e6800d60d8e0035801a807de0d9601f78269807de0da601f7854f807de015201f78582807de02e201f780f8807de1af201f786f8807de004601f781bf807de05ca01f7819c807de19f201f78354807de071601f78146807de1d9201f780e581e7a03e3021d00f8c088c03e3008100f8c226c019101d386ba81342030f017100c3c121c030f004100c3c1594030f018700e9c087403a70d7900e9c37c403a7002300e9c0dfc03a702e500e9c31dc03a7065502424061610020185879d806160b4e018582d180616030a01d380e9807c603de01f180e6807c61a3601f1810d807c604b201f18206807c608d201f182fb807c614b201f18361807c60f4a01f183d5807c60aee01f1863c807c6000206a280f7c306c03df05e902164074e030a01d384008074e1e7601d387848074e0b3201d381b18074e195e01d380e9807be085201ef85f0807be07b601ef8216807be0d8601ef8439807be14f201ef85c7807be0c8e01ef81af807be12b601ef80f7807c61ad601f1860a81c7203df043b00f7c167c03df059d00f7c075c03df06c700f7c1b2c03df04d300f7c1b4c03df0b0500f7c133c03df0d8100f7c10a403df03db00f7c301403df036300f7c32bc03df00a900f7c344c03df0a9f00f7c166403df059700f7c195c03df004100f7c3cb403df07bb00f7c032403df018b00f7c088c03df0d7900f7c37c403df002300f7c0dfc03df02e500f7c31dc03df0655021c4074e06c601d384008074e1e7601d380208074e1e1201d3877c8074e0b4e01d382d18074e1b4601d384cb8074e039a01d3868d8074e04b201d381cc8074e0bee01d3852c8074e06d601d383d48074e0f5601d3845a8074e119201d3845d8074e119601d382bb8074e1daa01d3831c8074e1c9201d383518074e0e3a01d381c08074e000201d381db8074e077e01d3830e8074e077201d381e88074e079601d3840c8074e0f9a01d384148074e029e0a1080e6c265c039b0f0900e6c368c039b004100e6c2e3c039b026b00e6c218c039b086d00e6c21cc039b027500e6c07f4039b002300e6c103c039b047300e6c0e040285018584008061606da018581b4806160082018582d3806160b46018581b080616030a01cd8269807360d9601cd83638073603ae01cd80e68074e132e01d381b18074e0fba01d386f08074e1daa01d384638074e0f5201d384368074e10f201d382f68074e055e01d380118074e0d4201d3812c8074e06b601d383e18074e03a60d1a80ebc10a40efd) (ReplayFast.packedGroup 3 0x24181d2809061e06024185fa809060d3202418415809061d6602418430830f203ef018500fbc061c03ef07b300fbc056c03ef07db00fbc0d2403ef035500fbc200403ef0f3b00fbc010403ef0f2d00fbc3c2403ef05a700fbc168c03ef059700fbc1ea403ef036f00fbc201c03ef086d00fbc21e403ef05ed00fbc0abc03ef002300fbc0d3403ef035b00fbc15cc03ef07c300fbc346c03ef05dd00fbc0d0c03ef01f70120c0d1c04830b850120c324c04830a470120c330c048306a30120c1a54048302bd0120c3484048302c70120c09ac048302410139c087404e702110139c083c04e705430139c157c016d026b83e1809ae0082026b8796809ae1df2026b82cc809ae0b2e026b80b6809ae02ce))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x15b80c28056e06aa015b801a8056e02b6018780c3807de0fb601f783d9807de03ee024185c7809060c8e0241876a809061a36024181a8809061ac202418082809060502024181578090614b2024181b5809060f4a02418464809061196024181a6809060aea02418635809060d46024181878090602e202418649809060aca02418474809060112) (ReplayFast.packedGroup 0 0x15b80208056e1e12015b877c8056e0b4e015b82d18056e1002))))
def a16 : List (Nat × Nat) := [(16,0x8803cc13802d010004401c00a), (23,0x3cc0fe02f015007c034011), (26,0x1e60be05d82b40fe01f), (173,0x7982ec16e07f), (230,0x3cc17c0bb04f822c0fe02c), (233,0x6782b413a091), (235,0x2e803cc13c01e), (247,0x1e60bb04f00b805801e), (248,0x17f037017807c02f015007c03400e), (262,0xf3078832811c07f02f813805c01f)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1e0813cc060c04f30171013cc3cfc04f307b3013cc0d5404f3015b013cc169c04f305a3013cc1eec04f307d1013cc062c04f304d3013cc2f8c04f30273013cc1b4c04f30a9f013cc087404f30e65013cc311c04f30b0b013cc0d3404f30d71013cc296404f306c3013cc2cd404f3040d013cc09ec17e1000583d98001602b600058796800161df2000582cc800160b2e00058002809e6007602798453809e6031602798269809e617c60279854f809e61af606de8002c3be4000b0f030002c060c000b01710002c3cfc000b01870002c15b4000b07b30002c056c000b05990002c165c000b0005013cc2bf404f306df013cc2a7c04f304d3013cc1b2c04f306c7013cc2cd404f306c3013cc35c404f3069b013cc000c04f304df013cc1b2404f30c47013cc034404f3021d013cc27dc04f3026b013cc22340209000580b8800160f660005802080016000a0279827e809e609fe02798226809e603f602798035809e613e602798080803ca000b01710002c3cfc000b07b30002c3cb4000b0f090002c165c000b0db90002c0904000b0d7b0002c27cc000b08610002c0874000b02730002c1b2c000b06c70002c2cd4000b06c30002c35c4000b069b0002c001404f3068f013cc3c341d91024182e18090604ba024180c7809060d8602418002809061ae2069a80dcc060c0373017100dcc3cfc0373018700dcc15b40373034300dcc1ecc0373015b00dcc0da403730f0900dcc165c037301b90120c090404f302790146c170c051b044d0146c2f8c051b0db90146c062c051b061500c7409e61df202798781809e60f6602798020809e61e5a027980fd809e600d6027986bd809e613e602798453809e6118202798426809e602020279810e809e6007602798529809e6106202798270809e60abe027983ae8077204830ef90120c1664048305970120c2bf4048306df0120c2a7c048304d30120c1b2c0483018b0120c1b1c0483003b0120c2cd404830eed0120c1b0c1ae101b9877c806e61e0601b980b8806e61e7e01b983d9806e6008201b98796806e60a8a01b9851c806e60a8601b98623806e60d3601b9810e806e61ae201b98107806e604e601b981b2806e6195601b98453806e60f8601b98365806e607c601b98759806e6007a01b98011806e619f201b9840982a5a0307018700c1c15b40307034300c1c1ecc0307015b00c1c3cb403070f0900c1c16640307059700c1c1a8c0307069500c1c0af403070d2100c1c0dd403070d0b00c1c06e4030701830120c0534048308a70120c062c04830d7b0120c134c04830a9f0120c3b8404830121036f4060e0f66018380208060e1e5a0183877c8060e0722018382cf8060e0b3a018382cc8060e0b2e018380448060e03060241810b80906188e0241856d8090602aa024184f98090609ca024182a2809061446024183138090615fa024186d7809060eca024183718090614560241820c8090619ea0241840980f8a0373018700dcc15b40373015b00dcc3c24037306a300dcc1a54037302bd00dcc34840373037500dcc342c037302c700dcc1ecc0373004100dcc3cb40373059f00dcc16740373059900dcc165c0373016d00dcc2954037306dd00dcc1b7c037304cf00dcc305c03730a9f00dcc134c0373018b00dcc0534037300cf00dcc06e40483020d0120c184c048300c90120c02bc1add020d82cb808360b32020d80b68083614aa020d836f80836153e020d8269808360d96020d80b3808360dba020d835480836099e020d8784808360d46020d834a80836057a020d8796808361df2020d82ce808360b42020d82d1808360d9a020d86b080836111a020d810680906020a0241832d809060386024183648090610c20241862a809061c720241841e80906116a032880c5c1b2c031707bb00c5c1f44031706cd00c5c1b240317088d0082405361e12014d877c80536029a018b800c800ea030f0f0900c3c346c030f018700c5c05c4031706a300c5c0afc0d290187868d8061e02b6018780208061e1e5a0187877c8061e0b4e018782d18061e030e018b80c58090601120241806880906043a02418781809060d3202418120809e614b2027982ba809e604ae02798351809e604e602798365809e6074a0279845d809e6055e02798446809e60d9a027983dd809e60f22027982758032204e704d30139c061417c5026b8240809ae0d9a026b80c28134a0483015b0120c010404830f2d0120c0d6c048305770120c0a04048306a30120c07dc048304810120c1b34048301850269407de0f76098a80c5c346c0317018700c5c1ecc0317015b00c5c010403170f2d00c5c3be4031705a700c5c168c03170c4700c5c02040317034d00c5c29640317028100c5c32bc0317069900c5c019c031704e900c5c1e440901018783d98061e02b6018780208061e1e5a0187878f8061e1df2018782d38061e0b3e018782ce8061e0b46018780c38062e188e018b856d8062e069a018b86b88062e14b2018b83618062e06b6018b82b88062e0aee018b813f8062e0502018b812e8062e081a018b83518062e02aa018b84f98062e0f76018b81298062e1236018b80678062e031601f78111807de128201f780c2807de09a601f78365807de0d8e01f781d2807de0d9201f7859a807de1d5e01f78435807de119201f7852b807de0aaa01f782ab807de1cca01f7857e807de1a0a01f7836b807de0d1e01f786b7807de0a7a01f7816d807de0a460e7680c3c3cb4030f05a700c3c168c030f00d100c3c061c03ef0a5900fbc0d6c03ef057700fbc0a0403ef06a300fbc3cfc03ef0d7100fbc1b0c03ef040d00fbc1eec12350187810e8061e01a2018780448061e02b6018780208061e0b4e018782d18061e0aea0187812b8061e0ae6018783518061e1e7e018786b88061e0d860187812e8061e030a018782698061e0d96018783638061e074a0187859a8061e1176018785398061e08920187844680aba030b0f2d00c2c1b4c030b05c900c2c2c14030b0ad500c2c133c030b086100c2c3c340385) (ReplayFast.packedGroup 3 0xef900f0c1ecc03c30f0300f0c09e403c3003b00f0c001403c3018300f0c05c403c3018700f0c15b403c3004100f0c3cb403c3069b00f0c285403c3000300f0c27dc03c306c900f0c1b3403c3088d0082401260f660049877c801261e060049813c80126007a00498002801260372004980c18012602e20049879f80126030e004981a18012606aa004980ad801261e5a004982d3801260b46004982698012617c600498139801260da60049854f80126043a004981118012604560049873280126188e004980aa8012616160049809680126069a00498024807861ae201e1828f8078614b201e183a9807860d8601e180c78078606b601e1801280786166a01e1852b80786123601e185f88078604f6))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1318365804c60d8e013180c1804c61e7e013180f0804c61ae201318361804c6166a01318732804c60f660131877c804c61e060131813c804c6007a013180dc804c602e201318796804c6111a01318082804c6074a01318364804c611920131852b804c60bee01318347804c6069a0131828f804c6188e01318098804b203c3004900f0c1b2c03c3) (ReplayFast.packedGroup 0 0x4c60092))))
def a17 : List (Nat × Nat) := [(2,0x8803cc16e07f02b007c02200e), (36,0x31084401e60b703f807c02200e), (152,0x8803cc16e0af03f807c02200e), (166,0x4401e604e018008002200e), (193,0x3cc16e07f027007c02200e), (194,0xce617e07981fc09e03b), (195,0x3cc16e08a03f807c02200e), (197,0x62007982dc062011), (240,0x2aa04401e60b703f807c02200e), (251,0x4b80dc03e017809802200b), (262,0x170079832816e07f02f813805c01f), (288,0xf305d021809803a0090044012004), (309,0x5f81e60ba05701fc09e02e), (313,0xc4217e07982e80fe04f), (316,0x7982dc0fe03100f804401c004)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xfd854f803f60d8e00fd826981b2a01b306c3006cc001401b3015b006cc188c01b30b35006cc2f8401b306c7006cc1b2c01b304d3006cc036401fb0255007ec037401fb03110139403761e1200dd8351803760d2a00dd805480376057a00dd828383b8201b30f09006cc2fcc01b30005006cc1b0c01b30be1006cc2cd401b306c7006cc1b2c01b304d3006cc1b4c01b30b05006cc034401b304cf006cc216c01b3015b006cc097401b30041006cc3be401b305a7006cc168c01b30399006cc17b401b306a9006cc0dac01b308b5006cc232401b308bb006cc232c01b30849006cc38e401b306f9006cc2fc401b30bf5006cc053c01b307d1006cc209c142100d1842d803460f6a00d183db803460df200d183548034604aa03988014c1b0c005300050014c3c24005300890014c1a8c005306950014c00a401a302bf0068c0d5c01a307b90068c1ed401a307b70068c094c01a300d1006cc2fcc01b30c05006cc1be401b30da3006cc216c01b30b33006cc095404ed00d1878480346085200d181f780346089e00d1842d8034604aa0b608044c00140113001d0044c022401a30e650068c10a401a306d30068c216c01a300010068c00ac01a304d30068c1eb401a300c70068c062c01a305f70068c103401a30255007e40226000a008980ad80226180a0089859a8022610b600898000802260d8e008983d6802260d96008982fb8022604e60089812a80c420053015b0014c1b0c0053025d0014c0014005303690014c010400530f2d0014c3c2400530ef90014c0e44005306a30014c1a54005302bf0014c0af400530d1b0014c3484005303430014c00a4011305570044c07e401130bf30044c301401130b350044c216c011306c70044c1b2c011304d30044c1b4c01130ee10044c3294011305070044c140c011305110044c1454011301230044c0484011302110044c1d540113075b0044c1d94011302190044c089c0113022d0044c08cc0113004d0044c3c54011303e30044c3554011307f50044c07f4011303990044c0bac011306930044c0d44011302670044c0954011300230044c094c011306f90044c34fc011301570044c0164011300d90044c037406ed002980ad800a604ba00298002800a6008200298796800a6008600298269800a60d96002980c5800a60d8e002980eb800a6166a0029842d800a61cca0029801480226020e00898081802260c0e0089800680226020a040c8021c3c24008706a30021c1a54008702bd0021c3b8400870bb30795400a61e1200298351800a60d2a0029815e800a61a42002981ba800a6057e0029868d800a6068600298020800a6073a00298796800a6072200298312800a60d1e00298283800a60a22002985d9800a6024600298090800a60ed20029857e800a609fa0029827f800a603f600298565800a601e600298460800a60f8200298462800a60a9a00298011800a6033a002983158113a000b03490002c056c000b00410002c3cb4000b0f090002c167c000b059d0002c1664000b05970002c0d54000b07b30002c001400530b850014c324c005300290021c291c00870cc30021c1a8c008706950021c0afc008702bd0021c346c00870d210021c0dd4008702c70021c342c008700430044c134c011306cb0044c1b34011306c70044c223401130eaf0044c0414011300890068c35c401a306c30068c2cd401a3000d0068c13f401a304ff0068c155401a305570068c399401a3021f0068c040c01a301c10068c35bc01a3068f0068c083401a304cf0068c048401a306dd0068c275c01a308c10565402260d4600898784802260d2a0089815f8022602b60089815e802261a42008981ba802261a160089868d80226058e00898020802261e5a008982cf802260b3a008982cc802260b2e0089829a802260a6200898715802261dfe0089836e802260d1e00898267802261766008986b78022603f200898024802260702008980b380226041a008981f180226038e008986aa802260d26008987988008a009304f70024c13d400930adb0024c04040093021d0024c03dc009308c101084010e06aa004380028010e1926004383518010e1e120043834a8010e057e004380ad8010e057a004386908010e06ea004386858010e0692004386618010e148e004380148010e170a004382fa8010e0f66004381b48010e0082004387968010e0722004382d38010e0b46004383698010e1dc2004387328010e1dfe004386528010e0a060043828a8010e1766004380908010e0a26004383ac8010e1ae2004383b28010e012e004383618010e02da004384eb8010e00d6004382068010e166a0043810e8010e043e004380418010e111a004381a68010e020a004382f68010e17e2004381b58010e0fa2009e8006c3c24001b06a30006c1a54001b02bd0006c3484001b03750006c1b2c001b018b0006c1b1c001b06c90006c2cd4001b04f90006c13ec001b0e650006c1a3c001b05150006c144c0141000580ad800161e5a00058784800160b4e000582d180016030e000581a1800160ada000580c1800161e7e000580b880016000a000d804480036014e000d806780036042e000d86238003604e6000d81a6800360d96000d80c58003614b2000d83638003606b6000d858d800360d9a000d86b080036111a000d813d800360bda000d83648003606d6000d845a800361192000d8465800361c76000d835080036001a004380218012619ae0049805280126013e00498752801260d3e0049826e801260326004983cb801260d360049818783aca000b01830002c05c4000b0f3f0002c056c000b0f2d0002c3c7c000b0ef90002c167c000b059d0002c3c0c000b00050024c09e4009300490068c1b2c01a306c70068c078401a30d710068c3abc01a306c30068c35cc01a3025d0068c2cd401a304fd0068c155401a305570068c1bbc01a306e30068c04c401a3040d0068c197401a3002f0068c03440373022300dcc018403730c4700dcc33d40373040b00dcc151c0373081300dcc0d94089d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0xd807e8003602b6000d812e80036000a000d81b4800360082000d81ce800361e12000d82cf800360b3a000d82d0800360b32000d82d1800360b2e000d8044800360d46000d834a80036057e000d815e800360a7e000d868d800361a42000d81a180036058e000d80068013609a6004d836980136153e004d8021801361dc2004d8582801361cca004d8652801360dbe004d80fc801360a0e004d8288801360246004d85f980136180a004d859a8013602c2004d82a7801360a92004d83aa801361b46004d842d801361936004d8068801360d8e004d835480136009a00d98129803661aaa00d983fa80366073200d984628036605a200d9812a803660df200d9806c80406081a0101818a804060f760101805780406107e0101852f8040601ea010182f28040617ea0101808d804061646010184658040604420101818180ca201b307f5006cc216c01b30369006cc3cb401b30f09006cc3be401b30363006cc05bc01b30105006cc351401b30269006cc2fc401b30b83006cc1f4414b5000d8014800360d2a000d829f800360702000d80ad800360d86000d812e80036000a000d8020800361e5a000d8784800360d96000d80c5800360d8e000d80eb80036166a000d86d18003610b6000d864d8003609fa000d827f8003615fa000d81298003603f6000d82a780036118a000d807c800361aca000d808180036081a000d808280032005306c30014c03f400530029006c403f609ae00fd8580803f6166a) (ReplayFast.packedGroup 0 0x360052000d81c0800360d86))))
def a18 : List (Nat × Nat) := [(2,0xf305b81fc03e011), (6,0xafe55507982dc0fe011), (20,0xafe0f305b81fc0bc011), (33,0x33983cc0d404e), (36,0x7f03d01b80bc03e01d808003e013), (110,0x33995501e604e), (126,0x169c1e6013)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7dd0053c067c014f01590681401760082005d81ce801760942005d81f18017608e6005d82428017603e6005d85708191200a30d1b0028c0d0c00a300010028c001400a300290028c216c00a30f090028c368c00a3015b0028c3cb400a305a10028c168c00a3004d0028c1a8c00a3012b0028c014400bb0581002ec0dcc00bb005d0053c353c014f08650053c1c74014f0aa10053c029c018f00c70068c134c01a305c30068c1b2c01a3069f0068c1b2401a307cb0068c1f5401a300cf0068c383c01a309cd0068c260c01a30de10068c162c01a3058d0068c15ec01a305790068c206401a30bc10068c283401a301fd0068c392401a30a870068c2a941aed00cf82d38033e0b3a00cf82d18033e0f4a00cf84478033e165202ae8063c3c24018f05970063c1b4c018f018f0063c3994018f050b0063c36e4018f0b350063c28e4018f06c30063c35c40d3500a787848029e0e3a00a786a78029e000200a780ad8029e008200a787968029e0d8e00a785f78029e17e200a783658029e0f9600a783ea8029e09a600a785f18029e04e600a783698029e031e00a783ec8029e044600a781178029e13aa00a786328029e1d9200a7867f8029e1e1a00a7846b8029e1dae0228802ec3c2400bb0597002ec2d0400bb0e9b002ec0f2400bb03bd002ec1b1c00bb0a39002ec1e1c00bb06cb002ec36e400bb0c27026940146009a00518351801461a36005181a1801461e12005180068014616820051874d801460d8e0051808f801460d96005187708134a009b0f090026c1664009b05970026c049c009b02bd0026c0034009b05e70026c2d04009b0bd30026c02a4009b06c70026c134c0d95000d8690800361a36000d86d1800361a9e000d843280036047a000d84c180036162a000d8457819d2000b00290002c216c000b0f090002c1b3c000b03b50002c2c04000b0f3f0002c353c000b0f350002c380c000b06a30002c1a54000b03df0002c1604000b02bf0002c0414000b088f0002c19d41399000180ad80006008200018784800061df2000182cf800060b3a000182cc800060b2e0001800280006001a000186ef800060002004d86b8801360a6a004d82788013609ea004d82798013609ee004d8298801360d9e004d81f08013607ca004d8580801361dfe004d879f8013607b6004d836e801361b72004d854f801361c06004d8347801360d46004d834a801361b46004d82678013609a6004d8288801360a2a004d85d980136057e004d8365801360316004d86b7801361a36004d83638013603f2004d8163801360052004d871d801360f6a004d802c8013600ba004d807f801360072004d80798013601ee004d81a28013606be004d8462801360476004d859980f620053085b0014c23240053025502fb40006000a00018784800060052000180eb800060002004d82fa801360056004d8351801360d2a004d815f8013609c6069a8000c0014000300290000c075c0003085b0000c3c24000300010026c1a8c009b06950026c0064009b02bf0026c346c009b004d0028c037400a300a70028c134c00a306cb0028c062c00a300510063c1a6c018f04dd0063c32bc018f016f0063c0414018f02690063c0d6c018f06c90063c17dc018f00a50063c0954018f07d5071d40146000a005180148014603ae005180008014601ba005182698014603160051836580146009a0051810b80146019e005180538014600ba00518351801461e120051834a80146057e005180ad80146057a005186908014606ea00518685801461a360051800c8014610b60051826a80146008200518796801460b3e005182ce8014609ca0051827380146024a005180918014616360051836b801460d9a0051858280146194a005180b780146020a0051813480146099e00518364801460bee0051868f8014604aa005186b7801461c76005180fc801460f6a005183ea80146042a0051802a80146013e005181bd8014603be005181c383bea009b0f090026c1a8c009b06950026c0af4009b02bf0026c075c009b0ef90026c3c0c009b00a90026c134c009b069b0026c062c009b01230026c0534009b06d70026c0d5c009b07b90026c1ed4009b07b70026c2c14009b0d8703544000610b6000180028000602b6000181b480006003a0001800080136009a00518063801460f5a005187558014604e600518366801460bee005180c58014604aa00508014c00140053015b0014c010400530f2d0014c3be40053059f0014c1674005306c70014c1b2c005304d30014c2f8c005306d30014c037400530b050014c17ec005302730014c133c005302170014c088c00530f030014c01340053043b0014c00a401a3088d0068c306c01a307bb0068c2e4c01a301a70068c032401a300af06b7400a60d8e00298365800a609a60029806e800a602b600298139800a6009a0029810b800a60bf600298002800a61df2002982d3800a60b46002982cb800a6005200d181f680346120600d1821580346117600d182fb80346055e00d182b981772005306c70014c1b2c005304d30014c03740053015b0014c09cc0053004d0014c3be4005302170014c3c0c0053022f0014c088c005300050014c007400530bef0014c17ec005300290068c3cb401a30f090068c169c01a305a30068c232401a305f70068c0abc01a302570068c0d6c01a30d1b0068c1a6c01a300890068c306c01a30d610068c041401a307970068c0a2c01a3042b0068c0c3c01a306190068c000c01a30b7d0068c1ee401a306890068c156401a306fb0068c0d1401a3038b0068c224401a30809014a402260f76091a8026c0014009b085b0026c0004009b03110026c1eb4009b025502fb400a6001a002986ef800a6000a002980ad800a6166a002985f0800a60d8e0029842d800a60d9600298269800a601ba00298000800a604e6002983d6800a606220029812a817da001b05990006c165c001b06c30006c00a4001b000d0026c188c009b0b350026c1b1c009b06cb0026c134c009b0a9f0026c195c01b9) (ReplayFast.packedGroup 4 0x53c1664014f00010053c165c014f005d0053c179c014f09550053c1b0c014f0d1b0053c0144014f06950053c056c014f03c70053c2d04014f06c70053c1b2c014f02730053c088c014f021f0053c001c014f025b0053c216c014f0f090053c368c014f00410053c1674014f059f0053c154c014f01050053c1e5c014f03bf0053c0b34014f0a870053c0c3c014f0c9b0053c0f3c014f03b90053c1f24014f08610053c2064014f08c501144001e17a6000781a18001e1d36000782cc8001e0b2e000782f38001e00520007842d8001e1e5a000787848001e0b4e000782d08001e06c2000784978001e0786000780b78001e020a000781348001e06b6000781df8001e053a000780038029e19ae00a7830e8029e179600a781548029e10f6034a802ec014400bb0695002ec346c00bb0343002ec00a400bb085b002ec3c2400bb0da3002ec056c00bb0041002ec169c00bb059d002ec168400bb0599002ec168c00bb0d4f002ec219400bb071d002ec003400bb0aa1002ec160400bb0373002ec0a7400bb00cf002ec383c00bb09cd002ec260c00bb034b002ec162c00bb058d002ec15ec00bb0579002ec2f2c00bb0bc1002ec283400bb01fd002ec392400bb0381002ec2a1c00bb0cc7002ec236c00bb0b29002ec0abc00bb07a9002ec1eb400bb0317002ec39cc00bb0023002ec0174014f01430053c2054014f04170053c1044014f040f0053c2c24014f04130053c1084014f041f0053c1f04014f))
def a19 : List (Nat × Nat) := [(0,0x7982dc0fe011), (2,0xf305b827c026010), (3,0x9704a01e60b704f824011604f01d80b4032010), (6,0x19e0c804f8260122086), (20,0x7982dc13e099), (38,0x3cc18e09f04c021808e010), (40,0x3cc16e09f04301fc08e019), (46,0x3cc16e09f04882180fe019), (68,0x4b80fe06e017809802200e), (83,0x3cc16e0af04f82180fe019), (103,0x3cc17c0b705882a0122086)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x582cc800160b2e000580c280016041e0005856a8001604220005834e8001603b6000580ec8001603f20005836f80016182e0de28001c0004000700410001c3cb4000705990001c165c000700030002c0614000b0f050002c083c000b0ad50002c1a74000b01f90002c076c000b01d90002c1b7c000b0c1706f14000e11360003844c8000e00020003810f8000e044a000380028000e0776000380eb8000e17c2000382198000e003a000380018002e0f72000b80498002e17de000b80528002e0df6000b811f8002e0516000b84048002e1122000b81ac825b2000b00010002c0104000b07b30002c1e8c000b03c50002c0f2c000b00470002c024c000b0a2f0002c0f44000b083d016e40006008200018796800061df2000182d3800060b32000182d1800060b2e000180ad800060002000580028002e00ba000b82f38002e0776000b81e38002e1682000b85e98002e0d8e000b83658002e09a6000b854f8002e0152000b80c28002e0cae000b830f8002e043a000b81158002e0466000b85858002e02aa000b844a8002e112e000b83d18002e102e000b81dc8002e0796000b81db8002e1026000b84648002e0046000b80f98002e014e000b84468002e020a000b82fb8002e055e000b81df8002e069a000b812b8002e06b6000b803e8002e0d36000b80358002e0dbe000b851c8002e025a000b83918002e001600af80c7802be0a3a00af828d8080a014f015b0053c0004014f005d0053c0f1c014f0b410053c1b1c014f06cb0053c134c014f0a9f0053c0014014f03bb0053c2f4c014f05990053c165c014f05e70053c02a4014f01850053c0874014f061f0053c195c014f0b0b0053c226c014f08950053c1b4c014f0b050053c133c014f02230053c2554014f06c30053c0f34014f00410053c0e74014f0f2d0053c3be4014f059f0053c1674014f040d0053c395c014f09170053c02bc1add005d80028017600ba00918053802460f560091842b8024610ce00908053c3c24014f0d750053c353c014f00a70063c22bc018f0e6304c14029e1e1200a786ba8029e1a9e00a782d38029e0b3a00a782d18029e0b2e00a780308029e1c1200a781258029e014e00c782ee8031e16520a588053c169c014f05a30053c15c4014f056f052c402460b4e009182d1802460b2e009182fb80246055e009182b98177200c305a70030c168c00c307a50030c215400c300cf0030c17dc00c305730157401761e12005d86ba801761a9e005d80028017602b6005d81ce801760b4e005d82d1801760b2e005d844680176020a005d8447801761c12005d8004801761a36005d82ee801760bda005d83d5801760f5a005d845a801760496005d84c1801760cea005d82c3801760b16005d82bd801760d46005d846d80176150e005d8187801760bca005d87248017600ba00618215801860886006180198018608be006182308018608b6006181f980186102e0c7a802ec223400bb05a7002ec168c00bb0f09002ec223c00bb0e09002ec001400bb0597002ec002400bb05dd002ec17b400bb07a9002ec1eb400bb05a5002ec168400bb0d1b002ec1eac00bb0983002ec08f400bb071d002ec167c00bb057b002ec236c00bb030f002ec352400bb0339002ec008c00bb0105002ec35d400bb0d4f002ec092c00bb0675002ec161c00bb06a3002ec383c00bb0599002ec162c00bb0a87002ec179400bb0cc7002ec23fc00bb08b5002ec392400bb0341002ec232c00bb0a59002ec0d6c00bb0343002ec056c00bb0041002ec3cb400bb005d0030c097400c3046f0030c129400c304a70030c128400c30d5d0030c1f7c00c307cb0030c067c18b5005d8011801760082005d824780176043a005d810f8017600a2005d80eb801761bc2005d8536801760286005d852380f8a00a306c70028c2fbc00a30cd705fa40026111e00098446800261e12000986ba800261a9e000982d3800260b46000981408002614b200098157800260ade000983d58092a000f00410003c1664000f05970003c0f5c000f0e3b0003c0fbc000f03ed0003c174c000f03eb0003c1b1c000f0bf30003c227c000f00610003c1b2c000f06f90003c134c000f0d710003c2a7c000f00a90003c0614000f061f0003c195c000f021d0040400160002000580ad800161e5a00058784800160b4e000582d0800160b32000582cb800161b460005842d800160052000580028001e000e000981db800260dee0009871d8002607de000982e98002607f6000986a78002610ca0009838e800260d8e000985f98002607ea00098365800260df200098269800261ae20009805480026030a0009811180026043e0009849780026081a000980b780026020a0009867f80026111e000981ad8002607e60009814e80026069600098125800261796000981a08002619ae03f88003c216c000f0f090003c368c000f00010003c056c000f00410003c3be4000f05a70003c168c000f00070004c086c001302590004c0e6400130a590004c17b40013027f0004c15c40013036b0004c1e94001307ab0004c22d4001308cb0004c18e400130e490004c0e0400130e4b0004c2734001303c70004c0f0c001303cb0004c0efc001303d10004c1874001308150004c1f340013014f0004c209c14210007842d8001e0002000780ad8001e0b3a000782cf8001e0aa6000787968001e1df2000782d38001e0b42000782cc8001e0b4a000782d18001e0b2e0007868d8001e0686000780288001e0d2a0007802e8001e0bce000781e38001e1682000784aa8001e1d36000783638001e0d86000783658001e09a6000781398001e153e000781118001e043e000781158001e04660007832b8001e000e0009812d80026014e0009874980026078600098096800260122000981df800261176000982fb80026055e000981a68002606b600098220800260e46000984538002611560009840580026001200c781e78031e031e00c784b58031e0a3a00c7828d8031e004600c780f98080a012307cd0048c02440881) (ReplayFast.packedGroup 3 0x3570049c1ee4012707af0049c20240811005d800280176045e005d810e8017606da005d8784801761ac2005d81b1801760082005d82ce801760b3e005d82a9801761e5a005d877c8017602aa005d803380176110e005d82b2801760102005d81e5801760772005d844b8017605ba005d84098017607a2005d80118017618aa005d80f980176079e005d87698017618a2005d81878017606be029e8005c10ac001703bf0005c019c0ac9000383118000e000a0003810e8000e00020003868d8000e0d36000380018002e0856000b822c8002e077e000b80238311a000700050001c085c0007021d0001c000400070ef90001c000c001706190005c0f1400170a4901dd40016000200058020800161e5a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xa780058029e00ba00a781dd8029e03ae00a7800e8029e0fa200a783638029e17de00a783658029e112200a782698029e012600a783ca8029e15ea00a780c88063a0127) (ReplayFast.packedGroup 0 0xa780028029e042e00a7810e8029e1df200a780018029e0ada00a7875e8029e0d32))))
def a20 : List (Nat × Nat) := [(0,0x3cc16e07f), (1,0x15501e60af054027813209004302000fe05e02780ec01c004), (2,0x5f81e608003f817809e03b), (3,0x3cc13c09c04c01fc076018), (4,0xf305b82bc122087), (5,0x23c0f3054027812007f02780ec05000b), (40,0x17442500b405600a404c008), (46,0x4001e60be057826412008003f817809e03b014807c01c00b), (48,0xf305b82c4150091), (72,0xf305b82b813c091), (73,0x2000f305f02e01600ad04f008403c011), (83,0x2aa03cc17c0b805782a013c09904802000fe05e02780ec01c004)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x6b80ea801ae1d42006b838b801ae061e006b835d801ae0e06006b80e7801ae0c3a006b812880a9a008f00050023c08b4008f02270023c0894008f021d0023c0db4008f0f090023c3584008f00010023c0104008f05990023c165c008f00a70023c224c008f00af0023c0d0c008f056d0023c16fc008f0a830023c024c008f01550023c033c008f03c50023c2d04008f03b90023c011c00d70a490035c1b1c00d7086b0035c01f400d701650035c225c00d708990035c1b2c00d7006b0068c0f2c01a304d30068c204c01a30a9f0068c008c01a306df0068c07cc01a301db0068c28e401a307490068c16cc01a3037b0068c035401a302610068c09440c3900cf80008033e188e00cf83d98033e008e00cf85858033e153e069c8049c08bc01270f090049c3584012700010049c0e7401270f2d0049c3be4012703bb0049c075c012704330049c0074012706c70049c2fbc012706cb0049c1e5c012704d30049c0c3c012706d30049c2a7c0127043d0049c1ec4012705590049c031c012707b70049c024c019f0ea3075a4031e042e00c7877c8031e007a00c780c88031e0a4a018e8057c224c015f0f090057c3584015f059f0057c1684015f05a50057c346c015f0ebd0057c09f4015f02370057c0a8c015f0c6b0057c0a24015f087d0057c0b3c015f02910057c0a3c015f02350057c0ce4015f07af0057c0d34015f00230057c0d5c015f086b0057c1fe4015f07770057c1024015f04390057c18f40775) (ReplayFast.packedGroup 3 0x1ae1dc2006b811c8341200cf00050033c087400cf006b0033c159400cf00cf0033c019c0b7d006b8002801ae043a006b80aa801ae008e006b842a801ae10a6006b8420801ae1e12006b86b0801ae0dfe006b8358801ae0d66006b835a801ae045e006b8000801ae1e5a006b877c801ae0b4e006b82d0801ae0b4a006b82d1801ae078a006b85a0801ae079a006b81dc801ae0d8e006b8365801ae09a6006b8369801ae153e006b8582801ae1616006b8267801ae112e006b844c801ae1136006b83d1801ae0e12006b81e5801ae0e1a006b86aa801ae1026006b816e801ae0e22006b8011801ae1c72006b835c801ae03e6))
def a21 : List (Nat × Nat) := [(35,0x15501e60be05c02bc13c09904802000fe05e02780ec01c004), (51,0x15501e60b8057827813209004001fc0bc04f01d807c01c004), (53,0x67307983601700a9050026412c048), (99,0xce65540bf83cc0da05e018008002200e), (103,0x2aa04781e609e03f817807601f008803800e004)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

theorem allReplay {f : Nat → Bool} (h : Good4 f s0) : Good4 f s22 := by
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
  exact h22

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1957 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1957 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1957 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1957 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1957 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1957 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1957 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1957 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1957 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1957 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1957 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1957 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1957 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1957 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1957 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1957 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1957 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1957 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1957 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1957 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1957 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1957 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1957 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1957 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1957 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1957 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1957 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1957 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1957 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1957 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<1957 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<1957 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<1957 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<1957 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<1957 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<1957 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<1957 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<1957 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<1957 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<1957 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<1957 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<1957 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<1957 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<1957 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<1957 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<1957 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<1957 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<1957 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<1957 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<1957 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<1957 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<1957 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<1957 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 54, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<1957 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<3446) : outRef i%2≠0 → outRef i/2<1957 ∧ newAt (outRef i/2)=i := by
  by_cases he0_27 : i<1728
  · by_cases he0_13 : i<832
    · by_cases he0_6 : i<384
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
        · by_cases he3_4 : i<256
          · have h := routePg3 ⟨i-192,by omega⟩
            rw [show 192+(i-192)=i by omega] at h
            exact h
          · by_cases he4_5 : i<320
            · have h := routePg4 ⟨i-256,by omega⟩
              rw [show 256+(i-256)=i by omega] at h
              exact h
            · have h := routePg5 ⟨i-320,by omega⟩
              rw [show 320+(i-320)=i by omega] at h
              exact h
      · by_cases he6_9 : i<576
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
    · by_cases he13_20 : i<1280
      · by_cases he13_16 : i<1024
        · by_cases he13_14 : i<896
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
      · by_cases he20_23 : i<1472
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
            · have h := routePg26 ⟨i-1664,by omega⟩
              rw [show 1664+(i-1664)=i by omega] at h
              exact h
  · by_cases he27_40 : i<2560
    · by_cases he27_33 : i<2112
      · by_cases he27_30 : i<1920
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
      · by_cases he33_36 : i<2304
        · by_cases he33_34 : i<2176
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
    · by_cases he40_47 : i<3008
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
            · have h := routePg46 ⟨i-2944,by omega⟩
              rw [show 2944+(i-2944)=i by omega] at h
              exact h
      · by_cases he47_50 : i<3200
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

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<3446 → wantedMask (newAt (0+i.val))=get4 s22 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<3446 → wantedMask (newAt (64+i.val))=get4 s22 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<3446 → wantedMask (newAt (128+i.val))=get4 s22 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<3446 → wantedMask (newAt (192+i.val))=get4 s22 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<3446 → wantedMask (newAt (256+i.val))=get4 s22 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<3446 → wantedMask (newAt (320+i.val))=get4 s22 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<3446 → wantedMask (newAt (384+i.val))=get4 s22 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<3446 → wantedMask (newAt (448+i.val))=get4 s22 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<3446 → wantedMask (newAt (512+i.val))=get4 s22 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<3446 → wantedMask (newAt (576+i.val))=get4 s22 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<3446 → wantedMask (newAt (640+i.val))=get4 s22 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<3446 → wantedMask (newAt (704+i.val))=get4 s22 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<3446 → wantedMask (newAt (768+i.val))=get4 s22 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<3446 → wantedMask (newAt (832+i.val))=get4 s22 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<3446 → wantedMask (newAt (896+i.val))=get4 s22 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<3446 → wantedMask (newAt (960+i.val))=get4 s22 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<3446 → wantedMask (newAt (1024+i.val))=get4 s22 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<3446 → wantedMask (newAt (1088+i.val))=get4 s22 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<3446 → wantedMask (newAt (1152+i.val))=get4 s22 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<3446 → wantedMask (newAt (1216+i.val))=get4 s22 (1216+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<3446 → wantedMask (newAt (1280+i.val))=get4 s22 (1280+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val)<3446 → wantedMask (newAt (1344+i.val))=get4 s22 (1344+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val)<3446 → wantedMask (newAt (1408+i.val))=get4 s22 (1408+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val)<3446 → wantedMask (newAt (1472+i.val))=get4 s22 (1472+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 64, newAt (1536+i.val)<3446 → wantedMask (newAt (1536+i.val))=get4 s22 (1536+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg25 : ∀ i : Fin 64, newAt (1600+i.val)<3446 → wantedMask (newAt (1600+i.val))=get4 s22 (1600+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg26 : ∀ i : Fin 64, newAt (1664+i.val)<3446 → wantedMask (newAt (1664+i.val))=get4 s22 (1664+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg27 : ∀ i : Fin 64, newAt (1728+i.val)<3446 → wantedMask (newAt (1728+i.val))=get4 s22 (1728+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg28 : ∀ i : Fin 64, newAt (1792+i.val)<3446 → wantedMask (newAt (1792+i.val))=get4 s22 (1792+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg29 : ∀ i : Fin 64, newAt (1856+i.val)<3446 → wantedMask (newAt (1856+i.val))=get4 s22 (1856+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg30 : ∀ i : Fin 37, newAt (1920+i.val)<3446 → wantedMask (newAt (1920+i.val))=get4 s22 (1920+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1957) : newAt i<3446 → wantedMask (newAt i)=get4 s22 i := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
