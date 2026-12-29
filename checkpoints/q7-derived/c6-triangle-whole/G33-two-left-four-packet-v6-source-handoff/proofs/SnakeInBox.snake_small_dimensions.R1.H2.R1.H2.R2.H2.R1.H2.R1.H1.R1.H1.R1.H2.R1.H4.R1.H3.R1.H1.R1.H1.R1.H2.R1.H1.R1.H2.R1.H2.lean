import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
  let v : Nat := (if page < 10 then (if page < 5 then (if page < 2 then (if page < 1 then 0x7208f6071c8f007108ef233d26e49712490c385790c7c3150c412480a982ad0aa42e9194c27009b465409ac652194426a491c1eb15681ee164859906e0594164c1b515ac1da076c1dc0a2c1e40da026609903610d8035f06a82ed0b902e30948250093c24e0848211084019f0664198 else 0x31e8c7949443543048c633030373303c2820a0427d4a281d0073c1cc30241cb30112bd4ae12a94a7d28149d12504aa1280493c638259c64118fd2a749fd24e1600ad44a6d28e49f525e493033a236833b0d1928d492c2c123102c90b1827a25fc27925ec27625e924a07d41f823d4185) else (if page < 3 then 0x2a40a8b2a34cef2a38a9c33c4cec279c9f4323c9f23230e4338ec95a2578c4f256495d313895c3134e2b4b0d2be4ae52a14a0d252342c81a205481120407dc33687e51f64cdd1f68cdf360ccdc1c0070a1bfc7071c18d81189462b1890c4a18a8d5d311c40d12984a31288cd1127449f else (if page < 4 then 0x4144f4111244511134f3b3ee0f843e0c2383d90f343cc4f304b852de4b6d2c74b092af4a5d2874958bea2fa4be72f992dd4b692ae4a912862f40bce2f34bbf2ee8bbe2f00d8939212c02d44b532d54d652d50d642d58d6738c92d84b112bf4ab12a24a55284494cab72ab8ab32ac0aaf else 0x4700fdc3314d053420d002ea4baf2ead0832cfcb42439d05a2bdcaf62b38acf4508a5629cca572980a5a29610e327609d525cc97725d097525d8fa73e991033e94fa34400fa22510f6f239c8ea23a08e93d390e63d34f4c435079d1e907a11e7c6db1934f9d3d78608183860a1630f44))) else (if page < 7 then (if page < 6 then 0x27d4985257c8fd235c8281fac70b198462d16904a90bdc28508a01d73c6516c3c2cf063c10eef45a516845ad22b3b98ee33b80ee13b2cecc454d1544888e963a50e933948e4f3941122448122638fce3543ed0f94870e2737c8deb37bcdec4300da442ad0aa4728d16345d00b40291c1 else 0x17405ca17105b716b0552153c54b151853b145450913bc4df110c44010ec43710c442a109040a10083f90fc03e30f5c3c00ebc39e0e3017305c01690578152047010f03400bc45f8c023c88f1e3c3cef33bb0ed13ab0e563924e3d38d0dfc36c4d453484bf72f70bc12dbcad82b28a9e) else (if page < 8 then 0x2910a4028eca3628b8a2728289cc27249c427049bb26e09b1263094124f893a24c892a245090d24088b722d08af22a48a021cc86421647911e347891e147811df07771d5c7491ce87321ca06cd1b246c31b006bc1ae06b31aa86a21a786951a2468219ec66c18085fd17e85f717b85d6 else (if page < 9 then 0x4e8c4c21dc85b214485013504c409f026f095025107281bc06e81af068019e03ec0c402a00a509cc2684c653164c553103bd0ed93b54ebb3ae4e7639cce6f3874e1b385ce103768dd63740dca3714dbd32fccba32b4b9f2e70b972e3cb882e08b372cc0b2d2ca0b232c78b092b9ca47 else 0x4650f9f3e24f863d40f463cd8f333d00f393ad8eb126049842608e4423e48fc3074c1c23e88d6384ce0c38288a438c4e2e228ce12382466031a465f361065e3608d80168c5a03068d613060d5e305c54814d8d8814d0d66357c2f632042270898c4b0890c0a3020c06062015604ecc8b)))) else (if page < 15 then (if page < 12 then (if page < 11 then 0x3d4427408f10cf4324fea42d40a945d110b44f837540710c742d80bd42e415a05700f71840a501b840e40528174046c8dc204802730641dd0a30be133b4cdb31f11f9441910946b110848a5107489d22543a50ec43ad0ea48750d0487904947911e1477d03b478d1e04778f2c47891b3 else 0x382130f00a003746f4ccd30b000a1d7cce617b43413f910d33cacf290b7c2e123188c72320f270afc057406cce3123c4980104bdf0c6104d2aa0fe90b2c4720d14fd60688042014803f0140cd6052d1e62ad0ce245dc08001650ce407434d2aa88dd2a7cc452ad48763104e303ca91ce) else (if page < 13 then 0x237c1ff064c1902f48ad1362c63339685b01b88611184c4c33ab8ead3abce013800e281c6c71c213484c2138edc3c7131c3540c2d30b8b454c38b0d2d1cbb04c34a774c30a792bf130b253530a253c9db4c253074c193054bfd2f44bc92eb4ba0ef83ba0df437d4cc93328bb22bf49dd else (if page < 14 then 0x29c8e9e40303eb10883c51b944543f7442111883c93384f133c20ffd37807a534243b327a828a00e06d715fcaa90de406d0be86da1b4c9ee4694a6633409fa00244ab3a20e87389873f1c740340c591e937f8cf42a4c04c33547460a704b101e000e01b000d002c09423908e323988e1 else 0x1f24a7b4240ff8423514b44a10a641a108f4284ffb453512a48e1239458120e48c07fe27909de12509e3278461e255c956124c95825489502554ee93c38bb337e4ea51258473124446f120449942bd15c42f1157456113f1f043c639fc3c737c47690edcc9344a4a0d41e4ce83a384b4))) else (if page < 18 then (if page < 16 then 0x1b9c6ed2084822208c82743bd10c400512744987cd2fd48242b0114742491460005113445115e41910653fd4ffa42ed0bd3a9cdf63a910a542910be450116e2ed4b4f3ba87d037e90c4450517145f520b483122e483522f1bd4b001880b021884b491f306221854618186ca7d29f8a81 else (if page < 17 then 0x2024c9211406fc1bc046136d4a5b1be8a850a7cf0a2964a5d2a9c2fe11e470d0204aa2011825e0d0834711d47fd36847f80a18bf61ee02f801943013c8449529444a50c008c01fcc34b0304fcd3f40fff1f987a2294831c41a91441bc86f61be106943d114a41b0ffe4000ac840090f1 else 0x1c143431baca3436d80733e60a6a406808729ac71929a082c2be0c7e29b4e91432ccc63fc00633ed00724710a950a784593f88db32aace2c3d60aad245cb064314ab23210a551a386902dd867019c4a1a12a83c80c6caa63ec0ce732449e906a4f0011c4f7f2864a4a1a4c82011386d6)) else (if page < 19 then 0x392cdd83fb006029a471a20bc05c1c60e7b1eacfed011cd4d0e3c3a611a049a33a446e2b0c4884280045294c71510546cb1d143da4330a4c43347014708fd9114caa544eca4d3f4c05f43180613ff10a201750c83ca0fef119c70f1ea803d015028e1ef0a8843283922f2803c2f90794 else (if page < 20 then 0x479cf7c029c62f11a446a22f8f7d1d6cfdb2f7531b0c846272f6c7e3088c1be0754033200c34f07445812d341d61f191240970f7941d007035510413cf8e7d299c07d3d804663f48074312437b0968ff730d8c3b12b47d13d548361e8c8371194fee0a641a633d449b2000e071d847ed else 0x4c7c2723dec6d02a44259112cc2a3f543632fcc7d63ec49530c10869293c23a3c8c4f506b81820d911e54c5c4f21bf40351d30bb6027ce9f29d86dd434421d258080c353cec115602ff0c889f018c4c3007e8bc9201d08c310c2b907cc4484c5055c0c6446d47a0bbd30bc327472cd60)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 10 then (if page < 5 then (if page < 2 then (if page < 1 then 0x21c2682a08265397c27e2004a91122c7c51bbcbeb366521533b51540218ffe03c10140294000430ccda33e4a8c1c3890f4584d252114800381d14c387c6fe45540812a984972a2c2c30a54cd300d027d1b64e5d12190df3824fb12a0ce3b09f0f212d70ce237d0bc238151070198e0d else 0x261935126104b3390517e3dd13514d4449502a110b3d250000df0e5e44bca1c30913514d444a04d4446d4d4535128113512a1d3514d453514d44ce5339d0102f150c94478cb84d44f1f4620fb01ad4e591ad881d2b9cab81bd119f1c106eb38206e60b64b0a1c24e1b3484bfa1084cfb) else (if page < 3 then 0x45390450d3d18a47fcf4f29793514d448360590f4b04989852a6098a34009874110ade2b7d3514d453514d453514d453514d453514d4535120793514d448f924008411facf4c4d453514d45351131135134148fb30a935101b9242011935123748204d448de237c8fa4d453513cec4b4 else (if page < 4 then 0x19f44bb3ab8009117821713183d640d4eac28243130e284bc4d453514d453511c6c0704d453511d34a714d453514d453514d450054d453514d453514d443d44d44ea04d453510f548624d453514d4535121853514d447291ca93514d45351218d351297500b4d451fe41193514d45099 else 0x11d502a432d3514d444730edd35111d03e71d54a594d44a5f4d4535129ccad312a535135a53514d453514d4501811744711c9ca76410d0091f2118d4d45351023479f328d10f29d51a01ed40762904472118ccd8108901911680561a6d35111f007501903a34d453511c74b174d4467c))) else (if page < 7 then (if page < 6 then 0x4d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d45351468d1a501dd35112a8a5a4d453511ca135101787ae405cff81c987b64d44ff73e0d0164d44a7245790030e30e6c017c062020076e43493514d45137405535111c07fa1c903a0 else 0x4d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d45351) else (if page < 8 then 0x4d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d45351 else (if page < 9 then 0x4d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d45351 else 0x4d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d45351)))) else (if page < 15 then (if page < 12 then (if page < 11 then 0x4d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d45351 else 0x4d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d45351) else (if page < 13 then 0x4d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d45351 else (if page < 14 then 0x4d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d45351 else 0x4d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d45351))) else (if page < 18 then (if page < 16 then 0x4d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d45351 else (if page < 17 then 0x4d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d45351 else 0x4d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d45351)) else (if page < 19 then 0x4d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d45351 else (if page < 20 then 0x4d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d45351 else 0x4d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d453514d45351)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 10 then (if page < 5 then (if page < 2 then (if page < 1 then (0xce02f013801f380dc05e027dc05e027003e701780a404f780a404e007dc05e029013ea02d01480963e11d8f84663e1118f027807c02000f806802c00e8f02780bc03e010007c0340168f02780bc03e010007c03400e8f02780bc03e010007c02c00e8f02780bc03e00f806802c00e8e84463809c01e008003a01a00a00323809c02e00f004001d00d00323809c02e00f004001d00a0033d00e805401b7404201d00ddb01d806c017d807c03600bb603b00e806fb00e806c0176c03e01d00df601f00e806fe01d00d802e321118c026007002000c80580280088c02600b0038010006402c0148c02600b0038010006402c0088403e01900bd701b807c02fb807c02e007ae01f00c805f700f806402ff00c805c00fa807403201588024006002000880380180088802400a002000880380180088802400a003000880380180088802400a0030010004401c00c8802400a0030010004401c0089e02f00f803e780bc01e00b9e01f007802e780bc02200f9e01f008803ef00f804401f3c02200f003cd016807401b3403a011006da01d0088036d00e80340173402200d005da011006802fa011006802e480a4022009920190088026900c804401324052009003c9008802400f48044012007,0xe500e220df40dc70d990d6c0d3f0d120cfc0ce60cd00c6c0c080ba40b400adc0ac60a6209fe099a096d093f091108e408b60889085b082e080207ec0788072406c0069306650638060a05dd05b10584052004bc045803f4039003620334030602d802aa027d024f022101f301c60199016b013e011200e400b60089005b002d0000) else (0x1c40a204f026e1028813c09b4f088d380dc05e028013c09404600767817c09e047cf02f813c0979e04f025811f3c0a204f007e7814409e047d604f025802ed813c09600b9e04d025802e8e127c7027811c00f9c09e047003e3812408e007c7033812408f3c092047003e7027812408f4109dd0426f41097d0425b4108fd0423b41088cec25f3b08fcec2233a05d00f807803b01900a80353a05d01e807c03c01d80c80553a05d01e807c03c01d80c80353a05d01e807c03c01d80a803537097cdc23f37088cd816c07601f00e006e02600b7603701a80ce5e12d9784a65e11f9784665e1119702b807c03001780a804c00e9702b80dc03e01800bc0540269702b80dc03001780a804c00e9702b80dc03e01800bc05400e9684a65a1119602b007803001680a804800c9602b00d803c01800b40540249602b00d803c01800b405400c9602b00d803c01800b404800cd602f015802f580ec05e02bec05e02b005eb01780b4057780b405600bec05e02d015ca42232805400e006002901300900112805401a00700300148098011f80dc05e0279302980cc036014009c044006,0xcf10cc30c950c7f0c1b0bec0bbd0b8e0b5f0b300b020ad40aa60a900a610a330a0409d509a709790963094d09370921090b08f508df08c908b3089d083907d50771070d06f706e106cb0667063a0624060e05f805e205cc0568050404a0043c0426041003ac034802e402800252022401f701c9019c016f015900f5009100640000)) else (if page < 3 then (0x1fc0de04f017ef033813c05fbc0d604f017ff03781ac09fc40de04f017ff03881bc05ffc0e206f027f1037819c09fc40da04d016fd03881b405bf40e206d026f103681ac05bc40da06b026fd03881b40d70207903881a7881a4092029f207103480a7c81c40d2049d206702480a7c81a40ce029f20690338127881a40ce029e20690338127c81c40d2067b08506c213bb084dec212db0847ec2111b0038010006102f01700b0050b0038010006102f01700b0020b0038010006102f01700a0020b0038010006102f01600a0020b0038010006102e01600a0020fe05f027807ff817c0ae04ffe05f02d807ef816c09e01ffe05f02d813f0817c09e01ffe06102f813ff81840be05bc205f02d813fe817409a01dfa06102e80770817409a01dfa05d02d8077081740b601dfa06102e816fc8164092019f206102c806708164092019f206102c8127c81640ae019f206102c815f081640ae049a803400c00510270130090010e206102880478814409e011c20510278047881840a204fa204f02480468813c09a011,0xc350c070bd90bab0b7d0b4f0b210af30ac50a970a690a3b0a0d09df09b109820954092608f808ca089c086e0840081207e407ce07b807a2078c0776076006fc0698063405d0056c053e051004e204b404860458042a03fc03ce03a003720344031602e802ba028c025e0230020201d401a60178011400e600b8008a005c002e0000) else (if page < 4 then (0x2dc13e09904bcf826412e087b0050024411c08c0440043401600a00488238118010d0058028012208e04400433c12208f043d6827412208dad04882341173a091046822f2815409a047023011600aa904c824411352099044821ea4122089043cc8244112087bf85f6fe171bf8586fe141bf84eefe12fbf84a6fe11fbf8446fc0fe04001fc0f407603700fafc0fe04001fc0f407602f00fafc0fe04001fc0f406e02f00fafc0fe04001fc0ec06e02f00fafa171be8586fa12fbe84b6fa11fbe03f010007d03d01d00d803cbe03f010007d03d01b00b803cbe03f010007d03a01b00b803cfe07b03580efe81ec0b603bfa07b03580eff81f40f603bfe07d03d816ff81f40f606bbc84efb819c0ae037fe07702b80dff81dc0ce037fe077033815fc81dc0ce037f2077033815ff81e40ee037fe07903b815ff81e40ee067b88586e2141b884eee212fb884b6e2129b8847ee2111b803c010007103701b00d0030b803c00e206e03601a00a0030b803c010007103701b00a0030b803c010007103701a00a0030b803c010007103601a00a0030,0xc8a0c5b0c2c0bd60b800b2a0afb0acc0a9d0a6e0a1809e909ba098b095c09460930091a090408ee08d808c208ac0896083207ce076a070606f006da06c406ae0698063405d0056c053e051004e204b4048604580442041403e603b8038a035c032e030002d202a4028e02780262024c02360220020a01f40190012c00c800640000) else (0xe106f834419fdc0de068033c1940c60477703781a00cf065023809dbe0cf065813f7c1a20cf027e8833c18e04fbe05e02ec1640aa04d00ebe817c0bc05d82c815403afa05f02f01760aa04d00ebec1760b304ddf02e016e0b2053025806dec0be05c02dc14c09601b7b82dc1660a7b7059829c12fe80bc05c02d416409401a7a02f01700b50520250069e40ba05a02cc1440920197902e816c0b30510248065760b705a82cef81600af055029811c02eee05f02c015e0aa05300bbb81600af055029811c02eee05f02c015e0aa04700bbb817c0b0057829811c02eee05f02bc1540a604700bafc15e0ab053f602f01600ad0550290059d80bc05802b415408c0165d02b81580ab0510228055d40ba05702b01560a20157502b81580ab0510228055d40ba05602ac14408a0157502e815c0ab0510228055d60bb055822fac15e0ab045f582ec15e0abbb05782ac117760ad055822fac15e0ad055d782b415608bb805802a414c0a404400a3a41520a5044db02b81500a7051021804dcc0b605702a014e0a20137302d81500a7051021804dcc0b6057029c1440860137382bc14e087e705b82bc14f6e0af053821f9c1520a7043da82b41520a5be050027c134096047007b7817c0a004f826811c01ede05f028013e096047007b7817c09f04d025811c01edc05e028013a09404600736817409c04d824811401abb04f826c117b00b8050026412c0940446c028013209604a0220031b00b8050026412c09400c6c02e014009904a0220031ac09e04c025c12408600b5b827c12e087,0x11d811a9115310fd10ce109f1070101a0fc40f6e0f3f0ee90e930e640e350ddf0d890d330cdd0cae0c580c020bac0b560b000aaa0a7b0a2509cf0979092308cd0877082107f207c3079407650736070706d80682065305fd05a7055104fb04cc049d046e043f041003ba0364030e02b80262020c01dd0187013100db0085002f0000)))) else (if page < 7 then (if page < 6 then (0x2b405b5602ba9014d3809e9404b420219f00fce80766c037320199700bc880463401b1600b89004c3801e000ff07d03d81dc0be03f4001fa0fa07a03b01b80bc8003f41f40f407603700f90007e83e81e80dc05e01f2000fd07a03b01b80bc03e7f03ec1e40ea06d02e80f5fe0fb07582eff41f60eb05dff83f41f60bbff07e83ec1d70007c83d81e80e806c01e2000f907b03d01b00b803c7c83d81e80e806c02e00f10007c83d01d00d805c01e3e01ee0f2073035816c076fe07b83c81cc0d605b01dbfc1ee0e705bff83e41ee0b7ff07c83dc1cf0007883b81d80e805801c2000f107703b01a00b00384001e20ee0740340160070fc07803b41d40e406601b3f01da0ea072033015806cfc07803b41c80cc05601b3f41e20ed056f883b41d60adfd07883b41d7f40ee07603ac1940aa0357803a41cc0e406402a00d1f20f107482a7c41d20e7054fc83c41d20e7f607703a01ce0c6053019a000e106f03701b00d00307083781b80d806802800c10007083781b80d80500182000e106e03601a00a003070837c1a20a1fe070037c1b40d604f017bfc1be0cf04ff0837c19e09fff070837c19fe00d106703301900900287803801a20cc06402400a1e20d10678247841a20cf048f883841a20cf,0xe720e5d0e480e330e1e0e090df40ddf0dca0db50da00d8b0d760d610d4c0d370d220ccb0c740c1d0bc60b6f0b190aea0abb0a8c0a5d0a0609af0959090208ac0856082707f807c90772071b06c4066e061805c205930564053504df0489045a042b03fc03a6034f02f902a2024b021c01c601970168013900e3008d005e002f0000) else (0xd50560260058018d50540260050018d504c008c031aa09e04c0078031aa09c04c0070031fc0d503f004ff01aa07c009fc03540f0013f006a81c0027c00d5030004f5415c02e009ea82b0058013d504f0078027aa09c00e004ff81aa09003f0043f01aa09003e0043e01aa09003c0043541200730087803541200700086a82400ca010e006a82400c0010d505d0240074010d505b024006c010d5057024005c010d50560240058010d50540240050010d5048008c021aa09e0480078021aa09c0480070021aa0980480060021aa0900098043f81aa07e002fe03540f8005f806a81e000be00d50380017801aa060002ea82b805c005d505600b000baa09800c001754120010002f1c18dc7023404103fe07ffd03efd81efe40f3ee077f1038f681b7ac0d7d2069e7033f081877c0bfaa055d1028df80fef407b7603bb901cd980cec40635e02f,0xa3009f409b80989094d091108e208b308840855082607f707c80799076a072e06f206b60687064b061c05e005a40568052c04f004b404850449040d03d103a203730344031502e602b702880259022a01fb01e501cf01b901a4018f017a01650150013b0126011100fc00e700d200bd00a80093007e00690054003f002a00150000)) else (if page < 8 then (0x1f80d505701f005df00d505701e005daa0ae03980bbc01aa0ae03800bb5415c06501770035415c0600176a82e815c03a0177f035415807e0167e035415807c0167c03541580780166a82b00e602cf006a82b00e002cd50560194059c00d50560180059aa0ae05600b8059fc0d505401f8051f80d505401f0051f00d505401e0051e00d505401c0051c00d50540180051aa0b605400d8051aa0ae05400b8051aa0ac05400b0051fc0d503f008ff01aa07c011fc03540f0023f006a81c0047c00d5030008f5415c02e011ea82b0058023d505400a0047fc0d504f01f803df80d504f01f003df00d504f01e003daa09e039807bc01aa09e038007b5413c06500f70035413c06000f6a82d813c03600f6a82b813c02e00f6a82b013c02c00f6a82a013c02800f6a827804601efe06a82700fc01cfc06a82700f801cf806a82700f001cd504e01cc039e00d504e01c0039aa09c0328073801aa09c03000735419c09c02700735417409c01d00735416c09c01b00735415c09c01700735415809c01600735415009c01400735413802300e6a827813801e00e7f035413007e00c7c035413007800c6a82600e6018f006a82600e0018e006a82600c0018d5057026005c018,0xe090dcd0d910d620d260cf70cbb0c7f0c430c070bcb0b9c0b600b310af50ab90a7d0a410a0509c9098d0951091508d908aa087b084c081d07ee07bf07900761072506e906ad067e0642061305d7059b055f052304e704b8047c0440040403d50399036a032e02f202b6027a023e020201c60197015b011f00e300b40078003c0000) else (if page < 9 then (0x248017281273011d60239c0472808f6013a804e580ac0175806c01758034017b006802e3809c00f1c02e0079c02e0078e00f003c7004801e7004801e5002d400ba0059002c600b9802f811bbf621ac7581a772f192ff81f80d503f01f3f81f00d503f01e3f01f00d503e01e3f81aa07e039fe03540f8073fc07803540f8070f807803540f0070f006a81cc0e1fc0d503f0197f01aa07c032fc03540f0065f006a81c00cbfc0e006a81f80c1f80e006a81f00c1f00e006a81e00c1c00d50398183c01c00d50380183801aa0650307e035419c07c0276a83380e604ed5067019409dfc0d505d01f8075f80d505d01f0075f00d505d01e0075e00d505d01c0075aa0ba03280eb801aa0ba03000ebf81aa0b603f00dbe01aa0b603c00db5416c07301b78035416c07001b6a82d80ca036e006a82d80c0036d505d02d8074036f806a82d00f0034fe06a82b80fc02e,0xa620a4e0a3a0a270a140a0109ee09dc09ca09a909890969094a0929090808e808c708a60886087308610850083f082c081a080207ea07d207ba077e0742070606d706a8066c0630060105d205a305740545050904cd04910462042603f703bb038c035d032102e502a9026d023e020201c6018a015b011f00f000b40078003c0000) else (0xd5064d5826c1175608d045cd82341178e0a7043d3825c10f4e089043cb822410f260878b043fb039f7039eb02580afd81ac057b40d602bf606d035e7023809fb819c04fdc0ce047de067023e9033809f28097a819768197481973808f9819f5819f2808f9819738197d816c037ec0b604bbe05b00dfb02f816ee816c037ec0ba05bbe05d02df702b805eb811c02fdc0ae047ee05f02bdf02b811fb81640af640ae047e6013b6013e605bae013e6057b6057da04d006ed02881374812401364092009d2059024c902380274812408f64092047a2049023d180cc056027012008e006ca0059a005ca04d,0x7480733071106ef06cd06ab0689066706450630061b060705f305d205b10590056f054e052d050c04eb04ca04b604a2048e047a04660452043e042a0416040203e103c0039f037e035d033c031b02fa02d902b802970276025502340220020c01f801e401d001bc019b017a01590138011700f600d500b40093003c002800140000))))) else (if page < 15 then (if page < 12 then (if page < 11 then (0x73833c17c0b0057821e5806c01e00c005a024005d702280dc04a01f00c005e02a00d003801800bff07903bc1c80cf0514001fe0ee07203781ae0be05d828b7c19e08fe106f03541a00a0f002c001fe0fd075837819e0bef007683a81c80cc0564001e20ee0740340161bc09e00ff205d02d01660a20497903bc1c80cf057828a000e106a8340141b40d6048004000b0007083781aa0a0f006d0358124070002f7833c15e0a20380017681ac09e00f0017541700a004c8258031d60cf05f02c015e08e04580bb541780a004e8268039b40d604e007000be40da06b02480b4056002ff03681ac07e002f5039815c0a201700166c07601f00e006e03201358010006102f01600a0020aa800a00300133815c08f10048013c06002000880300111002800c00400110070032fc0fe04001fc0f407602780fb8e067027f1c0ae04fb803c010007d03881b80d004f026ff03f01f60f2075036bac1960abfb07582afec1d60cbef07582afec1de0ebed07582afec1da0ebef07683af9c18e0a7f7073829fbc1ce0a7e9073829fdc1d20e7f207503981c80a2eb073ea8257d41abba0d5d906aea824fcc1abb60d5d706af3035819c0c8063821b941abaa0cd,0xdd30d8a0d330c9c0c530be20bc00b840b730b1c0ad30a890a680a1f09d60999095d092008d7088e0852080907a6075d072106cb068f064605ef05980566054504e1048a0426040303e0036f0326030402e202c0029e027c025a0238021601f401d201b0018e016c0130011b010600f100dc00c700b2009d00880073002a00150000) else (0xe2c6ed0720193391926aa021800c004aa808a00500138c0cee3013a000d506802800c004c0246402a0130090022009002800c004c940ba04f00e803d0007e03c81b80d5067828012407c030013f801aa0b8050025011006000c4b80dc03e01800bc04c00ecf057828812408fac0540297ac19e0cb064028810d4409f04e826c10d980ac04e023411400ccc056027012008d0067202b01500a50510093901680a80528288049c80b40560294144024a2049022810d2c01e00c005a023006554027807c01e004f205b02d01660a20496c506d03580fe05f027d801c008003081780b804f0100046e008003f81c40d004f0180046aa04400a0030014808003a0110070012fc08003f81cc09e03e9e04001840bc05702800f804001f00c803bd817c0b805b829812d70078033c100071032813c061a20cf047cb00ca03c01800b40196004001f40c205e027808003a011f005702000e206e036014007c03001780a801dbc0be050027c12c08e88011c060020008803000f55022009002800c005a029010004401c004aa804f008803c00955022009002800c004001d00c804401c004aa802f008803c0099cc1980c8038814409fb40d602d015800ba681aba702e00f0066032010007d03c81c40dc0500186f02f813e000ff07d03b81bc0beaa812e037013c07c03b01800bc05a004aa804f017803c009e40f1077839019e0a2ff07d83dc1e40e406a032c1440929702b80ce04701f00c005e00eb803c00e206e03281400613603980f80700370137c02000f207603881b80b004901c00c3881440937004001c40dc0650184b815c06e01f00c005e023e3813c093fc0de067e605702a014e0a204371c1ce0cf,0x13541322130a12d812a61290127a122311b4117510ea108710300ff40fd20f890f4d0f040ebb0e720e290de00db10d670d280cdf0c930c220bbe0b3e0af40a6a0a2109bd099b095108e00849080007a9071c06dd0650061105c50589057104d704b6046c03ec03ad036402f40290023901ef01720151010700b0008d006c00230000)) else (if page < 13 then (0x2220e603b01b80d0067023009a5e0c803401600a00490230022e2086023009802c00e004001e5e086023009802c00e004001fdc1cf82f0079cf0dd416403290044106f03700bc05cc9014009a010006a5484001f40f607702000f40760375a804e0260038018b5057f04e0072d415fc130018b4c09800c57e2aa8248025da8e820f203976839f83c80e5d0c1e4072e8470307503900d4064e8470307303900cc064e80717073019ae9169c14409e011007ad4828813c02200f5d22d48288045740b4e0a20115ab051008bb483f81f007e03c76b07f01fb9f1c5f6283681ac05a02b6730660320098048d380cc0640130091928c420b601b64a311e4a05d02d8074036c900b601b64a31082e8075920c43888bf20ae0176222fde2005700bb1117e4168034c405f9bf45d105400a2fd174efc02a00517e8ba20ac0165f82e8dd02d4da82c0da62bfca8240c40202c041eeee834dd3064bda41fc0fc03f01f3b583e00f1c08dda0e00306ef0700183581a6c19c04ed3a0ce02764805d00eb1002d00697e015802c,0xc320bce0b6a0b060aa20a710a4009f409b60943090408d208a0087b0849081707e507c00774072806f606aa066b0639060705e205a3057e0566052704e804a90477045f042003fb03c903b1037f03670342031002f802c602ae02890257023f0227020f01f701df01c701af019801810142011d00eb00c60094006f004a00250000) else (if page < 14 then (0x7883841aa0cf05f02bc14402ee820f006a81c2000e106a833c12300078835419e0ac03000b002101078835419e0a204601800217e82000f1076035419e0a203000b00440108f02780bc05b02780bc04001f00ec041e20cf051024812208c008678288124091047eef06a833c16009104601800215f81aa0900085d008003c41d80d50678288044010ed60fa078833c13e06102f813ffc1f40f106f033c17c07ee820fc06a81f2000f1076035419e0a2048eef06a833c13e09103070835419e09f04d023803dc7067813f811bb41aa0cf050018009002200f0043a083e81aa072036813405b1002800bc0400110070032aa01b80bc050017808003e0110070030009c20d5067831c13a08b00e64809b02d80ec03e019009802dd04dde170079035419e09f03901b80d806002800c2e803841aa0cf051028004401e0090042e8071c144092043019c024004b805001800b403a01a008803b7013a09a04a0230039aa0bc050027411601cb801c40dc06c034014005bc7079035419e0cbc400ee06782f81600aa051024805d7c0a204fbf60f2072033c17c0b005102380740360177903901a80c705101c80cc06402a012008e022009002800c004ba4555051027804401e0094001fa0f207883901a80cf05802880e10007e83c81e20e406a034019e0b005101c3a01c5c0d4066c945f9077033c17c0b00510278074036017007ae8027804401ee406402d0150098048011007c02e01200500123c05e01f008003e0160076ee36283681add08e060e403501980c9d00e2e071037813fa01c5c0de04f017d5409701b80ce03e01800bc05a00e0026f028813fb81bc0be05802bc14009f04700b803d000710370140092030014808002200ce406a03301900b405602a0088025c80d406603201500980480110013901a80cc06401100480140060027203201680ac0540260120024004e405a02b01500440120050018009900a804c024008802400a0030012a206402a0130090004b883980ec06e034019c08c026b083980ec06e034019c08c026bf83980ec06e034019c08c0269783980ec06e034019c08c026,0x181f17bc178a174d16e9168515f81587152314e71481144f13dc1376132012ee1297124b11f511d2115210f910a210150fbf0f590eb20e320dcc0d6a0d210cd80c810c440bd10bb00b230a5809ff098108f608c4082a07f80762070b06d9068d064e060f058f056e04f1047404050396032702b8024901da0190012c00c800640000) else (0x3f017807f880c405f7a0ad04ed082741234209f04edf82ec16f7e0bb057df82ec13fc20a104cf0828413bc20a104ff08284123fe0bf05bff82fc15f0107f83e6020ff07eff82fc1770107f8386020ff078d0010003e01e00e0060020fa03d016e202f016e202d008fa03b016f101880b790148067901b80a7901a80a710148047c80e4053880bc053880b4053c40620298103e81e6040fe07dfa03d01dc081f40c30207d038e202f008c201d008e10108046100c8046100f8047880c40230005f02f01700b0050404173720a1bd05cdf82e6e41638404201fd506782bc1440610288134044010f107303541a00cf05682a014409103871c1aa0cf051024009a0220087883841bc0d506801835419e0bf057818009e01ed506782801200600170078021d041f80f006a81b409bf60ec06a82fc15fc706a833c15c0a202680bb5417409e04e026f841aa0cf05f818009fe20ee076038419e0b003874038b871c1c80da06b032014409204301a809a012,0xb760b560b350b130af10acf0aad0a8b0a690a470a250a0309e109bf099d097a09570935091208ef0898087708570837081707f607d607b60796077607550735071506f406d206b0068f066d064b062b060b05ea05ca05aa0589053f0529051404ff04ea04d504b4044403c70363031a02c40261021501d90182014600fd00a70000)))) else (if page < 18 then (if page < 16 then (0x2100f80770808403b880879010fa02181010d882bc153620af056d882bc1237e0b7057f882c415ff80ec03f0203ffc043f80c7f417a0b5bd05a8276f41760b5bd058de82ec15bfa0bd056fe82f41774209d04cd0827c13342099048d0827c123620a1bd050c081fc0e302071030c081e40e37e0b704fdf82bc13f7e0a1bf058df82f7f80fc077fc07e0378103f81e7f80fc03f0207f030c0414301058c0417b0105fc041e20e18083e41c30107c83c6020fd070c041fa0f1f406a01df4076035e406a019bc03e010007d03c81d80b0035e406e019f203901bfe03700ff901c8066100e8066100f806708084033f80dc05ff80ec05ffc07e02f,0x7c607a607850772075f074c0737071506f306d106af068d066d065806450632061005ee05cc05b7059505730551052f050d04eb04c904b4049f047d045b0439041703f503e003cb03b60395037403520331030f02f902e302cd02b702940271024e022b020801e801c801a801440124010300e300c200a200820061004100210000) else (if page < 17 then (0x5800e206102e016c0a004f01074107803841aa0ad0368137c41ce0d506782b41440910458043540ac04e02680775417e0af02e016c09403c0118076c015541aa0900086ef07703a01aa0d003801900c1e20eb06802c015e0a604700bbb59d04c900eb06a80f403bd042e00f007683a81aa0cc05d81c80d805002780be2005002780bc0400110067e83e81e80ec06e01f3ac17c0af056829811c02efb07603ac1aa0af053023805d7003f81c40ca04f0184780fe05b027807c03a0110074001fc0f2050013c06002d00e804710036c19e0a2050026805c02200f55409701b809e03b01800bc05a004b803c00fe0710338140092030aa812e08f01b80bc030017808003e00e0024b80fe04f01800bc05a00e005cb80fe06e01800bc04c00e9701fc0dc03001780a801d1107e01f80fa07103201700a004f01800b403a011fe04001fc0f406e02f00f80780380180082fc0fe03f81e80ec06e02f7f02000fe079037017807c03c01b80c00410003e01e00c005202000c804401c00cc900ba05b00ff7819e0af050027c13401e88014005202000c804401d55022005002780c005a01d008801220050016807402200eed60fe07c0206e007f03e81c409e02d008f903b81c80be05782a414409204700bae00f004001fc0e206c02780462005001800b403a0110074a015006801b80c00520260125702000dc03e01e00dc06002f01500a40412e05701b80d603e01780b401d1007802a012002000880174015a09d048823bb817c0af053024411ddc0cf05f02bc154091bf01fc0ec06e030817803fc20cf05f027c12c08e00f7703ac17c0af054828812408e01740017807c03c01c00c004001f00d003ae416a099b905b82d7d0168077d01d8077e80f403b720a904cfc82e4153f20b905bfc82e4133620a9048d882b412302031f10588247c41620a9,0x150714a3144a13da139e132e12ef1289122611cd112610cf108610300fcd0f830f1f0eae0e3b0dc80d640cd70c730c1c0bc50b200a960a3f09b50938090608b0085907e6079c076a07130696063205db057704ed0489043203f603ad0364030d02b7024701ca01a80186016601460125010300e100bf009d007b0059004400220000) else (0x76b0be03f00fe06c02e016c03bfc07f03d01c40dc05e017809801d6003f818409e04d0100076000fc07903c41c80d4067833017c0af05102380e002edda10107f83c81c807c03901900c17e02000fe07902c415e0a2027808803a00480837815e09f04d022fc81ce0e406f034019e0c605f02c015e0a204900ba000f207383901c20db06a033c18c0af051024afc15f81c20d0067832414409203880c40090007703ac1c20de06d834019e0c9057828812402eba00f2078838419e0be051024804401eee073833c17c0af056828812402ec900f2077039019e0be05801fc07e02e01162008083d016409401a7410bf05c01fc0fc07903c010007f039019c0bc050026c041dc0eb06782dc15e0920174001e20eb07403401600708003fc1d40e406f035c19e0be0517703841bc0cf06502881240910274001dc0e106f036c1a00cf0630288124091afc0e1068033c1920ad0510248020004bc05802b41540a40465f808003f81e40ac051028012004f018008803a004ff07d03e01e40f107303781ac0cfbf03f80fe07a03b01c409e02f88013c09a02f0100044019a00c9056828814009204882380219e0a204f824811fbbc2020eb03901c00c8060b803c00f2071037019c0a0030ed65f805c81c40d2067d0058028012208b0447410b804041e407e037019c0a0030c900b901b00a32504001fe0e406b833c17c0a203f00e806d0007903c41c80d406783241600a90517410b803c81e008003901b80d00500186a815809bd60af053028411c02ed506782f015e0a204e824409e02e00e6a833c1980a205082740c002e00e6a833c1740a003e018009e03ac440d506782f014409d048818409e02e01100840397401aa0a204e82440c202201080735419e0af0510280136091045013c05d7401aa0cf051027412004f02680b804402100e004ae8035412002200847813c05e017808003e01a00774238185c01e00e404001c40d8064028013c061e20cf050024411c08c8003841aa0cf050018009f7441c20d506782f01440720368137a08354178072036813405b6a02200d50500270120050018008003800e003f4107883541780ad03e6ef2e8035419e0a2050013c04402100e00475417409e04d822bb819e0af050027c12208e043813c05daa0cf05d82c015e0a204380bb10035419e0a204e822c05c01cba05a606a824410e0610110086bf03541a00af0500238110010d505f827411601c,0x1ba31b3d1acd1a7619c4195118c4187a17d6173e16b1160c158c151c148f1443138f132b12d4126311f3116810e8109f0ff80f880f240ecd0e5d0e210dc80d640d180ccf0c5c0c2a0b9d0b1f0a9f0a7d0a3409b7094708e4083d07ca074d06a6066706030569052004c9045603fd03630317028a024e01d1016e010800a2003c0000))) else (if page < 19 then (0x10007903c41c80de06d835019e0cc058028811c06ce820fc07903800f8060e406a033c1920af0510274124091b0012e08f024812007102f013c05e02000f8040009888bf20f2072033c17c0ad051024805d7401fe0f206b035019e0a204e808803d9201e40f1072033c17c0b003f80fc0457481440a104e808803c0100025d0079036c1a80cf05f028814009d049008803dcfc1fc0f207801f80e1e40db06a033c17c0a2050027c13a09200f72035019e0c9058028813a092048d7e08f02480bc03e01d80dc04001f0070013a103a81cc0e406b02880c805a02b6b833c17c0a2050027012001e00e0060021e40e406782f81600ad051027012409004700b80380108003c81e20e406a033c1920a20500248122010c445d1079039019e0be0580288124031008f4238183900e206f032013eaa044009e04d0180080032011c445d1079039019e0be058028812408e03880c73c0e206c030817009e04d01680800230007f83901ae0cf051028013f5f82c209e04901b80bc030017808003e00e0026222fc83c81c80cf05f02c015a0a2049023805d748b4e0db06782f81440a0047022c04401ef1070834019e0c9051024812204f00874107e03c813807c00e6222fc83c81c80de06782c01440a004f823805c01ef2072033c17c0ac051024812008e01700b00500108003fc1ec0f2072037819e0be0516222fc83c81c80cf05f02b414408e04580ba000ff07d03c81c80e106782f81456004001840bc05c0280077bc1a20cff207883901bc0d4067832818c0a204772035019e0b0051028012409104600438185c01fc0f007202000e206c032014009e0308003c41d60e806802c31003c81c80cf05f02b414408e04580ba000ff07903901b60d4068033c1920be051024811d6001e009204801fc0e206c028013c05e02000f80400090007903c41c80d4067832415a0a2bf00e406a033c1920a205002480580220080012000ff072035c1a80cf06302f81440918003fc1c80d7068033c18c0a204fdd2070828814202200f00400090007903c41d00e406a033c1600a2d605b026012e0920437703901bc0d4067832818c0a20490247901a80cf06482b41440a004902440219201ae0cf051028007402200f4041e40d4067828813e09a049007aaa04400e2050027808002200c00272035c19e0a2048013c07402c011007c02400f002440120071028008002200e0066b833c1760a2050027c03d7e07f02000fe07a02f013c05f0007f83901ae0cf05d828bcc1c00d00648288140092038018003c0180085f01f807d03d01c40d805c01e554088014009e0300100044018004bf03f810007f03c819c0bc03e8003841ac0d0067832414409f04d024810c01e,0x1ebd1e181dcc1d5c1cb51c351bb51b351acf1a3519e9195f18ef186217ef176516b4161c158f153614d0143613b9135512bb12211194111710cb10240f800f0f0e820e110dba0d980d1b0c9e0c040bba0b3a0a9509e1097008d6085807e70781071006c7064a05cd056704f6048303df037b032502c1026a01d3016f00fc00980000) else (if page < 20 then (0x1bb8d8a0d5d505e02b014009d048022a7012003c0180074034011007003000b3a01f00ec04601d00d72035c19e0b0051028013209100872035c19e0be0578288140091008703079008f6813c09c04d82481157c0bc05d82dc1540a7050027c11c08b01d007a000f1075834017c0af0475f81fc07f03d01c40bc04f01f740381c7813c05e01d807c03a00eb002000c2057028013c0339201d60af05580f6f815c03f7004001c40a004901800bc0131e02f00dc04001f003f42381871c1c80cf032001ec20ca04001c80e206e02f01680a8050027811806002200700280097104001fc0dc06102f015c0a003e0105702000f607103701ac0a003e017803ab811c00f3605b01fc0f203e01b809802dc0c2fc0fe07c03c81d40e404001fc0c805e02780f806fc7033801eb810007f03b01b809e03e01800bc04c01f8003fc1ec0ee075833c1600afc4012e05701b806002d0130038017980ac0480234115aa0bb050027413569813808700f806c009a6c1e00eb06b01c00cc06402b6e02f014009d04d0252bc11e087fe07801f80e1e40e406782f815e0ad051024805d7e01fc0f2077035019e0be057828814009f049013c044004f2072033c17c0b005782881240910470234113e40e406a033c17c0b0051027c12409100879039019e0be05782a414409204769a2aa03901a80cf06602c014409204882240c204f0110080009c702b8126bf03901a80cf05f828812408c0090042d80ec05e02b80f807603801b809803e00e005ef033c17c09f04d02473983981b40d604e02480ac048ce60d5067032009174013c01e00964807702f816008e04580fc03fc7067821f901ac0cf02b0134045bc0be051028013e09d04c823803de40e406b033c0ac04d01172035019e0c9056828813a0920488043c41c80d4067832414409d0490247f80fe07102d814009e02000f80440192e08801fc0a004f017808002200e003f4038b81fc0de04fc40101079039019e0a204900c4023c0c1f80f2078039010006102f014009e04d0180083b51c0c1e40e403264a2fc84041dc0cf05102780fe03f00f7903901c00da06b033c14405a02b0134044020,0x187d185818021785173b16cb165b163615ed155614ff149b1483142c13d513961375131112c7126e11951117109a107910150f610f3e0eb40e500ddd0da10d650d190cb30c6a0c480c190ba90ae80a5109c709570889086607e6074f070606a00661062f05c905a6055d04ed0497041a03aa032d02af027001fd0156011700970000) else (0x3a084001e80f207803701aa0cf0588270122071037014003e01c007002f5419e09f048823010e02f0168070017bc0da050027c1380960490238115aa0cf04e824411808700e7803540de04f017e782b809e03001780b404001f00e8038017a00910470230110010e406b033019005a02b01300917609f04e825811d55009e011007dc00e206e036014007f6004881c40c2056028013c09a01fe106782c012208e0465c00f20710360140060029aa81100280134060029010004401d2c03e81c406002d011f702ec1600af047022c05d940bb055027412208e045802b20150090044821a6c0b601f00e006e026009de00f003dd009701b807c0300178098024006b00092048013c05e012007e5f06aeee3629ac63c05e01f008003e013b002000c205e028013403b55025c06e033813c07c030017802800988815c09e017007afc08003f81b80b604f01dd540e3833c0ae004e060f207803900e18801760ad0175d004e024803947e007103701840bc05002480c004000996019407803001680aac007d030816c0a004f0106ee06a81680adbb81aa073ddc69b009d701b80a003b01800bc05a01d008803ae8047813c05e01d808803a00eb803c010007d03881b80a002d8f017809e02f010007c035bb81aa04c0244a015006801a80c005a0290045f01f808003e81940b803cb001f40c205e0280134041aa0bb050027c13b840a2049f005602000e206e035814006002f0168074019e00cf06401c40dc068030816009e0490180080011a00cf066027c1380910470228110010d88673fc04e02000fa07a036018407801d00d00523c05701f008003e0190076ee06a827812005e02d814009e02f010007c03a019008eec06af4107903b01c00dc05f81fc0f606001deee06a8320098048fe04001fc0dc05e02d80ec04001f00777837c19f840be057,0x150e142613a9133912e312a7121d11d411711135110310b910480fff0fa80f350eeb0e950e320df60d9f0d7f0d0c0cb30c9b0c760c2c0bd50b550b160abf0a800a410a0f09dd09d50958090e08b708850860083b07be075806f4069d066b060705b00559051d04fc046503c10344032c02a2024b0197017f00ff00c0004300210000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1344 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<4895 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank) i else 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010015000010208000000200001002000000024000000100000000000090004800
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<4896 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<4896 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<4896 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<4896 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<4896 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<4896 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<4896 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<4896 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<4896 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<4896 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<4896 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<4896 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<4896 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<4896 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<4896 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<4896 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<4896 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<4896 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<4896 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<4896 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<4896 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1344) : refAt i<4896 ∧ rawSeed i=rootMask (refAt i) := by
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
    · by_cases he15_18 : i<1152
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
theorem seedOk (f : Nat → Bool) (h : ∀ j<4896, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1344) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<4896, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1344
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8384cd8020e0bea008380128020e14ee008383e68020e05e2008385058020e0a16008382848020e0a06008380fa8020e09de008382768020e061e0083813b8020e14f6008384d28020e05d6008380fe8020e0402008381778020e041e008380418029e148200a782188029e0dfa00a781ed8029e081600a782278029e0bfe00a783a58029e00ea00a783c28029e014e00ad82bd802b6017a00ad8075802b601da00ad805b802b6146600ad80d581aba010708170041c02340107099b0041c17d401070a770041c1bec01070a0b0041c1424010705070041c020c015b044f0056c1834015b06a50056c1ff4015b07c50056c284c015b05fd0056c18dc015b063b0056c18b4015b07850056c20bc0c4d0083840b8020e011a008384cd8020e0bea008380128020e14ee0083837d8020e13d2008380748020e010600ad81ec802b607ae00ad81be802b60ffa00ad83c2802b60f2600ad8051802b601aa07588041c266c010705f50041c009401070a770041c02b4010500e98289803a60a1600e98288803a60f8a00e9839a803a60f8e00e984be803a6085e00e9816780b62010709e90041c004c010708170041c0234010705130041c144401070a190041c020c01d300b30074c064c01d300990074c28a401d3031d0074c0b5c0dc5008380468020e0a16008382818020e138e008380518020e010600e9803c803a6081a00e98204803a60cbe06a28056c004c015b008d0056c266c015b05f50056c0094015b0a770056c2944015b04490056c13fc015b05010056c1424015b05070056c13b4015b06370056c1904015b05fd0056c1e14015b074b0056c01d4015b0a130056c028c015b057b0056c27fc015b00bd0056c03ac015b00f30056c03d4015b00e90056c1b7c015b00b70056c191c015b06450056c1ff4015b04a90056c28e4015b0161033e4008e1476002385288008e08920023831f8008e0c66002383148008e0a12002382838008e09de002382768008e14f2002382a88008e06ca002381c78008e0ca6002383358008e0cca002382fc8008e004600ad8020802b60fde00ad8403802b6072a00ad853e80e4a008307cd0020c266c008305f50020c07d4008304ef0020c13b4008302e90020c07e4008301fb0020c09dc008304f1053d4008e1476002382778008e14f20023851e8008e0c46002383168008e0c6e002382fe8008e1426002384ff8008e089e002385288008e08920023831f8008e0a16002382818008e03ea002381748008e0b86002383de8008e0f96002381cc8008e0046004184ab801060e8600418520801060722004181428010603ce0a728011c28ec004703990011c29e400470a510011c11240047063f0011c18cc004706290011c0e3c004706530011c170c004707cf0011c19b4004702e90011c13bc00470a3d0011c188c0047062d0011c18dc004705fd0011c284c004709ff0011c1f2c004706ed0011c266c004705f50011c13b4004705090011c141c004705510011c0d940047066b0011c1994004705f90011c0e34004700230020c0104015b03a10056c29dc022d0041851d8010614f2004181c6801060732004183bf8010614a200418224801060c7e00418319801060c52004181c7801060ca6004182e1801060f9e004183368010605d20041827780106147a00418311801060c5a0041831b801060bfa004185098010613fe004183e5801060dda0041817a801060f7a004183d6801060e46004184cd801060bea00418276801060a1200418283801060aa2004181b2801060cd600418332801060bf20041801180106089e004182858010607460041832f80106073e004182818010603ea00418370801060b3200418142801060ad600418539801060632004181718010603ce004182798010609e200418315801060e9a00418020802b60a2e00ad8155802b60cb600ad81c9802b602fa00ad803c802b60d3a00ad80588021200830a3b0020c1dfc008303010020c2944008304490020c18fc008306330020c18a40083038f0020c194c0083066d0020c008c0083050b0020c0e8c0083065f0020c0e7c008305030020c14640083065d0020c0a7c0083051b0020c05ec008300950020c0e94008305c10020c028c008301190020c0e5c008300ad0020c00dc00810399851d80e6614f2039981c680e661336039982fa80e6605d20399827780e66147a0399831180e660c5a0399831b80e660bfa0399850980e6613fe039982e180e660f960399837680e66025e0399852880e6608920399831f80e660c660399831480e66071e0399832980e660f9e0399833680e6605ea039983de80e6609da0399828480e660a0e039982a880e6606ca0399833580e660cca039982fc80e6600460399828580e660a06039980fa80e660c6a039984a780e66135e039982b280e6611120399812880e6607260399831580e66073209518279825460ea2095183a0825460e9a095183f48254600a60951853982546103a09518142825460f8a03a082e1c28ec0b87099b02e1c17d40b8704ed02e1c14240b87050702e1c29e40b87055102e1c13bc0b87036502e1c29440b87044902e1c18fc0b87063302e1c18a40b87038f02e1c194c0b87066b02e1c19940b8705f902e1c0e340b87002302e1c140c0b87050b02e1c0e7c0b870a3d02e1c188c0b87062d02e1c18dc0b8705fd02e1c284c0b8709ff02e1c113c0b87098502e1c27a40b8703a302e1c197c0b8704ff02e1c14040b8701f502e1c0ba40b87089b02e1c0e840b8705a902e1c256c0b870a7f02e1c07e40b8701fb02e1c1bb40b87093b02e1c07940b8701e702e1c13cc0b87071b02e1c04bc0b8707c502e1c19b40b87062b02e1c1cfc0b87011702e1c18d40b87025102e1c22240b87030d02e1c1d940b87039902e1c170c12a3064b04a8c28140c8d011783e28045e025e0117838d8045e09fe011782808045e0b52011783bf8045e12a2011782e18045e14d2011782a38045e022e0644853fc0e8414ff0513053fc142c14ff0511053fc1eac14fd) (ReplayFast.packedGroup 4 0x12c28ec004b050d0012c0b94004b05d50012c266c004b05f50012c0094010700130041c0bc4010705010041c0bfc010705df0041c205c0107008d0041c1d54010704530041c0c0401070a510041c11240107063f0041c1454010705130041c142c010705090041c140c010702e90041c1bbc010700830053c0104014f00a70056c1664015b02850056c226c015b06f10056c29cc015b07230056c0bd4015b07c90056c1b84015b056b0056c0b8c015b01e70056c29d4015b031d0056c0c64015b05e50056c0eb4015b06ab0056c0264015b06230056c0284015b0a230056c09840c5d00a7851d8029e0a1a00a781728029e0baa00a782848029e002600a781788029e0a0200a7817f8029e0bbe00a780418029e008200a783778029e14ce00a784cd8029e0bea00a780128029e0eaa00a781808029e084e00a781dc8029e0ffa0a748041c28ec0107050d0041c1bbc010702e90041c0b94010705d50041c266c010705f50041c0094010708170041c0234010707550041c0bfc010703010041c0bc401070a0b0041c142c010705010041c1424010705030041c1eac010707bb0041c1f2c010707db0041c2024010708030041c1bec010703db0041c29dc010704310041c109c010705ff0041c1ff4010706490041c29d4010703b90041c020c014f0a150053c0794014f04f10053c0e14014f0a7b0053c1d34014f028f0053c25b4014f07810053c2144014f07af0053c03540eb1008380098020e011a))
def a0 : List (Nat × Nat) := [(17,0x1aa0cf048823010e01c), (18,0x6a833c12207001780b403a00b), (32,0x6d033c16009f04e0244118087), (116,0x3a084001c00d505e02ec102071), (139,0x33995f81aa09e04902440e206e030813c06002f00f806401c004)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x20f83328083e02fa020f80808083e0b56020f83998083e05d2020f828a8083e09fe020f80148083e0daa020f81718083e03d2020f81ec8083e03ea020f81c18083e1022020f82f58083e0fa6020f851e8083e001a020f800b8083e0a8a020f80018281a026709e10099c04cc146501f58004807d612b20a2480f4c0ba403d3002900f4c002c03d30a630512405f60b4a017d8281805f60bea017d80758182202f7030100bdc17a402f7059500bdc05f402f7032d02fa402c6147600b18399802c60a0600b18505802c60c1a00b18212802c60a1600b18214802c60cbe00b180b1802c60a1a00b181b6802c6079200b18283802c60a1200b18305802c60d4a00b18509802c60bfa00b1831b802c60c5a00b18311802c60ca200b1830e802c60cca00b1819c802c60b3600b18180802c60a2a00b18287802c605ea00b183f2802c60ff200b18398802c60e5a00b18395802c6073a00b181c1802c60d5600b1850e802c60c0a00b180bd802c609da00b180fe802c60bf200b18104802c60aae00b18048802c605c600b180f4802c6101600b18051802c607b200b18215802c6016201f5803c807d602b2008480bdc28ec02f7050d00bdc14ec02f705f700bdc0f2402f7050700bdc142402f7060b00bdc1a9402f70a1300bdc17f402f7063700bdc18b402f7062300bdc1aac02f708c700bdc0e7402f7050300bdc282c02f7060d00bdc109402f7050b00bdc10a402f7065f00bdc058c02f7036d00bdc194402f7061d00bdc199402f7033900bdc166c02f7051500bdc175402f705fb00bdc178402f702e500bdc220402f706c300bdc038c02f7007f00bdc086402f70a4900bdc1c8402f702eb00bdc17ac02f702e3033c4059e1476016782818059e1416016783068059e084a016782858059e08520167832f8059e02c6016782868059e06da016781e48059e0a0e016782848059e0c16016783528059e1426016782fe8059e0c6e016783168059e0c46016783288059e0c3a016783328059e0672016782cd8059e06020167817a8059e0fca016783988059e105a016781ce8059e0c02016783bd81b0a02c7017b00b1c05f40d4501618285805860a06016185208058602a2016180b18058601fe016183518058602ce01848081c140c0207050b0081c109402070a0b0081c1834020709850081c144c0207050f0081c10ac020702c70081c0b14020703210081c0cac020707630081c1e840207064b0081c29dc020707810081c214c020701370081c07640395010180818040602020a24808cc1f2c0233071d008cc1454023302e3008cc001c0bd500f58289803d60a1e00f5819180b1201e7071d0079c1c7c0afd00eb84cd803ae13b605fa8063c28ec018f031d0063c1434018f036d0063c0f24018f05070063c1424018f060b0063c1a94018f0a130063c17f4018f06370063c18b4018f06230063c1944018f061d0063c1994018f050b0063c10a4018f065f0063c0ce4018f04250063c282c018f060d0063c144c018f05110063c029c018f05ed0063c0b5c018f07d70300402f6061e00bd807f802f60b1a05f28056c144c015b05010056c1444015b05030056c0b5c015b02d90056c149c0ad900a7851d8029e0a0e00a782848029e0d4a00a785098029e0bfa00a7831b8029e0a0600a784ad8029e0a1600a784c28029e0e9e00a7818f8029e0a2600a782868029e09fe00a782888029e063a00a780b78029e02da00a780b48029e140e00a782f68029e0cba00a783518029e0b1a00a7816b8029e05b600a781688029e0f7200a783ed8029e0a5600a782988029e059a00a784558029e0d7a00a783258029e10b600a780c982162010703570041c0d840107079f044c401d6004a0075803a8020e0ffe0083839880d2200eb0a3b003ac143400eb02e5003ac175400eb099b003ac17d400eb0451003ac294400eb0449003ac18fc00eb0633003ac18a400eb0453003ac194c00eb061f003ac009400eb0a53003ac004c00eb0817003ac023400eb0755003ac0bfc00eb0301003ac145400eb0513003ac29d400eb06ab003ac0d2400eb0623003ac18b400eb0637003ac17f400eb002b003ac027c00eb009d003ac0bdc00eb00750041c1c74010707db0041c2004010703ad0041c01cc010702610317401d61476007583aa801d6060200758286801d605ca007582ea801d61336007582fa801d608a200758528801d608920075831f801d60c6600758314801d608a600758329801d60c3e00758012801d614a60075853a801d60026007581a4801d60d5600758311801d60c5a0075831b801d60bfa00758015801d601560075842a801d60782007583ad801d6011a0075817f801d6102e0075804f801d601320075818e801d61426007584ff801d6089e00758285801d607760075832f801d6076e00758281801d60b3200758283801d60e06007581da801d6056e0075815c801d6020e0075803a8020e04ee008381d68020e0542008381518020e0a320083832d8020e119e008380be8020e05a600838516818e200eb0a3b003ac114c00eb0755003ac0c0400eb050d003ac0b9400eb05d5003ac266c00eb05f5003ac114400eb0a51003ac112400eb063f003ac18cc00eb0629003ac194c00eb061f003ac009400eb0a53003ac29d400eb06ab003ac188c00eb0013003ac205c00eb02ff003ac023400eb0349003ac18b400eb0637003ac17f400eb002b003ac027c00eb009d003ac01cc00eb062f003ac02ac00eb0855003ac0f0400eb0099003ac0c7400eb00c7003ac022400eb050b003ac140c00eb0599003ac0adc00eb02b9003ac09dc00eb0319003ac01d4010707b90041c1f74010706e50041c18e4010703250041c1e0c0107004f005f401d605fe0075817d801d60bca00758509801d613fe00758227801d613d2007581dd801d60eaa0075828a801d60a260075827f801d60a020075844a801d60c8a00758005801d604c200758183801d6103200758042801d600ea03b28015c13fc005705010015c00ac010708cb0041c040c0c89) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x2c7830680b1e084a02c7819c80b1e0a1602c7821480b1e0cbe02c7828380b1e0a1202c7830580b1e0d4a02c7822680b1e0a1a02c781b680b1e079202c7850980b1e0bfa02c7831b80b1e0c5a02c7831180b1e0ca202c7830e80b1e0cca02c780be80b1e016202c7810780b1e031602c7826480b1e057202c7826b80b1e0a7602c782fb80b1e0a0602c7818b80b1e0a3202c7808080b1e0e6602c780b180b1e130a02c784f480b1e061a02c783f380b1e0f0602c783bf80b1e0f0202c7845a80b1e082602c7835580b1e0c9602c7845e80b1e0b3202c7816980b1e051e059e815cc28ec05730a0b015cc183405730425015cc142c05730429015cc197c05730503015cc1a8c05730339015cc141c05730509015cc182c057306a5015cc11340573050d015cc0db4057303c9015cc284c057305fd015cc18dc0573062d015cc188c05730651015cc187405730665015cc05f4057300b1015cc083c0573018b015cc02ac05730101015cc16ac05730733015cc14ec057305f7015cc197405730163015cc2614057309e9015cc17a405730853015cc0c3405730783015cc1dfc0573064b015cc22f405730413015cc1aac05730579015cc0a3c057302d302cf4083e1476020f83058083e1416020f83068083e084a020f819c8083e0a16020f82148083e0cbe020f82838083e0a12020f83528083e089a020f82868083e06da020f81e48083e1426020f82fe8083e0c6e020f83168083e0c46020f83288083e0c3a) (ReplayFast.packedGroup 0 0x2c7851d80b1e1416))))
def a1 : List (Nat × Nat) := [(21,0x19cc2200d5048013c06002f010004401c00c), (58,0xf106a833c13c07001780b403a00b), (65,0x6a833c14009003e018009e010), (83,0x1d08e066ee2aa04001aa0cf05001c40da064030013c05a004), (86,0x4001fa0f006a82f015807c), (88,0x7003540ce06002780bc042011), (94,0x4001aa0a003881800a204f), (99,0x2000e006a833c14007c03881b40c004f), (117,0x3a11c0caa81c7072033c0c8004), (121,0xe706782e415e087), (122,0x10007c83a01aa0b8), (128,0x6ee06a814409e011), (129,0x7403801aa0b803c01800ae04f01800bc04c00e), (140,0x3801aa0b103000a4022009), (153,0x6ee06a817c09e01f), (176,0x3a11c0c2e00f006a81e40dc069032013c09a030), (177,0x1d08e060e4037819009e02f), (179,0x25c0e006a822c0d606002780bc042011), (189,0x4b80ce03e01800bc04c00e), (190,0x3a11c0cd6055406a819009c004), (244,0xddc55408803540a0030014808002200e), (250,0xddc554088035409e0300100064022009), (263,0x4401c00d503000bc040011), (348,0x3801aa06a03000bc04c011), (355,0x3801aa06703000fc05e011)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7590020c010401db086f0076c0b9c01db065d0076c025401db00ed02bd403a6147600e98286803a60a0e00e98284803a60c1600e98352803a6142600e982fe803a60c6e00e98316803a60c4600e98019803a606ae00e983e6803a6143a00e9851e803a60ee200e98179803a6032600e9806a803a60baa00e98505803a60c1a00e98212803a6067200e98285803a6085200e9832f803a6089a00e981b6803a6079200e98328803a60c3a00e98332803a602fa00e98022803a60bee00e98377803a60a2a00e98289803a60a0200e98288803a60a0600e9810a803a6042e00e980fe803a6040200e98278803a60cce00e9831d803a6142a00e983c9803a60f1600e98187803a6050a00e98520803a60efa00e98058803a60eb200e9844e803a6102600e983cd803a6063a00e98216803a6018e00e98471803a604da08688058c28ec0163060b0058c282c0163060d0058c1094016303390058c142c016304290058c197c016305070058c1424016306a50058c11340163050d0058c0db4016303c90058c284c016305fd0058c18dc0163062d0058c188c016306510058c1874016306650058c05f4016300450058c17dc016309e90058c14440163032b0058c1cd4016300b10074c1f540bd900b18195803a200bf059b002fc058c00bf0301002fc028c00bf0a49002fc024c0d450047851d8011e0066004781ab8011e0792004782838011e0a12004783058011e0d4a004785098011e0bfa0047831b8011e0c5a004783118011e0d56004783e68011e0a1a004785058011e0c1a004782128011e0672004782858011e08520047832f8011e089a004781b68011e0ca20047830e8011e0cca004780be8011e008a004782fb8011e0dde004782818011e130a004781868011e0f06004783c08011e0f0a004782098011e0c96004782038011e051e0047810a8011e042e004781008011e041a05d48019c28ec006705030019c282c0067060d0019c10940067050b0019c10a40067065f0019c0ce4006705070019c14240067060b0019c1a940067044d0019c14340067036d0019c0f2400670a130019c17f4006706370019c18b4006706230019c19440067061d0019c19940067017d0019c058c006700450019c17dc0067044b0019c2614006704ff0019c1404006707330019c04040067005f0019c196c006700470019c1aac006700330058c0c34016307e50058c1f9c016307810058c1e140163020f0058c192c016304070058c062c0163028f0058c0afc016309430058c1d8c016308f70058c1d6c0163042b0058c168c14810047851d8011e0e66004782868011e06da004781e48011e0a0e004782848011e0c16004783528011e1426004782fe8011e0c6e004783168011e0c46004783288011e0c3a004783328011e0672004785058011e0c1a004782128011e0a16004782148011e0cbe004782268011e02fa004782cd8011e0a06004780b18011e0e56004780998011e041e004780368011e015608568022c14e4008b05870022c22cc14490033851d800ce079200338283800ce0a1200338305800ce0d4a00338509800ce0bfa0033831b800ce0c5a00338311800ce0d5600338505800ce0c1a00338212800ce0a1600338214800ce0cbe00338281800ce00be00338351800ce0e6600338286800ce06da00338328800ce0c3a00338332800ce067200338226800ce02fa003382cd800ce02c600338180800ce130a0033828a800ce0a1e00338463800ce00660045830280116012600458051801160156004580ec80116041e0045817a801160fea00458398801160e5a004581ce801160706004580228011e132e0047838f8011e1102004782f58011e040e0047827881752008b03130022c0a3c008b064b0022c06e403990033851d800ce079200338283800ce0a1200338305800ce0d4a00338509800ce0bfa0033831b800ce0c5a00338311800ce0d5600338505800ce0c1a00338212800ce0a1600338214800ce0cbe00338281800ce00be00338351800ce067200338226800ce0a1a003381b6800ce0ca20033830e800ce0cca003380be800ce020200338399800ce0b36003380b1800ce060200338022800ce041e00338055800ce01f6003382f4800ce0146003380198011e012a004782738011e0626004782a28011e08ce00f88022c0bd4008b07310022c287407390033851d800ce079200338283800ce0a1200338305800ce0d4a00338509800ce0bfa0033831b800ce0c5a00338311800ce0d56003383b8800ce061200338505800ce0c1a00338212800ce0a1600338214800ce0cbe00338281800ce00be00338351800ce067200338226800ce0a1a003381b6800ce0ca20033830e800ce0cca003380be800ce020200338399800ce05d2003382cd800ce02c600338180800ce105a00338051800ce0c020033817e800ce012a003383ec800ce0a8a003382fc800ce08ba0033803d800ce08c600338106800ce02ce00338014800ce080e00338139800ce04260033810b800ce008e0033812d800ce03fe003383bb800ce0c0600338333800ce147a00338019801160f2e0044802fc28ec00bf060b002fc282c00bf060d002fc109400bf0339002fc142c00bf0429002fc197c00bf0507002fc142400bf06a5002fc113400bf050d002fc0db400bf03c9002fc284c00bf05fd002fc18dc00bf062d002fc188c00bf0651002fc187400bf0665002fc05f400bf0101002fc1ccc00bf059b002fc140c00bf0163002fc0c0400bf0985002fc27a400bf0317002fc132400bf053b002fc02c400bf0519002fc0ae400bf05f7002fc083c00bf02f9002fc01e400bf007f002fc01f400bf04df002fc018400bf00ab002fc03ec00bf08bb002fc17ec00bf0545002fc101c00bf02c7002fc028c00bf0091002fc11bc00bf046b002fc11b400bf0413002fc03e400bf0775002fc0c4c00bf0133002fc1aac00bf08c7002fc080400bf026b002fc29bc00bf0215002fc096c00bf0a3d002fc1f4400bf0603002fc21bc00bf0667002fc00cc00bd) (ReplayFast.packedGroup 3 0x2f30020c1f34008307710020c287400830a3d0020c03a4008303130020c0a3c008302770020c192c00830a150020c13c4008301e70020c0794008302190020c0f64008306670020c0bbc008307430020c1d340083078b0020c010401db00ed007cc1f1c01f3073b007cc109c01f30025007cc10b401f306e9007cc0ab40c0100ed8281803b60a1600ed8212803b6141600ed8306803b6130a00ed8325803b603b200ed806a803b60a2600ed8288803b60eb200ed80e6803b6061600ed8409803b6064a00ed816c810b200830a3b0020c1434008306370020c18b4008306230020c28f4008305d50020c140c008301630020c0c040083050b0020c2614008309e90020c14240083032b0020c1eac0083))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5090020c182c008306a50020c284c008305fd0020c18dc0083062d0020c188c008306510020c1874008306650020c0ce4008305f90020c175400830a0b0020c1834008304250020c142c008304290020c197c0083044d0020c05f4008300450020c17dc008300330020c0d5c008306ef0020c166c008305030020c058c008309850020c14040083) (ReplayFast.packedGroup 0 0x830a3b0020c03540083050d0020c0db4008303c90020c141c0083))))
def a2 : List (Nat × Nat) := [(25,0xe006a818005e011), (32,0x12f070035417609f045018007c02f), (34,0x377071c1aa04f), (35,0x1c00d503000fc05e01e), (47,0x742381955025c0e4032013c07c03b01800bc014004), (88,0x3801aa0bb05002040e2060)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5070031c142400c7060b0031c1a9400c70a130031c17f400c706370031c18b400c706230031c194400c7061d0031c199400c702e50031c151400c704130031c00cc00c703570031c282c00c7060d0031c109400c7050b0031c10a400c7065f0031c113400c7017d0031c166c00c705030031c058c00c703010031c17a400c7082d0031c01dc00c7007b0031c180400c704070031c22ec00c708070031c1f6400c707750393400d614760035819c800d60a1a003581b6800d6079200358283800d60a1200358305800d60d4a00358509800d60bfa0035831b800d60c5a00358311800d60ca20035830e800d60cca00358172800d60a8a00358276800d60066003581ab800d6141600358306800d6084a00358285800d608520035832f800d6089a003580be800d60b3600358281800d602c600358180800d6130a00358391800d60f5a003583de800d605ea003583e6800d60f9e003581da800d60cce00358099800d6006a006383538018e0406006380578018e03aa006380208018e0bd2006380518018e14920063817c8018e00f6006383518018e0cb6006382038018e09ca006381348018e06420063815f8018e1096064a8020c28ec008300330020c0d5c0083060b0020c282c0083060d0020c1094008303390020c142c008304290020c197c008305070020c1424008306a50020c11340083050d0020c0db4008303c90020c284c008305fd0020c18dc0083062d0020c188c008306510020c1874008306650020c05f4008300450020c17dc008305030020c1df4008307550020c109c008306010020c1ba40083087b0020c0aac0a31003f851d800fe0826003f8019800fe06ae003f8286800fe06da003f81e4800fe0a0e003f8284800fe0c16003f8352800fe1426003f82fe800fe0c6e003f8316800fe0c46003f8328800fe0c3a003f8332800fe0672003f8505800fe0c1a003f8212800fe0a16003f8214800fe0cbe003f8226800fe02fa003f82cd800fe0a06003f80b1800fe008a003f82fb800fe130a003f82ea800fe0bf2003f801f8010600820063803c8018e07b2006384048018e00c6008d83d6802360f7a008d83e4802360f9a008d83bc80236076a008d84f8802360266008d80748023600ce008d80ea8023600fa008d83be802360eaa008d8213802360c02008d82cc802360dd2008d8142802360556008d815a8023605420518803ec0c0400fb05e9003ec028c00fb02fd003ec025400fb026f003ec197400fb06a3003ec0c9400fb02d3003ec137400fb084b03254018e1476006380198018e06ae006382868018e0baa006382818018e1416006383068018e084a006382858018e08520063832f8018e0672006382838018e0a12006383058018e0d4a006382268018e06da006381e48018e1426006382fe8018e0c6e006383168018e0c46006383288018e0c3a006383328018e02fa006380b18018e0b36006382fc8018e007e0063803c8018e07b2006380f38018e0a2a00638031801f60706007d8408817aa00f30301003cc1d0c00f305e9003cc028c00f30079003ec02540d450063851d8018e007e006382868018e06da006381e48018e0a0e006382848018e0c16006383528018e1426006382fe8018e0c6e006383168018e0c46006383288018e0c3a006383328018e0672006382fc8018e0baa006380198018e06ae006385058018e0c1a006382128018e0a16006382148018e0cbe006382268018e02fa006382cd8018e0a06006380b18018e0602006380228018e0bee0063803e8018e01460063803180236011a00ed81ce803b6004600ed80f98180200fb0a3b003ec143400fb060b003ec282c00fb060d003ec109400fb0339003ec142c00fb0429003ec197c00fb0507003ec142400fb06a5003ec113400fb036d003ec0f2400fb0a13003ec17f400fb0637003ec18b400fb0623003ec194400fb061d003ec199400fb017d003ec011400fb05f7003ec00cc00fb0357003ec1bbc00fb0303003ec1df400fb01f7003ec0a14084d0063851d8018e0a1a006382ea8018e06da006381e48018e0a0e006382848018e0c16006383528018e1426006382fe8018e0c6e006383168018e0c46006383288018e0c3a006383328018e0672006382fc8018e007e006380208018e1416006383068018e084a006382858018e08520063832f8018e089a006380be8018e008a006382fb8018e0066006381ab8018e0dde006382cd8018e0a06006380b18018e0602006384c28018e13d2006382f48018e01460063817c8018e012a006380468018e0cba006383518018e0c02006384378018e00fa0063826b8018e00f2006384038018e0fb2006382038018e07b20063845d8018e03ee006383ba8018e045e006383938018e061e006381428018e0436006381958018e116a006383018018e032e006383cb81d6200830a3b0020c14340083060b0020c282c0083060d0020c1094008303390020c142c008304290020c197c008305070020c1424008306a50020c11340083036d0020c0f2400830a130020c17f4008306370020c18b4008306230020c19440083061d0020c19940083017d0020c0114008305f70020c00cc008303570020c1bbc0083059b0020c140c008301630020c0c04008305150020c0bd4008307fb0020c17a4008300a30020c02540083008d0020c1a8c008306010020c01f4008300790020c201c008303d90020c22ec008301e70020c17ac008301fb0020c1e2c008301f301ce400fe1476003f8286800fe0baa003f8019800fe06ae003f81b6800fe0792003f8283800fe0a12003f8305800fe0d4a003f8509800fe0bfa003f831b800fe0c5a003f8311800fe0ca2003f830e800fe0cca003f819c800fe1416003f8306800fe084a003f8285800fe0852003f832f800fe089a003f80be800fe0b36003f828a800fe0a1e003f8057800fe0082003f81da800fe0266003f8074800fe00c6003f844f800fe05d6003f817a800fe007e00ed81c1803b603ca02088074c0bbc01d309c10074c1de41385) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x7b8059801ee0a1a007b8305801ee1416007b8306801ee084a007b819c801ee0a16007b8214801ee0cbe007b8283801ee0a12007b8352801ee089a007b81b6801ee0792007b8509801ee0bfa007b831b801ee0c5a007b8311801ee0ca2007b830e801ee0cca007b80be801ee008a007b82fb801ee0066007b81ab801ee0dde007b8281801ee02c6007b832e801ee00f6009581f280256011e00958046802560dd20095844d80256063a009581738025603de0095804c80256102e0a3c8046c28ec011b060b0046c282c011b060d0046c1094011b03390046c142c011b04290046c197c011b05070046c1424011b06a50046c1134011b050d0046c0db4011b03c90046c284c011b05fd0046c18dc011b062d0046c188c011b06510046c1874011b06650046c05f4011b00450046c17dc011b05030046c2904011b00b10046c02f4011b00a700c2401ee1476007b8285801ee0a06007b828c801ee0066007b81ab801ee0c16007b8505801ee0c1a007b8212801ee0672007b8214801ee0cbe007b8283801ee0a12007b8352801ee089a007b8286801ee06da007b81e4801ee1426007b82fe801ee0c6e007b8316801ee0c46007b8328801ee0c3a007b8332801ee02fa007b8022801ee0bee007b84f4801ee0a02007b817f801ee100e007b843d801ee046a007b83ec801ee03e2007b8520801ee0492007b805e801ee063a086c8031c28ec00c7003f0031c00d400c703390031c143400c7036d0031c0f2400c7) (ReplayFast.packedGroup 0 0x7b851d801ee0326))))
def a3 : List (Nat × Nat) := [(26,0x3801aa0a1045818007c02f), (31,0x3801aa08a03000f807402f), (32,0x4001c00d5045818006202f), (49,0x25c10007003540d606001f00e806002f), (60,0x1d08e0612e07201b80c803e01780a401c00b), (61,0x4bc2000ea07003541760a0045818006002f), (62,0x1dace847030bf04b81c80be05e02ec13406e032017807c03a01800bc01c00b), (70,0x5c02000f007003541760a0037018006002d)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa410020c018c008301830020c010400f7007f03514018e09fe0063807f8018e0b1a0a068020c28ec0083031b0020c140c0083050b0020c282c0083060d0020c2904008304250020c0ce4008304290020c197c0083050d0020c0db4008303c90020c141c008305090020c182c008306a50020c284c008305fd0020c18dc0083062d0020c188c008306510020c1874008306650020c11340083017d0020c0b940083003f0020c01dc0083005f0020c064c0083032b0020c0c240083059b0020c058c008303010020c144c008305110020c2274008309d50020c0c74008301650020c10b4008308f70020c0b5410d1003f851d800fe0a1a003f8305800fe1416003f8306800fe084a003f819c800fe0a16003f8214800fe0cbe003f8283800fe0a12003f8352800fe089a003f81b6800fe0792003f8509800fe0bfa003f831b800fe0c5a003f8311800fe0ca2003f830e800fe0cca003f80be800fe008a003f82fb800fe0066003f81ab800fe0dde003f8281800fe02c6003f8209800fe007e00418172801060a8a0041801a801060082006383928018e0656006383d38018e0f52006383d58018e00ee00638031801ee0166007b80c9801ee00f60095852080256012a00b180fc802c6061e00b180c1802c6113a00b1818e802c600fe00b18351802c602d200b18300802c6046a0248803fc28ec00ff0319003fc140c00ff050b003fc282c00ff060d003fc290400ff050d003fc0db400ff03c9003fc141c00ff0509003fc182c00ff06a5003fc284c00ff05fd003fc18dc00ff062d003fc188c00ff0651003fc187400ff0665003fc0ce400ff0425003fc10a400ff065f003fc113400ff017d003fc166c00ff0163003fc011400ff05f7003fc01fc016308c30058c054c016301030058c266414490095851d802560a0600958285802561416009583068025614820095819c802560a1a009581b680256079200958283802560a1200958305802560d4a00958509802560bfa0095831b802560c5a00958311802560ca20095830e802560cca00958172802560a8a00958209802560066009581ab80256084a00958214802560cbe009582268025602fa009582cd8025602c6009584c28025613d2009581738025603e20095827d8025603de0095827c8025607ca0095851e8025604de0095840b80256064a00958047802560cba009583518025605a6009581688025600fe00958325802560dc60095847e802560d760a288047c023c012b0169004c401ee1476007b801f801ee0082007b803b801ee00c6007b80ec801ee0f52007b83d3801ee0656007b8209801ee0066007b8281801ee1416007b8306801ee084a007b8285801ee0852007b832f801ee0672007b8283801ee0a12007b8305801ee0d4a007b8226801ee0a1a007b81b6801ee0792007b8509801ee0bfa007b831b801ee0c5a007b8311801ee0ca2007b830e801ee0cca007b80be801ee02c6007b8022801ee0bee007b84c2801ee0f42007b83ad801ee0dee007b83ce801ee0856007b8325801ee09f6007b827c801ee04de007b8192801ee0a6a007b80e8801ee0a2e007b80cd8196a00ef0a3b003bc00cc00ef0357003bc182c00ef0a0b003bc183400ef0425003bc0ce400ef050b003bc10a400ef065f003bc141c00ef0509003bc1a9400ef044d003bc143400ef036d003bc0f2400ef0a13003bc17f400ef0637003bc18b400ef0623003bc194400ef061d003bc199400ef017d003bc011400ef05f7003bc1df400ef0755003bc109c00ef0601003bc07c40ded0063851d8018e0082006383d58018e0f52006381958018e007e0063801a8018e0672006382868018e06da006381e48018e0a0e006382848018e0c16006383528018e1426006382fe8018e0c6e006383168018e0c46006383288018e0c3a006383328018e05ca006382a28018e0826006385058018e0c1a006382128018e0a16006382148018e0cbe006382268018e02fa006380228018e0bee006380198018e06ae006383778018e0b36006382818018e02c6006381808018e130a006384f48018e0a02006382f48018e0146006385248018e05f20063803b8018e05fa006383518018e0cb6006381ec8018e0636006384168018e09c6006382728018e0c020063843d8018e03e2006380fd8018e0492006380fc8018e11a6006381598018e061e0063813a8018e1276006381168018e0ec2006384368018e053a006383258018e03c200638190814f200830a3b0020c00fc008300350020c0b94008304130020c140c00830a0b0020c1834008304250020c142c008304290020c197c008303390020c141c008305090020c182c008306a50020c11340083050d0020c0db4008303c90020c284c008305fd0020c18dc0083062d0020c188c008306510020c1874008306650020c05f4008301630020c010400c7007b0031c292400c700630351401ee1476007b8020801ee0672007b8286801ee06da007b81e4801ee0a0e007b8284801ee0c16007b8352801ee1426007b82fe801ee0c6e007b8316801ee0c46007b8328801ee0c3a007b8332801ee05ca007b82a2801ee0066007b81ab801ee1416007b8306801ee084a007b8285801ee0852007b832f801ee089a007b80be801ee0b36007b8281801ee02c6007b8022801ee0bee007b84c2801ee13d2007b80c9801ee00f60095828b802560cb6009580718025600fe0095804a802c6148200b18058803a6017a00e98461803a6116a00e98215803a6063200e98460803d2012b0a3b004ac1434012b0507004ac1424012b06a5004ac284c012b05fd004ac18dc012b062d004ac188c012b02e5004ac08f4012b06ef004ac13b4012b04ff004ac178c012b0a5d004ac28f4012b0517004ac0714012b050b004ac140c012b031f004ac1664012b0803004ac1ba4012b0285004ac2374012b031d004ac0aa4012b0527004ac22fc012b0319004ac1b8c012b02e3004ac1a04012b0679004ac0c84012b04b3004ac28cc012b0121004ac23fc012b064b004ac1d7c05bd) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x637003bc18b400ef0623003bc194400ef061d003bc199400ef0339003bc010400ef05f9003bc175400ef07ad003bc1eac00ef032b003bc00fc00ef0a0b003bc183400ef0425003bc142c00ef0429003bc197c00ef044d003bc05f400ef0045003bc17dc00ef0033003bc0d5c00ef06ef003bc166c00ef0503003bc058c00ef0985003bc27a400ef075b003bc0a1400ef079d003bc192c00ef01f7003bc1b8c00ef01b3003bc079c00ef03d9003bc01e400ef01d9003bc291400ef01d1003bc073400ef04ad05194010614760041819580106007e004182818010614160041830680106084a004182858010608520041832f80106067200418283801060a1200418305801060d4a00418226801060a1a004181b680106079200418509801060bfa0041831b801060c5a00418311801060ca20041830e801060cca004180be8010602c6004184c28010613d2004181728010600ee0041802f8010603b200418020801ee0eb6007b83ce801ee0c96007b8371801ee148a007b80d9801ee03a2007b8519801ee095a01cc8020c28ec008305030020c282c0083060d0020c1094008303390020c142c008304290020c197c0083050d0020c0db4008303c90020c141c008305090020c182c008306a50020c284c008305fd0020c18dc0083062d0020c188c008306510020c1874008306650020c11340083017d0020c0b940083003f0020c01dc0083005f0020c064c008305450020c0cac008307250020c058c0083) (ReplayFast.packedGroup 1 0xef0a3b003bc143400ef036d003bc0f2400ef0507003bc142400ef060b003bc1a9400ef0a13003bc17f400ef))))
def a4 : List (Nat × Nat) := [(31,0x1c00d503000f807402f), (32,0x4041c00d5045818007c02f), (49,0x6ee06a81c40a204f), (59,0x4041e20e006a818007c02f), (71,0x12c05601c40d603c01800bc05a00c)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5190020c196c008301550020c060c0083018b0020c00fc008307ef0020c1f340083088b0020c15540ba9003f851d800fe0a1a003f8305800fe1416003f8306800fe084a003f819c800fe0a16003f8214800fe0cbe003f8283800fe0a12003f8352800fe089a003f81b6800fe0792003f8509800fe0bfa003f831b800fe0c5a003f8311800fe0ca2003f830e800fe0cca003f80be800fe008a003f82fb800fe0066003f81fa800fe0a06003f82f3800fe061a003f84d7800fe07b2003f84db800fe07ca003f83f2800fe0fc6003f81ab800fe0b5e05b0801ac28ec006b030d001ac142c006b0503001ac1594006b050d001ac179c006b07eb001ac25cc006b0251001ac094c006b064b001ac1d6c006b028f001ac1b94006b0943001ac14c4006b0521028c400ce0066003583bf8011a00670a3b0019c00cc006b0357001ac182c006b0a0b001ac1834006b0425001ac0ce4006b050b001ac10a4006b065f001ac141c006b0509001ac1a94006b044d001ac1434006b036d001ac0f24006b0a13001ac17f4006b0637001ac18b4006b0623001ac1944006b061d001ac1994006b017d001ac0114006b05f7001ac140c006b0041001ac01ec006b031f001ac1664006b0803001ac1ba4006b0285001ac0ad4006b0035001fc1d54007f0743001fc1804007f03d9001fc0aac007f02a1028c400d614760035801f800d6141600358306800d613d200358048800d60dc60035839c800d6079200358305800d6084a0035819c800d60a1600358214800d60cbe00358283800d60a1200358352800d6089a00358286800d606da00358509800d60bfa0035831b800d60c5a00358311800d60ca20035830e800d60cca003580be800d6008a003582fb800d6006600358020800d600f600358374800d6063a003581ab800d60dde00358281800d600be00358057800d601660035802b800d60a3200358155800d607ca00358045800d6013200358173800d611360035817a800d60f9a0035801a8024e076a009382fc8024e0266009380298289a00af0a3b002bc140c00af0a0b002bc183400af0425002bc0ce400af050b002bc10a400af065f002bc143400af036d002bc0f2400af0507002bc142400af060b002bc1a9400af0a13002bc17f400af0637002bc18b400af0623002bc194400af061d002bc199400af044d002bc05f400af003f002bc017c00af01c5002bc032c00af00d5002bc27a400af0091002bc1b8c00af0739002bc010400af007b002bc0c7c00af0033002bc0d5c00af0803002bc011400af05f7002bc166400af0285002bc0ad400af06e9002bc0c7400af0309002bc1bbc00af0501002bc145c00af02a1002bc0a7c00af065d002bc0ac400af03d9002bc10ac00af0093002bc06d400af0829002bc1d1400af073d002bc06f400af00bf002bc28f400af005703ac402461476009180208024600f60091818f802460066009181ab802461006009183058024614160091830680246084a0091819c802460a1600918214802460cbe00918283802460a120091835280246089a009182868024606da009181e4802461426009182fe802460c6e00918316802460c4600918328802460c3a009183328024602fa00918022802460bee00918281802460b320091814280246056a0091837480246063a0091801f802460dde009180b1802460a2a0091828980246055a009181548024607ca0091828c802460eaa00918045802460b3a009183a8802460542009180598024607b2009182f28024601360091804c8024600e600918173802460c060091844d802460fc2009183918098200f70a3b003dc010400f7003f003dc140c00f70a0b003dc183400f70425003dc142c00f70429003dc197c00f70339003dc141c00f70509003dc182c00f706a5003dc113400f7050d003dc0db400f703c9003dc284c00f705fd003dc18dc00f7062d003dc188c00f70651003dc187400f70665003dc05f400f70163003dc261400f70513003dc143c00f70a41003dc1df400f70063003dc017c00f70193003dc01ec012307c70048c1cd40123064b0048c10b4012307c30048c01dc0123042b0048c061c012303190048c0b14012302cb0048c2304012302bb032d401ee1476007b8281801ee1416007b8306801ee084a007b819c801ee0a16007b8214801ee0cbe007b8286801ee06da007b81e4801ee0a0e007b8284801ee0c16007b8352801ee1426007b82fe801ee0c6e007b8316801ee0c46007b8328801ee0c3a007b8332801ee089a007b80be801ee007e007b8520801ee0efa007b802f801ee0326007b8031801ee0082007b80b1801ee00fe007b80c1801ee00ee007a802fc166c00bf0163002fc0c0400bf005f0048c02440145007f83be801fe0b36007f80b1801fe0602007f80c2801fe0b6e007f80c9801fe0122005e803bc28ec00ef0327003bc182c00ef0a0b003bc183400ef0425003bc0ce400ef050b003bc10a400ef065f003bc141c00ef0509003bc1a9400ef044d003bc143400ef036d003bc0f2400ef0a13003bc17f400ef0637003bc18b400ef0623003bc194400ef061d003bc199400ef017d003bc011400ef05f7003bc144c00ef0511003bc0c7400ef00c7003bc1f2405ad0041851d80106007e004182868010606da004181e4801060a0e00418284801060c1600418352801061426004182fe801060c6e00418316801060c4600418328801060c3a0041833280106067200418505801060c1a00418212801060a1600418214801060cbe004182268010602fa004182cd801060a06004180b1801060602004184c2801060a260041828880106065600418020801de0bf200778048801de00ee007f8520801fe0efa007f8031801fe0146007f82db801fe0326007f80ec801fe063a007f80c1801fe00f6007f8193801fe0ec2007f8434801fe0c96007f8192801fe119a007f8522801fe13d6007f8256828ca00f70503003dc142c00f70a41003dc27a400f704ff003dc1b8c00f7070d003dc059400f70a07003dc054c0d45) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x3581f2800d60aca003582f3800d6130a00358355800d6006a003f8520800fe12b6003f8031800fe0082003f828b800fe0cba003f80b4800fe14d6003f80c5800fe007e004783f78011e0f9a004784728011e0d32004781478192a00830a3b0020c182c00830a0b0020c1834008304250020c0ce40083050b0020c10a40083065f0020c141c008305090020c1a940083044d0020c14340083036d0020c0f2400830a130020c17f4008306370020c18b4008306230020c19440083061d0020c19940083017d0020c140c008309850020c0114008305f70020c00cc008303f50020c00d400830a410020c018c0083095b0020c179c0083030d0020c26bc008303d90020c1f9c008307e30020c15940083) (ReplayFast.packedGroup 2 0x35851d800d60a1600358286800d60066003581fa800d60c1600358505800d60c1a00358212800d6067200358214800d60cbe00358283800d60a1200358352800d6089a003581b6800d6079200358509800d60bfa0035831b800d60c5a00358311800d60ca20035830e800d60cca003580be800d6008a003582fb800d60a0600358186800d6136e))))
def a5 : List (Nat × Nat) := [(25,0x7003540c002f), (26,0xe006a818007e01e), (47,0x3a11c0caa812e072019009e03e01d80c005e004), (59,0x4001fa0e006a81c40da060), (63,0x1d08e06554078039010007103601900a004f01f00ec05e004)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2510002c0be4000b008b0002c0064000b00130002c281c000b05450002c17e4000b00dd0002c0014011b02e10046c19ec011b05550046c13f4011b02eb0046c1464011b02210046c18ec011b003b0046c1aac011b07cd010c4022e1476008b80198022e0c16008b85058022e0c1a008b82128022e0672008b82858022e0852008b832f8022e0a0e008b82848022e0d4a008b82268022e0a1a008b81b68022e0792008b85098022e0bfa008b831b8022e0c5a008b83118022e0ca2008b830e8022e0cca008b80be8022e008a008b82fb8022e073a008b80118022e110e05d4803dc28ec00f70033003dc0fd400f7060b003dc282c00f7060d003dc109400f70339003dc142c00f70429003dc197c00f70507003dc142400f706a5003dc113400f7050d003dc0db400f703c9003dc284c00f705fd003dc18dc00f7062d003dc188c00f70651003dc187400f70665003dc05f400f70045003dc17dc00f707b9003dc1dcc00f70711003dc1efc00f70605003dc04cc00f709e7003dc22bc07390057851d8015e05d20057801f8015e0a16005783058015e1416005783068015e084a0057819c8015e08520057832f8015e0a0e005782848015e0d4a005782268015e0a1a005781b68015e0792005785098015e0bfa0057831b8015e0c5a005783118015e0ca20057830e8015e0cca005780be8015e008a005782fb8015e0a06005780198015e07ea005782b28015e0bce0057835e8015e04aa005783de8015e0ee6005783888015e0f7e005780fd8015e0c0a005780998015e09e6005784f38015e0baa0057844080e72008f0a3b0023c0ba4008f01910023c0634008f003f0023c142c008f060b0023c282c008f060d0023c1094008f03390023c10a4008f065f0023c141c008f05090023c1a94008f044d0023c1434008f036d0023c0f24008f0a130023c17f4008f06370023c18b4008f06230023c1944008f061d0023c1994008f017d0023c0114008f05f70023c140c008f00330023c0fd4008f05650023c011c00af0817002bc015c00f702fd003dc1af400f70773003dc1c4400f707bf003dc181400f7013304f34015e14760057817d8015e05fe005782f28015e0c16005785058015e0c1a005782128015e0672005782858015e08520057832f8015e0a0e005782848015e0d4a005782268015e0a1a005781b68015e0792005785098015e0bfa0057831b8015e0c5a005783118015e0ca20057830e8015e0cca005780be8015e008a005782fb8015e0a2a005782898015e01320057804e8015e063a005780398015e0c060057802b801ee04c2007b8391801ee0e4a007b8053801ee0dd20426802bc28ec00af031d002bc182c00af0a0b002bc183400af0425002bc0ce400af050b002bc10a400af065f002bc141c00af0509002bc1a9400af044d002bc143400af036d002bc0f2400af0a13002bc17f400af0637002bc18b400af0623002bc194400af061d002bc199400af017d002bc011400af05f7002bc140c00af07a9002bc1f2400af06e9002bc029c14810047851d8011e05fe0047801f8011e0a16004783058011e1416004783068011e084a0047819c8011e08520047832f8011e0a0e004782848011e0d4a004782268011e0a1a004781b68011e0792004785098011e0bfa0047831b8011e0c5a004783118011e0ca20047830e8011e0cca004780be8011e008a004782fb8011e0a06004780198011e07ea004782b28011e0bce004781ce8011e115e004783dc8011e0616004783ef8011e04a6004783018011e05fa004780398027200830a3b0020c00cc008303f50020c182c00830a0b0020c1834008304250020c0ce40083050b0020c10a40083065f0020c141c008305090020c1a940083044d0020c14340083036d0020c0f2400830a130020c17f4008306370020c18b4008306230020c19440083061d0020c19940083017d0020c0114008305f70020c13fc008305030020c0d5c008305af0020c07a4008307310020c1cac0083039d0020c228c008307110020c221c00830a070020c26dc008305f90020c002c008303e50020c003c0059003f851d800fe0066003f81fa800fe1416003f8306800fe084a003f819c800fe0a16003f8214800fe0cbe003f8283800fe0a12003f8305800fe0d4a003f8226800fe0a1a003f81b6800fe0792003f8509800fe0bfa003f831b800fe0c5a003f8311800fe0ca2003f830e800fe0cca003f80be800fe0a2a003f8288800fe0f96003f83ed800fe0606003f83f7800fe0fe6003f83f8800fe06ae003f81ec800fe07ca003f8080800fe0b5e003f808c800fe007e004180c580106107e0041801680106073a0041817380842007f0a3b001fc1eac007f060b001fc282c007f060d001fc1094007f0339001fc142c007f0429001fc197c007f0507001fc1424007f06a5001fc1134007f050d001fc0db4007f03c9001fc284c007f05fd001fc18dc007f062d001fc188c007f0651001fc1874007f0665001fc05f4007f0045001fc17dc007f07cb001fc00cc007f03f5001fc1fc4007f03e5001fc140c007f07eb001fc2904007f00a7001fc256c007f07ef001fc0d5c007f0101001fc1fcc007f03d9001fc0c0c007f071d001fc144c007f050f001fc061c007f0a65001fc0c64007f02c50215400d6147600358305800d6141600358306800d6084a0035819c800d60a1600358214800d60cbe00358283800d60a1200358352800d6089a00358286800d606da003581e4800d61426003582fe800d60c6e00358316800d60c4600358328800d60c3a00358332800d602fa00358022800d60bee00358019800d607ea003582f3800d60a0600358186800d60fc6003583f2800d6136e003584d7800d607ca003581ec800d6006a003f82e8800fe0fd2003f8209800fe007e004183d5801060f96004183f7801060fd6004181ab801061482004180808010603d2004184ad801060316008c801fc28ec007f030d001fc142c007f0503001fc1594007f050d001fc179c007f099d001fc22240ba9) (ReplayFast.packedGroup 4 0x23c28ec008f018b0023c0634008f00330023c0fd4008f060b0023c282c008f060d0023c1094008f03390023c142c008f04290023c197c008f05070023c1424008f06a50023c1134008f050d0023c0db4008f03c90023c284c008f05fd0023c18dc008f062d0023c188c008f06510023c1874008f06650023c05f4008f00450023c17dc008f05030023c0104008f00190023c1744008f007b0023c0014008f09b703004006614760019817480066007e00198285800660c1600198505800660c1a0019821280066067200198214800660cbe00198283800660a120019835280066089a001982868006606da001981e4800661426001982fe800660c6e00198316800660c4600198328800660c3a001983328006602fa00198022800660bee00198281800660066001981fa800660aca001982f3800660d5600198388800660f9a001984458006604a60019834c800660baa0019813b8006609f601f88002c28ec000b018d0002c00fc000b050b0002c182c000b0a0b0002c1834000b04250002c0ce4000b04290002c197c000b05070002c1424000b06a50002c1134000b050d0002c0db4000b03c90002c284c000b05fd0002c18dc000b062d0002c188c000b06510002c1874000b06650002c05f4000b00450002c17dc000b05030002c00cc000b03f50002c1594000b05e70002c13fc000b00470002c0b9c000b00570002c01ec000b))
def a6 : List (Nat × Nat) := [(2,0x171070035412206001800b405200e), (12,0xe006a82440c001e), (26,0x7003540c003f), (31,0x700354162060), (32,0x8803801aa0900300140060029), (35,0x5c41c00d50300140060029), (61,0x4781c00d505f82440c000e), (69,0x1c00d504882300c001c)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb84528002e00a6000b84de8002e147a000b80058003e102a000f83008003e017e000f81198003e0372065c8005c28ec001705070005c14240017060b0005c1a9400170a130005c17f4001700330005c0fd400170a0b0005c1834001704250005c0ce40017050b0005c10a40017065f0005c11340017050d0005c0db4001703c90005c18dc0017062d0005c188c001706510005c1874001706650005c05f4001700450005c17dc001705e70005c0004001705030005c1594001708270005c1dcc001706050005c0064001700350005c04cc0017003f0005c0954001707bd0005c1d94001700570005c0754001700090005c17e4001700530005c0324001709850005c192c001702fd0005c27a4001705110005c0bfc001707510005c0904001705290005c2824017d0009851d800260a060009828580026130a00098325800260a1a000982f38002604760009827d800260cba0009844d800260372000984f58290200030a3b0000c00fc0003050b0000c182c00030a0b0000c1834000304250000c0ce4000304290000c197c000305070000c1424000306a50000c11340003050d0000c0db4000303c90000c284c000305fd0000c18dc0003062d0000c188c000306510000c1874000306650000c05f4000300450000c17dc000305030000c00cc000303f50000c1594000305e70000c1454000305110000c0d5c000301010000c16bc000300010004c1ee4001307bd0004c015c0013006d0004c00240017000b0007c0954001f02310007c13f4001f03e50007c26f4001f083d051e4002e1476000b82838002e0a12000b83058002e0d4a000b85098002e0bfa000b80198002e07ea000b80008002e0fda000b831d8002e1416000b83068002e084a000b819c8002e0a16000b82148002e0cbe000b82268002e0a1a000b81b68002e0792000b831b8002e0c5a000b83118002e0ca2000b830e8002e0cca000b80be8002e008a000b82fb8002e0e22000b80048002e05ca000b82a28002e0076000b802b8002e0176000b82818002e130a000b83b28002e0c96000b83d38002e0e3e000b801a8002e0a26000b82878002e05f2000b84e88002e0856000b807a8002e0592000b828e8002e064202c08004c28ec001300010004c015c001300710004c01b4001303570004c00cc001303f50004c282c0013060d0004c1094001303390004c142c001304290004c197c001305070004c14240013060b0004c1a940013044d0004c14340013036d0004c0f2400130a130004c17f4001306370004c18b4001306230004c19440013061d0004c19940013017d0004c0114001305f70004c1c440013072b0004c1dcc001306050004c1efc001307bd0004c1ee40013071f0004c16bc001301010004c27a4001305150004c13fc001305110004c17e40013088d0004c014c001309bd0004c28f40013000d0004c20f4001308150004c0174001309150004c00bc001306010004c109c001302e30004c2244001305eb0004c049c001300090503400061476000183058000614160001830680006084a0001819c800060a1600018214800060cbe00018283800060a120001835280006089a000182868000606da000181e4800061426000182fe800060c6e00018316800060c4600018328800060c3a000183328000602fa000181ab8000602020001801f80006008a000182fb800060a06000180198000607ea000182b2800060bce000184f48000609fe000184db80006135e000181288000604a6000181f2800060bca000181ec8000605f20001817e800060e82000180208000600da0001804480006013e0001803d800060c76000183a580006008e00018355800060002000b82768002e1112000b82bf8002e0bf2000b81208002e0cb6000b80078002e0a62000b84f18002e0132000b836b8002e140e000b80058021e02b600848000c28ec000307410000c14540003050d0000c13fc0003050f0000c141c000305d50000c17ec00030a5b0000c13f4000300010043c021c012300730048c180c0123008d0048c08640123091f0048c0bb40123081b0102402360a2a008d8289802360e46008d83e480982008f0a3b0023c0ce4008f050d0023c0db4008f03c90023c141c008f05090023c182c008f06a50023c284c008f05fd0023c18dc008f062d0023c188c008f06510023c1874008f06650023c282c008f060d0023c1094008f050b0023c10a4008f065f0023c1134008f017d0023c16bc008f072b0023401ee1476007b8286801ee0bce007b8285801ee0a06007b82b2801ee04a2007b8110801ee043e007b828c801ee0aaa05d48023c28ec008f060b0023c282c008f060d0023c1094008f03390023c142c008f04290023c197c008f05070023c1424008f06a50023c1134008f050d0023c0db4008f03c90023c284c008f05fd0023c18dc008f062d0023c188c008f06510023c1874008f06650023c05f4008f01330023c00fc008f00350023c00cc008f03f50023c0114008f05f70023c259c008f09dd0023c104c008f088902fd400161476000583058001614160005830680016084a0005819c800160a1600058214800160cbe00058283800160a120005835280016089a000582868001606da000581e4800161426000582fe800160c6e00058316800160c4600058328800160c3a000583328001602fa00058022800160bee000580198001607ea000582f3800160a06000580c68001600ae000584db80016135e000581f28001607b2000583a080016008e000580788001602020005800280d5a00af0a3b002bc00d400af0033002bc0fd400af060b002bc282c00af060d002bc109400af0339002bc142c00af0429002bc197c00af0507002bc142400af06a5002bc113400af050d002bc0db400af03c9002bc284c00af05fd002bc18dc00af062d002bc188c00af0651002bc187400af0665002bc05f400af0045002bc17dc00af07ed002bc1dcc00af0711002bc18ec00af0605002bc174400af0133002bc259c00af007b002bc1cac06ad) (ReplayFast.packedGroup 4 0x2f851d800be0a16002f8286800be0066002f81fa800be0c16002f8505800be0c1a002f8212800be0672002f8214800be0cbe002f8283800be0a12002f8352800be089a002f81b6800be0792002f8509800be0bfa002f831b800be0c5a002f8311800be0ca2002f830e800be0cca002f80be800be008a002f82fb800be0a06002f84db800be07ca002f82f3800be135e002f81ec800be0e82002f8002800be13d2002f818f800be12b6002f8031800be02aa002f845e800be0306002f8360800be0e6a002f803b810b2001f05070007c1424001f06a50007c284c001f05fd0007c18ec001f02f30007c142c001f04ff0007c140c001f03290007c069c001f02910007c269c001f027d0007c2664001f030f0007c0a14001f0a070007c21641481000b851d8002e0c16000b85058002e0c1a000b82128002e0672000b82858002e0852000b832f8002e0a0e000b82848002e0d4a000b82268002e0a1a000b81b68002e0792000b85098002e0bfa000b831b8002e0c5a000b83118002e0ca2000b830e8002e0cca000b80be8002e0002000b800c8002e0266000b801f8002e006a000b80228002e0bee000b82818002e0066000b81fa8002e0aca000b82f38002e130a000b828a8002e0a22000b84138002e04aa000b83dc8002e0f7a000b83b98002e0eca000b802b8002e05fa000b83028002e0c96000b80648002e03aa000b80048002e0bf2))
def a7 : List (Nat × Nat) := [(0,0x700354120060), (2,0xb883801aa060), (4,0x3a11c0c2fc0fe06a833c15e0ab050024411606402f013c07c03b), (5,0x70035414c060), (7,0x3819bb82e00ee070035419e0ca06302d812208e03f819c0bc03e01d80e0060026011007c01c00b), (23,0x3801aa0be03f01c40ce060), (43,0x11e070035417e060), (61,0x35419e0be05b82c015e02e), (70,0xd505a8290142034)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8781968021e065e008782d28021e0a0e0087823f8021e0912008784d58021e01be008782468021e006a008784df8021e0efa008780ba8021e0b12008780c98060a00ef0a3b003bc0cb400ef032f003bc282c00ef050d003bc142c00ef04ff003bc142400ef0507003bc140c00ef0441003bc10dc00ef064b003bc0dd400ef05ff003bc261400ef0663003bc113c00ef0701003bc1abc00ef00df0503401c60efe007183c080f0200a70a3b0029c000400a700050029c09fc00a7000b0029c0a2c00a705750029c0a3400a70a030029c0c4c00a7050d0029c266c00a705d50029c142c00a705030029c146400a7031b0029c143c00a705110029c0a5400a706fb0029c0bd400a707cb0029c1db400a7076f0029c006400a7002f0029c014c00e3077f0038c1e0407810053851d8014e000a005382858014e0a060053828c8014e0636005380178014e1336005381968014e05f2005382868014e09fe005382808014e0a12005382838014e008e005382638014e090a0053823e8014e0902005381cf8014e06b2005383218014e0c8a005382258014e0bfa005382268014e0c6e005383168014e0c46005383288014e0c3a0053802b8014e086e005380298191a00af049f002bc199414850053851d8014e098e0053823e8014e09fe005382808014e0902005383228014e0bfa0053831b8014e0c5a005383118014e0ca20053830e8014e140e005382278014e076e0053800e8014e0e66005382428014e0a1a005382858014e0a06005382518014e009a005383328014e113e005382fd8014e00da005380578014e0b66005382f48014e002a005380ba8014e07ce005385208014e055602b68023c28ec008f00050023c142c008f05030023c1464008f031b0023c00bc008f02f90023c1434008f05090023c141c008f003b0023c17f4008f06370023c18b4008f06230023c28f4008f00410023c00d4008f06ab0023c2284008f04570023c1154008f05710023c0ccc008f07330023c00c4008f006d0023c227c008f0a0f0023c01340b4d004182858010608f2004181d5801060696004184f98010606f60041839980106003a004182278010601520041805780106113e0041850780106009a0a32801dc28ec0077050b001dc140c00770519001dc0c6c00770509001dc141c00770a13001dc27fc0077044f001dc00ec008306a30020c197c008304a10020c12740c8d003b8196800ee065e003b8286800ee0a12003b8283800ee0a86003b806f8268a006b0a3b001ac266c006b032d001ac0cbc006b050d001ac13fc006b0501001ac141c006b0503001ac1944006b061d001ac00ec006b00350020c1b24008305430020c037c008304a30020c266414e1003b84cd800ee065a003b8197800ee0a1a003b827f800ee0a02003b8283800ee0a06003b8250800ee093a003b8252800ee1332003b8332800ee14e2003b8070817ea006b0a3b001ac1434006b099b001ac1754006b02e5001ac0cb4006b032f001ac1694006b050b001ac141c006b0503001ac197c006b06a3001ac113c006b0a2f001ac1994006b0691001ac290c006b00e1001ac26641449002f851d800be0a1a002f84cd800be0baa002f8172800be065a002f8197800be14a2002f8224800be0c7e002f8188800be0e12002f831a800be07f6002f81fb800be066e002f81e3800be06d6002f8311800be0d92002f8348800be01c20692800cc0c040aa9000b80008002e0a1e000b82888002e0f4e000b83de80a52000b04ff0002c141c000b05f70002c0cbc000b04f70002c148c0a090001851d80006141600018289800060a1a00018285800060a1200018287800060a0e00018281800060c1600018306800060852000182128000607920001819c8000606da0001835280006130a0001832f80006089a00018509800060bfa0001831b800060c5a00018311800060ca20001830e800060cca000180be80006008a000182fb800060066000181fa800060aca0001801a80006007e000180008001600320005809980016001600058002800be0d7a002f838f800be0f4e002f83f6800be0eca002f802b800be0c76002f8325800be03aa002f8007800be0cb6002f80d3800be0b0a002f8160800be0396002f841d800be0f6602c88007c140c001f050b0007c2614001f064b0007c145c001f051d0007c03d4001f083b04e7400161476000580058001605f2000583058001614160005830680016084a0005819c800160a1600058214800160cbe00058283800160a120005835280016089a000582868001606da000581e4800161426000582fe800160c6e00058316800160c4600058328800160c3a000583328001602fa0005800080016003200058099800160ba20005817980016007e0005801a80016008a000582fb800160a06000580198001607ea000582b2800160bce000584c28001605fa0005812680016136e000584d78001600f6000581f28001607b20005831d800160e96000583a080016000a000f82768003e0aaa000f811b8003e09f6000f81138003e0cba000f83028003e0116000f82908003e0ea2000f83ff8003e1456000f80258003e103a000f80648003e0656000f805f8003e064a000f80dc8003e05be064a8002c28ec000b050b0002c1434000b00330002c0fd4000b060b0002c282c000b060d0002c1094000b03390002c10a4000b065f0002c141c000b05090002c1a94000b044d0002c0db4000b03c90002c284c000b05fd0002c18dc000b062d0002c188c000b06510002c1874000b06650002c05f4000b00450002c17dc000b05030002c002c000b024d0002c26dc000b03e50002c179c000b09af0002c0f64000b07410002c00fc000b007b0002c18ec000b074b0002c0bf4000b02f90002c0004000b00190002c04cc000b05d10002c0014001f00350007c1594001f09850007c1754001f05f90007c2224001f057f0007c13dc001f06050007c0904001f065b0007c14a4001f05330007c003c005f064b0017c00bc00770427001dc1d6c0dc1) (ReplayFast.packedGroup 3 0x50b0049c140c012705190049c0c6c012700050049c266c012700770049c00bc012700710049c1b6c0127032d0049c0be40127050d0049c13fc012705010049c141c0127003b0049c17f4012706370049c18b4012706230049c28f4012700870049c0244012704cd0049c1614012705430049c136c012706ab0049c00d4012709990049c29c4012701cb0049c1ffc0127004d0049c15c4012701d5044f40246141600918281802460bfe00918357802460dfa009183be8024602ea0091804580246093e009184e980246095e0091852a8024603b201ca8045c142c011704ff0045c1404011705070045c140c011708790045c29c401170a070045c12840117044f0045c197c0d450087818d8021e005e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x9380028024e13360093803b8024e005e009380388024e05f20093827f8024e0a02009380498025608fa0095824080256099e0095826880256076e009581cf80256086200958322802560ffe009583be8025602ea009582fe8025603120095831b80256031a009580c9802560c5a00958526802560bd2009583118025614ae0a548049c28ec0127) (ReplayFast.packedGroup 0 0x24e1476009382858024e0a060093828c8024e0636))))
def a8 : List (Nat × Nat) := [(0,0x3801aa060), (2,0x35419c0a7), (5,0x6a834017e060), (7,0x7030bf04001fc0e706a82e014e06402f013c07c037), (12,0x3ac19e0be05802bc11c08b), (23,0x38e0d506782b80d402e), (26,0x2e8071c1aa0cf0350190044004), (29,0xce61c70730354138064), (32,0x6a82b813c098048017807c02f013008c04001d), (35,0x1c7073035415c0a704f0270130090032017807c020), (41,0x71c2000e606f835414e060), (43,0xafc1c706782480ae004), (56,0xfe06a827807e02f), (59,0x38e0fe06a82180fc06a), (67,0x2e8071c1e00eb06a833c15c08003f819009203e), (69,0x6a81a80cc06402b013809001d), (72,0x5d007f03c01aa08003f81a80cc06402f013809004701f00bc04c01d), (73,0x71c1fc0f0073035415c0a704f027010005e)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xe3820e8038e0e8e00e383a88038e002a00e3800f8038e0f1e08468070c037401c303a50070c0f7401c3040f0070c0fb401c303bd0070c0e2401c3035f0070c106401c307470070c1e3c01c307510070c005401c3001f04234037601aa00dd81a3803760f160344806ac1cac01ab073101c64031e147600c780b98031e000200c783828031e060200c7837f8031e0a1a00c782818031e0a1600c782f38031e135e00c784db8031e14a200c782248031e0c7e00c783198031e0c5200c7806380356017200d582b880356003e00d582d780356075600d581b381ad2018f0a3b0063c1434018f00010063c1c14018f05030063c142c018f05e70063c26bc018f03010063c26dc018f03470063c1c3c018f00830063c0d3c018f03530063c0d34018f01390063c1ec4018f08130063c1d04109100b98394802e6016200b980c5802e6017200c784208031e06ee00c7841980dfa017303d3005cc20f4072100b180c1802c6030a00b180af802c607a600b180b680f7a008f035b0023c0e14008f03b90023c0f6c008f09b90023c10ec008f040b0023c007c008f072b0023c00dc008f08410023c1ec4008f00b904e84002e1476000b82858002e0a06000b828c8002e000a000b80008002e0a1a000b84cd8002e0baa000b80058011e012600478023802c6060200b182f3802c6015200b182af802c60f4e00b183d581552015303010054c1ef4015307cb02aa4024e00020093814081c4a008f0a3b0023c0be4008f00050023c266c008f02250023c0004008f00530023c002c008f050b0023c140c008f05190023c0c6c008f050d0023c1424008f050f0023c1444008f05070023c011c0127032b0049c0a5c012707bd0049c024c0153003b0054c17f4015306370054c18b4015306230054c029c0153055d0054c0f2c006900a7851d8029e065600a784cd8029e063600a782858029e0a0600a783e38029e0e6a00a783e18029e00ee00a782b78029e128600a7815e8110a0127032b0049c10c4012707c70049c1cd4012704370049c15bc08690047851d8011e000a004782858011e0a060047828c8011e0636004780178011e0002004780298011e012a004780058011e1336004781968011e0a1a0047827f8011e0a02004782838011e008e009382638024e090a0093823e8024e0902009382678024e09a2009382188024e140e009383228024e0efa009382fe8024e0c6e009383168024e0c46009383288024e0c3a0093802b8024e14e2009382518024e0cca009382fd8024e08c20093822f8024e012600a781798029e0ed600a7836f8029e0ae600a783658029e061e00a783988029e005200a780c58060201270a3b0049c0cb4012700470049c1214012700050049c266c0127050d0049c131c0127047d0049c13fc012705010049c1204012706450049c17f4012706370049c18b4012706230049c19440127061d0049c141c012705030049c015c01270a710049c128c012706650049c17ec012704650049c117c012704610049c142c012705190049c0c6c0127002f0049c10c40127077d0049c0004012700530049c02540127000b0049c1afc012706db0049c143c012705110049c024c014f03b70053c15e4014f075d0053c1dfc014f07ff0053c0134014f08d90053c0a6c014f006b0053c0d64014f030f0053c01b400510047851d8011e000a004782858011e0a060047828c8011e0636004780178011e1336004782c18011e05f2004781128011e0002004780298011e012a004780058011e0a1a004782ea8011e05ca0047835f8011e0db6004781968011e0a02004782878011e0a220047801d8011e0bfa0047831b8011e0c5a004783118011e014e004782bc8011e0eba004783b38011e11b20047814b8011e0536004782cf8011e0ade004784a18011e05ea004783e48011e0f96004783b58011e0ede004781878011e0b7a004781928011e0a62004782938011e05a6004781908011e057a004783028011e0e0e004783c18011e102a004780f68011e008e00a98173802a60bba00a9817f802a6049600a9810d802a60c0600a98016802a608fe00a98245802a6006a00a9823c802a608f600a981e7802a6079a00a98061802a6035a07948016c28ec005b032d0016c12ac005b08790016c1434005b04ff0016c1404005b05070016c140c005b0a710016c022c005b04a30016c12d4005b04bd0016c1334005b06c90016c0174005b08a10016c1154005b05710016c0184005b073300164029e147600a780008029e000a00a780298029e007600a782fe8029e0c6e00a783168029e0c4600a782858029e0a0600a7828c8029e063600a780178029e05f200a784cd8029e044a00a7804a8029e001600a782868029e0baa00a7836d8029e065a00a7828a8029e0a2600a7803b8029e0f0200a780438029e012600a781798029e118e00a783e08029e0ed600a782da8029e0dba00a782af8029e0ae600a781328029e05de00a781068029e050600a784718029e0c0a00a783cc8029e014e00a982a1802a6095600908053c28ec014f00010053c014c014f099b0053c1b6c014f031b0053c1434014f04ff0053c1404014f05070053c140c014f08790053c29c4014f008b0053c281c014f04a10053c128c014f04cd0053c2314014f06c90053c1b2c014f077d0053c115c014f057104fd4024e1476009382858024e0a060093828c8024e0636009380028024e13360093803b8024e012a0093836d8024e065a0093827f8024e0a02009382838024e012600a782558029e10f200a785388029e094600a7809a8267a012b050d004ac28f4012b039f004ac188c012b003b004ac18b4012b05fd031b4014e1476005382868014e1336005382ea8014e065e0053817881b4200170a3b0005c1434001700050005c266c001705d50005c142c001705030005c1464001700010005c0c4c0017028d0005c15d40017028b0005c09fc0017000b0029c014c012b032b004ac1ea4012b07ab004ac1eb4012b07a5004ac0064012b0093004ac0bc40d85) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x3e10071c0e2c01c703f10071c0f0401c704470071c104401c7041d0071c1d4401c700150071c007c01c707350071c1e3c108d00c7851d8031e000200c780028031e001600c782fa8031e0e0a00c781808031e0dfe00c782868031e0a0600c782858031e0bce00c784d78031e136e00c782b28031e0a3200c7817c8031e0a2a00c782848031e0a1e00c782af8031e0ae600c783928031e065600c783d48031e0f5600c783ae8031e0f3e00c783d18031e11be00c781878031e050600c7800c8031e04a600c781138031e13fa00c7811c8031e09e600c7827a8031e14f600c781058031e008e00c7806e8031e01c200c780638038e075200e381f08038e071600e381f88038e078200e381b18038e0822) (ReplayFast.packedGroup 2 0x76c28ec01db0a510076c112401db063f0076c18cc01db06290076c1ca401db00e30076c1f1c01db01730076c172401db00e10076c062c01db00b90076c20ac01db001f0076c16bc01db03ab0076c0d9c0d6900e9827f803a60a0600e9818c80a9201c707290071c0ea401c7))))
def a9 : List (Nat × Nat) := [(5,0x1c7073035414e060), (22,0x5d00e3835413809004301a80c805f028013809003c017808003a00c), (35,0xfe07c03c01aa0b60540278130090038014009e026), (41,0x1c7070835419e09d), (73,0xf106f035419e060), (74,0x1c7073035413801c), (83,0x1c707583781aa0cf05f02dc102071), (84,0x1d60cf057828411c08b), (88,0xb803f01e00d505602a010007903881b80a0030), (92,0x3f01e00d505602a013809804001e40e206e028008002200e), (99,0x3981bc0d5057829c140060), (106,0xd504f0270042011), (110,0x1aa09e04e0260120021), (112,0xf806a82e816c0ac054027813809804802000f004f), (113,0x3f81f80d505d02d81580a804f027013007e038813c040011), (116,0xf007483981aa0a8), (118,0x3f81f80f807803541740b605602a013c09c04c02400e2068028013c040011)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x784ff8001e089e000783518001e000e01198195804660eba011983cf804660f46011983d280466118a011982008046607fe011981fe804660b52011984ad8046602a2011982e6804660336011980818046603060119829b804660fc6011983228046603960119806d81a0a020700050081c0be40207050b0081c13fc020705010081c141c020705030081c0784020706870081c212c020705430081c036c020701b10081c265414e10007851d8001e000e010382858040e0a060103828c8040e0636010380638040e07ee010381fd8040e0cbe010383188040e0c6e010382fe8040e1426010384ff8040e089e010383518040e0a1a010381b58040e078e010385288040e08920103831f8040e0c6a010383118040e0ca20103830e8040e0cca0103819b8040e0016010382fa8040e000a0103817c8040e0002010382898040e09fe010382808040e0a12010382878040e0a0e0103844c8040e0df6010383918040e05ea010383b68040e0ede010383758040e072a010381c08040e0b5e0103807d8040e06460103807a8040e05920103818c8040e0546010381908040e07f2010382d48040e12b6010383948040e0b5a0103833f8040e0a860103806d8268a01f70a3b007dc000401f70899007dc1dbc01f70381007dc1db401f70395007dc1dac01f703b1007dc0f1c01f70a51007dc112401f7063f007dc18d401f70623007dc194401f7061d007dc1bec01f706eb007dc1f2c01f702f5007dc0c6c01f703f7007dc142c01f703fb007dc197c01f70503007dc18c401f70637007dc17f401f70a13007dc27fc01f7044f007dc1a8c01f70985007dc0ff401f7078d007dc022401f700e1007dc0c7c01f70599007dc1c0c01f70093007dc0aa401f702ab007dc0c4c01f7028b007dc0ffc01f703e3007dc100401f7083b007dc204c01f70753007dc161401f707b1007dc066c01f70759007dc0774039500e1851d80386066e00e182868038606d600e181e38038614a200e18224803860c7e00e1831a803860c4600e18328803860c3a00e18332803860dd600e182d7803860c6200e1831b803860bfa00e185098038613fe00e18227803860a1600e181fd803860cbe00e181fb8038609fe00e18280803860a0600e181fc803860b5200e184ad803860e5200e183e1803860b5a00e180c58060a0113050b0044c140c011303190044c054401130a410044c0a0412650007851d8001e0a16000782818001e0a320007818d8001e018e000781fb8001e07f60007832f8001e0c620007831b8001e0bfa000785098001e13fe000782278001e0d46000782868001e06d6000781e38001e14a2000782248001e0c7e0007831a8001e0c46000783288001e0c3a000783328001e066e000780058001e0bea000780028001e05f2000780008001e07aa000782c18001e09da000782fc8001e01c20007844c8001e0df6000783918001e05ea000783b68001e0ede000783758001e072a000781c08001e0b5e000783a38001e000e00898006802260e9a0089801880226011200fb8042803ee063200fb80ac803ee01ea03fc8070c28ec01c300c70070c0f5401c3050b0070c140c01c305190070c0c6c01c303f70070c0fec01c3065f0070c18c401c306370070c17f401c30a130070c27fc01c3044f0070c1a8c01c303c70070c002c01c305f50070c001401c302f90070c000401c304ff0070c140401c305070070c1d7401c307a30070c1e9401c308c50070c100401c303fd0070c16a401c3095b0070c1cfc01c301550070c066c01c308c30070c1d1401c306870070c063c01c300850070c123c01c305430070c26540c8900c7851d8031e000a00c780008031e001600c782fa8031e0e0a00c782858031e0a0600c7828c8031e05f200c7828a8031e0a1a00c782878031e0a2200c781808031e0bce00c782b28031e136e00c784d78031e0dfe00c780748031e018e00e1814680386051600e1813f8038601f600e18392803860f5200e183d5803860f5a00e183cf803860f4600e1846f80386003200e1812980386044e00e1811c8038609e600e1827a80386111a00e1810580386137a00e1806e8038605d200e1806a8038601c20102806ec07dc01bb00dd00714040e0002010383d18040e0f3e010381748040e01aa010380768040e0872010382188040e118a010380808011a01f70a3b007dc000401f70005007dc031c01f7027f007dc0a2c01f7028d007dc0c4c01f7050d007dc002c01f705f5007dc1c1401f70503007dc142c01f705e7007dc26bc01f70301007dc1bfc01f700e9007dc26dc01f70565007dc146401f702f9007dc282c01f70513007dc143c01f70511007dc0a5401f706fb007dc1c8c01f702f5007dc1f2401f707cb007dc1db401f7076f007dc03d401f70253007dc01ec01f70239007dc14a401f70531007dc0b7401f700e3007dc038401f700ed007dc1bf401f703b9007dc10c401f703e9007dc26e401f7043d007dc10ec01f7040b007dc105c01f707b1007dc17fc01f70753007dc1d4401f7098b007dc1cec109100ed8071803b6021200ec8071c03e406b500e1826780386017200e184398038602020046805cc0424017300e3005cc1f1c01730173005cc03840173015f005cc02e401f7001f01d64031e147600c782868031e000a00c780008031e001600c782fa8031e0e0a00c782818031e0a1600c782f38031e135e00c781808031e0dfe00c780748031e136e00c782b28031e0a3200c7817c8031e0a2600c782878031e0a2200c78063803ee0e4600fb83d6803ee05ea00fb83e4803ee0f9600fb83b4803ee0ed600fb83b6803ee0ede00fb814d803ee04a600fb803d803ee061e00fb811c803ee0a5200fb8298803ee127e00fb816e803ee01ea00fb8023803ee01f200fb8071803ee01da00fb83e3803ee02e600fb8070803ee02be00fb805c803ee003e03ac807cc0d3c01f30349007cc0d8c01f3035f007cc0d4c01f3034d007cc0d5401f30751007cc1d0401f30139007cc1ec401f307c7007cc05cc1091) (ReplayFast.packedGroup 3 0xa580528040e0f06010383bf8040e00e20103817e8040e083a010384108040e13de0103827a8175201b704cd006dc142c01b704ff006dc141c01b70503006dc150c01b700db0081c2654140d00f783be803de098600f7853b803de000a00f7817c803de0a1600f78281803de13d200f784c2803de0dc600f78325803de0f0200f780cd803de01ee010380c18040e01e2010380778040e0d0205e8807bc133401ef0005007bc0be401ef0687007bc03dc02050007851d8001e018e000780058001e0bea000782858001e0a060007828c8001e06360007817c8001e00020007827f8001e0a02000782848001e0a0e000783188001e07f6000781fb8001e078e0007831b8001e0cbe000782fe8001e1426))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xa583d480296065600a580028029605f200a582d2802960a1a00a58284802960a0e00a583be8029601ee00a5822780296145e00a583528029600c600a5850980296030600a582fe80296032600a5831b802960c5a00a58311802960ca200a5830e802960cca00a5806d802960d0e00a580cd80296034600a582a6802960c7600a582cd802960bd2) (ReplayFast.packedGroup 0 0x296147600a58266802960f4a00a5853b802960f3e00a583ae802960f5a))))
def a10 : List (Nat × Nat) := [(3,0xe606a829c0c002e), (68,0xe0610007583841aa0cf05801e40d2067), (82,0x2020e6070835417c0ae05382380f2071034019c09e02f), (92,0x1fc0fc07c03c01aa0ba05b02b015009e04e0260120071034813c040011), (99,0xe606a82bc14e060), (109,0xddc0d5067819c09e047), (110,0x1fc0f807803541a00ba05b02c01580a80500278138098047022009e010), (112,0x3c01aa0ae04801e40d004f017008003a019), (113,0xfe07c03c01aa0ba05b02b015009e048013c040010), (118,0xfe07e03e01e00d505d02d81580a804f027013009003881a009e020), (124,0xfe07c03541740b605602a013c090038813c040010), (125,0x10007c03ac1aa0cf057018009e02e)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4984f98012605f20049808d80126024200498013801260efe004982f4801260092013580c9804d606ba013580848060a02430a3b0090c1df4024301770090c0c7c02430a510090c11240243063f0090c18cc024306290090c194c0243061f0090c1434024305090090c141c024305590090c0d9c0243038d0090c0d24024306b50090c0de402430a530090c0424024305ad0090c062c0305004983be8012602ee0049818f801260a16004984f98012613d200498188801260a120049828380126004e004982f480126015e004980c980126116a00498084801260d76004982c68012601fe004981a3801260686004982b080126113e00498353801260de60049802481aa20237077d008dc05dc0237031f008dc0014023702f9008dc16fc02370359008dc0edc02370193008dc00840237077f02f4404660f8601198191804660a160119827f804660a0201198283804660a060119825080466093a0119827480466070e011984ca804660f1a01198538804660236058e8044c142c011309f30044c0c6c011304ff0044c1404011305070044c140c011304cf0044c0c64011309850044c03d40113060f0044c02240233015d008cc1a8c0233065f008cc12840233049d008cc265414e1001b851d8006e000e001b80638006e0016001b82fa8006e0a16001b82818006e0a32001b818d8006e000a001b817c8006e0002001b81958006e0eba001b83cf8006e0f46001b83d28006e14ee001b800d80466099e0119809a80466089e01198520804660206011984c2804660efa011983c0804660c1e011980a8804660d4601198090804660cbe011984e580462026b0a3b009ac282c026b0503009ac006c026b04cf009ac17fc026b0649009ac0004026b07a5009ac1e8c026b075d009ac142c026b0519009ac0c6c026b0a31009ac1984026b013500abc26e402af064b00abc193402af066300abc05440d5d0135851d804d60a0e01358284804d60d4a01358509804d60bfa0135831b804d60c5a01358311804d60b4a01358517804d6003601358003804d60016013582fa804d60002013583d2804d614ee013583d1804d60f3e013583ae804d60f5a013583d5804d6065601358285804d60a060135828c804d6063601358002804d605f201358505804d60a1a0135827f804d60f020135809a8055e0aba015781e58055e14820157821d8055e01ee015783288055e02b2015780ab8056e0336015b830e8056e0c4e015b85038056e0cca015b84598056e0b36015b809b8056e0396015b80ea8056e03b2015b80bd8056e0ff6015b83998056e06b6015b836c8056e0506015b80fb8056e141e015b80f58199a026b0507009ac1424026b06a5009ac284c026b05fd009ac18dc026b062d009ac188c026b044d009ac112c026b05a5009ac28bc026b0a0b009ac140c026b04cf009ac17fc026b0a77009ac13fc026b0501009ac1df4026b0063009ac049c026b0193009ac0614026b00a5009ac0544026b05a3009ac1b8c0d5d00a5851880296141600a5828180296099e00a582ff802960a1600a58221802960c1e00a580b5802960cc600a585128029602a606ae800dc001c0037000b000dc17d400370001000dc1e9400370a77000dc1e8c0037075d000dc0cac003702f9000dc142c00370509000dc141c00370503000dc006c014b04450052c10cc014b060f0052c0dc4014b043b0052c2614014b077d0052c113c014b06a50052c018c014b0a130052c060c014b05fd0052c064c014b06370052c049c014b062d03114006e1476001b80038006e0016001b82fa8006e0002001b83d28006e14ee001b83cf8006e0eba001b81958006e0a16001b82818006e0a32001b818d8006e000a001b817c8006e1416001b82d28006e0a12001b82838006e014a001b807b8006e0efa001b800d804d609d201358090804d6089e01358517804d60d4a01358031804d61426013580c1804d60bfa013580c9804d60c6e01358316804d60c4601358093804d6086e01358325804d60bfe0135833181aba024f07810093c214c024f0a57052a404860a1601218274804860cbe0121807b804860efa0121827f804860a0201218283804860a06012184f480486020601218351804860dc6012180ce8048608fa01218240804860b7e012185388048603c201218098804860362090c800dc28ec00370007000dc142c00370503000dc14640037031b000dc0004003707a5000dc03dc0037077d000dc002c003705f5000dc29dc0037075d000dc0cac003700c7000dc0014003702f9000dc006c0243044f0090c040c024307810090c272c024301190090c197c024306a30090c0edc024305bf0090c1b7c024301930090c0d6402430021042940466147601198003804660002011983ae80466089e01198081804660f02011985288046608920119831f804660c6601198314804660a16011984f9804660ca60119830f804660016011982fa804660f4a0119853b804660656011980028046605f20119828680466094a011981dd804660b8a0119836f8046603b2011985298214a0207050b0081c140c020704370081c192c1309001b83d28006e01ee001b83be8006e14ee001b83ae8006e0656001b85058006e0b4a001b82858006e0a12001b82838006e0a06001b85178006e0d4a001b85188006e1426001b82fe8006e0c6e001b83168006e0c46001b80318006e0306001b80c98006e00360103821b8040e0c96010382ff8040e0cc606ae800dc28ec003707a5000dc29dc003707ad000dc0cac00370005000dc0be400370781000dc272c00370589000dc2954003705e9000dc006c0d9500f78505803de0a0600f7837e803de086200f78357817fa014b0a3b0052c001c014b000b0052c17d4014b00010052c1e94014b0a770052c1d74014b032b0052c031c014b00050052c1c14014b050b0052c140c014b05190052c0be4014b04cb0052c130c014b00a5007bc231401ef09b9007bc036c01ef0781007bc066c01ef0683007bc072c01ef0137007bc04c41465) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x28b0059c1b8c016700b3009ac1d54026b0733037c402ce147600b38081802ce02fe00b3839d802ce00e200b38528802ce089200b3831f802ce0c6600b38314802ce0a1600b384f9802ce0ca600b3830f802ce026a00b38044802ce06b200b381cf802ce07ce00b38010802ce102600b3800a802ce0bd200b38059816ea026b017f009ac01c4026b050d009ac272c026b01cb009ac0d9c026b01d9009ac294c0bd100898281802260a16008984c2802260a260089828780226064200898274802260cbe00898351802260336008981648183a009309e90024c0014009306fb0024c022400930049009ac1f1c026b0735009ac040c026b06e3009ac0a2c0add004983be8012602ee0049818f801260a16) (ReplayFast.packedGroup 2 0x930a3b0024c00040093000b0024c17d4009300050024c22640093076f0024c1db40093076b0024c1f2c009302f50024c1c8c009306fb0024c001c009300c70024c1c140093050b0024c140c009305190024c0c6c009302f90024c27a4009300490059c2904016705990059c1c0c016700930059c0aa4016702ab0059c0c4c0167))))
def a11 : List (Nat × Nat) := [(13,0x2020e606a829c11c060), (36,0xe06100073035414e060), (68,0x38184001aa0b803f81dc0d4064), (82,0x6ee07e03e01aa07803881b40d4069), (123,0xf006a81c00d4066), (129,0x38183f81aa07e), (140,0xd506782600f207303881b8060022), (141,0xd50538278120080038819409e02f), (144,0xd504f027013009004001c40d004f017808804001e), (147,0x2e804b80fe06e01800bc04c012)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6b48059c0014016707ad0059c002c016700010059c1e940167079f0059c1d74016707ab0059c0cac016700070059c1604016705f50059c1c14016705170059c0be40167050b0059c140c016705730059c0c3c016702830059c02cc01c7044f0071c27a401c709f30071c040c01c70a410071c1b8c01c701730071c04d401c700e300abc1e0402af015700acc008402b3085300acc064c02b301d900acc061402b3059300acc171402b3016500acc197c0cb90157851d8055e14a2015782248055e0c7e015783198055e0c52015782858055e13e6015783298055e0c3e015782818055e1482015780818055e02e6015782868055e06ba015781ac8055e06860157832f8055e14a60157832e8055e10a6015780b28055e03260934809ac28ec026b0a51009ac1124026b063f009ac1434026b050b009ac140c026b0957009ac1ca4114100e3851d8038e000a00e380038038e0b0200e382fa8038e0a0600e382858038e000200e383d28038e0e0a00e383d68038e001600e380598038e089e00e385208038e0eba00e380818038e02e600e383cf8038e13d200e383718038e0ae600e381878038e0f5600e3828f8038e0a2e00e382868038e0a1200e382838038e01c601358179804d610420135834c804d60dba0135827a804d60c62013581fd804d607ee013582ea804d60c6e0135832f804d6041a013582fe804d60cba013581f9804d61426013580d7804d602ca013583db804d60b9a013584f5804d603c206cc8071c28ec01c700050071c001c01c705810071c17d401c705030071c142c01c700010071c1e9401c707050071c1eb401c7000b0071c02cc01c7044f0071c290401c7075d0071c040c01c701730071c1e7c01c709e90071c1b8c01c705730071c0a0c01c7030f0071c1e8c01c7032b0071c145c01c7050d0071c032c01c709b70071c26bc01c702210071c026401c7035f0071c1c3c01c703590071c0d4c01c700b10071c1ec401c701390071c0784139d00cb82818032e0a1600cb85208032e020600cb81fd8032e07ee00cb81d88032e0cbe00cb83d88032e027200cb832e8032e035e00cb80b28032e13d600cb80f0824d201330a3b004cc001401330581004cc17d401330503004cc142c01330a41004cc040c01330173004cc27a4013306e3004cc0cac01330517004cc294401330449004cc1434013300990065c1804019703e30065c0ebc019703ed0065c0f9c0197062d0065c26bc019702210065c1ec4019701390065c02c4019706410065c0784139d0099851d8026614a200998224802660c7e00998319802660c52009982858026613e600998329802660206009983d580266000a009982c0802660bea0099828f802660a2e00998281802661072009980b6802660eae009980c58026603c2009980c880266013200cb817e8032e04a600cb81fd8032e07ee00cb81d88032e0cbe00cb83d88032e027200cb832e8032e035e09ea804cc1eb4013307a9004cc001401330581004cc17d401330515004cc143401330511004cc026c013300990065c116c019702e70065c0054019702110065c0d940197038d0065c19ac019703950065c03540197001f0065c1994019702230065c224c0bf500b3851d802ce000a00b383d6802ce0ae600b38141802ce0a2e00b383cf802ce0f4a00b38032802ce0f4600b383ae802ce0f5600b383d4802ce065600b38392802ce0b0200b382fa802ce0a3e00b382d2802ce0a2a00b38286802ce0a1600b38284802ce0a2200b38283802ce0a0600b38517802ce0d4a00b38509802ce0bfa00b3831b802ce0c5a00b38311802ce016600cb83188032e106e00cb84738032e0d7a00cb81108032e044600cb83138032e0c0200cb831d8032e0baa00cb83a08032e0e9600cb852f8032e09fa00cb83028032e108a00cb84de8032e11e600cb83a88032e147a00cb84cf8032e0ffe00cb80258032e026600cb80718032e003e081c8059c28ec016705070059c1424016706a50059c284c016705fd0059c18dc0167062d0059c188c016706210059c187c016705a50059c28bc016700050059c15cc016702830059c0c3c016702f90059c143401670a770059c294c016700c70059c0124016702f30059c085c016708210059c02cc019702ef0065c13d4019705d50065c1784019704fd0065c083401970a3d0065c1814019707830065c17a4019700ab0065c032c026b09f9009ac2284026b0833009ac09240c0100c783be8031e0e66035a8059c28ec016702f30059c085c016708210059c13e4016704f502ea401960a020065828180196063a02b28024c28ec0093050d0024c141c009305090024c1a9400930a130024c17f4009306370024c18b4009306230024c18840093061f0024c169400930a2f0024c294c009302f90024c14540093050f0024c267c009300710024c04cc009305e90024c02bc0093001b0024c28f4009306c30024c154c009305d50024c0bbc009304f30024c13d400930a270024c082c0093072b0024c1e240689001b80388006e0bd2001b80578006e0b4a001b85178006e0a0e001b82848006e0d4a001b85098006e0bfa001b831b8006e0c5a001b83118006e133e001b80998006e0602001b83ff8006e0de6001b80328006e1466001b81758006e0966001b85078006e1396001b82ab80e2a001700010005c143c001705110005c16f400170575014c4001e000a000780008001e0a1e000782888001e000e000b83d68002e0036000b82de8002e0aea02988003c28ec000f00070005c031c0017000b0024c17d4009300050024c0be4009300010024c16940093050d0024c1424009305070024c2264009306fb0024c0bd40093076b0024c1db40093076f0024c01240167044f0059c28bc016706a50059c284c016705fd0059c18dc0167062d0059c188c0167099f0059c28f4016700270059c1dfc016701330059c0104016706510059c22840167061d0059c199c016707330059c0404016706650059c283401670a330059c283c0167006d0059c07d40051) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x2783a18009e018e002781f48009e07b6002785338009e03e20027810e8175200370a77000dc0be40037050b000dc140c0037001b0013c113c004f015705204006e1476001b80028006e05f2001b82d28006e0a1a001b82848006e0a0e001b85178006e0d4a001b80248006e1426001b81748006e14ce001b80fb8006e0bfa001b82798006e0c6e001b82ea8006e0c5a001b80f78006e0c46001b84cf8006e147a001b80138006a02af050b00abc140c02af09e900abc27cc02af010300abc1b8c02af00e300abc214c02af08fd00abc064c02af04eb00abc06bc02af065f00abc218c0cb900e3851d8038e14a200e382248038e0c7e00e383198038e0c5200e382b88038e004e00e382cd8038e06ce) (ReplayFast.packedGroup 2 0x126147600498286801260a16004982818012607c6004984d780f4a004f0a3b0013c1434004f050b0013c140c004f03f90013c26dc004f09af0013c0fa4004f074101ed4006e1476001b80028006e0b02001b82fa8006e0a2e001b82868006e0036002783be8009e0eaa))))
def a12 : List (Nat × Nat) := [(3,0x73035414e060), (5,0xd5067828011e060), (13,0xfe07e03c01ce0e106a83401780b8058029c14009e04702000bc02f), (19,0x78035419e0be04701c006202e), (36,0x6a833c17c0ac04700b8058028), (50,0xfc07803b41d40d5), (76,0xe0610107f03f01f00f0073835417c0ac053827812008e02800c005c011), (89,0x10106f035414e060), (99,0xf006a824006202f), (101,0x70307f03c01d40d5057027810007d028013c06002e), (113,0x1aa09e02780bc04400f), (154,0xd506782f816009004701c4062022)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb38180802ce062200b382c4802ce014600b3808c802ce016600dd803680376031a00dd80148037610d600dd80c2803760b2600dd84618037608aa00dd84ef80376093200dd827181a4a016703010059c0084016700710059c028c016704ff0059c1404016705070059c140c016700670059c11b4016700270059c115c0167047f0059c120c016703330059c263c01670a0f05384009e1476002780108009e0bd2002783538009e08c6002785268009e14a2002782248009e0c7e002783198009e0c52002781808009e0b12002783298009e0622002782868009e10ae002783328009e0cd6002783348009e10c20027850781a3200370a3b000dc29dc003700c7000dc02e400370a51000dc11240037063f000dc18cc00370629000dc14340037050b000dc13fc00370501000dc142400370507000dc0d6c0037035f000dc0d7400370561000dc0d2c00370363000dc0d2400370653000dc228400370139000dc187c00370623000dc18b400370637000dc17f400370a13000dc16a4003709ff000dc24b40037044f000dc225c003709e9000dc19140037015d000dc22d40037018d000dc064c12f1000780008001e0622000782848001e0a0e0007817c8001e000a000780038006e062e001b828e8006e0a42001b828f8006e0b02001b82fa8006e0e0a001b800d8009e11320027837d8009e0e460027817a8009e0f92002783e58009e0ed6002783b68009e0ede0027807a8009e0166002780238009e0132002780138037614ee00dd803880376018e00dd805c8037601ba00ff8078803fe0d7600ff82f4803fe015e00ff80ec803fe01f200ff81ad803fe068e00ff81af803fe06b200ff81a1803fe0ac200ff81a4803fe0b1a00ff807f805660de6015981b18046e0b8a011b80e58046e033a068e807cc142c01f30503007cc042401f30101007cc2904089d00dd805c80376018e00dd80388037614ee00dd81808037605f200dd8285803760a0600dd806e803e601f2011b85208046e0876011b81dc8046e06b6011b81d08046e070a011b82278046e0272011b84e58046e141a011b80ce828ca01f30a3b007cc02e401f300c7007cc01c401f30a77007cc0c0401f302f9007cc294401f30449007cc18fc01f30633007cc18a401f30311007cc143401f30509007cc141c01f3011b007cc03b401f30347007cc0d7c01f3035d007cc0d0c01f30561007cc0d2c01f30349007cc194c01f300e3007cc04e401f309cb007cc187c01f305e9007cc23f401f3019d007cc24b401f300af007cc138401f306f3034a403b6018e00ed853b803b6060200ed8285803b609fe00ed8280803b60a1200ed8283803b60a0600ed8010803b60bd200ed8055803b6032600ed80ec803b6122200ed8014803b6106a00ed82e2803b613be00ed824c803b60cbe00ed8512803b60c8600ed8227803b6089600ed8351803b6089a00ed84ea803b60b9a08fc806ec01c401bb03d1006ec040c01bb0363006ec0f0401bb03a9006ec0e2c01bb00e3006ec113c01bb05e9006ec04cc01bb00af006ec283401bb0a0f0519402e6017200dd83e3803760f860444805cc10ec017307b304dc40266147600998285802660a06009981458250a008f028102b54009e000a0027837d8009e008e0027804c8009e004e00b983e3810020167001b0059c0014016700010059c143c016705110059c16f401670575014d4009e000a0027837d8009e0b02002782fa8009e0a2e002782898009e0a2200278013802ce008e00b3804c802ce076200b38200802ce02ae00b381a8802ce0f6200b3809c802ce064e00b3816c802ce05ae00b38192802ce063a00b384f5802ce03c20834804cc28ec01330047004cc001401330581004cc17d40133051f004cc14340133050b004cc140c013309b7004cc26bc01330221004cc088c01330253004cc175401330237004cc02640167032700564026601f20099805c803b2008f0a3b0023c0014008f05810023c17d4008f02f90023c1434008f050b0023c140c008f0a410023c0fe4008f035b0023c113c008f09af0023c0884008f010100234006e1476001b80028006e0002001b80038006e0b02001b82fa8006e0e0a001b828f8006e062e001b828a8006e0a1a001b82858006e0a22001b82818006e0e4a001b81958006e0f52001b83d58006e0f5a001b83ae8006e0f3e001b83d28006e0016001b80598006e0626001b81468006e04fe001b800d80266013200dd81fc80376087a00dd807b80376077200dd84dc80376136e00dd81118037604a600dd80bc80376035e00dd83d88037607d200dd82ea8037605fa00dd827e80376046e00dd80e6803760eae00dd84de80376082e00dd80ed80376074200dd8025802fa01330a3b004cc1eac013307a5004cc1c940133032b004cc1ea4013307ad004cc1d740133079f004cc006c01330027004cc1e8c01330005004cc1604013305f5004cc147c01330517004cc14540133050d004cc142c013304ff004cc143c01330511004cc140c01330157004cc26dc013309af004cc088401330223004cc094c013305d5004cc13f401330237004cc13ec013309bd004cc299c01330a5b004cc05640133044f004cc026401bb00dd00adc0bb404090099851d802660a160099828680266000a00998281802660a2e009982c0802660bea009981958026602ae009984db802660212009880acc169402b3050d00acc142402b3050700acc28bc02b306a500acc284c02b305fd00acc18dc02b3063b00acc181402b3084500acc18b402b3062300acc180402b3062700acc28f402b3099f00acc205c02b3074b00acc1ffc02b3004b00acc03e402b3001f040e4055e09fe015782808055e0c62015781ff8055e0c6e015782fe8055e1426015782d48055e13fe015780658113a004f0a3b0013c0014004f0a510013c1124004f063f0013c1434004f050b0013c140c004f002700abc1d3c02af073f00abc1ca402af004900abc25dc02af09b700abc189c02af035100abc087402af0a6700abc07c40ba9) (ReplayFast.packedGroup 3 0xa380108028e14ee00a380388028e018e00a381808028e017200a381888028e0a1600a382818028e016600a381e68028e0c1e00a382198028e06e200a3819e8028e074a00a381c48028e130a00a382278028e141a00a385198028e141e00a380368028e015e00a380c68028e005200a384358028e131a00a3805180376030a00dd84ef80376093200dd8235817c2016700f90059c008401670a770059c01c4016700c70059c0c44016700b3006ec02bc01bb00ab006ec064c01bb01d9006ec019c01bb0a4d006ec00a401bb086b006ec061401bb0593006ec27ac01bb01cb006ec171401bb0455006ec277c01bb0499006ec130401bb019d0347402ce01f200b38010802ce14ee00b38038802ce018e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xc70051c02e401470a510051c11240147063f0051c18cc014706290051c144c014705090051c1444014705070051c028c015f05590057c0d9c015f038d0057c0eac015f06b50057c0ef4015f03790057c16b4015f078d0057c0334015f018b0057c074c015f07590057c0614015f09eb0057c204c015f031d0057c0c94015f02db01df4028e01f2) (ReplayFast.packedGroup 0 0x51c28ec014700f90051c008401470a770051c01c40147))))
def a13 : List (Nat × Nat) := [(3,0x35414e060), (13,0xfe07c03c01c20d506782f013c09002780bc040010), (19,0x25c11e06a827013007f03901b80bc04f01f00c005e02000f8044014004), (35,0x4001e20ee074038419e0b0), (76,0x4001fe0f6070835419e0be), (81,0x10007f03e01e00d5067827813809804801fc0e205e02780bc040011), (92,0xfe07c03c01aa081), (118,0x7f03c01aa09004001fc0e2066032014009e03e0178098040011), (124,0xf006a814409e011), (141,0xbf03f810007f03c81b80c805e02d015009e04c02400f8024004), (171,0x7f03f01e00ea06a82b813c080038813c06002e)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x50d002cc142400b30511002cc141c00b3029b002cc0c4c00b30575002cc26bc00b30041002cc013400b305f5002cc266c00b30095002cc00bc00b30043002cc01dc00b30021002cc031c00b30071002cc05d400b307c7002cc00e400b301cb002cc113c00b301e1002cc162c00b30183002cc062400b30031002cc125c00b30561002cc1a240219004d802680166066e005981a08016606760059819880166018e005980388016614ee005983e3801660b92005980f08072a008304770020c0eac008303c70020c0e3c0083077f0020401361476004d82d2801360a1a004d8284801360a0e004d802680166089e00598517801660d4a00598509801660bfa0059831b801660c5a00598318801660c46005980638016600e20059807180166147a00598450801660d56005983288016601f20059830e801660cce00598506801660cca00598519801660b5a005980368283a009b0a3b0026c2944009b04490026c18fc009b06330026c18a4009b06530026c187c009b050d0026c142c009b05030026c040c009b0a410026c1f1c009b01730026c04d4009b004d002cc01c400b30121002cc072c00b301d5002cc076400b301e1002cc172412f1004d80b9801360f8e004d81d88013606a2004d83d8801360b92004d80f08072a00370a3b000dc00040037001d000dc1dbc0037076d000dc1dac003707cb000dc0bd4003707bd000dc1bec00370007000dc294400370449000dc18fc0037050d000dc142c003704ff000dc14040037050f000dc144400370503000dc006c009b004d002cc0a6c00b30a03002cc15d400b30251002cc18c400b30635002cc0fec00b303f7002cc0cdc00b3036b002cc0ff400b303b1002cc0f1c00b30401002cc0fe400b30351002cc0e5400b30381002cc18dc00b30623002cc197c00b30135002cc17f400b30651002cc284c00b3061d002cc27fc00b30665002cc113c00b300eb002cc17d400b3001f002cc05cc00b300e1002cc042400b305ad002cc057400b3018b002cc05840c89004d851d801360002004d800e801360ed6004d817a801360036004d805c801360ede004d83b6801360f96004d83e4801360f7a004d837d80136000e004d8528801360892004d831f801360a1a004d82858013609fe004d8280801360a06004d8187801361276004d82de8013604a2004d8318801360c6a004d81fd8013607ee004d819b8013606d6004d81fe801360762004d81e3801360802004d81fc8013606a2004d81ca801360702004d831b801360c46004d832f80136026a004d82fe801360ca2004d8509801360c3a004d84ff801360cca004d82278013601d6004d84f4801360bea004d807d80136003e004d80ab8013601c2004d8065801360b5a004d80ae80136015a004d80c5801360c8a004d843e820d2003b055f000ec09fc0ac5001b851d8006e00e2001b80008006e0df6001b80638006e0172001b80038006e14a2001b82248006e0c7e001b83198006e0c52001b82858006e0a12001b82838006e0a06001b800d800760bea001d82c0800761336001d8029800760a32001d804a800760636001d803b800760042001d80ba800760072001d82278007613e6001d8329800760c3e001d800e8013610ea004d81ae8013606b2004d82b0801360cbe00ea800ec28ec003b05f5000ec142c003b09f3000ec010c003b09e9000ec1604003b0095000ec140c003b0519000ec0cb4003b050d000ec13fc003b0501000ec00c4003b0485000ec1314003b0481000ec130c003b058b000ec0edc003b0433000ec198c003b0645000ec065c003b0193000ec0074009b05fd0026c17a4009b06370026c21bc009b04670026c18b4009b07590026c188c009b07450026c1e44009b06510026c0204009b061d0026c039c009b00570243400c6147600318285800c613e6003184f4800c60a06003182c0800c60a320031818d800c6012a00318196800c6060200318286800c60a1200318283800c60076003184c2800c60bfa00318437800c60c6e00318316800c60c460031801a800c60d560031822b800c608aa003182b8800c60062004d84fd801360156004d8026801660b2a005982a7801660cb60059824e8197a00870a3b0021c142c008705030021c1604008705190021c0c6c0087047f0021c11f4008700350021c00ec008706230021c17f4008706370316400e61476003982fa800e6133600398285800e60a06003982c0800e60a320039818d800e600ee00398180800e60a1200398283800e60d4a00398509800e60bfa0039831b800e60c5a00398311800e600720043823e8021a00730a3b001cc141c00730509001cc1a9400730a13001cc17f400730637001cc18b400730623001cc169400730a2f001cc17d40073099b001cc142c00730503001cc160400730519001cc0c6c00730077001cc0cb40073050d001cc13fc00730a07001cc120c00730481001cc22cc00730035001cc1b24007304ab001cc11dc01210021851d80086065a0021819780086141600218286800860a160021827f800860a1200218283800860a0600218520800860dfa002182188008606de0021807b80086089e002182ff800860e020021806f8289200370071000dc0004003706fb000dc031c003700b9000dc142c00370503000dc226400370a77000dc1f240037076d000dc1dbc0037001b0010c0084007300f9001cc00e4008700a30021c29040087043b0021c0ee4008703a10021c0e140087044f0021c04e400870a0d0021c28cc00870a0f0021c0674008701d500e5400e6004200398038800e60206003981e0800e60752003981c5800e6088a00398227800e60f1a00398099800e6141a00398519800e6141e0039801c8010e0226004380368010e00de004380688010e0086005984358016600b207588051c02e4014703110051c142c014705090051c141c014705030051c028c015f01390057c04dc015f01310057c0edc015f05590057c0d9c015f03ab0057c0eec015f03bd0057c0484015f09950057c05740d1d) (ReplayFast.packedGroup 3 0x81808180206078200818227804ca00df01390037c0ee400df07c70090400be1476002f8285800be0a06002f828c800be0636002f827f800be0a02002f8283800be0bea002f8196800be1336002f804a800be005e006f803b801be0042006f8063801be00e2006f80ba801be014e006f80c1801be0326006f80f0801be0b12006f80e5801be03a2006f8021801be0956006f825d801be10f20a70802cc28ec00b3050b002cc140c00b30001002cc007400b30723002cc006c00b300f5002cc144c00b3050f002cc0c8c00b302c9002cc146c00b30519002cc0c6c00b30319002cc13fc00b302a5002cc0c8400b3076f002cc1db400b3076b002cc1f2c00b302f5002cc1ef400b306fb002cc0c4400b3))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1b82858006e09fe001b82878006e0a0e001b82818006e0036002f8191800be01ea002f8164800be0632002f8190800be0a36002f8160800be054a002f802c800be061e002f8149800be0b7a002f84d7800be005e004d8026801be0756006f81e8801be027200408026c2944009b04490026c18fc009b004d0037c020400df01390037c01bc148d) (ReplayFast.packedGroup 1 0x6e1476001b80008006e003a001b83b78006e0eda001b83b58006e0f96001b817a8006e0f7a001b83918006e0df6001b82898006e0a1a))))
def a14 : List (Nat × Nat) := [(13,0x2000fe078035419e060), (14,0x100070835419e0a0), (16,0x38e0f006a82180e006a), (24,0x7030e3835419e09e04e02400c803e01800bc040011), (28,0xddc0fe078035419e08002700f805e01d), (32,0xd505702781380980480178046020), (33,0x38e0d50678270092022), (64,0x1fc0d504f01f80be04f)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa3b049240a361476092a8145c28ec12f50287851d8264a050b0a3b04c040a0e1476094c8140c28ec12c5027f851d827d204fb0a3b0493409ee14760952813ac28ec12bd0273851d8258204df0a3b04fb409b6147609448135c28ec128d0269851d8250204cb0a3b04a74097e14760976812ec28ec12ad025b851d8257204af0a3b04b2409361476091c8125c28ec126d0249851d826c2048f0a3b047440916147608ea8121c28ec11dd0241851d8231a047f0a3b0487408f61476090a811bc28ec11d90235851d8240204670a3b044b408c6147608b68117c28ec11e1022d851d8236a04570a3b048b408a6147608f48113c28ec11f10225851d8246a04470a3b046440886147608d8810fc28ec1295021d851d8235a04370a3b043d4086614760912810bc28ec11590215851d8221a04270a3b044740846147608d08107c28ec11a9020d851d82422040f0a3b048c40816147608b88101c28ec115d0201851d822a203ff0a3b0453407f6147608a280fdc28ec0d6501f9851d81ada03ef0a3b0378407ce1476070080f8c28ec0dd101ef851d81b8203db0a3b0358407ae147606b880f3c28ec0d9501e5851d81ad203b70a3b042e40766147606c880e9c28ec0d5901d1851d81af2038b0a3b0377406e6147606f480dac28ec0e2d01af851d81c52035b0a3b03294068e1476065080cec28ec0cad019b851d8195203270a3b03274063e1476083680c6c28ec0bcd0189851d81662030f0a3b02cb405fe1476056480bec28ec0acd0179851d815da02ef0a3b02bc405d6147605e280b9c28ec103d016b851d8156a02d30a3b02f04059e1476054a80b2c28ec04850161851d8091202bb0a3b011f4056e147605ce80acc28ec04bd0157851d8097202730a3b0115404de147602288098c28ec0b050121851d8089202330a3b028c4044e147605da8086c28ec0bb1010b851d8175a02130a3b0113403fe14760240807dc28ec048d00e7851d8175201bb0301006ec149c01bb0517006ec02e401bb0865006ec001401bb052b006ec14c401bb070b006ec02bc01bb02f1006ec02cc01bb07eb006ec1fc401bb07db006ec1eac01bb031b006ec294401bb0449006ec18fc01bb0633006ec038401bb00dd0073c189401cf03c50073c0cd401cf03e7001a40386147600e184cd80386141600e182868038609fe00e18284803860a0e00e1828180386015a00e181e780386086a00e183718038606e600e18021803860bfe00e184f4803860e0200e182278289201bb0a3b006ec145c01bb052b006ec14c401bb0527006ec1c2c01bb00af006ec205c01bb050d006ec0c0401bb00b9006ec219401bb0005006ec266c01bb05d5006ec0b9401bb0007006ec02cc01bb07eb006ec0c6c01bb0021006ec1f1401bb06db006ec1f2c01bb07ab006ec007401bb02f1006ec1fbc01bb0303006ec14bc01bb0325006ec0c4401bb0509006ec141c01bb0327006ec049401bb016d006ec241c01bb01c7006ec070c01bb0a61006ec010c01bb00dd0070c042c01c307190070c0d7401c303590070c0d0c01c305610070c1a4c01c309cd03454037609fe00dd828080376050e00dd849e803760626027a805cc28ec0173050d005cc13fc01730507005cc179c017309bb005cc17dc017305050197402be016600af83f8802be0fde00af83ed802be0f9600af8048802ba01670a3b0059c0c040167050d0059c094c016702570059c179c000900af851d802be060200af8286802be014e00af804a802be014600af82fb802be0bce02528055c0c9405a900a782fa8029e073600a782c08025201470a3b0051c2944014704490051c18fc014706330051c18a40147050d0051c142c014705090051c141c014705030051c1eac014707cb0051c1f6c014703030051c1fbc014707f30051c1fc4014707eb0051c0244014705510051c0d94014703a30051c0e7c0147038f0051c0e4c01470a3d0051c0e44014703a10051c197c014706530051c188c0147066b0051c18b4014706650051c18dc014705fd0051c284c014700870051c27fc0147001d0051c113c014700a30053c256c014f060b0053c0d1c014f07370053c03e4014f05af0053c28a4014f072f0053c062c0b6100a382868028e147a00a383118028e0c5a00a3831b8028e0bfa00a385098028e13fe00a382278028e13d200a382858028e015a09488048c1b0c13f90087827f8021e0bee008782c38268200df07f10037c007c0c01006d81b38267a00b30515002cc143400b304ff002cc143c00b30507002cc13d400b3091f002cc296c00b302ed01024007e0ea6001f83d58007e0f96085e8006c28ec001b0a0b0006c1434001b050b0006c1424001b05070006c140c001b03d10006c040c001b03630006c0f04001b03a90006c192c001b04410006c10dc001b054d0006c0dd4001b00810006c113c001b00d50006c007c001b06630006c17fc001b06a50006c284c001b05fd0006c18dc001b062d0006c188c001b06510006c1874001b06650006c000c001b06310006c003400b30017002cc107400b309e7002cc01b400b30147002cc20f400b303f1002cc016400df09b70037c201400df09890037c1ef400df001d0037c183400df05cb0037c292c00df013d0037c047c00df0a250037c043c14650059851d801660a1a005982f38016606ea005981e8801660a0e0059828480166020600598227801660d4a00598509801660bfa0059831b801660c5a00598311801660ca20059830e801660cca005982a68016606c60059828a801660a1600598287801660a06005980f4801660052005982d6801660c4e00598171801660716005984d7801661022005983de80812002f0a3b000bc142c002f0503000bc1594002f050d000bc179c002f0889000bc297c0ba9000d851d800360f5608f48001c007c000707330001c1a7c000706d30001c0034000700170001c151400070a250001c000c00b30029002cc01b400b300ab042b4013602fe004d8017801360396004d839d8110a005f07b30017c05fc0395) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xb18281802c60c4a00b181e2802c6069e00b18300802c606d200b1819a802c6009200b181f4802c607ce00b181f5802c607da00b180d1802c6020e00b18316802c60cbe00b1830e802c60c6e00b18332802c60bfa00b182d7802c6142600b182e3802c613fe00b180c5802c6089e00b184ad802c2059f0a3b04a140b361476093e8165c28ec135902c7851d82622058b0a3b049840afe14760974815dc28ec12e102b9851d8265a056f0a3b04c840ad61476092e8159c28ec12dd02b1851d825aa055b0a3b04d740aae147609b28154c28ec12d102a5851d826da05470a3b049040a8614760938814fc28ec1351029d851d825fa05370a3b049140a6614760928814bc28ec13690295851d8260a0527) (ReplayFast.packedGroup 2 0xc5c041c0317073700c5c04940317032700c5c1ff40317050d00c5c19940317083f00c5c16bc0317014500c5c213c031706c700c5c16e40317041700c5c0bbc0317004b00c5c0c4c0317084304cf402c60e6e00b18193802c60ffa00b18528802c6089200b1831f802c60c6600b18286802c60a16))))
def a15 : List (Nat × Nat) := [(1,0x1d00e2e6ee2aa035412005e028013c05e02000f8074022004), (6,0xfe06a833c13c09c04801f80a004f), (11,0x1aa0cf05d82c015e02e), (15,0x3f81e40b102780b403a011), (23,0x17e07f01fc0f207602f013c07c02f), (38,0x5f81fc0fc07c03540fe07602f013c07c02f), (44,0x6a82e016c0a8053828012e090), (54,0x2e8035413c01e), (55,0x2fc03f81e40b1057813c03a011), (67,0x339835419c04f), (72,0x3541780ac050027412001c), (81,0xd505882bc09e01c), (83,0x6a827009c01c), (85,0x1fc0fb07903a81b40ba), (87,0x3b81cc0d505f02bc15401c), (88,0x7c03c01aa0cf05f02b015009004701f40c204f01800b805801d), (89,0x1dc0d505f02c015e0aa), (92,0x73035415e08f), (110,0x1c707d83ac1aa0af), (112,0x38e100078035419e0bc05602700f806a), (115,0x248114086), (125,0x1740ae05602ac11402a), (127,0x1d40ba05602ac11402a), (132,0x1cc0b6054029c10c026), (133,0xe405a02b014a024), (134,0xe405a02a014a024), (137,0xe405602a014a024), (140,0x7903a81cc0e4), (144,0x1cc0b6057029c10c026), (152,0xe605702a014e086), (155,0x1cc0b605702a014e026), (156,0x16c0ae054029c10c026), (171,0x1e40ba05b02cc124032), (172,0x1e40ba05a02cc124032), (173,0xf205b02d0166092), (174,0x1d40ba05702ac11402a), (176,0x1d40ba05702b015602a), (178,0x1d40ae05602ac11402a), (179,0xea07302b805c005), (180,0x4f8274136086), (181,0xef06782bc0e0005), (185,0x7703ac17c0af054824811c02e), (186,0xeb067832c190086), (187,0xff07903bc1c80cf), (188,0x8003fc1dc0e406f035c17c0bb), (190,0xf205d02d0166092), (191,0xf2077839019e0af), (195,0x7f83ec1ee0f20720350196092), (196,0xf207883bc1c80cf), (197,0x1740afc0f006a833c1740af05001f80fa064030813c06002d00e8048022004), (198,0x6782bc12408f), (199,0xf2077039017c0af054824811c02e), (201,0xb56022), (205,0x2d4827804401e), (206,0x5d22d3827804401e), (209,0x1740b4e022), (214,0x1748b52022), (215,0x71c1aa0cf0480134044010), (218,0xf107303541a00cf05682a0122070), (220,0xbf410007883b01aa0cf03000b0044010), (226,0x67824812208f), (232,0x31003b819e0be05802a812402e), (233,0x1928bf20ee06782f816009e01d00d805c01e), (236,0x174038e092043019c024004), (237,0x310036c19e0a004d00b804401e), (242,0xba455504f008803c012), (243,0x5d0070835419e0a00110078024010), (245,0xbf60f2072033c17c0b004700e806c02e), (246,0x2000fd07903c41c80d4068033c160070), (247,0x2000f1076035419e091), (248,0x2e804001e20ec06a833c044010), (249,0x3a01c5c38e0e406d035819009204301a809a012), (251,0x4041e20cf0490244118010), (252,0x3c81c80d406381c80cc06402a012008e022009002800c004), (253,0x10007e83c81e20e406a033c160070), (254,0x2e8035419e09d048013c09a02e0110084038012), (255,0x2e8035413a091030808804201c), (256,0x311035419e0bc04e82440c204f017008804201c), (257,0xd506782f015e09d048813c05c01c), (258,0xc9410007f83901ae0cf05f01f8074036), (259,0x19201ae0cf05000e804401e), (262,0x3cc1c00d006482801240700300078030010), (263,0x57e070834019e0c90568248020004), (264,0x2fc04001fc0f2056028012004f018008803a004), (265,0xdde5d006a833c14004f0110084038011), (266,0x18801aa0cf04e822c05c01c), (267,0x6a833c1980a104e818005c01c), (268,0x72035c19e09002780e805802200f804801e004), (269,0x78839c1aa0cf0568244116010), (270,0x2000ee07083781b60d00678318124091), (271,0xf1070834019e0c9049024409e010), (272,0x7703841bc0cf065024812204e), (273,0x68032415a0a0049024411c010), (274,0xe406a033c1920ad0500248122010), (275,0x10007e03c81e20e406a033c1980be05782380e002e), (276,0xbf010007f03c81620af027808803a004), (277,0x8083c81a80cf04f826812401e), (278,0x8003fc1d40e406f035c19e0be), (279,0x79039c1c80de068033c18c0be05802bc12402e), (280,0x10007903c41c80d406783241600a9), (281,0x2e883841aa0cf05e01c80da04d), (282,0x4001c20d6068033c19209f04d024810c01e), (283,0xbf057e070834019e0c904901c4062004), (286,0x2000ff072035c19e0bb), (287,0x1ae0cf05d828013e01e), (288,0x67827c12408f), (289,0x4001e40e707203841b60d4067831815e092), (290,0x8003b81d60e106f036c1a00cf06482bc12402e), (291,0x5d007903c41c20cf05f024804401e), (292,0x1e40e406a033c17c0b004f8248122010), (293,0xe406a033c1600a00490244118010), (294,0xee07203781a80cf0650318124091), (299,0x3a103a81cc0e406b01900b4056), (301,0xc445d1079039019e0be0580248062011), (302,0x1888ba20f2072033c17c0b004902380e2031), (303,0x6222fc83c81c80cf05f02b412402e), (306,0x1888bf20f2072033c17c0b0056824811c02e), (308,0xc445f9079039019e0be056823811602e), (309,0x31117e41e40e406f033c1600a004f823805c01e), (310,0x79039019e0be056024812008e01700b0050010), (311,0x72035c19e0b00500264122010), (313,0xf2072033c17c0b0056827012409004700b8038010), (314,0x4001e40f1072035019e0c90500248122010), (317,0x4001fe0e406b833c14009f), (318,0x10007f83901ae0d4067831817c091), (319,0x72035c19e0be0578280122010), (320,0x1ae0cf05f028013809000f0070030010), (321,0xba45a706d833c17c0a0047022c04401e), (322,0x3c81c80e006d035819e05a02b0134044020), (323,0xe406a033c1920ad04e8248122010), (325,0x72035019e0c90578274124091), (326,0x8003c81e20e406a033c1920ad), (329,0x8003fc1c80d7068033c18c09f), (330,0x64a2fc84041dc0cf04f01fc07e01e), (331,0xbf00fe07903b81a80cf05f02bc14009f049013c044004), (332,0x17e01c80d406783241400920160088020004), (333,0x17481c20a10110078020004), (334,0x8003c81e20e406f036c1a80cf06602c011c06c), (335,0x57e072035019e0bf0490230024010), (336,0xf207883901bc0d4067832818c08e), (337,0x8003c81e20e8072035019e0b0), (338,0x79039019e0be05782b412402e), (340,0x72035019e0c90580274124091), (341,0x3c81c80cf05f02c015e092048823811a089), (342,0x79039019e0be05782a412408e), (344,0x1e40db06a033c17c0a004f827412401e), (345,0x17401e40db06a033c17c0a004e824804401e), (346,0x8003fc1e40e406d83501a00cf06482f812408e), (347,0x7883901a80cf0648274124091), (348,0x6f02f814009f04e826411c01e), (349,0x174814209d0110078020004), (351,0x5d007f83c81ac0d4067827404401e), (354,0x620079039019e0be056823811602e), (355,0x31004041e40e40678248062011), (357,0x1a68aa80e406a033c1980b004902441120610278088040004), (358,0x8003fc1f40f2072038419e0be), (359,0x8003fc1ec0f2072037819e0be)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6650014c057c005306490014c10fc005306610014c145c005306590014c0cfc005303010014c1fac005300170014c106c005300290058c0c34016307ed0058c1d94016307bf0058c18ec016306110058c267c0163012d0058c069c0163098b0058c1744016308230058c1c6c016301d504b3400a6005200b18180802c60fd600b1800b802c60a1a00b18285802c60a0600b180bf802c601ba00b181b9802c6079e00b18283802c60a1200b18371802c613d200b18227802c60d4a00b18509802c60bfa00b1831b802c60c5a00b18311802c6034600b1830e802c60cca00b180af802c60c9200b1821f802c60cc200b1819f802c60a2e00b1805c802c60a2a00b18287802c602e600b18128802c604a600b1800c802c600f600b181ef802c613c600b18073802c6108a00b1831d802c609e600b1827a802c60162016f8392805be0f5a016f83ad805be0f42016f8105805be0c22016f8221805be0cce016f8096805be1316016f83c382122016305070058c1424016306a50058c284c016305fd0058c0c04016307eb0058c01ec0163063b0058c1d2c016300170058c21140163050b0058c140c0163017f0058c145c016300b90058c094c016309e30058c14a4016306370058c18b4016306230058c057c016309ed0058c07c40163030f0058c1cbc016305af0058c1d64016300cd00f4400a602be00298285800a60a06002980bf800a601ba00298030800a60a2e0029805c800a60656002983d7800a6088e002983b2800a60b3e0029813b827b20023015f0008c142c002305030008c05fc002300dd0008c10f4002307c50008c057c0023050b0008c140c0023017f0008c03740023043d0008c0414002306e30008c1a840023050d0008c0dcc002303cf0008c141c002305090008c27a40023044f0008c1a9400230a130008c17f4002306370008c18b4002306230008c068c0023061d0008c1994002305170008c19640023033f0008c02e4002303010008c02c4002303a70008c0854002300e70008c0b84002305450008c05b40023013f0008c0514002301990008c060c002300110014c0554005302030014c189c005307b90156400460a1a001181b980046079e00118283800460a12001183718004613d200118227800460d4a00118509800460bfa0011831b800460c5a001183118004603460011830e800460cca0011819f8004609fe001181b0800460b5e0011848280046005200118008805be092a0a06809fc0414027f0315009fc21fc027f013f00b7c28041465016d81d3805b60a0e016d8284805b60dc6016d84f4805b6089e016d8352805b61426016d82fe805b60c6e016d8316805b60c46016d81e7805b603fe016d839780d8202bf050b00afc140c02bf017f00afc145c02bf00b900afc0c0402bf000100afc001c02bf070500afc22c402bf025100afc1eac0039012382858048e09fe012382808048e0a0e012382818048e008a0123829c8048e0a76012382c38048e089e012384598048e14e20123832d8048e0942065e8058c142c016305030058c05fc016300dd0058c02c4087900dd8030803760a2e00dd805c80376060200dd8289803760a2200dd8434803760a5200dd806e8048e04a6012383d38048e0f7202d8806ec144c01bb0511006ec1eac01bb07db016c402c6020a00b1828b802c6017200b1818d802c60a1a00b18285802c60a1200b18283802c60a0600b18371802c613d200b18350802c60cb200b18227802c60d4a00b18509802c60bfa00b1831b802c60c5a00b1805880376033200dd80c280376030600dd846180376063200dd80528037602aa00dd831380376055a00dd8407803760f4e00f48058c0414016307fd0058c21fc0163093d0058c280414650061828b8018601720061818080186141600618281801860a5600618298801860a4e00618385801860166006183d5801860fb600618181801860fde006183f9801860fe2006183f580186015e0061843280186000a00618003801860ffa0061806e801860bea00618030802c6015a00b181ef802c6087a00b1821a802c60dc600b181f7802c606c200b18082802c60f8a00b182ff802c613d200b18350802c6002a00b18227802c60d2e00b18512802c6024600b180b78255200c300dd0030c17d400c303010030c149c00c305170030c02e400c308650030c001c00c300050030c14ac00c305310030c1c2c00c300af0030c02cc00c307eb0030c0c0c00c303270030c049400c308130030c1cdc00c300610058c10c4016305bf0058c0724144100618295801860a6200618293801860e1600618059801860606006183f7801860a2e006180578018606020061805c8018610ca00618003801860ffa0061806e801860bea006180928018610260061802d801860fe6006183f8801860fd60061838e801860f56006180748018601ea006180028018601620061839b80186064a006180b68057a00b702f1002dc115c00b70455002dc116400b70331002dc150400b70061002d405b6064e016d8528805b60892016d831f805b60c66016d8285805b609fe016d8280805b60a06016d8311805b60c56016d8316805b60c6e016d82fe805b61426016d84ff805b6089e016d84c2805b61482016d8307805b60b52016d80b680606037a018180e48299202bf052b00afc14c402bf052700afc1c2c02bf00b300afc1fbc02bf015f00c0c0d2c1141015f81928057e0a56015f82988057e0a4e015f83858057e0166015f83f58057e0a2e015f80578057e0602015f805c8057e10ca015f80038057e0606015f83f78057e0fe6015f83f88057e0e3a015f83d58057e01d2015f807a8057e000a015f806e8057e0bea015f80588057e05a2015f839b8057e1026015f83e58057e0a16015f800f8057e020e015f800a8057e0652015f81698057e0316015f830e8057e0346015f81e68057e0796015f81e18057e0ba6015f80af8060602da018180c88060205a307370168c204c05a303270168c0bc405a304710168c11cc05a3036f0168c05b41421) (ReplayFast.packedGroup 3 0x181817e8060613c60181805f8106a02df01e100b7c0ca402df012d00b7c275c02df01cd00b7c12dc146500b18286802c606e600b181e7802c60a0e00b18284802c60dc600b184f4802c6089e00b18352802c6142600b182fe802c60c6e00b18316802c60c4600b180d1802c60c3a00b18332802c6067e00b18186802c60fda00b183b9802c60eca00b183df802c60c7600b1820d802c60c2200b184cf802c6025a00b180d3802c60ba200b18411802c60e3600b180ea8259a0053050d0014c142c005305030014c05fc005300dd0014c0dcc005303cf0014c141c005305090014c1b8c005309e90014c113c005306a50014c284c005305fd0014c18dc0053062d0014c188c005301a30014c18740053))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x11f808f806161466018584f2806160cce018580c080616140201858221806160222054680c0c202c03030763007a4047e0a0e011f82848047e0a16011f82818047e02fe011f806e8047e0dc6011f84f48047e089e011f83528047e1426011f82fe8047e02be011f828b8047e0602011f825c8047e023e0181825b8060601460181805780606002e) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x11f81e78047e0a0e011f82848047e0dc6011f84f48047e089e011f83528047e1426011f82fe8047e0c6e011f83168047e0c46011f80d18047e02be011f80b78047e088e) (ReplayFast.packedGroup 0 0x11f80cc8047e032a011f82858047e0a06011f80bf8047e01ba))))))
def a16 : List (Nat × Nat) := [(8,0xe2e0f0075835419e0af03e017009e030), (20,0x71707883ac1aa0cf05781f009e030), (45,0xd5048017009e03c018008003a005), (48,0x7d83ac1aa0af), (88,0xed20fc06a82fc15e07c037019c0c204f), (110,0x1fa0ee075835415e07c), (143,0x5c41d60e806a833c17c0af04001f00dc05d028013c07c020), (145,0x1c707303540c804f), (159,0x6ee0b00354100071030817009e020), (175,0x1d60d506782bc0c004f), (182,0x1f80d503e018404201c), (192,0xff07c83a01aa099)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1c30035c01ac01cb057d0072c026c01cb05450072c0bf401cb00e50077c0cbc01df05f70077c05fc01df00ef0082c24f4015d006b8028801ae0022006b83fd801ae0606006b8035828d201bf0517006fc02e401bf0301006fc143401bf050b006fc140c01bf02a5006fc001410cd00dd831b803760c5a00dd83ab803760e7200dd830080376147e06048035c014400d705170035c02e400d703010035c142c00d705030035c0c3c00d701050035c03bc00d70a410035c001410e10051800880146064e00518030801460a2e0051805c80146063600518180801460a1a005182858014609fe00518280801460a0e00518281801460bea005181968014601ba0051826380146090a0051823e801460902005182688014609a60051820f801460c8a005180bf801460d7e005184cd801460bfa00518073801460c6e0051811d8014601520051831680146054e005180958014601be0051831180146073e0051839b801460346005183fe80146024a005184098014603760051830e8014603820051802b8014614e200518251801460cca005182fd8014608c2005182328014600a2006b8152801ae04a6006b83f580aba00a3030d0028c1dcc00a307bf0028c105400a303b70028c014400d500dd827f8037601ba013b8227804ee02760141823f8050609060a06809dc145c027705f5009dc142c02770503009dc02c40277017f009dc14340277099b009dc039c0277023b009dc04ac0277003b009dc17f402770637009dc18b402770623009dc03740277044f009dc0044027700a7009dc204c027700b9009dc02a4027700df009dc0494027707fd009dc1cdc02770315009dc1afc02770061009dc0c6c027702a7009dc0c740277032d009dc00d402770479009dc11d402770477009dc11ec0277013b00a0c28cc02830a0100a0c129c028304b100a0c12bc0283014100a4c052c0293014900b7c05bc030b030d00c2c1fb40d9d016f8285805be0a06016f80bf805be0602016f8286805be054a016f8129805be0c02016f81818026a027705f5009dc145c027700b1009dc0c6c0277050b009dc140c0277017f009dc14340277099b009dc039c0277023b009dc04ac0277003b009dc17f402770637009dc18b402770623009dc00d402770475009dc11e4027705a5009dc03740277044f009dc28bc027701d9009dc0044027700a7009dc204c027700b9009dc02a4027700df009dc0494027707fd009dc1cdc02770315009dc1afc02770061009dc0a9c0277031d009dc0cb402770327009dc0c040277049b009dc022c02770489009dc122c0277013b00b7c052402df01c700b7c06f402df04bf00b7c21dc02df02a500b7c094c02df060100b7c0c0c013500dd828b803760bea00dd8285803760a0600dd80588037602fe00dd828680376133600dd807380376047600dd809580376007600dd82fe80376014e00dd805c80376015200dd806f803760d7e00dd803080376063600dd81538037605ca00dd819680376062200dd827f803760a0200dd82838037613e600dd808f80376132a00dd802180376011600dd853880376139a00dd826c80376094600dd806e817c2025702f10095c2204015d011f82858047e0a06011f824e8047e0a86011f832f8196a01bf050b006fc140c01bf017f006fc0c0401bf0001006fc001c01bf001d006fc1eac04a900dd82b880376063a00dd800880376064e00dd828b80376017200dd8180803760a0200dd8284803760a0e00dd8281803760e6e00dd806e8037e055e00df83f58037e002e00df800c8037e0c0a00df83b28037e0f7e00df80818037e0ab200df80958037e0e360a04806ec15c401bb0637006ec0c0401bb050d006ec142c01bb0509006ec141c01bb0503006ec0a9401bb0a3f006ec1d9401bb07bf006ec181401bb0103006ec156401bb012b006ec1c6c140900b182fa802c6065a00b18197802c60b4a00b18285802c609fe00b18280802c60a0600b18210802c60c1200b18303802c60cbe00b18226802c6149e00b18227802c60cb600b182a1802c601be00b184598190a00230a0b0008c140c002300b10008c10d4002305ff0008c0044005100b18030802c60a2600b18288802c610d200b1829280372005305f50014c0cb40053032f0014c0c6c005305170014c1434005304ff0014c1424005305070014c140c005304230014c1b8c005303730014c266c005309e90014c1964005301f30014c113c005300df050340046141600118281800460bfe00118324800460a2e00118285800460246001182fb8004602fe0011806e800460dc60011821f800460cb2001183308004602be00118008800a6005200b1808f802c60eca00b18058805be13160610808fc142c023f0503008fc05fc023f00dd008fc145c023f00b9008fc0c04023f050d008fc05cc023f02a5008fc0f7c023f074101f7400460a16001182818004602fe0011806e8004602be001180b6800460c920011821f800460cc20011828b800460dc60011832c80046017200118180800460a1a0011821e800460d42001180588004602e6001181ef800460e7e001180aa80046023e001080b6c1ff402d9011f80af8047e0a16011f82818047e02fe011f806e8047e087a011f83e28047e020a011f80c18047e0a2e011f82868047e0602011f805c8047e02e6011f80748047e0a0e011f82848047e0dc6011f84f48047e089e011f83528047e1426011f82fe8047e0c6e011f83168047e067e011f81e78047e00c2011f808f805be02de0185822180616030a018b81948062e11ca018b83d58062e045200a280c2c141c030b050900c2c1b8c030b09e900c2c113c030b06a500c2c284c030b05fd00c2c142c030b050300c2c05fc030b030100c2c111c030b076300c2c0b7c030b00f500c2c0af4030b071d00c2c005c1089016f83e2805be020a016f80c1805be0332016f8285805be09fe016f8283805be0a06016f8088805be132a016f8519805be140e016f8094805be022a016f851c8285a02230a010088c04440a8d) (ReplayFast.packedGroup 3 0x15804d80056012e0015817e80056104a0015805780056002a08a08077c120401df047d0077c014401df05170077c02e401df03010077c13fc01df05010077c001c01df015f0077c22c401df00e50077c1eac01df07ef0077c1fac01df05f30077c0c3c051100e581808039604a200e582968096200d7050d0035c131c00d704810035c13fc00d705010035c11f400d706450035c17f400d706370035c18b400d706230035c068c00d7061d0035c128c00d706650035c037c00d706010035c0c0400d700110035c037400d70a250035c113c00d704d50035c134c00d704d10035c121400d700510035c0c9c00d705170035c142c00d705030035c1cdc00d701290035c047400d701bb0035c071c00d7))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x15827f800560a020015823e800560c8a001582fe800560c6e001583168005601be001583008005606020015806e800560c460015826a8005609a60015826880056098e00158193800560a2e0015805c800560a1a00158285800560a060015808e8005600d6001580dd80056065a001580e1800560bee001580bf80056055a00158313800560e82) (ReplayFast.packedGroup 0 0x1580088005601de0015839b800560902))))
def a17 : List (Nat × Nat) := [(8,0x75835415e07c), (10,0x1d60d505f02bc0ca05b), (20,0xe2e0fc07583540f804e), (40,0x75835415e04e), (88,0xe606a83380c804e), (110,0x32401f407a02e), (111,0xeb06a82f815e0ad), (114,0x1d60be05802bc14c08e), (119,0x1d60d505f02bc0ca060), (136,0x580100079030815c0a0020), (143,0xe060e606a81900ae047), (182,0xfc06a81f00c2021)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc1818080306002200c1806e8030602be00c1839b80306018200c581e880316002e00c580728031600f600c580d18031605f200c5808480316108a00c5831d803160e9600c583ac803160e5e00c5844282282016b003d005ac037c016b0637005ac18b4016b0601005ac188c016b0517005ac0144016b0015005ac048c016b05f7005ac0c04016b0329005ac0304016b0017005ac01ec016b0845005a403060a1600c183f780306014600c1800f80306069600c0805ac0ca4016b014d005ac077c016b014f005ac00f4016b00df005ac18dc016b062d005ac1804016b050d005ac145c016b0051005ac0054016b0123005ac17dc016b0503005ac142c016b00b9005ac0ab4016b0627005ac1d04016b0623005ac0c04016b0011005ac0374016b015f005ac1cdc016b017f005ac282c016b05ff005ac1454016b0513005ac005c016b007b005ac094c016b0605005ac18ec016b02fd005ac14a4016b01b3005ac1d2c016b00c3005ac0734016b09eb005ac1d64016b047b005ac0c14016b00b50062c262c018b06fd0062c1cbc018b08e300f8403060a1600c183f780306014600c1800f8228200d305030034c142c00d309850034c0ca400d305c50034c197c00d3065b0034c161400d309030034c072c00d3060f0034c022400d301a70034c20340c75003d8008800f60602003d8034800f60bfa003d806e800f200d307650034c0c3400d307a70034c1c7c00d300110034c014400d305170034c005400d301230034c17dc00d3015f0034c1cdc00d3031b0034c142c00d305090034c141c00d305030034c284c00d309ff0034c113c00d301030034c022400d305cd0034c01a4018301df0060c1714018301cb0060c197c01830585032d401a600a20069828b801a6002a00698091801a60bee006980af801a6017600698509801a60a0e00698284801a60eca006984ff801a6089e00698081801a60b9a00698008801a600960069803480282017704ff005dc1404017700fd005dc286c0c8900a18509802860e6e00a1818a8028609fe00a18280802860a1200a1828380286027a00a1850f80286146a00a1832280286021e06468034c1efc00d307b90034c014400d305170034c005400d301230034c17dc00d3015f0034c0c0400d3072f0034c1c6c00d3038d0034c080c0691004b85098012e0a0e004b82848012e0b9a004b839b8012e09fe004b82808012e0ffa004b80928012e127a004b847d8012e14360644801ec1efc007b0765001ec1dcc007b07ed001ec1ef4007b07b9001ec0c34007b07a7001ec1c7c007b0011001ec0144007b0517001ec0054007b0123001ec17dc007b015f001ec1cdc007b0a0b001ec140c007b05ff001ec0c6c007b0637001ec18ec007b0605001ec18b4007b0623001ec01b4007b012f001ec01ac007b0125001ec012c007b0097001ec113c007b009f001ec00f400d300690050c0304014300c90050c0534014309e70050c03c4127900698518801a60a16006980db801a6036600698519801a60c96006980d5801a60cc60658801ec0144007b0517001ec0054007b0123001ec17dc007b015f001ec1efc007b0637001ec18b4007b0623001ec01b4007b012f001ec1424007b0315001ec141c007b0765001ec0a44007b0511001ec0044007b07b9001ec1ef4007b0773001ec01ac007b0125001ec1fb4007b063b001ec1814007b009f001ec012c007b071b001ec0bc4007b0707001ec19c4007b0613001ec1854007b050b001ec1434007b0157001ec19d4007b0677001ec185c007b0619001ec19cc007b061b001ec0c6c007b071f001ec1e9c007b030d001ec025c007b044f001ec1eec007b0737001ec140c007b017f001ec0184007b00b9001ec0c04007b02c1001ec0284007b01b7001ec28cc007b003d0034c01a4017700bb0062c0324018b06cf0062c031401df02f90077c0bf404a900a1802580286018200a1833780286019200a182b48279a013f07b9004fc1c7c013f0515004fc144c013f0305004fc02d4013f026303014026e025e009b80ea8026e03be009b84f38026e01e2093c804bc0494012f006d004bc04bc012f0737004bc142c012f09f3004bc040c012f01b3004bc0224012f053d004bc0754012f01df004bc24f4012f00f10515401ae0a1a006b851e801ae0d86006b84468154a002b0051000ac0044002b0327000ac0c04002b0513000ac142c002b04ff000ac1404002b0509000ac143c002b0507000ac1314002b047d000ac1204002b04d1000ac134c002b0645000ac2894002b0643000ac17f4002b044f000ac112c002b09e9000ac1134002b0663000ac0374002b00150035c1c7c00d707a70035c0c3400d707ed0035c1dcc00d707650035c18ec00d704150035c10dc00d7073b0035c06cc00d705cd0035c06fc00d701e30035c073c00d703210035c067c00d702c90307400560602001580088005609020015827f800560a020015823e800560c8a001582fe8005601ba0015831b800560c5a00158321800560896001582268005609aa001582678005600a20015828b80056017200158286800560a1600158284800560a0e001582818005601be0015830080056002a006b8323801ae0a72006b82fb801ae02fe006b8156801ae0c4e006b83a0801ae00d6009783f78025e104e009784128025e00f60097817c8025e05fa0097831d8025e146e00978050820c200d704810035c13fc00d705010035c11f400d706450035c17f400d706370035c18b400d700df0035c180400d7050d0035c140c00d7050b0035c145c00d700b90035c014400d705090035c141c00d706430035c112c00d7044d0035c005400d706470035c14e400d705f70035c0ab400d706270035c1d0400d7017f0035c131c00d706230035c068c00d7061d0035c127c00d706650035c03bc00d70a010035c004400d707370035c0c0400d700dd0035c135400d704d10035c121400d708a10035c1cbc00d701070035c16bc00d705b10035c027c00d701450035c026c00d705b90035c0bf4015d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xc58062803260e3a00c983d5803260fb600c983f580326014600c98074803260ffa00c9807a803260eb200c983a2803260e9200c981308100a018b003d0062c037c018b06370062c18b4018b06010062c1434018b05170062c0144018b00150062c048c018b05f70062c140c018b050b0062c02e4018b02ad0062c189c018b07410062c188c018b03010062c0044018b00dd0062c057c018b07370062c05fc018b007b0062c18ec018b074b0062c1d64018b02f50062c1c6c018b006d0062c0a3c0d3100c1801e8030601be00c1831b803060c5a00c18300803060a1a00c1828b8030600a200c1800a80306024600c182fb803060a0600c1828580306017200c18156803060c4e00c183a0803060c46) (ReplayFast.packedGroup 2 0x316007a00c5806f803160c6e00c58316803160c0200c58286803160a2e00c5802880316002a00c58091803160bee00c58281803160a1600c5805c80316055a00c58313803160e8200c5818080316002200c5806e803160bca00c580af803160e6e00c5828a803160a26))))
def a18 : List (Nat × Nat) := [(10,0x75835415e065), (30,0x75835417e0af), (37,0x33985801aa07f03e818409e01d), (52,0x70332405f82000e606a82000fe06a032017809e03e), (53,0x17401aa0bc05d028013c01c), (75,0x38197402000fe06a833c17009e03e81a80c806102780f807601d), (77,0x2fe0cf04f02000c205c02780ec03e01d), (79,0xc400d505f80ec06e033), (80,0x6730b003540fa06102f014009e020), (90,0x19202c20eb06a82bc0fe05e), (93,0x67306a81840a204f), (96,0x19202800fe075835415e07e), (98,0x19202800ff075835415e03e)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x277004ec0c84013b09ed004ec1bf4013b0171004ec0554013b0a29004ec0664013b0687004ec0284013b02f9004ec1ff4013b00a300724019e0a2e0067805c8019e00c2006780288019e002a006780918019e0bee006782858019e0a06006780bf8019e007a0067802e8019e006e006782fe8019e1426006784ff8019e089e006782848019e0a0e006783238019e093a0067832f8019e0cb60067808f8019e093e006780af8019e009e006784f98019e13d20067805d8019e0a1a006781568019e00220067839b8019e0622006780d18019e0c3a006783328019e00da0067838d8019e01420067804e8019e0f56006783f78019e0fd6006782cf8019e01a20067837e8019e04f2006780b88019a013b0011004ec0144013b0517004ec0054013b0123004ec17dc013b015f004ec00dc013b05fd004ec284c013b004f004ec02ec013b00b9004ec0184013b050b004ec140c013b017f004ec00f4013b005d004ec01b4013b071b004ec0284013b050d004ec1424013b0507004ec191c013b049f004ec27fc013b044f004ec27cc013b01a3004ec1874013b0665004ec1274013b065f004ec196c013b011f004ec2614013b09e9004ec0ab4013b0737004ec0c04013b0311004ec0394013b007b004ec094c013b02f9004ec0424013b0533004ec13cc013b009d005ac2724016b059f005ac0c84016b0277005ac0b0c016b09ed005ac03a4016b06fd005ac03d4016b0171005ac019c016b072304414019e028a006780a38019e05d2006783948019e14da0067829f8019e105600678033802d608d209d8804ec1d6c013b0763004ec1bf4013b060f004ec05c4013b0151004ec06840d09005d81808017605e6005d8147801760b3e005d83d5801760f5a06988027c1424009f05070027c2804009f01290323400de007a0037806f800de002200378028800de0a2e0037800a800de0246003782fb800de02be0037839b800de00c200378285800de0a060037831b800de0c5a00378311800de0c020037801b8013e0b42004f85008013e025e004f80948013e0d76004f80968013e1466004f80368013e089e004f84f48013e130a004f80818013e0dce004f80648013e018a004f837e8013e032e0a28801bc00f4006f00df001bc18dc006f062d001bc1804006f050d001bc145c006f0051001bc0054006f0123001bc17dc006f0503001bc142c006f00b9001bc0ab4006f0627001bc1d04006f0623001bc0c04006f0011001bc0374006f015f001bc05fc006f031b001bc0c44006f00b5001bc03bc006f0017001bc0394006f007b001bc0064006f0253001bc1814006f02f9001bc0424006f0845001bc18ec006f02fd001bc00dc009f074b0027c013c00bb01b3002ec0174013b0073004ec0bd4013b071b004ec222c00d9007380d9801ce0e6e007383ac801ce109a0073806b801ce01b2007380ee801ce0d36007382c2801ce14b2007382c8801ce0186007380e7801ce146a0073823d801ce03520694802ec1cdc00bb0515002ec143400bb0501002ec144400bb00d1002ec271400bb072f002ec16e400bb0759002ec28f400bb00d9002ec1b1400bb02ef005f4013e0c6e004f83168013e0c46004f805a8013e01de004f828b8013e00a2004f800a8013e0246004f82fb8013e0602004f800b8013e007a004f803d8013e108a004f801b8013e0a1a004f82818013e0a16004f805c8013e055a004f80728013e05f2004f80848013e05c2004f806f8013e0c02004f83138013e0e82004f80af8013e0206004f81ba8013e0682004f81e88013e0182004f82278013e0346004f80668013e019e004f80698013e0c3a004f83328013e0a8a004f80278017606c6005d839780176020e005d82d7807a2009f06370027c18b4009f06230027c068c009f050b0027c140c009f05170027c0144009f00150027c048c009f05f70027c05fc009f00b90027c00f4009f03010027c094c009f02fd0027c1434009f02ad0027c0394009f02f90027c01ec009f01090027c005c009f06050027c037c009f06010027c189c009f07410027c0044009f00dd0027c057c009f08850027c004c009f0a3d0027c008c009f02030027c0b9c009f07df0027c0274009f007303014004e05e2001380928004e0026004f80278017201df00110077c014401df05170077c005401df01230077c17dc01df015f0077c1cdc01df07ef0077c028c01df07fd0077c16e401a3034b0450400de018a0037806b800de01a20037805a800de0a1a0037828b800de00a20037800a800de0246003782fb800de0a0600378285800de01720037801e800de055a0037831b800de0c5a00378313800de0c46003780af800de02fe00378008800de06020037800b800de00f600378302800de0c76003783a5800de006e00ef83d4803be0f5a00ef805b803be05e600ef814781a62016f0737005bc01b4016f006b005bc0494016f093d005bc03c413cd0037828b800de01720037801e800de01ca0037817c800de00a20037800a800de0246003782fb800de06020037803d800de0a1a00378281800de0a1600378156800de02fe00378030800de0a0e003784e4800de0b3e00378190800de05860037813b800de051e003782a4800de016e003784f6800de00da0037823d800de006e00ef8074803be034600ef80c08199a0193003d0064c145c019300510064c0054019301230064c17dc019303010064c032401df00170077c01ec108900b5801e802d60a2e00b58028802d6002a00b58091802d60bee00b58180802d6029e00b5805a803be018200ef8062803be019200ef800b803be00f608448064c18dc0193062d0064c188c0193050d0064c145c019300510064c0054019301230064c17dc019305030064c142c019300b90064c00f4019302ad0064c05fc019300610064c0c04019305070064c1c74019307ab0064c1f6c019307eb0064c167c019302df0064c03a40193028f0064c0c84019300f50064c01b4019302c30064c1fa4019306050064c08e4019302710064c099c049d) (ReplayFast.packedGroup 3 0x9d805d802760a1a009d805c80276007a009d81568027601be009d8528802760892009d831f802760c66009d8312802760c56009d83a080276013a00b583d5802d60eb600b583b1802d601ca00b5837e802d60c1e00b5817c802d602e200b580aa802d6118600b580d081a1a013b0a51004ec1124013b063f004ec18cc013b050d004ec145c013b0051004ec0054013b0123004ec17dc013b0503004ec142c013b00b9004ec00f4013b02ad004ec18ac013b00df004ec1894013b0037004ec17f4013b0a13004ec27fc013b044f004ec040c013b049d004ec197c013b065b004ec047c013b015f004ec013c013b09e9004ec02ec013b0011004ec1cdc013b017f004ec0184013b059f004ec0b7c013b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x51005ac0054016b0123005ac17dc016b017f005ac0c04016b0a51005ac1124016b050d005ac1eac016b08df005ac005c0c79009d801b802760bfa009d85098027613fe009d8227802760206009d800a802760a06009d828b802760a16009d824e802760cbe009d832d80276023e009d84c28027613d2009d8028802760246009d82fb8027602be) (ReplayFast.packedGroup 0 0x5ac142c016b0503005ac145c016b))))
def a19 : List (Nat × Nat) := [(9,0x11c03e818407803b016808003a00b), (27,0x32403ac1aa0af), (39,0x6c506a81840be04f), (46,0x7f83e81dc0cf05f02bc13e08e), (51,0x17401fe0eb06a82bc0b403e), (57,0x16007f02e816c07f03e81a80c806102f015009e03e01e00ec07003701800a804c020), (78,0xba20eb06a82bc0fc057), (90,0x2020eb06a82bc074036), (91,0xba016008f035419e0bc05d028013c07d030817809e03b), (104,0x2e80354120010)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0xb580af802d6023a00b58509802d6009e00b58281802d60a1600b584ff802d6089e00b584c2802d6017600b58286802d6017200b5801e802d6055a00b5839b802d6062a00b58180802d6014200b580a1802d6127a00b5817a802d60f0e00b5838d802d6022a00b58051802d606f200b58307802d601ca00b5803d802d6101600b582ab802d605f200b5827a80422010b00150042c00dc010b05fd0042c284c010b09ff0042c113c010b05030042c145c010b050b0042c019c010b04a10042c197c010b065b0042c13fc010b05010042c126c010b08b30042c1914010b00110042c0144010b01230042c17dc010b015f0042c0474010b004f0042c2614010b09f30042c27a4010b00bb0042c1434010b00b90042c00f4010b02ad0042c1cdc010b03150042c05fc010b0a510042c1124010b063f0042c18cc010b03290042c1614010b01b10042c0734010b01d70042c077c010b01e10042c0284010b004b0042c050c010b07f90042c1fec010b072f0042c028c010b00af0042c0454010b04910042c124c010b00e50042c14a4010b060f0042c22d4010b02f90042c1e84010b01f10042c02140c55006780288019e0a2e0067800a8019e0246006782fb8019e02be0067801b8019e0bfa006785098019e009e006784ff8019e089e0067805d8019e0a1a006782818019e0a160067805c8019e007a006781568019e00220067839b8019e02fe006781808019e0a2a006782848019e0a1e006782838019e0c8e0067824e8019e0cbe0067832d8019e00ce00b58194802d60b0a00b580d2802d6016a00c180e58030603be00c180508030613ca00c180258030605ea00c18397803060e3600c180518030601ca00c1803d8030605f200c180848030609e600c1827a80306041200c181bc8030611160344805ac019c016b0015005ac00dc016b05fd005ac284c016b09ff005ac113c016b0503005ac145c016b050b005ac1424016b0507005ac191c016b049d005ac197c016b065b005ac0144016b0123005ac17dc016b015f005ac013c016b00bb005ac00f4016b0011005ac1cdc016b0327005ac0c04016b07e3005ac1f94016b07b5005ac1edc016b00a1005ac077c016b0199005ac0274016b07eb005ac005c016b007b0202402760652009d85098027613fe009d82278027613d2009d82858027609fe009d82808027611c2009d837e8027610b206448033c005400cf00370033c17f400cf0a130033c27fc00cf044f0033c140c00cf05170033c142c00cf05090033c141c00cf06470033c127400cf065f0033c196c00cf00510033c048c00cf05f70033c057c00cf004f0033c27a400cf00bb0033c00f400cf00110033c1cdc00cf017f0033c0c9c00cf00610033c02e400cf04ff0033c140400cf01030033c017400cf009d0033c01b400cf0067005ac1fa4016b078f005ac1c6c016b07e3005ac0284016b0199005ac02d40183059f0060c09dc018309ed0060c1bf4018309870060c05c4018301830060c054c0c89) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xa51002ac112400ab063f002ac18cc00ab0629002ac1fdc00ab07fd002ac1c6c00ab00a3002ac02bc00ab01e5002ac005c00ab0019002ac0bf400ab05f9002ac17bc00ab0055005fc06dc017d00b5801b802d60bfa00b5827f802d60a0200b58033802d6093600b58459802d60c8a00b58008802d600a200b5828b802d6002a00b58091802d60bee) (ReplayFast.packedGroup 1 0xab08b3002ac191400ab047f002ac128c00ab09f3002ac057c00ab0011002ac0c0400ab))))
def a20 : List (Nat × Nat) := [(42,0x38199cc2740f207703ac1cc0d506783301900be057827811c05b02b013c07c021), (51,0x75835415e05a), (66,0xeb06a82bc0fe03e), (78,0x6730bf05c01f80f006a82000fe07203381780a0030), (90,0x160075835415e09e)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1344 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1344 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1344 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1344 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1344 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1344 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1344 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1344 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1344 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1344 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1344 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1344 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1344 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1344 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1344 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1344 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1344 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1344 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1344 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1344 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1344 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1344 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1344 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1344 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1344 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1344 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1344 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1344 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1344 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1344 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<1344 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<1344 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<1344 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<1344 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<1344 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<1344 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<1344 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<1344 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<1344 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<1344 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<1344 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<1344 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<1344 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<1344 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<1344 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<1344 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<1344 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<1344 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<1344 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<1344 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<1344 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<1344 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<1344 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<1344 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<1344 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<1344 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<1344 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<1344 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<1344 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<1344 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<1344 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 64, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<1344 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg62 : ∀ i : Fin 64, outRef (3968+i.val)%2≠0 → outRef (3968+i.val)/2<1344 ∧ newAt (outRef (3968+i.val)/2)=(3968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg63 : ∀ i : Fin 64, outRef (4032+i.val)%2≠0 → outRef (4032+i.val)/2<1344 ∧ newAt (outRef (4032+i.val)/2)=(4032+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg64 : ∀ i : Fin 64, outRef (4096+i.val)%2≠0 → outRef (4096+i.val)/2<1344 ∧ newAt (outRef (4096+i.val)/2)=(4096+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg65 : ∀ i : Fin 64, outRef (4160+i.val)%2≠0 → outRef (4160+i.val)/2<1344 ∧ newAt (outRef (4160+i.val)/2)=(4160+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg66 : ∀ i : Fin 64, outRef (4224+i.val)%2≠0 → outRef (4224+i.val)/2<1344 ∧ newAt (outRef (4224+i.val)/2)=(4224+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg67 : ∀ i : Fin 64, outRef (4288+i.val)%2≠0 → outRef (4288+i.val)/2<1344 ∧ newAt (outRef (4288+i.val)/2)=(4288+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg68 : ∀ i : Fin 64, outRef (4352+i.val)%2≠0 → outRef (4352+i.val)/2<1344 ∧ newAt (outRef (4352+i.val)/2)=(4352+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg69 : ∀ i : Fin 64, outRef (4416+i.val)%2≠0 → outRef (4416+i.val)/2<1344 ∧ newAt (outRef (4416+i.val)/2)=(4416+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg70 : ∀ i : Fin 64, outRef (4480+i.val)%2≠0 → outRef (4480+i.val)/2<1344 ∧ newAt (outRef (4480+i.val)/2)=(4480+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg71 : ∀ i : Fin 64, outRef (4544+i.val)%2≠0 → outRef (4544+i.val)/2<1344 ∧ newAt (outRef (4544+i.val)/2)=(4544+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg72 : ∀ i : Fin 64, outRef (4608+i.val)%2≠0 → outRef (4608+i.val)/2<1344 ∧ newAt (outRef (4608+i.val)/2)=(4608+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg73 : ∀ i : Fin 64, outRef (4672+i.val)%2≠0 → outRef (4672+i.val)/2<1344 ∧ newAt (outRef (4672+i.val)/2)=(4672+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg74 : ∀ i : Fin 64, outRef (4736+i.val)%2≠0 → outRef (4736+i.val)/2<1344 ∧ newAt (outRef (4736+i.val)/2)=(4736+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg75 : ∀ i : Fin 64, outRef (4800+i.val)%2≠0 → outRef (4800+i.val)/2<1344 ∧ newAt (outRef (4800+i.val)/2)=(4800+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg76 : ∀ i : Fin 64, outRef (4864+i.val)%2≠0 → outRef (4864+i.val)/2<1344 ∧ newAt (outRef (4864+i.val)/2)=(4864+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg77 : ∀ i : Fin 17, outRef (4928+i.val)%2≠0 → outRef (4928+i.val)/2<1344 ∧ newAt (outRef (4928+i.val)/2)=(4928+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<4945) : outRef i%2≠0 → outRef i/2<1344 ∧ newAt (outRef i/2)=i := by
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

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<4945 → wantedMask (newAt (0+i.val))=get4 s21 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<4945 → wantedMask (newAt (64+i.val))=get4 s21 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<4945 → wantedMask (newAt (128+i.val))=get4 s21 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<4945 → wantedMask (newAt (192+i.val))=get4 s21 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<4945 → wantedMask (newAt (256+i.val))=get4 s21 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<4945 → wantedMask (newAt (320+i.val))=get4 s21 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<4945 → wantedMask (newAt (384+i.val))=get4 s21 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<4945 → wantedMask (newAt (448+i.val))=get4 s21 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<4945 → wantedMask (newAt (512+i.val))=get4 s21 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<4945 → wantedMask (newAt (576+i.val))=get4 s21 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<4945 → wantedMask (newAt (640+i.val))=get4 s21 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<4945 → wantedMask (newAt (704+i.val))=get4 s21 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<4945 → wantedMask (newAt (768+i.val))=get4 s21 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<4945 → wantedMask (newAt (832+i.val))=get4 s21 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<4945 → wantedMask (newAt (896+i.val))=get4 s21 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<4945 → wantedMask (newAt (960+i.val))=get4 s21 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<4945 → wantedMask (newAt (1024+i.val))=get4 s21 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<4945 → wantedMask (newAt (1088+i.val))=get4 s21 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<4945 → wantedMask (newAt (1152+i.val))=get4 s21 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<4945 → wantedMask (newAt (1216+i.val))=get4 s21 (1216+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<4945 → wantedMask (newAt (1280+i.val))=get4 s21 (1280+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1344) : newAt i<4945 → wantedMask (newAt i)=get4 s21 i := by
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
    · by_cases he15_18 : i<1152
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

end C6NextNew
open Replay ReplayFast C6NextNew
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
