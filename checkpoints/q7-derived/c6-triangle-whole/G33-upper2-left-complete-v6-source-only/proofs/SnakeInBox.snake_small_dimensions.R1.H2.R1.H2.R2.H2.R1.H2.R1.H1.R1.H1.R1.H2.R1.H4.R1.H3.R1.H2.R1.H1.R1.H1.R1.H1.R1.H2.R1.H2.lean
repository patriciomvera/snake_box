import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
  let v : Nat := (if page < 10 then (if page < 5 then (if page < 2 then (if page < 1 then 0x67477806fc1701e3c16e05b478b05b078a05ac7891ddcf543d142ba13642cf0b08f44092825015f8213084857d084421015f057b083cf43064c4be06581b904b44ef057815d13ac4ea05684cd08bc18d061832a0c883210a442890a1c1f107b81ed06cc1b206c41460510143050013f else 0x28cc33308a0a2c05d41723ea0fa43e54f803dc4f663d68f4c3e8cf943e28f653d2c5631f8c56c15a85653e70f933e24f6f3d60f4a136c4df1374f4913084c5241c4252418f873df0f6d3d8cf563d202f31df42ff0be4f6c3d88f471db826f08887f4088421f08787f13d1819b1db019e) else (if page < 3 then 0x2ec49273f00fba3ebcfaa3e98fa03e60f8e3e0cf743d74f4f23a88e723988c823108c62a7ca9b21288562960bbe1f587db28907da288c7d92888baa3e94f973e34f823dccf4e1b746d91a8069c2a3c69d2a44a8e17c05ed17945ec1550553287c4161054a841040a483e58f5b0c5c331 else (if page < 4 then 0x1f0c7bd1efcccd32c4cae383067219b466a17005c33480d21363057833f4dba14f853d32acd9d32a4d9736283bc0f103c13470ce6338cce23314c9a325cc9604d0fc63f0cfbb3ec8fad3e6cf853ddcf522738fc53dd89b126c09a0267c9a42ca0fc43f04f50257caf925649582c1c95a else 0x71817d31f0c7a31e4c7831a4e8e3c38c4d3124c4430d8e7539e4efe3014bd82f54bd63944e503bb8b762dd4b743bccee43768dd836ccef82becac42b00ac12b08d7335c4ee03510aae2ac8cb6263c99138b8e2f252094a384c91e24609192468e67226c8a5384083a20d0d063410d03))) else (if page < 7 then (if page < 6 then 0x129448d1200462114c4460ed83b20ec03a20e683810dbc3600d64351048011d0464118043c0f803000a43aa0c8b3214c74316cc5530e0c1d2f80b9e2e0cb482ce4b2a2c68b0e2b3c9d727009a525c495b24a090a23f48d521647fc1f707961bb46b017c858613e84d510783360a6822a else 0x3094b622d7cb5c2d60adf262c987261897c2518944250494024e093024b0915244490c242c88e2220879219c86020747b11ea07651d8c7601d587451cfc73419706591958653191863c18c8618184c5b916e05b116945a21668597163453714d052c146c517144450714004b812d84b3) else (if page < 8 then 0x33a0ce532a8ca23270c99327c909308c79527e4bac1d78bb016145832c044d42b94adb2b644b01280b272c24ae42b601c4070ca19041c7371c7c7181c5c486112043a10e421708501f0058415f0514142035c09402444660834169056014803580a83fd0ff33fbcc5d30f8c3b30a4c28 else (if page < 9 then 0x10404b05287801cd8a152ebc0b202583353650e9637dce610cd0ded029811c1dfc0e61b686de0064e5f049c230304ce7a2324e7b360803333d8f202a7083120c0f1e257448f3c10e0a0004f1c3c68f1d3c6cf19368cda03ad0da23accda13be4eb23bdcefa289ced83b08d0933fccf1 else 0x10e0c203084ba22e8cc8131c8ff82bf4b1e3fc8a092538fe922ccfe81f18fe73f98fe53f90b7b2df0998248083e3fa801b009cede2828af007a82fa06a41a80a101ab098c2fd100440a00c09c200bcd930bf8d3800c4dfa37c84c637d00481b2ca883c88a891da08eb1da8af52a48071)))) else (if page < 15 then (if page < 12 then (if page < 11 then 0x1f447d010147d21f2c7c81f3cb7e3148c732664c1710203e510083df0fd440b37c0e8137f0e7e39fce6319fcbfd1b448bd2acc22d08b80280bd42f62a0caa41818c08300c2c30110a87303c42600247101c3c05d10b407e1e081a506841e8078c1df04dc138140c5c61720540150833b else 0x3058de33788dfe3994e9726689531a50b803804e663a60ea73c44f123cccf133cd0e0228d492221149231538921153c94f1a405501514548152c8b622dc8ba1a388b5373cdd13568dcb39c0e4c3790b783738de1358ce4d3cf0f3d3a1cf143794f351b088472100406211884e211054d) else (if page < 13 then 0x1ae49bb09548ed03a06b734c4d6619a066b228cdad39a4dae17605e025c0e1836b0e1d3878e1f39a8e6f36bcf3b3594d6735b0e1c38e45cb17506e61b9c6e81bb0e1938d4d6a392ce4a254469127546e923dc96826e0dd039ace6438e8e3b3748e3d36a0da93554d5e37ecdfd3060b7d else (if page < 14 then 0xb64c5e00e86fc2674bf42a8458c0b7867d1758d7a3b886630944089198802d08cc252094caa000b0258271c21c0bf083c1740ef1393cc0e3c28c0231a08e32eac8e81e9471411a08e901482cc21c456b1b3c24331b83db21040392cec3000a883ed275829d01542a735d0c8a1064851 else 0x1df815204b83261190ab5266c8c1065c02a32e48b117107e406f07e212eca34173c2d220ccd4f067c4bd0c18e890c68cd41a84c2c0b5c2e20b8c2d80fe0ee9345cd3e01b0e360f987692704ff52d942d11d9ccc3150c54913602da1aa41651b7ccd5017cca31afcd5928984211a54c70))) else (if page < 17 then (if page < 16 then 0x3140543500869180cd4a19e806017d88aa3520715352cd800450c9135fc9021e20c921e147843238e840fb005c0be0cda07e8d350c90e531ac46983454a941a9c83236d87cd1bc82a92350c192d686831ca44042250c830dd43373150c4f0f3c03e1a0491d3558c8c23bc4671df0790 else 0x2f88700354ca0e2b4460134ac05a371c66519c006a107c8b2247c7161f1492b216c94d265cff11814ad4194463135ecd8436944c71320dc92cbcd852cc82ca26cccd6300420139f45d127982153a0c7cc1f04551311c9cb12f06eb19d42323a4401a35186962a98d5b26d00430a90deb) else (if page < 18 then 0x16c85818a8d2e015c83f17cc83720e00640100bd000a4ace0188acd11947131a782491bd87ff108867e018c8f00cb0e7627507d82bf0c503698aca15a4b1b337882f335ccd82fc4cdf29fc67739f0c0a2ba8c4c0af8cf73a8cc883c7cd640838d870fcc3fa07e06c435e46251884d86 else (if page < 19 then 0x2d5864f11c46ef3138c1a33acd6b0f406021be4d5f181066404f41c80070bf0048cd1a0390ddf34f4607272019025dc0e5061018819846690308ca035743bb19bc126192067609a43010c942ee1f386fe210c3383374d423b747d3220c3962be87c21ae0c6519ec0730c202e72f74857 else 0x3fe40e303480c403208551aa00511bcc6f430786ff1c486821c443f100c8bf61a8c68b1abc85008746f711c8ddc106ccf416282ad1a28c5c)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 10 then (if page < 5 then (if page < 2 then (if page < 1 then 0x3d48f523d48f523d48b9018fcf5222c8f523d48f523d48f523d48f5212acf523d48f523d48f5206c8f521c9cf523d48c3d3d48f520178da23d48c433d486a02f9c7ed3d48f523d48f523d48f523d48f5220e8f522f280011770774000073418e029018747fe18e49621f9cbb939e87ff else 0x3d4801d3d4803b3d48f523738f523d48f523d4803a3714f5210ecf522ef8f523d48f523d48f523d48f523d48f520518f52296cf523d482b03d48f523d4871a3d48f523d48f523d48f523d48f523d48f523d48f523d48f522384f523d48f523d48f523d48d293d48f523d481893d48f52) else (if page < 3 then 0x193cf523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d4803d3d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f521f90f521ff4f523d48f523d48f523d48f523d48f52 else (if page < 4 then 0x3d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f52135cf523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d487f6191cf523d48f523d48c5b0114065 else 0x3d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d486ae3d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f52))) else (if page < 7 then (if page < 6 then 0x3d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d486c73d484eb2b84f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f52 else 0x3d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f52) else (if page < 8 then 0x3d48f523d48f523d48f523d48f523d48cbd3d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f5218ccf521864f523d48f523d48f521aa0f523d48f523d48f523d48f523d48f52 else (if page < 9 then 0x3d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f52 else 0x3d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f52)))) else (if page < 15 then (if page < 12 then (if page < 11 then 0x3d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f52 else 0x3d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f52) else (if page < 13 then 0x3d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f52 else (if page < 14 then 0x3d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f52 else 0x3d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f52))) else (if page < 17 then (if page < 16 then 0x3d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f52 else 0x3d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f52) else (if page < 18 then 0x3d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f52 else (if page < 19 then 0x3d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f52 else 0xf523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f523d48f52)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 10 then (if page < 5 then (if page < 2 then (if page < 1 then (0x4a015006801c00c00520240046901c80a404ba4052027004e701b809c00f9c06e02f013ee02f013801f380a404e007ce037014809f7014809c00f9c05e029013de029013801f701780a404fa80b40520258f84663e1118f027807c02000f806802c00e8f02780bc03e010007c0340168f02780bc03e010007c03400e8f02780bc03e010007c02c00e8e84463809c01e008003a01a00a00323809c02e00f004001d00d0032d80ec03e01bb601f00d802fb00f806c0176c07601d00ddb00e806c017d807403600bb601f00e806fb00f8074037f00e806c01719088c60130038010006402c01400446013005801c008003201600a46013005801c00800320160045901080640131604b015806c01e00b804800d5c06e01f00bd700f805c00fb807c02e007ae01f00c805f700f806402ff00c805c00fa80740320158802400a0030010004401c00c8802400a0030010004401c0088802400a003001000440180089e02f00f803e780bc02200f9e01f008803e680b403a00d9a02d0088036d00e804401b6807401a00bb402200d005f402200d005c9014804401324032011004d20190088026480a401200792019004801e900c802400f48044012007c8044012007,0xdfb0d970d690d3b0d0d0cdf0cb20c840c560c290bfb0bce0ba10b740b5e0b480ae40a800a1c09b809a2093e08da08ac087e0851082307f507c8079a076d0741072b06c7066305ff05d1056d053f051104e404b60489045d043003cc0368030402d602a8027a024c021e01f101c40197016b013d010f00e200b400860059002c0000) else (0x19e05f027812f3c0a204f007db027812c0176c09e04d025e7027811c00f3c092047003d042774109bd0425f41094d0423f4108ed0423341088cec26f3b097cec25b3b08ecec2233a05d00f807803b01900a80353a05d01e807c03c01d80c80553a05d01e807c03c01d80c80353a05d01e807c03c01d80a80353a05d01e807c03b01900a80353709acdc25f37096cdc23f3708ccdc2233605b00f8070037019009802d3605b01d807c03801b80c802d3605b01d807c03801b809802d35088cd016803c01c00d406402400a4d016807401e00e006a02400a7501c80d40673205901c80740360198088025d80dc06a0339784b65e12997847e5e11d9784665e1119702b807c03001780a804c00e9702b80dc03e01800bc0540269702b80dc03e01800bc05400e9702b80dc03e01800bc04c00e96847e5a11d968446580ac03600f006002d0150092580ac03600f006002d0150033580bc05600bd603b01780afb01780ac017d80b405600bbc05a02b005f602f01680ae521119402a007003001480980480089402a00d003801800a404c0249402a00d003801800a404c008,0xce50cb60c870c590c2b0bfd0bcf0bb90ba30b8d0b770b610b4b0b350b1f0b090af30add0ac70ab10a4d09e90985092108bd08a70891087b0865084f083907d50771070d06f70693062f0601059d0570055a0544052e0518050204ec0488042403c0035c03460330031a02b60252022401f601c9019c016f0142012c00c800640000)) else (if page < 3 then (0x1fc0f2077033fd03c81d406b710b0dc429f710a0dc42777109bdc426b71097dc425b71094dc423f7108cdc42237007802000e206e03601400617007802000e206e03401400617007802000e206c0340140061fc0de04f017ef033813c05fc40de04f017ff03881bc09fc40de067027f1036813405bf40e206d016f103681ac09bf40e206d035f10348124053e40e2069014f903881a4093e40d2067014f9034819c093c40d2067014f1034819c093e40e2069033d8426f61097d8425b61094d8423f61088d801c008003081780b80500105801c008003081780b00500107f02f813c03f7c0b604f00fff02f816c09f840be04f00fff030817c09f840be05b027fd030817403bf40ba05b00edd02d813403b840ba05b00ef902c8124033840b204900cf90308164093c40a204f008e1028813c023c40c2051027d10278124023c40a204f026d3c25f4f08cd380dc05e028013c09404600767813c08e00f,0xae50ab70a890a730a5d0a470a310a1b0a0509ef09d909c309ad09970981091d08b90855082707f907cb079d076f0741071306e506b70689065b062d05ff05d105a3057505470531051b050504ef04d904c3045f03fb03cd039f03710343031502e702b9028b025d022f020101d301a501770149011b00ed00bf00a90093002f0000) else (if page < 4 then (0xe805c02c01520a605200a3a01700a90530290110028e805c02c01520a404400a2e41520a7044db82bc14e087af054829c10f6e0af054829f7817c0a004f826812c01ede05f028013e09a047007b7817c0a004f825811c01ebc05002741340940460073701780a004e826811801cdd04e825411bba09d04d82377413a09b04aed02e813809b04902280357609f04d822eec13e09d04dec02e014009904b0250031b00b8050026412c08800c6b82dc12e087d705b827c12fae09f04b821f5c13e09904bda8274132095b0050024411c08c0440043401600a00488238118010d0058028012208e0440042b413a091046d6827411a08bad04882341173a091046822ea4132091044d48264112087a9048822410f32091044821f1814c096047022010e006bf85c6fe161bf853efe141bf84eefe12fbf84a6fe11fbf8446fc0fe04001fc0f407603700fafa171be847ef80fc04001f40f407402e00f2f80fc04001f40f406c02e00f3f81ec0b603bfa07b02d80eff81f40f603bfe07d03d816ef2171bc8586f2111bc03e010007903b01a00b0038bb03d80fc07803b81c80cc056fe07703380dfc81dc0ce037f2077033815ff81e40ee037,0xdac0d560d000caa0c7b0c4c0c1d0bee0b980b420aec0a960a400a1109e209b3095d092e08ff08a90853082407f507c607970768071206bc06660637060805d905aa057b054c051d04ee04980482046c04560440042a041403fe03e803d2036e0358034202de027a024c021e01f001c201ac01960180011c00b8008a005c002e0000) else (0x89004c3801e000ff07d03d81bc0be03f4001fe0fa077037817c07e8003fc1ec0ee06f02f80fdfe0fa07b03b81bc0be03f4001fa0f4076037017807cff07d836c177fe0fd07d836e000f907b03d01d00d803c4001f20f607a03a0170078f907b03d01d00d805c01e3f81f00f7079039816c076ff07b835c16ffe0f907b82dffc1f20f706bf883b81d80e806802c00e1fc0f007783a81cc0ae0377803bc1d40e606702b80ddfc0ef075039819c0ae0377f83bc19e0aff1077833c15ffe0f1077833e000e106f03701b00a00304001c20de06e03401400608003841bc0d806802800c10107083641a3c20df06b833ff41c20dd04ef083741b609de106c835c133f20e106c835fd81bc0d806b831812c056f0070034419c0cc0640143801a20ce0660320120050f006883381980c80480143c01c00d10660320120050f1068833c123c20d10678247c41c20d1067f703781a00cf065031811dde0cf063813f7c1a20cf027eb833c18e087be05e02ec1640aa04d00ebe817c0bc05d82a813403afb05d82cc157f60bd05d82aef81700b7059029812c036f605f02e016e0a604b00dbdc1720b7053fa02f01700b50590290069e80b805a82c814809401a7a02f016a0b20520250069e80bc05c02d414809401a5d82dc16a0b3be05802bc1540a604700bbb817c0b005782a811c02eef05782ac14fd80bc05802b41540a40167602f01600ad0520230059760af055822eec15a0ab045d782b415608b,0x10c410af109a10430fec0f950f3f0ee80eb90e8a0e330ddc0d860d300d010cd20ca30c4d0bf70ba10b4b0b1c0aed0abe0a670a1009b90989095a092b08fc08cd089e084807f2079c074606f006c106920663060d05de05af0580052a04d404a50476042003ca039b034502ef02990243021401be0168013900e3008d005e002f0000)))) else (if page < 7 then (if page < 6 then (0x1ca0e0030004f9416c036009f002b80c002e009f2827803c013e504e0070027ca09800c004ff81ca09003f0043e01ca09003c0043941200730087283801200600087282400aa010e5057024005c010e5048008c021ca09e0480078021ca09c0480070021ca0980480060021fc0e503f0017f01ca07c002fc03940f0005e50398017941c0060002f282e8074005e504e007000bca09000800178e0c6808207fc0fffa07dfb03dfc81e7dc0efe2071ef037f28197840c3be05fdd02eed816f640b3ae057d1028df80fef407b7603bb901cdb80ded406b66033b1018d780beb405b5602ba9014d3809e840433e01f9d00ecd806e5c02f2a01591008c7803e3401b1600b,0x80d07de07af07730744071506e606aa066e063f060305d405980569052d04f104b5048604570428040603d703a80379034a0334031e030902f402df02ca02b502a0028b02760261024c02370222020d01f801e301ce01b901a4018f017a01650150013b0126011100fc00e700d200bd00a80093007e00690054003f002a00150000) else (0xf807281e00e7fc0e507001f80c1f80e507001f00c1f00e507001e00c1ca0e00398183941c006002aff039417407e01d7c039417407801d7282e80e603ae507002e80c003afe07282d80fc036fc07282d80f8036f807282d80f0036e505b01cc06dca0e005b018006dca0b602a80db941740b601d00dbf81ca0b403f00d3941c00b403000d3941740b401d00d39416c0b401b00d3f81ca0ae03f00bb9415c07301772838015c0600177282e815c03a0177282d815c0360177283801580600167283801500600147282e815003a0147f03940fc023fc07281f0047f00e503c008f941c0060011f282e8074023e505b00d8047ca0ae017008ff81ca09e03f007bf01ca09e03e007be01ca09e03c007b9413c07300f72838013c06000f7282780aa01ee505d027807401ee5054027805001ee504f008c03df00e504e01e0039ca09c0398073941c009c03000739416c09c01b00739415c09c01700739415009c01400739413802300e72827813801e00e7e039413007c00c7282600e6018e507002600c0018e5057026005c018e50560260058018e504c008c031ca09e04c0078031ca09c04c0070031fc0e503f004ff01ca07c009fc03940f0013,0xdc80d990d5d0d210ce50cb60c870c4b0c0f0be00ba40b680b2c0af00ac10a850a560a1a09de09a20966092a08ee08bf08830847080b07cf07930757072806f906ca069b066c063d060e05d20596055a052b04ef04c004840448041903dd03ae0372033602fa02be028f0253021701e801ac01700134010500c9008d005e002f0000)) else (if page < 8 then (0x2ac11a08b9b046822e9c12e087a7047821e9c11208797044821e2c10fcc067dc0e7dc0ce027d2067023f7034819f9808f9819fd816c037740b601bee05902bd500af502add02ad902af3009db009f302df302bf302ad702ad9024802688124013a40a2049aa005cc0475808e7011ca023cc027b009dc0275009cb00d802eb00d802f600d005c700b801e700b801e7004801ee009003ca005d002c80163009cc0171801e6007b003c6005980178b1c0f811bbf581a77f81f80e503f01f3f81f00e503f01e3f01f00e503e01e3f81ca07e039fe03940f8073,0x6ba0698067606540632061005ee05d905c505b10590056f054e053a0526050504e404c304af049b04870473045f044b04370423040f03fb03da03b9039803840371035e034b033803250313030102ef02ce02ae028f026e024e022e020f01fc01eb01da01c701b501a20190017f016c015a0142012a011200d6009a005e002f0000) else (if page < 9 then (0x155025c0ae03700f806002f01680a401c004aa804f017803c009100480140060029010004401c0079b01cc07c03801b809a5c0ae03700f806002f011f1c09e049fe06f033dd004c006000be005de04f007fb02f81700b7059025a000fd07d03d01d80bc8003841bc0d80680282000f107603a01a00b0be04f007ef835c13fc008003081780b805001800800220058003941b80bc03e00166c07601f00e006e0320134d007803801a80c800b6004001840bc0580280082c008003081780b80500105540050018009e20ee0728340161a701ca0058801400600200088038019e00e50384001f20e5070835c171d001ca06f02780be000f90728360171ca0e106f833c1252e05701c80dc06401f00ec06e030017808802400e0027282c015e0ad048822f6203978e067027df807282f016008b0167282f01600ad04580b34e19cc1cb7807c02000f207602a80e26c07601f00e006e013fe07e03ec1e40ea06d728297d41cbda0e5e9072f98397ac1cbce0e5f706b825f5c18e097f706b831f7c1ae097df06b831f641ae097f706c835f641ae0c7df06c835f6c1afd40da066032c11404ae5066f283272c15608bab04d822eac11e08b,0xda10d140cd50c640c1a0bc30ba00b7f0b4d0b3c0b1b0ad20a880a3e09f409d309b1093408ea0893084907f2079b0769072d070806b1068f0645060605c9058d04db0492047a0457040b03c2039d034602fc02b3029e02890274025f024a0235022001fe01dc01ba0198017601540132011000ee00d90090007b0066004400220000) else (0x57e2aa8248025da8e820f203974307901cba11c5c1d40e6035019ba003a81cc06a03376b07f01fbb583f00f9da8e87bb8d8a0d602b6ee36283680b5bb0d8b9cc1980c802601232402d806d920c4388015c02ec405f9bf00a80145f82e8dd02d4da82c0da62bff0237683800c1bbc1c0060c900ba01d62005a00d2fc02b00599c8c9355010c0060025540450028009c606769c0728130091b141fc0f203f01900b4056dc04a01f00c005e02d00d003801800b9701b807c030017809801d900a804c022410c008c804c02401120860046602b013808d04500332015009804802240112c01e00c005a0230064b80fe04f01f00c005e02a0075801c008003081780b804f0100046e008003f81c40d004f0180046aa04400a0030014808003a0110070012fc08003f81cc09e03eaa811002800c005a02000c804401c004f605f02e016e0a604b7802b810007103701b00a003e01800bc05400ede05f028013e09604755408802400a003001680a40400110070012000f107083701ae0a08003841b80d706382826807301e00e006a0148003c41c20d806b833c14155009e0110078013f81c008003f81e80dc06102f01700b003e01067306603200e2051027f3e075039b4e03940e2051027f400750398047a702e00f0066032010007d03c81c40dc050018554011eee36281680adbc0be04faa812e037013c07c03b01800bc05a004,0xfff0fcd0f9b0f760f2a0eeb0ec60ea10e890e570e250e0d0dce0da90d910d6c0d540d2f0d170cff0ce70ccf0c9d0c780c530c2e0c090bf10bbf0b8d0b770b450aec0a700a1909d00987093e08f508ab084707d6077206f206a8062805df054804ff0472042803de0394033d02fe0267021b01f601b7018500eb00d300a100800000))))) else (if page < 15 then (if page < 12 then (if page < 11 then (0x72037014f2035014e2029008f901c80a7101780a7101680a7880c405302079030c081f40f30207f03efd01e80ee040fa071c405e0118403a011c2021008c2019008c201f008f10188046000be05e02e01600a08082e6e41437a0b9bf05cdc82c70808403fe20ee076038419e0b003858010006102e016c0a004f01076b0bf03f41f60bb04001b80b604f017f1c19e04f88014005202000880380191002800bc0400110070032aa01b80bc050017808003e0110070030009e807803b01900bc05a0260074b807602f016809801d7c0a204f80039419e0b0038013ee8027804401e8003b81ca0b00384001ca0d005801c23c05e01f008003e01600755409701b80ce03e01800bc05a00e0026f028813e000ee07283400e1c80d406603201680ac054011004b901a80cc06401100480140060025ec0e406a03301900457703901a80cc0640117203201680ac05402601200240048b81c80b405602a004a6606402a0130090004b883980ec06e034019c08c026b883200d0058028012408c0088c83200d0058028012408c008b8822809402a00d003801800b97822809402a00d003801800b88822809402a00d003801800b8c821808c02600b00380100078f821808c02600b0038010007b5009c04c00700316a0afe09c00e5a604e0072d415fc130018b4c09800c57e0490240024010,0xf730f530f330f130ef20ed20eb20e910e6f0e4d0e2b0e0a0de80dc80da80d870d670d470d260cdc0cc60cb10c9c0c870c720c510bfb0b970b170af40a9d0a4609b90957090d08ec08a20870083307f6079f071f06fe06c1065205e30599054f04e00496044c03e80384032002bc025801f40190012c00ed00bb00960064003f0000) else (0x2040f2071bf05b827efc15e09fbf050df82c6fc17bfc07e03bfe03f01bff01f807e040fe061808286020b18082f6020bf8083c41c30107c8386020f9078c041fa0e18083f41e3e80bf05a82c81499e0cb027812fc80e406be80d405be80ec06bc80d4033c80dc06bc80dc033e4072037fc06e01ff203900cc201d00cc201f00ce10108067f01b80bff01d80bff80fc05ff80bc03fc406202fbd0568276f417609da104e82468413e09dbf05d82defc1760afbf05d827f841bc0d806802c40c1c20a104ef0828413fc20a1048ff82fc15f0107f83e6020ff07eff82fc1770107f8387fc17e09f8083fc1e34004000f80780380180083e80f405b880bc05b880b4023e80ec05b7007802000fa071037014005bc406202de4052019,0x8ce08ac088a08680853083e0829080807e707c607a4078e07780762074c0729070606e306c0069d06610632061105f105d105b10591057105500530050f04ef04cf04ae048e046e044d042d040c03ea03c803a6038403620340031e02d502b30291026f024d022a020701e501c201a0017d0126010500e500c500a5004100200000)) else (if page < 13 then (0x14003f81c407c03c01c00a40417e07f01fc0ec06e02f00f63809c02e00ec04001f00e8032e007903881b80d80670184d007603701a8016b810006e01f00f006e03001780a8052020ee05f02bc14c09104777033c17c0af05502478419e09f04d025811c01ee106782f813e096047007adc15e0aa054823805d720b504cdc82dc16b720b704cfa02d00efa03b00ec080e6c415a0a9b90548266e416a0a9b905b82a7e41720a9f905c82d7e41720b7f905c8266020fd07cd882a4123620ad048f882c4123e20b1054f882c415b0807c03b8404201dc4043c8087d010c08086c415e0a9b105782b6c415e091bf05b82bfc41620affc076037fc07601f8101ffe021fc063f80e7f01ede82d413b7a0bb05ade82c6f416a0adbd05d82b7f417a09dfd05e82b68413a099a104f826684132091a104f8246c41437a0a18103f81c6040e2061,0xa0d09a9095208ee0897085a07d00787073e06e8069206490627060505e305c305a3058e056c054a0528050604e404c204a0047e045b0439041703f503d303b103910370035d034a03370322030002de02bc029a0278025802380223021001fd01ea01d701b50193017e015c013a011800f600d400b20090006e0059004400220000) else (if page < 14 then (0x23c05e02d80ec04001f00773f07f03f01e407e03e57e08f02480bc03e01d80dc04001f0070012700ac04d0115f81fc08003f81b80bc05b01dc001ca0cf04881c3a11c5c1d40e603881bc09f0007283841ae0cf04e01f803c01cb883f810007f03701780b602000f803ac007103081700a004f010007e700ac04d0110077681740ab04e026c125de0d1067c041bc09f04b022c03d3807f03e81700b604f025008003a01a0065540e3835c09e004de05d828013e096045807aaa04400e2050027808002200c002440120071028008002200e0064e01e80c205e02e016c0a004a010007403400c9c03e81840b805b028013c04001d00d00338b83f81d40e603881bc09f55022005002780c00400110060013f81780b805b02500ec04001d0065f81fc08003f81e40ce05e01f4b80dc03e01800bc04c00bfe03f81e80e206e02f00bc04c00ebf010007f03f41e80ec075035c1600af05682900599202800ba05b02000700300100076000fd07a03b01c20de06d8342000f1072833c15f0007f83941c20cf0387f83f41e80ec070836e000e506782c00e10007e83d01d80db05e01f2e00f003c81c40dc06702800c3b597e0172071034819fb51cfc2e00f207802000e406e034014006192017203601469c2d383940453605b01d807c037013004fa085c01e40f004001c80dc06802800c2bf02400200048f02780bc02f010007c03400eee06782bc14009f048823810e04f01764809d02e806402f016806ac007103081700b605002780822005002780bc0400110067e83e81e80ec06e01f23805b0168074028011b801fc0e2050027813406002daa812e08f01b80bc030017808003e00e0025f81fc07f03981b80bd2e03f81b806002f015003a3c07f027807c0340110074700aa02d00e80472402e816c03f88014005202000c804401d55022005002780c005a01d008801220050016807402200e8003841bc0d80678247b583f81f0081b803c010007f03881b009e011fc04001f40e807103701a00b802d,0x16ea1693164715ba158b152714ea1491142013a2133e130212b91297124d11c31184112e10bb10570fc00f360edd0e6a0dfb0d970d400cd00c290bb60b520b150acb0a820a4509ee098a093e08b1087f084d07f60776074406e00663060a05a6054f050604bc045803cb0381032a02d302960264020d019a0150010600d400700000) else (0x2fc04b81ca0bf05b01b806e030017809af007801ee804b80dc03e01800bc04c012003580049024009e02f009003e3c05e01f008003e013b002000c205e02a8142fc08003f81b80b604f01ddf81fc08003f81e80c204f017cc02000e206e03401600a0049023008003201600457e08802400e204f018008001c00c00271c1ae087c400bb05680bae8027012401c9d01cc07c03c01d80abc00e206e03081780a004901800800133a02d80f807803b01900ab771a6c027bc09e04bba011e04f01780b604f017808804001dba011e04f017807602200e803bb015a0aa0520230059de0cf047ca015006801a80c005a0290046ee362804e5c0ae03700ec05e02d0077f83c41bc0db06782ee9c06e034817809e04a024803b30138090046822b771b140be04f00feee36281cf771b1423c05e01f00ec06e02000f803bf80fe07103081780ae05002780f803e00e8882000c205e02b814007c01f0077f02000fe06e02f016c07602000f803a000e206e028013c092030014807c023de0df067ee02ec14009d04d02335c18e0be050027c11da80cc06402d81300900220025f807282ec15e0adbf012c05600f004601d008f03079008efc0fe03f81e80e205e02780fba01c0f6283f81c007e03047813c05e01d807c03a00eafc092011f402e01600a905202227010005c01f00f006a03001000740340199b00f806e032013007c0333601f00dc06402600c805a9c11e03701780b6050027811807c02000f803af815c03f1e02f00dc04001f003d8010006102f0154041980ac048023411569813808700f806c0095e08f043f001c40c205e02c014007c03c01c00c0041bc0cf05f027c134091ce60d70670126e8027803c012c900ee05f02c011c08b01f807fa083f01ca07c,0x140e138e136e12fb12a21258120e11b7115310af102f100c0fda0fa80f5e0ee10e8a0e650e440dc40d5e0d150cf30c8f0c6a0c130bca0b660b2a0aeb0ac60a4609bc094b08ce0851082f07e6079d073b06fc06a3067e061a060205c3056c054704fe0474041d03c6032e030d02c30279023d01f101cf014500fc00ca009800320000)))) else (if page < 17 then (if page < 16 then (0x11c02e00f004001d002d841e009003881840a804f02600c005a02200e8044009fe0fa077033c17c0af04f823b2401f407a02eba00f2078838419e0be049008803d9e09f049023f5c19e0bb050027c03d7e02000fe07902b014009002780c004401d00264806b833c14003a011007b1003b819e0be05802a812402ecf049024411f740b4e022cf057824811fe40ba05a02cc125de0cf05781c000b3e09d04d821bc816c0b4059824bc81740b60598248065cc0b605702a014e026e605702a014e086e605b02b814e0860137302d81500a7043009a48114086fe07d83c81d40da05d7f03c816204f01680740237e07f02000fe07903701900bc05a02a013c09804801f00480092e03380f806002f013003b781b40a004f827012c092047022b3c15c04f01800bc05a02000f807401c00bbb04f827412c08eaa804f008803ffc1e20e5057e9c2d3839403f6004881c40c2056028013c09a01fe106782c012208e0467283800e206f030013ec007103081780b805000ff282c015a09d04600b3e41ca0e104cdc00f20710360140060029aaa0e5057024805c022aa81100280134060029010004401dd08e2e0e503881bc05fca0d70588274102071e5070035c16207e03c01839404601fe504881c40a203e01800bc05a023e50670144046011ee05d82c015e08e04580bb9419e0b004081ff941700b004c0240050010c400f1072833c1600920170048021ca0cf05802040f369c1f00e503c5802aa83941240900087402aa071825c0e501800bc05a01f0070013941c0090010807f1003941780b804a00d3941600a904c824720150090044821b4e05c01ca08003881b80d00309b02d807c03801b80980277e01ca0bf05b02b8050026bf00e505f80dc05e027,0x13ed13a312f1128e125c11e911ba117110d7107e10180fe90fc40f950f590f1d0eee0eb20e690e200de40d9b0d520d300ce70c910bc50b6e0afe0a740a380a0609d709a5093408eb08a2084b080207d3077c073006bd0671062805d205b00540050404ae0472041c03a9036d033b02ef0262022601da019e016200fc00a5004c0000) else (0x3a083c81d80cf05f81c80e169c1ca0da02d008a000f2070837019e092048e73079039819009c03301900ac0540246b102d01580a97401e40cf05f0280134092047008803de40cf05f027c12c092048823b941ae0ce05600b00440120024041c20de06d03601a00cc04e79033c17c0a004f826812408e00f4041e40cf04f826812401ee503501980c80540260120044004aaa09e01100780257e415c02ebf20b401a5a90115d105400a2e816c03a01b5a02b806802ec420b601b62105d00eb771ac6d3827804401ed620da02d0153841a20cf05001c003d7409e01d007bc81be0cf04f824bfc1e40df067824b841bc0dc06b03401900a004c4e026012a09200a5a026012a09200a7e03741b40cc04e7003741b40cc04e0173c81b40d60497e03801ba0da06601723c05701f007c03200ebe01f40f407403881b007900070837819e0ac04e0234115f20e506782c00e12e05701b807c03b01800bc01c00b8003e41ec0f407402e2c0080030816c09e04901000773812408f2c05601b0078030016806c017f80fb07903a81b40baf804001e40ec07103701600a003801800a6fc03a01700b005302200516004001840bc0500248067b584001ec0e806c02e00f1dac2fc0fe04001e80dc05e01f6b1009ff03c010007f03c81c40dc06702f0140043e40cf058827c13401ee206102f01700a004f010004401c00cff07e8394177550100071036014009e03b01780180093e092048823f2404041dc09204700fc03fcc0d6067832018e086027c0017c0bb05c02c013a091be02000fa07303600f2aa04b815c06e01b80c005e02d0070012aa044012004f02480c004001d008803a000ff07b03b819e09f,0x133a12e112a2124b11cb1199111910b610530fef0f7f0f280eb80e790e540e2f0e170df20dc30d940d6f0d4a0d320d000cce0c850c560c1a0bde0b7b0b3f0b030ac70a7e0a4f0a0609bc0965090108c50854080a07a60785072106d8064e05f5059e054504df04c7043d03f40378034902c9029a024101eb0194014a00ca004a0000)) else (if page < 18 then (0x5d0088027012005002780c005a0220090013a119cc2e00e504001c405bca09e04e826406801ed005802741320910476732aa04401ca09002800c005a0200088013941b602cce6554078039416009e04e02400dc05001800b004001ee505e02c015a09c04800b39415a09d04880b2d3039415a02c010807c0095f81ca0bc05802b412006e02800f805e02c01000380090007f039415c0ad03801babf02400dc05001f00bc0540200070030009c081ca0b0028d540a7047813c06e02f015c0a004f01f008003e004ce60e505801479417408003f81e807c03c01d807c0275541fc0e503f008b6283f81e406402f813c03f1c07282700780200098032aa839417403a0117f03c01ca0af05682a811406e01700b2e805041e00cf05682a013c08d04501c409e03b01800a804402000f804ae815f81ca0b0056823811002c010807eaa05c413c06e02b814009e03e010007c0099cc2e00f007281f40e406e018554027807c01ffe0f9072838416fd08ce617007282000f207102800fee00f004001e40e206e02800a73983941ac056e820f807281e3801b20d606402633983940c2051fe05d02000fe07a037017807c03c01d80a8035ca0e003f817c0b5d40ba05602ac115ca0ba05882b411808a0166602c413808d04566028413e08d04572833c17c0b004f8234114070ea05d02b815608ae50275d0072827803df20f60728384171ca0cf05e81c33983940abdac2000f607283600f11e02f00bc04001f00b003b7815e09f04e82681170007f83e81ec0de05f6ef072833c13a091040e9a072f0834019e0af055829c12388019e0ae02780bc05a02000f80680172710027813405a02000f8046000e206e028013c09a02d00f8046f014007c03b01800b403e011007002f800e206e030817809204701800828413e09504957027805c01ef206782f815c09d049023805c01eff079037c1ae092,0x158b14fe14a5145c14131386136412b0125a121e11c5111110ba102d0ffb0f540f220ea50e660e0d0db60d770cfa0c120b920b050a9f0a6d0a3109be095a092808f608ba088807f107b50779072306e706ab0648060c05f705c50589055a053504e90492044903ff03b3039b034502c502bd026601f6017a010a00db00ac003c0000) else (if page < 19 then (0x37784001ca0cf05781f80f807803901839419e09f048822c0e001e9d02e807c03c01d80a80275541ca0a8014008aaa83e01ca078ff07703941c00de06782f8160081038e802c013a091047022fc41ca0cf0578246c0039419c090008555072833813a08e011007aaa83940980480116b831c15e09f048d55072827804401ede05d827c12c091047007ad304bc2000e50678280122086040816805e026010007c01c008003d7e08f039419e0b005702400e005a01800bc04001f007002afc16981ca0cf038002400e004e50678244110070ae002f282b415408cfc07803941ae0ac037019c060005f206782dc14009ff206f02dc14009f0475d0079033c1760a0011007afc0fe03f81d80e206e02f00faa00fe071037019c06002f014809001c008bd01f00f607203501680757e02580ac03e81c4060005afc11004800c004001200700300115f822009002780c004001200600237813e096046822c03dbc09f04d025811c01ebc03b010007c03a005d0054828012208e043ff83c818e0a004f82474018e0b0050024410e010f206782ec14009f047007b39839400be40e1068033c1620a004f818003de40de06782f813e09d00f5f809602b007603001500900192e05701c40dc03e01780a801d5c04f011007c02400fc900fd07283841a00cf056026012c09102f00b804400edde170072836c0e206e03380c0053ca09003881440457003e81c40dc06801800b6bf03401980b005602381140880090043a815c0ac055822bb817c0b0057829811dca0db06764805f02ec14c09601c80a7b81ca0b0057829811c0700176ef058024411c088038814409e010e506d82040e2056bf00e505c0298110028f004001e40e206e03600f80780300148083a083941b60b103e72836c03d920afc13a09702e80dc04f01800bc05a004bf212e05701b807602d00774007282000e206e030815c05a0200077f039415c071037dfc1ca0cf05d02b810007d03901c40dc02d,0x166215e2158c153514f614c4144713fe13c21383132a12eb12af1270121a113f107e10180fdc0fc70f980f280eec0ea30e4a0de60d5c0d050cac0c390bc60b7d0b340aec0aa30a5a0a0409ae0989091908c3085d07f907b006fc0689064d05f60576053a04f104cf0476041303a003640318028e024f022d01a0014700c7008b0000) else (0x7283701b60bb03e00163a0e505d816805a005bf039419e07002d007c00bca05b016808003a005e5016807800bca06b016e730b003941c008003e81780a001fbe04001fe0e5070833c17609003f01f40e206c01e00b804401000272833c0f80710370144060022e506782040e206e02880c0045d041ca0bb03f01f00e55541ca071028808aaa8394176081038808aaa84401ca0b105780b404401faaa0e507003781ae0cf05802bc102071011555088039405a029011008003e011aa811007282a012005001800b404001100700139419e0a10385f80fe07d03d01b809e01f8804001f80f1072833c0f802d00fdf81fc0fc072833c0f807a037007ee00f007282000fa06e02800b79417407103701b00d605b02800f007602a005d5508003e81ca0cf01f80ec0453a05d01e807803b015004e000fd07d039413b9ccafc1000728144023a00cf058027412208be5070033c17c06000f0072aa04401ca0b805802400a002d010004401d5502200e505d02400a003a01800b403fdac1ca0db06782bc0fc07c,0xc1b0bd20b880b310ae80ab90a970a24094b08e80885083907fa07ae074806bb064805ae057f052804b7044603e2034b02e5028e0251020501bc016600d900590000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1248 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<4089 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank) i else 0x2018000000080000000000000010000000000000000000000000000020
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<4090 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<4090 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<4090 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<4090 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<4090 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<4090 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<4090 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<4090 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<4090 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<4090 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<4090 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<4090 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<4090 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<4090 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<4090 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<4090 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<4090 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<4090 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<4090 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 32, refAt (1216+i.val)<4090 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1248) : refAt i<4090 ∧ rawSeed i=rootMask (refAt i) := by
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
theorem seedOk (f : Nat → Bool) (h : ∀ j<4090, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1248) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<4090, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1248
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x38d016ec0e3c05bb0423016ec108405bb04f9016ec137405bb04e1016ec139405bb04cb016ec18f405bb063b016ec18dc05bb0625016ec22ac05bb0409016ec21f405bb0129016ec03ec05bb0051016ec102c05bb022f016ec0afc05bb04bf016ec219405bb0971016ec095c05bb044b016ec13d405bb08fd016ec050405bb01b5016ec05ac05bb094f016ec0fb4010102db826e80b6e09c202db827280b6e099602db831e80b6e0c6e02db831280b6e04d602db845580b6e084602db821080b6e0bd202db831880b6e0c9602db837a80b6e10ca02db842f80b6e0de602db847e80b6e02de047e816cc1ac405b3038b016cc215405b3038d016cc0e3c05b308ab016cc109405b30423016cc108405b304c5016cc246c05b3043b016cc21f405b304f9016cc0f4409f502d5844880b5604d602d584da80b56115602d5844b80b56084a02d5821180b56084202d5826b80b560a0602d5816980b56098a02d5848d80b56087602d5841e80b560dc202d5827f80b5607aa02d583af80b5609f602d581c680b5609f2038e8169c224405a704250169c1fac05a704430169c08cc05a708f90169c17a405a705a50169c21ec05a702430169c09141079026b8448809ae136a026b8455809ae084a026b8211809ae0842026b84ad809ae089e026b816c809ae126a026b81c5809ae09f6026b8265809ae10aa026b8272809ae071a026b8270809ae071e026b826e809ae09f2026b821d809ae098a026b83f3809ae136e026b813580b4e0c8202d382af80b4e0a9e02d382e080b4e05a602d5816880b5609a602d5823880b560c6202d58119823e204d708910135c26dc04d703930135c24d404d704cb0135c139404d704e10135c137404d707e90135c135c04d7046f0135c0e4404d7039f0135c0e8404d7029b0135c22ac04d702d50135c0b4c04d702db0135c160c04d7026b016ec17ac05bb0605016ec168c05bb05af016ec0b5c05bb0925016ec140405bb0947016ec180405bb0125016ec117c05bb0099016ec0adc05bb0949022e409ae1156026b8210809ae0846026b8212809ae05b2026b827d809ae089e026b81c5809ae10aa026b81c6809ae071e026b816d809ae0de6026b82c1809ae0582026b816a809ae05a6026b84db809ae136a026b827c809ae0876026b8262809ae0726026b849a809ae0996026b8272809ae09c2026b826e809ae0fd2026b826b809ae0e52026b8237809ae0786026b81c8809ae073e026b81d0809ae0856026b8214809ae0bbe026b84d7809ae05ba026b8309809ae04d603a384a380e8e026203a380b280e8e0d7203a3846080e8e0c9a03a3835d80e8e04e603a3842880e8e056e03a3812380e8e0d4602d68135c224404d702dd0135c184c04d703930135c22ac04d7043b0135c131404d704210135c108c04d704250135c0b6404d704fb0135c113c04d7038b0135c215404d7038d0135c0e3c04d706f30135c26bc04d702c10135c256c04d707e70135c24d404d704cb0135c139404d704e10135c137404d707e90135c1ca404d704fd0135c0e8c04d7039f0135c10ac04d704290135c109c04d706310135c226404d7007f0135c1b9c04d702330135c0b5c04d706790135c1ae404d701610135c230404d706b70135c193404d706bb0135c111404d7026b03f1c104c107906798448819e6115606798092819e605ba06798210819e6084606798212819e605b20679827d819e6089e067981c5819e610aa067981c6819e6071e06798379819e60e520679827e819e6126a06798265819e6085606798214819e6036a067980bd819e60f6e0679815b819e608ba0679834f819e6101a067982cc819e6058e081c803fc224400ff02c1003fc262400ff08f9003fc1f4c00ff0503003fc24f400ff04df003fc050400ff0581003fc058400ff016b003f4177e112205df84558177e084205df82118177e084a05df816c8177e09f605df82278177e071605df842a8177e071a05df81c78177e05b605df83798177e0b0605df81608177e05aa05df81698177e12b605df84da8177e09f205df821d8177e098a05df83f38177e072605df849a8177e099605df82728177e09c205df826e8177e0fd205df826b8177e072205df81cf8177e074205df814d8177e059205df82b48177e129205df80a88177e12ae05df804c8177e02da05df80b18177e107a05df84a28177e124e05df81578177e0c6205df826f8177e131205df849e81f4a05b70891016dc26dc05b7095b016dc22ac05b70425016dc0b6405b704fb016dc108c05b70421016dc26d405b7044f016dc0e2c05b70855016dc0e3405b7038f016dc13e405b7043b016dc131405b707e7016dc24d405b704cb016dc139405b7029d016dc11bc05b70391016dc0e8405b7043d016dc0af405b7044b016dc1f8c05b706c3016dc18b405b707c1016dc114405b702cd016dc177c05b7080d016dc1e6405b702df016dc236c05b702af016dc0b6c0cf30589033cc11340cf301a5036740b56136e02d5845580b56084a02d5816c80b5609f602d5821180b56084202d584da80b56089e02d581c580b5610aa02d581c680b56071e02d5827c80b56087602d5826280b5612b602d581e180b560cc602d584dc80b5610a202d5843b80b560e2e02d5849f80b5605aa067984de819e60ffe0679815b819e6137e0679808f819e609a60679833c82706089609c182f181b0a0cf30891033cc113c0cf3038b033cc21540cf30663033cc26e40cf309b7033cc0f0c0cf30877033cc1c5c0cf3093f033cc0b540cf309bd033cc1ffc0cf30851033cc0adc0cf309bf033cc047c0cf304d3033cc22ac0cf30425033cc0b640cf304fb033cc108c0cf30421033cc26d40cf3038d033cc0e3c0cf304f9033cc10ec0cf304c5033cc0e4c0cf30935033cc132c0cf304e5033cc13840cf304dd033cc1fa40cf304d7033cc1ca40cf30391033cc0e7c0cf303a1033cc0a6c0cf30583033cc1bcc0cf30949033cc05440cf30099033cc05b40cf3067904e0c2514138308c104e0c178410f5) (ReplayFast.packedGroup 3 0x39380e781e32062702950189c01c4062706730189c18bc09cd02dd844880b760f4a02dd843080b760b8202dd82a780b76050e02dd814980b7604d602dd84da80b76115602dd821280b76080e02dd816a80b760d6202dd83f480b76071602dd842a80b76103602dd81c680b76071e02dd839480b7605b202dd83f580b76088602dd811980b7605a602dd818980b760a0a02dd827d80b7609fa02dd827f80b76119602dd816d80b760f7602dd80e480b76131202dd814180b7604fe02dd83e980b76098e02dd849c80b7605ba0393820680e4e048a0846816ec224405bb07a5016ec1fa405bb09b5016ec0b6405bb07eb016ec0a4c05bb07d3016ec24f405bb085f016ec1ac405bb038b016ec215405bb))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4210189c26d4062704f90189c10ec062704c50189c1fac0627063d0189c18ec062706370189c18940627026b0189c0abc062706e70189c08d40627044b0189c1bcc062701410189c05840627016f0189c05ac0627052f0189c020c06270313027140d6e09a6035b842a80d6e0716035b821a80d6e0996035b827280d6e06b60393830e80e4e0cd2) (ReplayFast.packedGroup 0 0x189c2244062702970189c1394062708ab0189c108c0627))))
def a0 : List (Nat × Nat) := [(63,0x5f82d3034019e0b0050027412208e04001c40dc06702800c0048008), (309,0x39405a005), (361,0x3941c20cf04e8264122060), (362,0x2d303941c209d048818005a018), (364,0x5a707283380d4022), (365,0x1d08e2e5d12aa039419e0b104880b404200e), (366,0x3941c209d04880b404201f), (393,0x3a11c5cc90554072834412202d014809004200e), (429,0x1ca0e004e82640c0034)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x39f827380e7e09a2039f82f280e7e0bea039f82fd80e7e0b26039f829c80e7e09c6039f848180e7e0fa2039f816080e7e00d2039f83bf80e7e0112039f823480e7e01c2039f80b780e7e0356039f83b280e7e09f6039f804180e7e071a039f847280e7e09da039f84ca80e7e0ee603888041c26d4010704230041c10840107038f0041c1ca4010704f90041c1c04010701410491400e6112200398212800e605ba00398485800e6107a0039831b800e6115600398214800e6084600398210800e611460039821a800e607160039842a800e610a2003981c6800e607a2003981c7800e60e520039827d800e609fa0039801c8020e08c2008384988020e0bca008382fa8020e0b260083843f8020e09ea0083836a8020e11fa008380938020e036a0392801cc109400730435001cc0e2c00730855001cc0e340073072d001cc0b7400730853001cc14dc00730083001cc13740073039f001c4020e1122008383f58020e08960083837a8020e046a008382f18020e11f2008382698020e0b7e0502801cc224400730435001cc0e2c00730855001cc0e340073038f001cc108c00730421001cc26d400730425001cc228c007302dd001cc242c00730851001cc0f44007304fb001cc13e400730729001cc13f4007308e1001cc1fac007301ef001cc18dc00730625001cc22ac007302c1001cc1bcc007308fd001cc06d4007303a3001cc00e4010704f50041c2074010708190041c0b1c010701930041c2304010707010041c1934131900398455800e604d60039821a800e607160039842a800e6071a003981c7800e6084600398210800e6136a00398212800e6114600398485800e610a2003981e8800e609f60039827c800e60e5a003984b3800e60de60039831b800e611fa003980b7800e6066600398442800e602d6003980a0800e610a600398470800e6052e0039831e800e60c760039812b800e600720083848e8020e0b2a0083814a8020e09a60083804180f0e0b7e03c3803380f0e11f603088199c18f4066706250199c11f40a5d00398448800e6084a00398424800e605960039814b800e612160039841e800e60c7a0039831d800e60c6e0039812b800e6123a0039813b800e6052a00398161800e604c200398041800e6010200398199800e600ce00398412800e611f60039801c8140a0747089101d1c1094074708a301d1c242c0747043501d1c0e2c0747085101d1c0f44074704fb01d1c18dc074708fd01d1c05bc074708ab01d1c10840747042301d1c21540747038d01d1c0e3c074706f301d1c1cb40747096701d1c26d4074704f901d1c20f40747063d01d1c18940747026b01d1c0ae40747046301d1c049c0747012101d1c14bc0747033701d1c0cbc0747088501d1c16540747068701d1c095c07470413013b40e7e084a039f821a80e7e0716039f842a80e7e071a039f839680e7e12ce039f845180e7e1216039f842880e7e07a2039f839480e7e09fa039f827d80e7e071e039f831b80e7e04d6039f845580e7e0852039f821180e7e0842039f82f280e7e0bea039f843f80e7e0de6039f847e80e7e02de039f80da80e7e073e03a3827a80e8e024e039281cfc18f4073f062501cfc1674073f059701cfc2194073f0481042640e4e07a20393821280e4e09fa0393831b80e4e0c4a0393821580e4e08520393827a80e4e103a0393816380e4e03260393823481c02065308910194c228c0653090b0194c10d40653038b0194c2144065303d10194c1094065308550194c0e34065307290194c13f4065304fb0194c0e3c0653083d0194c18dc065302930194c22ac065304290194c108c065304210194c1184065309370194c24c4065308570194c164c0653087f0194c13d4065306d50194c23f4065301270194c06d40ded01ef816e807be121601ef8149807be136a01ef8455807be084a01ef8211807be084201ef80f780ca609c20329827280ca609960329845180ca6086a032981c580ca610aa0329842880ca6071a032981e880ca6071e0329827d80ca609f20329821d80ca6098a0329819480e4e0c9603928194c2244065308ab0194c10d40653038b0194c21540653038d0194c0e3c065304230194c1084065309b50194c1094065308a30194c242c065308510194c0f44065304fb0194c13e40653043b0194c1314065307290194c13f40653072d0194c20f4065306370194c0a4c065304290194c217c0653032901cfc2544073f046101cfc24c4073f034701cfc164c073f087f01cfc13d4073f06d501cfc23f4073f012701cfc06d40ded0393844880e4e0fd60393814980e4e03de0393827080e4e09ca0393826580e4e086a039381c580e4e10aa0393821280e4e12160393841e80e4e085a0393821380e4e0842039383c580e4e03820393826980e4e0b7e0393818480e4e08c2039384a980e4e1262039382a980e4e0bf6039380fd80e4e03fe039380dd80e4e052a07d680e0c2244038307eb00e0c1eec0383023300e0c07040727093d03e9407be112201ef8212807be121601ef841e807be09ba01ef826f807be115201ef8325807be08c201ef8407807be12a601ef8189807be03de0393825080e4e03a607e08189c137c0627042d0189c109c062705530189c17ec062701ff0189c0a540f0502dd82a780b760b8202dd816e80c4e09a60313818880c4e10aa031381c580c4e086a0313826580c4e09ca0313827080c4e06260393826f80e4e0c96078a8189c22440627054f0189c0b74062705c10189c0c440627035b0189c22ac062702ff0189c1e94062704d30189c21540627038b0189c1ac4062704d70189c13fc062708cb0189c10f4062704eb0189c13540627038f0189c108c062704210189c26d4062704250189c0ddc062704fb0189c13e40627043b0189c1314062707eb0189c10d4062704cb0189c18f4062706370189c18940627026b0189c019c0627031301c9c23e4072705e901c9c18c40727064701c9c1bd40727035101c9c1234072706f301c9c05040727047f01c9c05bc02c1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x45d8230824c207db08ab01f6c056407db063d01f6c18dc07db062501f6c09ac07db042501f6c0cc407db02f901f6c0e8c07db070501f6c13ec07db047d01f6c137407db047f01f6c138407db016f01f6c139407db08fd026540f0e112203c3821280f0e121603c3841e80f0e115603c3816780f0e0ed603c3837080f0e082e03c3820e80f0e073e03a381938259a073f089101cfc203c073f07e104a0400e61122003980f7800e6084a0039816e800e612160039841e800e60c7a0039831c800e60c6e00398312800e6052600398455800e6087a00398215800e6085200398211800e60fd60039801c80e7e0996039f827280e7e09c2039f826e80e7e1152039f823080e7e12a6039f849b80e7e1262) (ReplayFast.packedGroup 2 0x3df089100f7c109403df090b00f7c20f403df042d00f7c10ac03df04e500f7c1fbc03df04e700f7c1a9403df02a100f7c02cc03df02190267400e6112200398135800e6084a0039816e800e612160039841e800e603de003981e1800e6098a003983f5800e6007203ed82f480fb60bee03ed831880fb60dea03ed844180fb607da))))
def a1 : List (Nat × Nat) := [(28,0xe504e824405a021), (65,0xe847030b803f01ca07103700c005a029), (224,0x38419e0b0054828013a091), (247,0xc9013a072833c1780ba05c02d814002f016808803c01a), (393,0x17e01ca0bf05b02c013e028), (404,0xce6621072833c13e09d04700b404201e), (409,0x55409701b80ce04f01780b4042004), (457,0xe8217e08003f81ca0bc03701780b6021), (463,0x37813e09d04b024410c01e), (465,0x2aa839413c01e), (481,0x38e0e504e824403c004)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1d1016ec1ecc05bb0243016ec250405bb0593016ec099c05bb07e1016ec08a4047d02db844880b6e084a02db848580b6e107a02db821e80b6e09d602db81c680b6e09aa02db842a80b6e088602db812180b6e071602db821a80b6e099602db827280b6e09c202db826e80b6e115202db83fa80b6e126202db80e880b6e128202db82a980b6e0bca02db80ed80b6e03c60250812cc224404b3026b012cc26d404b308ab012cc225c04b30425012cc108c04b30421012cc131404b3091b012cc0b6404b3043b012cc20f404b304d7012cc1b8404b304ff012cc0f5404b3075f012cc13ec04b3038d012cc13e4071d0249801c80926136a024980a28092604920259818c8096605b205068124c2244049308ab0124c26d4049300390124c0514049304c50124c10ec049304750124c1094049300730124c242c0493083d0124c0ac40493026b0124c0af4049305650124c0b9c049302eb0124c1bac10d10145844880516084a014580398051612160145841e8051605260145821580516085201458211805160812014580a2809260aca0249831f809260b86024981728092605da024981708092608c2024983fa80926126e024980e8809260486024983e480926094202498372809260bea024982c98092604a2024983e88092608d2084080a2c2244028b042500a2c01cc028b090b00a2c20f4028b063700a2c0a4c028b08ab00a2c10a4028b042300a2c1084028b031900a2c0c8c028b076700a2c141c028b031700a2c0b8c028b086100a2c13ec028b04dd00a2c1ac4028b087d00a2c1184028b07f500a2c158c028b056100a2c1424028b04e100a2c0e2c028b032100a2c142c028b04e500a2c2154028b01d100a2c1ecc028b024300a2c132c028b038d00a2c1f24028b04a100a2c1b94028b032500a2c0e3c028b072900a2c164c028b087f00a2c262c028b049700a2c1bc4028b04f900a2c1b54028b0127040c401ce0c82007382af80b8a00730891001cc18f40073063b001cc18dc00730625001cc0a4c0073026b001cc26d4007308ab001cc109400730423001cc108400730287001cc00e400e702490039c1e9400e706410039c153c00e705c10039c218400e703230039c0bdc00e707670039c141c00e703210039c142c00e705090039c13ec00e704dd0039c1ac400e702d90039c08cc00e707b30039c13fc00e704e10039c0e2c00e707eb0039c0c9400e708cb0039c139400e708550039c132c00e7038d0039c0e3c00e704f90039c0b6c00e7078b0039c072400e7031b0039c09fc00e701b90039c051400e704c90039c01cc04b30081012cc02bc04b3016b012cc1f2c04b308fd012cc219404b3097102254092611220249801c8092604d60249845580926084a024982048092612160249841e8092604b2024981d180926062e02498370809260c7e024982e180926098a024981978092606120249812480b76048603ec812cc224404b30425012cc242c04b3083d012cc00e404b30287012cc0a4c04b3042b012cc10a404b30423012cc108404b30409012cc101c04b30461012cc203c04b302dd012cc131404b302cf012cc1dac04b3041d012cc1cd404b30969012cc24ec04b307d3012cc259404b305e5012cc17d404b305f7012cc1f4404b30943012cc11a404b301cb012cc210404b302af012cc126c04b3023d012cc0b0404b30535012cc0afc04b102dd844880b76101e02dd821280b76121602dd841e80b7608c202dd801c80b76052602dd818880b760f9202dd84be80b76112202dd840780b76084a02dd848580b76107a02dd823080b76052602dd801c80b76062202dd825080b760bf602dd82fa80b76128202dd814680b760aa602dd83e480b76128602dd818780b760f7602dd816e80c7606a2031d831f80c72062308910188c10940623083d0188c1184062304090188c1054062301d10188c0fb4062303490188c0c84062305c3018840d260c7e034982df80c1a05bb0891016ec00e405bb030f016ec0a7405bb0349016ec109405bb080f016ec0a4c05bb0937016ec242c05bb083d016ec118405bb0953016ec10ac05bb0427016ec117405bb0415016ec107c05bb01d3016ec1f4c05bb0281016ec0b7408bf02c50134411761122045d801c81176061e045d814e811760692045d821281176101e045d814981176126e045d848581176107a045d82308117612a6045d821581176084e045d83e4811760502045d83728117605ba045d8222811760826082e81a4c22440693042501a4c0a4c0693080f01a4c242c0693083d01a4c11840693095301a4c10b40693042701a4c10840693045f01a4c1f24069303f301a4c250c0693045d01a4c1eec069301ff01a4c0c6c0693063f01a44117e1122045f82128117e0526045f84078117e107a045f82308117e12a6045f82168117e084e045f82108117e0812045f820a8117e03a6045f81f68117e08ba045f80ff8117e0636045f831f80d2208bb029503eb40fb6046603ed843781a1a061f08910187c1094061f080f0187c0a4c061f09370187c242c061f083d0187c1184061f09530187c00e4061f05510187c17a4061f05f70187c1864061f06310187c192c061f08170187c21cc061f028d0187c0784061f04150187c0744061f02810187c1a1c061f04450187c0c3c07db02dd01f6c0c6c07db063f01a440c3e061e03ed82e180c7205bb02c1016ec00e405bb063d016ec18e405bb0637016ec189405bb026b016ec26d405bb08ab016ec0af405bb0159016ec0b7407db097701f6c0fb408bb08c5022ec05bc08bb0175022ec11dc08bb08d7022ec022408bb074f022ec1d9408bb097b022ec028c08bb077d022ec01b40a4d03ed831e80fb60c4a03ed83d1826a205bb0891016ec22ac05bb0159016ec0b0405bb0425016ec242c05bb083d016ec0ac405bb063d016ec18dc05bb0625016ec0a4c05bb026b016ec102405bb0407016ec121c05bb047d016ec1be405bb047f016ec038405bb016f016ec07bc05bb04cb016ec13a405bb0491016ec052c02c1) (ReplayFast.packedGroup 3 0x2e3836a80b8e024e081880f1c224403c7003900f1c09ac03c704d700f1c1aac03c7056100f1c140c03c7055f00f1c092403c708fb00f1c0a4c03c7056300f1c0b6c03c7072900f1c1ecc03c708c100f1c109403c7090b00f1c20f403c7024300f1c110c03c7038f00f1c108c03c7042100f1c26d403c702dd00f1c13ec03c704f900f1c18dc03c708ab00f1c093403c7025100f1c213c03c702b700f1c091c03c706f300f1c04f403c7033500f1c05f40d0101db81218076e126201db80e88076e0cde01db82a98076e0bca01db80ed8078e03c60250816ec224405bb0425016ec242c05bb083d016ec0ac405bb0421016ec0fbc05bb0331016ec0ddc05bb0461016ec255405bb07f5016ec24c405bb))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1e3816d8078e0e5201e383d98078e118201e381c78078e084601e382108078e136a01e382128078e05ba01e3827d8078e09f201e384858078e0c6e01e384558078e05f201e381968078e0e0a01e3826e8078e09c201e382728078e099601e3821a8078e071601e384288078e03c602e382f480b8e0bc602e382ca80b8e11c202e3822580b8e066e) (ReplayFast.packedGroup 1 0x1e381498078e049201e3801c8078e04d601e3826b8078e0d5601e382af8078e0ac601e382b08078e0a06))))
def a2 : List (Nat × Nat) := [(28,0x72824405a021), (57,0xe504e024004201f), (162,0x1ca0cf04e02400d4021), (237,0xf207083781ae0cf050027c13a099047018003c018), (241,0x16981ca0e1067827805a021), (292,0x72827005a021), (300,0x72833805a022), (365,0x702072833c14009d04c818003c018), (366,0x72833c14009d04c81cc0c001e), (502,0x7083781b40d80678330138091)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb180ee802c60cda00b182ab802c60c0a00b184ce802c60c1a00b18443802c6063200b1826a802c6061600b183c6802c60cc600b18300802c60232071e804dc224401370055004dc0b9c01370589004dc006401370425004dc1cb40137038d004dc21540137038b004dc10d4013704cb004dc1394013704e1004dc1e9401370327004dc242c0137083d004dc11840137043d004dc13b401370421004dc108c0137048b004dc0f9c013703c1004dc0ef4013703bf004dc0a6c01370429004dc161c01370761004dc0384013700df004dc1cbc01370319004dc24c4013705fb004dc164c0137087f004dc0ce4013709030051401561122005583d280156064e0055800c801560fea00558212801560e5a005581c68015610aa005581c580156086a005582658015609ca005582708015609ba0055848580156107a0055823080156087a0055827680156084200558211801560916005581f3801560782005581de80156073a005581cc80156077e00558214801560c12005584a980156126e0055819d801560d1e0055819e801560b0e005583b08015601c20055807180156003600558439801560bf6005582c98015610fe0055819c801560b060055848181dea00370891000dc1094003707a5000dc242c0037083d000dc0c9c003703c1000dc0ef40037028b000dc07440037071b018540066112200198212800660e5a001981c68006610aa001981c5800660f4a001981938006612160019841e8006608c20019821e8006609da00198210800660846001982458006607ce0019827e800660072001981358006611560019826280066059e0019823a80066083a001982618006601f20019800c8006e05ce001b83048006e0786001b84078006e1276001b84b28006e0632001b827a8006e067a001b800d8015602360055809381b4200330891000cc10940033072d000cc0e3400330855000cc0e2c003308ab000cc131400330475000cc130c003307a5000cc242c0033083d000cc0b3c0033041d000cc10d4003304cb000cc1394003304e1000cc0c9c00330461000cc10f4003304ed000cc00e40033029b000cc1624003307a1000cc006400ab00b1002ac0c6400ab0663002ac046c00ab072f002ac026400ab009b002ac113400ab005500c1c0a140307028d04a0402c6112200b18212802c60e5a00b181c6802c610aa00b181c5802c6115600b1823a802c6098600b1800c802c60b1200b183d2802c6121600b1841e802c60ed600b183e9802c6059e00b1820e802c6086a00b18265802c609ca00b18270802c6064e00b18230802c6087a00b18276802c6078200b181dd802c6077e00b1814d802c60b5a00b183f0802c60dbe00b180f8802c6067a00b18156802c60b0e00b18497802c601be0760801cc2244007308ab001cc109400730293001cc18e40073063d001cc00e4016302490058c060c016303bd0058c1e940163072d0058c0c9c016302e70058c242c0163038d0058c158c016305610058c20f4016308550058c0c2c016304610058c0e2c016302db0058c0744016304c50058c11d40163076b0058c130c016307d30058c1f84016300190058c1b7c0163089d0058c2504016304b30058c0cf4016303390058c0a14016300b1029e4060e1122018381248060e00720183831d8060e0c6e018381498060e136a018382128060e0846018382108060e04b2018380f18060e0d62018383f48060e07160183826e8060e10aa018382708060e071a018382728060e071e018382658060e05ba018382af8060e0a9e018382e08060e0f1e018381778060e05c2018382218060e0f660183827d8060e05e20183827c8060e0336018382068060e048a018384618060e0e2e018380c1806460462019182ca8064604a2019183608064605660191847e80646027a019180c88062a0337089100cdc0964033701e300cdc1ac40337038b00cdc21540337038d00cdc0e3c0337042300cdc1084033709b500cdc10940337003900cdc0b740337055f00cdc0bbc033704fb00cdc13e40337078f00cdc110c033705c100cdc0b840337086100cdc13640337079300cdc153c033707e900cdc1374033704e100cdc1394033704cb00cdc1ca40337024900cdc18f40337063900cdc18dc0337029300cdc09ac033708ab00cdc20f40337087d00cdc090c0337012900cdc08c4033702cb00cdc16540337024d00cdc0944033706c100cdc0abc033702b700cdc091c033706f300cdc23f40337070100cdc05940337016f00cdc06840337015100cdc0ccc033709b100cdc066c05c7019704c1408c611220231812c808c603c602318358808c607160231842a808c6071a023181c7808c6084602318210808c6136a02318212808c600720231816e808c60abe02318177808c609f60231827c808c60b8202318170808c60f1e023183d9808c605e202318430808c609b2023183c9808c60fd20231826e808c609c202318272808c609960231831b808c60c4a02318135808c6115602318179808c608e602318367808c60356023180da808c606660231847e808c605d202318225808c604aa02318316808c604620450816ec224405bb0259016ec078c05bb07e9016ec137405bb04e1016ec139405bb04cb016ec092405bb0853016ec1fd4065101e384488078e049201e381478078e007201e3831c8078e052601e381358078e136a01e384558078e087a01e382128078e084601e382108078e09ae01e383558078e0abe01e382b18078e0ac201e384858078e0a0601e3816d8078e071e01e3816e8078e09f601e3827c8078e03c602e3819780b8e130e02e3826980b8e05fe02e381ad80b8e12aa02e383fa80b8e126e02e382fd80b8e0b2602e3827680b8e09fe02e381b180b8e06da02e381a880b8e06fa02e3824a80b8e016602e380cc80b8e00ee053e80f1c224403c7042500f1c00e403c7026b00f1c135c03c706ab00f1c157c03c7090b00f1c20f403c7056100f1c140c03c7056300f1c092403c7029300f1c110c03c701e30171c1fd403b5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x190058c1fd4016304250058c1cb40163038d0058c21540163038b0058c10d4016304cb0058c1394016304e10058c242c0163083d0058c11840163043d0058c13b4016300390058c0a6c016304eb0058c22ac016300b1006fc0ab401bf061f006fc189c01bf0931006fc128401bf066d006fc0c6401bf0607006fc135401bf072f006fc239401bf0119006fc048401bf0137022a402c6112200b183d2802c6064e00b1800c802c60fea00b18212802c6121600b1841e802c608c200b184a0802c6051a00b1802a802c605ce00b182c4802c60e5a00b181c6802c610aa00b181c5802c6086a00b18265802c609ca00b1821e802c609da00b1801c802c609d600b1804d802c6067a00b182d3802c60fe6) (ReplayFast.packedGroup 2 0x37e112200df819d8037e084a00df83968037e071a00df842a8037e071600df821a8037e099600df83d28037e121600df841e8037e064e00df83478037e0be200df82de8037e0fe600df81a28037e067200df82f58037e04ae08008058c2244016300550058c0b9c016307a50058c0c9c0163))))
def a3 : List (Nat × Nat) := [(12,0x72833805a023), (13,0x26c0e504b80f806e023), (28,0x39405a021), (42,0x72824405a023), (77,0xe501f00ec05a023), (88,0x72825805a023), (111,0x1ec0e506782d807e023)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4fd001ec00f400eb04f9003ac0e3c00eb038d003ac1d4400eb04ed003ac13fc00eb0527003ac1ccc00eb00f5003ac001c00eb00cb003ac031c00eb006f003ac060400eb04f5003ac03e400eb04e3003ac11f400eb00750287403e6112200f982c9803e6052200f98485803e60fea00f98212803e6084600f9812b803e6100200f983fd803e60b3208268037c138400df042d0037c109c00df00c10037c02fc00df00b30037c0a5400df006f007cc01d401f304cf007cc137c01f304e3007cc196401f3063500ff400f60032003d8270800f609ba003d83f4800f60a06003d82e5800f60072003d8135800f6030a003d807c800f6072e003d81d9800f60862003d8264800f6018e003d84b5800f6022e003c807cc224401f30185007cc006401f304e1007cc137401f307e9007cc140c01f305cb007cc135c01f30259007cc00e401f3026b007cc13fc01f304c9007cc01e401f300bf007cc03c401f300c7007cc032c01f304c3007cc0e2c01f30855007cc037c01f3058f007cc0a7c01f3058b007cc160c01f30589007cc1e64089500cb808b8032e000e003a802ac224400ab0425002ac0a4400ab090b002ac20f400ab01d3002ac074400ab041f002ac105400ab028b002ac0ac400ab0019002ac09ac00ab09b5002ac108c00ab0421002ac102400ab0407002ac228c00ab0435002ac0e2c00ab0855002ac206c00ab0851002ac0e3400ab03d1002ac0e3c00ab0729002ac13ec00ab04fd002ac13e400ab00b1002ac03e400ab06f9002ac0154019704e90065c1384019704dd0065c1fa4019707670065c135c019705030065c13fc019704c90065c001c019706630065403e6112200f9800c803e604b200f9821a803e6071600f9842a803e6071a00f98394803e6084a00f98451803e6052200f98485803e610a200f981e8803e609fa00f9806f803e6071e00f98211803e6084200f984da803e609f600f9827c803e60fa600f98425803e6115600f98214803e60fc200f98498803e6113a00f982c9803e610fe00f9827a803e6120600f9847e803e602fe00f98093803e6036a094e8073c224401cf02a103ee402c6114200b182ac802c20197082b0065c10d40197038b0065c2154019700190065c0964019700390065c101c019705c50065c050c019700df0065c045c0197003b0065c039c019705170065c163c0197029f04704015611220055821a8015607160055842a80156071a0055839480156084a00558451801560522005584858015610a2005581e88015609fa0055827d8015600360055841e8015603a6005583e980156083e0055820a8015603aa0055800c8015604b20055801c8015610b20055842b801560b0e0055804d8015601f2005580588015601be0055802a8032e12fa00cb82c18032e11fa00cb80bb8163a00ab0891002ac109400ab0291002ac242c00ab083d002ac105400ab041f002ac228c00ab0435002ac0e2c00ab0851002ac0f4400ab04fb002ac215400ab038d002ac1ca400ab04fd002ac006c00ab0857002ac161c00ab01d5002ac216400ab009b002ac03e400ab0409002ac101c00ab02b1002ac006400ab06f9002ac13a400ab00550065c07440197028b0065c0964019708ab0065c032c023702af008dc23840237010b008dc22f4023709330176403e6086a00f981c5803e610aa00f9800c803e604b200f9801c803e60aa200f982ac803e6114200f9835e803e601be00f982c1803e611fa00f980bb8163a019704350065c0e2c019708550065c0e34019707290065c026c0197038f0065c108c019704210065c26d4019704f90065c0064019702590065c02c4019701850065c037c019700cb007cc0a7c01f30575007cc16240f3500df81628037e059a00df82ff8037e0d0a00df82b88037e0d8204d28065c161c019704350065c0e2c0197081b0065c0064019702590065c00e40197026b0065c22ac0197042d0065c10ac0197058f0065c0394019700f10065c05dc019708ff0065c0304019708fd0065c1374019702a10065c02cc019708a50065c086410c500b18215802c6084e00b18134823020137042b004dc109c013702a7004dc17240137026904604015611220055800d8015610ae005582c380156084a005581488015612160055841e8015603aa0055842c80156086a005581c58015610aa005581c6801560e52005584518015610a2005581e88015609fa0055820f80156082a0055800c8015604b20055801c80156115600558213801560aae005582f5801560c0e005584ce801560b420055840f8015611c2005582c18015609a6005582e48015602260055809081c2a00370891000dc109400370291000dc242c0037083d000dc074c003707d3000dc1054003701d5000dc0ac400370019000dc09640037084b000dc00e4003709b5000dc22ac00370423000dc108400370409000dc101c003705a7000dc1fcc003701df000dc24c400370557000dc17ac00370605000dc2674003705a1000dc182400370887000dc1be400370445000dc0b0400370583000dc24940037001b002ac139400ab04cb002ac228c00ab0435002ac13a400ab038b002ac215400ab0851002ac0e3400ab04d3002ac0f4400ab038f002ac1ca400ab0601002ac048400ab04fb002ac1bcc00ab08c1002ac13e400ab08fd002ac1d8c00ab0889002ac04f400ab0113028c4006e1122001b800c8006e124a001b81548006e0072001b81358006e1156001b82128006e09c2001b83c68006e09ba001b81518006e0fd2001b83b38006e0fbe001b826b8006e044e001b83558006e0532001b81028006e002e001b82718006e003e001b80ac8239a00330891000cc0a6c00330425000cc1e940033072d000cc0c9c0033090b000cc0e340033083d000cc215400330461000cc0e2c00330435000cc132c003304e5000cc138400330019000dc0154003702e7000dc02c4003701d5000dc107c0037033b000dc037c0037009b000dc006c0197033d0065c032c01f305a7007cc24c401f30319007cc198c0e5d) (ReplayFast.packedGroup 3 0x855007ac1d4401eb038b007ac13fc01eb04c3007ac132401eb006f007ac031c019500758448801d60b960075800c801d6007200758135801d6136a0075815e801d6079a007581ea801d607ca007581f7801d607e200758434801d609fe00758060801d6022e00758264801d6018e00758003800ea007b0891001ec1094007b0291001ec242c007b083d001ec0754007b0055001ec132c007b04e7001ec0744007b0019001ec1394007b04e1001ec1374007b07e9001ec140c007b05cb001ec135c007b001b001ec1344007b0587001ec074c007b07d3001ec0a04007b041f001ec0a2c007b0259001ec00e4007b026b001ec26d4007b08ab001ec10f4007b02bd001ec108c007b0421001ec13ec007b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x291001ec242c007b083d001ec0754007b0055001ec132c007b04e7001ec0744007b0019001ec1394007b04e1001ec1374007b07e9001ec140c007b05cb001ec135c007b001b001ec1344007b01d3001ec0a2c007b0039001ec09ac007b09b5001ec10f4007b0423001ec1084007b0075001ec00f401eb0729007ac13dc01eb038d007ac061401eb) (ReplayFast.packedGroup 0 0x7b0891001ec1094007b))))
def a4 : List (Nat × Nat) := [(12,0x39405a023), (13,0x1ca0bb04f825c07c02d), (30,0x39413e09703c813007c02d), (42,0xce60e504f825c07c02d), (55,0x188026c0e505b01d807c03b01c00dc02c007), (77,0xe820f60728360072037), (88,0xed674107b03941b0078), (101,0x11804c01e4092038010006402c007), (111,0xed66ef072833c102079), (115,0x7902e816c0b3), (124,0x3fc1ec0e506782e815e09f)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5f50003c10ac000f04290003c1fd4000f00010003c1f14000f04230003c242c000f05930003c1f44000f04690003c17ec000f05f70003c1af4000f09030003c2504000f07e10003c09f4000f05ad0003c254c000f083d0003c0ac4000f08ab0003c001c006f03b5001bc00f4006f0365001bc0d84006f036b001bc0da4006f085d001bc00dc00ab0603002ac240400ab0773028f400f61122003d8003800f6076a003d800d800f60ba6003d800c800f604b2003d8212800f61096003d8148800f61262003d82f2800f60bee003d835e800f60b06003d82fd800f60b26003d8481800f60fea003d8000800f60f8a003d84a0800f6051a003d8430800f609b2003d801c800f61156003d801e8015609c2005584328015609ca0055842b801560996005580448015601660055821a8015601b2005581c58015601e6005580708015610aa005582c7801560e9e0055844c81de2007b0891001ec001c007b03b5001ec006c007b05d3001ec0064007b0259001ec1094007b084b001ec0a44007b0931001ec1794007b05f7001ec1af4007b0583001ec17ec007b0593001ec240c007b090b001ec20f4007b07f5001ec0004007b0941001ec1f84007b0229001ec09f4007b05ad001ec254c007b07c5001ec0a34007b0039001ec09ac007b04dd001ec0c4c007b07e9001ec019c007b04d7001ec13fc007b0453001ec00f400ab034f002ac0d5400ab00b3002ac023400ab067f002ac03cc01b1003d814b800f604fa003d8210800f60f02003d8366800f60fb6003d8057800f6036e003d813f8021200370891000dc006400370259000dc10940037084b000dc0a4400370931000dc1794003705f7000dc1af400370583000dc10ac0037042d000dc1fd4003705ad000dc254c00370001000dc1f14003700e7000dc1764003705fb000dc164c00370903000dc00e40037085b000dc0d6400370863000dc0d5c0037035d000dc161c00370089000dc0c4c00370603033a4001e11220007800c8001e04b2000782128001e1096000781488001e1262000782f28001e0bee0007835e8001e0b06000782158001e085a000783fa8001e0b5a000784a98001e0002000783e28001e01ce000782ec8001e0bf6000782c98001e1206000784a08001e051a000784308001e09b20007801c8001e1156000780038006e09c2001b84318006e10ca001b82728006e10b2001b842b8006e0ba6001b82658006e0166001b80448006e086a001b806c8006e0716001b80798006e01c2001b842a8006e1036001b82c78006e0e9e001b844c81de2000f08910003c0064000f02590003c1094000f084b0003c0a44000f09310003c1794000f05f70003c1af4000f05830003c10ac000f042d0003c1fd4000f05ad0003c254c000f00010003c1f14000f00e70003c1764000f05fb0003c164c000f09030003c2504000f028d0003c00e4000f03130003c001c0037085b000dc0d6400370357000dc0d7400370587000dc022400370603033a4001e0bca000782fa8001e0856000782148001e084a000782118001e1216000783e88001e08d20007800c8001e04b2000782fb8001e0d7a000784818001e0072000782e98001e000e001b81a98006e09c6001b81aa8006e09f6001b82728006e0c06001b833f8006e0996001b80bb823f2000f08910003c0064000f04dd0003c1fa4000f04d70003c1794000f02590003c17dc000f06bd0003c160c000f090b0003c09ac000f08ab0003c1094000f0007000dc132c003708a3000dc10d40037038b000dc21540037081b000dc21440037038d000dc13fc003703d1000dc11f4003704fb000dc11fc0037016f00414001e0bea000782a98001e00320007812c8001e09ce000782688001e03de000780598001e0f02000780718030a000308910000c1094000302910000c242c0003083d0000c0064000302590000c212c0003042d0000c10ac0003028b0000c0754000301d10000c074c000307d30000c006c000300e70000c0154000304cb0000c1394000304e70000c1344000304e10000c1374000307e90000c140c000305cb0000c0004000f07e10003c24c4000f089d0003c205c000f086b0003c164c000f05d90003c138c000f06bd0003c240c000f04cf0003c162c000f07810003c1dfc000f00b30003c033401850001844880006084a000181488000612160001841e8000603a60001820f80006082a000181588000600320001813580006085600018213800060df20001801e800060002000782648001e12ee00058136800160ab202688000c2244000304250000c0a440003090b0000c20f4000301d50000c006c000300e70000c0154000304cb0000c1394000301d10000c0064000304e10000c1374000307e90000c140c000307670000c01e4000304e70000c172c000304d70000c074c000307d30000c0a2c000302590000c1fd40003084b0000c00e40003026b0000c001c0003003f0000c09fc000300010002c0014016306ab0058c137c016306090058c192c016303130058c0734016303fd0384401e6085a00798215801e6051200798014801e6099e006f810b801be0aaa02148003c2244000f04250003c0a44000f090b0003c20f4000f02b10003c0064000f06f90003c00f4000f01d50003c0154000f04cb0003c139c000f01d10003c1394000f04e10003c1374000f07e90003c140c000f05cb0003c006c000f04d10003c074c000f041f0003c1054000f028b0003c26d4000f08ab0003c108c000f04210003c031c000f006f0003c0fbc000f00750003c1ca4000f04f70003c0e34000f00f70003c01e4000f01870003c0fa4000f08550003c001c0163038b0261401d6084a00758058813f2000f08910003c0064000f04e10003c1374000f07e90003c135c000f03970003c13fc000f02910003c242c000f04250003c0964000f084b0003c09ac000f08ab0003c1024000f04070003c001c00eb050f003ac03f400eb047d003ac1f0c00eb0517003ac138c00eb06ab003ac045400eb00f9003ac0fb406f9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x982128002605220009848580026107a0009815880026003200098003800260df2000980008002604b2000983fa8002610960009813580026136a00098455800260852000982118002608420009820480026080e000981b28002610b2000982738002606c20009818f8002605fa0009827d8002609c2000982658002609ba0009821a8002609d2000983f48002607160009826b8002610aa0009827f80026071a000981c7800260e520009827c8002600360009801b800260942000983e4800260bee000982fd800260b260009843f8002605020009818980026069a000984818002606d6000982c18002608a60009814b8002600ce00098004800f608fa094c801bc0a44006f090b001bc10d4006f038b001bc2144006f0855001bc0064006f0259001bc00e4006f026b001bc22ac006f0607001bc2674006f05a1001bc1824006f08e1001bc0b04006f0583001bc134c006f06ab001bc1804006f07fd001bc0484006f0119022a4006e1122001b82678006e0036003782ab800de0c0a0037844381e3200370891000dc1fd400370425000dc212c00370291000dc10b40037042b000dc24dc003704a1000dc039c0bb1000784488001e00320007812c8001e0fea000782128001e1096000781488001e0b5a000784988001e12a6000782fb8001e003600078003800de0b9a003782be800de10b20037827080c4a000f08910003c0064000f02590003c1094000f084b0003c0a44000f09310003c1794000f) (ReplayFast.packedGroup 0 0x261122))))
def a5 : List (Nat × Nat) := [(0,0xe504f825c07c02d), (2,0x1f20f607a03a01b0078), (3,0xe504f827407c02d), (4,0x1ca0b604f80f806c02d), (13,0x18801ca0cf05b027c12c034), (55,0x1e80b50590290128034), (58,0xe820f607283600f0072), (60,0xc400e50590074032015)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x21e803cc112c00f30421003cc108c00f3048f003cc109400f3066b003cc083c00f304df003cc0a5400f30141003cc1ad400f3016b00404016611220059800c8016604b2005984b88016608960059831880166050e005983f380166136a0059814d80166084a005982118016608420059821a8016607160059842a80166071a005981c7801660e520059801b8016604ae00598339801660ce20059801180166052a005980f980166116e005981b780166068e005981ff8016609f6005980e68016609f20059813f801660282005980408016602d608fc801bc1094006f04f5001bc0e0c09f9002384488008e0c62002383398008e0f3e002380fb81f4a00370891000dc006400370259000dc1f9c0037029b000dc22ac00370425000dc102400370407000dc0dac00370365000dc139c003702fd000dc217400370257000dc1f04003704fb000dc132c003704ff000dc204c0037044b000dc0da400370491000dc23f400370151000dc05940037016d000dc001c00370287000dc19cc00370671000dc18c400370299000dc081400370095000dc1f4c00370283000dc0fdc03990007801c8001e04d60007847b81aaa000308910000c0064000302590000c00e40003026b0000c26d4000308ab0000c1094000304230000c1084000304090000c101c000302910000c212c000307f50000c242c0003083d0000c0ac4000300010003c0ab4000f06270003c24c4000f06f90003c001c003705a1000dc19b400370953000dc24dc0037028b000dc10540037041f000dc07440037068f000dc0fb4003704cb000dc228c00370435000dc13a40037038b000dc215400370851000dc0e34003703d1000dc0e3c00370729000dc13ec00370075000dc13e400370143000dc20ac00370009000dc1384003704dd000dc1fa4003707f7000dc135c00370503000dc112c003706ab000dc045c00370491000dc1bcc0037000d03b74002610b2000983158215a000f08910003c1094000f02910003c242c000f083d0003c0ac4000f00190003c0964000f084b0003c0004000f02ad0003c24c4000f06f90003c189c000f06230003c1884000f07f50003c00e4000f026b0003c26d4000f08ab0003c108c000f04210003c1024000f04070003c001c001309530004c24dc001304a10004c1a3c001304150004c107c001301d10004c074c001304cb0004c1f4c001308a30004c10d4001304e90004c0e2c001308550004c206c001308510004c0e34001304d30004c0f44001301210004c0e3c001307290004c22f4001304fb0004c01d4001304f90004c0154001302c50004c050c001301130004c25f4001304570004c04c40013018f0004c23fc0013018b0004c1374001301850004c216409c1000784488001e084a000781488001e12160007841e8001e05620007800c8001e04b2000784258001e0002000781568001e12620007837c8001e0c460007801c8001e04d6000784558001e0aae000783028001e133a000783048001e0c1a000784438001e124a0007802a8001e0996000782728001e09c2000783c68001e09ba000783f48001e0ece0007826b8001e0a06000783558001e00520007800b8001e000e0009834580026004600098006825aa000f08910003c005c000f04250003c0a44000f090b0003c20f4000f02b10003c0064000f02590003c212c000f00010003c0ab4000f09310003c1be4000f06270003c188c000f06210003c187c000f00390003c09ac000f09b50003c22ac000f02bd0003c0164000f00bd0003c0594000f08d90003c1a44000f069d0003c1264000f08510003c14a4000f05210003c0e2c000f013f0003c05540f0d0001844880006084a000181488000612160001841e8000600320001812c800060fea0001842580006007200018135800061156000180008001e1282000781468001e000e000980048006e0bfa001b84a98006e10e6001b83368006e0aae001b83028006e0c0e001b84ce8006e0c1a001b84438006e124a001b82c18006e00aa001b82658006e09ca001b82708006e0f1a001b826e8006e0ba6001b83f48006e0ece001b826b8006e0a06001b83558006e0b9e001b80148006e002e001b802b8006e01d2001b802c8006e0b1e001b847f8006e0d16001b83508006e1346001b830080bea001308910004c001c001302910004c0064001302590004c1fd4001304250004c212c001300010004c25040013028d0004c242c0013083d0004c00e40013026b0004c22ac00130009000dc00dc00370607000dc2674003705a1000dc18240037060d000dc160c00370925000dc0154003704cb000dc1394003704e1000dc006c00f304dd003cc173400f307e9003cc1d9c00f302a3003cc174c00f304d7003cc140c00f307df003cc1aac00f300790058c005c016300570058c03a4016300590058c163c016308ff0058c1a2c016306a10058c268c01630601017d40236056e083e802ac224400ab0425002ac20f400ab02b1002ac006400ab06f9002ac00e400ab08ab002ac102400ab0407002ac228c00ab0435002ac13a400ab038b002ac215400ab0851002ac134c00ab03d1002ac180400ab0121002ac13ec00ab08fd002ac05ec00ab082d002ac2084060d003d8455800f60846003d8204800f60bae040a801bc2244006f0009001bc0a44006f0019001bc0964006f07f5001bc1094006f084b001bc0004006f0941001bc0a34006f090b001bc10ac006f0429001bc108c006f0937001bc1284006f05e5001bc17d4006f05f7001bc17ec006f0593001bc1af4006f07d1001bc240c006f0469001bc00f4006f04cb001bc228c006f0435001bc00dc0715003d82f2800f60032003d812c800f60bee003d835e800f60b06003d82fa800f60aa6003d8272800f609c2003d8271800f60f02003d80f7800f601c2077e801bc240c006f0019001bc0964006f08ab001bc1094006f0855001bc2144006f038d001bc0f44006f0729001bc13f4006f0701001bc13d4006f0569001bc064c006f0901001bc049c0e55) (ReplayFast.packedGroup 3 0x798268801e600460079812b801e6006e00798394801e611ca00798448801e6084600798210801e6136a00798000801e609c20079826e801e61152007982f7801e600320079812c801e60b6e00798271801e6055a007983f3801e60fd20079826b801e60c3e00798311801e60c4e00798314801e60b8e0079800d801e60c420079802c801e6099600798268801e600460079812b801e6006e0079827b801e60c6200798143801e60dce007980e4801e604fe007980e5801e60506007981c1801e609ea0079815f801e612e200798225801e6053600798204801e600f2007f8102801fe0416007f83e9801fe096e007f849e801fe07ea007f803f802c609be00b18033802c6099e00b18108802c60cce))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x798311801e60c4e00798000801e61152007982f7801e60c52007982e3801e60b6e00798271801e600360079812c801e60fce00798310801e60c620079802c801e60996) (ReplayFast.packedGroup 0 0x798448801e6003200798270801e609ba007983f4801e609ae00798156801e60c3e))))
def a6 : List (Nat × Nat) := [(0,0x39413e02d), (3,0x6732bf15502200e5048014006002d), (4,0x31082e816c03f), (13,0x57e07282f816c0af05002000fc03c01d00d806002d), (17,0x7702f81760b7057824411c02e), (27,0x3a083f81ca07e), (30,0xe506d033c19608a), (42,0x67307283801b409c04c01c40a002d), (44,0xce60e505f02dc15e0a004882000fc03a01c00c005c02d), (60,0xc400e5050024407e02d), (70,0xe006e836819809c)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc780008031e09ba00c784548031e115600c783f48031e09ae00c781358031e0d5600c7800e8031e0b1200c7800d8031e007200c7821e8031e085600c782148031e0d7e00c784098031e107a00c781308031e082600c781b38031e060200c781bf8031e06e200c781288031e12fe00c781238031e0e8e00c783a18031e00c608fe803fc224400ff0019003fc137400ff07e9003fc135c00ff026b003fc1aac00ff0589003fc0a6c00ff08ab003fc10f400ff042b003fc10a400ff0425003fc1fc400ff0389003fc1c9c00ff0767003fc184c00ff024701394000e11220003800c8000e09c20003826e8000e0fd20003826b8000e04d6000383558000e00360003812c8000e11560003821e8000e0856000382148000e084a000383178000e00fe000381668000e0d86000382258000e0bfe000382b48000e0c06000383008000e000600c7830c8031e018e00d983e780366071200d98393803660ece00d98123809ca018f08910063c10ac018f04290063c1094018f08490063c09dc018f02630063c0994018f03790063c0e14018f06bf041e4000e11220003800c8000e04b2000381668000e0d86000382258000e0c06000382ff8000e124a0003832f8000e0c5e000382708000e09ba000383f48000e09ae000381358000e0d56000382c48000e0fce0003814e8000e0002000384548000e136a000382128000e0846000382108000e0fda0003848e8000e05320003814a8000e03e6000380fb8000e09be000383e98000e01c6000381028000e010e0003806d8000e01d2000382648000e000600c780408031e028200c7827b8031e006e00c784608031e109200c78464825d200ff001b003fc138400ff0019003fc036400ff007f0063c0abc018f09250063c11440895007f8448801fe0032007f812c801fe0c5e007f814e801fe09c2007f800d801fe01b2007f83f6801fe0fce007f848e801fe03ee007f83e9801fe080a007f8102801fe080e007f80f9801fe0f12007f826f801fe052a007f814c801fe0002007f826e801fe1152007f8455801fe0fd2007f826b801fe04d6007f8355801fe003a007f82c4801fe0072007f821e801fe057a007f8214801fe084a007f8071801fe00c6007f8043801fe01b6007f8098801fe02ca007f8074801fe0992007f8001801fe018e007f846d801fe0a62007f8145801fe0056007f8019801fe0a06007f8332801fe03b2007f8159801fe08ae007f803c801fe0582007f82a6801fe06da007f8269801fe0dfe0484803cc22ac00f3001d003cc01fc00f100c784488031e0c5e00c7800c8031e04b200c783f38031e084a00c784248031e0f8200c782258031e01e600c78063803d60af200f580a48020201e708910079c0b2c01e704250079c108c01e7083d0079c099401e702750079c09dc01e7059904134031e112200c782258031e084a00c7800c8031e04b200c784248031e136a00c784558031e085600c782148031e084600c782108031e081200c782038031e081a00c784058031e045e00c7811b8031e119200c7835f8031e118200c78063803ce02aa04f68074c224401d300190074c13fc01d308d70074c161c12f500e384558038e003a00e382c48038e003200e3801c8038e04d600e384d08267a01b30891006cc18bc01b30001006cc137401b308a9006cc22ac01b30019006cc1fa401b304d7006cc09ac01b306ab006cc007401b30589006cc096401b30039006cc109401b305e9006cc18d401b3062d006cc137c01b3044b006cc249401b3007f006cc01e401b30849006cc09e401b30277006cc098c01b30265006cc20f401b3026f006cc036401c701650071c2684133d00d9822580366136a00d9845580366084600d9821080366018e00d980aa8036609ee00d9846080366121a00d980a881ec2018f044b0063c2314018f058501c2401fe0032007f8225801fe124a007f8455801fe003a007f82c4801fe0072007f8135801fe136a007f8212801fe0846007f8210801fe02ae007f839d801fe111a007f8261801fe12d6007f81c5801fe133e007f842a801fe02ca007f80d2801fe071a007f80b0801fe0952007f81c7801fe0282007f827d813e200f30019003cc112c00f30925003cc162400f30039003cc09ac00f309b5003cc22ac00f30423003cc108400f308dd003cc00dc00f3099f003cc13dc00f30165003cc055400f3014100b04006e0032001b82708006e09ba001b83f48006e09ae001b80008006e1152001b801c8006e04d6001b84da8006e1156001b82118006e0842001b81568006e0c3e001b83118006e0c4e001b82f78006e0c52001b82e38006e0b6e001b82718006e00360079803c801fe0d56007f800e801fe00fe00c780588031e0bd200c7831a8031e0c5a00c7826f8031e089600c784928031e018600c7846e8031e006e00c784cf8031e09ee00c780b28031e02aa00c780a080582018708910061c0064018709250061c189c018706230061c0ab4018702590061c00e40187026b0061c1094018708490061c09e4018702770061c098c018702650061c20f4018702710061c1344018708d70061c0dbc018703710061c132c0187099f0061c13ec018701650463402c6112200b18270802c60c4600b18313802c6000200b1826e802c6115200b182f7802c60b8e00b182db802c609c600b1803f802c6003200b183f4802c609ae00b18135802c60d5600b1812c802c60fce00b18314802c6055a00b1801c802c6084a00b183f6802c6123a00b180fb802c60fa600b18102802c60e0600b1846b802c606de00b181b9802c6099600b1827d802c60f8200b18470802c611ee00b18225802c602ca08fc803fc006400ff04dd003fc1fa400ff04d7003fc09ac00ff06ab003fc000400ff08a9003fc096400ff08ab003fc10b400ff0427003fc0afc00ff0257003fc095400ff0037003fc112c00ff0729003fc249400ff088d003fc0e3400ff0855003fc0e2c00ff0435003fc130c00ff04cb003fc1cec00ff06b3003fc137c00ff01f3003fc18d403fd) (ReplayFast.packedGroup 3 0xd9800c8036604b200d9821280366059a00d9836180366089600d982ff803660ad200d98301803660c0200d9803f80366109200d982ce8036604f200d9813b80366018e00d984ba8036606f600d983d38036604de083c8063c2244018f04e10063c01fc018f00190063c0964018f06c30063c112c018f09250063c0004018f04dd0063c22a4018f08ab0063c1fa4018f04d70063c09ac018f06ab0063c0074018f05890063c006c018f00390063c10f4018f00c7006cc0c0c01b30385006cc0e0401b304ff006cc098401b307b3006cc25fc01b30503006cc13bc01b304a7006cc018c107100c784488031e084a00c7800c8031e04b200c782708031e00fe00c784248031e0d8600c782258031e124a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x39007ac09ac01eb09b5007ac10f401eb04eb007ac109401eb0423007ac108401eb04d3007ac135401eb07b9007ac0bfc01eb0377007ac215401eb0747007ac0e3c01eb088d007ac13fc01eb04fb007ac0e2c01eb04f9007ac130c01eb082b007ac04fc01eb0787007ac05a401eb0179007ac233c01eb0719024240366112200d980018036609c2) (ReplayFast.packedGroup 0 0x7ac224401eb08ab007ac007401eb0589007ac000401eb))))
def a7 : List (Nat × Nat) := [(1,0x31003b81ca0b7057828012002d), (13,0x620072828007e02d), (60,0x3f81e00e5054024010003e01680a403e011), (63,0xbf010007f039414009003f01f00c002d), (88,0x18801ca0b7058024007e02d), (97,0x2000ff077039416e0a804801f80e203f01d00b402200e), (99,0xc4010007b83941c20b6057828012007e03e01e00c002d), (108,0x31003b81ca0af050024010202d), (113,0x11007282a012005001680a403e011), (116,0x2bf15542740e505d00f805a02a), (121,0x7f83b81ca0de06d02f81740b7), (122,0x15f81ca0e004001c40c005001f00b403e011)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xe382288038e0ab200e382f28038e0bc600e382ed8038e0fda00e3848e8038e11b600e381578038e053200e3814a8038e01d200e3826f8038e0faa00e38071803d607e600f58031803d6026200f5845b803d60e2200f5802e803d60eee00f58146803d60e1e00f5827f803d60e6e00f5815b803d6095e00f581b1803d609a600f88074c224401d308ab0074c09ac01d306ab0074c007401d305890074c006401d302590074c1f9c01d3029d0074c00e401d3042d0074c109c01d302970074c07ec01d301f50074c09fc01d307d30074c009401d302810074c1e7c01d300630074c036c01d301310074c03a401eb0453007ac1c5401eb04e7007ac0da401eb09b302654031e01b200c780018031e000200c782708031e09ba00c784548031e115600c7800c8031e0fd200c7826b8031e04d600c783558031e003a00c782c48031e003600c7801c8031e085a00c782158031e084e00c782128031e080e00c781608031e124a00c7807e8031e01ea00c780638046e02360137814b804de0c6a0137809b804f60aa6013d82d4804f603f6013d80ff804f601ce013d813f804f607ee013d82ec804f60972013d8012804f6099e013d83d9804f601ca013d82e9804f60b1e013d82e6804f60baa0366809bc2244026f04e1009bc006c026f00d9009bc0b04026f00c7009bc046c026f0635009bc0a5c026f043d009bc0af4026f0425009bc22ac026f0001009bc1374026f08a9009bc236c026f0019009bc2494026f0003009bc1fa4026f04d7009bc09ac026f06ab009bc0074026f0589009bc0964026f07e7009bc0a74026f0039009bc10b4026f0427009bc1fb4026f091d009bc0a64026f01f5009bc1f4c026f0281009bc0ffc026f079f009bc100c026f0137009ec07ec027b027f009ec0094027b0063009ec036c027b00e9009ec044c027b0453009ec132c027b07150273404de11220137800c804de09ba013783f4804de09ae01378135804de0d56013782c4804de053601378455804de084a013782aa804de0ab20137832d804de0cb2013783f8804de0ece013780f5804de05120842808dc0064023704dd008dc1fa4023704d7008dc09ac023706ab008dc0004023708a9008dc01e409bd00c784488031e000200c782708031e09ba00c784548031e003200c783f48031e09ae00c7800d8031e04d600c783558031e01b200c784928031e000600c7807e8031e01ea00c784558031e003a00c782c48031e04b200c7801c8031e085a00c782138031e084a00c781658031e109200c782ce8031e0b2a00c7813b8031e058600c780638046e00c6011b80648046e004a011b813f8046e0236013784cf804de093e01378253804de0c6a013780fd804de0cb60502808dc224402370019008dc0964023707e7008dc13fc023709a5008dc0bf4023706af008dc0a54123900c784488031e000200c782708031e09ba00c784548031e115600c7800c8031e0fd200c7826b8031e04d600c783558031e003a00c7800d8031e007200c780638046e09fe011b81db8046e076a00608063c0004018f04e10063c1374018f08a90063c0064018f07e90063c135c018f001b0063c09ac018f06ab0063c2494018f00fd0063c03d4018f05950063c0b2c018f08ab0063c0074018f05890063c00e4018f042d0063c109c018f01130063c132c018f04e70063c046c018f04830063c031c026f0025009bc267c026f049f009bc129c026f027f009bc18d4026f01fb009bc196c0a0500c780008031e09c200c7826e8031e115200c784558031e003200c784928031e0fd200c7826b8031e04d600c783558031e111a00c781618031e003600c7807e8031e01ea00c781608031e0b1200c784da8031e057a00c780b28031e031a00c784ca8031e02c200c78063804de027a013780a3804de058a013782e4804de08660868808dc2244023708ab008dc007402370589008dc135c02370001008dc00e40237026b008dc10f402370531008dc0174023700f9008dc1bec02370715008dc00b40237038d008dc134402370453008dc140c02370813008dc0eb4023707b3008dc1b4c023700e5008dc1ca4022f0039008bc1c04022f08c1008bc1634022f05c902c74044e0032011384928044e0b120113801c8044e04d6011382128044e11460113821a8044e11ee011381c58044e02ca0113847e8044e09f6011381e88044e079e0876807ec224401fb0019007ec249401fb0001007ec138401fb04dd007ec22a401fb08ab007ec1fa401fb04d7007ec09ac01fb06ab007ec007401fb0589007ec006c01fb0039007ec049401fb00fd0089c0e34022707290089c044c022f005d008bc1ddc022f04ff008bc0454022f04cb008bc228c022f0435008bc23dc022f038b008bc04c4022f073f008bc1edc022f03e1043b4045611220115800c8045609c20115826e804560fd20115826b804560036011580008045611520115801c80456115601158092804560eee0115827f8045604d60115835580456003a0115802e80456051a01158492804560536011582048045609ce0115837d804560e2a01158268804560992011582298045607e60115838780456075a01158388804560e6e0115815b82052022700010089c1374022708a90089c22ac022701250089c0064022709250089c0b04022707e90089c135c0227026b0089c1aac0227001d0089c1624022700390089c26d4022702bd0089c10b4022704270089c1094022700630089c04cc022701690089c223c022700250089c115c022707750089c09fc022703c90089c21a40227096b0089c0f94022701550089c267c0227049f0089c13f4022706ad0089c18d4022706b700fd403f6112200fd8455803f6024a00fd8135803f60d5600fd800e803f60b1200fd8000803f6007200fd821e803f610aa00fd83a8803f6071600fd827f803f6086a00fd8265803f609ce00fd807c803f600c600fd8099803f6111e00fd8012803f608ae00fd81e48130a01f30715007cc14c401f3005d007cc114c01f30035007cc01440909) (ReplayFast.packedGroup 3 0x7770071c03240f0900d9821e80366057a00d9821280366115600d9846d80366007200d981b28036609ce00d981b08036606d600d981b18036609f600d982658036602ae00d983a080366086a00d9847e80366071600d98377821da018f08910063c14c4018f04d70063c1ddc018f04ff0063c03e4018f002d0063c134c018f05030063c115c018f02b300ec4000e11220003800c8000e04b2000383f38000e053a0003800d8000e09c20003826e8000e0fd20003826b8000e0002000384548000e0072000381358000e0536000384558000e087a0003815e8000e084a000382118000e0842000382048000e0d560003800e8000e000600c7806c8031e018e00e382258038e0d8600e383168038e0f82))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x11b80df8046e09be011b82bf8046e0b1e011b81558046e0cc6011b82e98046e0ece011b82678046e039e078c801fc00e4007f0503001fc172c007f003f008dc163c02370289008dc0aac023705d303c6403f60d5600fd82c48009201eb0589007ac00e401eb026b007ac261401eb064504cf403a600c600e98098803a60a6200e981458031a01c7) (ReplayFast.packedGroup 0 0x3f8448800fe09c2003f826e800fe04fe003f801c800fe007e))))
def a8 : List (Nat × Nat) := [(1,0x18801dc0e5057828012002d), (31,0xc405a60a004601ca0b8048822410003e01b80c005a016), (99,0x1b14b4c16008f03801700a004f025811008002f014007c037010007c01c004), (108,0x7f03941c00b604001c40a003e01b00b403e00e), (113,0xb602f00f8070037013008003e013), (116,0x6c52d304441c00b8050027811008002f014007c037010007c01c004), (122,0xaa8110078839417009002800b402200e), (124,0x3771b14aa811e04f017807c037010007c01c004), (126,0x57e08802400a002d0100038010004), (137,0x33995501ca09004001c405a011), (138,0xc9062008f039416c0a004801c40c202d), (139,0xe8214007e03e01ca08001f00dc06002d)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc780118031e0b3e00c7815f8031e04ae00c7801b8031e06fa00c7827b8031e021a00c780a08058200e308910038c006400e302590038c1f9c00e308ab0038c139400e304d10038c139c00e305a90038c07dc00e301b70038c08b400e300030038c181c123900358448800d60002003580d3800d6115600358465800d6007200358040800d600ba00358027800d609a2003582d4800d600a200358298800d6003200358272800d609c20035826e800d60fd20035826b800d6035e0035812c800d60fce003581ca800d60992003584da800d6087a0035815e800d6084a00358211800d6084200358038800d6057e00358296800d601fa003584b8800d6004600358339800d6089600358273800d603ea003580ab800d60b06003580aa800d6006a00c7807c8031e09be00c7827b8031e098200c7844c8031e0afe00c784098031e0b1e00c782c681c02010304e50040c171c0103001b0040c139c010306070040c16bc01610071800c801c609ca00718270801c609ba007183f4801c609ae007180d7801c6034e00718455801c61196007181ca801c60992007181cd801c604b200718000801c600720071802e801c60a6200718063801c600a200718027801c6075a00718145801c6071600718268801c610aa007182d4801c600e200818273802060286008180fb802060aea0081848c80206128a008184b880206113200818225802060b1e008182c6802060ba6008184d78020601da01468038c215400e3038d0038c0e3c00e300390038c069c00e305310038c006400e304dd0038c1fa400e304d70038c06a400e302590038c26d400e308ab0038c109c00e304250038c108c00e304210038c030400e300350038c140c00e308770038c0f3400e304fb0038c13e400e301490038c0a5c00e3057f0038c15d400e300710040c25140103008100c7c25c4031f014102254052609be0149832d8052603ea0149831a80526037a08228063c0004018f04dd0063c22a4018f01a70063c22ac018f08cb0063c00e4018f005d0063c0eb4018f00190063c1fa4018f03950063c1324018f039b0063c10f4018f04270063c063c018f00c10063c03e4018f05030063c031c029304df00a4c196c029301f500a4c18d4029301bd04114031e112200c781c68031e0e5200c780d38031e018200c782818031e0c1e00c7801c8031e0a6200c781458031e036a00c780d98031e09ae00c7800c8031e04b200c783f38031e000200c784558031e087a00c782ba8031e128a00c781438031e0c6200c784b88031e113200c780dc8031e11f200c782258031e0f0e00c7848a8031e046600c780a48031e018e0191832782302031f089100c7c0004031f08a900c7c069c031f08ab00c7c232c031f003900c7c0174031f004f00c7c1344031f05a900c7c0eb4031f005100c7c06d4031f01b100c7c0064031f07e900c7c135c031f025900c7c1f9c031f039500c7c1324031f039b00c7c10f4031f02bd00c7c1094031f04e700c7c050c031f01f700c7c15d4031f094500c7c25c4031f067300c7c112c031f025700c7c1234031f08e300c7c1214031f04c100c7c2264031f069b00c7c1e1c031f014b026140636086a018d82658063609ca018d82718063609c2018d826e806360f7e018d8455806361196018d8000806360032018d801c80636098e018d822980636072e018d80c5806360a62018d838a806360752018d81d2806360056018d8273806360286018d828180636010a018d833280636099e018d80a38063609a2018d83ac806360a0e018d830e80636039e078c80c5c1384031704dd00c5c00640317025900c5c22ac0317043d00c5c0af40317042500c5c14ec031708db00c5c04940317074700c5c095c031707c100c5c1674031704d300c5c112c0317058300c5c06140317000300c5c168c11fd01858448806160fce01858318806160ce2018581ff81eea0307058b0297406060072018182a78060611da034a8029c16e400a701810029c0a6400a708ab0029c04ac00a702cb0029c0a7400a7095b0029c14c400a7005300c1c131c0307045300c1c1a640307002b00c1c0a7c0307058b00c1c16d40307030d00c1c2294086d005384488014e00a6018380238060e0f4a018384308060e076e018381468060e0856018382148060e084a018382118060e09fe0183846b8060e09ae018382848060e0a0a018382d88060e0fd2018380168060e09ba018382708060e10b2018382d58060e044a018382178060e0592018382ee8060e048e027280c0c0a740303092d00c0c02840303044b00c0c0a7c030305e3035e405fe0596017f8269805fe0bda017f82a78124a018305c10060c00b40a6100318448800c60f4a0031826e800c60fd20031826b800c608620031827f800c6053a003184ad800c601820031822d800c60062017f8016805fe052a017f8034805fe0992017f8281805fe1222017f80de8137a028f042d00a3c10ac028f04cf00a3c186c028f0211010c4050e085a014382138050e09ca014383598050e09ce014382708050e09c60143826f8050e0c6a014380f9807fa010b02970042c15d4010b00670042c15f40109013d82e3803e2017303dd005cc0f6c017101378455804de085a01378213804de052e01378325804de03fe0137814a804de03e601378271804de0042013780ac812f201db04e10076c006401db02590076c00e401db09b50076c108c01db04210076c0a9c01db05590076c1bd401db00d90076c163c01db00ed009bc05dc026f011b009bc195c026f0651009bc199c026f04df009bc133c026f0753009bc0524026f0141009bc230409ed011b82128046e06ca011b82738046e09f6011b847e8132a01b30891006cc156401b30555006cc006401b304e1006cc137401b307e9006cc135c01b30001006cc22a401b308ab006cc10ac01b30429006cc198c01b3058d006cc174c01b30587006cc1d9c01b304cf006cc199c01b302fd006cc0da401b3035f006cc13fc01b30273006cc204c01b308cb006cc091c01b1) (ReplayFast.packedGroup 3 0x1b0058c181c01610059821280166086a005981c58016610aa005981c6801660e520059801b801660f82005982258016602260059847e8016605de04fa802ac224400ab0627002ac188c00ab0621002ac0ab400ab029d002ac006400ab0259002ac109400ab0631002ac25c400ab044b002ac046c00ab00c7002ac132c00ab08e1002ac23f400ab0059002ac13c400ab04fb002ac17ac00ab059f002ac16bc00ab060b002ac13d400ab036f002ac0154031f084900c7c095c031f0271013c4031e112200c783138031e003200c7812c8031e12e200c782258031e023600c783118031e055a00c783f38031e053a00c784da8031e115600c782118031e084200c782728031e09a200c780a18031e0036))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4270006c2694001b09a10006c223c001b00250006c25e4001b096b0006c09fc001b07210006c0034018f065b0063c1414018f02f5027f402c6003200b1812c802c6085200b18213802c6055e00b18492802c6089600b1812a802c60c5a025e802cc189c00b305ef002cc18a400b305c7002cc015400b300590058c132c016304e50058c139c0163) (ReplayFast.packedGroup 1 0x6c2244001b00010006c0e8c001b08ab0006c0064001b08610006c1364001b07930006c0074001b05890006c02c4001b00390006c10b4001b))))
def a9 : List (Nat × Nat) := [(6,0xaaa11007282bc12002d), (24,0x2fc04d81ca0b805b01d807c03801b80c805e01f), (26,0xc905540bf84401ca0af04e817805c02d00f802c010004), (41,0x9704781ca0e106d033c13007f037016c05e02000f806c01c00a), (42,0x17007282bc12207e01f80e806c02d), (44,0x15502e00e505780fc05a01f), (56,0x19201ca0af04b024011008701d00d805a006), (64,0xc900e504e80fc05a01f), (66,0x25003501680a404c008), (88,0xe505782400a202d), (92,0x4d016805501e00e006a024), (96,0x4780bc03e01b807c03200e), (108,0xc400e505c82000e205001f00f406c02d), (118,0x18801ca0b904882000a003e01b00c005a008), (141,0x5c01ca0b604001c406c02d), (155,0x188025c0e505c02dc15209103880f806001f), (158,0x1bb8d8a55408f02780bc037010007c01c004), (161,0x64807280d805c028), (163,0xc400e505d82e016e034), (164,0xbf00e8057826410e028), (191,0xdde0e003f81e80dc05e02e016007c01f), (192,0xb4c0e5070008403e004), (193,0x55409701b80ce03e01780b401c004), (194,0x3b81c20cf05f02bc12208b), (197,0xc4011007282bc11605f016807c024004), (198,0x34e155025011e088039407c02e016807c014004)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x257009bc204c026f0185009bc22dc0ce100f78153803de0b0600f78160803de003200f7812c803de007200f784da803de084600f78210803de0b1e00f782c6803de0ba600f784d7803de099e00f78462803de02c200f78329803de028200f78460813da017f0891005fc1394017f04e1005fc1374017f0001005fc22a4017f0019005fc1fa4017f0503005fc00b4017f0557005fc18c4017f0287005fc0964017f07e7005fc0a74017f04d7005fc0a6c017f08ab005fc10f4017f02bd005fc1094017f0407005fc180c017f0569005fc1804017f00bf007bc1b9c01ef0257007bc072401ef08db007bc0e2401ef037d007bc09fc01ef04bb007bc0fd4125100bf8448802fe054a00bf82ac802fe0aa600bf8153802fe0c6200bf8143802fe0fce00bf8455802fe087a00bf8210802fe081200bf8339802fe052a00bf83ea802fe0f0a00bf805f803de07e600f781fb803de058600f78490803de045600f78119803de04ee0726801fc2244007f0631001fc160c007f0019001fc0964007f07e7001fc0a74007f00eb001fc1394007f04e1001fc1374007f07e9001fc00e4007f029b001fc1094007f0297001fc1e2c007f0143001fc140c007f05cb001fc00fc01ef0553007bc155c01ef0559007bc195401ef0659007bc133c01ef05d3007bc163c01ef0603007bc1e5c01ef0601007bc0e1c01ef0379007bc212401ef0257007bc061401ef07bb007bc07041069003f8270800fe09ba003f800c800fe0fd2003f8318800fe0f16003f8281800fe0b96003f8000800fe1152003f8016800fe054a003f814b800fe0b06003f8075800fe0192003f8032800fe1156003f8465800fe04b2003f801c800fe04d6003f84da800fe057a003f8216800fe084e003f80ff800fe03f6003f814a800fe03ea003f813f800fe007e00f7823c803de017e00f78264803de0a1a00f7801d803de0c0600f783cb803de058600f781ef803de01ee0137829180622018708ab0061c1394018704e10061c1374018700010061c22a4018700770061c232c0187026b0061c138c0187058b0061c16dc018700c3009bc056c026f0159009bc2014026f047f009bc139c026f06b3009bc04dc09bd015b800c8056e04b2015b82148056e084e015b82258056e027e015b811a8056e0c8e015b815f8097a018704e50061c1384018704dd0061c0004018708a90061c138c018705b70061c162c018708ab0061c01dc018708cb0061c0064018707e90061c135c018700390061c09ac018706ab0061c030c02b7044b00adc04fc02b7052d00adc267c02b704a700adc03d402b7065b0281404fe09ca013f8270804fe09ba013f8000804fe1152013f8271804fe0b6e013f82c5804fe1156013f8465804fe04d6013f8216804fe084e013f825e804fe100a013f823f804fe052a013f826f804fe0d66013f8322807fa0187058b0061c0064018700390061c09ac018708ab0061c0564018709250061c24b4018704bd0061c03f40187008b0061c0e9c08a500778448801de09ca00778270801de09ba0077800c801de0fd20077826b801de000200778454801de007200778135801de136a00778455801de112e00778216801de084e00778212801de084600778210801de09fe007781db801de07aa007781da801de1036007783af801de09f6007781c5801de071a007781c7801de09f200778061801de00be00778056801de02d20077809f801de09c600778010801de0b16007780ad801de097a0077814a801de00da0077803b8064e12f2019383598064e03fe019380fe8064e0c96019383228064e04fe019382258064e135200fc809fc26d4027f0423009fc1084027f0425009fc13ec027f038d009fc0e3c027f04f9009fc1ca4027f0019009fc0964027f08ab009fc0034027f0971009fc112c027f09a9009fc160c027f06f3009fc1ae4027f08c1009fc0644027f0701009fc1934027f013f00c9c180c0327060104bf404fe0896013f82c1804fe084a013f8356804fe02c6013f809f8064e02a604c280c8c15a40b09005f802f8064608c600608061c2244018704e50061c1384018704dd0061c0004018708a90061c0064018702590061c0ab4018705ef0061c18a4018705c70061c16dc018708dd0061c235c018704e70061c1ebc018702570061c1f9c018700230006401561122005580008015607460055800c8015610c20055826c8015604b2005584558015602ca005580c8801560c4e005582f7801560c52005582e3801560b6e0055846e801560f5e0055812b801560f82005583f380156031e0055802a8030e089600c382658030e0f2600c3808d8030e028600c384068030e003a00c3814b8030a0323089100c8c018c0323000100c8c0e8c0323001900c8c00e4032308ab00c8c0644032704cb00c9c1394032704e100c9c1374032707e900c9c135c032704ff00c9c0edc032703b500c9c1ddc032704630030406461122019180b280646014e019180008064607460191800c80646136a0191845580646085a0191821380646084a019182118064608420191845180646086a019181c58064610aa0191840d80646071a0191827f80646071e0191826b806460fd20191826e8064609c2019180638064609f60191827c80646031e019183d7806461256019182c58064602b60191825e80646120e0191814a8064600da0191803b8064611ae019184bc8064610b20191832b8064603fe01918322806460896019184d3823f2031f043500c7c0e2c031f085500c7c0e34031f072900c7c0594031f013100c7c0064031f025900c7c22ac031f043d00c7c0af4031f042900c7c1094031f011300c7c112c031f07c100c7c1b0c031f097100c7c0954031f062d00c7c1534031f08db00c7c0b34031f05db00c7c02c4031f09b303804044e086a011381c58044e10aa011381c68044e0e52011382128044e1146011380638044e09fa0113827d8044e00320113812c8044e11fa011381668044e01be011383018044e0ad201138300825fa018f03d10063c0f3c10ed) (ReplayFast.packedGroup 4 0xb60b06002d8160800b609ca002d8270800b609ba002d8000800b61152002d800c800b60fd2002d812c800b60072002d8135800b6136a002d815e800b6085a002d8215800b60a06002d82c0800b60b1e002d8155800b60b1a002d82e9800b60b0e002d84d7800b6099e002d8268800b602c6002d80b0800b60432002d80a3800b602a6002d80a0800b60296002d8150800b60236002d8434800b60e3a002d8016800ee07ae003b803d800ea005f08910017c18c4005f00190017c0964005f07e70017c00e4005f043d0017c13ac005f042b0017c10a4005f04270017c1094005f02cd0017c180c005f05690017c1e5c005f06010017c04dc005f04450017c20bc005f04130017c20f4005f09130017c2604005f03cf0017c13f4005f07290017c1354005f04430017c08cc005f06c50017c1ecc005f002f018a404de070e013782ce804da005f08910017c197c005f02cd0017c0a1c005f042b0017c109c005f04250017c101c005f04450017c20bc005f02b30017c104c005f083d0017c22fc005f09130017c167c005f02330017c00bc031301c900c4c09fc007500bf8272802fe09c200bf826f802fe0c6200bf800c802fe04b200bf82a9802fe01ee00bf8301802fe0ad200bf83cb802fe0c0200bf809b802fe0c9e00bf8328802fe017e04e6809bc0064026f0259009bc0a6c026f0423009bc0e14026f0387009bc0de4026f))
def a10 : List (Nat × Nat) := [(22,0xc901700a004d82300e505c026010007103700f805a029), (23,0x11807282e015e09104081c405a01f), (31,0xc9055408f839415e0a904881c407c02d), (42,0x2aa84441ca02d), (47,0x8f027809e03e010007c034016), (59,0x6482aa84401ca02d), (95,0xc901700a004d81ca0b905782a012207103700f805a00e), (97,0xc9012e088039415c02d), (99,0x1ac40e6054), (123,0x18802e014007282e410007103700f805a029), (137,0xce617007282bc0e202d), (155,0xf807282bc12207e03e01e00c002d), (159,0x324155025c0f107282b80dc02d), (173,0x324155025c0e505702440e002d), (199,0xce611107282bc05a01f), (200,0x5c01e007d03881b80a002d)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x70f0064c041400b9009784488025e09ca009782708025e09ba0097800c8025e0fd20097803b8025e1156009780008025e1152009784658025e00ca009782c18025e0162009783188025e050e009781608025e00b20097812c8025e0fce0097801f8025e0072009781358025e05360097821e8025e0846009782108025e08120097804b803260aa600c98339803260ce200c9804e8032609be00c98064804260fa60109845b8042603ee010981fb8042609ce010980e480426039a010981578042604660109814180426096e010980828042601f20109806080426071a0109844c804260a06010981c7804260e520109832780426118201098462804260f620109836a8042602a20109840981c02020b08ab0082c10f4020b02bd0082c1094020b04830082c236c020b01250082c020c020b081301bd40326052a00c9814380326084200c982038032607e600c981ff803260faa00c980e6803260cca00c9813f812ea013b0891004ec18c4013b0287004ec07d4013b01f9004ec1f4c013b03ff00e64025e1122009782728025e09c20097826e8025e0032009783f48025e00ee009784558025e0002009784548025e1196009780328025e0b06009780588025e0c620097802c8025e053a0097801f8025e04d6009782168025e084e0097803e8025e09be009780a18025e03f6009783c58025e0376009782818025e0fa6009782648025e0182009781cb8062a00fb0631003ec139400fb0065003ec160c00fb02c1003ec138400fb04dd003ec000400fb08a9003ec016400fb08ab003ec232c00fb0019003ec096400fb026b003ec26d400fb02bd003ec109400fb0423003ec108400fb007d004bc020c012f09af004bc025c013b009d0064c13dc019300c90082c058c020b01610082c054c020b014b0082c130c020b08690082c0e2c020b03cd0082c2154020b04fb0082c0e34020b04f901c740326112200c9831880326003200c9812c80326053600c9821280326084600c9830180326006e00c98424803260b3a00c984098032612ea00c9833880326030a08b6804ec0064013b0259004ec160c013b0631004ec020c013b09af004ec0b04013b0059004ec0004013b0039004ec09ac013b08ab004ec10f4013b042b004ec109c013b03e5004ec0504013b06b9004ec0584013b02cd004ec180c013b0601004ec00bc013b0137004ec25fc013b0105004ec1114013b082f004ec1d1c013b08e3004ec104c09dd0097800c8025e04b2009782728025e00ca009782c18025e135e009781608025e09c20097826e8025e0002009784548025e00b2009784558025e11960097801c8025e04d6009784da8025e0842009782118025e091e0097821e8025e0856009782138025e084a009783808025e09e6009781c08025e0e520097827b8025e071a009780a08025e0d72009783a38025e01f20097835a8025e070a009782738025e059a009783018025e105e0097813181bf2010705830041c0b04010700190041c09ac010709b50041c22ac010702bd0041c1094010702c90041c248c010701910041c0f14010701410041c0424010708e50041c21a401070083004bc0f3409f5007d8448801f60c62007d8272801f600ca007d82c1801f609c2007d826e801f60032007d83f4801f609ae007d8000801f61152007d812c801f60072007d8135801f6136a007d8455801f60856007d8213801f6084a007d8211801f60842007d8296801f60906007d80ab801f602aa007d827b801f6006e007d8424801f60b3a007d8338801f600f6007d8380801f602a2007d83d8801f61182007d82cd801f6105e007d8131801f604f2007d82ad801f609ce007d8110801f60df604d0803dc224400f70001003dc006400f704e5003dc138400f704dd003dc204c00f70599003dc134400f7055b003dc1d6400f7061303b34019600320065812c801960896006584ce8019612e20065812a8000a007f0019001fc0964007f04e5001fc02b4007f00c3001fc00fc00cb044b0032c267400cb09710032c09540005003f8448800fe00ee003f8272800fe09c2003f826e800fe0002003f8454800fe015a003f8061800fe00b2003f800c800fe04b2003f83f3800fe053a003f8075800fe0192003f804e800fe00ca003f8455800fe1196003f83f4800fe0072003f84da800fe0536003f8212800fe0846003f8210800fe0b06003f8058800fe0c62003f801f801ee00f6007d826f801f6057e007d8296801f602ae007d80aa801f609ee007d801b801f61092007d82ce801f60ce6007d8338801f6052a007d814c801f60236007d8017801f600fa009783808025e1026009782cc8025e116e0097813c8025e07e6009781378025e01e607d4803ec160c00fb02c1003ec0a6c00fb07f9003ec054400fb058f003ec057c00fb007d004b4046e1122011b814c8046e052a011b82128046e0032011b812c8046e006e011b84248046e050e011b82c18046e0536011b82118046e0842011b81538046e0aae011b82ac8046e04ee011b810d8046e09ce011b83ea8046e08f2011b81f98046e07ee011b845b8046e039a011b84d58046e0506011b83fc8046e02a200948058c135c016300390058c09ac0163042d0058c109c016300b1008dc1aac023700fd008dc267c023704a7008dc09fc02370635008dc140c0237065b0390401ee0b06007b8272801ee09c2007b826e801ee0002007b8454801ee00b2007b814e801ee033e007b8099801ee01d6007b8064801ee00ca007b8455801ee1196007b800c801ee04b2007b8212801ee0c62007b801f801ee09be007b805f801ee005e007b8016801ee0076007b84d7801ee11ca007b8164801ee0ff2007b80a8801ee0106007b8403813ea00770583001dc0b0400770019001dc00e40077026b001dc26d4007708ab001dc10f4007702bd001dc108c00770421001dc231400770163001dc058400770153001dc05040077014b001dc13dc00770869001dc1ccc007708c1001dc0f64007703cb001dc1ecc007706ed001dc134c0909) (ReplayFast.packedGroup 4 0x358448800d600020035801f800d609ca00358270800d609ba00358454800d611560035803b800d611960035802c800d600720035821e800d6057a00358212800d600320035812c800d6012e0035812b800d611b60035802d800d605160035802e800d60eee00358373800d6057e003583f4800d600ca003582c1800d6016200358318800d6050e003583f3800d6053a0035826b800d604d60035814d800d60812003583e9800d6098e00358490800d6037200358387800d6009e00358028800d604fe003580dd800d607ee00358281800d609a20035801a8032609be00c9841c80326018200c982d480326010600c982608032609ce00c984d7803260f3a00c984a78032601da00c9816180872012f0891004bc1394012f04e1004bc1374012f0019004bc1fa4012f0077004bc22ac012f0001004bc22a4012f08cb004bc0194012f0583004bc02c4012f0631004bc0164012f0259004bc1f9c012f003f004bc025c019305f90064c16bc0193059f0064c19cc019306710064c141c019301050064c1f4c019300c90084c07d409bd010584488041609ca010582708041609ba0105800c804160fd20105803b80416115601058000804161152010584658041600ca010582c1804160162010583188041604b2010583f380416053a01058135804160502010583cf8041608a60105826880416072e010580c581c92019308910064c0004019300390064c09ac0193029b0064c108c019307d30064c22dc0193))
def a11 : List (Nat × Nat) := [(26,0x19202e011007282bc11402d), (29,0x5c02c00e504c82000e206e02800b405201f), (31,0xc9017008f84401ca02d), (50,0x62007282bc0e002d), (61,0x32404781fe0fd07282f81700b0050017805a00e), (62,0x32415502e011e07703941700af050024405a029), (65,0xb8039416007d03881b805a029), (75,0x19202e0110077039415e02d), (78,0x5c82bc1560a9053828012208e), (88,0x5a62aa04401ca0af04800c005a00e), (130,0x64808f04401dc0e5057822c05a01d), (141,0x1d04c9013609603b81ca0be05c82c01560a8053824411c07e03880f805c02d)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4d30027c2654009f05950027c08cc08c9004784488011e09ca004782708011e09ba004780008011e1152004784558011e0066004782718011e0b160047801c8011e00ee004784658011e00320047812c8011e04d60047800b8011e098e004783e38011e0ece004784498011e009e004782688011e0b62004781468011e0762004781d68011e00a2004780458011e0736004782118011e05360047848f8011e0fa6004780618011e0356004780838011e01de004782db8011e007e004783f48011e09ae004782148011e084e0047844f8011e051600478023802ae015600c98225803260d7a00c984ae80326046a00c98166803260bca00c982ed803260b2200c980dd8032607ee00c9812f80326044a00c9826f80326123200c9815f80326058e00c982c7803260b1a09968055c2244015705af0055c0064015702590055c1fac0157058b0055c1374015700010055c22a4015708ab0055c0564015700ab0064c0abc019309af0064c24f401930083026f402ae115600ab80ac802ae058200ab82db802ae0b1600ab8465802ae003200ab812c802ae000200ab801c802ae04d600ab84da802ae087a00ab815e802ae084a00ab8211802ae084200ab8471802ae020600ab8242802ae071a00ab844c802ae071e00ab8251802ae02c200ab80a9802ae07d600ab83a5802ae09f200ab8434802ae079a04fa8023c16dc008f058b0023c0064008f02590023c00e4008f026b0023c22ac008f043d0023c0af4008f06ab0023c2514008f076d0023c223c008f05430023c112c008f06bd0023c20cc008f052d0023c0f1c008f010f0023c0b34008f05e30023c1644008f07270023c0de4008f037503e64005e09ca001780198005e09c6001782c58005e007e001784558005e09c20017826e8005e0002001784548005e00ee001784658005e0032001783f48005e09ae0017801c8005e04d6001781408005e08a6001781cb8005e008e0017826f8005e0192001782838005e01560017844f8005e0056001781d28005e0a06001783c58005e0d560017800b82512015708910055c1394015704e10055c1374015700190055c1fa4015700010055c22a4015708ab0055c01dc015708cb0055c00fc015700330055c138c015702810055c09ac015704530055c011c015704df0055c0324015705070055c0e5c015700c30055c02ac01db058b0076c096401db00390076c10f401db02bd0076c10a401db04270076c109401db02b90076c120c01db053b0076c236c01db01250076c1d1c01db08ff0076c0e3401db04d30076c1fac01db059f0076c1eec01db02330076c1ca401db05950076c0a0c01db024f0076c119401db06f50076c0adc01db01910076c19ec01db07010076c204c09a100c9800c8032604b200c9845580326087a00c9815e80326084a00c98064803b6090600ed829d803b611b600ed8092803b60e8e00ed804b803b609a600ed82ca803b60a7200ed8160806420193028f0064c0e5c0193058b0064c135c019300190064c0964019300010064c00e40193026b0064c22ac019304090064c1aa40193089f0064c0a340193002b0064c0e94019305030064c1e2c0193060f0064c03f4019309450064c0abc019309250064c0a0c019305330064c112c019308a50064c2584019301e90064c178c019305db0064c0ad4019303e1041d4011e11220047803b8011e04d6004781408011e08a6004780198011e0186004780578011e09ca004782718011e007e004784558011e09c20047826e8011e0002004784548011e11960047800c8011e0fd20047812c8011e00720047821e8011e057a004782128011e00d60047802380326089600c98452803260d7a00c984af803260ab200c982c880326010a00c9846d80326099e00c983c680326113e00c9801a80326005600c983b380326039e05028023c01dc008f026b0023c0a04008f04530023c1394008f00330023c138c008f006b0023c0fcc008f00c30023c04e4008f01070023c1384008f04dd0023c0004008f08a90023c16dc008f058b0023c00fc008f08ab0023c232c008f00190023c1fa4008f04d70023c0964008f00390023c0564008f00830023c26bc008f00470064c025c0193089f0064c00ac019303a50064c0eac019305030064c03f4019307190064c182c0193003b0064c0b3412c5009784558025e087a0097815e8025e0856009782148025e084a0097846d8025e024a009783a38025e09a6009781c68025e0b2a009783948025e0e02009781238025e0c2602728023c2244008f00190023c0964008f04e50023c00cc008f04e30023c22ac008f01590023c162c008f00830023c26bc008f00770023c09ac008f02810023c114c008f006b0023c0a5c008f03970023c0fcc008f00c30023c04e4008f00af0023c00fc008f04e10023c1374008f00010023c22a4008f08cb0023c1fa4008f00390023c10f4008f02bd0023c1094008f04070023c141c008f08ff0023c1a24008f07eb0023c00d4008f01290023c236c008f01250023c1d1c008f04d30023c167c008f02330023c1654008f01c90023c09fc008f04bb0023c258c007500358035800d609ca00358270800d609ba00358000800d611520035800c800d60fd20035801c800d6113e0035838a800d60eb200358015800d6074a00358273800d609a200358281800d6010a003583328051a006708910019c00fc006708ab0019c1394006704e10019c1374006700010019c22a4006700770019c232c006700190019c1fa4006702590019c00e40067026b0019c10f4006702bd0019c10940067029d0019c1f9c006700590019c0194006705830019c02c4006706310019c025c006702bf0019c1b9c006702570019c236c0067005d0019c016c006700350019c0a04006709730019c114c006705070019c0ea40067002b0019c1c54006703a50019c00cc008f07590023c011c019305030064c050c019304e70064c1304019304d10064c020c019306650064c1e74019309af0064c051c0193003b0064c04d40109) (ReplayFast.packedGroup 3 0x4782148011e084a004782418011e0a760047846d8011e024a004783a38011e071a004782698011e0e52004783608011e0582004780c88011e012e004783808011e0a0e004784098011e08d2004783318011e09a2004781638011e0112004780228034a002f0891000bc1394002f04e1000bc1374002f0001000bc22a4002f0033000bc138c002f05b7000bc162c002f08ab000bc01dc002f08cb000bc0064002f07e9000bc135c002f0259000bc00e4002f026b000bc10f4002f02bd000bc10a4002f0427000bc1094002f00170023c131c008f008b0023c1f1c008f08930023c0eb4008f07670023c011c009f04830027c14ec009f08db0027c0494009f07470027c025c009f08e70027c2264009f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x777001ac22ac006b0077001ac232c006b06a9001ac02bc006b058b001ac0064006b07e9001ac09ac006b0507001ac1c3c006b04c9001ac00d4009f04df0027c1914009f064b0027c112c009f0925047f4011e09ca004782708011e09ba004780008011e1152004782db8011e0032004783f48011e04b2004784558011e087a0047815e8011e0856) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x4e5001ac1384006b04dd001ac0004006b08a9001ac00cc006b04e3001ac16dc006b0039001ac00fc006b00c3001ac0384006b0017001ac17a4006b0619001ac011c006b) (ReplayFast.packedGroup 0 0x6b))))))
def a12 : List (Nat × Nat) := [(11,0xc90170088039416002d), (25,0xc90170088039415e02d), (26,0xc90170088039413802d), (35,0x6480b804e82000e505e017c05e02d), (75,0xe504e81f00be01f)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7b83e9801ee0992007b8140801ee030a007b81d5801ee031a007b8269801ee0e32007b81c5801ee0e2608768027c05040a35004781f98011e0e1e00478404822da007f0015001fc1394007f0013001fc05bc007f00c3001fc0194007f0583001fc0b04007f029d001fc05dc007f0039001fc1664007f059b001fc1c04007f0117001fc2304007f07f9001fc0544007f090f00a1400d6071a00358394800d6071e0035801c800d6136a00358212800d6084600358210800d6006e003584a7800d60d2e00358161800d609f60035827c800d60d9e00358460800d600ea00358453800d60566003580968134a002f0015000bc004c002f016f000bc030c002f04e5000bc1384002f04dd000bc0064002f07e9000bc01dc002f08ab000bc0004002f08a9000bc232c002f0065000bc160c002f00b1000bc18c4002f029d000bc05ac002f0169000bc0964002f0039000bc09ac002f043d000bc0af4002f0425000bc155c002f001b000bc233c002f0017001ac236c006b005d001ac00cc006b038d001ac1ca4006b0037001ac1e74006b0557001ac006c006b01b5001ac10f4006b02bd001ac1094006b08ab001ac1384006b04dd001ac0004006b08a9001ac236c006b072b001ac1a5c006b02a7001ac160c006b0177001ac0064006b0039001ac26d4006b058f001ac1634006b0587001ac0364006b067d001ac1bbc006b0187001ac1494129500338135800ce087a0033842a800ce090a003381c5800ce00a2018c800bc2244002f04e5000bc155c002f001b000bc1564002f0553000bc004c002f016f000bc030c002f04e1000bc1374002f0019000bc1fa4002f0077000bc22ac002f0001000bc22a4002f08cb000bc0194002f0583000bc02c4002f0631000bc0964002f07e7000bc0a74002f016d000bc05cc002f0169000bc00e4002f026b000bc10f4002f0425000bc0b2c002f0849000bc095c002f0277000bc19cc002f0671000bc086c002f009d000bc139c002f011b000bc1ca4002f038d000bc1d1c01f100158448800560026001580b7800560186001582728005609c20015826e800560032001583f48005600ee001584558005600020015845480056119600158032800560b0600158058800560c620015812c800560fce0015814e8005602da001580b980056136a001582118005608420015815f8005602ae001580aa8005609ee0015801b800560b3a00158339800560ce20015800a8005e0102001782d78005e002e0033804e8046a002f04e5000bc1384002f04dd000bc0064002f07e9000bc01dc002f08ab000bc0004002f08a9000bc232c002f0013000bc05bc002f00c3000bc0194002f0583000bc02c4002f0015000bc16bc002f0081000bc055c002f0423000bc1084002f09b5000bc0554002f04f7000bc00dc002f059d000bc120c002f0631000bc0a74002f0167000bc05dc002f0169000bc00e4002f002f000bc005c0067007b0019c166c006707010019c045c006708c10019c1fe4006701430019c15e40b1d00158448800560026001580b78005601860015815f8005609ca001582708005609ba0015800c800560fd20015803b80056115600158000800561152001584658005600ca001582c18005601620015812c8005602ae00158211800560842001584da8005602aa0015827b80056006e001582ce800560ce20015814c800560eba001580b48005604d60015828380056020a001583e980056098e0015838780056002a0514800bc2244002f0425000bc0064002f0259000bc1394002f0013000bc05bc002f00c3000bc0194002f08ab000bc055c002f0423000bc1084002f09b5000bc0554002f04f7000bc00dc002f0849000bc0afc002f059d000bc09e4002f02c7000bc1384002f04dd000bc0004002f08a9000bc059c002f07e9000bc01dc002f08cb000bc160c002f00b1000bc00bc002f0671000bc0a64002f0483000bc18c4002f01a1000bc05d4002f0177000bc05a4002f0039000bc0204002f05af000bc2024002f007b000bc156c002f04d1000bc1c04002f02ab000bc1874002f00d7000bc0544002f058f000bc20dc002f00b702674004e1156001382728004e09c20013826e8004e0002001384548004e00ee001384658004e0032001383f48004e09ae0013812c8004e04d6001380198004e09c60013800b8004e0aa2001382f48004e002600358296800d602b200358225800d60dea0035807a81aaa002708910009c00d4002704e50009c00cc002704e30009c030c002700e10009c005c002705e90009c1864002700470009c181c002705510009c06ac002704e10009c1374002700010009c22a4002705b70009c22ac002700770009c232c002700190009c1fa4002704d70009c0964002700390009c09ac002709b50009c1094002704230009c108400270013001fc112c007f06f5001fc1aac007f00f5001fc223c007f02af001fc043c007f010b001fc14ac007f04c3001fc1ce4007f0253001fc0e2c007f0855001fc0e34007f04d3001fc0e3c007f0729001fc093c007f0037001fc0914007f0247001fc1a5c007f083d001fc2664007f04fb001fc1124007f056d001fc13e4007f06cf04604004e006a001384558004e09ca001382708004e09ba001380008004e11520013803b8004e11960013801f8004e0072001380198004e09c6001380618004e01c20013800b8004e0bd20013830c8004e008e0013844f8004e0aa20013809c8004e020e001380668004e0152001380778004e0b6e001382c58004e0032001383f48004e09ae001381358004e009e001384718004e0076001380168004e09be001383258004e0d56001383b68004e01fa0013800980226074a0452801dc224400770425001dc1ea400770913041e400b609ca002d8270800b609ba002d8000800b61152002d801d800b2009f05510027c0064009f02590027c1394009f04e10027c22ac009f09250027c1234009f010d0027c26b4009f064b0027c0e2c009f04df0027c2154009f002d0027c0b4c09a5) (ReplayFast.packedGroup 4 0x5e11220017800c8005e04b2001782728005e09c20017826e8005e0002001784548005e0026001780b78005e0186001783f48005e00ee001784558005e1196001780328005e0b06001780588005e007e0017800a8005e0fce0017814e8005e02e2001780bd8005e02ce0017801c8005e04d60017821e8005e057a0017800b800a6005e00298019800a6055a0029830f800a60c42002982f7800a60c52002982e3800a601020029800d800a609a2002980a1800a609ce00298283800a60b3e00298305800a6028e00298011800a60a0600298151800a600ce002980148011e04ae0047805c8011e09320047805d8011e006e004781828011e0e4e004781508011e016a004784828011e0f7a0047841081472007f0891001fc1f9c007f08ab001fc10f4007f02bd001fc1094007f08db001fc0494007f0747001fc095c007f059d001fc134c007f0673001fc19c4007f0233044a400ce112200338455800ce00020033803b800ce00720033800a800ce002600338135800ce09ca00338270800ce09ba00338454800ce119e003380b3800ce02de00338061800ce00ca0033800c800ce0fd200338465800ce0b0600338058800ce002e00338017800ce0c620033814e800ce02f6003380bc800ce02d6003380da800ce02d20033812c800ce053600338211800ce00ba0033802d800ce0066003f81c6800fe0e52003f801a800fe04ae003f82ce800fe0ce2003f801f8011e008e))
def a13 : List (Nat × Nat) := [(9,0x6480b804401ca02d), (10,0x64808803940de02d), (11,0x64808803940a002d), (22,0x19202e01600a004d82300e505c02000e206e02800f805a029), (26,0x6ef0bf05801fc0e505c02000e206e02f014007c02d), (29,0x1ca0b104e82040e2056), (31,0x1ca0cf05782440be01f), (39,0x17107301d80e206e0338118052026)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x26b000ac0064002b0259000ac151c002b058b000ac1e44002b0039000ac018c002b000b000ac1a64002b015d000ac00dc002b0159000ac112c002b0591000ac0afc002b0425000ac2124002b0539000ac17dc002b0277000ac16dc002b00e5000ac204c002b074d000ac1c04002b083d000ac0984002b0265000ac2304002b04e7000ac15bc022d000b80098002e014e000b84558002e09ca000b82708002e09ba000b80008002e1152000b802a8002e1196000b80018002e09c6000b81358002e0032000b812c8002e0a8e000b82c58002e0f22000b80b28002e01b6000b83f48002e09ae000b821e8002e057a000b82128002e0906000b829d8002e11b6000b84848002e027e000b84098002e0896000b80c881c02000708910001c004c000700550001c0594000700db0001c1394000704e10001c1374000700010001c22a4000700190001c1fa4000702590001c22ac0007043d0001c0af4000704250001c0a74000707e70001c0164000700650001c0b040007000b0001c0ae4000704830001c04ac0007053b0001c236c000701250001c1d1c0007003f0001c0644000702570001c16740007038d0001c134c000700970001c000c002b0729000ac1654002b0507000ac181c002b0701000ac09e4002b0663000ac0834002b0813000ac0b1c002b0299000ac1344002b004500694002e0026000b802a8002e02ca000b82728002e09c2000b826e8002e0002000b84548002e00b2000b814e8002e1156000b84658002e010e000b80318002e0032000b83f48002e0072000b81358002e00ba000b802d8002e002a000b800b8002e0036000b80a18002e09ce000b80148002e0aae000b8005800ae0c1e002b8283800ae0e1e002b83ac800ae0992002b8268800ae0752002b81d2800ae010a01468005c0a740017001b0005c050c001702970005c1394001704e10005c1374001700190005c1fa4001704d70005c09ac001700170005c1aac001700150005c0004001700130005c018c001708a90005c22ac001700550005c232c001701650005c0164001700390005c016c0017028b0005c0194001705830005c101c001705030005c002c0057002b0016c12d4005b04c90016c114c005b088b0038400a6052e00298270800a609ba0029800c800a60fd20029826b800a604d600298355800a600ca00298160800a6000200298454800a604b200298001800a6057e0029812b800a603220029803c800a6059a00298301800a60c02007e800dc224400370017000dc005400370013000dc018c003704e5000dc1384003704dd000dc0004003708a9000dc22ac00370055000dc232c00370165000dc016400370039000dc01740037028d000dc0194003702c1000dc0064003707e9000dc135c0037026b000dc0a6c0037043d000dc1024003702a5000dc1c54003700c1000dc03e4003706fb000dc132400370453000dc140c0037038d000dc1344003703f3000dc1c3c00370043000dc183c00370729000dc16c400370711000dc07a400370003000dc0454003702bf000dc134c00370191000dc091c0e01001784488005e0026001780318005e09ca001782708005e09ba001780008005e1152001784558005e00aa001784658005e02ca0017802c8005e00720017802e8005e00ca0017800c8005e04b2001783f38005e053a001780628005e0132001783f48005e04d6001784da8005e084e001782118005e0842001783188005e002e001b815f8006e02ae001b80aa8006e09ee001b801b8006e0b3a001b83398006e0ce2001b800d800a60e2a00298060800a6099200298281800a60e1e002980fa800a6029200298307800a60236007c800dc224400370017000dc0afc00370019000dc0964003704e5000dc0194003708ab000dc055c00370423000dc1084003709b5000dc0554003704f7000dc00dc0037059d000dc19c4003707e7000dc19cc00370631000dc004c00370055000dc0594003704e1000dc137400370001000dc22a400370059000dc0a74003708cb000dc031400370099000dc018c00370143000dc139c00370297000dc008c0037011b000dc13440037007d000dc1c94003705af03b34005e002a001782728005e00ca001780098005e00aa001780b28005e09c20017826e8005e0002001784548005e00b20017814e8005e1156001784658005e0262001780628005e0082001780728005e002e001b80a18006e052e001b805f8006e005e002c800bc0054002f0013000bc018c002f04e5000bc1384002f04dd000bc0004002f08a9000bc22ac002f0055000bc232c002f0165000bc0164002f0039000bc0174002f0065000bc04c4002f00c5000bc0104002f00e5000bc0064002f07e9000bc0964002f026b000bc10f4002f0427000bc1c54002f00c1000bc03e4002f04c9000bc140c002f070f000bc0524002f0899000bc03dc0059001580098005600c6001582728005609c20015826e800560002001584548005611560015802a800561196001580b28005600b20015801c8005600ba00158032800560b060015814e8005601320015800c8005604b2001581358005605360015829680056124a001584d7800560c62001583fc800560106001580a880056028600158414800560e2a04528009c2244002704e50009c1384002704dd0009c0004002708a90009c0064002707e90009c0964002700390009c09ac0027029b0009c22ac002700770009c232c00270013000ac05a4002b0177000ac05bc002b016b000ac05b4002b00c3000ac0a74002b07e7000ac0194002b0583000ac02c4002b0287000ac18c4002b0015000bc00fc002f0017000dc0abc0037048d000dc0434003709ad000dc26bc0037038b000dc1fe400370151000dc215400370915000dc134c0037027f000dc1eec0037059f000dc0a0c0037001b0014c02540053005d0014c016c0053058f0014c0ebc005302a70014c131c005304530014c2624005307150014c0ea4005305070014c050c005304e70014c0214005307590014c051c09a1) (ReplayFast.packedGroup 3 0x4c50005c0b3c0017076b0005c106c001707d30005c10dc001705f50005c184400170827013d4000e09ca000382708000e09ba000384558000e04d60003801c8000e0032000380008000e04b2000383f48000e1152000382a38000e09ae000380098000e00c6000380538000e00aa000384658000e0006000b82718002e0b16000b82db8002e0f22000b8005800560d32001582968005602b2001580ae800560896001580ad80056006e001582c8800560d560015829c800560c8a0015826f80056002a001782688005e0a7a001784458005e00d60452800ac2244002b0013000ac029c002b08ab000ac1394002b04e1000ac1374002b0001000ac22a4002b0055000ac232c002b0003000ac138c002b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1383b58004e0fa60013821b8004e0bce001383028004e0b66001383088004e0a6a001382998004e10820013815f8004e055e0013824e8004e11d20013821f808ea001708910005c1394001704e10005c000c001704cd0005c190c001702c10005c1094001708f50005c20f4001708ab0005c108c001702cb0005c2204001705910005c14e40017) (ReplayFast.packedGroup 1 0x4e1122001382728004e09c2001380018004e099a001383218004e0582001382128004e11ea0013841e8004e0812001382038004e098a))))
def a14 : List (Nat × Nat) := [(1,0x19201ca02d), (5,0x64807f83c41ca0ba), (9,0x64807f03c41ca0ce)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1181418004612b2001183da800460402001183b380046002204c68016c2244005b02930016c157c005b05650016c158c005b05610016c1d9c005b02db0281400ae1122002b800b800ae0016002b8225800ae09a2002b8212800ae0006002b847a800ae107a002b8158800ae09ca002b8270800ae099a002b826e800ae1156002b821e800ae085a002b8215800ae0852002b8211800ae077e002b81cc800ae073a002b81de800ae0782002b8243800ae0f4a002b8396800ae068a002b8173800ae0746002b81c6800ae0c06002b80ab800ae0be6002b82ae800ae090a002b8093800ae0dee002b80cc800ae0356002b80d6800ae01a2002b83bd800ae0ec2002b8146800ae0672002b82b5800ae102e002b836480d0a003b08ab000ec2494003b011101734005e0016001782258005e084a001782f48005e003a0017800b800ae124a002b839682392003b0891000ec108c003b0003000ec17a4003b04e5000ec1384003b05e7000ec10e4003b0429000ec1334003b042d000ec0824003b08ad000ec0a74003b0425000ec23d4003b083d000ec1f4c003b0229000ec1c34003b0299000ec081c003b05eb000ec1794003b02cd000ec1564003b000b000ec112c003b04d1000ec1374003b08ab000ec10f4003b02bd000ec23bc003b0767000ec1984003b001d0015c1a3c005704e70015c039c005700130015c17340057002b0016c082c005b01f50016c1a9c005b04df0016c22a4005b05730016c1e94005b08db0016c19040051002b8448800ae084a002b8001800ae11ea002b841e800ae0ab2002b82f2800ae0bce002b82f4800ae09ca002b8270800ae0872002b83e9800ae0846002b8214800ae099a002b8216800ae0412002b8456800ae0452002b8477800ae003a002b8273800ae01ce002b8009800ae0b9a002b8347800ae09a2002b826e800ae0ece002b8330800ae0dd2002b8386800ae0532002b8103800ae059a002b8005800ae0896002b8455800ae087a002b815e800ae0ce6002b800c800ae0e72002b826f800ae0e12002b82b9800ae1152002b83d2800ae11b6002b8320800a2003b0891000ec1c34003b027d000ec10b4003b042b000ec1094003b02a5000ec07dc003b01d7000ec087c003b01b7000ec1f94003b01b9000ec0a8c003b0213000ec0a241089001784488005e084a001780018005e11ea0017841e8005e0bd2001782728005e09c2001782f38005e0872001783e98005e0452001782118005e0852001782668005e085a001781048005e115a001783868005e04fa001782f28005e0ab2001782158005e080e001784788005e002e001d839c800760416001d800c80076003a002b8152800ae03ae002b810f800ae036e002b83f2800ae04fe002b8151800ae0426002b80e7812d2003b0891000ec002c003b044b000ec1394003b04e1000ec0064003b04df000ec15cc003b0423000ec000c003b05e9000ec179c003b0439000ec10a4003b04cd000ec10b4003b0209000ec22b4003b07d3000ec1c34003b0299000ec081c003b05eb000ec1794003b02cd000ec1344003b04dd000ec22ac003b043d000ec0af4003b0425000ec1a3c003b04e7000ec039c003b0013000ec1744003b05cd000ec0074005703f50015c1284005708a90015c1e94005708db0015c1fa4005700290015c157c005702d10476400a60b1e00298075800a60eee08d2800ec2244003b04e7000ec1394003b0425000ec039c003b0013000ec1734003b04d1000ec1744003b068f000ec002c003b044b000ec1384003b0019000ec137c003b0573000ec000c003b08f5000ec20f4003b05e9000ec179c003b0439000ec1f4c003b0229000ec108c003b0429000ec1334003b042d000ec0824003b08ad000ec1c34003b027d000ec0a64003b0207000ec0b34003b04dd000ec22ac003b043d000ec0af4003b01b7000ec074c003b08a9000ec1e94003b08db000ec1fa4003b04d7000ec2344003b058f000ec03ac003b077704694006e09ca001b82708006e09ba001b83d28006e0fd2001b82e68006e0ba2001b80018006e099a001b80788006e019e001b82c78006e0cee08ec800cc17a400330559000cc10b400330427000cc0a5c03fd001784488005e084a001780018005e11ea0017841e8005e0bd2001782728005e09c2001782f38005e0872001783e98005e0452001782118005e0852001782668005e085a001781048005e115a001783868005e007a001782f28005e0562001782108005e123a001780fb8005e07f60017800a8005e0886001782f08005e045e001781258005e047e001781618099a002b0891000ac1344002b04e5000ac1094002b0003000ac17a4002b04e1000ac179c002b0439000ac1f4c002b0423000ac10a4002b04cd000ac10b4002b0209000ac22b4002b05e5000ac1c34002b091d000ac07dc002b00e7000ac004c002b05d1000ac002c002b044b000ac07d4002b04df000ac15cc002b04e7000ac15fc002b068f000ac0a54002b08f5000ac20f4002b0229000ac0a64002b003d000ac081c002b02cd000ac1374002b08ab000ac1024002b0407000ac08dc002b022f000ac0ae4002b0461000ac22a4002b07a5000ac1e3c002b00e3000ac234c0b1d001382f38004e0ab2001382168004e08560013810c8133a001708910005c1344001704e50005c1384001700030005c1334001704dd0005c22ac0017043d0005c0af40017042d0005c10a4001704250005c108c001702c10005c190c0017000b0009c004c002b08a5000ac2674002b06bd000ac10e4002b0209000ac081c002b0559000ac0b34002b05e5000ac178c002b07d3000ac22b4002b0283000ac22bc002b070d000ac0a74002b0971000ac0954002b08a9000ac1e3c002b0917000ac2034002b0451000ac1e94002b08db000ac0a54002b01f7000ac0fdc002b01f5000ac0abc002b07e9000ac139c002b04df000ac135c002b057f000ac038c002b0501000ac0074002b057b000ac009c002b0063000ac0694002b00e9000ac1bfc1375) (ReplayFast.packedGroup 4 0x46112200118005800460896001182ae8004609ca001182708004609ba00118015800460fd20011826b80046003a0011826880046084a001180018004611ea0011841e800460562001182668004611560011821e80046057a001181c68004610aa001183a8800460e8a001182428004607160011827f80046089e0011824a80046005a00118008800ce09c600338481800ce0b7600338475800ce0c0a003382d9800ce0ece0033837c800ce098600338401800ce00c600338053800ce006600418220801060e0a004184aa8139a002308910008c1394002304e10008c13740023002b0008c1fa40023002d0008c0e34002308550008c0e2c0023044f0008c22ac002304d70008c10f4002307510008c13fc002304950008c1094002300030008c23d40023083d0008c0ac4002304850008c002c0023044b0008c15740023001d0008c005c002304d10008c1334002304210008c108c0023048f0008c10b40023042b0008c10a4002306c90008c0044008306dd0020c018c008300e50020c00cc0083002f0020c180c00830569037e400ce11560033821e800ce057a00338212800ce11b606fe8017c2244005f04e50017c1384005f00030017c1334005f04dd0017c1094005f07050017c212c005f05fb0017c24c4005f08f10017c1d9c005f06050017c185c005f09550017c133c005f04e70017c17340d8d001184488004609ca00118270800460006001182668004609ba))
def a15 : List (Nat × Nat) := [(5,0x32403c41ca0ba), (8,0x70232403f81ca0cf05d02c0120011), (9,0x6200808394164034), (10,0x64808083b81ca0e006782e8120050), (11,0xc9010107f039419e0ba), (12,0x8083941520a6), (13,0xc90137072820007c03b01b80d406001f), (14,0x7282400e2051), (20,0x5d0078033c15a0a804f0234114080038817809e03e01e00ec070030015008804001f), (21,0x19201fc0e506782e8120023), (22,0x1c08ba05a6072833c042011), (23,0x6480a0039419e0ba05802bc120080018008003c012)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2b8477800ae0ece002b83f5800ae0c92002b847a800ae1156002b8216800ae0852002b8212800ae0846002b8015800b60502002d8418800b6011e002d8024800b6115a002d8056800b603c2002d83ab800b60412002d8141800b60bea002d8302800b60a26002d843a800b601fe002d814881c92005708910015c1344005704e50015c138c005705bb0015c002c0057044b0015c16d4005709030015c1c8c005700110015c005c005704250015c000c005708f50015c1024005704e10015c1334005704230015c1f44005700410015c23bc005708410015c21ec005704dd0015c1d9c005706610015c1fac005706490015c10b4005704290015c00ac005b07290016c00dc005b07010016c180c005b01950016c00b4005f04c70017c22b4005f04ff0017c0824005f03b70017c237c005f05f50017c1814005f01e10017c21b41151002d8448800b60b76002d8272800b609c2002d826e800b60006002d8266800b611de002d83b3800b60fd6002d8324800b6050e002d8455800b6087a002d815e800b6084a002d821b800b60386002d82fa800b60c0a002d84ac800b60396002d814c800b60806002d8115800b60962002d843a800b60e12002d8056800b611b607248015c2244005704d10015c1394005704e30015c16ec0057000b0015c112c005705b50015c1c8c005704250015c000c005708f50015c20f4005702b10015c1384005704cd0015c13740057043d0015c13ac005708ab0015c0af40057038d0015c1354005707510015c1d14005704850015c18fc005706010015c0484005701190015c13fc0057054b0015c131c005701330015c04e4005704370015c1d6c005704410015c18140057095502734004609ca001182708004609ba00118015800460fd20011826b800460022002d816881aaa002308910008c1394002304e10008c13740023002b0008c1fa4002304d70008c002c0023044b0008c0074002300030008c1334002304250008c108c002308f50008c1f44002300170008c0104002304d10008c20f4002308ab0008c1574002300110016c1544005b05f70016c18cc005b065d0016c256c005b04e30016c240c005b04df0016c16ec005b001f0016c00bc005b00330016c00b4008f0047002ac114c00ab047b002ac01ac00ab00a7025e4011e09a2004782728011e09c2004780018011e099a004783198011e09c6004782dd8011e12b6004780058011e08960047800e8011e0502004780478011e116a004781418239a006708ab0019c007c006705bb0019c112c006709030019c256c0067055d0019c0074006707290019c00dc006707010019c180c006701950019c0154006700470019c114c006708110019c20c40067016f0019c06ac0067003302564011e1122004784558011e003e004782ae8011e003a004782128011e08f6004780358011e0abe004782b28011e0d96004784548011e0ece0047815c824c20087039b0021c0e5c08a5002f8448800be0b76002f844b800be084a002f8211800be0842002f846e800be09fe002f81db800be07aa002f81dc800be0ebe002f8181800be0086002f827d800be071a002f80ca800be0ad6002f8048800be071e002f806a800be09f2002f8070800be00da07ca8008c22440023000b0008c112c0023055d0008c1394002304e10008c13740023002b0008c1fa4002304d70008c0074002300170008c000c002304cd0008c0044005f00590017c00bc008f05550023c16cc008f00570023c011c09fd005984488016609ca00598270801660006005982668016609ba0059821680166085200598212801660846005982af801660aca00598454801660ece00598425801661262005982d9801660bf60059821c80166115a0208802bc224400af04d1002bc002c00af0011002bc1ca400af04e5002bc138400af0003002bc133400af0425002bc108c00af08f5002bc1f4400af0017002bc010400af0701002bc015400af044b002bc137400af002f002bc011400af05b303b34015608960055839480156006e00558301801560aba005584558015602ca005580d2801560d0600558019812b2008f08910023c1394008f04e10023c1374008f07670023c1344008f07290023c000c008f04cd0023c1094008f04230023c23d4008f07d10023c0104008f07010023c15ac008f00370023c0654008f05f30023c002c008f044b0023c22ac008f04210023c0e3c008f06d50023c20f4008f042d0023c10a4008f03b30023c0edc008f03b90023c010c008f00d50023c0a64008f00dd0023c1d5c008f0283002b401160aba0045800e8011611560045821680116084e004583e1801160db6004580128011607420045813f801160956004583908137a0087056b0021c0654008705f30021c112c008706030021c1024008704070021c0e6c008703d30021c0e5c008703b70021c0e440087081b0021c263c008704530021c22ec0087038b0021c05d4008708b90021c12240087044904bb400be1122002f8268800be0022002f8394800be09ca002f8270800be0006002f8266800be084a002f8211800be11ea002f83e8800be002e002f8020800be0e02002f82b5800be006e002f80ca800be0be6002f8005800be0896002f8301800be1156002f8210800be071e002f836a800be0aba002f826e800be0056002f83f4800be09ae002f800e800be085a002f8214800be0412002f8103800be0532002f8141800be005e0043836d8010e08c6004383e18010e1176004381db813fa005f04230017c000c005f04e50017c1384005f04390017c10a4005f04cd0017c10b4005f02090017c22b4005f02990017c1344005f056b0017c0654005f05f30017c002c005f044b0017c180c005f08ab0017c0394005f00db0017c0694005f097b0017c266c005d0041821580106085200418308811a2006704250019c1ca4006700370019c17cc006706030019c22ac006704a90019c13ec006704210019c108c0067038f0019c1b54006701950019c0534006701a30019c0fa409f1) (ReplayFast.packedGroup 3 0x84b0017c074c1281002d8448800b60e46002d846e800b609fe002d84c8800b60c06002d81db800b60606002d80ca822ea005708910015c1c8c005700110015c005c005704250015c000c005708f50015c1024005704e50015c1384005704cd0015c108c005707d10015c0104005708ef0015c21040057087b0015c1374005707670015c002c0057044b0015c1344005708ab0015c138c0057002b0016c118c005b047d0016c2374005b04ff0016c180c005b03030016c0bfc005b01950016c18fc005b011f0016c1dc4005b01b30097400ae1122002b8268800ae09ca002b8271800ae0b76002b8005800ae0896002b82da800ae1206002b8391800ae09c2002b826e800ae0006002b8266800ae0022))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4e50016c1384005b00030016c1334005b06490016c10fc005b07d30016c0a74005b04d10016c1374005b08ef0016c1d9c005b06610016c1fac005b04250016c108c005b08f50016c1f44005b00170016c0104005b000b0016c112c005b083d0016c22ac005b046d0016c118c005b08d50016c0a64005b06e90016c00b4005f08cb0017c22a4005f) (ReplayFast.packedGroup 0 0x5b08910016c0044005b))))
def a16 : List (Nat × Nat) := [(8,0xc900fe072833c174090), (21,0x6482bf03f81ca0cf05d02b80a0004), (22,0x32415f81fc0e506782e815e00f), (32,0x10007e83e81ca0ad), (33,0x1550026004), (34,0x17e0aa811007282e0160090038808003a011)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x15847a80056107a0015800880056110200158165800560016001582258005609a2001582728005609c2001582668005609ba0015821180056002a001783e98005e0872001782aa8005e0bea001783028005e0b66001783088005e0c2e001783b38005e104e001782678005e11360017813c8005e05860017820f8005e0826001781328005e0eaa001783738005e04ae001782508005e08ce001783478005e09ce001782718005e1152001780168005e0166001782e68005e0b6a001780188005e02760017800d8005e0066001782b480dea002b0891000ac004c002b0425000ac000c002b08f5000ac20f4002b0011000ac2204002b02cb000ac002c002b044b000ac1344002b04e5000ac1384002b04cd000ac1374002b08ab000ac10b4002b0429000ac108c002b0409000ac0fcc002b0015000bc1554002f05f5000bc1814002f05b3000bc1844002f0617000bc209c002f04cf000bc226c002f0279000bc0b0c002f041f000bc0994002f02bf000bc1d54002f06e7000bc095c002f04a1000bc1a3c002f04e7000bc138c002f08ad000bc22a4002f00b3000bc1734002f05b5000bc1d5c002f0021000bc00c4002f0749000bc0334002f093d000bc027c002f0069026f400561122001580018005611ea001581f980056007a0015821280056107a001581148005600260015800880056110200158165800560016001582728005609c20015826680056085a00158215800560852001582118005608120015820380056041200158456800560fce001582ce8005604ae0015813c8005604ee0015811780056104e0015820980056055e001581648005604e60015800a8005e11e200178123808da002b0891000ac004c002b0425000ac000c002b08f5000ac20f4002b0011000ac2204002b04e5000ac1384002b04cd000ac1024002b08ef000ac1a1c0119001384488004e084a001380018004e11ea0013841e8004e0022001384408004e0016001382258004e09a2001382728004e09c2001382668004e09ba001384558004e085a001382148004e0846001381668004e0bca001382f38004e0bd2001382cc8004e0b2a001381048004e040e0013821b8004e104e001380168004e0532001383e98004e115a001383b58004e0e1a001382628004e04ae001383fd8004e01e60013800a8004e123a001384548004e0d1e001380738004e11de001380fa8004e0f4a0013801f8004e0026001783b38005e09be001782e88005e0afa001783208005e0ae600288008c2244002304250008c000c002308f50008c20f4002304e50008c138400230011000bc1314002f076b000bc1f4c002f0017000fc179c003f05e9021c4005e1122001780058005e0896001782728005e09c20017826e8005e09b60017826c8005e00220017800b8007e12de001f82ae8007e003a001f82128007e0006001f847a8007e107a001f82628007e059e001f82088007e083a001f820d8007e0ed6001f82118007e0fa2001f82688007e099a001f84558007e0842001f80208007e0056001f82a88007e0bee001f83198007e0cba001f82228007e12b6001f82718007e1206001f826f8007e0fb2001f83708007e0b76001f800f80116094a004584bb8011609ce004582ff80116118a004580348011602de009e8015c2244005704250015c000c005708f50015c20f4005700110015c1314005702cf0015c105c005704110015c1dac005707d30015c1024005704070015c002c005700170015c112c0057001d0015c08e40057002b0022c1394008b04e10022c1374008b04db0022c1364008b096f0022c1074008b041b0022c22ac008b04750022c1344008b02b10022c1334008b04370022c1554008b05f50022c0aac008b05b30022c185c008b07670022c133c008b07e50022c1594008b004d0022c11ac008b06f90022c139c008b096b0022c1734008b00b30022c1b84008b00450023c02f408b1002b8272800ae09c2002b8001800ae099a002b815d800ae0b4a002b821b800ae0bce002b83028119a002f0891000bc1094002f0003000bc23d4002f083d000bc1314002f076b000bc1f4c002f02cf000bc1394002f04e1000bc1334002f0409000bc101c002f0287000bc1924002f08ef000bc070c002f0437000bc2564002f05e7000bc1814002f0611000bc1004002f01cb000bc2104002f02af000bc126c04790011844880046084a001182118004600060011847a800460fa2001180058004608960011826880046107a001181588004609ca0011827080046099a0011826e8004611560011820480046002e00118020800460022002b8324800ae11de002b83b3800ae1082002b843d800ae005a002b8026800ae0fd2002b826b800ae0056004782378011e12b60047816f8011e05ae0047821f8011e0246004780248011a009b06610026c22ac009b043d0026c1094009b03bf0026c1cb4009b03450026c0d0c009b033f0026c0e34009b06030026c055c009b05f30026c0654009b01230026c1214009b004d045d400b61156002d8246800b6021a002d81c5800b609a608548015c2244005707230015c000c005704e50015c1384005704cd0015c0044005708ef0015c1924005708f50015c1374005708ab0015c10f4005702bd0015c10940057002b0016c10fc005b002d002ac012400ab08a9002ac236c008d00498448801260fa6004983f580126107a00498425801260c12004980e981f22008f08910023c0044008f00170023c1094008f00030023c23d4008f04090023c1394008f04e10023c1334008f04230023c1f44008f00410023c23bc008f08410023c21ec008f04dd0023c1d9c008f000b0023c112c008f04d10023c20f4008f02b10023c22ac008f043d0023c22a4008f07590023c1904008f01330023c00cc008f037b0023c134c008f07b90023c1c9c008f05690023c1cf4090900338320800ce11560033821e800ce0dda0033808c800ce023e00338276800ce0e020033839480e32005f08910017c0a44005f084b0017c074c1281) (ReplayFast.packedGroup 3 0x29f000dc181c00370551000dc137400370409000dc1d9c0037083f000dc0aec003705a5000dc105400370243000dc1284003704a5000dc22a4003704e7000dc1e9400370021000dc190400370069000dc1fa40037009f000dc135c00370503000dc029c0037068d03554005e1122001782128005e1102001781658005e1156001782118005e0842001781678005e0a8e0017820d8005e04b60276800ac2244002b0013000ac1094002b0003000ac23d4002b083d000ac0044002b0881000ac0b2c002b04e5000ac1384002b04cd000ac108c002b0015000bc1314002f02cf000bc1dac002f041b000bc1f4c002f0439000bc17d4002f0611000bc209c04f50015844880056002600158212800560006))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x881000dc004c00370015000dc17dc003702cb000dc09ec00370827000dc0b2400370619000dc09cc003702b7000dc002c003704e5000dc1384003704cd000dc18cc0037044b000dc22ac003704e3000dc056400370017000dc131400370277000dc1b9c00370755000dc1344003705bb000dc1974003704df000dc19240037001d000dc256c0037) (ReplayFast.packedGroup 1 0xdc22440037042b000dc10a400370003000dc23d400370425000dc108c0037083d000dc00440037))))
def a17 : List (Nat × Nat) := [(8,0x32403f81ca0ba), (9,0x32404041ca0ba), (10,0x32403941740b0), (11,0x1c708003fc1e00e506b82f815c06e), (13,0xc900f607282e814c09c), (23,0x3c81ae0cf04f826811c087), (36,0x3c81b40cf04f827012208a)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6ab000dc0a44003700ad000dc029c0037005f000dc1b6c0037047b000dc0edc003703ad000dc13fc08a5001784488005e0026001782728005e09c2001780018005e099a001780058005e0ed2001784558005e0c86001782258005e02b20017832e8005e09be0017826e8005e0f4a001783f48005e09ae001783988005e12b6001783248005e0d560017800e8005e053e001783038005e0bd2001782a88005e11da001782db8005e0042001782128005e11ea0017841e8005e0846001782108005e0812001782038005e002a0017804f8005e014e0017836d8005e0d1a001780088005e0506001782818005e0822001784ac8005e0486001781018005e046e001783e98005e007a0017800b8006e094a001b82358006e07f2001b81118006e045e001b844d80972002f0891000bc002c002f04e5000bc1384002f0003000bc1334002f0643000bc112c002f0649000bc0074002f08ab000bc1da4002f0021000bc1cc4002f095b000bc1374002f07a5000bc1fa4002f08ed000bc135c002f06ab000bc0564002f029f000bc16dc002f0551000bc1974002f04df000bc004c002f0015000bc027c002f00a7000bc1b6c002f0283000bc2564002f0203000bc1f4c002f0425000bc23d4002f083d000bc181c002f0011000bc1044002f0025000bc09fc002f047b000bc0334002f00ad000bc17a4002f0291000bc10f4002f02bd000bc1084002f04e7000bc1f6c002f057f000bc06dc002f0785000bc1d54002f04ff000bc131c002f03ad000bc1aa4002f0693000bc09dc11b50015814a8005600d2001582528139a002708910009c1394002704e10009c000c002704cd0009c002c002707690009c22ac002706430009c112c002701590009c1974002704df0009c1374002707a50009c1fa4002704d70009c1cc40027095b0009c1924002706ab0009c00740027029f0009c181c002705510009c23b4002705b70009c0084002704250009c23d40027083d0009c10f4002702bd0009c10b4002704290009c107c002704130009c0044002700630009c029c0027009f0009c0284002700690009c0a64002704e70009c1d5c002702650009c0a0c002708db0009c1ddc002704ff02a040046004a001183468004604fe001180ec8140a001708910005c1094001700030005c23d40017083d0005c1394001704e10005c1334001704dd0005c22ac001704070005c13440017000b0008c112c002300110009c220400270013000ac0054002f0551000bc17dc002f0607000bc0a7c002f0633000bc1924002f065d000bc256c002f04e3000bc0074002f04df000bc16ec002f0159000bc005c003704c5000dc006c003f041f000fc104c003f0265000fc139c003f0069000fc007c005303f30014c1e24005300290015c1e94005700210015c1fa40057009f0015c135c005708ed0015c029c005706ab0015c1a34005701d90281400a6112200298454800a60fea01ec800fc2244003f0425000fc000c003f08f5000fc20f4003f000b000fc0044003f0013000fc0054003f05f7000fc1394003f04e1000fc1334003f0633000fc112c003f08ab000fc138c003f0159000fc005c003f04c5000fc2204003f04dd000fc1024003f08b5000fc0a0c003f08b3000fc007c0053093104544007e1122001f82728007e09c2001f80018007e099a001f800a8007e0c66001f82718007e0cba001f826f8007e084a001f847a8007e107a001f80088007e0036001f81328007e09ce001f80348007e0016001f82258007e1156001f80ac8007e09a2001f82dd8007e12b6001f83248007e053e001f826e8007e0f4a001f80108007e0fd2001f804f8007e09ae001f84768007e014e076c800dc224400370425000dc000c003708f5000dc20f40037000b000dc004400370013000dc0054003705f7000dc1394003704e1000dc133400370633000dc112c003708ab000dc138c00370159000dc005c003704c5000dc1344003705bb000dc1974003704df000dc256c00370649000dc0a7c00370619000dc154400370881000dc0b2c003702b1000dc13740037042b000dc10a400370423000dc102400370277000dc09ec00370755000dc209c003702c9000dc09cc0037001b000fc0fcc003f08b5000fc0a0c003f08b3000fc00ec003f0247000fc0794003f01e7000fc00bc003f078d000fc22a4003f05d1000fc15f4003f07a5000fc0084003f078f000fc163c003f07e9000fc0394003f04d703b64006e1122001b82158006e0852001b80018006e11ea001b82128006e0846001b841e8006e0022001b84408006e0026001b800a8006e0bee001b81658006e04f6001b84138006e0592001b830c8006e04e6001b80058006e09ca001b82708006e099a001b83198006e0896001b84558006e09c6001b80ac8006e002e001b82628006e09a2001b82dd8006e0cba001b83248006e053e001b83038006e0aa2001b826e8006e0842001b83e98006e0fb2001b800d8007e038a001f81238007e12b2001f814c8007e003e002984aa800a6094a00298454800a6051600298010800a60f1e0029804b800a6113e0029805680282003f0891000fc1f4c003f04e5000fc1384003f0003000fc1334003f0015000fc18cc003f065d000fc1084003f07d9000fc006c003f01c5000fc2564003f0403000fc0a64003f042b000fc10a4003f08f5000fc1094003f0423000fc20f4003f0011000fc2204003f0013000fc17dc003f02cb000fc09ec003f0827000fc0b24003f0619000fc09cc003f0247000fc0ac4003f000b000fc112c003f003b000fc0a04003f08ab000fc138c003f0159000fc005c003f04c5000fc09dc003f0755000fc1544003f0427000fc20bc003f04d1000fc16ec003f04df000fc1924003f001d000fc256c003f029f000fc181c003f04dd000fc136c003f04d9000fc139c003f057f000fc01a4003f00a3000fc029c003f00cd000fc05bc003f0785000fc2314003f0779000fc0d04003f0795000fc25dc003f02f1000fc21d4003f0181000fc11ec08a5) (ReplayFast.packedGroup 3 0x5b7000dc008400370291000dc1aa400370061000dc03fc003703b5000dc144c003704ff02294005e1122001782728005e09c2001780018005e099a001780058005e0e62001784ad8005e09ba001783d28005e0fd2001784768005e09ae001783b48005e0b6e001784558005e0042001782128005e11ea0017841e8005e085a001782158005e0852001782138005e0aa2001782f48005e053e001783218005e0c920017832e8005e08960017800e8005e09be001780ac8005e0026001784178005e002e001b81458006e0036001f804f8007e0142001f80348007e00d6001f814c8007e09ce001f83ab8007e03ae001f81418007e0992001f83b68007e12ee001f84d38007e02ca08c4800dc22440037))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1f83988007e12b6001f826e8007e0f4a001f83f48007e11da001f826b8007e1156001f80108007e11ea001f821e8007e014e001f800d8007e076e001f83878007e09fe001f80e38007e098e001f83558007e0eda001f80288007e0896001f835e8007e09da001f82f18007e09a6001f80878151200370891000dc02b4003707d3000dc09f40037) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x1f82728007e09c2001f80018007e099a001f80058007e0ed2001f82bb8007e0c2a001f821b8007e0fa6001f82168007e0852001f81038007e0506001f81048007e0532) (ReplayFast.packedGroup 0 0x7e1122))))))
def a18 : List (Nat × Nat) := [(5,0x19201ca0ba), (8,0x5a608803601700a004b02400a0030014808002200e), (9,0x64807b839416201f), (10,0x32403d817c0b804b00bc052027), (11,0x19201ca0de06782f816201f), (13,0x2bf04bc19e08a02780bc05402000f8068018004), (15,0x192025e0e506782c005201f)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7ab0007c1de4001f04910007c0064001f01650007c05bc001f000f000dc1b4c00370093000dc1894003704f9000dc01b409790019845580066081200198203800660006001982658006608960019824880066086a001981c58006610aa001981c6800660e52001981c780066084a0019845180066018e0019827d800660846001982108006602c600198356800660296001980a08006609d2001980a7813e2002f0891000bc0e8c002f08a9000bc0a6c002f0003000bc132c002f08a3000bc10d4002f038b000bc242c002f0851000bc1094002f0855000bc0e34002f072d000bc2184002f04d9000bc031c002f0729000bc13f4002f038f000bc13ec002f081b000bc22ac002f042b000bc10a4002f0409000bc101c002f0959000bc0a64002f0017000cc17a400330619000cc0a7c00330633000cc190c00330649000cc1974003308b5000cc22140033044b000cc0b940033085f000cc1eac00330779000cc12440033000f000cc2334003309ab000cc1c0400330603000cc1a5400330469000cc06ac0a91000f84488003e0006000f82658003e086a000f81c58003e1036000f82128003e10aa000f81c68003e0e5a000f84308003e09b2000f84558003e0ef2000f82048003e080e000f80b28003e02de000f80508003e0c4a000f83d68003e004a000f8007813a2002f0891000bc2564002f0299000bc0e8c002f0003000bc132c002f0935000bc131c002f07d3000bc0a6c002f000b000bc228c002f0435000bc0e2c002f090b000bc2144002f0855000bc0e34002f0729000bc10b4002f0429000bc108c002f08e1000bc081c002f07b5000bc17d4002f0605000bc0aac002f0615000bc1844002f08a5000bc0cac002f08ad000bc1c04002f07e7000bc005c00330019000dc0a1c003701cb000dc0734003706e7000dc0fdc123900198455800660842001982118006600060019826580066086a001981c58006610aa001981c680066071e00198212800661146001980638006609f60019837980066058200198470800660746001980058006605ca001980a2800660aba08f2800bc22ac002f0421000bc108c002f0003000bc132c002f0435000bc0e2c002f0855000bc0e34002f038f000bc1094002f08a3000bc031c002f04fb000bc1bcc002f014d04c94004e0536001382168004e0852001382048004e00260017800b800660c0a001983038006611620206800bc2244002f0425000bc242c002f083d000bc004c002f07d3000bc074c002f000b000bc1fd4002f029b000bc10b4002f0429000bc108c002f01ed000bc1fcc002f05f5000bc17dc002f05fb000bc22b40411001384488004e0016001383fa8004e0536001382168004e0852001382128004e0026001781ff8005e07fa0017840b8005e0412001782fa8005e0c0a086c8009c22440027000b0009c1fd40027029b0009c10b4002704290009c1094002709590009c100c002708170009c081c002705f50009c181410d9000b84488002e084a000b84858002e107a000b81588002e0006000b82658002e086a000b81c58002e10aa000b81c68002e0e5a000b840d8002e126a000b84518002e1156000b815e8002e0842000b82038002e098a000b812c8002e10e2000b83838002e059e000b821d8002e0ed6000b83708002e082e000b820e8002e10f2000b83e98002e10ce000b84a18002e12da000b820082562000708910001c1094000704e50001c1384000704dd0001c000c001708f50005c13340017083d0005c002c00270013000bc22a4002f0461000bc005c003304c5000cc0b3c0033076b000cc1074003307d3000cc250c0033020304ac4005e1122001782128005e00060017847a8005e107a001782728005e09c20017826e8005e0026001784548005e08c2001780058005e0b4e001782668005e0c2a001783f98005e1262001783038005e0c1208f08009c1e94002700170009c1314002700190009c17dc0025001784488005e09ca001782708005e0006001782668005e0016001783988005e12b6001782128005e11ea0017841e8005e0562001784558005e085a001782148005e08ea001783b58005e0dc2001783e98005e12d6001781018005e0df2001780e281d5a002708910009c1394002704e10009c000c002704cd0009c002c002707310009c256c002704dd0009c1e94002707e90009c23b4002704d70009c1da4002705b70009c22ac002700210009c1094002708f50009c20f4002700190009c1544002706070009c0a7c002706430009c19240027065d0009c004c002f0017000dc112c003706ab000dc137c0037040f000dc106400370159000dc007400370011000dc0054003700a7025e400661122001982728006609c20019826e800660f4a001983f48006609ae0019800180066099a00198005800660e62001984ad800660c2a001983b480066086e001983e980066003e0019826f800660032001b82b38006e0b6a001b83558006e0896001b84ce8006e0fd6001b811a824f200330891000cc1394003304e1000cc007c003304df000cc000c003304cd000cc002c00330615000cc10dc003307d3000cc10b400330429000cc081c00330283000cc082400330299000cc1cc40033095b000cc1374003307a5000cc1fa4003308ed000cc135c003308ab000cc1da400330021000cc109c00330019000dc029c0037001b0014c0edc0053070f0014c071c0053076d0014c251c005306bd0014c09fc0053055903904006609ca0019827080066003e0019826f8006608520019800180066099a00198005800660c2a001982168006604120019814c800660ed2001982db80066115600198010800660e620019805080066014a001980ac80066052a0019800c81af2003f0429000fc1394003f04e1000fc000c003f04cd000fc002c003f0615000fc10b4003f0209000fc0a64003f0769000fc16dc003f08ab000fc0084003f0731000fc15dc003f001f0014c0284005304b10014c0564005304470014c112c005306bd0014c1644006d) (ReplayFast.packedGroup 3 0x1b82168006e0852001b82128006e0812001b814c8006e075e001b81048006e0bce001b82d98006e0c2a001b83088006e0e92001b818b8006e1082001b81958006e0e02001b843d8006e023a001b80cb8006e09a6001b831f8006e024206d88007c2244001f00170007c0a0c001f03a30007c000c001f04cb0007c24d4001f04c70007c22a4001f04250007c242c001f083d0007c0ac4001f04350007c0e2c001f08550007c0e34001f072d0007c2184001f04d90007c0e3c001f08a30007c031c001f04fb0007c206c001f08ab0007c108c001f04210007c1024001f04070007c0a7c001f06330007c190c001f06490007c1974001f08b30007c2214001f044b0007c0b94001f085f0007c00ec001f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x425000ec1024003b02c9000ec0474003b06e3000ec2104003b06d7000ec00dc003b04d3000ec165410f5001b84488006e0006001b82658006e001e001b84708006e002e001b81418006e1156001b84518006e086a001b81c58006e1216001b84288006e0746001b849a8006e098e001b807d8006e0536001b80058006e10aa001b81c68006e0e52) (ReplayFast.packedGroup 1 0xec2244003b000b000ec000c003b04cb000ec228c003b0435000ec0e2c003b090b000ec2144003b0855000ec0e34003b0729000ec22ac003b))))
def a19 : List (Nat × Nat) := [(1,0xc900e5), (5,0x39419c01e), (7,0x1ca0b1056827811401e), (9,0xe506f02b413e01e), (11,0x1ca0ad04f023011401e), (12,0x5c01e00e504001b8060029), (13,0x1ca0ad04f022805601e), (14,0x39413809103e814009402000f007403400c)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x1f81c68007e0e52001f82158007e0852001f83808007e048e001f82ee809ca003b0891000ec1094003b0003000ec132c003b0435000ec0e2c003b0855000ec0e34003b072d000ec004c003b0853000ec0a6c003b000b000ec242c003b083d000ec1024003b08ef000ec0c5c003b001d000fc18fc003f05c3000fc134c003f0503000fc090c07d9001d8001800760996001d845180076086a001d81c5800761216001d8428800760026001d81d180076126a001d8263800760536001d847780076062e001d8025800760036001d80078007611c2001d800b800760506001d84558007601f6001d84548007610aa001d81c6800760e52001d8215800760852001d820480076003a001f83808007e0c22001f800f800860b32002182ee80086006e0021826980086011a002180938008602320021834f80086058e06d8800fc2244003f0003000fc132c003f0435000fc0e2c003f0855000fc0e34003f0729000fc1c04003f0409000fc101c003f0425000fc242c003f083d000fc0ac4003f072d000fc1be4003f04e9000fc002c003f07eb000fc0a1c003f08ab000fc1084003f0423000fc0e3c003f08a3000fc031c003f04fb000fc1bcc003f02c1000fc2384003f0851000fc03ec003f07d3000fc10ac003f0429000fc09cc003f008d000fc08cc003f0687000fc167c003f01c9000fc24f4003f02b3000fc0904003f027f000fc217c003f08c1000fc052c003f0797000fc2314003f0519000fc04040a29) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x1d827d800760846001d8210800760812001d8160800760de6001d800e800860e9200218172800860b66002182ae800860f860021801080096004e002580988009602ca0025828880096119a002581f080096003e002583518134a004303a30010c22ac004307c30010c000c004304cb0010c228c004304350010c0e2c0043090b0010c2144004309350010c131c004300fb0010c1094004308550010c0e340043072d0010c214c004307290010c031c004306370010c18e4004305630010c1584004304d30010c140c004308fb0010c1ecc004308c10010c007c004302c90010c23340043017d0010c0684004305150010c0f8c004303e100ce4007e0006001f82658007e086a001f81c58007e10aa) (ReplayFast.packedGroup 1 0x1d8141800761156001d845180076086a001d81c5800761216001d8428800760746001d849a80076098e001d807d8007610aa001d81c680076071e001d821280076018e))))
def a20 : List (Nat × Nat) := [(14,0x19cc1ca0de056827811a08a038814005401e), (15,0xe507082f013a07c)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1249 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1249 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1249 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1249 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1249 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1249 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1249 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1249 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1249 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1249 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1249 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1249 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1249 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1249 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1249 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1249 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1249 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1249 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1249 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1249 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1249 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1249 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1249 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1249 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1249 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1249 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1249 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1249 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1249 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1249 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<1249 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<1249 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<1249 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<1249 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<1249 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<1249 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<1249 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<1249 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<1249 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<1249 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<1249 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<1249 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<1249 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<1249 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<1249 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<1249 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<1249 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<1249 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<1249 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<1249 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<1249 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<1249 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<1249 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<1249 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<1249 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<1249 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<1249 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<1249 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<1249 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<1249 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<1249 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 18, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<1249 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<3922) : outRef i%2≠0 → outRef i/2<1249 ∧ newAt (outRef i/2)=i := by
  by_cases he0_31 : i<1984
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
    · by_cases he15_23 : i<1472
      · by_cases he15_19 : i<1216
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
            · have h := routePg18 ⟨i-1152,by omega⟩
              rw [show 1152+(i-1152)=i by omega] at h
              exact h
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
            · have h := routePg22 ⟨i-1408,by omega⟩
              rw [show 1408+(i-1408)=i by omega] at h
              exact h
      · by_cases he23_27 : i<1728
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
            · have h := routePg30 ⟨i-1920,by omega⟩
              rw [show 1920+(i-1920)=i by omega] at h
              exact h
  · by_cases he31_46 : i<2944
    · by_cases he31_38 : i<2432
      · by_cases he31_34 : i<2176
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
            · have h := routePg37 ⟨i-2368,by omega⟩
              rw [show 2368+(i-2368)=i by omega] at h
              exact h
      · by_cases he38_42 : i<2688
        · by_cases he38_40 : i<2560
          · by_cases he38_39 : i<2496
            · have h := routePg38 ⟨i-2432,by omega⟩
              rw [show 2432+(i-2432)=i by omega] at h
              exact h
            · have h := routePg39 ⟨i-2496,by omega⟩
              rw [show 2496+(i-2496)=i by omega] at h
              exact h
          · by_cases he40_41 : i<2624
            · have h := routePg40 ⟨i-2560,by omega⟩
              rw [show 2560+(i-2560)=i by omega] at h
              exact h
            · have h := routePg41 ⟨i-2624,by omega⟩
              rw [show 2624+(i-2624)=i by omega] at h
              exact h
        · by_cases he42_44 : i<2816
          · by_cases he42_43 : i<2752
            · have h := routePg42 ⟨i-2688,by omega⟩
              rw [show 2688+(i-2688)=i by omega] at h
              exact h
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
    · by_cases he46_54 : i<3456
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
            · have h := routePg53 ⟨i-3392,by omega⟩
              rw [show 3392+(i-3392)=i by omega] at h
              exact h
      · by_cases he54_58 : i<3712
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

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<3922 → wantedMask (newAt (0+i.val))=get4 s21 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<3922 → wantedMask (newAt (64+i.val))=get4 s21 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<3922 → wantedMask (newAt (128+i.val))=get4 s21 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<3922 → wantedMask (newAt (192+i.val))=get4 s21 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<3922 → wantedMask (newAt (256+i.val))=get4 s21 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<3922 → wantedMask (newAt (320+i.val))=get4 s21 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<3922 → wantedMask (newAt (384+i.val))=get4 s21 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<3922 → wantedMask (newAt (448+i.val))=get4 s21 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<3922 → wantedMask (newAt (512+i.val))=get4 s21 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<3922 → wantedMask (newAt (576+i.val))=get4 s21 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<3922 → wantedMask (newAt (640+i.val))=get4 s21 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<3922 → wantedMask (newAt (704+i.val))=get4 s21 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<3922 → wantedMask (newAt (768+i.val))=get4 s21 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<3922 → wantedMask (newAt (832+i.val))=get4 s21 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<3922 → wantedMask (newAt (896+i.val))=get4 s21 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<3922 → wantedMask (newAt (960+i.val))=get4 s21 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<3922 → wantedMask (newAt (1024+i.val))=get4 s21 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<3922 → wantedMask (newAt (1088+i.val))=get4 s21 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<3922 → wantedMask (newAt (1152+i.val))=get4 s21 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 33, newAt (1216+i.val)<3922 → wantedMask (newAt (1216+i.val))=get4 s21 (1216+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1249) : newAt i<3922 → wantedMask (newAt i)=get4 s21 i := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
