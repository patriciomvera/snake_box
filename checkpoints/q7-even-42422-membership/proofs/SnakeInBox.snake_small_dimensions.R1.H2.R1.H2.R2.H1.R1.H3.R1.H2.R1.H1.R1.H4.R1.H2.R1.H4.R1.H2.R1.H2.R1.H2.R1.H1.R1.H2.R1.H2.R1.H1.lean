import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1
import Mathlib
namespace Q7.Orbit000356
def adjacent (p x : Nat) : Bool := [1,2,4,8,16,32].contains (p ^^^ x)

def odd6 (x : Nat) : Bool :=
  ((List.range 6).countP x.testBit % 2 == 1)


-- Only the disjoint successive pairs of the projected walk are needed.
def paired : List Nat → Prop
  | [] => True
  | [_] => False
  | x :: y :: xs => adjacent x y = true ∧ paired xs


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem flip (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem balance (w : List Nat) (bounds : ∀ x ∈ w, x < 64)
    (pairs : paired w) : 2 * w.countP odd6 = w.length := by
  match w with
  | [] => simp
  | [_] => exact False.elim pairs
  | x :: y :: xs =>
    have ih := balance xs (fun z hz => bounds z (by simp [hz])) pairs.2
    have f := flip x y (bounds x (by simp)) pairs.1
    cases ex : odd6 x <;> cases ey : odd6 y <;>
      simp [ex,ey] at f ⊢ <;> omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
def columns (b : Bool) := (List.range 64).filter (fun x => odd6 x == b)
def missing (w l : List Nat) := (l.filter (fun x => !w.contains x)).length

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem balanceBoth (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w) (b : Bool) : missing w (columns b) = 8 := by
  have no : (columns b).Nodup := List.nodup_range.sublist List.filter_sublist
  have bal := balance w bounds pairs
  have cnt : w.countP (fun x => odd6 x == b) = 24 := by
    have splitCount (l : List Nat) :
        l.countP odd6 + l.countP (fun x => !odd6 x) = l.length := by
      induction l with
      | nil => simp
      | cons x xs ih => cases e : odd6 x <;> simp [e] <;> omega
    have := splitCount w
    cases b
    · simp; change w.countP (fun x => !odd6 x) = 24; omega
    · simp; change w.countP odd6 = 24; omega
  have eq : ((columns b).filter w.contains).length = w.countP (fun x => odd6 x == b) := by
    rw [List.countP_eq_length_filter]
    apply Nat.le_antisymm
    · apply List.Nodup.length_le_of_subset (no.sublist List.filter_sublist)
      intro x hx
      simp only [columns,List.mem_filter,List.contains_iff_mem] at hx ⊢
      exact ⟨hx.2,hx.1.2⟩
    · apply List.Nodup.length_le_of_subset (nd.sublist List.filter_sublist)
      intro x hx
      simp only [columns,List.mem_filter,List.contains_iff_mem,List.mem_range] at hx ⊢
      exact ⟨⟨bounds x hx.1,hx.2⟩,hx.1⟩
  have part := partition (columns b) w (fun _ => true)
  have trivialFilter (l : List Nat) : l.filter (fun _ => true) = l := by
    induction l with
    | nil => rfl
    | cons x xs ih => simp [ih]
  simp only [List.countP_eq_length_filter, trivialFilter] at part
  have total : (columns b).length = 32 := by cases b <;> decide
  unfold missing
  omega

def mult (z : Nat) := (adjacent 0 z).toNat + (adjacent 24 z).toNat +
  (adjacent 40 z).toNat + (adjacent 48 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 0) +
      (l.filter w.contains).countP (adjacent 24) +
      (l.filter w.contains).countP (adjacent 40) +
      (l.filter w.contains).countP (adjacent 48) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,mult] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 0 z) with a|a <;> rcases Bool.eq_false_or_eq_true (adjacent 24 z) with b|b <;> rcases Bool.eq_false_or_eq_true (adjacent 40 z) with c|c <;> rcases Bool.eq_false_or_eq_true (adjacent 48 z) with d|d <;>
      simp only [a,b,c,d,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) := ∀ z ∈ columns true, ¬bad w z = true
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0,24,40,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs true
  have paid := charge w (columns true)
  have total : (columns true).countP (fun z => decide (0 < mult z)) = 16 := by decide +kernel
  have bound (p : Nat) (hp : p ∈ [0,24,40,48]) :
      ((columns true).filter w.contains).countP (adjacent p) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (degree p hp)
  have h0 := bound 0 (by decide)
  have h1 := bound 24 (by decide)
  have h2 := bound 40 (by decide)
  have h3 := bound 48 (by decide)
  exact List.countP_eq_zero.mp (show (columns true).countP (bad w) = 0 by omega)
end Q7.Orbit000356
namespace Q7.Orbit000356
abbrev Path := Fin 52 → Bool × Fin 64
abbrev pack (x : Fin 64) := x.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_lt (x : Fin 64) : pack x < 64 := x.isLt
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_injective : Function.Injective pack := fun _ _ e => Fin.ext e
abbrev col (p : Path) (i : Fin 52) := pack (p i).2
abbrev Good (p : Path) := Function.Injective p ∧ ∀ i j,
  ((p i).1=(p j).1 ∧ adjacent (col p i) (col p j)) ∨ ((p i).1≠(p j).1 ∧ (p i).2=(p j).2) ↔
  i.val+1=j.val ∨ j.val+1=i.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem adj_pack (x y : Fin 64) : adjacent (pack x) (pack y) ↔ adjacent (pack x) (pack y) := Iff.rfl
def Ports (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47) :=
  [col p ⟨a,by omega⟩,col p ⟨a+1+b+1,by omega⟩,
   col p ⟨a+1+b+1+c,by omega⟩,col p ⟨a+1+b+1+c+1+d+1,by omega⟩]

def side (p : Path) (k l m n : Nat) (i : Nat) :=
  if i ≤ k ∨ (l < i ∧ i ≤ m) ∨ n < i then (p 0).1 else !(p 0).1


def Shape (p : Path) (a b c d e : Nat) :=
    ∀ i, (p i).1 = side p a (a+b+1) (a+b+c+2) (a+b+c+d+3) i.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sides (p : Path) (a b c d e : Nat) (_ : a+b+c+d+e=47) (sh : Shape p a b c d e) :
    ∀ i, (p i).1 = side p a (a+b+1) (a+b+c+2) (a+b+c+d+3) i.val := sh
structure Cuts where
  k : Nat
  l : Nat
  m : Nat
  n : Nat
  kl : k+1 < l
  lm : l+1 < m
  mn : m+1 < n
  hi : n < 51

def Cuts.cross (t : Cuts) (i : Nat) := i=t.k ∨ i=t.l ∨ i=t.m ∨ i=t.n
def Cuts.rank (t : Cuts) (i : Nat) :=
  if i ≤ t.k then i else if i ≤ t.l then i-1 else if i ≤ t.m then i-2 else if i ≤ t.n then i-3 else i-4

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem step (t : Cuts) (p : Path) (ord : Good p)
    (sh : ∀ i, (p i).1 = side p t.k t.l t.m t.n i.val)
    (i j : Fin 52) (ij : i.val+1=j.val) :
    (t.cross i.val ∧ t.rank i.val = t.rank j.val ∧ col p i = col p j ∧ (p i).1 ≠ (p j).1) ∨
    (¬t.cross i.val ∧ t.rank i.val + 1 = t.rank j.val ∧ adjacent (col p i) (col p j)) := by
  have a := t.kl
  have b := t.lm
  have c := t.mn
  have dh : (p i).1 ≠ (p j).1 ↔ t.cross i.val := by
    rw [sh,sh]
    unfold side Cuts.cross
    split <;> split <;> simp <;> omega
  rcases (ord.2 i j).mpr (Or.inl ij) with h | h
  · have nc := mt dh.mpr (fun z => z h.1)
    refine Or.inr ⟨nc,?_,(adj_pack _ _).mpr h.2⟩
    unfold Cuts.cross at nc
    unfold Cuts.rank
    repeat' first | omega | split
  · have cr := dh.mp h.1
    refine Or.inl ⟨cr,?_,congrArg pack h.2,h.1⟩
    unfold Cuts.cross at cr
    unfold Cuts.rank
    repeat' first | omega | split

def Cuts.pick (t : Cuts) (i : Fin 48) : Fin 52 :=
  ⟨if i.val ≤ t.k then i.val else if i.val+1 ≤ t.l then i.val+1 else
    if i.val+2 ≤ t.m then i.val+2 else if i.val+3 ≤ t.n then i.val+3 else i.val+4,
    by repeat' first | omega | split⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.right (t : Cuts) (i : Fin 48) : t.rank (t.pick i) = i.val := by
  unfold pick rank
  simp only
  repeat' first | omega | split

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.bound (t : Cuts) (i : Fin 52) : t.rank i.val < 48 := by
  have := t.kl; have := t.lm; have := t.mn; have := t.hi
  unfold rank
  repeat' first | omega | split

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.fiber (t : Cuts) (i j : Fin 52) (le : i.val < j.val) :
    t.rank i.val = t.rank j.val → i.val+1=j.val := by
  have := t.kl; have := t.lm; have := t.mn
  unfold rank
  repeat' first | omega | split | intro

structure Trace (t : Cuts) (p : Path) : Prop where
  ord : Good p
  sh : ∀ i, (p i).1 = side p t.k t.l t.m t.n i.val

variable {t : Cuts} {p : Path}
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.same (h : Trace t p) (i j : Fin 52) :
    col p i = col p j ↔ t.rank i.val = t.rank j.val := by
  have f : ∀ u v : Fin 52, u.val + 1 = v.val →
      (col p u = col p v ↔ t.rank u.val = t.rank v.val) := by
    intro u v uv
    rcases step t p h.ord h.sh u v uv with a|a
    · exact iff_of_true a.2.2.1 a.2.1
    · have ne : col p u ≠ col p v := by
        intro eq
        have ad := a.2.2
        rw [eq, adjacent,Nat.xor_self] at ad
        contradiction
      exact iff_of_false ne (by have := a.2.1; omega)
  constructor
  · intro eq
    by_cases s : (p i).1 = (p j).1
    · rw [h.ord.1 (Prod.ext s (pack_injective eq))]
    rcases (h.ord.2 i j).mp (Or.inr ⟨s,pack_injective eq⟩) with a|a
    · exact (f i j a).mp eq
    · exact ((f j i a).mp eq.symm).symm
  · intro e
    by_cases l : i.val < j.val
    · exact (f i j (t.fiber i j l e)).mpr e
    by_cases g : j.val < i.val
    · exact ((f j i (t.fiber j i g e.symm)).mpr e.symm).symm
    rw [show i=j from Fin.ext (by omega)]

def walk (t : Cuts) (p : Path) := List.ofFn fun i : Fin 48 => col p (t.pick i)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.mem (h : Trace t p) (x : Nat) : x ∈ walk t p ↔ ∃ i, col p i = x := by
  rw [walk,List.mem_ofFn]
  constructor
  · rintro ⟨i,rfl⟩; exact ⟨_,rfl⟩
  · rintro ⟨i,rfl⟩
    exact ⟨⟨_,t.bound i⟩,(h.same _ _).mpr (t.right _)⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.nd (h : Trace t p) : (walk t p).Nodup := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj lt eq
  simp only [walk,List.getElem_ofFn] at eq
  have e := (h.same _ _).mp eq
  rw [t.right,t.right] at e
  exact Nat.ne_of_lt lt e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem paired_fn {n : Nat} (f : Fin n → Nat) (even : n%2 = 0)
    (adj : ∀ i j, i.val+1=j.val → adjacent (f i) (f j)) : paired (List.ofFn f) := by
  match n with
  | 0 => simp [paired]
  | 1 => omega
  | n+2 =>
    rw [List.ofFn_succ,List.ofFn_succ,paired]
    exact ⟨adj 0 (Fin.succ 0) rfl,paired_fn _ (by omega) (fun i j e =>
      adj i.succ.succ j.succ.succ (by simp; omega))⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.pairs (h : Trace t p) : paired (walk t p) := by
  apply paired_fn _ (by decide)
  intro i j ij
  have r := t.right j
  have pos : 0 < (t.pick j).val := by
    apply Classical.byContradiction; intro e
    rw [show (t.pick j).val=0 by omega] at r
    simp [Cuts.rank] at r
    omega
  let v : Fin 52 := ⟨(t.pick j).val - 1,by omega⟩
  have ev : v.val+1=(t.pick j).val := by simp [v]; omega
  rcases step t p h.ord h.sh v (t.pick j) ev with a|a
  · have ne : (t.pick j).val ≠ 0 := by omega
    have pick_first : ∀ u : Fin 52, t.rank u.val = j.val → (t.pick j).val ≤ u.val := by
      intro u
      unfold Cuts.rank Cuts.pick
      simp only
      repeat' first | omega | split | intro
    have := pick_first v (a.2.1.trans r)
    omega
  · have eq := (h.same v (t.pick i)).mpr (by rw [t.right]; have := a.2.1; omega)
    rw [← eq]
    exact a.2.2

def Double (p : Path) (x : Nat) := ∃ i j : Fin 52, i.val+1=j.val ∧
  col p i = x ∧ col p j = x ∧ (p i).1 ≠ (p j).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.doubled (h : Trace t p) (i : Fin 52) (cr : t.cross i.val) : Double p (col p i) := by
  have b : i.val < 51 := by
    have := t.kl; have := t.lm; have := t.mn; have := t.hi
    unfold Cuts.cross at cr
    omega
  let j : Fin 52 := ⟨i.val+1,by omega⟩
  rcases step t p h.ord h.sh i j rfl with a|a
  · exact ⟨i,j,rfl,rfl,a.2.2.1.symm,a.2.2.2⟩
  · exact (a.1 cr).elim

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.degree (h : Trace t p) (x : Nat) (dbl : Double p x) :
    (walk t p).countP (adjacent x) ≤ 2 := by
  obtain ⟨i,j,ij,ci,cj,ne⟩ := dbl
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(j.val+1)%52,by omega⟩
  rw [List.countP_eq_length_filter]
  suffices sub : (walk t p).filter (adjacent x) ⊆ [col p l,col p r] from
    (h.nd.sublist List.filter_sublist).length_le_of_subset sub
  intro y mem
  obtain ⟨m,a⟩ := List.mem_filter.mp mem
  obtain ⟨v,rfl⟩ := (h.mem y).mp m
  have sep : col p v ≠ x := by
    intro eq
    rw [eq,adjacent,Nat.xor_self] at a
    contradiction
  have vi : v ≠ i := fun e => sep (e ▸ ci)
  have vj : v ≠ j := fun e => sep (e ▸ cj)
  have close : ∀ u, col p u = x → (p u).1 = (p v).1 →
      u.val+1=v.val ∨ v.val+1=u.val := by
    intro u c s
    rw [← c] at a
    exact (h.ord.2 u v).mp (Or.inl ⟨s,(adj_pack _ _).mp a⟩)
  by_cases si : (p i).1 = (p v).1
  · have := close i ci si
    have eq : v = l := Fin.ext (by simp [l]; omega)
    exact List.mem_cons.mpr (Or.inl (congrArg (col p) eq))
  · have sj : (p j).1 = (p v).1 := by
      cases e : (p i).1 <;> cases f : (p j).1 <;> cases g : (p v).1 <;> simp_all
    have := close j cj sj
    have eq : v = r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show j.val+1<52 by omega)]; omega)
    simp [eq]

def cutsOf (a b c d e : Nat) (len : a+b+c+d+e=47) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) :
    Cuts := ⟨a,a+b+1,a+b+c+2,a+b+c+d+3,by omega,by omega,by omega,by omega⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem port_double {a b c d e : Nat} {len : a+b+c+d+e=47} {hb : 2≤b} {hc : 2≤c} {hd : 2≤d}
    (h : Trace (cutsOf a b c d e len hb hc hd) p) (x : Nat)
    (hx : x ∈ Ports p a b c d e len) : Double p x := by
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false] at hx
  have after : ∀ i : Fin 52, i.val = a+1+b+1 ∨ i.val = a+1+b+1+c+1+d+1 → Double p (col p i) := by
    intro i e1
    let j : Fin 52 := ⟨i.val-1,by omega⟩
    have cr : (cutsOf a b c d e len hb hc hd).cross j.val := by
      simp only [Cuts.cross,cutsOf,j]
      rcases e1 with e1|e1
      · right; left; omega
      · right; right; right; omega
    rcases step _ _ h.ord h.sh j i (by simp [j]; omega) with g|g
    · rw [← g.2.2.1]; exact h.doubled j cr
    · exact (g.1 cr).elim
  rcases hx with rfl|rfl|rfl|rfl
  · exact h.doubled _ (Or.inl rfl)
  · exact after _ (Or.inl rfl)
  · apply h.doubled; right; right; left; simp [cutsOf]; omega
  · exact after _ (Or.inr rfl)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bridge (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47)
    (ord : Good p) (sh : Shape p a b c d e) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d)
    (ports : Ports p a b c d e len = [0,24,40,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x (ports.symm ▸ hx))

end Q7.Orbit000356
namespace Cert000356
def Valid (f : Nat → Bool) (c : Nat) : Prop :=
  ∃ k, c.testBit k ∧ f (k / 2) = (k % 2 == 0)

def pos (i : Nat) := 2^(2*i)
def neg (i : Nat) := 2^(2*i+1)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem resolve (f : Nat → Bool) (a b i : Nat) (u : Valid f a) (v : Valid f b) :
    Valid f ((a ^^^ pos i) ||| (b ^^^ neg i)) := by
  obtain ⟨x,hx,ex⟩ := u
  obtain ⟨y,hy,ey⟩ := v
  by_cases h : 2*i=x
  · by_cases g : 2*i+1=y
    · subst x y
      rw [show 2*i/2=i by omega,show 2*i%2=0 by omega] at ex
      rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega] at ey
      simp_all
    · exact ⟨y,by simp [Nat.testBit_or,Nat.testBit_xor,neg,g,hy],ey⟩
  · exact ⟨x,by simp [Nat.testBit_or,Nat.testBit_xor,pos,h,hx],ex⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem empty (f : Nat → Bool) (h : Valid f 0) : False := by
  obtain ⟨k,hk,_⟩ := h
  simp at hk
end Cert000356
namespace Cert000356
open Q7.Orbit000356
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,24,40,48]
def pin (x : Nat) := ports.contains x
def goodNs (x : Nat) (ns : List Nat) : Prop :=
  ns.Nodup ∧ ∀ y ∈ ns, adjacent x y = true
instance (x ns) : Decidable (goodNs x ns) := by unfold goodNs; infer_instance

def present (f : Assignment) (x : Nat) := f (slot x 0) = true ∨ f (slot x 1) = true

structure Model (f : Assignment) : Prop where
  port : ∀ x s, x ∈ ports → s < 2 → f (slot x s) = true
  sep : ∀ x, x < 64 → x ∉ ports → f (slot x 0) = true → f (slot x 1) = true → False
  upper : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 2 else 3) → f (slot x s) = true →
    (∀ y ∈ ns, f (slot y s) = true) → False
  lower : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 6 else 5) → f (slot x s) = true →
    (s = 0 ∧ f (endpoint x) = true) ∨ ∃ y ∈ ns, f (slot y s) = true
  bit : ∀ x i, x < 64 → i < 6 → f (endpoint x) = true → f (digit x i) = true
  conflict : ∀ k, k < 12 → f (193+2*k) = true → f (194+2*k) = true → False
  forced : ∀ x, x ∈ columns true → 2 ≤ mult x → ¬present f x
  filled : ∀ x, x ∈ columns true → mult x = 0 → present f x

def lits (g : Nat → Nat) : List Nat → Nat
  | [] => 0
  | x::xs => g x ||| lits g xs

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem left {f : Assignment} {a b} (h : Valid f a) : Valid f (a ||| b) := by
  obtain ⟨k,t,e⟩ := h
  exact ⟨k,by simp [Nat.testBit_or,t],e⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem right {f : Assignment} {a b} (h : Valid f b) : Valid f (a ||| b) := by
  rw [Nat.or_comm]; exact left h
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem posOk {f : Assignment} {i} (h : f i = true) : Valid f (pos i) :=
  ⟨2*i,by simp [pos],by rw [show 2*i/2=i by omega,show 2*i%2=0 by omega];exact h⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem negOk {f : Assignment} {i} (h : f i ≠ true) : Valid f (neg i) :=
  ⟨2*i+1,by simp [neg],by rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega];exact Bool.eq_false_iff.mpr h⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem anyOk {f : Assignment} {g xs x} (mem : x ∈ xs) (h : Valid f (g x)) : Valid f (lits g xs) := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    rw [lits]
    rcases List.mem_cons.mp mem with rfl|m
    · exact left h
    · exact right (ih m)

namespace Model
variable {f : Assignment} (m : Model f)
include m
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pinC (x s : Nat) (h : x ∈ ports ∧ s < 2) : Valid f (pos (slot x s)) :=
  posOk (m.port x s h.1 h.2)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sepC (x : Nat) (h : x < 64 ∧ x ∉ ports) : Valid f (neg (slot x 0) ||| neg (slot x 1)) := by
  by_cases a : f (slot x 0)
  · exact right (negOk (m.sep x h.1 h.2 a))
  exact left (negOk a)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem upC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 2 else 3)) :
    Valid f (neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · apply right
    apply Classical.byContradiction
    intro no
    apply m.upper x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a
    intro y hy
    exact Classical.byContradiction (fun ne => no (anyOk (g:=fun z => neg (slot z s)) hy (negOk ne)))
  exact left (negOk a)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem lowC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 6 else 5)) :
    Valid f (neg (slot x s) ||| (if s = 0 then pos (endpoint x) else 0) |||
      lits (fun y => pos (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · rcases m.lower x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a with ⟨rfl,b⟩|⟨y,hy,b⟩
    · exact left (right (posOk b))
    · exact right (anyOk (g:=fun z => pos (slot z s)) hy (posOk b))
  exact left (left (negOk a))
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bitC (x i : Nat) (h : x < 64 ∧ i < 6) : Valid f (neg (endpoint x) ||| pos (digit x i)) := by
  by_cases a : f (endpoint x)
  · exact right (posOk (m.bit x i h.1 h.2 a))
  exact left (negOk a)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem conC (k : Nat) (h : k < 12) : Valid f (neg (193+2*k) ||| neg (194+2*k)) := by
  by_cases a : f (193+2*k)
  · exact right (negOk (m.conflict k h a))
  exact left (negOk a)
def both (x : Nat) := pos (slot x 0) ||| pos (slot x 1)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem forcedC (x s : Nat) (h : x ∈ columns true ∧ 2 ≤ mult x ∧ s < 2) :
    Valid f (neg (slot x s)) := by
  apply negOk
  intro yes
  apply m.forced x h.1 h.2.1
  have := h.2.2
  rcases (show s = 0 ∨ s = 1 by omega) with rfl|rfl
  · exact Or.inl yes
  · exact Or.inr yes
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem filledC (x : Nat) (h : x ∈ columns true ∧ mult x = 0) :
    Valid f (both x) := by
  exact (m.filled x h.1 h.2).elim (fun a => left (posOk a)) (fun a => right (posOk a))
end Model
end Cert000356
namespace Q7.Orbit000356
open Cert000356
def layer (p : Path) (i : Fin 52) : Nat := if (p i).1 = (p 0).1 then 0 else 1
def Seen (p : Path) (x s : Nat) := ∃ i, col p i = x ∧ layer p i = s
def EndAt (p : Path) (x : Nat) := col p 0 = x ∨ col p 51 = x

structure Physical (t : Cuts) (p : Path) : Prop extends Trace t p where
  dbl : ∀ x ∈ ports, Double p x
  only : ∀ i : Fin 52, t.cross i.val → col p i ∈ ports

variable {p : Path} {t : Cuts}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem physical {a b c d e : Nat} (len : a+b+c+d+e=47) (ord : Good p) (sh : Shape p a b c d e)
    (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) (portsEq : Ports p a b c d e len = ports) :
    Physical (cutsOf a b c d e len hb hc hd) p := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h, fun x hx => port_double h x (portsEq.symm ▸ hx), ?_⟩
  intro i cr
  have hit : ∀ j : Fin 52, i.val+1=j.val → col p i = col p j := by
    intro j e1
    rcases step _ _ ord h.sh i j e1 with g|g
    · exact g.2.2.1
    · exact (g.1 cr).elim
  rw [←portsEq]
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false]
  simp only [Cuts.cross,cutsOf] at cr
  rcases cr with f|f|f|f
  · left; exact congrArg (col p) (Fin.ext f)
  · right; left; apply hit; simp; omega
  · right; right; left; apply congrArg (col p); apply Fin.ext; simp; omega
  · right; right; right; apply hit; simp; omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem layer_eq (p : Path) (i j : Fin 52) : layer p i = layer p j ↔ (p i).1 = (p j).1 := by
  unfold layer
  cases (p i).1 <;> cases (p j).1 <;> cases (p 0).1 <;> decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem layer_lt (p : Path) (i : Fin 52) : layer p i < 2 := by unfold layer; split <;> decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem col_lt (p : Path) (i : Fin 52) : col p i < 64 := pack_lt (p i).2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.endLayer (h : Physical t p) : layer p 51 = 0 := by
  have e := h.sh 51
  rw [side,if_pos (by right; right; exact t.hi)] at e
  exact if_pos e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.both (h : Physical t p) (x s : Nat) (hx : x ∈ ports) (hs : s < 2) :
    Seen p x s := by
  obtain ⟨i,j,_,a,b,c⟩ := h.dbl x hx
  have ne := mt (layer_eq p i j).mp c
  have := layer_lt p i
  have := layer_lt p j
  by_cases g : layer p i = s
  · exact ⟨i,a,g⟩
  exact ⟨j,b,by omega⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.sameCol (h : Physical t p) (i j : Fin 52) (eq : col p i = col p j) (ne : i ≠ j) :
    col p i ∈ ports := by
  have dif : (p i).1 ≠ (p j).1 := fun e => ne (h.ord.1 (Prod.ext e (pack_injective eq)))
  have cross : ∀ u v : Fin 52, u.val+1=v.val → col p u = col p v → col p u ∈ ports := by
    intro u v uv e
    rcases step _ _ h.ord h.sh u v uv with g|g
    · exact h.only u g.1
    · have := (h.toTrace.same u v).mp e
      have := g.2.1
      omega
  rcases (h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective eq⟩) with a|a
  · exact cross i j a eq
  · rw [eq]; exact cross j i a eq.symm

def color (p : Path) (i : Fin 52) : Bool := odd6 (col p i) != (p i).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem flipSix (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.opp (h : Physical t p) : odd6 (col p 0) ≠ odd6 (col p 51) := by
  have flip : ∀ i j : Fin 52, i.val+1=j.val → color p j = !(color p i) := by
    intro i j ij
    unfold color
    rcases (h.ord.2 i j).mpr (Or.inl ij) with ⟨s,a⟩|⟨s,a⟩
    · have e := flipSix _ _ (col_lt p i) ((adj_pack _ _).mpr a)
      rw [s]
      revert e
      change (odd6 (col p i) != odd6 (col p j)) = true → _
      cases odd6 (col p i) <;> cases odd6 (col p j) <;> cases (p j).1 <;> decide
    · rw [show col p i = col p j from congrArg pack a,Bool.eq_not_of_ne s]
      cases odd6 (col p j) <;> cases (p j).1 <;> decide
  have parity : ∀ n (hn : n < 52), color p ⟨n,hn⟩ =
      if n%2=0 then color p 0 else !(color p 0) := by
    intro n
    induction n with
    | zero => intro; rfl
    | succ n ih =>
      intro hn
      rw [flip ⟨n,by omega⟩ ⟨n+1,hn⟩ rfl,ih]
      split <;> split <;> first | omega | simp
  have e : color p 51 = !(color p 0) := parity 51 (by decide)
  have s : (p 51).1 = (p 0).1 := (layer_eq p 51 0).mp (by rw [h.endLayer];simp [layer])
  intro eq
  unfold color at e
  rw [eq,s] at e
  exact (Bool.not_eq_self _).mp e.symm

open scoped Classical
noncomputable def assign (p : Path) (n : Nat) : Bool := by
  classical
  exact decide (if n ≤ 128 then Seen p ((n-1)%64) ((n-1)/64)
                else if n ≤ 192 then EndAt p (n-129)
                else ∃ x i, EndAt p x ∧ i < 6 ∧ digit x i = n)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem cell {x s : Nat} (hx : x < 64) (hs : s < 2) :
    assign p (slot x s) = true ↔ Seen p x s := by
  unfold assign slot
  rw [decide_eq_true_eq,if_pos (by omega),show (1+x+64*s-1)%64 = x by omega,
    show (1+x+64*s-1)/64 = s by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem atEnd {x : Nat} (hx : x < 64) : assign p (endpoint x) = true ↔ EndAt p x := by
  unfold assign endpoint
  rw [decide_eq_true_eq,if_neg (by omega),if_pos (by omega),show 129+x-129=x by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bits {x i : Nat} (hx : x < 64) (hi : i < 6) (a : assign p (endpoint x) = true) :
    assign p (digit x i) = true := by
  have lo : 192 < digit x i := by unfold digit; omega
  unfold assign
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)]
  exact ⟨x,i,(atEnd hx).mp a,hi,rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.conflict (h : Physical t p) (k : Nat) (_ : k < 12)
    (a : assign p (193+2*k) = true) (b : assign p (194+2*k) = true) : False := by
  unfold assign at a b
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)] at a b
  obtain ⟨x,i,ex,hi,dx⟩ := a
  obtain ⟨y,j,ey,hj,dy⟩ := b
  unfold digit at dx dy
  have eq : odd6 x = odd6 y ∧ i = j := by
    cases px : odd6 x <;> cases py : odd6 y <;>
      cases bx : x.testBit i <;> cases byy : y.testBit j <;>
      simp only [px,py,bx,byy,Bool.toNat_false,Bool.toNat_true] at dx dy <;> simp <;> omega
  have xy : x = y := by
    have neq := h.opp
    rcases ex with rfl|rfl <;> rcases ey with rfl|rfl <;> first | rfl | exact (neq eq.1).elim | exact (neq eq.1.symm).elim
  rw [xy,eq.2] at dx
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.present_iff (h : Physical t p) {x : Nat} (hx : x<64) :
    present (assign p) x ↔ x ∈ walk t p := by
  rw [present, cell hx (by decide),cell hx (by decide), h.toTrace.mem]
  constructor
  · rintro (⟨i,e,_⟩ | ⟨i,e,_⟩) <;> exact ⟨i,e⟩
  · rintro ⟨i,e⟩
    have := layer_lt p i
    by_cases a : layer p i = 0
    · exact Or.inl ⟨i,e,a⟩
    · exact Or.inr ⟨i,e,by omega⟩
end Q7.Orbit000356
namespace Q7.Orbit000356
open Cert000356
variable {p : Path} {t : Cuts}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem adjBound {x y : Nat} (bx : x < 64) (a : adjacent x y) : y < 64 := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => decide ((i.val ^^^ k) < 64)) = true := by decide
  have g := List.all_eq_true.mp (all ⟨x,bx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp [← Nat.xor_assoc] at g
  exact g

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sixCap {x : Nat} {ys : List Nat} (nd : ys.Nodup) (ad : ∀ y ∈ ys, adjacent x y) :
    ys.length ≤ 6 := by
  apply List.Nodup.length_le_of_subset nd (l₂:=[1,2,4,8,16,32].map (fun z => x ^^^ z))
  intro y hy
  exact List.mem_map.mpr ⟨x ^^^ y,List.contains_iff_mem.mp (ad y hy),
    by rw [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.upper (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 2 else 3)
    (a : assign p (slot x s)) (all : ∀ y ∈ ns, assign p (slot y s) = true) : False := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(i.val+1)%52,by omega⟩
  have close : ∀ j : Fin 52, (i.val+1=j.val ∨ j.val+1=i.val) →
      col p j ∈ [col p l,col p r] := by
    intro j e
    rcases e with e|e
    · have g : j=r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show i.val+1<52 by omega)]; omega)
      simp [g]
    · have g : j=l := Fin.ext (by simp [l]; omega)
      simp [g]
  have sub : ns ⊆ [col p l,col p r] := by
    intro y hy
    have adj := n.2 y hy
    obtain ⟨j,cj,lj⟩ := (cell (adjBound bx adj) bs).mp (all y hy)
    rw [← ci,← cj] at adj
    rw [← cj]
    exact close j ((h.ord.2 i j).mp (Or.inl ⟨(layer_eq p i j).mp (li.trans lj.symm),
      (adj_pack _ _).mp adj⟩))
  split at sz
  · rename_i hit
    have hp : x ∈ ports := List.contains_iff_mem.mp hit
    have xx : x ∉ ns := by
      intro hx
      have ad := n.2 x hx
      rw [adjacent,Nat.xor_self] at ad; contradiction
    have ox : x ∈ [col p l,col p r] := by
      obtain ⟨j,cj,lj⟩ := h.both x (1-s) hp (by omega)
      have dif : (p i).1 ≠ (p j).1 := by
        intro e
        have := (layer_eq p i j).mpr e
        omega
      rw [← cj]
      exact close j ((h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective (ci.trans cj.symm)⟩))
    have b := (List.nodup_cons.mpr ⟨xx,n.1⟩).length_le_of_subset (List.cons_subset.mpr ⟨ox,sub⟩)
    simp [sz] at b
  · have b := n.1.length_le_of_subset sub
    simp [sz] at b

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.lower (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 6 else 5)
    (a : assign p (slot x s)) :
    (s = 0 ∧ assign p (endpoint x) = true) ∨ ∃ y ∈ ns, assign p (slot y s) = true := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  by_cases lo : i = 0
  · subst i
    exact Or.inl ⟨by simpa [layer] using li.symm,(atEnd bx).mpr (Or.inl ci)⟩
  by_cases hi : i = 51
  · subst i
    exact Or.inl ⟨li.symm.trans h.endLayer,(atEnd bx).mpr (Or.inr ci)⟩
  right
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨i.val+1,by omega⟩
  have le : l.val+1=i.val := by simp [l]; omega
  have re : i.val+1=r.val := rfl
  have lr : col p l ≠ col p r := by
    intro eq
    have := t.fiber l r (by omega) ((h.toTrace.same l r).mp eq)
    omega
  apply Classical.byContradiction
  intro no
  have near : ∀ j : Fin 52, i.val+1=j.val ∨ j.val+1=i.val →
      (col p j = x ∧ x ∈ ports) ∨ (adjacent x (col p j) = true ∧ col p j ∉ ns) := by
    intro j ij
    rcases (h.ord.2 i j).mpr ij with ⟨sl,adj⟩|⟨dif,eq⟩
    · right
      refine ⟨ci ▸ (adj_pack _ _).mpr adj,?_⟩
      intro mem
      exact no ⟨_,mem,(cell (col_lt p j) bs).mpr ⟨j,rfl,((layer_eq p i j).mpr sl).symm.trans li⟩⟩
    · have same : col p i = col p j := congrArg pack eq
      exact Or.inl ⟨same.symm.trans ci,ci ▸ h.sameCol i j same (by omega)⟩
  have six : ∀ y, adjacent x y → y ∉ ns → ns.length ≤ 5 := by
    intro y ad ny
    have b := sixCap (x:=x) (List.nodup_cons.mpr ⟨ny,n.1⟩) (by
      intro z hz
      rcases List.mem_cons.mp hz with rfl|m
      · exact ad
      exact n.2 _ m)
    simp at b
    omega
  have u := near l (Or.inr le)
  have v := near r (Or.inl re)
  simp only [pin,List.contains_iff_mem] at sz
  rcases u with ⟨u,hp⟩|⟨u,nu⟩ <;> rcases v with ⟨v,hq⟩|⟨v,nv⟩
  · exact lr (u.trans v.symm)
  · rw [if_pos hp] at sz; have := six _ v nv; omega
  · rw [if_pos hq] at sz; have := six _ u nu; omega
  · have nd : (col p l :: col p r :: ns).Nodup :=
      List.nodup_cons.mpr ⟨by simp [lr,nu],List.nodup_cons.mpr ⟨nv,n.1⟩⟩
    have b := sixCap (x:=x) nd (by
      intro z hz
      simp only [List.mem_cons] at hz
      rcases hz with rfl|rfl|m
      · exact u
      · exact v
      exact n.2 _ m)
    simp at b
    split at sz <;> omega
end Q7.Orbit000356
namespace Q7.Orbit000356
open Cert000356
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 24 40 48 = [0, 0, 0, 3, 5, 6] := by decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.model (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b) :
    Model (assign p) := by
  refine ⟨?_,?_,h.upper,h.lower,fun _ _ => bits,h.conflict,?_,?_⟩
  · intro x s hx hs
    have bx : x<64 := by
      simp [ports] at hx;omega
    exact (cell bx hs).mpr (h.both x s hx hs)
  · intro x bx out a b
    obtain ⟨i,ci,li⟩ := (cell bx (by decide)).mp a
    obtain ⟨j,cj,lj⟩ := (cell bx (by decide)).mp b
    apply out
    rw [← ci]
    exact h.sameCol i j (ci.trans cj.symm) (by intro e; subst j;omega)
  · intro x hx h2 yes
    have bx := List.mem_range.mp (List.mem_filter.mp hx).1
    have mem := (h.present_iff bx).mp yes
    apply cut true x hx
    simp [bad,mem,h2]
  · intro x hx h0
    have bx := List.mem_range.mp (List.mem_filter.mp hx).1
    apply (h.present_iff bx).mpr
    apply Classical.byContradiction
    intro no
    apply cut true x hx
    simp [bad,no,h0]
end Q7.Orbit000356
namespace Q7.Orbit000356
open Cert000356
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem physicalSet {p : Path} {a b c d e : Nat} (len : a+b+c+d+e=47) (ord : Good p) (sh : Shape p a b c d e)
    (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) (portsEq : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ ports) :
    Physical (cutsOf a b c d e len hb hc hd) p := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h, fun x hx => port_double h x ((portsEq x).mpr hx), ?_⟩
  intro i cr
  have hit : ∀ j : Fin 52, i.val+1=j.val → col p i = col p j := by
    intro j e1
    rcases step _ _ ord h.sh i j e1 with g|g
    · exact g.2.2.1
    · exact (g.1 cr).elim
  apply (portsEq _).mp
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false]
  simp only [Cuts.cross,cutsOf] at cr
  rcases cr with f|f|f|f
  · left; exact congrArg (col p) (Fin.ext f)
  · right; left; apply hit; simp; omega
  · right; right; left; apply congrArg (col p); apply Fin.ext; simp; omega
  · right; right; right; apply hit; simp; omega


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bridgeSet (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47)
    (ord : Good p) (sh : Shape p a b c d e) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d)
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0, 24, 40, 48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))


end Q7.Orbit000356

open Q7.Orbit000356 Cert000356



namespace ReplayFast

def Sat (f : Nat → Bool) (m : Nat) : Prop :=
  ∃ i, m.testBit i = true ∧ f (i / 2) = (i % 2 == 0)

def merge (x y k : Nat) : Nat :=
  (x ^^^ (2 ^ (2 * k))) ||| (y ^^^ (2 ^ (2 * k + 1)))

theorem merge_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) (b : Sat f y) (k : Nat) :
    Sat f (merge x y k) := by
  obtain ⟨i, h, e⟩ := a
  obtain ⟨j, g, d⟩ := b
  by_cases u : 2 * k = i
  · by_cases v : 2 * k + 1 = j
    · subst i j
      have e' : f k = true := by simpa [Nat.mul_div_cancel_left _ (by decide : 0 < 2)] using e
      have d' : f k = false := by
        have h1 : (2 * k + 1) / 2 = k := by omega
        have h2 : (2 * k + 1) % 2 = 1 := by omega
        rw [h1, h2] at d
        exact d
      rw [e'] at d'; cases d'
    · refine ⟨j, ?_, d⟩
      simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, v, g]
  · refine ⟨i, ?_, e⟩
    simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, u, h]

theorem or_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) : Sat f (x ||| y) := by
  obtain ⟨i, h, e⟩ := a
  exact ⟨i, by simp [Nat.testBit_or, h], e⟩

theorem refute {f : Nat → Bool} (h : Sat f 0) : False := by
  obtain ⟨i, a, _⟩ := h
  simp at a

def evenMask (n : Nat) : Nat := (4 ^ n - 1) / 3

theorem evenMask_succ (n : Nat) : evenMask (n + 1) = 1 + 4 * evenMask n := by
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
  unfold evenMask
  have h4 : 4 ^ (n + 1) = 4 * 4 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
  have hge : 1 ≤ 4 ^ n := Nat.one_le_pow n 4 (by decide)
  obtain ⟨q, hq⟩ := hdiv n
  omega

theorem evenMask_even (n : Nat) : ∀ k, (evenMask n).testBit k = true → k % 2 = 0 := by
  induction n with
  | zero => intro k hk; simp [evenMask] at hk
  | succ n ih =>
    intro k hk
    rw [evenMask_succ] at hk
    match k with
    | 0 => rfl
    | 1 =>
      have : (1 + 4 * evenMask n).testBit 1 = false := by
        rw [Nat.testBit_succ]
        have h1 : (1 + 4 * evenMask n) / 2 = 2 * evenMask n := by omega
        rw [h1, Nat.testBit_zero]
        have h2 : (2 * evenMask n) % 2 = 0 := by omega
        simp [h2]
      rw [this] at hk; cases hk
    | k + 2 =>
      rw [Nat.testBit_succ, Nat.testBit_succ] at hk
      have hdiv : (1 + 4 * evenMask n) / 2 / 2 = evenMask n := by omega
      rw [hdiv] at hk
      have := ih k hk
      omega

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

theorem res_sound {f : Nat → Bool} {n x y : Nat} (a : Sat f x) (b : Sat f y) :
    Sat f (res (evenMask n) x y) := by
  unfold res; dsimp only; split
  · rename_i hm
    have hm0 : ((x &&& (y >>> 1)) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm
    obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
    have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
    have hev : j % 2 = 0 := evenMask_even n j hmask
    have hj2 : j = 2 * (j / 2) := by omega
    rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
    exact merge_sound a b (j / 2)
  · split
    · rename_i hm2
      have hm0 : (((x >>> 1) &&& y) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm2
      obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
      have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
      have hev : j % 2 = 0 := evenMask_even n j hmask
      have hj2 : j = 2 * (j / 2) := by omega
      rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
      exact merge_sound b a (j / 2)
    · exact or_sound a

/-- Compact sparse clause decoder: packs 13-bit literal indices (supports up to 4,096 vars). -/
def mkLits : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 8191)) ||| mkLits n (v >>> 13)

inductive Store4 where
  | tip : Nat → Store4
  | node : Store4 → Store4 → Store4 → Store4 → Store4

def lf (v : Nat) : Store4 := .tip (mkLits 64 v)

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

def Good4 (f : Nat → Bool) (s : Store4) : Prop := ∀ i, Sat f (get4 s i)

theorem put4_sound {f : Nat → Bool} (n : Nat) {s : Store4} (h : Good4 f s) (i : Nat) {x : Nat} (hx : Sat f x) :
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

def Claims4 (f : Nat → Bool) : Store4 → Prop
  | .tip m => Sat f m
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
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  stepTok depth mask st (w >>> 15)

def runProg (depth : Nat) (mask : Nat) : Store4 × Nat → Prog → Store4 × Nat
  | st, .w4 a b c d =>
    let st := stepWord depth mask st a
    let st := stepWord depth mask st b
    let st := stepWord depth mask st c
    stepWord depth mask st d
  | st, .seq p q => runProg depth mask (runProg depth mask st p) q

theorem stepTok_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (tok : Nat) :
    Good4 f (stepTok depth (evenMask n) st tok).1 ∧ Sat f (stepTok depth (evenMask n) st tok).2 := by
  unfold stepTok; dsimp only; split
  · exact ⟨hs, ha⟩
  · split
    · exact ⟨hs, hs _⟩
    · split
      · exact ⟨hs, res_sound ha (hs _)⟩
      · exact ⟨put4_sound depth hs _ ha, ha⟩

theorem stepWord_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (w : Nat) :
    Good4 f (stepWord depth (evenMask n) st w).1 ∧ Sat f (stepWord depth (evenMask n) st w).2 := by
  unfold stepWord; dsimp only
  have h1 := stepTok_sound depth n hs ha (w &&& 32767)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 15) &&& 32767)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 15) >>> 15) &&& 32767)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 15) >>> 15) >>> 15)

theorem runProg_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (p : Prog) :
    Good4 f (runProg depth (evenMask n) st p).1 ∧ Sat f (runProg depth (evenMask n) st p).2 := by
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

/-- Chunked splice: transfers ONLY the changed live slots between independent kernel theorems,
    resetting Lean's WHNF cache so peak RAM stays flat across arbitrary numbers of chunks! -/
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

theorem finish_prog {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = 0) : False := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact refute h

theorem finish_target {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    {m : Nat} (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = m) : Sat f m := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact h


-- A source-format decoder only: returns the existing certified Prog, preserving each w4.
def packedGroup : Nat → Nat → Prog
  | 0, x =>
    let mask : Nat := 1152921504606846975
    .w4 (x &&& mask) ((x >>> 60) &&& mask)
      ((x >>> 120) &&& mask) (x >>> 180)
  | d + 1, x =>
    let n := 240 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 524288 in
private def s685280 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 105784551419033653416149022) (lf 57349) (lf 57349)) (node (lf 963870386419859607) (lf 2072701) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 62126769446959) (lf 3162451) (lf 62126769446959) (lf 62126769446959)) (lf 127008023109831)) (node (node (lf 40133852274697) (lf 16577781959) (lf 40133852274697) (lf 40133852274697)) (node (lf 990878240020267148) (lf 141304359002361) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 7986421815) (lf 3457393) (lf 7986421815) (lf 7986421815)) (lf 7449862223)) (node (node (lf 42333143932933) (lf 62129856897071) (lf 42333143932933) (lf 42333143932933)) (node (lf 10773132750418941878276) (lf 3408145) (lf 10773132750418941878276) (lf 10773132750418941878276)) (lf 1564859) (lf 14564368533)) (node (node (lf 7600842271574581174410) (lf 1135043461982617780) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 25841543503883) (lf 3391789) (lf 25841543503883) (lf 25841543503883)) (lf 7084410014100092207262) (lf 136904298930329))) (node (node (node (lf 2483200005) (lf 6510338141) (lf 2483200005) (lf 2483200005)) (node (lf 84626873552489231146975240) (lf 2089087) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 106114751783081) (lf 3293529) (lf 106114751783081) (lf 106114751783081)) (lf 99135754527523827993837576)) (node (node (lf 110511187370117) (lf 66528037642313) (lf 110511187370117) (lf 110511187370117)) (node (lf 86441664369572614550765582) (lf 141303956250817) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 16577388711) (lf 3375481) (lf 16577388711) (lf 16577388711)) (lf 999912930287337614)) (node (node (lf 95118293082253) (lf 140203907735783) (lf 95118293082253) (lf 95118293082253)) (node (lf 56628003282983) (lf 3326231) (lf 56628003282983) (lf 56628003282983)) (lf 12953493661) (lf 7986667591)) (node (node (lf 96766755192972) (lf 136905775440087) (lf 96766755192972) (lf 96766755192972)) (node (lf 1417261) (lf 3326259) (lf 1417261) (lf 1417261)) (lf 141300197744817) (lf 68725987057755))) (node (node (node (lf 1543626759) (lf 194620672491620) (lf 1543626759) (lf 1543626759)) (node (lf 50029859676187) (lf 141304358985951) (lf 50029859676187) (lf 50029859676187)) (node (lf 7084346957107568115856) (lf 3514795) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 12175328513094859710474)) (node (node (lf 1812062219) (lf 16846282987) (lf 1812062219) (lf 1812062219)) (node (lf 18144022470681) (lf 3326211) (lf 18144022470681) (lf 18144022470681)) (node (lf 35737953443865) (lf 3391869) (lf 35737953443865) (lf 35737953443865)) (lf 5167980561)) (node (node (lf 43431850270727) (lf 7584211053) (lf 43431850270727) (lf 43431850270727)) (node (lf 127005338427527) (lf 3473693) (lf 127005338427527) (lf 127005338427527)) (lf 35738356244527) (lf 53332287348809)) (node (node (lf 10182981059645284720644) (lf 113643749955258445950943320) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 11611185293) (lf 3408193) (lf 11611185293) (lf 11611185293)) (lf 11953940561512800755716) (lf 105180088500219139439820828))) (node (node (node (lf 13356032135) (lf 16443547845) (lf 13356032135) (lf 13356032135)) (node (lf 51129237069845) (lf 70927023808625) (lf 51129237069845) (lf 51129237069845)) (node (lf 7852171301) (lf 3539303) (lf 7852171301) (lf 7852171301)) (lf 7315628109)) (node (node (lf 13624500363) (lf 68727060930637) (lf 13624500363) (lf 13624500363)) (node (lf 35736342700049) (lf 3211529) (lf 35736342700049) (lf 35736342700049)) (node (lf 136902151184553) (lf 1294366) (lf 136902151184553) (lf 136902151184553)) (lf 185823505596500)) (node (node (lf 87420906365063) (lf 66528306044981) (lf 87420906365063) (lf 87420906365063)) (node (lf 89464347826477860678582308) (lf 3326245) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 106115691405487) (lf 103971162662587912732344344)) (node (node (lf 47830836387863) (lf 69827377979499) (lf 47830836387863) (lf 47830836387863)) (node (lf 105015105904783) (lf 3342663) (lf 105015105904783) (lf 105015105904783)) (lf 47834058006599) (lf 69825498701915)))) (node (node (node (node (lf 1106053) (lf 123710025162911) (lf 1106053) (lf 1106053)) (node (lf 13745439023113) (lf 68727329366109) (lf 13745439023113) (lf 13745439023113)) (node (lf 62125695672361) (lf 3293523) (lf 62125695672361) (lf 62125695672361)) (lf 1035945575865442438)) (node (node (lf 79791760605864921497911300) (lf 66528037642343) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 17044242358287) (lf 141304358969569) (lf 17044242358287) (lf 17044242358287)) (node (lf 3691307031) (lf 3178869) (lf 3691307031) (lf 3691307031)) (lf 100949364644899552838074382)) (node (node (lf 81000833945388945089052676) (lf 69826438324271) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 99517413531813) (lf 3522833) (lf 99517413531813) (lf 99517413531813)) (lf 12819325099) (lf 16443416773)) (node (node (lf 9346855575561) (lf 69827109511271) (lf 9346855575561) (lf 9346855575561)) (node (lf 58827831894059) (lf 3522861) (lf 58827831894059) (lf 58827831894059)) (lf 9371810785588483047582) (lf 6376104027))) (node (node (node (lf 10000343173) (lf 106390194929471084095537184) (lf 10000343173) (lf 10000343173)) (node (lf 84628054252200188107194376) (lf 69827243728991) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 132504104607919) (lf 3539291) (lf 132504104607919) (lf 132504104607919)) (lf 119310502109321)) (node (node (lf 110512261177481) (lf 108807751488355205487820872) (lf 110512261177481) (lf 110512261177481)) (node (lf 105014032031887) (lf 9482770506747171700928) (lf 105014032031887) (lf 105014032031887)) (node (lf 35737953558569) (lf 3473785) (lf 35737953558569) (lf 35737953558569)) (lf 5302231113)) (node (node (lf 112710479093893) (lf 140203907735727) (lf 112710479093893) (lf 112710479093893)) (node (lf 30239724199943) (lf 3473689) (lf 30239724199943) (lf 30239724199943)) (lf 16980123805) (lf 14967054551)) (node (node (lf 15944596496389) (lf 135805189939383) (lf 15944596496389) (lf 15944596496389)) (node (lf 59926672416781) (lf 3522869) (lf 59926672416781) (lf 59926672416781)) (lf 141300197695665) (lf 68725718605853))) (node (node (node (lf 4764917767) (lf 15705358564) (lf 4764917767) (lf 4764917767)) (node (lf 50031738740763) (lf 140204578889967) (lf 50031738740763) (lf 50031738740763)) (node (lf 450613) (lf 3228003) (lf 450613) (lf 450613)) (lf 113813212455051)) (node (node (lf 5033385995) (lf 16846250155) (lf 5033385995) (lf 5033385995)) (node (lf 18144022437905) (lf 3424517) (lf 18144022437905) (lf 18144022437905)) (node (lf 106115288719529) (lf 3506557) (lf 106115288719529) (lf 106115288719529)) (lf 7584096329)) (node (node (lf 25840603750411) (lf 111225898279995991999184944) (lf 25840603750411) (lf 25840603750411)) (node (lf 1035927981128999046) (lf 3408159) (lf 1035927981128999046) (lf 1035927981128999046)) (lf 35738356211743) (lf 48934106505241)) (node (node (lf 117108525703317) (lf 113643749955258445145505848) (lf 117108525703317) (lf 117108525703317)) (node (lf 61026049810471) (lf 3522881) (lf 61026049810471) (lf 61026049810471)) (lf 125907840344261) (lf 139103322218701))) (node (node (node (lf 22541129293831) (lf 1892455) (lf 22541129293831) (lf 22541129293831)) (node (lf 85837127537679366701088780) (lf 70927023743041) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 12416622757) (lf 3391851) (lf 12416622757) (lf 12416622757)) (lf 100344827939107644646129676)) (node (node (lf 24740152582155) (lf 68726792429613) (lf 24740152582155) (lf 24740152582155)) (node (lf 87046200935750735069642768) (lf 3391755) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 9150449853405433594024) (lf 1572928) (lf 9150449853405433594024) (lf 9150449853405433594024)) (lf 6241853525)) (node (node (lf 113810124972175) (lf 68727329169461) (lf 113810124972175) (lf 113810124972175)) (node (lf 97318121824421) (lf 3326247) (lf 97318121824421) (lf 97318121824421)) (lf 106115691372703) (lf 123709622509721)) (node (node (lf 47830836371463) (lf 68727732002875) (lf 47830836371463) (lf 47830836371463)) (node (lf 8781505959783715651726) (lf 3195211) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 56630151012359) (lf 53332690001951)))) (node (node (node (node (lf 1089541) (lf 140202699579599) (lf 1089541) (lf 1089541)) (node (lf 48929945346057) (lf 14020102025499227553884) (lf 48929945346057) (lf 48929945346057)) (node (lf 35737416572945) (lf 3490133) (lf 35737416572945) (lf 35737416572945)) (lf 4899528713)) (node (node (lf 110510650499207) (lf 66527500754985) (lf 110510650499207) (lf 110510650499207)) (node (lf 52228882915343) (lf 141304358772929) (lf 52228882915343) (lf 52228882915343)) (node (lf 12819308727) (lf 3309941) (lf 12819308727) (lf 12819308727)) (lf 131406606491851)) (node (node (lf 95117487743115) (lf 61029808201775) (lf 95117487743115) (lf 95117487743115)) (node (lf 125905424130181) (lf 3277077) (lf 125905424130181) (lf 125905424130181)) (lf 16845856923) (lf 1761367)) (node (node (lf 3288473613) (lf 69826975162455) (lf 3288473613) (lf 3288473613)) (node (lf 10994736881380184383498) (lf 3457327) (lf 10994736881380184383498) (lf 10994736881380184383498)) (lf 11806492703664705568816) (lf 8255168603))) (node (node (node (lf 11074117765) (lf 1153045214564942040) (lf 11074117765) (lf 11074117765)) (node (lf 972861642219094152) (lf 69827243532351) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 132503030833321) (lf 3244383) (lf 132503030833321) (lf 132503030833321)) (lf 972888033719779464)) (node (node (lf 7379454313395251101828) (lf 7449976939) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 122608365592727) (lf 3195139) (lf 122608365592727) (lf 122608365592727)) (node (lf 66524279136297) (lf 3187075) (lf 66524279136297) (lf 66524279136297)) (lf 6510207049)) (node (node (lf 7526974222789667537028) (lf 131407411798191) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 10847144912192706764806) (lf 3195163) (lf 10847144912192706764806) (lf 10847144912192706764806)) (lf 16979959965) (lf 14967038151)) (node (node (lf 46730922074117) (lf 2039929) (lf 46730922074117) (lf 46730922074117)) (node (lf 90673421184014633310388236) (lf 3522871) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (lf 42336097181701) (lf 68725987057741))) (node (node (node (lf 10134560903) (lf 7047258149) (lf 10134560903) (lf 10134560903)) (node (lf 10404369013426501148682) (lf 9445881521099197104318) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 1499317) (lf 3391845) (lf 1499317) (lf 1499317)) (lf 128656686538890)) (node (node (lf 10403029131) (lf 62129722712141) (lf 10403029131) (lf 10403029131)) (node (lf 53328528793617) (lf 3522821) (lf 53328528793617) (lf 53328528793617)) (node (lf 136901614297257) (lf 3408255) (lf 136901614297257) (lf 136901614297257)) (lf 12396716473472877428808)) (node (node (lf 43432789794823) (lf 140753663541424) (lf 43432789794823) (lf 43432789794823)) (node (lf 22542605918217) (lf 3522847) (lf 22542605918217) (lf 22542605918217)) (lf 69823350956063) (lf 53332287332377)) (node (node (lf 117108525670533) (lf 141303956054201) (lf 117108525670533) (lf 117108525670533)) (node (lf 91277957943850287122169894) (lf 3227973) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 125907571875973) (lf 121510330736797))) (node (node (node (lf 40134925950983) (lf 7986864231) (lf 40134925950983) (lf 40134925950983)) (node (lf 10478164982626875768844) (lf 70926889590849) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 1482901) (lf 3162479) (lf 1482901) (lf 1482901)) (lf 121509793800333)) (node (node (lf 42334217674763) (lf 110016382146554406048989228) (lf 42334217674763) (lf 42334217674763)) (node (lf 55528357437477) (lf 3195149) (lf 55528357437477) (lf 55528357437477)) (node (lf 9150449853405299277976) (lf 1835104) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 7852499029)) (node (node (lf 113811198697611) (lf 139104933028069) (lf 113811198697611) (lf 113811198697611)) (node (lf 6789194545579406164104) (lf 3457321) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 140200686117023) (lf 123709622493385)) (node (node (lf 87421443301511) (lf 13946297033705294348346) (lf 87421443301511) (lf 87421443301511)) (node (lf 26941189365801) (lf 3342667) (lf 26941189365801) (lf 26941189365801)) (lf 12027736550504451858438) (lf 69825364451407)))) (node (node (node (node (lf 4630585349) (lf 1144037465621446862) (lf 4630585349) (lf 4630585349)) (node (lf 48930482233365) (lf 17249050869) (lf 48930482233365) (lf 48930482233365)) (node (lf 97318524526761) (lf 3490135) (lf 97318524526761) (lf 97318524526761)) (lf 57729259970569)) (node (node (lf 84122371432581) (lf 62129454227497) (lf 84122371432581) (lf 84122371432581)) (node (lf 86440483642843358226989070) (lf 141304224686305) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 12819292327) (lf 3252619) (lf 12819292327) (lf 12819292327)) (lf 122609439662223)) (node (node (lf 112711552835723) (lf 110621361574202983892762670) (lf 112711552835723) (lf 112711552835723)) (node (lf 1026919682631049348) (lf 3211543) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 12550774941) (lf 5973401623)) (node (node (lf 97316511015049) (lf 13798705064517816729654) (lf 97316511015049) (lf 97316511015049)) (node (lf 129204361732267) (lf 3195187) (lf 129204361732267) (lf 129204361732267)) (lf 11806492703664302850080) (lf 8255135771))) (node (node (node (lf 1105927) (lf 140752589652184) (lf 1105927) (lf 1105927)) (node (lf 972878684850651272) (lf 115457138711704186634747966) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 106114751733905) (lf 3408225) (lf 106114751733905) (lf 106114751733905)) (lf 50033081294923)) (node (node (lf 1138699) (lf 7449960491) (lf 1138699) (lf 1138699)) (node (lf 999903581552459926) (lf 3260675) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 66524816023605) (lf 3277179) (lf 66524816023605) (lf 66524816023605)) (lf 6510206993)) (node (node (lf 25839664226315) (lf 140203773255855) (lf 25839664226315) (lf 25839664226315)) (node (lf 127005338443943) (lf 3326235) (lf 127005338443943) (lf 127005338443943)) (lf 1135012671697289372) (lf 14430036119)) (node (node (lf 46732801187861) (lf 66528440295513) (lf 46732801187861) (lf 46732801187861)) (node (lf 11611234469) (lf 3506491) (lf 11611234469) (lf 11611234469)) (lf 55530505150469) (lf 51132995575837))) (node (node (node (lf 11208351879) (lf 7852564549) (lf 11208351879) (lf 11208351879)) (node (lf 102265051635850) (lf 70927023841401) (lf 102265051635850) (lf 102265051635850)) (node (lf 1482805) (lf 3539301) (lf 1482805) (lf 1482805)) (lf 59928551710733)) (node (node (lf 11476787339) (lf 59930564993069) (lf 11476787339) (lf 11476787339)) (node (lf 53328528777241) (lf 3424519) (lf 53328528777241) (lf 53328528777241)) (node (lf 136902151184565) (lf 3539327) (lf 136902151184565) (lf 136902151184565)) (lf 12396716473472743178256)) (node (node (lf 81605370723237347941498886) (lf 68727597867109) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 57727112241161) (lf 3195173) (lf 57727112241161) (lf 57727112241161)) (lf 34638307647519) (lf 66526963769417)) (node (node (lf 954862087519248516) (lf 1121531563521802424) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 97318524477583) (lf 3162439) (lf 97318524477583) (lf 97318524477583)) (lf 1026932878649892996) (lf 1135030266232471708))) (node (node (node (lf 22541666164741) (lf 108203214782563847118569510) (lf 22541666164741) (lf 22541666164741)) (node (lf 121506572230797) (lf 70926621089889) (lf 121506572230797) (lf 121506572230797)) (node (lf 16443154581) (lf 3309935) (lf 16443154581) (lf 16443154581)) (lf 120960038027404)) (node (node (lf 24740957921293) (lf 62129856929871) (lf 24740957921293) (lf 24740957921293)) (node (lf 29140078338053) (lf 3244303) (lf 29140078338053) (lf 29140078338053)) (node (lf 3959775259) (lf 2080894) (lf 3959775259) (lf 3959775259)) (lf 102762974726248130400518164)) (node (node (lf 113811198828687) (lf 136905641205941) (lf 113811198828687) (lf 113811198828687)) (node (lf 828759099802173576) (lf 3244331) (lf 828759099802173576) (lf 828759099802173576)) (lf 105015642808479) (lf 119311307448473)) (node (node (lf 118209782161559) (lf 140204578791611) (lf 118209782161559) (lf 118209782161559)) (node (lf 35737416622121) (lf 3211601) (lf 35737416622121) (lf 35737416622121)) (lf 113812943986823) (lf 52232641437727))))) (node (node (node (node (node (lf 90117) (lf 105785658223678075989245982) (lf 90117) (lf 90117)) (node (lf 963870386017198214) (lf 68727732084845) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 62125695688721) (lf 3195219) (lf 62125695688721) (lf 62125695688721)) (lf 118211393151111)) (node (node (lf 40134926016521) (lf 16577781927) (lf 40134926016521) (lf 40134926016521)) (node (lf 1302559) (lf 141304359002353) (lf 1302559) (lf 1302559)) (node (lf 4228309031) (lf 3482023) (lf 4228309031) (lf 4228309031)) (lf 6375989263)) (node (node (lf 42334217674757) (lf 69826572574799) (lf 42334217674757) (lf 42334217674757)) (node (lf 10773348923201055662084) (lf 3440913) (lf 10773348923201055662084) (lf 10773348923201055662084)) (lf 1532075) (lf 14832804037)) (node (node (lf 7600842271574581174406) (lf 1117027413064843444) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 58827026571307) (lf 3440941) (lf 58827026571307) (lf 58827026571307)) (lf 9371810785588751548590) (lf 136903761928345))) (node (node (node (lf 4630814725) (lf 6510338137) (lf 4630814725) (lf 4630814725)) (node (lf 84628054144109948558278664) (lf 70927023726687) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 97318524493969) (lf 3359067) (lf 97318524493969) (lf 97318524493969)) (lf 119310502125765)) (node (node (lf 110512261111941) (lf 66528037642281) (lf 110512261111941) (lf 110512261111941)) (node (lf 86441664369572064459407374) (lf 141303956119745) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 16577388695) (lf 3408249) (lf 16577388695) (lf 16577388695)) (lf 1071970524325265550)) (node (node (lf 112710479126669) (lf 132507192058063) (lf 112710479126669) (lf 112710479126669)) (node (lf 30239321546759) (lf 3375385) (lf 30239321546759) (lf 30239321546759)) (lf 16980123829) (lf 5839052823)) (node (node (lf 96766755192968) (lf 136905775308983) (lf 96766755192968) (lf 96766755192968)) (node (lf 24741897609229) (lf 3391797) (lf 24741897609229) (lf 24741897609229)) (lf 12953526449) (lf 53332555816989))) (node (node (node (lf 2617368583) (lf 1892581) (lf 2617368583) (lf 2617368583)) (node (lf 50029725442059) (lf 141304358887647) (lf 50029725442059) (lf 50029725442059)) (node (lf 8855301943827497320616) (lf 3539297) (lf 8855301943827497320616) (lf 8855301943827497320616)) (lf 12175328519691929477130)) (node (node (lf 2885804043) (lf 16040943819) (lf 2885804043) (lf 2885804043)) (node (lf 18144022470673) (lf 3350935) (lf 18144022470673) (lf 18144022470673)) (node (lf 66524816023593) (lf 3416479) (lf 66524816023593) (lf 66524816023593)) (lf 7584096333)) (node (node (lf 25840603766799) (lf 7584211049) (lf 25840603766799) (lf 25840603766799)) (node (lf 819750800968704134) (lf 3490077) (lf 819750800968704134) (lf 819750800968704134)) (lf 35738356244511) (lf 66526963769431)) (node (node (lf 10182981059645553156100) (lf 113643749955258445950943288) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 792728653582860428) (lf 3440961) (lf 792728653582860428) (lf 792728653582860428)) (lf 11953940565910847266820) (lf 123709890928845))) (node (node (node (lf 7305658333200028598407) (lf 16443547813) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 51129237069837) (lf 70927023808609) (lf 51129237069837) (lf 51129237069837)) (node (lf 7852171285) (lf 3178857) (lf 7852171285) (lf 7852171285)) (lf 6241755149)) (node (node (lf 7453250302387237781643) (lf 68727060930605) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 53328528744465) (lf 3260681) (lf 53328528744465) (lf 53328528744465)) (node (lf 136902151184537) (lf 1376296) (lf 136902151184537) (lf 136902151184537)) (lf 1761493)) (node (node (lf 96216999387271) (lf 66528305913909) (lf 96216999387271) (lf 96216999387271)) (node (lf 89464347790445215167578120) (lf 3211559) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 106115691405471) (lf 103972048106303450790821912)) (node (node (lf 30238247673863) (lf 69827377979483) (lf 30238247673863) (lf 30238247673863)) (node (lf 7010555477762724118670) (lf 3424585) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 56630151028807) (lf 53332690034719)))) (node (node (node (node (lf 1138821) (lf 140202833862863) (lf 1138821) (lf 1138821)) (node (lf 31337759301653) (lf 114852675792889672658419804) (lf 31337759301653) (lf 31337759301653)) (node (lf 35737416605713) (lf 3342675) (lf 35737416605713) (lf 35737416605713)) (lf 1646665)) (node (node (lf 79791760605869319544422404) (lf 62129454243913) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 34636696870935) (lf 141304358969537) (lf 34636696870935) (lf 34636696870935)) (node (lf 7986405415) (lf 3195253) (lf 7986405415) (lf 7986405415)) (lf 122609439695047)) (node (node (lf 81000834017446539126980612) (lf 61030076637231) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 95119098552453) (lf 3178773) (lf 95119098552453) (lf 95119098552453)) (lf 12819325083) (lf 14295802005)) (node (node (lf 1140973581) (lf 69827109511255) (lf 1140973581) (lf 1140973581)) (node (lf 58827026554891) (lf 3359023) (lf 58827026554891) (lf 58827026554891)) (lf 9371806279240076607646) (lf 8255152219))) (node (node (node (lf 11074084997) (lf 141302345490653) (lf 11074084997) (lf 11074084997)) (node (lf 101715094462601) (lf 69827243728959) (lf 101715094462601) (lf 101715094462601)) (node (lf 132503030849681) (lf 3178845) (lf 132503030849681) (lf 132503030849681)) (lf 118760746303684)) (node (node (lf 110512261243017) (lf 108807456308923179341512744) (lf 110512261243017) (lf 110512261243017)) (node (lf 122606218076303) (lf 9482770506747171569856) (lf 122606218076303) (lf 122606218076303)) (node (lf 35737953558553) (lf 3506553) (lf 35737953558553) (lf 35737953558553)) (lf 6510207053)) (node (node (lf 112711552835717) (lf 132507191861423) (lf 112711552835717) (lf 112711552835717)) (node (lf 56628540203047) (lf 3490073) (lf 56628540203047) (lf 56628540203047)) (lf 12148121757) (lf 14564384967)) (node (node (lf 29139004497941) (lf 1144050661371592886) (lf 29139004497941) (lf 29139004497941)) (node (lf 59926403915789) (lf 3359031) (lf 59926403915789) (lf 59926403915789)) (lf 1153027620231119024) (lf 53332555767885))) (node (node (node (lf 4765048839) (lf 1876069) (lf 4765048839) (lf 4765048839)) (node (lf 10404224882845128286218) (lf 9445881521099734106334) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 483381) (lf 3260771) (lf 483381) (lf 483381)) (lf 129206375243915)) (node (node (lf 5033517067) (lf 15772246187) (lf 5033517067) (lf 5033517067)) (node (lf 35736342749209) (lf 3449251) (lf 35736342749209) (lf 35736342749209)) (node (lf 106115288719513) (lf 3539325) (lf 106115288719513) (lf 106115288719513)) (lf 6510157841)) (node (node (lf 43432789794827) (lf 141303419363505) (lf 43432789794827) (lf 43432789794827)) (node (lf 1035927981531652230) (lf 3440927) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 69823350956087) (lf 66526426882073)) (node (node (lf 99516071190661) (lf 113643749955257345633878072) (lf 99516071190661) (lf 99516071190661)) (node (lf 61026049810447) (lf 3547567) (lf 61026049810447) (lf 61026049810447)) (lf 112713432342661) (lf 123709890863261))) (node (node (node (lf 40133315338247) (lf 7986815079) (lf 40133315338247) (lf 40133315338247)) (node (lf 10478164982626875818004) (lf 70927023611969) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 12416622741) (lf 3457387) (lf 12416622741) (lf 12416622741)) (lf 121509793849541)) (node (node (lf 42332338626571) (lf 59930162339885) (lf 42332338626571) (lf 42332338626571)) (node (lf 1351717) (lf 3457291) (lf 1351717) (lf 1351717)) (node (lf 9150449853405433594008) (lf 1638472) (lf 9150449853405433594008) (lf 9150449853405433594008)) (lf 5973385285)) (node (node (lf 113811198713999) (lf 64328208916533) (lf 113811198713999) (lf 113811198713999)) (node (lf 101716168335525) (lf 3375401) (lf 101716168335525) (lf 101716168335525)) (lf 140200686117047) (lf 136903762043081)) (node (node (lf 47832447049751) (lf 68727731871803) (lf 47832447049751) (lf 47832447049751)) (node (lf 8781505959783715618958) (lf 3244363) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 12027736550504854519879) (lf 69825498701903)))) (node (node (node (node (lf 872488965) (lf 122609976598687) (lf 872488965) (lf 872488965)) (node (lf 48932092846103) (lf 14020088513050675347548) (lf 48932092846103) (lf 48932092846103)) (node (lf 62126769446953) (lf 3539285) (lf 62126769446953) (lf 62126769446953)) (lf 48933166964745)) (node (node (lf 92919001325703) (lf 57731273269289) (lf 92919001325703) (lf 92919001325703)) (node (lf 52231030431771) (lf 141304224751857) (lf 52231030431771) (lf 52231030431771)) (node (lf 12416639143) (lf 3342709) (lf 12416639143) (lf 12416639143)) (lf 122609439694991)) (node (node (lf 112709673787531) (lf 69826438094895) (lf 112709673787531) (lf 112709673787531)) (node (lf 125905692565637) (lf 3293461) (lf 125905692565637) (lf 125905692565637)) (lf 12953542829) (lf 6376071255)) (node (node (lf 82208726765350394861289480) (lf 69826975162423) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 10994736881380318601226) (lf 3506479) (lf 10994736881380318601226) (lf 10994736881380318601226)) (lf 11806492703664705568800) (lf 6376087579))) (node (node (node (lf 13221601413) (lf 123709958095064) (lf 13221601413) (lf 13221601413)) (node (lf 972878684850667668) (lf 69826975227999) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 106114751766673) (lf 3293535) (lf 106114751766673) (lf 106114751766673)) (lf 118760746303624)) (node (node (lf 7379454317793297612932) (lf 8255283307) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 122608365592719) (lf 3219847) (lf 122608365592719) (lf 122608365592719)) (node (lf 66524279136281) (lf 3195259) (lf 66524279136281) (lf 66524279136281)) (lf 7583948873)) (node (node (lf 7527046286980775231620) (lf 140203773452495) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 10847144912193109417990) (lf 3244315) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 864793395117523100) (lf 16577716439)) (node (node (lf 46732801155093) (lf 66528440393833) (lf 46732801155093) (lf 46732801155093)) (node (lf 11068532859376786292748) (lf 3359035) (lf 11068532859376786292748) (lf 11068532859376786292748)) (lf 55531042054213) (lf 53332555702301))) (node (node (node (lf 11208302727) (lf 7852630117) (lf 11208302727) (lf 11208302727)) (node (lf 87421711769739) (lf 9445881518900173848766) (lf 87421711769739) (lf 87421711769739)) (node (lf 1532085) (lf 3424613) (lf 1532085) (lf 1532085)) (lf 1679437)) (node (node (lf 11476770955) (lf 62129722712109) (lf 11476770955) (lf 11476770955)) (node (lf 53330676293663) (lf 3547567) (lf 53330676293663) (lf 53330676293663)) (node (lf 136901614297241) (lf 3441023) (lf 136901614297241) (lf 136901614297241)) (lf 12396716463577138528272)) (node (node (lf 43433863536647) (lf 140753663541424) (lf 43433863536647) (lf 43433863536647)) (node (lf 57727112241189) (lf 3178785) (lf 57727112241189) (lf 57727112241189)) (lf 34638576082975) (lf 66526426865737)) (node (node (lf 117110136348821) (lf 1153058410315284696) (lf 117110136348821) (lf 117110136348821)) (node (lf 91277957880799342247591950) (lf 3260741) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (lf 125908377247941) (lf 139103053717661))) (node (node (node (lf 13745036271621) (lf 7449927719) (lf 13745036271621) (lf 13745036271621)) (node (lf 86322065875085) (lf 70926889525345) (lf 86322065875085) (lf 86322065875085)) (node (lf 2007221) (lf 3211631) (lf 2007221) (lf 2007221)) (lf 120960038027460)) (node (node (lf 15944059559941) (lf 110016824868412175078228012) (lf 15944059559941) (lf 15944059559941)) (node (lf 29139809902597) (lf 3244301) (lf 29139809902597) (lf 29139809902597)) (node (lf 1531963) (lf 1966192) (lf 1531963) (lf 1531963)) (lf 6241820693)) (node (node (lf 96217938911367) (lf 139104933028053) (lf 96217938911367) (lf 96217938911367)) (node (lf 828759099802173604) (lf 3506473) (lf 828759099802173604) (lf 828759099802173604)) (lf 105015911243935) (lf 136904298930389)) (node (node (lf 100615985504407) (lf 13946306040904549089338) (lf 100615985504407) (lf 100615985504407)) (node (lf 35737416622125) (lf 3391821) (lf 35737416622125) (lf 35737416622125)) (lf 12027736550504854511622) (lf 52232909873183)))) (node (node (node (node (lf 1409392645) (lf 1144037465621446814) (lf 1409392645) (lf 1409392645)) (node (lf 31337759285257) (lf 17249050845) (lf 31337759285257) (lf 31337759285257)) (node (lf 106114751783085) (lf 3539287) (lf 106114751783085) (lf 106114751783085)) (lf 7047159881)) (node (node (lf 92918464454789) (lf 66527500738633) (lf 92918464454789) (lf 92918464454789)) (node (lf 86441664234464075638292494) (lf 141304224686273) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 12819292311) (lf 3277175) (lf 12819292311) (lf 12819292311)) (lf 131405532684431)) (node (node (lf 86321394720901) (lf 140203907735787) (lf 86321394720901) (lf 86321394720901)) (node (lf 1368103) (lf 3227927) (lf 1368103) (lf 1368103)) (lf 16980074669) (lf 6376054855)) (node (node (lf 97316510998665) (lf 13798732086115580952630) (lf 97316510998665) (lf 97316510998665)) (node (lf 129204227498123) (lf 3227955) (lf 129204227498123) (lf 129204227498123)) (lf 12953575601) (lf 104576584825608357357895706))) (node (node (node (lf 1543577607) (lf 843877) (lf 1543577607) (lf 1543577607)) (node (lf 1269787) (lf 115457138711704186634616894) (lf 1269787) (lf 1269787)) (node (lf 132504104607913) (lf 3440993) (lf 132504104607913) (lf 132504104607913)) (lf 58829174317131)) (node (node (lf 1006739467) (lf 8255266859) (lf 1006739467) (lf 1006739467)) (node (lf 999903581552459918) (lf 3285391) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 31339638497305) (lf 3309947) (lf 31339638497305) (lf 31339638497305)) (lf 7583948817)) (node (node (lf 43431850270731) (lf 9372026984762366017710) (lf 43431850270731) (lf 43431850270731)) (node (lf 100616656707719) (lf 3375389) (lf 100616656707719) (lf 100616656707719)) (lf 1135009372759752860) (lf 16577650839)) (node (node (lf 46732801122309) (lf 66528440295481) (lf 46732801122309) (lf 46732801122309)) (node (lf 11611234445) (lf 3522875) (lf 11611234445) (lf 11611234445)) (lf 55531042021381) (lf 68725718556701))) (node (node (node (lf 13355835527) (lf 7852564517) (lf 13355835527) (lf 13355835527)) (node (lf 102265185853578) (lf 70927023841393) (lf 102265185853578) (lf 102265185853578)) (node (lf 3825639461) (lf 3359079) (lf 3825639461) (lf 3825639461)) (lf 6241755205)) (node (node (lf 13624270987) (lf 68727060930661) (lf 13624270987) (lf 13624270987)) (node (lf 35736342732817) (lf 3457287) (lf 35736342732817) (lf 35736342732817)) (node (lf 101716973658265) (lf 1179664) (lf 101716973658265) (lf 101716973658265)) (lf 712789)) (node (node (lf 87420906365067) (lf 68727597867093) (lf 87420906365067) (lf 87420906365067)) (node (lf 57727112224777) (lf 3227941) (lf 57727112224777) (lf 57727112224777)) (lf 69823216672815) (lf 53332287234073)) (node (node (lf 1237015) (lf 1153058410315055288) (lf 1237015) (lf 1237015)) (node (lf 105015240155279) (lf 3211591) (lf 105015240155279) (lf 105015240155279)) (lf 1026937276696404100) (lf 1135028616360984732))) (node (node (node (lf 40133852209157) (lf 16577847527) (lf 40133852209157) (lf 40133852209157)) (node (lf 14832345243) (lf 70926621089857) (lf 14832345243) (lf 14832345243)) (node (lf 1499191) (lf 3375473) (lf 1499191) (lf 1499191)) (lf 120960037978252)) (node (node (lf 42333143965709) (lf 62129856929839) (lf 42333143965709) (lf 42333143965709)) (node (lf 55528894341157) (lf 3293455) (lf 55528894341157) (lf 55528894341157)) (lf 8254873643) (lf 14832836821)) (node (node (lf 6420178585566483398790) (lf 139104664461493) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 828759099802157192) (lf 3260715) (lf 828759099802157192) (lf 828759099802157192)) (lf 140200551833775) (lf 136903762026649)) (node (node (lf 118208171532423) (lf 139654890217658) (lf 118208171532423) (lf 118208171532423)) (node (lf 26941189333009) (lf 3244369) (lf 26941189333009) (lf 26941189333009)) (lf 127008023060679) (lf 69825364418591))))) (node (node (node (node (node (lf 90119) (lf 123710025162959) (lf 90119) (lf 90119)) (node (lf 963870386419851398) (lf 68727732084829) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 35737416605737) (lf 3227987) (lf 35737416605737) (lf 35737416605737)) (lf 127007486173319)) (node (node (lf 40134926082057) (lf 15503777959) (lf 40134926082057) (lf 40134926082057)) (node (lf 34636831121435) (lf 141304359002337) (lf 34636831121435) (lf 34636831121435)) (node (lf 4228309015) (lf 3506545) (lf 4228309015) (lf 4228309015)) (lf 7449731087)) (node (node (lf 42334217805837) (lf 69826572574767) (lf 42334217805837) (lf 42334217805837)) (node (lf 10773348927599102173188) (lf 3457297) (lf 10773348927599102173188) (lf 10773348927599102173188)) (lf 1532059) (lf 16443482325)) (node (node (lf 7600842271574514024582) (lf 1135041811574325428) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 58827831877675) (lf 3457325) (lf 58827831877675) (lf 58827831877675)) (lf 9371810785588751548574) (lf 9150593986187843240088))) (node (node (node (lf 78582687194285503361908741) (lf 6510321753) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 84628054252200188107210772) (lf 70927023726655) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 132503030849705) (lf 3391835) (lf 132503030849705) (lf 132503030849705)) (lf 110514274869385)) (node (node (lf 92919001391241) (lf 62129453998121) (lf 92919001391241) (lf 92919001391241)) (node (lf 87421577519247) (lf 141303419248833) (lf 87421577519247) (lf 87421577519247)) (node (lf 9076653869361651826838) (lf 3424633) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 1071978770998050958)) (node (node (lf 112711552868493) (lf 132507192058031) (lf 112711552868493) (lf 112711552868493)) (node (lf 56628540153895) (lf 3408153) (lf 56628540153895) (lf 56628540153895)) (lf 12953428125) (lf 7986667543)) (node (node (lf 96766755176584) (lf 140204310323415) (lf 96766755176584) (lf 96766755176584)) (node (lf 59926403964965) (lf 3424565) (lf 59926403964965) (lf 59926403964965)) (lf 17248559289) (lf 68725718605901))) (node (node (node (lf 4764852231) (lf 1925349) (lf 4764852231) (lf 4764852231)) (node (lf 50031738724379) (lf 141304358887615) (lf 50031738724379) (lf 50031738724379)) (node (lf 8855301943827497287824) (lf 3162467) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 12175328519692063694858)) (node (node (lf 5033287691) (lf 16040943787) (lf 5033287691) (lf 5033287691)) (node (lf 35736342749213) (lf 3391749) (lf 35736342749213) (lf 35736342749213)) (node (lf 66524816023577) (lf 3441021) (lf 66524816023577) (lf 66524816023577)) (lf 6510190609)) (node (node (lf 43432789811215) (lf 7584194665) (lf 43432789811215) (lf 43432789811215)) (node (lf 1035927981531660455) (lf 3522845) (lf 1035927981531660455) (lf 1035927981531660455)) (lf 69823350956091) (lf 53332287348761)) (node (node (lf 86321931657349) (lf 113643749955258445950812216) (lf 86321931657349) (lf 86321931657349)) (node (lf 1433647) (lf 3473729) (lf 1433647) (lf 1433647)) (lf 11953940565911115702276) (lf 139103322218709))) (node (node (node (lf 1122313) (lf 15369543845) (lf 1122313) (lf 1122313)) (node (lf 51129237020685) (lf 70927023808577) (lf 51129237020685) (lf 51129237020685)) (node (lf 11363716797751741415444) (lf 3211625) (lf 11363716797751741415444) (lf 11363716797751741415444)) (lf 7315496973)) (node (node (lf 1155085) (lf 62129722466349) (lf 1155085) (lf 1155085)) (node (lf 53330676293657) (lf 3326217) (lf 53330676293657) (lf 53330676293657)) (node (lf 136901614182553) (lf 1409068) (lf 136901614182553) (lf 136901614182553)) (lf 1753300)) (node (node (lf 113809185431687) (lf 68727329300565) (lf 113809185431687) (lf 113809185431687)) (node (lf 89464347826477860678582280) (lf 3260711) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 140200686117051) (lf 123709622509769)) (node (node (lf 47832447000599) (lf 69827377979451) (lf 47832447000599) (lf 47832447000599)) (node (lf 8781505959783715651750) (lf 3457353) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 47833655336967) (lf 53332690001999)))) (node (node (node (node (lf 1138823) (lf 123710025097375) (lf 1138823) (lf 1138823)) (node (lf 48929945346069) (lf 14020102025499227619436) (lf 48929945346069) (lf 48929945346069)) (node (lf 62126769446957) (lf 3391829) (lf 62126769446957) (lf 62126769446957)) (lf 5973286983)) (node (node (lf 84122371432583) (lf 62129454243881) (lf 84122371432583) (lf 84122371432583)) (node (lf 52228882915351) (lf 141304358904033) (lf 52228882915351) (lf 52228882915351)) (node (lf 7986405399) (lf 3228021) (lf 7986405399) (lf 7986405399)) (lf 131405532717255)) (node (node (lf 81000834017453136196747268) (lf 69826438291535) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 125905692598437) (lf 3195157) (lf 125905692598437) (lf 125905692598437)) (lf 16845889723) (lf 16443416725)) (node (node (lf 1140957193) (lf 69827109511223) (lf 1140957193) (lf 1140957193)) (node (lf 10994736881380318609451) (lf 3408175) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 1581121) (lf 6241869851))) (node (node (node (lf 13221568645) (lf 141302345490649) (lf 13221568645) (lf 13221568645)) (node (lf 119307280507017) (lf 69827243663455) (lf 119307280507017) (lf 119307280507017)) (node (lf 106114751766697) (lf 3277149) (lf 106114751766697) (lf 106114751766697)) (lf 972888033719779464)) (node (node (lf 6198790635083801870468) (lf 108807751456828358694338600) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 105014031999119) (lf 3162371) (lf 105014031999119) (lf 105014031999119)) (node (lf 66524816023607) (lf 3539321) (lf 66524816023607) (lf 66524816023607)) (lf 7583948877)) (node (node (lf 112711552966797) (lf 140203773485263) (lf 112711552966797) (lf 112711552966797)) (node (lf 56628003266567) (lf 3522841) (lf 56628003266567) (lf 56628003266567)) (lf 16980025517) (lf 16577667287)) (node (node (lf 46731190542357) (lf 1117028512710705334) (lf 46731190542357) (lf 46731190542357)) (node (lf 11068262641749675245580) (lf 3424567) (lf 11068262641749675245580) (lf 11068262641749675245580)) (lf 1613893) (lf 68725987057749))) (node (node (node (lf 79187223900077411688054791) (lf 7852597349) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 10404368998033204142090) (lf 9445881521099734106302) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 483383) (lf 3309923) (lf 483383) (lf 483383)) (lf 129206509461643)) (node (node (lf 80396297311661228071944203) (lf 1126030764498567338) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 53328528793625) (lf 3482023) (lf 53328528793625) (lf 53328528793625)) (node (lf 136902151184567) (lf 3359103) (lf 136902151184567) (lf 136902151184567)) (lf 7583899665)) (node (node (lf 43433863536651) (lf 17181843694) (lf 43433863536651) (lf 43433863536651)) (node (lf 1384489) (lf 3473695) (lf 1384489) (lf 1384489)) (lf 35738356146207) (lf 53332287332425)) (node (node (lf 117108257235077) (lf 141303956300021) (lf 117108257235077) (lf 117108257235077)) (node (lf 61027123585063) (lf 3178821) (lf 61027123585063) (lf 61027123585063)) (lf 125908377215173) (lf 139103322218653))) (node (node (node (lf 22541666164743) (lf 7047274567) (lf 22541666164743) (lf 22541666164743)) (node (lf 10478164982626875817996) (lf 70926889590897) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 16443187381) (lf 3244397) (lf 16443187381) (lf 16443187381)) (lf 112713566560397)) (node (node (lf 24740957888523) (lf 68726792233005) (lf 24740957888523) (lf 24740957888523)) (node (lf 29140078370853) (lf 3490059) (lf 29140078370853) (lf 29140078370853)) (node (lf 9150418326558640242840) (lf 1671244) (lf 9150418326558640242840) (lf 9150418326558640242840)) (lf 7852466261)) (node (node (lf 96217938911371) (lf 13724918087123332661300) (lf 96217938911371) (lf 96217938911371)) (node (lf 97318121824393) (lf 3408169) (lf 97318121824393) (lf 97318121824393)) (lf 106115691307167) (lf 119311441666201)) (node (node (lf 10256777044238889312262) (lf 69827243630683) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 8781505959233624260750) (lf 3260747) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 12027664488512367419398) (lf 53332689936415)))) (node (node (node (node (lf 1409359877) (lf 140202699579551) (lf 1409359877) (lf 1409359877)) (node (lf 18143619751945) (lf 14020102025498824900700) (lf 18143619751945) (lf 18143619751945)) (node (lf 62125695639569) (lf 3359063) (lf 62125695639569) (lf 62125695639569)) (lf 57729259986953)) (node (node (lf 110511187370119) (lf 66528037642341) (lf 110511187370119) (lf 110511187370119)) (node (lf 34636696838159) (lf 141304224751841) (lf 34636696838159) (lf 34636696838159)) (node (lf 12416639127) (lf 3162487) (lf 12416639127) (lf 12416639127)) (lf 131405532717199)) (node (node (lf 95118293049483) (lf 110621361578709332567834702) (lf 95118293049483) (lf 95118293049483)) (node (lf 810742502202318980) (lf 3326229) (lf 810742502202318980) (lf 810742502202318980)) (lf 12953542813) (lf 5973401671)) (node (node (lf 79724190736521) (lf 69826975031351) (lf 79724190736521) (lf 79724190736521)) (node (lf 102816082665643) (lf 3522863) (lf 102816082665643) (lf 102816082665643)) (lf 11806492703664705503264) (lf 8255135819))) (node (node (node (lf 13221666949) (lf 140752589668572) (lf 13221666949) (lf 13221666949)) (node (lf 7969822186296669536392) (lf 69826975227967) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 132504104607917) (lf 3318163) (lf 132504104607917) (lf 132504104607917)) (lf 118760746287240)) (node (node (lf 7379454317793767399558) (lf 7315742763) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 855771350710796430) (lf 3227907) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 35737953542185) (lf 3219847) (lf 35737953542185) (lf 35737953542185)) (lf 5302198289)) (node (node (lf 1171471) (lf 140203773452463) (lf 1171471) (lf 1171471)) (node (lf 100617059377319) (lf 3277083) (lf 100617059377319) (lf 100617059377319)) (lf 1135012671697354924) (lf 14967038103)) (node (node (lf 29139004465157) (lf 66528440393817) (lf 29139004465157) (lf 29139004465157)) (node (lf 11068532859376786243596) (lf 3391803) (lf 11068532859376786243596) (lf 11068532859376786243596)) (lf 46734143692805) (lf 68725987057693))) (node (node (node (lf 13355786375) (lf 7315693637) (lf 13355786375) (lf 13355786375)) (node (lf 102815008792731) (lf 9408965512754617893054) (lf 102815008792731) (lf 102815008792731)) (node (lf 1532087) (lf 3457381) (lf 1532087) (lf 1532087)) (lf 6241755211)) (node (node (lf 13624254603) (lf 68726792478797) (lf 13624254603) (lf 13624254603)) (node (lf 18143888220177) (lf 3358983) (lf 18143888220177) (lf 18143888220177)) (node (lf 106115288703145) (lf 3473791) (lf 106115288703145) (lf 106115288703145)) (lf 12396716473472877428752)) (node (node (lf 43433863667727) (lf 17181843632) (lf 43433863667727) (lf 43433863667727)) (node (lf 31338833174537) (lf 3211553) (lf 31338833174537) (lf 31338833174537)) (lf 69823216705583) (lf 48933972287513)) (node (node (lf 810733705035423876) (lf 1153058410315284664) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 91277957943850287122169870) (lf 3293509) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (lf 117111747289221) (lf 139103053652125))) (node (node (node (lf 22541129293829) (lf 7986798631) (lf 22541129293829) (lf 22541129293829)) (node (lf 10537361557) (lf 70926889525313) (lf 10537361557) (lf 10537361557)) (node (lf 12148056213) (lf 3260783) (lf 12148056213) (lf 12148056213)) (lf 990904631520952460)) (node (node (lf 24740152582149) (lf 1957999) (lf 24740152582149) (lf 24740152582149)) (node (lf 55528894308389) (lf 3260685) (lf 55528894308389) (lf 55528894308389)) (node (lf 4228341787) (lf 2031736) (lf 4228341787) (lf 4228341787)) (lf 7852433477)) (node (node (lf 113810124955783) (lf 139104933028021) (lf 113810124955783) (lf 113810124955783)) (node (lf 792726454291169416) (lf 3522857) (lf 792726454291169416) (lf 792726454291169416)) (lf 140200551866543) (lf 123709622493337)) (node (node (lf 118208171548823) (lf 140204713140459) (lf 118208171548823) (lf 118208171548823)) (node (lf 26941189365777) (lf 3359055) (lf 26941189365777) (lf 26941189365777)) (lf 118211393167559) (lf 69825364451359)))) (node (node (node (node (lf 2483134469) (lf 1144036915261587614) (lf 2483134469) (lf 2483134469)) (node (lf 48929945329673) (lf 16980549853) (lf 48929945329673) (lf 48929945329673)) (node (lf 97318524526737) (lf 3178841) (lf 97318524526737) (lf 97318524526737)) (lf 5973286921)) (node (node (lf 110510650499205) (lf 66527500738601) (lf 110510650499205) (lf 110510650499205)) (node (lf 86441664369572614550798358) (lf 141304224555201) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 16577454263) (lf 3309943) (lf 16577454263) (lf 16577454263)) (lf 131406606491791)) (node (node (lf 95117487743109) (lf 132507192090831) (lf 95117487743109) (lf 95117487743109)) (node (lf 30239724216359) (lf 3277079) (lf 30239724216359) (lf 30239724216359)) (lf 16980074653) (lf 7986733143)) (node (node (lf 79724123619464) (lf 140204444672215) (lf 79724123619464) (lf 79724123619464)) (node (lf 1053944578930204810) (lf 3277107) (lf 1053944578930204810) (lf 1053944578930204810)) (lf 17248559295) (lf 1810525))) (node (node (node (lf 2617319431) (lf 876645) (lf 2617319431) (lf 2617319431)) (node (lf 17044376608779) (lf 115457138711704186097745982) (lf 17044376608779) (lf 17044376608779)) (node (lf 132503030800529) (lf 3473761) (lf 132503030800529) (lf 132503030800529)) (lf 58829979623499)) (node (node (lf 1812045835) (lf 7181262891) (lf 1812045835) (lf 1812045835)) (node (lf 999903581552427150) (lf 3293443) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 66524279119913) (lf 3342715) (lf 66524279119913) (lf 66524279119913)) (lf 6510190665)) (node (node (lf 17043571204103) (lf 9372022478413690945710) (lf 17043571204103) (lf 17043571204103)) (node (lf 127005875314855) (lf 3391773) (lf 127005875314855) (lf 127005875314855)) (lf 1135012671294636188) (lf 9076798002144061472918)) (node (node (lf 10182836931263069331460) (lf 66528306077785) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 97318390243469) (lf 3350935) (lf 97318390243469) (lf 97318390243469)) (lf 11953940565911115726917) (lf 68725718491165))) (node (node (node (lf 11208417415) (lf 6778560549) (lf 11208417415) (lf 11208417415)) (node (lf 1286173) (lf 70927023841377) (lf 1286173) (lf 1286173)) (node (lf 3825639445) (lf 3424615) (lf 3825639445) (lf 3825639445)) (lf 7315497029)) (node (node (lf 11476885643) (lf 62129722662989) (lf 11476885643) (lf 11476885643)) (node (lf 53328528777233) (lf 3490055) (lf 53328528777233) (lf 53328528777233)) (node (lf 136901614280857) (lf 1245208) (lf 136901614280857) (lf 136901614280857)) (lf 745557)) (node (node (lf 96216999387275) (lf 68727597867061) (lf 96216999387275) (lf 96216999387275)) (node (lf 57728185999369) (lf 3260709) (lf 57728185999369) (lf 57728185999369)) (lf 69823216672799) (lf 66526963769369)) (node (node (lf 17044108140551) (lf 1153058410180837560) (lf 17044108140551) (lf 17044108140551)) (node (lf 131404458762415) (lf 3260743) (lf 131404458762415) (lf 131404458762415)) (lf 1026937276964839556) (lf 1826911))) (node (node (node (lf 40134925950981) (lf 16040911047) (lf 40134925950981) (lf 40134925950981)) (node (lf 10537312397) (lf 70926620958785) (lf 10537312397) (lf 10537312397)) (node (lf 4228325431) (lf 3408241) (lf 4228325431) (lf 4228325431)) (lf 1695823)) (node (node (lf 42334217707533) (lf 69826572574823) (lf 42334217707533) (lf 42334217707533)) (node (lf 55528357404677) (lf 3326223) (lf 55528357404677) (lf 55528357404677)) (lf 8254873627) (lf 14564368581)) (node (node (lf 7600770206283894702214) (lf 134705544077493) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 1400875) (lf 3309867) (lf 1400875) (lf 1400875)) (lf 140200551833759) (lf 136904298930377)) (node (node (lf 118209782210711) (lf 138555311341754) (lf 118209782210711) (lf 118209782210711)) (node (lf 62125695688745) (lf 3260753) (lf 62125695688745) (lf 62125695688745)) (lf 118210990497927) (lf 69825364353055))))) (node (node (node (node (node (lf 141837671120900) (lf 140202833862871) (lf 141837671120900) (lf 141837671120900)) (node (lf 1253401) (lf 68727732019293) (lf 1253401) (lf 1253401)) (node (lf 26941055115281) (lf 3277139) (lf 26941055115281) (lf 26941055115281)) (lf 1035945575462789254)) (node (node (lf 79791760533807327459983364) (lf 1108016365720617126) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 52229017165851) (lf 141304358969585) (lf 52229017165851) (lf 52229017165851)) (node (lf 7986470967) (lf 3539313) (lf 7986470967) (lf 7986470967)) (lf 52232104501263)) (node (node (lf 80999653353768227677749252) (lf 62129856700463) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 10773348927599370608644) (lf 3490065) (lf 10773348927599370608644) (lf 10773348927599370608644)) (lf 2056379) (lf 14832803989)) (node (node (lf 1187857) (lf 2023543) (lf 1187857) (lf 1187857)) (node (lf 32438747488267) (lf 3506477) (lf 32438747488267) (lf 32438747488267)) (lf 9371810785588751483038) (lf 9150562459341049888920))) (node (node (node (lf 9463472261) (lf 8657838173) (lf 9463472261) (lf 9463472261)) (node (lf 84628054252200188107210760) (lf 69827243729007) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 106114751783057) (lf 3473755) (lf 106114751783057) (lf 106114751783057)) (lf 119310502125705)) (node (node (lf 110511187435657) (lf 66527500509225) (lf 110511187435657) (lf 110511187435657)) (node (lf 122606218076311) (lf 9482770506747171700960) (lf 122606218076311) (lf 122606218076311)) (node (lf 1515577) (lf 3449251) (lf 1515577) (lf 1515577)) (lf 1071978770998018190)) (node (node (lf 95118293049477) (lf 140203907735759) (lf 95118293049477) (lf 95118293049477)) (node (lf 56627600613383) (lf 3424537) (lf 56627600613383) (lf 56627600613383)) (lf 16980123821) (lf 103367511432038939215052822)) (node (node (lf 1220629) (lf 140204310192311) (lf 1220629) (lf 1220629)) (node (lf 59926403964941) (lf 3506485) (lf 59926403964941) (lf 59926403964941)) (lf 17248559281) (lf 51133398229021))) (node (node (node (lf 2617434119) (lf 1925351) (lf 2617434119) (lf 2617434119)) (node (lf 50029859659787) (lf 141304358756543) (lf 50029859659787) (lf 50029859659787)) (node (lf 8855301943827363070096) (lf 3195235) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 129206509478091)) (node (node (lf 2885902347) (lf 16846250187) (lf 2885902347) (lf 2885902347)) (node (lf 53328528793629) (lf 3416479) (lf 53328528793629) (lf 53328528793629)) (node (lf 66524279021593) (lf 3473789) (lf 66524279021593) (lf 66524279021593)) (lf 7583932433)) (node (node (lf 43433863553039) (lf 7584194609) (lf 43433863553039) (lf 43433863553039)) (node (lf 1035923583082487942) (lf 3359007) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 35738356211759) (lf 66526426882121)) (node (node (lf 99516339658901) (lf 113643491687329514818043960) (lf 99516339658901) (lf 99516339658901)) (node (lf 25841409253391) (lf 3506497) (lf 25841409253391) (lf 25841409253391)) (lf 117111747322053) (lf 123709890928797))) (node (node (node (lf 13745036271623) (lf 134155788124324) (lf 13745036271623) (lf 13745036271623)) (node (lf 10477894764999764770828) (lf 70927023743073) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 1515701) (lf 3260777) (lf 1515701) (lf 1515701)) (lf 59928551661581)) (node (node (lf 15944059559947) (lf 68726792429645) (lf 15944059559947) (lf 15944059559947)) (node (lf 53330676293649) (lf 3358987) (lf 53330676293649) (lf 53330676293649)) (node (lf 7084382990303170461848) (lf 1425454) (lf 7084382990303170461848) (lf 7084382990303170461848)) (lf 1744981)) (node (node (lf 96217938927759) (lf 68727329300533) (lf 96217938927759) (lf 96217938927759)) (node (lf 89464347826477860678565896) (lf 3309863) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 106115691372719) (lf 136904298930391)) (node (node (lf 30238650327047) (lf 68727732002907) (lf 30238650327047) (lf 30238650327047)) (node (lf 8781442908838841073806) (lf 3162443) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 47834057990151) (lf 69825498701911)))) (node (node (node (node (lf 9262121092) (lf 140202833862815) (lf 9262121092) (lf 9262121092)) (node (lf 31337759301641) (lf 14020102025499227619420) (lf 31337759301641) (lf 31337759301641)) (node (lf 62125695672337) (lf 3424597) (lf 62125695672337) (lf 62125695672337)) (lf 7047028807)) (node (node (lf 92918464454791) (lf 66527500755017) (lf 92918464454791) (lf 92918464454791)) (node (lf 34636696870927) (lf 141304358904001) (lf 34636696870927) (lf 34636696870927)) (node (lf 93696104730989123407757334) (lf 3277173) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 113813078204559)) (node (node (lf 86321394720907) (lf 69826438291503) (lf 86321394720907) (lf 86321394720907)) (node (lf 125906229469349) (lf 3227925) (lf 125906229469349) (lf 125906229469349)) (lf 12550758555) (lf 9003002018649834291348)) (node (node (lf 26940249612301) (lf 66528440148023) (lf 26940249612301) (lf 26940249612301)) (node (lf 10994736874783114616842) (lf 3440943) (lf 10994736874783114616842) (lf 10994736874783114616842)) (lf 11806208975238511067168) (lf 6376087627))) (node (node (node (lf 10000375941) (lf 141302345474265) (lf 10000375941) (lf 10000375941)) (node (lf 828746454143238280) (lf 69827243663423) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 97318390276241) (lf 3211615) (lf 97318390276241) (lf 97318390276241)) (lf 110514207752328)) (node (node (lf 7379382255801213173892) (lf 1925227) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 122606218043535) (lf 3187075) (lf 122606218043535) (lf 122606218043535)) (node (lf 31339772715033) (lf 3162491) (lf 31339772715033) (lf 31339772715033)) (lf 5302231057)) (node (node (lf 6346382602072256233604) (lf 140203773485231) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 56628540137479) (lf 3162395) (lf 56628540137479) (lf 56628540137479)) (lf 16980025501) (lf 14564384919)) (node (node (lf 29138736029701) (lf 1144050110474928310) (lf 29138736029701) (lf 29138736029701)) (node (lf 11068532859376786292772) (lf 3506487) (lf 11068532859376786292772) (lf 11068532859376786292772)) (lf 55530505183301) (lf 53332555767837))) (node (node (node (lf 9597689991) (lf 7047258181) (lf 9597689991) (lf 9597689991)) (node (lf 10404369013426366930954) (lf 9445881521099733975230) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 168229171806260) (lf 3342691) (lf 168229171806260) (lf 168229171806260)) (lf 128656552321162)) (node (node (lf 9597722763) (lf 68727060930667) (lf 9597722763) (lf 9597722763)) (node (lf 35736342749201) (lf 3514795) (lf 35736342749201) (lf 35736342749201)) (node (lf 101717107875993) (lf 3383707) (lf 101717107875993) (lf 101717107875993)) (lf 7584096273)) (node (node (lf 25840603750407) (lf 16175186096) (lf 25840603750407) (lf 25840603750407)) (node (lf 31338833174565) (lf 3490079) (lf 31338833174565) (lf 31338833174565)) (lf 69823350956079) (lf 66526963769429)) (node (node (lf 117110136316053) (lf 141303956283577) (lf 117110136316053) (lf 117110136316053)) (node (lf 91276186993368266130636814) (lf 3195205) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (lf 117111478853765) (lf 139103053717709))) (node (node (node (lf 40133852209159) (lf 7047274535) (lf 40133852209159) (lf 40133852209159)) (node (lf 10478164980977407000588) (lf 70926889590881) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1482917) (lf 3309933) (lf 1482917) (lf 1482917)) (lf 121509793849485)) (node (node (lf 42333143932939) (lf 110016824881924623630630988) (lf 42333143932939) (lf 42333143932939)) (node (lf 24741763391493) (lf 3178765) (lf 24741763391493) (lf 24741763391493)) (node (lf 9150449853405433495704) (lf 1687630) (lf 9150449853405433495704) (lf 9150449853405433495704)) (lf 5973385237)) (node (node (lf 113810124955787) (lf 13724936101521842143284) (lf 113810124955787) (lf 113810124955787)) (node (lf 101716705222793) (lf 3424553) (lf 101716705222793) (lf 101716705222793)) (lf 140200686117039) (lf 136903762043033)) (node (node (lf 10256777044239291965446) (lf 69827243499579) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 1450033) (lf 3293515) (lf 1450033) (lf 1450033)) (lf 12027736546106405347334) (lf 69825498701855)))) (node (node (node (node (lf 2483101701) (lf 140202699514015) (lf 2483101701) (lf 2483101701)) (node (lf 31338296188949) (lf 16980599005) (lf 31338296188949) (lf 31338296188949)) (node (lf 62126769446929) (lf 3424599) (lf 62126769446929) (lf 62126769446929)) (lf 4899512329)) (node (node (lf 110512261111943) (lf 62129454227529) (lf 110512261111943) (lf 110512261111943)) (node (lf 52228882882575) (lf 141304224751809) (lf 52228882882575) (lf 52228882882575)) (node (lf 16577405111) (lf 3211639) (lf 16577405111) (lf 16577405111)) (lf 131406606491847)) (node (node (lf 112710479093899) (lf 110620845065368920025317422) (lf 112710479093899) (lf 112710479093899)) (node (lf 1026919682362613892) (lf 3162391) (lf 1026919682362613892) (lf 1026919682362613892)) (lf 16980123835) (lf 7986683991)) (node (node (lf 97316511015053) (lf 65427854778423) (lf 97316511015053) (lf 97316511015053)) (node (lf 96218878664843) (lf 3162419) (lf 96218878664843) (lf 96218878664843)) (lf 96718788228421268019740704) (lf 6107521051))) (node (node (node (lf 13221798021) (lf 140752589668568) (lf 13221798021) (lf 13221798021)) (node (lf 972878684850667656) (lf 115457138711704186634747998) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 132503030833297) (lf 3375457) (lf 132503030833297) (lf 132503030833297)) (lf 1663051)) (node (node (lf 7379454317793767399556) (lf 8255299691) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 999886538786652302) (lf 3252619) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 35737953542169) (lf 3244411) (lf 35737953542169) (lf 35737953542169)) (lf 7584096335)) (node (node (lf 17043571204107) (lf 131407143362735) (lf 17043571204107) (lf 17043571204107)) (node (lf 96218610196615) (lf 3293467) (lf 96218610196615) (lf 96218610196615)) (lf 1135012671697354908) (lf 16577650887)) (node (node (lf 46731190509573) (lf 66528440393785) (lf 46731190509573) (lf 46731190509573)) (node (lf 97318390292645) (lf 3440955) (lf 97318390292645) (lf 97318390292645)) (lf 55530236715013) (lf 68725718556749))) (node (node (node (lf 10134610055) (lf 7315693605) (lf 10134610055) (lf 10134610055)) (node (lf 102815008776331) (lf 2105473) (lf 102815008776331) (lf 102815008776331)) (node (lf 12483739828) (lf 3506533) (lf 12483739828) (lf 12483739828)) (lf 51132458688525)) (node (node (lf 10403045515) (lf 68726792478765) (lf 10403045515) (lf 10403045515)) (node (lf 35736342732825) (lf 3383707) (lf 35736342732825) (lf 35736342732825)) (node (lf 106115288703129) (lf 3506559) (lf 106115288703129) (lf 106115288703129)) (lf 12396716473472877395984)) (node (node (lf 81605370651179753903570950) (lf 2007157) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 57728185999399) (lf 3178789) (lf 57728185999399) (lf 57728185999399)) (lf 69823216705567) (lf 66526426865689)) (node (node (lf 954862087250813060) (lf 9445854497302812229816) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 91277957943850287122137102) (lf 3342661) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 125907840311429) (lf 1135030266232471756))) (node (node (node (lf 40133315338245) (lf 6912794663) (lf 40133315338245) (lf 40133315338245)) (node (lf 10537361549) (lf 70926889394241) (lf 10537361549) (lf 10537361549)) (node (lf 16443154597) (lf 3285391) (lf 16443154597) (lf 16443154597)) (lf 112713499443340)) (node (node (lf 42332338626565) (lf 69826572574827) (lf 42332338626565) (lf 42332338626565)) (node (lf 55528088969221) (lf 3293453) (lf 55528088969221) (lf 55528088969221)) (node (lf 8254906427) (lf 2064508) (lf 8254906427) (lf 8254906427)) (lf 7852433429)) (node (node (lf 113811198697607) (lf 136905641205973) (lf 113811198697607) (lf 113811198697607)) (node (lf 828755251310133384) (lf 3195179) (lf 828755251310133384) (lf 828755251310133384)) (lf 140200551866527) (lf 136903762026697)) (node (node (lf 118207768879239) (lf 140204713140411) (lf 118207768879239) (lf 118207768879239)) (node (lf 62125695688749) (lf 3178833) (lf 62125695688749) (lf 62125695688749)) (lf 127007486189767) (lf 69825364418639)))) (node (node (node (node (lf 4630618117) (lf 1843297) (lf 4630618117) (lf 4630618117)) (node (lf 48932092846101) (lf 1153060609606975708) (lf 48932092846101) (lf 48932092846101)) (node (lf 132503030849709) (lf 3211609) (lf 132503030849709) (lf 132503030849709)) (lf 7047028745)) (node (node (lf 92919001325701) (lf 57731139051561) (lf 92919001325701) (lf 92919001325701)) (node (lf 86441664369572614550798350) (lf 141303956250849) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 12282290327) (lf 3342711) (lf 12282290327) (lf 12282290327)) (lf 1071978770998051014)) (node (node (lf 112709673787525) (lf 132507192090799) (lf 112709673787525) (lf 112709673787525)) (node (lf 25841275035655) (lf 3293463) (lf 25841275035655) (lf 25841275035655)) (lf 12953493677) (lf 6376054807)) (node (node (lf 792713258540826760) (lf 140204444672183) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 1053944579064422538) (lf 3309875) (lf 1053944579064422538) (lf 1053944579064422538)) (lf 141300197744825) (lf 53332555817037))) (node (node (node (lf 4764803079) (lf 876647) (lf 4764803079) (lf 4764803079)) (node (lf 32437673631771) (lf 115457138711701987074490430) (lf 32437673631771) (lf 32437673631771)) (node (lf 132504104607889) (lf 3490145) (lf 132504104607889) (lf 132504104607889)) (lf 12175256455500821782538)) (node (node (lf 2885787659) (lf 109412288176133265261412394) (lf 2885787659) (lf 2885787659)) (node (lf 8191210140077751713934) (lf 3318163) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 66524279119897) (lf 3375485) (lf 66524279119897) (lf 66524279119897)) (lf 7583932489)) (node (node (lf 25839664226311) (lf 1974385) (lf 25839664226311) (lf 25839664226311)) (node (lf 127004935774343) (lf 3440925) (lf 127004935774343) (lf 127004935774343)) (lf 1564735) (lf 1777753)) (node (node (lf 10182981046451145187332) (lf 66528305946681) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 11879686285) (lf 3375425) (lf 11879686285) (lf 11879686285)) (lf 11953868503918762827780) (lf 105181121531399715726983244))) (node (node (node (lf 13355901063) (lf 107598678076773038304034852) (lf 13355901063) (lf 13355901063)) (node (lf 15944730714125) (lf 70927023841345) (lf 15944730714125) (lf 15944730714125)) (node (lf 3557072917) (lf 3457383) (lf 3557072917) (lf 3557072917)) (lf 5167947789)) (node (node (lf 13624369291) (lf 62129722662957) (lf 13624369291) (lf 13624369291)) (node (lf 53330676293661) (lf 3178761) (lf 53330676293661) (lf 53330676293661)) (node (lf 106115288604825) (lf 1277980) (lf 106115288604825) (lf 106115288604825)) (lf 745559)) (node (node (lf 113809185431691) (lf 66528306045013) (lf 113809185431691) (lf 113809185431691)) (node (lf 89462576903014139050622984) (lf 3309861) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 69823216607263) (lf 66526426767385)) (node (node (lf 30238650343447) (lf 2056315) (lf 30238650343447) (lf 30238650343447)) (node (lf 131403384971431) (lf 3293511) (lf 131403384971431) (lf 131403384971431)) (lf 1630279) (lf 53332690034767))) (node (node (node (lf 22541666230281) (lf 16040911015) (lf 22541666230281) (lf 22541666230281)) (node (lf 14832345229) (lf 70926084087873) (lf 14832345229) (lf 14832345229)) (node (lf 3825655847) (lf 3441009) (lf 3825655847) (lf 3825655847)) (lf 5302181903)) (node (node (lf 24740957888517) (lf 62129856897103) (lf 24740957888517) (lf 24740957888517)) (node (lf 55528894275589) (lf 3375377) (lf 55528894275589) (lf 55528894275589)) (lf 11585104751532957843482) (lf 16443449557)) (node (node (lf 7600842263877932630150) (lf 1135043461982748852) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 32438747504683) (lf 3326251) (lf 32438747504683) (lf 32438747504683)) (lf 140200551768223) (lf 123709622395033)) (node (node (lf 819742003801809030) (lf 139654822969530) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 35737416622097) (lf 3293521) (lf 35737416622097) (lf 35737416622097)) (lf 127007083520135) (lf 105785658228184424664186958))))))
set_option maxRecDepth 524288 in
private def p685280 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x16343ce80bd0036121c1658285059e369466e81bd19b6041c4178b0b074223b46d08aaf165e2e5c6008d9b049e1b8427984fd0dee14d45078467198208e456380a51782338c2618590890f35e467a8a7104be337c0d380e504760a043e58ced0f3a02f400d8b55038606f436e86ef0dee1314170824d020e2cbc59988ed155e2adc50a8b53173633045638bc1194636bc4e284f5090e113a5aac25f19be069c072823b05021f1c3728ce1101235e467a8a710f9633b43ce80bd00362c2c5578b2f049613cc27e8b5517822b1c6608a1111da3394083852b05c236c622b8cdd03fa1da415c849104652d5605e825f16162abc597824b09ea2c345598b5519c2337c0d380e504760a043e386e5003636bc170818f19ba16443b481f5094e08ca6d7c81f05d2368426285909b4b35e467a825f19be069c072823b05021f1c37287cb19da28042c6879d017a006c1658285059e33740de81070ed22c2c1d088ed155e2cbc5cb8da11b36093c279853508ce08cc39a88369b3729c43cc82491422113c66084ad158e2f042c84d7984be337c0d380e504760a043e386e50ee6366c6bc8a5f19f2201c41b4da38922115a6bccd7904be02f400d8da5155e2cbc6d18af3156e36a658781c3037a1b74165824c9b4736945578b97165e35e46cd825f19be069c072823b05021dcc4d887c70dca28043ce80bd003636a436e879903862c4c55f8c911b5633045638bc11b460b2c14282cf0492337466d844f1b5e36842c84daf894e12a411c8dad814a338a6d5ca0f1422214c4b64da39b36097c66f81a701ca08ec14087730f8e368c3724da98b1a069c12f80bd0036093412782cb059e13cc66e8107074214d4233847304661cec4eb4da59af2366c12f8cdf034e039411d82810ee61f1c372801b161606f41658da399c2202441b4d799b36097c66f81a701ca08ec14087730f8e1b94500858d017a006c22584591b4e368c6d283a114be14d467c85070a0235e26d3caef15e62abc55b8b2f161e093c12586dd059606fa6d2c46308ba11646cd825f19be069c072823b05021dcc3e58ced0f8e1b943ce80bd003636846d188ed142a330441b8ac710122f0467082850b21368e0d3825f19be02f400d8ce5020e146416782e108ae338466e81fd09a608ca6d0c0e507de063c66d810707e610140d281a119ce3676671809b1ac12bd655d8af49b3726c412f8cdf034e039411d82810f8e1b9438887cb19da1e7405e801b14ae2a7c544882b19e633e44708d99197e330456b8ac7199a2f046cd8449089611746d08da3155e2cbc64a824f04961e4c4f185511b39368e12f823b017a006c5778b0b1b3e06fc2c882e1059614fc2a78cdb19c2339c0b382ba9b431174225825f047602f400d86dd0366093c66e8b2f155e2bbc6cf85910a7e154467081f50571367e2068417020d366e12f80bd0036366c226854513ca367c36e8da1155e2bbc58581bd042e0b842c8840d020d36865978c95049a0a1c6ce4d9f83862c2c5578c01192a1b843c98d9d947a28ec47e89989b37097c05e801b1b36070c0de86dd042e0b841278b2f16662abc55b8aef1736041c227840d0a9616426cdc0bd16162c3c5578ab7165e2e5c579824f0496113c3c989e30aa20b3c51d8107090210342c84d99942228544f289e308c6365e37b8d95849e364e0e18d91965e32c45854d8f8a7e15446708167057936362e586349b1729d42ca4d898ee6276a6c3c4970922293a6c2c45308aa139a6c1ca6914ea33e467b88071af536066bf88090ee635ec41c4d7f8ee620da6b9c80b127205ac3534d6d933e35cc22b457b92e625d44b886e508ae3554403899d0af6294a2bac5751ad935a64038d689afb33fc32880e107d935ee3e286e49af3201c4ce8a4e9ae325c46b88d55133a2932686c7cd1a1935de3be86329aeb202c49c8a509ae7119c4ee4d7192e61b9228ec52f0a3a115a6b7c22f19b91dce3b387729adb15ec22b4d6b835206b4694c0071a521b826b4c99d0e79359e36386ad19b635960b58cee9ac720d441c87290ee71dcc3724d6182c605740074d5f826a05ac14f87fd19dd35762278b9917362acc55b8b6316f235741e883d506620a5c43a8a3e9abb0e4441f88bb066228f414b83d69ab7338c6acc43112a9355e21e89549aab24bc49a88489aa7202c3be88309aa324a44a94d4f881a29d42cc4d4d92b2272a6a5cb41170b320c5c24d498c6a18cc2e485cb109217fc0074d479a2a18d431988310b8e351639886e49a8728544e58d419982330c651456f8ade339a5f9ccc317e534fe0b5819e9a7b2d0c69dcc41199134e64a88cf29a6f31344204d3586fe0f52689c7b51a26343c6008d3399623222698c80b106134be429885b076934b60038abf157934ae0038d29980e349e63b8ab89a4b292c67c44d58992135422b4d23923e339a690ccc31679347e5a38ccf186d34764948cf89a33228468c4d1b94f6228c4e54d1994f6272a68bc6330c6a171c2e486e50bf6172c2fe8849001e192c0714d158eca1dc43724d138f461ebc3704d118efa1e046758cdd010a08a2687c6f112dd34363be8a951071342e08883970785342632386788673338c19c8ce69a0f172c34f8d058c92003a1bbc37719c5340e2fa85cd0dc934062e4867a99ff036c3284cfd8d3e1a9c06d864e99f7272c4e084811335) (ReplayFast.packedGroup 6 0x140422b84590a5633947018cf31bee336c2d182830b0a16047008a871bfe359467a4e03881a238c2ca8bc1158e33045088a1509fa365e3cc8d969c03069c072825f19be08ec280845708b20a0405e801b19ba06f45858aaf155a001c37280390df608141194df7834e039412f8cdf0476140422b847308b214fc6788ce90a3a33dc53b8cdb05021e740c780bd003637dc37187d70ca604245778af31b962abc55b8b2f161e070c36e824d050637fc2c285811aca33d44ce89d49bef33c467485a31bee1b926b2c4c50eba164c5e18bc715962b3c5938c3f044e20a403287ed1aca06726ffc28d1bfb082c10685931bf720a45e38df9988230fa6fbc283034e039412f8cdf0476140422b852b19ca11cc22c853f0a3a33dc53b82810f3a063c05e801b0dce1bec3e881c319da2c2c4768aaf155a2cbc0038039040a08cc66e89dd19ea13142c98bc1158e330450884fd0f32093a6fac5951be732046efcc831789373e1138dbb978635e66538b268b47069c072825f19be08ec28084570a56339422c853f0a3a33dc66d8281031e02f400d86e5050b33c453b879d19be069c37387d1038633b458588ed155e2cbc6bc824b049a13f43c98a11042b33045638bc11872164c10f8828831f097c66f823b034e0394140818f19d214946728dbb042a0b4407e8cf10f9633b210acdbb050e0a1412f8cdf034e039411d818f19d2148428a845708f61494672852919ee0a043ce80bd19b6373c3e587c719da1b9447687111bc2378c66e8215099a16942d18497092633d46f78cf91bb2377c6f8c8f51bb6339c1f5816b19de240c69c4def900e37ae5278a53118227f210ac0bd04be069c0728cdf04760a040c78ce91b760a141438cdb1b9e37843e386e50a42145422b852919ee085452b85ab087e33cc5368de799ea2dd63b98de8842b069c0c78ce904be337c072823b1b9e0a0405e8dbb050a0a1c66d8de10f9633b400d8de50b5610fc67982151a2a1afc6754219990e0d9410bcad316e908560d380e504be337c11d8281031e33a429485210a4a339428a84571b760a1466d8dcf0f9633b43e386e5017a0a1c6f08de319ba085410b801b1bca379c2d5843919c610fc67983ef043233dc476879d1bd233d44518deb094a20dc18d880706ca33e45ba8d991bdb2b4c6654deb930e269c4e48cf9194a36645658cc49bd3268c4ed4de78e6a1cbc41b4de5834e337c11d85210a2a115c14087c70dca378c66e87110a5233dc2928ce50f9633b4476847b0f3a2a4455285a719f233cc0d08dd91b3232fc56b8ccd147a24144818d6519cd378e26581f91bad378666f87c70dca1c442948cf70a4a33943e58ced11da148428a845708f61e740d3849b0922159c2b5859b0b3a12746738cf91bae33746c48cf51bb2376c6efca59142228f465f8ddd999e33326edc8f5120a34e26ecc9e50f32093c5998ab71736301422781b30dc1375e3b482329b9f336c6dd825f01ca063c67480bd003633c41668cdd1b9604245a9c1a719be08ec14085290a42145422b8cf10ca6132c5a98dcf0471375621f8dd38d8633ca6e8c0a719d5373e37d87d69b9b330c6604dcb95de2bcc5578ab7165e2c3c0de81bf0896372636e824e9b77097c66f81a701ca08ec0c78ce90a42145422b828119c215a46d98cdd1b8e33c41718dba9b8f1f1c37281fd10120ae26ddccdb04be337c072823b031e33a4290851508ae33842b48cf11b8e07f415c82b51026056c0b08cef001e1adc6dd8dc29b8f33c466d81a70476039412f8cdf0502063c67485210a2a115c67085691b9236fc24a85a3056a056c0b481611b8d372666d80e5031e33a467085a7034205840c78ce901ca169c66d8ce102b605a46e3c00f1b8b370c6774d939b26092a6e1c6b1034a370604e8cea9b7f15a466f85ab087e33cc37287d10d8633b26deca4f19f136ee21f8cf29b731bec3724db78fba1fac15d8db582d233ba6d9c56903e6132c15c82330df636be39486e4831f069c072825f19be08ec140818f19ee1f343e9851d19e21b9417282d305ce33746708cdb045f07cc117808d02c208c439482b6845f07cc6d7872905720adc248815b045e36c604c800e9b5f07cc11982310922026415a815b001d36a625384c31b5a08ba6d3c9a309a61dbc4eb418f84be02f400d818f19e20b9416982e71b422bcc6d38ab708962c3c0de4da199b628040d380e504be337c11d8281017a006c08481070ca635e45578b0b037e1b9c3eb4d798742194c66e8cf114021634597824b09e614d43eb84670df608e45a9c0a7090f1af467542e9947628f44388998831f069c072825f19be08ec140879d017a006c3e587c70dca33b43888d7919ea29c424384490896116425c895d1b4e3684670824b10122cbc5988b33155e2acc55b8b53192e30140c78ac71982283c50a879911da1b8467281b30a3236c20c7c25f19be069c072823b05021f1c3728ce110122f0417482e1031e33742c881f50a7e0ae2174cca31782097c66f81a701ca08ec14087c70dca33844048711103e02f400d8cdb05d236bc10c853f1396271415d886b1336059c6d2c54f19cd368605e8285059e041c4768da1142a16445aaccc119862f02243c25f017a006c2438aef15e62abc55b8b2f1b51121e6bc8cf514e2097c66f81a701ca08ec14087c70dca1c443e58ced1402)) (q (ReplayFast.packedGroup 6 0x20a43ee8d9b1ba536962c984c519ea268c4ea4d65850611546748491093a275467a84c50eba35942c98587178e2b3c61f88290fba1fb43618e0d1495121e38881a719ba07e46d38cf514fa36a42c98bc3178e2b2c5678ca5187e121c267849119c636940df8b0b155e300437087e310521cfc3ac8dd10461369653e86ef0dee20a468d87dd1b3633ca243c2330eda121a64ac23b19c207f46da8c950a7e0ae415a881502ce369467c4db594fa29ac67a8cf9134620542be8a4e992b069c11d8ce1045e33740fe871108f632545978b3116662abc5598ab71616325c5cd8c051b6a113c0d986e10f261e6470d4db5834e08ec1178cdd03fa1c4422584fd03861d446da82b9056a1f74409881502ce20a46778cf919ce30dc4898ad7199a28f26dac57d1b8a33e43ee87eb1b6a0ada64ac1a7047633841178cdd03fa1c44125824d089613f436e879303862c2c5578c951c37371415c88131c331aac6774e17999e2e2a6e2c47b0afa15e467c8ce707e616545df8bc715ae2b3c6668c3f147628f4414890f0eba2662587cce919b6039412f818f017a006c50085350742041c5778af31b96382c5578ab7155a2cbc5cb8b0f000e00e470b854d19ce10740d0816b1b8a358270bc1a719be08ec140879d14ee385c127844f0f3211742318e139c26164a70bca77034e337c11d82810f3a112c27e81c30ea21bdc5078cc1158e2f0461c85950b2620a41f784c10fda06840d28ce319de353e0af8af18136003a1d4c15f050b0274007421599d2336c0d380e504be337c11d82810f3a33c40c780bd0036147467b8a771c0a339410a84a708ce14d42798501050a2bc437187d70ca604245778af31b962abc55b8207165e2c3c27584e7049e353c36e87990752070c2cc84631c272f246f68a0e95e3069c072825f19be08ec28e8e0508ce14d427984a719ca33dc6748cdb05021e740c780bd00362bc410384eb09ce353c4768ced0fa21b926a7ca7718e215442a4854d19f2339c2118d4f158e33045088a150f32118c1278da1889e365e5998c991735353e5e08d4f19e62a1c6a84c718b26381c5e08ac7198228446cb8a1495e30a0c12f8cdf034e039411d8e0519ca147467b8a7719b60a040c780bd0036372c08488ed0dca33743ce81a70dce1bec0df8b0b155e2ab45978007049e00e43cc8205142208c466080a5158e338c5e084050b310a160d380e504be337c11d851d19ee336c140818f017a006c70581091b42194c10382850b031b8c3eb421599e233a40d380e504be337c11d851d19ee29dc66d82810f3a063c05e801b0b0231c437187d70ca604245778dcb155e2cbc5cb8e0b042a13d42a482930a9a093c2278ce70f3211742318a0f19822b1c5e08c390b3220a41f7875b03420694369cceb013a358210ac0bd0036097c329810915de2abc55680071b96382c0ee8af3156e2c3c5788ab317f22cbc66f81a701ca08ec7028ce50a3a33dc53b8cdb05021e740c78e1719ea384c10a88e3075233cc2ca8a87177e2f1c67c8ad7159e1fbc5a38c3f054220a40a8875b0da508567058dcb14ee381c10a8e0319f22a1c6794e1783ba13143ae8d650b26339c5df8bc307e6053c56b8acb168e2e2c59382a1044e1f8c01e824f09f20f3a709c25f19be069c072823b1c0a339428e8cf714ee0a043ce818f017a006c70988e307520e9c6798595177e25544a68ad7085623d45c58ce7029e0f52709ccdf0a3a33dc53b8e07042a070c67c86dd133a093c4ea84f308e6115a705caf3156e2c3c5778aaf165e092c126844b0dba070a638c25f19be069c072823b1c0a3394678851d19ee336c140818f017a006c7058207050a31c427a8551052633e470986e49c2b2b1c61c88289c2729dc3ce8cdf0dce1bec38287d119da23b47088cf513ba2a1c6e94e118eba20a461c8ac71982284450a8d958f3225746ca4c8199063202707c829044e35e461d4c71834e337c11d8281040e0a146788c710dc9085653b8d990fde08526cdc7ef0fda33e4677892714a131c60d38cdf04760a043ce851d19ee29dc6ff8e0519ca1b9c37d87050fa233b44768e0f1c0e070c6388b0b19ea2abc2628d65165e2e5c2c98ce717820fcc5638d9b1982093c27e8a1098e329dc6ff8e03038633cc5858a87155e33e44ec8aad18e236643f78987135e001c65f886915ae2d1c66682a1147628fc0a7815113c2245a707c8ed14ee277467a84c50eba164c5e08bc7158e2b3c6608c3f1422366441489df19f21f743f686c314a23836677892719e50a1666f8e0519ca33c428e8cf714ee1e7411d8ce10dca1b9c3e88ced050a23b427a824b165e2ccc5578ab716162ad40e1800708ba118c01c8a150406330415a8ac702ce2f0467383f30b313816295851908ad0a166788a770f3a337c3e8828519da117423188ed1c09382e0d380e504be337c11d851d19ee0a0405e801b19ba372c6d08db9850636e42d14e0988c62852703c45d08c638162c98df796aa28522d1c23304720144102458199e233a40d380e504be337c11d851d19ee29dc66d82810f3a063c05e801b0a7e140422b84590a5633946fb8e0319e6168c37187d70ca604245778af31b962abc55b8b2f161e070c36e824d050637fc2c285811aca38065438cf48b47006c05e825f031e069c0728cdf04760a043ce8ce90a3a33dc6788a770a7e) (ReplayFast.packedGroup 6 0x249448f884896a716642ca845d09ea2d4a543ccb1165d16060558ce2868f337426981a70df61c1411984a313b109366788ce904be337c0d380e504760a0410a8e1519ee29dc3ce818f017a006c70583471a3e2a1c67a8aab0eba28846ff8581021a102c372824b0e222f1c5678c3f10521e4c35c824d10062cc465a8c2e950f33c4674825f19be069c072823b0502085470a8cf714ee347c1a3801b017a382c670879d031e26c464a8e1d19da043420586e51c3e2a1c1258bc7159e30fc41487dd0d961ae415c82bb19d633bc39781fb0e7205bc31585cb001d092e2cc8595095612dc27a8da104952a1e674840b074233dc53b853f0a02165429a8bc708a211645678e03187e33cc4148a870fba1b2c35c858319d633bc49585f502f21a9a70fca770ea2087c2cc8bc1158e330470f844b08c6092c5078b330f322adc6028e1a9c3f070c5858b13155e2afc5978c91049613f46d54e1d84be337c0d380e504760a0410a8e150b01386e3a287510dc138663e98594992b33c412f8cdf034e039411d8281192a085270ac5310faa339407e8cec868f006c05e825f1c1633846748215034e039466f823b05021e74678818f068e33d468f84c50eba37fc2c0810d0742102c37285990e222f0c5e38acb159e2c9c61f88290fba1e4c0c686b9049a089c6778b3103b62acc15c82b7185e14040bc88030a6a288422885829c23076c1134dff99e2371664a8cde9033288440c4d1f803602f412f8e0b19c208540d380e519be08ec1408cf119ba347c6e284670b0204341d086e50a6a07d42808ddf8572204c35c8cee9b8b33c410a8d1f19ba33840d386e503ea36d6119876d0d9633aa68fc1a701ca097c66f823b192a0a021a3ccf7003602f412f8e0b19d208540d380e519be08ec140879d19e2063c1a38d1f1b6a04341d0840b0dca1c446e284a708ce166429a8bc1178613cc5638acb049633045938b2f16662abc55b8b0b156a2e6c602800700ce377c3a881b3044e078c2274ddf8dc2070c6eac79908c6283a6e2c3a119c208ec6e285350a02374c4ed872f0e520ae26e9c73b0e660ae26e2c4731b7f275439689dc9b6b08ec12f8cdf034e039414082151a3e16026d2cc3d1b0f320c5824d1f99e232563e886c519d92a2e2cc87d39bbe2c121a3c9b1003602f412f8e0b19c233a410a81a701ca337c11d82810f3a33c40c78cdd068e1f4c08683a108161b9438881f50ede08cc25384670b3214d45e384f30a022b3c12582b9187e2cbc3ee8813155e20a46778c1d0dde1ac43b147d381ca0a041a385818ca61f5a243c59507532b4c5e443478df61f4467680fd19ca381426981f30465085612f8cdf19e2336c10a85290a2a148467b8457068e295c5398a6f14ba33cc67a8cf9087e13342b585aa868f097c66f81a701ca08ec10a85150a42115c23d852519ca14a467b8cdb05021e74678818f017a006c2438581192a1c443eb865302122bbc6e58aaf155a2e5c622800700720d1c2d383a919ea1d745458c3718722b5c5638ccd19821f4c47188d711d233cc4208a8f19f21fbc6ec8989141e28ec4ae84f5089d2a2e41487ef0fda33e467781a503422a3c0af8cf3001e1b246e043a9834e337c11d85a70a4a33942948cf705021e745508a8b19e633e447187ef1b3233045638c3910521d6c35b8ceb034a06841d48cee868f077422b879d068e33d43ae8d1f1b4a16ac25384c9092e338c0368227164e2b2c61d88290fba1fbc3f68cf919de361c529892d13f936961f78427087e10e46738cf319c6131c4518d9b80da0c7c1138d9586ca34ee5948b7199062dc21a3c0390f3a268c26689db0e7e1cbc68f85ab094a109c21c8347108626144ea4d1f8a7e159c2b58ce719f2053c3f782a11a3e20a264ac5810dc92d4e1278d9103792c3e67b879d092215ac24e8cf90fde36646608ac7187220a439f875d142f276c67a458199be069c11d852519ca14a467b85210a2a0a043ce8cf10dce1f4467688ed0b022c3c5a98a1719ea1d7464a8c39158e33045088a1509fa365264ac8290fde1b0c67c8a8f19e52d4e22b8cf70f3a2d4c266849719ea1d7464a8c39158e33045088d9913be13f467c8e110fba361a64acd9b105227ec4fe87dd1182294a5a9cdd50b552c3e66f81a704760a043e88ced16a6337250ecaaf18021b822c0ccdf0a5233dc2928ce50fa233b447686fb0a2a148422b879d034e126c248856b0b3a12741198cf913b633743f78d9919ea33043ae8e14890f069c072825f19be08ec10a852919b60a040c780bd0036382c08486530b02069c66f823b0a52194c14084870fad1f4e5088a1509fa25742274487834e337c11d852919ee149467288ed05021454290845719c236cc66e879d19e21b9c3e984870b4e06840b48e18942f2a846e947d38ad208ec24a84cd057233d43ee875d1c2220a427e8c3f1a762842243cdbf19e1085666d81a701ca097c66f823b05021e74678818f017a006c674821508a2115423d8b0f19ee1f4c29887d51436285c50e8ce519da1b9464a8da5090e14fc2a88cf9134e293c4088e189b4b29f45358cf519f2268c4ea8d870e52274a6b2c91b1091121e0d38cdf04760a043ce8ce9192a121c6ff8d651b4a129c24b8593178e2b3c61f8d9b0e7e1d746d4c9d319e936966d28bc7159e30fc6cd873f0eba369e4ee8cf49b37))) (q (q (ReplayFast.packedGroup 6 0x382c08388ed045e33045638bc104960fbc1f981a102ce339a117ca151422118c37b84fd1b2506f60d380e504be337c11d821519b60a04417882b14ae1f1c37287110f9633b43e68cf70f3a063c05e801b19ba372c08388ed045e33840de8cf91b3215446608c71158e129c5e0823916a602942028ce2837b23b400d80bd04be372c52b8215031e28845468cf31b3e2d4c5e08ac7198206f47038e02845f08bc0fa8dd70572119c6a0c50108ad293e12f8cdf042a069c072823b05021f2c67687cd19ee1f1c372879d19d2063c05e801b1c6a38746798a7511c2293c67c8d9919822b1c5e08d410aa2164c2ca84a7081a33947028de7898a379a6a0c18f04be02f400d8e0b1b3e092a527c25f19be08540d380e504760a043e58ced0f9a33dc70e8cf311c229d43e386e50e221e740c780bd0036201c5278dd319ea131471e8c710a7e15247208b0f130e28546a089c498e3164c6388bc91bda388271ec73f106d374e3b9899d13b639046d1c4670a02368a527c25f19be08540d380e504760a043e386e5100e1f2c67687cd19ee387467988e114ea1e740c780bd0036338470581071b3e092c5e08ac719822854508846313be380c29f8dd3149d387610a825f19be069c072823b05021f3467b87c70dca387452f8a7119f233d44038d7e9c3b085466d825f19be069c072823b05021f1c37287110f9633b43e68cf70f3a063c05e801b1c3a33d42628e3f1c8a33e42a8859317822b1c6608d9911da3394702847b1c79391610a825f19be069c072823b05021f1c37287110f9633b43e68cf70f3a063c05e801b100e20dc3968e410a7e164c5e08ac71982388463888ed19ca390e21b89549c83201c52785071bdd38fe12f8cdf042a069c072823b05021f2c67687cd19ee1f1c372879d031e02f400d8ce11c162024083883711da1cbc15c853f0b2631c45e084fd158e33045084e1d99be069c11d82810f8e1b9438887cd19ee1e743b988370fba202440388050e66338467c8cef0aa238dc4ed84a70b262efc70e8ad70412300270ec5511c3a2efc5e18ad715962d1c59382a108fa082c71ecb0f1c25387610f820d1c3a164a71dcbbf1c73333c5a34e37826a05540d0842b19cd38d612f8cdf042a069c072823b05021f2c67687cd19ee1f1c372879d031e02f400d8cdd1b961da408383a111da20dc67b8ce9034e2024403873519c233e46eb8a5f0aa2129c2338c7109e614d2719cc97133138c61278ddf9bbe1b82717cce3066a339a716c31f079d38ae55a80068acb15942b584569c532a6c4aa4e27916627ca710c44d1c413896003824f1b93372455a4e23923a248c4244dd592aa33ca5cbc5150a42115a59ccac3167111f60ef82a108fa089a0dfcb33049d06f627a8549165e2abc58581bd037e118c36e8a15141e093c46a8b3913e62b0c65e4b2f965e2e5c1278dd5089d388627e8b0f141d30065a382a0956f1e343798c01180a2abc55b8b0b1666386a709c5511bb2384a70dc24f0896070a70accef124e25326fec085044d35964908d649bd7386c1278ddf980a372664c8b3292a7249c4a94dc5898a130467a8ce31526355a657ccb1195d36d65cb844e992b13d42cdc44f172e2e6c5578ab716162ccc6e481c2849b37dc2cc421599e2063c12f8cdf017a08ec00d81a701ca0a043ce82151c2a33dc12685250a2a1484672845701fa11ec67687d10dca1c4464a8ce11b6a3714367818b03221b2c35c8cf319d633bc6ef8cf50eba37ac4148c3718722b5c5638b8b1982166c5878a0f13be376467c8a8f134e20445274b0f88c61bdc0e18b0b155e2e5c600844f04921b822cdc25f19be145429084570a4a33940c780bd003614fc2b3859b0b3a2c3c67383a707aa23d44a84deb8fba1fbc67c856b151e269c4938a529bbf1334550876b1bd1371622b8cf714ae29bc52e8cf519f213344d1856b1bd21ca46f54db5834e337426581f91b69325612f8cdf034e039411d82810a4a339407e8ced0fa21b9428a852108ae15a40fe8dde959f2c441a3cd27000d093612f8cdf034e039411d8281042a385467b8cf119d229dc12683471b8a325467686e503221e740c786cf031a062c36586b919e633ac67785f51bfa33e46ff866b1c3e33d4262875d0b322f0c5e38acb159e2c9c61f8227051a20a270fc76b0c5537f63f785510b2a37f470ecbc705422d3e5678b4e9bff2044493869e9b8b097c6e24347849a33c4674825f19be069c072823b0502085470a8cf714ee1e740c780bd003633746e5834719ea3254676810d0fa2102c3728b530e222efc5e08bc715ae2b1c5678b47198230fc367818b0d961ae46798ceb19de1db42fa8dff10521f743f78cf9124e1a7c335862a9bff29dc3778823037e2c2c5578aad172e300400386e10f320924507895d089e36862a481e70541347e3708b0b1962300264accf10d8a08523ebc231092a08e21a3c01b017a097c6e58cdd049a33c46748cdf034e039411d8281042a385467b8a770f3a063c4d8834719da04343e8840b0dca1c443b787d70d9e1b2c35c8cf319d633bc2fa86330c5602545a98bc7159e30fc41487dd0fde341c4938cf896a72d4c2cc85950dba092422e847d037e113c5858cb1172d1f5e37781bf161a2acc60f86cb0ec50d1e12f8cdf034e039411d8281042a385432980fd19ca38141a387d6985f) (ReplayFast.packedGroup 6 0x382c32486470ed635220b0c15b02c139164988ce69c832b4c5a84d2b8dc2054c6954ac1800e2b0c5604e3f90822b0c6274933926633e271acab317b5388643f88489c3b15e422b4e15889e21045ce8e1398ee312a705c6490c8e35243bb86e48a7b0fbc211853d1b15381e2ca86d38da62e2a5f2cacd17c931d655d8c749c070e5c1f444f592da210427a8c889be315fc40b82bc9bdb02a46754d27800e349c5ce4de987d2339a6f2c849061a0f0a6e5c4a3040531361298280949b293467c4abd957a30d46264d1d9b9633b24edc5510a9a347211ac78313b618cc11a84a30e7617e41024de182d206726abcd5719c52f8e6538be2866b10641f583e9066a0e5422b49a7800e269c5e647d984ba1f6268ecd1d19cd26764ce8cf887bf249448f8849061a0f7c1b94ddb9bba2efa567cacf0381375e32386769b8f165471d82989b63113c5618ba087bf0f7c1e14d4f968e0a7a68fc6ef0e86325668f81c097eb333c5fa4af182162bbe0038aef134f32c455646d3999e2efa29ec54d19cd063e0c7808d034914e629e84530a710e661cc8ce689eb32c462242858d4233ba12fc08d1b6105860b0800e845f023c57842159bba30da0dec37d01c5063e0d081a502b636c2083c6fb0e0a277200dc01b034e039411d80bd04be337c0c78215020e0a043ce87cd0f961f1c2928b970dca33dc6768ce508f6378c38880fd11da337466d81bd19c22c3c11784f514ae2a8c54885a7142a33d467c81a1034a33040328ac7164a0a143698de4850b0194027828d0ffa089c677875f02be0a1467544f599be069c11d82810f9a33dc3e386e5172e14841268cf908ba33d452c81a719be08ec14087cd0a422e5c3e386e508ba33d41268cf9037a33846f18cdd19ee1f2c676852519ca23b43ce8a15197e330456b8ac7199a2c9463e859b0342069403284f50da70a2c2af822719ce1d7c369459b87de109c21f843919ce33cc67189050ad7228c4a444f5834e337c11d82810f9a14845cb87c70dca33dc3888de319ba11ec1268cf91bb206f467081a109ea33bc3fe8de1147a16ac2498df089eb05ac4028ce71c7a376c113828d147911763b984cd1bd109362b289a71c8108be11d8cdf034e0a045cb81bd19c21f1c3728de319ba11ec22e859b09ea08bc5518a910b4e33d467c81a50342131c0278ce30136003c52b8de50ffa057c677422f894e08ec66f81a705022e5c0de8ce10f8e1b946f18cdd16ea33d42638ce3087216ac6f0856b19f21ff467781a50342023c6a741bd8ad2371a083cdd7034e08ec12f8cdf042a33a408381bd192a33d46f68a57031e02f400d80e505021e743e687cb0f8e33dc67686e501fa1c446728e0508f608bc5878e1319f22a34679841711c20932117c25f19be069c072823b020e085414087cb19da03f46728e050f9a33dc0de879d19d2325467a8ded14ae063c05e801b19c2371c29f859317822b1c6608665045d375e0d3823b04be337c10a8ce9020e06f464a8cf51bda295c0c7801b01ca3374140879d0f9a1f2c3e38cf719da1b9407e871119ca381423d81f91bae133c2488ce31b8e10446708599161e2f045638cc10cca28526f6c0e5094e131466e82810f961f1c4178ced0dca08cc07e81f91b3338146724c95820e33a410a81bd153e33cc20b8a8919f22a5467b8a57031e097c66f80bd0476006c0d380e505021e743e58ced01fa23846728d991c0a330423d8ac7178216642ca845d1929379e3578e149b97342467741bd84be33a40de8cdf042a03940d3823b1b95374e70b8afe9b970a043e687c719ee1b9452f8a7119f2374c67a4d9f87de105c6ea4d9d929a33ca55bc6f30f1a2adc3704d538d9a1aec6758d5319dd351e6a38cea9b2732ac595cc41165531c60f08593177e2f0c56b8acb168e2c9c1508b538e26089a597ccbb155f30d459b4a4f883e2542125c6b519dd06f65278ce10496041c6748215031e097c66f80bd0476006c0d380e505021e743e687cb0f8e1b9467b8ced0e2203f46728e0508f62c3c0de8cf91c26129c6f341bd84be337c0d380e50476041c10a82810f9633b407e8ce51c0a1f1c37287110f9a33dc3ce8a4f19c2092c674818f017a006c6e989a71c8233d429f84c50379293e0838ce9042a063c12f8cdf017a08ec00d81a701ca0a043ce87cd0f9633dc67680fd19ca38146e3853f0afa15e467c8ce707fe16545e08ac7198219946cc424b820e33a410a818f04be337c05e823b0036069c0728cdd05021e743e687cb0f8e1b9467b8ced0e2203f46728e0503f2375c25384d3092e124467a8dc71c8229c46708cf90aa206f63328c70820f33a410a818f04be337c05e823b0036069c0728cdb05021e743e687c70dca33dc3888a4f14ae06f41258b5319f2154408384c5095612dc2608cf5161e37646718a9f141e33cc6608e03158e33945e0842f0b2a06940d0840101363584673410784be337c10a81a701ca08ec14087c70dca1c443e58ced0f9a33dc3ce818f017a006c638859311da2f046728107158e38145778cc108f62abc7108b2e96a7069c66f823b0502295c3e386e50e221f2c67687cd19ee1e745448a8d19ea33cc26288e118e215242a68b0f19ce28546608ac7178216641f78413034a36740d0424b84be337c10a81a701ca08ec66d82810f9633b43e68cf70f3a063c05e801b19c2)) (q (ReplayFast.packedGroup 6 0x3a4a05bc24b054a02dc1df827d1d5e345438785cd129e3aac7118cee9d5f0a941548cdb049604b47358cec96132b4c5844eab8552336c0968eae8af315e467340a38146025c00745d987ce339a125ceab19de092c15282a919b6176476386511d7d3b2617083ff0a9e2da2763c4311d663afe33c8eaf8d5e33b2755c24b086217644a7891d1256388c18683c30a320e7a74acaa5153e33a42628cf49c0b1a8435388c30c9d2da63af8a650a6308a46dd859684970a9415485d90556092c0e481d10e163aac05a424b854a0aa415580b70e1e092c2e38ced0a622da21f6c3ed19cd2da667782a91d3114c62e685d9005a003c02a82a51c461a9c4068b688497176415282a90556336c6758b691d06092a155cd150eea02d2154c1211d5d0a962ec80b7026a013c007802d004e00a4387873f0ee634543ba8cf519d6337474a828105520a941558e050a5614c42928cf719d229c42628ebf0136059c0b4883519c613c46738cef151a229c1fc8cf90a9e244c2c88bbf17862b5c5658b8b194a0f5c4e48ec58636261c2524ebf99d6013c0078027005a336c33d8ebd8d8233b274ac5d9009e003c014802716d30a0428c825a8bb31b8c00581150bb23a54757828102c2057c3808b689d2b04542ec8ebf001a002c66d80af1d2a036c33c8ebd19d93896150829f03ba38926e4cdc9000d2ad664c8ab49d87077c0ee8d269d83256450a4ebd9a2a0a04419870b0c561a6475e4ebf83920a0274ac00d001602dc05780ad1d2a0e6c75f8849061a17344334ebf822a002c00680af015a3a54070867919da336c75d89231d7b1abc6774ebb8862253a74acd150bb204540718e950e160a02759c8c3129d3a56218862b0786253c186887d118621222ecce05022a037c06b8eaf016e176474a800d001602bc26780b08bb3045406f8679022a035c75780df016e176474acd151d2a3acc13a870e9d6717343128e230d451766006800b016e02bc0588775039208cc218870f093e176418683729d5f10dc0d04e9584a61b8c5b4c839151a207441943bb910e212205bc3bb0e1a02dc14086ff0e1219ec41c8ced1d2a2da46758ead0786037412f8d4e9ce32aec7384ea79d4e1642756c4371a9f1b0466d4b6990722a3467c8a9f19ea20cc3ee8e9514ae149467482810476029c05580950142336c6718ead001e10442618ce101ba0b3c2a883c30b2e107c5df8ce715ae050c6a740b78dfe02dc54f8838816f337437f870919ea3abc1f78435086210dc20f8ce919b6339c26282e1016a02dc75480ac816f1c241dd867b19da33d437f86e300ca002405b859917822f145638acd19822c144ab853116d233dc421862b0c123acc7418ce09d67050c0c986650cc6285205bca711c9102d605b800901693abe1dd851916d2210c422886307863abc004800b1d660e7a75cc1ef1d6f1b8458c8eb5996a300a55ec841157a001a759c3bb0dfe1c24371867b129e33b44958cef0c1218ac758c6a919d53abe1dd86ff0dc63abc0d088391066253c0b08a8d0d3a2072757ccf50e1a0eec2988cf70a4a33a45388cdd098a2da443183c306fa211428c86ff0e12336c4a7867b12aa23d41708ced151a33e474c8cef1256339c1cf83ff0a9e00342cc80af177e3ab456b8ce11716050c1ea4ead989a3aae0078ea980aa18aa753cddb1d3d3a963ee88329d331abc66d4e978f4a278c5074e9590c611dc54f8a9912fd0eee74a8027022a003c02a81210dfe1c241dd8e969d1711dc18b43bb8776009c08a800f00a60f04218837296d311cc298897e87773a540138115001e0154027805300a2048466d86ff0e12019474b84310a4a33a474c8e050a320eec13b84d107c60ad467a8ce707fe3a2a561cac316d138fe71f8b209d47299474f8ccd15ae2efc2c94ea1973232d458c4e9f947a28fc4f089e31d3b262c4c48e129d370e541f14e998922381274bc62b016d3a560138115001e013c02980510242336c38686ff00ca024c6718e891c0a146413b85250922134c15a8ce919ea10447454e938a9a0a7a748cc9916f13a3e20f8cf29d1b0ccc2278b63196a2e62745c0e519b61c1437f8e8b19f22a3441c4e8b99c20b3c4d8846d094e1c1437f86e3144229942a888391066165c54c881d178a25fc5668845160a064c0a18ce71256253c1f6841f07393a26119823900a23a1e013800e813f024c04f800e9d0b08cc66e4e83901a20ca709c6e11082384c60349d3953e274a740c957142939fe4078a509cfb294467c4e7594be1662699cced19b639d46994e7b91da0ed273cc31d0ab60f5a73bc37f0aaa0f5273acd151cd539ce289851f08ad39ae3608cea9a6733847358cec962f25bc6998b169ce3312c4204e6f98922102736c6350c56274c02a88810c1139ae35788371cd320346774e6789ae115a732c56304aa0ae2731c5690b55398618d88869cbf08cc01481c9039e02c4006804f1cbb096422b85690569396e0d081a502b608ba72cc7cf0dc9395e3f78551053d2c4e04a80a1001d2afe55f8b129cab17cc0038bdb196a2ac2527c143028a33bc673892b149d2e865d086e11586302a729c92b12a1394655d8e4f973a113a1efc43107bd39362128d509bcb3414677491f88620e5c48f89251bc9341633d8679005a3412725ca5319f1349e693844e9c9314c467b4d3f884634fa723c6791c17) (ReplayFast.packedGroup 6 0xf9c67c80b519ea2a7c73643e7951a254476886090c5502d65388437022202dc670879d016a1ff42a88ea31076239c77440b782b6068205ac111086e244c673815d034102ae05b80ab086e02d40d042ab83c21d2c113419591ce3b0205ac0ab016a33bc0138125022233b400780911d6102ae05a8cef0156336c15586af19da06540138119001e1ad402a897f19d5065666d8cef0cf6171c77040b7816a33bc6ac8aa519d22a7c67a80ab19c6130c05b8cdf14ae019409a804f07ce065466d82db082216645e28acd160a064c0728ecf0cf600b40564195809e065476c8679005a036c00743e7816a33bc6ac8a8d19da1abc1f38cda87d3063c67043e799de3ac43718d15013a20cc0b0881c8263009c0678195026102d66ac8aa519d22a7c67a80ab19c6130c05b8cdf151a33e452b806507ce02d409a804f001e00b4013867b19da0fac1f48e23129d0fa603280b719be356452b8aa519d22a3467c8a99153e33d40558ce3098602d409a83e7009e003c01680270cf633b41f58029005621141f483c30a06115c1cf897d02d60aac38743eb87de10dc20f8cdb19ce0b6c07d81930a9e1f4c2c943e988a2115429b40b587d2339c49580b5129d0fa605a83e71ab22a946748a9f19ea02ac67184c3016e337c5468cf914ae0fe42a78591178a2b3458283eb19da34240d08cdb05b603ec1e280650326050c670880d1c0a0154007894f005624741f44d0987d635645528ce9153e33d40558ce3098602dc66f8a9919ee2a3467c854f016a0f9c3738027001e04c402a808d1c0a33743ee82d71de52ace4ab870e87d735645528ce9153e33d40558ce30986295c1fc80b719be2a3467c854f0b222f0c5658b6f078a02d41f3806507d603940928aa519d22a7c67a8ce30986295c1fc8a8d19f2153c2c88bc5159a2c140328cdb05560b6c559497f8b8e18aa1f5c67b1a12171c67588a706ce0bac1f4c3c30a060e7a05ac3e71ab22a946748a9f19ea02ac67184c3016e337c54c8a8d19f2295c371806507de10dc20f894b19b60aac67382db0a9e164c5e08bc5158e2b3459e8b0507d233b4682805100a6015435186a70c8e203467081430326039433d870b0b8e174c05a884904663b9c44343e985b633dc03286530f7a03ec13881930d82069c0a18ceb19c2203470286a50c4a193c387884508e625fa1f3cd59154a33a454f8cf50156338c26180b719be2a3467c8a5700ca3abc67683e719ce0fe42a78591178a2b3458283e907d610dc66d82ab05b603ec559ce830326050c67043e9826a057c0b78cdb19c20b0c1f443eb9ab22a9454680ab1d5e0f9c6738ced19c602dc66f806507d6253c00686e312461a5c3038d1510650fae5528ce9153e33d42618a57151a33e42a78a9919ee0fe42c88bc5159a2c145e18acb16de2efc56b8ccd0dce0fac47a8e2310963a7c3ee86a101aa03841e182eb10ca0d9c4538ceb1a2a18aa1f5c6a70d46203406a81a119c2336c162814307d303ec0c943e7801a107c4958171072e0fa41f384990692211c4428cfd101a14042c240ab9bda33bc7778cdb07d63374055809f19d63abc75e43eb816e337c6ac8aa519d23b8c6f68cef1dde336c2188a8d19f22a7c67a80651a9e33b475780a319d61d7c682803900a6013c02a8e03156614fc2a78ce712560faa559ce95154a33a452b859317862b2c5938229044e06a45594e038cf63aec2e98e2295673a545528ce9153233dc52b8593178a2b345828bc1158e33045df8ad7168e081c5468cf9153e33d437380e51df2001c77d8ce11c06203458c86a10d4e2acc3368e231de2300c18688670e3e1b844ab89e30f12283a77dc23d026e064c14f83ff0fba339c49586a69df3039474a8aa519d22a6467b8a570b262f045638b3d040e1b9c5588ab915662aec58c8c071c0607843708ef78f523bd6120826c9c0710c45468cf9153233dc54f8cf5154a33a43738ce1101a1a84353866d1c463bc418688670e3e0dcc4be81ef08f613aa682ce871a09353e6ac80b719be2a946748ee31bda33bc2188a8d19f2353c67580a31c062a6467b8aa519d23a5468a8431151a33e454f8cf50dce20cc3ee8ef3929e3bc647a8e2310963a8a701c53f0aa2153c6708ce702de24ac7014d4f9bda33bc6a78eef886208bc776c1111dd7057c0d04ee385ae0b6c66e80a519b537b67718ced0d5e1aa46f68cda9dd3164c5e08ac71982284450a89591d461fdc7724ee7892e26aa772c9e113c6384a6cbc44f1b2e0942771cee319ba02947678cda9dc710c44a782070cfa10c4771867b0cf200b42e388c30ca233fc00681a1015d3b8e08c81250146336c770c6b519d53b7e16b82c119d23384731ce631ce53b762a78a3c9daf14042c14e918dc23ad45b14e638992398a4bbc97719e9390e37083911d2230126accd591c86345441c4e439dae390c05a4edb8dc2301c63b81dd1572001a76cc1250cf53b5e3ba88389cbf3b5c72ec5ab0a3e1592159ce930eea10d476c82b30562158c72e84d71cbd3b662d58ed7899639ca76aca7109861662769c67b19d93b4643e862a9d9f1abc35a8ced19d6171c04a80a10cf619cc06a800e9d9b0fac6734ecb955a001a369c6d307a93b1e005800d01653afe3e981929d5f046432486789d57297c2ca4e93801600340584e1d99ce15cc70e42a589a6137422b424b859e)))) (q (q (q (ReplayFast.packedGroup 6 0x337a08ccced02323392089cced0226336a08fcced023e336a3b9ccf50ee633c23eac7d519bd19be3378cec8ce319c467647c599e21f1467b47cd99be33dc3e68cf09af733dc6bd8cf08fa333b43e88cde8f9f33b43e78cf68f8733b43e18cf0905720ac67847c999da33c43e48cf68fb3207c50087d88f9733b466f87cb19e1286e50d8cf6902333e44088cee900b33bc4028cf0900f33e44038cf0902b33e440a8ce09033207c33e88189037207c51082831035204e670881319dd205e6778cf9102e3382523ca4719f10abe1578ce0901f33c467c880f19c139a66788e6919c12026670880919e120e641c8cf0906720cc6784831906233c241bc83719e1342e6738cdb1a1633924a7c94f19e51f6e500825d0ca61f6a29ac58d14020e8429a4aa9940226c42c68a21127e2aa2555ca011442163440f89b1155536066708cf519ee3604678442999ce33a42148cf288431084674442799d2336c2138ce6954733a467a8aa319e110ee6748cf30876338a21fccf319b610fc6744931926224dc424412199b604846724ef3942a28444ae8ef193ca113a528cca71949292e528849d14953bbe47188e50fab33dc3ea8cec8843338c2108ce68eeb1dd43b486e49ddb020c03f8ceb0eff1dfc66e4eeb8efa20da774c77f1dcf20dc41c88051af5294e52988110dc9294e3538a530e6e1b92771c45f03813b863e4877f10713b7e0a38e76899b136426684569d6b262c4c485f10dc23ad45ed4ed792b6256474e4ecf953235ec41a4ae7826e2b9a760c95b035a1d5c7574ebd84d60884758cb3d19862c92757c2291b26272a573c0e7047a064c0668aff199e2b9a756c5a707853aa6190831f15791a8632486a0972b25245638c871cf22b4e5698b948c5b19c408f8113001e02442fe862c9d3706b41384e998aa23a1e0a287fd054139b632386a09cd717d43504e67832609c403f81a7046308c466e4e63990a2c1e6208b069cbb09b413580f301ce06ac6934e039b92270c4e084bf0eae2e82563c94918fa2b1c6608ded942228546e8c9e513c637264ad895d174135660678e869a9f1f0c3724d099a2a20da603c1a5023e05840d14ba19742113a15ac2b505761cd41014c01872a15841f24b27809e03640074ad780ca0de2566c37906e600ac18c4acb87660ed41bf838305da0bc470a4abb8b8e172437288490e66221a4eec6730c4a1a8a493c4c30b2d132e2658e6689e31b1435e8dd119b50fae29f854d05670ad46704107820e33d20c7c16d04ae15cc15d40ab9d36339a052ce5d0a26135204ec0ab0f8e337c1f580a5013a3b8c6748aa51cc63b7c4938cdc813b02941f5809d01561f1c66f86fb09e2249c0c78cdb05b633a455282b30b01063e12f8111031d249e05283eb01561f1c66f86fb0dc6338416182c519b633a412f8aa5022220dc72f81a102be2072278ccdd01561f1c66f80a505ae33a4552892689df13c422884ee929b2b4c596480d899a39ca052c0ab014a0fac4068cdb013a33ac3e1894d19d925fe54f89dc929b08bc776894c92ab08fc11e8d2692a3078476d40a5814a249e1f589548263301c37040a5814a33744068cdb07d6027467580ab0f8e1f0c67686e31af633dc3ce86e714ae2a9454f8a8d10563a546748cf519f204c40d08027022202cc02a8e05129904c666e8ceb0ebe338c4538cdf19da019409a804f026202cc015895119c215446388593177e2f045e18ad7158e2b2c5d98cc1164e32940ca8227045227240ef81ab1312249c77288d5078621041be8c4b15762e74227823f09fd25460b4894d8d5233ba493c55118e2164c5e08ac719820654119cee5142102964068cdb07d602ac3e386e31af633dc38386fb014a097c04c8ce3022202dc0d08ce1026a35840af8ce719de25545528a9f151a33a467a892719f20fe42a88ed504661ff45df81db15ae3002493c4670a6e115427442b7856e338215cc2b919c1203605587c319da02747354581954a20da20fca591d3d0fae04e8ceb01561f0c7568cec87cf20344058ce119f20ef62a88eaa813b02ac38186fb1d5202721dbc2eb06cd027605587c319da1f1c66f809d19b603ec3718d7b19ee1c0c37d87050f3a1b9c032858119de0edc52b8aa5153e2a3441583e719d233d467c82db07d6107c4a788f51c4624ac425886719ce0bac015830d07fe153c0078ce31cea3a9c05c8bc117862f145638acb159a2cf45b78b0504e209b41af819304761e4c18f831d0286338415d82b70936160c27983bc883f0b6c0328135083e3afc73a441f88220ffc6718ce702e2028a1f5c09d19b602ac3e38cdf0f3a1c1437d87030dc635ec67b87c319da03ec2c08cef076e2a9467482db151a33e41f3882b14ae01941f7841f07d639d4673813502862f046708ac7167a09b411d82b70576126c76b43bd9b2e09440da8dc8876f255421a8ce905b6253421a8ce9083e339c1f789271c4633e431588670a9e1a6c34683b7077a00ac755800f1782038c33dcac704762cf4136458181561f0c676809d1d310f9e54f8cf5154a33a474a84c3016b160466e409d81561f1c66f843701220274053800f19ba044405b8ce10cf60b0467783e7154a3a5405a43e7886e044405b867b0dc61bec38183e7103a20da05ac0b519d119ee08884371dd502d63718d7b19ee10dc3e18ced0e061bec38286e70cfa) (ReplayFast.packedGroup 6 0x10f66798ce3087a336a4a5c94b19e510ae6738cf30856336a21ccce919b610e4671443199ca33cc2188ce28b5316a467445a78b4e33a233cc67919d919ce3398cec8ceb19d46764d0199d634046764d4799da351c6784d3199e233e46988cee9ac333d46b18cf09a2b33c46bf8cf4906b20d4678477f99d61dfc678476d99ba1db4675476f99ba1dbc67a476999e21da466e476599e21d94675481f99d6345467846298c5233aa313c62719d51e0667a8cf10f0233723bbccf50eee33aa311c62319d51dc6678877119d51df66758cf10efa33d23c2c207103e26c43c249d193a233d2096ccdf19da04b4672412399be33b40918cda84ff09fc66f427d84fa337a1e0c3c119c909de13b8cde822b339408a8cde822333940888cda84f309e466f427384e6337a08dccdf0236336a0cbc19719b5043e66f810f19b5045e676811719bd29065208cf8905b20b4678459d8b3a33a250cca1919ed20be4178cf08b4b16946744a43948633e2552ccf31c0233e2544ccf519e22a2467c4a9599ea33dc54a8cf0950b33e46788a8519ed2a8667a8cf3154233a254fccf319ea2a7c6784a9399e633d45498cf6950333e467a8a8119ed2a5e67a8cf7152e33a2541ccf319f22a0c67b49cf939e33d254dccf319ee2a6c6744a8f99e633e45478ce8951b33cc67c8a8d19e12a666798cf1153233da54ecce919ee2a746784a9199d233c45528cf2935f33a46788a9119f11e1e4d8860b040e1e1a18ac34d07420c5218cc3a1063124fe6738d6119b5111e1d0834d030e24fc2c684469277359c673467d944226ba303c60b0c0d182633e8608878b0f1449f8a211275355667c8d5519cd26165008984930726c44c146a38d4633ba1f2c3e519cd35266758d4919d933f63298cfd19dd35b667a8d6d19f127f650089fc99ff19f467f493d878a19f4510893c93ff28844ff4a5594aa33e26baccf919ce33bc6ba8cf084b3097412c4537940209742c6853683ab097410381d485030a0466f439d87420e721ccc39919c90e6e1cd8ce4872f33941cb8ce6873f0f141cf4a1f943e33da1b5c36b19c50cde673833719c50d261a6834886d30da467143d987b2339a1a0c34119cd0cfe19f8ce286970f141a5433d867a338a19dc33b19c50db61b68ce28b170f141418a210b150d161a683c506890d0e1e2834d068526b64d889ac840b0a0c1024201840e0a0c1004203840e080a0ffc207050607fa29dc25d14020e8429d457599f215d467345399402163412e83a10a71139e103858d069a139a4c0ca0113622602275c9b1040e163427544ed93620d3410384ec89d326c41a6858d09d1146e67b851b19c9144e672851319d10e56673839519c9145e67b851719d116162c68a21050616121f0c3e119cd0f6e1ed8ce68ac3339c2b08ce88acf33a42b38ce68b0f0f141418a210b1a161a158c2b119c129165228cf8855b0ab467045a18b4233a22cfc59f19d116261e28283144216342c44583878a163451085828aff33e4670857f19cd15e62bc8ce08aef33e42bb8ce08ae733842b98ce68ae333a4670857119f115be674856f19f115b66748ce10ada339a2b4cce90ad233822b1cce90ac633826b4ccf519f235a4678469f8d3e33ba353c6a719dd35ce6788cf919b6339c6b98cee8baf175c67645c999da17246754d0799da33bc6838cea8ba7174c67645c799da171c67545d58baa33b22e7c5cf19d5172e67685cb19d517362e68cea8ba317446754aa7940226c440f8a21127e2a9a6afccdb1abe339a1bdc37b19c5275e4eb8cf4847308e466e4237846e33722d5c5ab19d127664ec8cf493ab275467a46318c6233aa317c62f19d518d631a8cea8c6718cc6754d7799ea33ac6bb8cf08c5718ac67540b3840e182c1a680b287870f0c67246258c4a33aa04bcceb012e338a054cceb19b602a467140a199d6028466e422d845a3372053cceb19b6029c66e4dc19b82336a04cccdb013233720cdc19b19b502d605a8cea8137338c04d8cda811f336c0478ce2815b0d341038187015902be0c382070c1602ba221c34d0b1a0f141d0893f08850c5e1a6831689df0d342c689b1040e13ba688ccf11a2233d2335c66b19d919b63368cec8c9b1934677464b8c9633b2327c6530c9d35f633e8d7d19cd194633e86508c9333b43248cee8163061c305834d016104ce1d0825d0ca604ca097c25d0742061c097417d8cfa061c141817c82f70f14141818702f505fe1e2867d030e05fa0c0c3c50506061c33e818085770aec67042bf857e338215ec2bd19c106760ce8cda8347068c66d46a58d4a33ba2eec6530bb9076612e81d883af081c0eb45db8c16176a3b5cceb0ed633d23b3ccf10ece33d20fdc1fb19c107f60fe8ce083eb33840fa8cdc877f0efc672452599d233942928cde8a57337c2958ce49c93337c7248ce48a4f33dc674852719c9049e672812719bd04860908cde824b33b466d812519c910be6728ce3085e336a20ccce719ca1064671443599ca33a421a8cf2886733a466d843319c9106e6728ce90836339a095cce5025633b208eccdb023a339220ecce519b61074673481d8cfa2884141881c830b0f1433e82830309060e1e282830cfa061c0c14441878a16341a6818707421102222c3c5069a061c49f858d088906860d08cda833f067c66d41a5834a336a094cced0252)) (q (ReplayFast.packedGroup 6 0x33944068cf4813b33cc672809d19e1338e6798e9519e130be6798c2f19cd0a9666e82a519e925fe6798cf512fe33c22c0ccf319d2160467840a399d6028c6714e239d4a33c2670ccdf19d2399467042a999be339466d82a919e534ce6778e6b19d534166768d0519dd27766758ced13ba33ba55dccef1c4633ca329cced157633aa0c3c1870ca634cc6784e0599de194c7024d6599f2359467949d399e233cc4e98cf4856b3a2466e4207840e0ad46704e1d9c3a3382600cce719d2300467240ab8156339272dcce91ce6339256bcad719c502966748cf919c602946724d5b99e6356c6724e5999da336c76c8ce49ca733cc6718ebb19c92c4e6708cf11cfe33e20c7cce7031e338205bcce1016e336a566cceb162633721d0c3a1159a338a603cce119da301c66d44cb99ba132c674409f99ba027c6714e4d99ca33a467c8e5f19b9391e6788ce11d0633ba278c4f119b939166768e6d19dd38f67688cea87cf33bc1f38cf09a9f33b46a78cf08c170d3430582071d8d38de1a6860b030e3a4a6dcceb319e534266788d0919d52dd66dc8cdc940333d45ba8cf088bb33d4678845d19d1093667c8a0119d20934678491f99ca339c679891f19c50f7e6728ce719e60f7c671433599ca339c19a8ce2949f33945278cf293b7276c6794df199de33e46738df119c137966f28cec845f336c1178ce284bf336c12f8cdc9c5333b46758cf51c8e33ba626cce1189a337a70fccdb19c6396c670453d99b614f46714dd799de375c6764e0d99e6339c7298cee87d333741f48cda9c1733d46768ceb1c1633ba6e5c2071b9534fe6778ce319b634fc6734e0199e6339c67c8e4d19c537866778cdb1bc233822cdcce90b36336a141cced1cb233da0b0ccdb02c2338211accf519de33ac141823519b9168e66e82830b4537fe6798cf91bfe33ba6f7ccf51c3e33aa6f3ccf31c6e336a6e2ccf319b6371467b4db399c233746d98ce89b1b33b46c68cea8acb33a42b28cf8972f337c5cb8ce89bc733e45008def19e1370e71e8cf09aa333e46738d5119e51f5e3eb8cdc9b7f33746748de319e1254e6798cf912a633ba6c4ccf51b1233c26cccd9919bd36de6df8cf49b5b33cc67b8e2919d1363e6798de719f1354e67a8cf91aa633c26c2cdc319b516361a682070b1a36126c1cce71b1e336a6bfccdb1b6e33826b8cd8319e124ce4998cee926f33bc49b8ce6926b33e449a8ce6924333cc4908cf8924b33cc4928ce69a473914677492d99de24b467c492f99ce24bc67c4a499a4633ca48eccef123a33ca48dccf9123633ca4fcc9f919f127d667b89f519f109d613a8cde83a7074c66f41d183a2337a510ca4919f126864d08cf4934b269467c425599be0954670497992f233d24bdc97b19ed25c667a897119ed27364e68cf4854f0a9c67043e387c6339a4d1c9a319e9267e67a899f19f114be66f852f19ed25d667a897519ed1486674852119bd27ee5008a2113f5096e141825a839b073466e41c599ba071466f41c999ba072466f41c799be071c66e41cf839e33720e5c1cb19b907e60fc8cdc83e333740f88ce083e733740f98ce0899f338c2678cdc8d371a6c67746978d2e33ba2fdc5fb19d517de67585f719dd18063008cee933b267467a4d5799f233dc67a8d7119cd24e66778ce7127233e22bdccf519f2339c678857b19ed27de67c89f719ed15f667c857d19c1137e66e8ce909be338a268ccf509a2338a269ccf509a6337226bccdd09ae33a226dccdd09b6338a26eccf509ba3372272ccf519c6139466e422b8456337226cccf509b233a2271ccf519ba138c674452d99ee14b4672451f99ca147c674452399ee148c674451d99be147467b452999ee337c2948ce884f709ec66f451999be1464672451599be14546744d0d99ea33ac67b8cdf1a1a33c268bcceb1a2e33b23c1cceb19ea1e0c66e431386263392186cce5061a338a188c31119c50c3e1878ce287730ee4672437386e6338a1bac37519c50dc61b88ce28613338c1848ce4861733941858ce286f30de467144c999d2132467144d599c6135467449b199ba36b466d44e199ea338c2708ce8935733cc6ab8cda8cef19dc67645fd8bfa33aa0fbc1f719b917fe2ff8cea8c0b1814677409199d6024466d409599d6025466e409399ba024c671408d99ba023466d425784ae3382129ccdf04a63382347c68f19dd1a6634c8cee8d3b1a74677415d99ce057466d416399ce058c66d416599de059466d415f99de057c66d417799de05dc673417199ce05c4677415b99b6056c670416d99ce05b4670417399ce05cc670417599de05d4670416f99c205bc677416799c2339c0b38cda8f8f33c43e38cde92e733d44b98cf68ef333ac3bc8cdc8ef733d43bd8cdc8a6726c451089aa84bb09742c683a10a65202e6788cf9101633ba2faccef0bea33aa323ccef0c8e33b2346c68d19dd1a2e3458cee8d231a4467746938d2633ba34ac69519dd340e6778d0319d517e667585f919dd180e3018cee82d733bc673816b19b5248e677892319e5359e7068cf8925733bc679892b19cd05e66778ce702f233820b4ccef19b605a4670492999f2339c4948cf287bb0f74673436f86de338a0ccc19919b5108e6738ce30846336a21bcce519b610dc679442d99ca33a42168ce29ac733947478ce6884b339c679842519c5) (ReplayFast.packedGroup 6 0x1fc0c94f99880e064a5c4cbcb17113e5e3fd82a09f2b0bc444f8b809f270c841b24f91834a068c0678133001206125c0cb8107692e2e6678b8b1e173c2c1ea4b4787e22d1c5c5829f07aa0f5c11e83831d513e3e3b98f8d907220dc3e38f8b90121b927c4c7731f0f20e441b87c71f0b20143724f838efa18d27c0c37f076539ee1768e7a973f2e7c2274f7f8c5618d402a86089efb2b045f84f7b8bea18aa26cc4d913093de6394850d9a4a392c28689fc9eef18bc6ac86749eeb06ac0d6896c9ee7009c0994b8186ce2e046618b6c9ee312bc1b24db5996236d2765ccb11d953dbe67886e51edb171c3154f0b87ae0e0c7854f6b83b23da611b80291d0922063c18f5b1102285a7b3c16f0d493d963c088389ec707841504f5d8ac63d727b0c5171ebf148c22b4f5d8ad2115a7adc62b1eb618ca427c84f06cd3d6e01685dc9ea30bb41da4f4b97862dbe6538b6e9c0f381c1ea4a198cf2232c0708650904f21942ed45098a060e7a187ca191ea20b9c187879d0d961b1435c88270a123d3c369ced30b923d62284cdd51506153c549837d129e23d44628abb0b923b4c339812b01a61a543468691001e0e7c31785090a1e025c02882bf124e050c3694b9199062e4250cc79d1e9639243d98a189df70c3477d4f4b9e963d3c1e1830d0d723d6655d894e84eb09d415c4f4b8f3a3d643d887b51e9e14ac1e18f5b1e960c5a7adc0371da53d6672487b30f3a286636586b91baa253c55d8a190b923b4c1e088669eaf0bac1e14f558c8e23327a9c19300ca1b2c31a4f518a4e1ed42924f4f8f621ed40964f4d88ee218c18c4e538ac2394a75bc64f0d45394e2b384569c03028c1ba43b98bb23b34284839c861f0c3c3d987b10772102c29443b9861e1ecc3d88e48824f0454093800e861f0fbc3ce830f0f6a3adc70085270a3614b420b83ff08ae38bc72984911e920e5c1dc83750d96028a7a4c3e507c630bc18683c306ea35660278d589ca738bc1b983c107be394a700c3ef081e102c1fa8a9b0a2e148c26a84571c5e159c7008a1f07430e8443183729c03115c7178f4913fe38027a4ca4911920f927a1c2371ade1c040ec4eb78822101c293434d90c60d32187c30f0822101c292430f9e860fbc187894e964f3adc0f6430f861e0ffc7a186b912550c3e3ce8b271e9214541874f478e163b4a187c5251e860fbc1fa8c2f14920c3c7a38c2f06e63d2e4328ed2861f045c094800f073a0cdc1b98379061e013c22b856707c52c9e59383f50a492c9e5938f4989922e5a593cb271e8f38bc5cb4b2787de3d141bc837300562c9a7a2c567172d2c9e1f28b271d993d0e20b840f0a493b0e032808300fe3d02582c2c903262c045828cc319062cf45a6827104da0a840d581a9047a3b0a7a0c7830c653cfe2bf83ec9e7b089c1b281db1e770c6c0314f3999e218ca79bccf11a913cd62fc86329e672aac6ea4f31950e322242cc8e710b22852797c92b129d3cb65528dd49e5728a45074d138eba0214453822704520d9c4e489cb091a1c940d682f11a263ae4794c7e110513c9e2fc86a29e4b310461f88289e4718bc31986fd0bb93c866b386a69e3f19b43174f1d93c6284278dc8170d4d3c66617894e9e2f205c3524eeb87e63baa78acb6f194e31fa789c7eb1dba3b44788c6471e1f18144244f0d99862e02785c3811d513c265498d389e0f22444e44f058e721822781c73f0eb218d2770c2e705be0b4c77081a49e031cd46bd4e5185ce0b7c17282d3011a394277fc73f10713bf60fa82b89ddb1e046d34e519d4a0fa24bdceed1baa253c7288a991dfa1b2c4bd4efd8d722aea4bdc97b061e3bee2e488669df308ec14f4eef8252003a776cdd515321b147284eeb8a9e1652774cad319b1271e4b789c69dcf0ce467b4ed980a60d2a728ce51135533de2338cf69d6711b423b83729ca33b9c0548a991506253c728854f1db1394677389b115320b940548a930ebe131452b822f011e39442cb8bc7188230fc75988290f3a1af435881131bc93ace54c8a83129e3acc3f58abb061e119c1b94ee79d6611a2770c1a30236058276ec7dd0fd61fbc0b486a49d6726ac2288a991d6602a4047894f10fe0d2c76cc6b112552f265e58bc90b313b463f587ef02d23aea767c72919f93b1e39f87590c653aee3ee87eb0d4d3ace237846706f53ab63ce88289d4b043c08d800e9d43191c3524e9592263b72749c54d0b293a3e12982ba88d30dd423483789d17047449f4e519ca214b2744c3ef1ba93a0e051837a9cff17e43534c49908231b464c8c489ce729944c48a3e98bf320c62f88789cdb22fc63e8cc318d132966528ca719a539462338e509cd7223c4e44e65931228da728c405081a102c1f983ef1baa2a647288c2f12560c3c1bd86b101512e6665a8b99089d397e0f68ea1089d39461f7840d129d33e647588411d3a312c1228e5099ef11bc1b94cf18ed61ddc3724cef8d861aac673cabb1b39337e23c870d03ad24c6677893119cd292e5258cf899bb3bbc66f477599ba1dd46784cf59dda33c2675ccf119ea3bac6754cf399ba33dc6758cf11dd233ba676ccef19ee3b9c6784a5399f2294c6774ce999da33dc6788cdd1dc233aa266ccf5099a33a2672ccf319e23b3c67b4cdb99ca3ab467446a199da1a84677462d99b633b43168cea869b0d34745480d99d2))) (q (q (ReplayFast.packedGroup 6 0x2fa25e7ccb5179d2d6665a8b58966332d45984b0d996a2c325ecccb118192f2e6588bd889ff2f2c27f448f9796123a232cbcb08c900965e58024968b2f2c5a2472798821c9a5dacc411769033662080cc809b31040264b4398822d0a611cc83184530566418c1495b7320c56d4ad599062b5260dcca7183530466538c109773329c5dc4bb1994e2ec25cdcca717352b766538adc95a3329c5684ab1994e2ac245fccc3117d217e661885e8f37330c3cd46f999861be25d4ccc317512bae6618aea95b3330c56c4ac599862b1260ccccf1831300e6678c02976f333c5db4ba5999e2e92576cccf15d92b266678ac8917f31a445f4c2398d622fa43ccc6110f1306e62e88789833316c43c485f98a2217a60bcc5710bd305662a885e9827316442f4c1198a6217a420cc4f1081303e6238840981b3114420479b984a1e6a605cc270f353016614879a9807308c3cd472798321c9a5ddcc1b0e4d2ee660b8726976f305439346f9981a1be25dacc110df12ece60986f89763303c37c46e198161b825d7cc050dc12eb660186e089ff2eec27f4bab976e13fa5d4cbb509fd2e9e5dc84fe974b2ecc27f448f9762123a5d1cbaf091d2e6e5d6848e95db2eac247446597521192575cba308c92ba65d3846495bb2e94232444f9736113a066caed01992b6e57580cc95b32ba4066404d95ba013256acadb00992b4656c804c95932b54026402595a20092562cac500492ac65648024800f2ac4003418387d2044412f8fbc8303060c00681809abb157c6ae4ea794be3a9a440c8431101397616a8e5c96d313145b44c71859631c27eec8e91fb93d262128f489d9302047644acb87e22b2a126c451049914f629e843c8af72a042bd4edf92263b7a573c2c315cd355e5408d56830f295c0c34d5f9abe059a688c73f1a21406616690189ebf3d7c80b4fc19f823ef27bcc72d1ef1354e3678d529aff1fbc6bf4e99859e3a6277fc7591dfd379e0a28de69b0b1ae46c243a19d660e826c1c54f1b05092e0a1824aa0ab1fac71143bd858a0ef268fc75d1a3d395e1698e569b871d746e14d1b8986346a829ca9d205d3efe2178fbe9f6710bc7d94fa388363e8a052c42d0149360654a8d8099e72a746795051824637826f8c1791be1300620d8c00a09f2a246b04e8988263a226b4c7671ad141366b18dd49dcf1094773504b884a37524d5ca9313552ade0878c4c84c3098455b4ee1886a36b2685c41d1a1539467288ee09dc700847714d7194fe35c26e5c73b1b9541262b68de8a08f0fa4089825e9dfb205477e50459dca28da821cacd1a9141063b6862a9ddf045c777503f83921b9281ec7d10dc940ee129800ea07305bc00750378df61f6281ac6490d4540ce18e8eb8a06325744e2502f8eea33b2816c3c906c140ae18e8364a0533fac813cd4f0ed240964028836a0471de47b650218b8e1b9280fc81f1f0d3b6e1558edb044d40761bf8b9ea0370bb41b3501983c21fa415050178b56405628b84caa0270c641ba501183b60a8255ac007156a32da807c72b0c5d2dde65a8b76a01b3a744e44ca594b23f646524f058e7e1d6441b4b51847609b259ec6311e0a08c2596c2c1200a20a411f823d1872310c6618bcb167a2d44596900b84e20a841048ff8a013207c3184e9f903e20e2652ca591d3a3a7c65289c8a00f01e41778b80a00b09b414f8e3916752e762af8a59058220a45ce8c371312243c666cccf19992d1e1608b251646330c6678b3d168e400e0d48270a00320dc3e38fff900e1b927fec70103ad3fee39586069ff30b04113822903be07740d581a91a4d37b652c8dec9fef256c5674ff5931a2722666cccd147d3fce7f7811f022624fc7f8c25f03453fbe0d281a102ba097a779cd4f0ce933060488dc10c52003c0898674989708a46ec8a3c987f20d441c872910392e7652c82c10eba1fbc3da88291872310c61b8c3f19862f2c6678c4119822cb45d88c1519562854508895912b6278c4f08ee51d3a21040f08c4518961c9c6588c7718c62e7477984b30aba0aac4e4848f06b218544554f459e8a3fb628a84ca9ebf159c2b08f5e9fd71dd441c4fe98efe20dc7bf87310c552c6e64c8b1a97cf32c45f34fe78eea3e1a7f2c171001d3f8e0498fe1866e0de27efc2310fae17e41024fdd92b20bc444e83b510be2e0c6538c529fb7261c51f4fd9870627844848a3d1dd20f527ebc5cb0c5d3f564c489c89c6b21042f88e35188d3f4e5ef8c3516cd3f464378841115631146588c629f9f0c8418e8e149e8b3d142d54fcd8ace0d227e5c56f07c92f4e63b8bd29f9339e45654fc78c5e0dd423485cb06313df67be86449cc3261c7304fc58e521e127e1c95b1dc93ef60d18fbd03493f060488dc102c2003c08881a09f7f387c7d98fbd823a05827dacfb904be068c7da81a49f7704740074fb98222057c0d04c0998121b827dbc80b0d4d3ed608e8165001d3ece0d181a1022208ba7d8c1df044d3ebe31786330dfa3eb63b686e49f57137c1bc4fa99cd23e9e0ba86a69f4b22746a64aad844e0aac11481df03ba001c5568ab1196232d45858c97133627144ae895b0385213e42e884e9f4716ac2b38e5a9de32c2c0e14ab983be07740f0800715622ae465a8c77192e2e7477882e89f4334845804b3784a20e4c59b8c3516f93e7e74285a31f3b1cec4eb4f9b880e) (ReplayFast.packedGroup 6 0x242c1ea501388d2404a893c9571a8544962ea86e4a247077c0e18224a203229c88089c8a2430d9473089c8a23f203c41a511d8d4e01546f2511b97be327288cc30b0785436e016802b0cee436c1e151178b8a07bc5908bd6857f0afc0929115a20e43e44a78d651236172433b8cff0341444e2a683f9053e0a84120823d047e04c45bd83911c5a0f3c18e8b26a22315341fc8926a1f7425c0158dd70a1314241e14a4382d23c5a15fcf2d21d243ec885879d21f2375452b8a8d1ca2441c4a789291aca246c5218a4507e617242cc910917822f0c6908d7922220394091811f219609b40b0809104760afc02f862ea2230fa433b865119fe037c0cf82bf00ca3842887ca8d1ba9443611d82b6a217131426189b1180d44263ae80a71e0543ee87c90fb220e4424054819f129e359448d85c919fe19da884d0f91baa2a3488387ed21d22a0c1698a570f3a3cb487a8bc71bf220a43ae80a7129e3c0c2e48d64a1f343e4883cd67129d44161f984c31f4a27244e58f0b12b6245463a8130922b21c448a88d7220722dc5085101810a089c1b284890642266a87ec1a50342057411750fb8f3a43a47968123023e432c337867121fa02446ea8a8d21f61f743f68d67216e1a9287dcdd5151a295c162894f1e0624a487d8828a1ff0b1487a8bc71bf23c0c41450fd858a43e46b390b71a721a943518a57151a1f7452380610eb220a476690fb98860ea487b50f99baa1ac454650f7858a3a4e1f98e92a1eb101476a50f39e1601f4878c2ef06cd135e11884d703b143be6a7880721db1da441b4b47858240145a3823d047e3fe2875cbd31c9d43a65478dd4a1cf26bc7f550e58dc61bf4871c81d106515865f78b7c815715840554e659a5a3e8c69b89e31cc93e8e5608bf10c8517a662085e9185113267d184c91cb543867f588351072201c37e8786a1bf171c40f86e5100e20c286ec633001e17f43725097809e425a86dc8cb0ca143663e48647215d435e48088fb1a6d43563d787a30dc1434e2e4867293bb2b3406a89dca1a305dc04a85f91961433e004800d025d4336004800d025e059404781a2a197047c089800ea1932b2c863cb89190d42b63b790aca18b24cc4968848a187302464e8998804b06a41778024a18318ac319866d1ab2277285fc2cd1052310c72090bd853e0a8411e823f03be349a85dc3d706ca42e65b78b8ea0fb237c178907ca16f05940af800ea16b34b45608d3713da1b82859cd8f2163207c41850af8ee620c4402880b0dca25cc4ffca1f0a0e27fa856c77b0dc942ae37a85c4a0d719e432490771b1e028c8358e6e98ef1a7c3538649014631da854c6e50f9f1f3c66750a7933a204469250a5912e222c73850a38742369a850caa3213f1dcc84ec8391dbe20da84dc1a1034a1a5484cc16502be19dc84bc02d001d425632490938cee1c0c3ec5091834206940b2815f211f370400750698cf241a4714508d834206940af822ea117201434886e50dfa19ca844ced31bca21940298372a10f1a342fa9060980b2d1460250858efa2a8c4185083900a1a4483050819b92380c6048cad173e12fc0d58464a0ff29b446d895920fb25246088c7ea0f71a3478f50798cd641b27d0c0f30352064c7d08270a0ef19e48349072a0eb06b43ab895b176a32ac4e050738cf23474324881f1a9141c60d6875712b61be459282229c430dec1bc88651c4141be00788490e5e21fc031506d99e218aa834c6910d1a230c7698de50b92171c314805110921b9443d873c9a2b2a8c68a5063a0c641a4835869f0bea353c33c8673019e00cc007506ba0d21a3c40f8d070c6141a602d9064a0c720143499062a0cf171c3395065903e18ca82ec55720b9402680485f90bea418c06a800f103e3632831cd4f20c3408433950098d4619b4804505f959a0354352882b13b9417611f8ba793ca2e9a82dc74b20b3262c4e442f7981204c469b82f7068d415e14482209f5b19e43528edf900a353a764cd4f0dca17547694e6f9b1e1a9c35285f90bea19240078d4f1c57172c7694d8f900a353c674c6e5199f171c7694cc38b9619dc769868f196b1f6437d86309967322c31a4cb18d4619b4645863082570464095800e994f3c7c3514827806e209a64cc649001e07146b782390e5e40f43728c8d8dfa3b4a63bc68f0d2631dc683862e99171de47d64c7780b217e463b8c838b9218ba63bc647109218cc31788870b8e1cb43724c6b8b8e1de43184c698cee19e42e387d898cf059404885f91c161a8a630c22f001e22946e04c5d839e1b9262dc99f1cb531660bb8ecd00c21a9a62bc51f066931563248c5098a71ddc7b64c518cf21a9435187312079313e2628ec8849b26bc126453d858a14f2623caa51b1d30d61fa8ede977b2a746744afd977a2bf2572cbbd15c92c565de8b1496c32ef45b04b7f977a2dfa590cbbd1641302661a8c08986730d46194c21986a30825ffcc3517fd2fbe61a8bee97bf30d45ef4bd5986a2f5257dcc3515f52bde61a8af6963f30d458f4c4598ee319a5fecc7717f92fb663b8bec97bb31dc5ee4b5d98ee2d72571cc7715c52dee63b8b7a96cb31dc5b24c41993239ba5d7cc99175d113e64c844e985332647154c27993232325e8cc9917a12d6e64c8b5a981f32d46074bad996a2eb2003ccb5000d309665a8cb2981b32d46454be9996a)) (q (ReplayFast.packedGroup 6 0x4616587807b1fde1d7c26282bf22fa1ff48bb82c514ca15442c98bbf17862f1c71c8ddd1af229448a5915f22d2458446b88e9230e0a7c15091850c33090411e823f03be3fe46e486191395461e3fe82c514ca154409a81510296067c1a38d2d00ca44f44868d36a30b1d7c26282c514ca154414f82a1048208fc0ef8e6b1b9206b48c1c7bb176945863fe82c514ca1544262875f0b262f045df8bc31b9a38e46bc914b22b645cc37091612303052c8bfc23d053d45f603d917b82d606828bcc07b1e5d45de3e590fd1fe606940d0860b212e3b4a8bacb21193d01ee587807b22df2a7c6ea407b961e01ec8b2ca911ba9402e802823f047a2f045df8bc31a4238e46bc900aa13720146a7908a8c2320d4337828480f72c3c03d82c50596048c3e581a50342097c2dac0db0cf101ee15f909b122605543fe8a650abe01ec39f875f0e8e1d4c2da81a50346039409181252196015c87b83f3007208c45e08bbf034e348471c8e171bba099c15083d71d2a1e642448b268b6b244c0aa87fd14ca157c03289b1114e130c1fc911121762efc18f831d1c72377414f82a11d2a1e64593407b857e426c48981550ffa29942af807b01ca048c09290cb21ee0fcc01c8bc1177e2f147868e391c2e377414f82a107aa39dc1eb8e951ce628fc3cc823d0e4a0e0c2448611164e07b458c8c25000e303c4f885b511360bf46978c1591d23052308ca6521ee2f0c6bc84c522ca457c55a89f080f7426c58782bf00f645bc8b48611034a068412f809d01b6036471286768c232994262891302aa1ff42af8593177e2f0c71c8bf51bba35e414f82a11d2a457c11f8799047a07744f08fa31ff21844344516f8f96069472c8a19013a389641383c280f7244c0aa8a650abe0fcc03d81a500ca26c445384c322222efc5e18e1716de0d9c17782f11e1501ee1f9891302aa1ff4532855f098a165c5df8bc31c72385c6ee8d79053e0a841ea8e7707ae3a54739879903ba077c1c0807b22be3fe4696808516ce0cc203dca65098a165c5df8e39053e08ec3e58e25050201ec8b1c1a716d1426e8b182cb0ebe426a8b1d163023e432c85b916ca137426c8b75159898a29942c98bc314a2272c4e4895b12b22624751890922e9426e8ac82bf14ca2c3c84d80e50246047c86590f7216e2f0c1d4916d1af22944262917722d2459653290f71782348477b9164a2ef07844c5905b0c2b185415551759a6e1b565ff86d48c2b18545dd51738f523c728acd15922dd45c63fa87fb14ca157c2c98bbf178629444e589c9131a28a476b8dc9047e0e245d2516f824a426a8acd159057e1fd43fd8b0f2136039408f90cb216e45b48b29168a2db02340d1516594ca43dc5e18a5117823484262916522d7235c4748e6b035a1eec1384e6b98123a747358d36a2d32a646ea516793963b5c4e4509ba136253a8b2d0f7178635e45e08dcd1e1a0fcc8ad915d22c21b828b1c1a50342026485b5161898a457c560806f1db5457e0d4807b045145761c080ed0765456e4ad87bb1429456658781230f9606940d0804f1bc9455e5ea8c90a2ab0b1c3da826d04e209048a9c23d1ad5452e0f085e113162ee2587c6b122962c3c865803902460494089811f01ca42dc85f8ff10eb23cbc8a8c2bf217e36b45cec55f14c60b1c3f787b5173a20a446b88e9187230dc6908ddd04e209b40d481ad047a453e560841f121e21028a5c6b11e5e452c8998b0f0246049415f8a6b21ee2f1c6fc8bbf1bba2f0478683f30aa20b1c07287ef0eb220a43d787a30d62253c47a8abb147e28f44258e9d0706453645983b2a2972c3c0918125057e432c01c80e5228e45263588f2ea28f1ed45358551058e1fbc1f990f717822efc5e38d211e1a37346ee8df904e209b44148241047e08f43ac875b0e821d3450e81310dc22c2c64483471dc606d41da8db11b5623a4772890f228b264c51f5143947a44f44f08e70a28312fc89fc1ab045144f651f8a3d083e26344f281ad1c9e12fc1144b0f961e068289dced30cf23474324894f157621942845139981a2f6a89bcee510d63e4a89ac95713b12c3e3588b0f02be42dc0b590fba1f60692898c3a9222143e6004800b03092c3e35890f91b5a43e485f815f225a0b3485b801102d6059409a82bf22622c3a85fcaa11ba92c3e2af87ef14ba1d644148c431c820a8414f8c3b14a2253480c81df165a06948468065114e131c1148b0f13952cb62af87ef14ba20a46218e410542077c0ee9019053e2e7411f8241217e372425f81ab08ca0eac59651318f3a37940d250f9a1f244c4899ca931ba944c60b583f3057e29ac2af815f0fde44b43ac8e51098a165c5e38df910521e7433c8695129d43e60b583f31ca20afc53590b70022057c09a8e9317822efc5e38f0d1c72385c6fc8e5721f244b288ac8f5129d43e62af87ef1fb21d6c80c91151052091c1c090f90f5a04c41ea88e9121e39c2896c25f03494456150875b2032077441483470f5a1e8409850f9870202f41d942bf857e43e46ea8a8d225a445408f811321960584897894f1aca246c2e486510ce544be6b388171cfd44b687c90e91e5a394488a8123023e049486580911baa2a0c3da81a301ca29f449f90b700ae3a4c3f68bc1178e34846fc82711052069c39f875d046144ae2378316a2530bbc1da490b8a9a40640988e710706) (ReplayFast.packedGroup 6 0x1c8e03d8e1e829701ec0a58c070e46059c2b681a102260494865805300a23b341f182b31492143e287839c8e4701ec6c281250d620afc03d90470296301c0328a631b0a03940918d59022608bc865803900aa0fc48cd84c7114e0b643ad8abb10961c8c61c8c43187637e46908f0d042e2534528836522be089c8a082291396416c8cf831d035a07bc58c8c0d000e2e644b78243070215545d34723857e01ec823814b180e01945318d8501ca048c6ac8113045e432c01c805507e2466c55d884b11ea131c45382d90eb63ca48ca8b3f1706334c8cf8cad1952085c4a68be506ca457c113914104520c740d68eb90fce262c3918a3f0c42155487585c4a33f131c53189c91396416c8cec989131a0fc416c8fe115963a74604838311ae32441d682ed12dd465626382d914c61d6c6bc8b6f14a246528cdc4c7114e0b64531875b1a723aec54d87b51d8220a461c8c431876348410b894d14a209b41b2915f044e272482d848b03de3ae458c8243000d36160d081611b0a05a20a5c2bf14c601ec823875b221639440a58123024a432c01c9199080a02142cc8bc3178e35e45b78a511bf246528ccc07b022608bc603519789d60de2823d047180d46568a08d129e531e8c7944fe1835a1ebc13846d99cd630241c18b6706620f420a5c07b03421ac40b4407b857e01ec0a590bf0aa21b640728123024a432c1628039012237544a78a57153e2a4c47a915521ee3aac2c98405094e3f828aac7b50fde2f045df8bc71a4237746fc8ef704e228fc41486ef0e2e2eb48aa9193983e1d8a36cc14b217e45bc03d86d922ed3c763d08f1c95e7279451d46d980f62bcc72882bf14d615443f7814b00f61b6484881a50342379c48990f900ca0244054800f07f2130405c8597177e2f0c71c8e171bba35e472b901907ae39e451f823f048221d486187511ff11b6672882bf14d615443f7807b029637544a78a9311ea069403280910152370400783f9098202e42cb8bbf178638e470b8ddd1af228f44f189e52322055472b90191cf21b628c8c649157646362e486768db337646f582288297052c8b2807b0db246148c6518f9a6e24364868e72a31b01ec36c91769e77067c5f4cd8d127d1b6615f8a650aa2052c03d8f3b0246049486582c507e643dc01c8bbf178638e470b8bf51bba46343fe815512260a8414f8a3f1ce60f5c1ea8e770e4a090411e83830db217c475a8e3517b62f844af800716420bf45f4848903d92fa626281df035a2b745cc46d98d121b643218be917f146368658091023e462e85b81a29e7701ec579807b02963cec8b482c5057e29942a884c5034a164c0328091015237045df8bc3001e0fe471c8ddd1af22dbc05c82ab129e23d484887fd02aa0a8414f8e95147e39cc0ee823f048227847fc875713720bdc1b3518981b6437279dc7cb212206940d08091014e37040c280db01ae19d414085c708fb11c40eb414b80f60afc3f78a630296375423e8a9b23120394091811f0226432c16387b5127e00e40488ff10eba20a461c8c3b1a4209c41369155035206ac11f823d0e2207844c58d2d173e2ee423d84b30aba2e6c2ef82011e75462603d814b22ed461e4f28a3c88fb01ec0a5847d230b047c865893f0122068a8bec31b0bb145e64a78a491a91453674e88bb229911f615f807b029637545558a1b08f945de0d2916b8342452e6e0893e88fb340478c414b80f6052c091811f0226432c048847d22963fc402d805718d6322c26b5161858e298c3f787b522c220a226bc4d7046d4586163855f0fde1ed4802824114c630e46218c371a4237345698e411bba09c41508a3f034e1c944c68d6f164e37b426f81b711d245461f88f0aa29711f40a590cb0072048c09280e50eba4542799ca1f0ce61c24661c473130511f603d814b2196024401c8123058e049408f80e5057e298c23e8cc31e663ab2661d0cb0122047c85b8c4b8bf232c45cecc83157511f653190f7178e37e45df8ddd1c2e38e41f982c70abe1fbc3ae81a3173a20a409a90b70f5e1e8c72b901912263a54604823f07aa32ec1c189f0829701ec579847d057e01ec0a5909102aa36b43ae82c70abe298c3f787b51052310c720894d053e08fc11e81a500ca02a42638ff8965b157c16387ef14c61d743da88291886390415081dd203230e46908b2d01fe455223ec2bf00f6052c848891302aa157c53187ef034a068403280910152029c0c284c7059a1d746ea80b901b62a6c33c879d207a20a43888c43186e39044a68ddd053e11f46254b0f998642da0a5c2bf14c61fbc03d814b161e2bca756c91302aa157c3f783f321ee2efc71c8e171bba395c15083d507ae39dc74a8a3f0f321c940238383091227c40f68b2119792c3e728875d034a068404880a9030a444406d8bc70cf237e47564af3814e069230cc24f0be22f7459a414ba12201ee587916f161e459403d8b0f057e052c0728123023e0494865893f22da45e48b487fd14ca0b142a884c50b262f0c3af914b14a22f0469091611dee45aa0a5c2bf14ca154403d8b0f22ee0b148be87fd1fde13143af918522d2164c5e08bbf17862f1c6908e391af229448a5915f02960a7c15086192305052e09a81510296067c1a38c2900ca2bcc114810b035a3bdc0985183853e0a84120823d047e07740ef8ac11ff2372437082092305))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1d7406687ef0abe482c6bc822904f22bfc61b81931052039415f42799c2e377478581b1083d03368f8875d1576172442588f514c60fd406682790cee3b4c34686910d2a1e7481e862b10521cbc62182bd15a62c2429f920884f347c43ae8abb109623d453180e51dde3e645ce817515fe361c0288ddd187a09e4414853f0f5a107a066d1f10eba131c55d85c9109623d453183f50fba1f843f38ad9232219dc76986370d1a1a543ce903d0c5e18ac39782bd056e14fc11d920b16de033401c8001063e003c785835f00562e345c988671b9a2c1c4ab819307562852066c4c7241635e4113822916de0fd48dc8c9901d20e040668b931e15482e1fa8b8f1606482678580f503252b661fa80e51dde3e6401c85f9173a05d45808b03050a01448dc8637056e0e0411d8ad8a3e32aec2e491ff1dde464433b8acd23e1167e55d85c910962aac47a8a6307ea04d40a1813f0272167c3ae897d0cee3b4c3468691207a18ac388872f057a14fc90092032372481a900c139027e050c1fa818b240125f63ae84c7026a2aec2e4884b11ea298c0728eef0bf22e743158051240209e429f8f5d2406481c5b791b90e221b6c3c2841f12fa33444338f0d05d646da903ca6319a630ec20f92058f5a20a2901ca630dba1e8410ac41f042a20a213cc2b3057a09e434890d2a4031d7426381351096298c3ee87e10fce0af429f91b917062e3c62f8b2916562dc465591b705d60bbc4338ac112ae27144e5898906a621041c183d0a36f46dc1af4c5fa3722e3c66984c70452089c9008ac1068e2f843708b1d0bda256c0f7831d131a0f444e28383195221044488c5ea403131c0d88c991d722dc44c68ca9139228e44488ee4a373131c6bc8b6f14a208a41138c9915820d1c3708b1d12b640ce0f7898d1389326617781b120660d7a2cfcabb0b9247fc77791910cee46e4566859f193147fe04a8b9ca3fb471c4a78abb0b9247bc31a862f0df647ee2fa86e4a3f3025c5ce51f7902634ca8facfe10e4634a28f9cabb0b92464433b80a323e31a3431751ef8b92434c769907ba0f647b632480a2815f33dc19b80ae866b140419a51eb8a96165a8f4c37d07a9479e4f1917310a6283a8f2c91d15763b4c33c88650c920f0c28c839ea3c715145cf51e18c920ee28efc353075947765d78a1d18da2c2c77183ad076a0e0c477513f963207b2716cb27181240747164f49897644fa40cc2bb056607d440c4ee783e614721d0c499093a0e844ea436b87020eb219cc99f1ec10cd61ca850707863d24186830b06d60cdc19c8c2f1092003c19a80db119902be18484671dce11cc1e1837b073202bc424802d10cd0cd61ef83351bd20c241cb809f06f5476e58f81eca3b315dc2be845695df08f413643c187820dea086caef0219475e4f28a0ea3ab2a3c69c51af95820d1c3708b1d035a46ba8e9c5990b2a12e425685431c9d47464c389c8a39f0df41d651cd847235bc3978204a39725748e550d59b62435288bc489222d30466968d37234630428e5c4bd139547261c18e70a38f1b2c03d51c59492253a8e1c1f3172d47060fa8813057946e655d91b902ea1a540b78677237f175c00751b9a372174c2eb91bb05760af412991bd83e2003a8ddc8130dc946e633b8ed30d2240f40fa82bca36f0f1c1d651b592ba38564f289e11c2930466968acf1a6e257422f88e9182146ce78683b4a3632114421893ca35f08a425981ef044546b615e91ab8a160ada8d4c8d71ce1469e0038b62a34b3e944e58d3717aa42aa7fbca0f12ba3fda8d1c8e922b54686325800ea33f253c1bd919b861a2aea8cccb1d1392272c4c6898b12ba3b5c72781ed04920a728caccb713e1453632486a482972e145e2407b80f6052c86d40c98f6a1fac535854f1dd62f045df8bc71a422fd46ee8df90e463f841368e95147e20a44f187170e7e04c431983470bbe05340648688a293054c1a3510b8c92248c2fb86a2a1d728f48a68a3e9bf737ec2cc50db980e02446e090cb02c206826c2c94f173b17e45ce42bf8f3a3b4a0a5c07b02960afc54f8c0d9ac2353c3b38be5901220da15fc14b057e45925d3c7cb1da50afe03d90470ebe2f946038065057e29948858ba702ce068409190cb23320b5c01c88a7080a16645e18d7916de294411383651392416c244898903de0ccc5b28b1c97cb01ec6038125016e06840b090db02d12e9e15f854f00f6442c53290470ebe052c1f98be505ae048c5d3859097cb0fcc15f854f00f6442c53290470ebe052c60380650b2e2da45e08bc31e1a35e45b78a51044e2e9c07281230226432c8a081ad045e00e445389c906ce272c82d898d13120bc40f78acb1632303460788d712dd2e9e5e18a51177e385c1f982bf0a9e01ec8858a65034245a470f813502c205a47d2801112263c2a0a5c14b22911c8e07f90028297052c092807b1b09052e0a590bf029601ec82382bf14d639442a783f30e461304358859702d237545e08bbf17862f1c5498dcd1c2e35e46fc89ab024606824d5c0850eb608a411387b51e52457c0d581ad10521f9c6048131192236ac51689e5173e078c73c831d068e030c1e8472387e60afc2a78e5114d6052c03d90470eb626ac7758bc1177e2f1c6908e171bf21c8c072812321963f843da8f29007220a4138826d0fce06a40988347129e0e0406088f507a9) (ReplayFast.packedGroup 6 0x9b456d8b40861f3a744e1427b9e5e01ec35c8b51238e09ec6ea8a931dc2153c03d83ff14d60b9c4a7830f157647fc2e488ef0c921a4434a862b0c5e1cfc6458065014613144938bc3178e35e46fc82271052076c3f7922b025a1f548f2522b856e0af4285825896a32d44913c6b900f547e625389c89f571554761c9e517513ac605a8faa996b191c6eb8673025a04ac2fc86a31ab232d25a8ceb104f6471c03d894f157616f42e48b51217e0ffc2a78ec30cee1a348364ec381ca04ac75585f923f22f147618d8703252d468e3827b129e2aec2e4807b0b7a3ac46ea8a5d061e2aac8ff86490d1a18bc315806501461cfc1fd8b511052310c584922703252d468e3827b129e47fc3248abb0b921a3431780a3159a131c315873f00ca1a543488dd5155601ec2de8eb1061e1fbc5a8922781ca3b4c37d87d90a492d461fd819316022c0c6908d79044e076c2928b51056d47fe55d85c921a619dc09585f9173a47fc3158d590df63f149134eb180f604e409f8143026a471c13d8dd514ba0c3c4a788f5157616f442585c9240e489c324868d0c5e18ac8368065159a028c39f8aab098e3ac46968347245620a46218c37129a37741148525227a06ac2aa855b173d48ae3f087e724553ac60328143026a00440078051056e08ec29280f3035209a47588228a4571cfc7658ac1179a1b842e0895b0a4a2b0437081ad235e48a64a68bb2a44f19dc14285f9025548962af8a3ea44739c491181eb1c9d488e7388ee51c9e48864c68a3a9dd33c2c774841ea423385c908521f86ce0d941788ea8a43b2b4c1d68351079d486e5a78cd6a427298c57f8d871bba30f441487430e9e3b949098a3a848f39c469b8131048e34b290ccdb51616070290bca0f1456270290aca37242726d45074d1f8e9e1d0c68f86e105da0dac560520d94c62bfc9068ddd13c628f2908cddd07aa28f41be89df1199167e3f387e10fde1ed45318b0115fe34846e68e1704e209b48fe859f121e28b47388a0f12b604c2907c2ef05da349a8fec95911d22852730c3d71cc228fa27ac3f501f21ed41d983b504e228541c1846110b61bdc27a51df826a050c8dd86a684f709ec03d83f5238e37544a78a5715422a4c173854f0b2a1ae4819cbc71bf22f146c38bbf1bba385c5e08dcd1e1a348447a8abb0b92483c81991f123be47f40728f9aa0670fd45df8e1707aa0e041eb8bc71bf22f146c38ddd178237347868d2101f21ed40c98f53007a1cfc8aa90331051483e55d85c911ea377c8fe92099dde17e483651fd957617248348677207a1a346f751dfa3e647e47774c998b2a2f0c5b78d79177e385c5e08dcd0982089c1148c9915820d1c3708b1d0dee07bc50a831d07a20e941af4ddf827204fc0a183f501f21ed4138826d206628fc51e882913ca278c37787171bbe0942819c7b504da09c43f087e723ea1e0c31a80b510422ccc12889e506fe3e0451c8a0f07a20eb446b88750dee0bda410cbaf036e30a213dc07b238e37544a7827b15361ae42a782e711ea298c1fa8abb0b9223bc317862b00ca1cfc41087d523e247bc76984c5124e03947778bbf17862f145e380391bba35e45b78a511b0e37e411382290326050c09c9033147e28f4414898d13161bcc3c58eb8a067298c3f087e719322b041a386e1163a1bdc819482195761724477862f00ca0b9c53183f501f2208475f8eea91df17d4346828321a5208653182e71dd62efc6ee8bc11e1a03e455d884b0a9e23d409a814322c220847398a3f147a263456588b3188231b44775161957647cc8f7907b23ee0a0a410c139027e298c1738eeb178629445df8e1717823c3469080f90a9e0fd426187e70fc2298c410882304e247d48ee86f7037206dc4e589c5068e26347278b2d86fe477c1e8427b80f61ae413d42bf87ae09fe5c88b4c84f7471c4a78dd500f62aec13d82bf23e609fc8f742bfa3e216f403f82be84f7471c4a78dd51556167455d85c9203a09ec905855f0fde01ec904884b0b7a23d41fa80f90f6a14ec22a8b2d200a47fc120920d03263d4c032873f0eda08148fe806922c148365318b0115fe361c7868ddd187a43ac3a78828a417172490382bb02ea05bc34d8695001e18bc0138676a41304d40a19207057509ee282853b04ee09ec76952078b921a5c8dd86910c561bec869501d88e611bc43345bd85c60b748f8459f9cf239dc3da8a630fc21f9c6e48a0f14623c2c00181b51b2d08563da8a630a7e3d7422c85bd0b3e1b6c3a182148b7b1ed453186dd13c6480c20f8cd119b234846e6821704e2283c56789bd137e43c22cfc7b514c6167c3a7841f19a2336410b901c8b3f1ed45318829240e30e45b7901c869f14fc7ae8459069e2cfc5c18cc504da09c456c82ef036e0eb45d7837f166609421a7cb6f14a240745c68cd10b3e2b041a38bf10dc218fc4ad834f138a26245148841141e0e0c46b8c23198d0d3e2588e4f13ca0dfc50783d119960d3c5c483ac8b3f2dbc177859f036e09c45a08b85236e0eb4258837f07060f1c6d8884111220d8a2cfc2ef16de2ebc50e8b33179a16f4558859f170e2e145a18cc704da094422689e51bda28e450788d71dad40766908f0d1b9a09b4138859f15b30d1c64a8b3512b6475c128459f85de06dc8db83ad181212c480e42bf9576172442588f514c60fd42cf91f1098e)) (q (ReplayFast.packedGroup 6 0x140c1e88537063633da92ec12b0cde05d43018284a4b709ec4158a91151a153c03d83ff05b62a647558bc316de2efc70b8a9f0632130c04188a706ce0bac92d83c306fa140c1ea839f026a037415b525b84f620ac18c80e5025605d471050418bea172482052458ba6491292cc2cf05b60b8491dc7751f190c6618c8dd4a21f40a416a82c90f960cee7348834863309ec18c833b00f62a4416782db05c21ad413d87cb24a90cee13d910f067637526a6c1c90501078e56081e31b61226e44d8d4ca3f300d4118433b863201ec35a833a9f8f20bc7e3433b8676253a844c79d0f96353c417882b04e21a7c0d3873904613fee09a814317e339a43524ba787ae1b6618d837486770c6403d833b00ee01ac04080652476295c13d8a9912563bac5e18a51177e385c2a78abb109623d454f8bf108161b645d383d507ae187c30e838107060c6c560884106f226248fc4ba78286495236cc5390f950cee91d8a5704f62a644958eeb17822aec42588f5153e0c6403d86d9111e0cec07280f901d203d45d387cb0bae19e431b8649001e00e456088411c7f0e0c46b89e1117d0cee91d8a5704f62a7c54c88f51576212c495854f1dd62efc6ee86d90632223c71f8bc51b0e2f0c6bc8bc11e1a2fc403d840b0326186c09a8143027e04e47348e211ff620cc19d85d30dca1cbc15b82bd04aa160c2288534867739a4419854f1da63bbc3ba8b69044e076c15b82bd04aa160c23d849106760dcc17583ad06fe0e0c4208ac1035e36c27fdc27b063248ec52b892b1dd601ec2058bc51b0e064c09a81431cd2388455d892317e249642e98e471cd23fec34686e50e5e492a7fdc679050a433c7fd4e3f897212b44dd8e15147138865e08d21153e42242538ce324a51b6691d8a5704f624ac7758bc51b0e2f0c5288bbf1c2e2f04690854f1576212c47a8a9f17e201ec20583191c421b6407280f901d203d45d387cb10ca175c33c8649001e00e4560818b07aa0f5c1c1831b10820dd44c480930ebe272236ccbf12476295c13d8a9912563bac5e08d2117862f146c38e2114a235e45df8e171b9a153c55d884b11ea2a7c03d840b0632064c09a8143027e39a484488330e7e27244e58989131a262c4ad86d91d4e1e243ba8ded044e235c71f81eea3a3474439e524b856e0af4285924aa4b301ec3398ed30c92433c682800f0622495e1ba837b09260d2a844cbc31af22f04690879d0f96353c136823b056e076c0fa875f044d3886495891d157648ec13d807b0816129c671925701ca03e45d387cb2112388292bc1930286494c92ac7751c8d494e3ce87cb1a9e20bc13881f5034e3a125f8c27b22d22fc46ea51e18cea1a7c2ea8f8497e30c6403d86b5063209ec54f88a700f648ec20584c31daa2f0c5b78bbf1c2e2fc45e04faba3c21a925f8c07b08160c64041836705e20bbc1b28dcd14be3cbc4a7854f063e0c7447a8f0b02720f1c560921f241e2fc446b89e1117e3eac3c6863ea4a30cc45618bf0a49f235c926c9e11421492e15b86a104b149265488581107220246a751b78f3a37b218cc27b00f648ec18c82cf05b60b843e5877f0da2171c0e48635012a2b347778c4c9f8f1e743e58d4f04e2069c11881db1d3207d2770c06503251e364f1878d142130566148da1089d1b467c5883286331b4403d923b081609ec4a78dd514ae2a7c5468c15063230bc49285c9174e3b842cc8bc51b0e3f1c0328fe3903e18d27e3cfc703253b862538ce31fc63b827e3ca57026a051440f8635016a028c26285991782348491f8ed301aa19ca18cc8f50816153c775814723622efc5e28e1717ea37746c383d707aa0c6c1c091b7032601947e3846906ea21f418c80091b1a491e3b28608a36f0c6c8d8814711ea039407c80f5174e1f2c33c8637118624f4434887d1f8e18a482a8a3f0d12263402591a7a34e0cc260ad23b04f6375454c8a8d153e253c47a86d100f6102c76a8bc1178a34846c38c15185e29242e48ba7236e491a5d3c0e501f22e9a923cf99026a051491f92459da6490e33980d50ca149060ed82b6a47f1e743e58d4f105e20ac136862b04761ce415b4c1588163b545e28d8717862dbc5df8e170986153c0a38c3507ae0f5473c831f0702483c91f806519ea01d41ac86351e1616b44ac8c14a47f064c1b380f5113a3c2a368d23b04f601ec36882cf05b60b8473487cb20c71dfc4195009a0c640247374bf9903e18aa368cdd504f6253c55d85c90da247bc6a7882f1ef51b4603d827b129e2fe455d85c91e5e1b448dbc06519ea18d25fcc0e501f21f2c83b46d184f6375454f923b0986295c5468eeb178a361c5e18b6f17823c3403d840b032604fc09c86d117f2001c17791b6a47b0f1c1af523b84f6459291cc2c305921f2c72fc77f1071135e0328cf500fe20e43e58d4f0f86342439a873109ae172c31843f58abe1ff40a383f51f322bfc5818e391c2e37745b78e87186a0f5c73c83d5147e1c940238381241e0d9c25e84c71cbd48de68488091a9e3a7a12dc2810a0a096a78dc1791e3537c60ed82e701f21ed47cc8829052e37c291ac1791e2d48ce09a81431e2d09ee13d894ea4632ebc618427b80f609ec35c8d66a45f12641a4522d9bd201641f252278016003405651e58b963f960bb8fe484f7489c13d51c781aa2b32770c0b50c6a18bc3b6860896a3) (ReplayFast.packedGroup 6 0xffc0a282cf124e2efc70b83d506fa1ad41e185cb0a560c5a057c07b02e61b4c13d8a8d02fe2a4454c8a9f14ae0c6458d8335129e30bc47883df123e0cdc18680af1c010f7e0b9807b04f62a4416786d3028a2a343fe855114ae2a6454f8335098a164c5df8e39053e08f474c81dd1bba243418c8b1b02fe23d461788f1147a212c48f89e11082003c0088ac0866b01ec18c8a5704f62a4454f8a8d153205cc3698b1b02fe253c47883df066a136c29b48f180f60c6452b827b15222a7c5468a9902e61b4c58d8c2f109623d43fe82cf0aa2104426189271d4e2f045df895b0f7637346ee8a0f142a24344f08c4911e12c6e0a287fd059e15441ff89131d562efc71c8e171bba3a6414f83d507ae3a5451f8047091208fc120823d13c2262c1c88b79163630a45d781ed00e61eec7d052658e16096a369c6d31e5d1b666da83231d951b4e03d827b152205cc16783ff02862a342a88a991d560c6454f817f0da61b644a7525d92123aa236ccbc316de2efc70b83ff11ea2aec1ea837d07860bac18684c301064972369c17f24ca1b4a0bfc07b02fe1ad436c446b8f8620bc118823708d6076236cc6d91e5d49b6402926b813a1b928bccd4f1056180c35346d982fe09ec548831901ca01ec0b982cf151a154452b83ff028616545df8bc51c2e361c0c9806501061ad436c513ba276015c118513b8d46361602f82308db3253c47a8abb07ae0c3436c417f80f605cc6c2814504f62a343fe817f15222a6418c812d01ca0b3c2a88a9f14ae253c47a8c2f109617248bc873f0efe13142c98ea30f76402a6c2cf2f02ff09ec5488a99063204b409580e500f605cc1678a8d0aa2295c1ff81430b2a2f045df8bc51a4238e470b8bf51bba361c77b819300ca361448987fd03023a641eb83d5053e3a540ed831b047e08f44f080630722177c5be868917de190a0b9c17f02e601ec89d8ed31e321ad479740af929e02bc1ef84eb08aa14da89dc07b22761ad40bf8f2e9e33172478c5179863204ac08c917900aa18aa89dc17f063204640b9827b227620cc40486e5013a45e289dc27b103d05fe0b9827b00f60c640bf812d1da644ec35a82a78b8e207c368417f80f605cc0bf82a70d6a44ee18c913aa4bb229c1b342a7863205cc13d817f0cf23b4c5488a9900f60ffc54f82a7098a0b8452b8a8d0a9e165c5df8e170b92172c369814712260f5c1ea831b06fa0f0c2378537062e1154282850109d60de404b80a301b6081a0bfc0e524ba05fa933c71f02621ea43c9826ca4c317e492d8fa8a4bb09ec548807b07fe2a7c15384c505c2295c546854f0b2e2f146c383191cd220b440481470dca064c04e8081104f171c31a417f863204ac01c811901ca09ec548807b07fe2a7c15384c505c2295c546854f0b2e2f146c38bc314a235e45df8e17178234840b988330e7e05fc0a3891307ae064c1ea831b00ca33d4039846906f213ac23d8491092a0ae411d826703560f845b18331131221bc4e443e1800e0e1c5cc417f82ea48ac39f81db044e020440f417384f62a6454883190f96353c415817f02e60f84153827b153e209c3af807b01020c643e58d4f105605fc0b98a91098a0b8452b81db03fa089c6bc8bc30b321044057894f09d60f7a413c31904f61f2c6a7882b02fe05cc413882f15322a4492e9261072e0e641ca865104b219dc6a49097056d49760bf827b105e353c39c894f245a30ba0b9c12b03f605ca413c17f04f620ac6a787cb15322a4418c8179125649747d686a70c921ce493082b70ae70e5412c417f84f62a4454c87cb105620bc3e18d4f0f3a2a7c15384c500f60b845468a5706320ffc2a7859517822efc5e18bc51a42373470b8d791b0e15cc933814712260f5c1ea831b06fa0f0c930846f03b607ec0fe853709d613cc2828501040e05fc00580b901b619dc41385c9062e0de40328fa1044206ac934839116f230a4194844ea4d3278445a8a10a4cf253c18c827b15222a643e5807b054e0b846a7882f10560ffc52b8a8d0a9e16545e08d21178a361c2b98a9f098a49940408bc31af21d7c11381db24c20df45df8e1711ea0f5409a82b70a06037412c526584f620bc6a785f5129e496e55d922d8b9218aa2b9c79d01ca04ac338925d04da07ec0a3823b056e064c027805b010218c2153c27b15322a4418c925b0ae648b409687750da220cc04e81c904620a9c140522d84f6496c18c8a91153215cc92a807b245a3b4c35a9262a45b09ec92d831915222a642b99255023204ac0f89265105a1b4404e8231039e1c2c70e86730ca20e64524922ca4cb0c6409581f124b605ca2b9c7cb1a9e20ac0fa817307c349841cb839504b20adc1f082b882e704640958173057a0adc2b98258a4b709ec18c925b0f9604b4769925524c628641e188271b32027437e81c90fad498e3bf85c70da1496e13d8a91151a153c03d83ff15320b6c7558bbf17ea496c92a814712261ad413d83190efe1b44419809d0b8e1f7463586730bbe497e31b8688a4b7253c13d8d4f03ea20ac5488a8d0a9e01ec1ff82db15323aac5df8e171c722f04690831911ea496c0a383d506fa498435a925ea4c30f0c23785370a0a140415c525f81ca04645668fc6a4b723d413d8d4f03ea20ac5488a8d0a9e01ec1ff82db15323aac5df8e170632247455d904124b60c3492e83c306fa))) (q (q (ReplayFast.packedGroup 6 0x11043f292332112488c7778a5701264874734882d100a0b3c74986e5177e072471c90110461422652b854f1fb2039486782db1d562f045df8bc3178a348471c8a511b0e064c0329009010201ac03b861f0c3a42243ba82db0a9e295c8f68e690542092c0ed823d046e0d1c2539198a4671f9427a8a9115322a342a78a9f00f6252c52b80e507de04d40a1813f02723fec73486370cde19b432386a724aa312417084c5189e1d7c2ca8bc1177e2f0c78686d31bba294444d914f1dde1814301883310921b9437386ff083e219c1e582eb0759453e0d681a9229d483620f890f1a6d1f9627a8a9115322a342a7807b1296295c07283ef0fba1f9490690cf243a488e1708595178a361c0c980650102402290ec7cb24271dd4419520d8fba153c0728eef05b63aac5e08bc51a42361c0c98065201202048f6908981ca033c0bd800f006642248fac66f24a942268448672a3db1a943ba8f198cde20ca3f2c7dd09ea2a4454c8a8d0a9e2a7c03d894b14ae03941f78135028604fc09c8ffb0d4e18dc337866d0c8e312492a82e1098a0204627875f0b2a2f045e18d211e1a37343698d7914a2089c0ed871f0fca3bbc41982b7057a1814301878704aa212437386ff0b06212c433847b1cd60bac0f789e30f120eb458c8a0f06fe25745cc47e5835a06a41a3926689eb01ec52b80e507de13d478c843f032e10f40cd812321960b7c3f28a831526153c3f589131dd6130c5e08bbf17862f1c6908f0d1c2e37745b78df9147a28fc486898d13162b2c4598d851cee3f4c3d787a31812418665d89f09fa70b7c7758bc71bf22f0469087eb04e220a40d3873f0eba3ab479c4d858fd6244c51e8a3f131a2b2c459898b007205347e987af0f4643ac17b889d1a3f0eb41e383608fcb00e416f8a570f6a1f7c552854f0fd6244c7558bc1178e34846fc82711052069c39f86b10c6603246c247df8f6a0b7c26190f517822efc5e18bc71a423c3470b8d791bf209c40d38fd30fbe20a439f875d1b0a3b1a3efc26d047609c401c87dd0fda1f7c3f282b70576000c1c081db03e214fc68f83cf075a0d441134fd384e2069c0aa814d0fca20a439f875d1e7307c411847e584da08ec01c87dd0fca1f7c15b91f503e13c6635c84f49e2f2274401c2f110bd13d603d8a5701ca0fbc19a84f515062a4c2a788030eb21b2c0cb843d0246044c86584c3114e0b7c2cc8bc1177e2f0c5e38d211e1a37745288df9139627247948d2f1316467477087dd0fde07c49154ee19e5220a43d78e9d121243aa401c4f5066a01ec4a588f1088238fc63b88031ab218cc31787290dfa1b9271fc5f518920a0c8304803994e47b435144f5866a295c072807b07de200c552854f09ea1b2c0cb843d0336048c86587b505be3aac01c8bc117862f1c8a38d211af237e4138826d034e08ec6ef81db03e21d6c700c4c11bf9377e15b87dd105231d639f875b046113d619a8803154a01ec4a58a5701ca0fbc47882e71dd62f146c384f50326019463a91fb1e7131d63bb85c71ea513d603d894b11e2200c27a8c5323bd13d603d894b11e204e409f8143026a200c552833514ae0b9c7758bc71bf22efc6ee8e17178237347868d210882153c07283ef0bf2312477786a50f6a09c48dd87770b8e18d46ef80b5121e0f2c39181ab09ea0eb476588e916ae0c12401c33500f6295c07283ef155638043ac86cb032e10f409190cb0986229c3da82df0b322f045df8bc3178e34847868dcd1c2e29446fc826d1b7247f44e489cb105208ec3c9871d12b61f740988baf1e4231d47388c3100be2454190880307d60a441eb4e2580be0af2700c335155601ec4a58a5701ca0fbc478844105ce38fc7008c77102e204474986e5178a171c6c38ee10c5d380619a8aab00f6252c47884411c7e38941738a5701ca0fbc2fc8c491dde1ed4700854d21ee2f045df8bc5178e348471c8d871bf209c415081931052069c0ed806504121cfc1184e019dde205c78b8f671c0138fe03d894b11e2050c9198817189231da712c33500f6252c47884410fba31dc2fc8eef18921a940678e019ab204bc2e58d8d206e19ca1b5c08b15c22c340038ee306d536e61c188d7076531262fc8eef0bea17dc03d894b11e219bc33686470c922124372812f1a0a36340188a198dfe219a478c1970336432c2fc8ca68da7242471f427b92b61be20bfc7ef0abe20a46218e41054230dc6ee8ad3187237347ec91fd04f605fc785837f12ba256c48792228b3f243c55e435d85e20ed219ac5a700f50c661c08d2c84f72e2490e41738f6a2c042cf8dcd23fa05ca0bfc27b105230e46218c3b1b9a2b4c5288a0f1e16289c0bf427b84f63c2c4878909146628b469b8a0f1a5a33141c08a51079e27041ab89c484f72e345c78dcd14a2283c514817f93820d744e2417396023734906890f242501ee03d8dd4815f203c877883480f709ec03d817f0da602bc3e58ed302e61ad478c417384f62a34369891300f62a441ff831902fe02bc3e586790c6e3b4c0b981450ffa0b3c2a88a9f14ae253c6dc91b1127a21a419a88f1098a165c5df8e391c2e2fd474c83d70d12077c0ee81e106621ad448fcfd30be123c603d831914ae09ec5488a9f02e62a342a8817f0da602bc3e58ed30cf2244c4a791b1066a36e449e887d21ca0f7c50c8e2487bf1dfc05a8632866b) (ReplayFast.packedGroup 6 0x10a42ff82cf05b60b843e5876c8bff01ec04984291ac60c5454c8425153e2a3413b842b01ca0fbc76a8bc51b0e14e43e58eef0bfe05146538f9b19ea13d487145ff80f6024c2148d6304ee0c5454c85391dde1f2c40f86d10dc6171c7b685ff1efd32c601380ac8edb1dfc9318635238e19ca27ac0950eda17f4319431580f6024c21586b904ef01ec049842b1ac61094214894b01ca0fbc18a8a9f153213d404185790f9609dc65382cf05c24952653cebf21e909de04980e5062a01ec4a58425085613d42bc8eef02ee00e454f88a7010610a46b18a9909862a3452b83ef04ee3ea435382cf0aa204dc3ee880521ea1b945df8bc30dce37745b7836706ca0bbc17880071d462d8c6398873122e22dc910833284ef024c072831500f6252c212842b09ea15e47778039153e229c04184291ac62a642618a8d14ae0fbc301805504ee0b3c2a8813721ea2f0c5b78a5106ce14cc17782ed068e2c440e18b690dca48743ba81c90d1644ea13bc0e501260c5403d894b084a10ac27a85791dde017c0bb8e6904ee0ada624cb6f076d15e603d8425153e229c21580830852358c54c84c3151a252c52b83ef05b639d45e08bc3178a34846bc8b6f17c629446c3836706ca3e6417782f1008604d429989dd183239a43538e210bbe15e260ccef7026e34a24eec74720b115e603d8425114e10ac0418429098649543af905b044e445c310453392b61d4c4e544f5a0123564013905f015a17e48bc881f21810c5603d80930856358c212894b09ea2a0c54986cb1c7e27743ea81291dde045c86081770d4e1a8c394866d0c8e1b94317881b0dfe014c18a88671092221c29984550af20e741f6431588de0c524eec07b0126358c27a842b0d9638fc4a590cf13ba1a8c0b88d591fae04ba4eec07b0126358c27a842b0d9638fc337866d0c92341431744f580f6024c21586cb09ea2a9403d8093085610a41738d6314ae0fbc4ee817702e205e46ac8eef025e1fbc1de87b51b1a2f1c523c73f1e49277627a807b1296277477785f914831a8c336906c93bb13d4552807b012610ac6b184251296433c5208027015a2b344ee87830c92034c068910b0d461a942fa87d90e0a206c52389d90456137470e82b2948f19f42bc84a107d9290670586a30bea33c4343d0210c6913d603d80930852358c21582e7084a252c07283ef21ea2f146c386cb0d0e3e6c0c990d100ca3bbc27a8171025e322c6c644f581ca295c03d8093085210942158d630d96252c17390f5178a361c3438f9b21a23bbc3da83ef032601945558cb1189217d491a86a50fba13d2343c6871dde04d403d80931ac610a421582e7084a43d45e38df9178635e45e08f0d09862aac4a58a5701ca0fbc86885f9225e1d7403f86a70d4604dc3ee8a470cda20a431787ad0f42014c76d83ed05de473a343c07b012610ac365807b0126358c21590cf026a10a4173842521ea2f0c5b784c31556252c1f7868700ca009c09780ad0c92034c88589dd0d4a19c43ec8705148e29041f68f55063621241af87e585d6219a343c13500f6252c653807b0126358c214842b05ce109487a8bc11a4203943da826d1556252c52b8c490bea48d414884f5a04243fa049c093077e01ea049c07b1296295c07283ef09ea2a4454f8a8d1532153c3f289130126065c21e819b0246047c86584c3007216445e08bbf17863c3470b8db90d0e39e41eb83d51cee0c841c0920f1f9223a47858e711c9e25740da8adc8d0f039452b854f098616445e08f0d1b722f0c5b78bbf0072244c0a68687114e347c17782f11a5a3aa469b85e3183140463ee87f110661cfc4e5895b20191a1e0a6815501ca295c2a784c30b222f047868db9177e37746908bc30072244c80882d720c61a1c4868e95147e263456588e9140e453c1384687829a055452889130fba1fc43fb868710661cfc7d291b900f234b47548d37112230664c48c18a0c70394338923ea02307c43bf846b1f8f498c31a40939226295c07283ef028e110447887cb1dde045c01c8fc720c6024c35a9010a0c7051c489854f05c216545df8bc51c2e37746c383d707aa243451f81930702263403991a6a023153c3bf86351a9219b49319211059e2efc7494fc7807223c43e581471226295c3f887f720aa1cfc7e3877486330c645cf4fc78a9e0b842628595177e2f0c5e28e1714a2361c1eb83d503260e040398d2d068e2d9c098895b138a26244c6833091e3051c489854f14ae0b6c2ca8bc1177e2f146908f0d1b9a38e470b8ddd1b0e36e461a83d707aa064c01e83810d6a23c44868e95147e278c4c6898b06622d8c5d691a3181d23c603282db0ffa1fc43fb88f100e60d1c59a813104a21eec13648f18fba3f1c83147e589ea2a4454c8a8d0a9e2a7c03d894b14ae03941f787e5032e10f40cd81230226432c47884c3007245e4453859117822efc5e18d211e1a38e45288db9202246643ba91ed2112391c40282c51dee0a8437281db0dce08dc118900d039e1d1c274847b164d466603d843d114e153c16b875f22b142260728a570a9e130c2c88bc11e1a36e45e18a51177e377469088a70eea47b47238805058a3bdc0a486e50dce40343a3813118120d1c90685b71fb9403644d900ca0231f7435391ed00be0b5c3af917124551f9627a8a9115322a342a78a9f00f6252c52b80e507de)) (q (ReplayFast.packedGroup 6 0x2efc6ee8e171c722f04690854f14d603240498d9d11ea1f7c8658113033610f40cb80e507de23bc3f58e9515b228fc4ef8a1f08e6097427985050a02377c3d787a31e6605547568e7907ae406419090c29e671e8c3d782df069e2efc6ee854f14d61fac51f8e95178635e470b8bc11e1a00e415981db03e2017c6e286330e7e08940d58ee11322264c86a4ee183563b844ca844f159632dc45989f09dc335ac861814d1cf1377e136827110521e6439f86ef0e2e352460488af20c12e7639f875b03e20adc15e82370a160a92064c09301922e746c2cd9d19eb1ac46b34b9d819205cc09187b500f610fc53b87df086e0b7c8658113033610f40cb842b012603941f78d9d11ea2e746b2891b109617246a4862f0e7e1e0c02f84c10b322f045df8bc71a42385c6fc826d0e4620a411d868307d63c2a064c17302461ed403d843f14ee1f7c8658039086e0b7c0cd843d032e10ac07283ef0a9e0d3c5e08bbf17862f1c6908dcd1c2e35e46fc826d04e208ec0d380c9228e377c0f889ab898226aa064c07b02e610dc21f812305be1ed4072842b069e2f046908271034e153c53b87df219600e40cd80931b3a23d45ce915501921e0c79c4ad98f3a0a0c811862c8fbf1f7c03d81732196044c0cd80931b3a2b646b386b11b3a35946b385c90c5e17f41418cf495b31f7c03d83ef02e610fc09182df086e29f421e84c30b322f1c6fc8bc314a22efc6ee8bc11e1a34848658197085603942a78ad90eb2229c4ee89c913963ca4697919d1dc21f743f781f1056e08ec133826d0de6477256cc07b02e610ac21f854f0fbe024c6ce88f507de048c16f843714fa10f42618599178e37e45e18b6f177e37745fa8bc11e1a348486580390336065c07288ef0fd63a548d88fd3121a28fc4ef878b0f3a1ebc6c28eb524be3cca3efcad900f605cc21f8a7d2196048c0cd843d032e10ac21b809301ca0fbc3ef8d0495b301ec0b9843707de10fc09182df14fa10f42618599178237343da91fd01ca10ac7868db9178e37e45e18a5115b205cc03d819b219610fc53e8123087a065c2158437012603941f787df173a367256cc759114e277479485331cd505ce35c8172949f24a46ce417382e624ac56c4277941e270c4c48ee484e709cc6b741738d9605cc049807b04ee04b47778441012e367435c8b9c84ef1ae413b434f94d63baa13bc09302e60b9c5828a6b0a9e0d3c5278d5b1dd62efc71c8bc11a4203946ce8abb23de1e743918271035609dc0a187ef1e070a840ee90bc84ef05cc1738b0514d6153c1a78a4f0126367413b88ef1ab2458213bc17301260b9c5828a6b0a9e0d3c5278d5b1dd62f0469080e51b3a2aec8f7879d04e2212c47a8fe1178e37e45e28d8700f60fbc819875d04ee13147538f2900ca028c3f38193017204fc6b54a4f8126039403d83ef0882130403f812b0b2e17e45e28d87032604d45278d9d15762e74903805124952c166b38ad9812636721a7c17301260d3c6ad82e7016a23bc3da80e514d63bac5e08d2104e209b45e38df9178a361c5df8e171b9a3c342a7807b07de367447a8abb206617247818f2910521fbc3f38b0503260f5c1ea8015007a0e041b581b915b12c1609f813910422ccc128844b06fe2b6401083ac869f05cc2a7809300f60fbc220811902562b34582834f149e1fbc02b88ef14d60b9c0728f4f1d562f045e28bc71a42361c6fc8e6720471cfc4144f778be2446c4cc4e3f9b3a359449085c90c5e18d4395860882e71ae43658e3f02e601ec21d84351eee433c2944f77812632c4477cd9d15761724477862e9eab12c48154f538a22096271fc6b902e61b2c0498d9d1b672aec477904120461b920b9c6cb02e534166b38d9c99eb3674339891b0ca1312e067817a8edb1dbc372417382e60b4417182dd1dde2c1404a81f10126367427a903d189615c46b2891b0eda172402d8cff1eed312e27a903d012a4084317867310fa230c49e4b0582ea0d3a0b9c6b902e508562e4906c82e708540a181730126367447a807b087603941f78d67157629743f7855f0b92312c03f92090f6a401411f8b049897138c3c18a171ea6261c6668afe842b1ae410a497986420d7a10ac1730126367403d843b086a248c6b38abb0b9248242e490cf042a32c46788634842b172427187832082369c50b862b0c6a25dc4bc867d210e009c56681d901a236ca0b9c6b9042a050c537807b087610d404980e507de05cc3ae807f098e3e6c57f8b031af229441148fa51b3a25f647a8d670fde157c13c417382e6024c8f88d9c82ff08c43eb820482e71ed403d8435042a050c537843b012603941f78d9d1ace2aec2af85c902e63e647a9806900ea1cfc0bf42158d7208523b6c2b304e6322c11845ffa48a1b9210ac07b087608547778175069e01fc8978039086a024c1f78d9d019a04e44be434f812a312a10ac6b900f610d4867843b042a32c413b431594a2272213bc0931b3a2aec2e486350c5e1cac3c286fb210d085610a807b087610d404980e507de36746b38abb0b92481c6458f530c5618d40b9869b159a14fc06882ba82e729bc58081731e1a36e210ac139027e01ec21a843b012603941f78d9d11ea359c55d884b0b92322c31a8065159a034490582150fc2208c3da8a6f042a1f9c1a7409380f6024c21582770d6a0c5403d80930856) (ReplayFast.packedGroup 6 0x17244248c77067e194a831c19d20bf36340b05059866a2aac50d50458eba029c7635043828e410432385f7109141060a391de9d872c0458186d314a2459a2aac55506fe3b0a819c9e513c62e8278bc95911d23c5a0bdc5f50d4e1a7c06d817b0cd6013c317502b9366283a813c555230d408e4dc9044a0170d9c1b2831f241d3fa65b8921f12120e0c4f088d718453f4e04987d90b8e1de47b6868b0ced3dfe64590429e9f08fc2a9829e9de336e477b8e128fbf3a7c68488071a9d0efe52f89130a9e130c13c85911e0a20d441b8bc1177e2f0c3ce8d4f1a423c346e68ddd14a247f438887691b7214cc73582d70fe23292097c989131a0cca064cab91d963bc411040938126367409780c901260efc3e48d60877f1f7c47a812f0192024c072807b07de303479987fd077e10fc21b842b087a048c8658a5f0aa20ef40aa82c500723f645e08bbf1e1a38e470b8ddd05420a7c73b8e7907ae28fc11e920f06421c941da89991e7323a47388c9a9e67413c6a788071c031d9c41b43bf8fbe1ad41df4d1f8f9242ba3efc093019204bc3ef4b058ee620c23efd09d173a1d9c34e8d4f10690efe09780c90efa024c68488391a9e19c43988dee825f0324049812f0fbe1f246ce8d671aca246c92283bf012603247f588351072201c3c347df825e0324049807b077e380421f8123160a276c3ef8d9c986b02147fc49db85ae0b1405747df9aca212c47a807b087a229c21f84c3086e432c0cd81970856032404980e507de30d45e08bbf17863c3470b8d7916de36e468f87df13b643ca3efc8a7015e203c6e18085106a20dc3ef8f3c9a3f05540a68d1f015e0bbc042921e9c030efc09786b5160930d65388e930b32131405743bf81260efc6ce49219a5a32ec69b89f312b228321dfc12f160a03240498d65124217246848807103e3dfa097c0c9012601ec1f7812f0f9236741df843f0856065c21e8a650a9e130c41a8839173a3afc2c887dd0e7e229c5df8bc31bba294474a89cb1493277c4ab8a1e877f01ec70083bf0d6a024c064812f1c0230d46ce87c900f63ccc5248c2f0b92490a799d25914ca0fbc77581470f920394774cbc51b0e064c0328d469d7f1f2474f4e919d7e165a61ac093019204bc6ce88f501ca01ec1f78435087610a470086b5028e2ef491b84d7098e48e43fe855f03262bfc5818e391c2e2fd46bc8b6f1d0e0a7c1ea8c351cf20f5c15581dd018e0e0c190920f06ce22746208e3517d61a243cb86429c03024c064812f1b3a2fe63e48ced211620d2097c093025e36722ffcb6f14a244821abc065194d04be52c80c90126039403d83ef11ea04bc21f84370856065c21e81230a9e130c5ce859117822f0c7868a511b7209e46848f05114e14cc44d900d0fe23a9a13cca590a9e130c2c88bc11e1a36e45df8ddd1a421f7451f8e73131a2b2c4748ea7194a1b9c1628f8a825f17fc35a85ff025e23d452c80c9012601ec684827906ae358c0968b1b1f1602743e18d4686af032404990cf0f963a7a13cc0c9012634243ee8a5901ca01ec1f78435087610a491b84d706ae051c91c855f07ea1f2c7cc889d10722bfc581873f0efe35e42638279045117fe09785ff125601ec064809301ca0fbc84e8b9d0e7e04d40ba869d0abe20d43ce87cb1a9e433c1618769086210d426388a71daa45c480545ff957603242fc85c917f104be09786b50bfd249617684bd06cd0d5e0648093246e1ff41ab45ff825e3bbc09588f50192024c072807b1a121f741ab92590bfe10944928c2f0b923fa46588635248e18ba2ffca5907de051c2a784411dd63f645e08bbf178a34846e68e171bba361c1eb8a3d147e39cc652819313c626344c588e9007a0cc48ad8e9086af2964064809301ca01ec1f7843b085248dc26b81470586157c1fa8f991fb2224444e8b0115fe21046908f0d1c72385c6ee8ef71d0e30d473c83d507ae3f24785841f147e1c946e48db1074a0d5c0db8aea825f3bbc095807b11ea2964064809301ca0fbc4958abb109617fc09792590a9e3bac5e08bbf17862f146908f0d1bba35e46c38db9194a1f745a390271069329652c841f147a28fc73987bb13ca26344208271037236c25a3c54f01021d7c5b484c522be089c0c981ad24ce23be09f8139068d04be064807b157617fc425892b1dde04ac47a8a59012603941f7910f205210ec040875f098e229c76088ef168e39a45ce8835026a033c3ce86711f3604bc7d08b01160600c47748dcd14a2219c4ab9216968f131c0a1855f194a1ea45a34b9da13a426c30848ef9dde443c81484c7010229644538ec1109604ac07287dd106a18443ce8d4f0ce204d406787111f3604bc5808b0300623734528886712ae09da308d09d106a18443efc72b1a9d17fe777812b0b923f8c6ac8027025e19248698d4f02e7201469940c981921f7c0b990cb00f6066c21e81970856024c6ce88ef1ace359448d892112e217fc4ce8db71b521cac397806309260d122ffc2830bfd23be064809302e636743ef807b086e10fc09190cb033610f40cb842b11de1ac416f834f178e37e45df8ddd0a9e29ac47a8abb12e22e7451e8a3f13be261c50f8da90f3a408a5cec2df069e2f0c6bc87dd0fde2e7456c82b7057a142c2c18ddf88a2097256cc1db1c0207c2477c07b02e610ac21f812305be10dc1a78bc71bf2)))) (q (q (q (ReplayFast.packedGroup 6 0x5820a6c07b0126295c19a8aa115260ba435c843d086e252c0a682d305ca0db6053878320c505363ce83ef0d72244c3f5854f1dd62f045df8bc71a423c3471c8e1717ea37746fc8e95147e409c41489df13c6278439f8717029a40f42fe836d0c6e19ac31586350bbe1cc439c8dc103321a24007815501be0ada1b6c6770b9617241b6800e8bfb17f4048863286db244c3f5854f06da08ec12981551cad05363ce87d90dce314c2e381310bbe19dc31a8637014e1a24391814d22910db638b80b906da0df446680e3109204d40ad886907ae39e415090c31332011c3a891db19390db61e883d500860c74190920f13323ce41d742e9866a2a842a78a9300f6252c52b809307de0db47148437087a314476986791a3a16b431b86490c0a1b8c38890431da242bc1698e9317822efc5e18bc70da638e46ee8d7916de37e440d88290f5a1e840988c09193a200c2608085044e077c1748a05140e40cc3a082ed1ce2224c1b3480384be1dbc401481b8e7e1d6c12f8803833a04d485b82a1006a4252302c07b07de024c52b833515422a4c1b68e29086e10f462886790c6e19243068ed30b5a34742a7894b0dca1b9c37e85d50ba61c2c85b800f1092430478988690c0a1a9c40d905118ce0a0402982e50eb6130411d85050a6a221c7758459130e2f045df8bc3178e1b4c2aa8ddd1af237e451d82271052281450387411ce23b940f28e4e8e83227c401460d8a9e0b7c3da8eab13562f045df8bc5178e097c71c8e171bf237843f7879b10521d043a6861b0c1a18743709059000200140a7831f1b4201347f484b51c593146714833515262a8403d894b0126424c37187d918aa314416982e504be4142628c07b0126295c4a5833515420db4714843715261e7484986e30fb231542a78eeb177e2f1c71c8df918a23b4485788290e7e1d6c12f819d026a42dc15081c5212b076c1184c5180f638a421b8a57066a2a845498eeb178e37e4049894b06da1e7484986e30fb23144323866b18aa1c4421e83ef0c021cc430187390e561a3c424800f21823b74414875b04be07141184edd8022212c7758bc31af22efc70b8bc11b9a153c3f087ef20a20adc15e825f005608ec12a875b0982089c43385550b0608a44ab847b141e28b4785804118eb07bc75c8b1903662e62628c54f1dba19dc6288135033205a485b82d31d2600d45df8bc71c7237e4150882903b631d262ac15f18a9424e3ce833515422a4c03d8e29086e10f41b6854f14ae024c1f7903d05be3aac5e08bc71bf2425437286e70df61c0c38386770c6e26ac12f8de10fde20a43a0879b0dc2416401c817ea0b3451c0768f6f81fe2b023cdc9e304821e6a4d5c2df0a9e3aac5e38df9178635e45df8e17178237344d54e298d960db2633c1f105023a1428282a4869f0ea41a7436d866a2a4c03d894b0126194c1b68c6718d2003c2e58dc11c1619da634c15f0c9226866348c508ca738a47698d1d1bca01542e385c91092014c37289a1110d0db619a8a93154201ec4a5809306da32d481e86530882028c7059092996b1dac2fa862b0c6619ac84b86a28ca740f47b7852b8bee17e400785cb196a212418987d90e0a219a1b6c00b001a192433b87030b923aec3b585f50fb218cc68386a30e660364295836d06de194c4ec88cd130a114c4fd452b888202b429589d9206b134c6cc452b8a56261275dc6490cee0cfe38186e4866b01ec4a58a5701260fbc19a8aab067e109421586cb09860b9c35c90a90bea17fc75d8ec71bf63b4c68e85cb0b922124007834102ee194c3534dfb8f3a37ea763c75d159a3b1a75dc7ef02f23aea2ffc17120690cfe19f86b10bfd26a64d4825f033a44940b049a9a07e2ada2ffc33f0eb20cd42a78aab00f6252c52b809307de26a421b843d20b23b4c33c8d1d0c92426c3719043215e0b4c03d809307de252c19a8aab067e1d644d48437087a130c45390591da6347433c864914ae153c84d9043124e2f0c52889c9130e435400480350bae00b442485ff110e02141a1849f092635ba86ac07b129626a404983ef066a2aac19f8759086e10f426188a720b23b4c68e86790c92295c2a7909b20863b444938bc71bf220a45e18a5113961bc44e4898917c62dbc38886e30b5a176c00790b7109600e486083670c420bb42f990d1a27225ba860c065033942be8dd81690d4d426e45384c30eb21b942ea85d3001e42dc42486050d4e206c84585ff17861642845c0651bc1416652b879d0faa0a0c16f8eeb178e37e441487dd1dba3b443f786490d1e1ce491549a98d960cfa19ec33d1352221a821c6010c0646fc424433f866a153c555807b1296295c04983ef0f9e416433c8637067e1fac48986b9086e10f4372871120860b4c8888155177e38e470b8bf51bba0a7c15083d507ae39dc3448e95121a1e6402388bb0be227c46128bdaa0871f3c33c8ed30b96172419f86e502c2410c0ce8091014e003c55b852f8a5e075a821c1611f4e244c3f5854f05be249c5df8ddd147e261c6ef83bb0ca2003c423809103f60d1403143bb801a192c1a183ba9bbf11546ef4fa78bf617f48d08848867f3b4c2e485cb0cf21f3c2a78d1d215219242fa800f09ea0b943ae84c50b2e2efc5e18bc51c7235e46c3833f211201fc82182290326006c72b91bb1f4d42262fa90b701221a9c3948632867f) (ReplayFast.packedGroup 6 0xb4c066814d0126067412f8d1304a61ccc40c8a1709223b76280858286db024c1b64ec7819a1ac4763885f019a244c3f5807b1b6e10fc535854f086e3bac5df8ddd147e261c74a89e3178e37e45e18d7917ea385c21e814d01260fbc6ce8d010cf23b4c461893d0c6e171c2e588691dba1cfc50b8da91e1f11b44c24edd94d6244c3f588290f6a1eb476e86891cf21c848614edd826a05540ce80650122029c00784c104523b460d38ab69d8f217c06689130fd601ec6db843f14d6153c21b8eeb177e377451f8987178e37e40a6879d10521cfc50b8da908da1c144c291b11b39217e06686b110bd398612f80990c96176c43089fe9987229c2618591178629447d285331d4d217e03d8db7087a10dc21f80cd029a024c1f7885f19860b4c17282df014e1f54714c19d1da6172c0b04cc390be1f3c2a78a6b0fd6249c5df8ddd1d2a277c7148d011986287a714ca6b0fd6153c4938bbf1bba3a5470b8bc11a42217c26189130f3a1f541418dfb0e7e1d740538ead03ea0674118813502c2069c73b83d707aa0044135831f11760e0461487992329217e261854f14d6244c3f5859117822efc5e18bc71c2e37745b78a511bf23a54813890d147e278c4f0898d1dae217c44e8e291d4e21041728db1014e0bb456e819d03762f4e09a8f0a90bf28fc4c589cb0e9e04c420f8bd311d20bc442f8367003216fa714c4c314d622744dc92051d4536de35c80cc98eb176c33b474d8e6e285a306c1c504760a021e3cde10c92097a066c07b029a03344d183c7087e10dc2a7843d14ba024c1f78da51da619e431b864918ea18346ce88f515761a5442588610ba61b943888db70e9a129c3d687a10b2230245e08bc30da62dbc69b8893064243041b24c75819a024c33c8637029a268c1e38da500f610fc21b854f087a29741f784c3114e1d642c88bc117861b4c52891670a663e9473049a381263b4c68e89ff10c2339a409c47313fd0f1e066814d01263b4c6ce8abb0d961722066c14d00f6033421f8437087a29ac2a783c713461f5414182df1dd62efc6ee8a6b1b3a23d455d89711b6e31d42c6876f102636a43f78fda98eb119c12e4813902605a415281f5235647024d5c2f106cd268e0a68d9d078e05340668da500f610fc21b843d0f3a024c1f788f512462aec4d586e30fb21d363a682d305ca05a44098d1320a11d36388884b0a9e29ac7758bc1177e2f0c5e38ddd1af22dbc6fc89a30fde20a451e8a3f0e7e1d3430d861d130e285c77284a71f25268e3888a6b02d2422c40990511a261d6c30584c10452089c41481db0fc20af415b823b04aa15542c1847b134612444ea88611dba02cc01c8c749a2707d412f8a2984a60ada4d5ca6b207a26ac71443c7829a03346d2807b087e10dc2a78a6b087a024c1f784c30b222f045df8bc3178e385c6bc8b6f14a237e43ac88a71392263476387d505060b7c6fd87dd0fde28a4519816921160d9c1b282f105de0bb418f8f0b1a260f1c6f081f504be0adc05c823b1752402a763c07b087a10fc261843714d60fbc2c88bc314a205346d288a70eb227244c689dd178237343ce91fd0a6637b446b900d1cc31f847538db391ea36726d2cd9d01262aec8c885c90cee1a343178c5f8122423a066c14d019a317a16ec51b0549033606682830faa1e74365814d1b3a17d40a685bd14c60b74049807b07de2aec6d991911d8e172426386770c561a4434a872f1b4a153c2cb922b178e1fbc7924da59d8e05342de8a6305ba01ec21a80f924961fbc0a188291b4a3e6a066c14d019a317e3658c5e8a170af415b850b0b0538a637281070df61c14269867d1b5134ae2908f5c98bf024c6ce8abb0b9219dc3469078819b1b2c3ce814d019a3674173854f14ba01ec1f7814d0b7a249c5e38df9178629445b78bbf1bba2f046e684410986024c47a8abb232247fc42585c90d1a3b1c317882900ca1f9c4be889118be28a48154c5f938a3f0c51c49a183de3ae458c81b1000d25f64e583670fcb255c3f245bd812647cc6ce40cd829a03346ce433597de34da066c07b087610d452e879d01260fbc55d85bd2322212c2e486770d1a3b1c317862b00ca2b3437d84c70fb21b94388872f066a20a46218c37129a08a4066814312f90336049919100f62aec2e486770d1a18bc56680651d8e1a54348884b0b7a23d421d843514ba0fbc06682bd027e04e429f920318bd0cd6049919100f62aec2e486770d1a18bc56680650b7a23d421d84350fde4804066414d812601ec4a5833515260534212842b0d721b2c4d045d5a0861b942ea85d31e1e003a4d0c65305d219ac32386491c1633c43158cb5159a17dc2fc86e5015a2124382802b10cd0ba633b91e51341053617486b102990eee2808534829b024c0a68ed3066a2a8417486b90b960eec16982e518cf058440dc0a703390eee03d8093029a3b4c2e585c714ae0cd45508a9305d21ae46808679086e10f448987eb0a9e252c7758bc1177e2f1c6908e171bba37e474a8a3f13c6206c3d683bb19e231421ddc9870c961b9442487111f4e21a41dd847b2185206e2e585c70fd60fbc414873f18a2036c07080df1036345c053847d05013146007809121b9206e48987eb147e1c5c39f80b901b6192c07080df1a2e212405386251cc21d443918d2a829b0ba4358814c90070674302c231038a)) (q (ReplayFast.packedGroup 6 0x2a94358834287771194656434380f610fc066809306860b4c17283ba868701ec21f843d098609244538759086e29dc21580cd07de3b545e08bc31e1a35e45b78a51139614cc7d289c912ba0d0c0428229044e0d941b3848d0e4a0c7c19082ef1336325c5868c0f000e070c0768db8868701ec21f8a77049210f426188a707de10dc76a8bc314a214cc3ac842b019a024c1dd834318aa097c0ce8135216e00440e2825b00f60fbc06682490eb2229c53b84c31daa2f0c5288533068615345df8e17178237343ce903d1bf61c443f1910487770f1c5214343898629dc76a8bc314a227245e38df90f6a20a438e8fa5177e385c5e08dcd1e1a34842a687e3181204c463c8915068644141eb80ff06423bc21a1c149029e0a441a380ff04d90d06365824885d309240668cf485cf256c67d4249819a092449482e715063672173c07b04920334494842b01261ae417486470c920b9c76985c70b9617242ea86e5001e21241a089a5110d0b9e066807b049210a41f7842b05ce358c21289291b3a2a9476a8bc71bf229dc35c809305d2191c3248f7f00fe1d745e28d8709862f0c6bc82271be229445b7866b1bf640f43ee85f51e363c84315829707b21cb47cd888701ea03a44248aad112225f2124c0cd04922a0c03d857d087a10dc1a183bb01260fbc6ce88f51aca246c4258d010b921e743ea82830cee0b7c328881919fe037c0538dc508fa0fac2c78bc1177e348470b87231e16055440a82b688fb1ce4397862a88db029c3c1863484930eec53b807b0afa10f421b8343019a024c1f7860508da367455284c3049219e476985c70b9611f416981550a9a1fb48888bbf17862f1c71c8e1714a237e43b7875d10523e943d687a11216244419083d68edf029c0ce80db1916314223ec16118ce0674048800f08fa2ada124c3bb00f615f421e80cd08da367455284c30c0a10dc53b834301260fbc3ce903d0e221dbc16981550a9a1fb48888dfb17822efc39f9109208a1d743a78dcd1c72385c5fa85fd0cd6172c2e485df0bf61ce431291fd053e0a840078849046e08c40ce88af038e036427488cd08f6277c507895d1c5a09243cb8e4f0d122444738476f8c0a40f41dd807b0afa10f4066846d1b3a2a942618a770686024c1f787d105ca1d7476a8bc31af2200c2e58161033a0194048903b0edd200e2be83430776024c33b88030c96317c40cd00f0c69200e0668aa50eba01ec21e84c301260fbc67f8651033a037c032876e8fa3029c64581f5100511b630283bb00f615f421b8a77087a0d0c066809307de252c6b2891b1a02172481e867719fe194400680df1c7e019405384c105ca16645e18d790ede1cfc884899d142e36a4236858d0a691dbe1728dfb044e1f743f692408c0b0eec03d857d0a7210da2bec6b906870eec0668d670686367454180cd1ace024c634857d1da6171c2e586e52112003a2bec07b087a03346d28aa5098629dc1f7857d0fba205c40882d3207a37ec3ae8fd28afb033403d857d207a17d46ff8f210cd60664317457d812603346b38c6900f615f479085f90fb2003c37d8dc11b1915f60cc8b0e868703346b38d9d150603346b38093068619e47698d1d0c92171c2e585c90baa1b9400788491022269444380591e410d0e06680930686204437285c70df614ae33b868b0c550d0e0668d67012618141a180a318ee17d42fc903d001e40dc6c64343812603346b386051b3a2a941dd807b088214ac81e87d102f617d46ff8f210cd6191c0ba862f0c56003c015872d0ede2124443834308aa15f44fe8a548edf219c80e89808a5703346b3852b0d3e19ac3ec86fb0c5518163248ebb02f63d9a1ddc3bb00f61ae421f43bb819a2a3c682436d8b9230bc6ce414d92563672066c07b019a10ac35c80cd125605346ce40cd829a024c03d8db7087e217c1dd80cd05a60b9416f8d130c0a0db2066c0cd0d622062302ced30cf226a4371876f03ea3984302819c90330eec0498db71d5a19e431b8ed310be01ec21f854f14d610f406689130fd605341f78d9d0b96230c49e886910fa20647708dc50b2e2efc71c8e1717ea37740a98e95147e277c50f8cdf0a3a11ec789815520323ddc3444f13956e1942770c0a71e8120660a6885f0776367406680931b6e3ab433c88c3127a21ec434807b087e153c535843d086e244c3f583ef1dd62f045df8bc3178e3c3470b8ddd1af237e40a98e95147e277c50f897504ba13cc40c8dc50b1a285c39f88291e521ebc7708225091a1c948614ee19226099477048198776217c03d8db7087e29ac21b881901993ab61dd885f00f636dc21f854f14d610f421b80cd12261fac0a6809307de1e743ea82831dd61ac45e08bbf17862f1c6788d211c72385c6ee8df91d2a28fc41489871b52285c4ab8975094e3ab439184e708f6124424a81531e26055414f8f4f054242f411e920f041a2b72789c5fd0e22418c6e08199001e0acc05c823b1d8e09aa0a9c153063e0f5a763c1ab1ad60d1c4f78e4e9d5b033403d8db7087e29ac21b86b107761f5442f88199d5a0db21ddc85f1b6e01ec21b843f019a024c76382d305ca0b7c68983bb13523b4a1ddc1f50ede18140ce825f156e094c0e383bb1031344e03d8db7087e0b7c17282d310be40f40fa876f1a2618160cc86049a2701ec6db843f05ca217c16f903d0ede) (ReplayFast.packedGroup 6 0x185c0a286cb084a10c40c0854d1d2603e45e08bbf178a1ad46908e171b0e207c13681930476019468b837d0f4336cc1ea46cb815e185c0a280cd1a9e1c441ec87cb05b61f24538879d00f60fbc76a8bc1177e2f146908dcd1bba361c3658d6301f247f47cd8ca71dee09b4138806900ea08f412487a11a5a28542a887fd11ae463a365c6170d6a03346a7807b07b21f243e580af0c2e1e5c40386ca8f4337346908ef704da09c411f823d049234b450a8a0f1976389a30bc0af06ae03346a7871107b21f2c16d87c914e21e7403d83ef07b61e84212843102863a4c07c8bc117862f146908f0d1b9a29446c38ef704da09c46dc8193047e08f4040807700d6187c30b861d0492304469689c1141e32ec4c489f28f430d5c1ed80af019a353c38883d90f960b6c3e48a7100f60fbc2618ed517822f0c6908b6f14a21e846b180f9114e020c1b38533194e0bbc09e8c1887b703341ed8d4e8f430f6403d83ef019a1f2c3e482db1daa2f146c38bc314a22dbc6bc8bbf1c72130c6a780af06ae1c4453881430a9a0f6c453808306ca3d542998193063e039c0798d2d068e327458e813104820a7c14c87f503da1d7c880479b901243b2057c0af0d6a03346a788090d970d5c68445bd828e0b6c76a8bc51b0e064c0738bc316de2efc70b8bc11b9a130c538854f12260d040a983d707aa37b4696832124d2181444e8d36815f0d5c6828357015e16f406687cb00f610c42128d4f10120f6416d87c914e21e741f78eeb178237348fe8db301f229c416d8eeb17823c346dc8bc51b0e2f0c6bc8bbf1bba34842a78ca5168e43b2057c0cd07b21f2c3e4807b015e14e46b140af87b201ec1f780cd0f961f2416d8ed5178629445b78d790986353c1ab871114e20f6c453808306ca3d5418f86cb015e1d7c113910122ea07ba365c07b07de0f6406687cb0f920b6c76a8bc316de353c1ab83db0106130c453836705d60d941908a7114a214cc7aa8bc11b9a1c443ce854f1bda215c13b8ee512ae03346a7880907b62f0c5f18bbf1bba367447a8abb1472219c2eb89b50b5a19ac31085df050a0fae0ba903887b7033440f85f524b636721abc3d9019a1f2c16d87c90f3a01ec1f78a8d105e0f6c1de8bc1177e2f146908e391b0e0fac3658e99028a076c3cb8d6301f20d5c733479794e2110458d43eb80f60fbc06687cb0f922a341ec83db077a2f146c38bc314a22f047868d21105620bc4a582db14e2353c3ce879702f6050c1f5843101f209c477b8db9032618740d380650102187c11c84a722cd0fae1de8bc51b0e2f0c5b78bbf1c2e2f046e6855105b629c426183ea8f2f0334417807b1296353c3e580930af217d473790090bfe1dbe84b862a87d71c443ce817b0286229c04183651eaa37b4302890924d20f521edc3eb0d961ad41ed46cb819a2a343e587c907b201ec1f786b9884a10c407c88f087b70fac066882b105e2a3403d83d90f960b6c3e48d4f0f3a0fbc76a8bc11a421ae46b180f904da08ec1ed81fb03ea1ce423e86330b9602b21edc2b907b60ada35cc7cb0f920b6c76a8bc51b0e2f0c5b78bbf1c2e2f046e684c31a9e1c44538879d0a9e244c0a3834107aa0f5c6f692690d9601fc7d081930c0a039c35c46cb9a9e1f2c0fa846b00ca2b340c98605017203cc35cc89d1d5111ae41787cb1b1a11aa302c19306ce039c07988571d510fae066882b105e2a341ec87cb05b61f245388d4f00f60fbc1f585790a9e18142ca843117822f1407c8d211b0e1ae40408193026a388235cc7cb0f3a09c40d3882f1a9e07d4929836f046115e6066807b1ac603e42bc460580f60fbc0668d4f105e20ac1f588a701060f6426187cb0f920b6c76a8bc316de0d9c1758a7114a214cc1b28bc51b0e35e45df8ddd1782373454687110f3a11042a78f55063e0c846f6885704ee3b944ab895d0c0a313c3af81a9044e0c1c0f78b1f16bd18160668d4f105e20ac1f58083151a01ec4a587cb012607d4302866b1f5a3d9c0ba909723f2003a302c31b012601ec1f786771bae219c3248849245618044438135130e064c51c80e701e649721f5c07b1296033493085f51a0e18aa1ecc3d907d6181435a80cd01262a44358d0df1da518160668a910afb202c41a43eb87b20334548809307d615f47698839106a43946d7457d87b203345488093249220d46468f8a87d70f6403d84290876033454884350126443c81489a307d6229c3af833b0cf23b4c31b857d1f0e20d437e8f848afb050c52c84c701f23e6c5808ec309af1ea41fac7f50f350fae0668a91012642ca1ecc0cd15220f641f586b50fbd0fae06683d9152234121ecc07b07de10d4066842907d610ec54886b5028e244c3e48a591a9e1c443e580f90f3a48dc26b92390ffa157c1ec83f51f323f6444e889115fe34dc71c8e17163e0a8473c815303d90fae06687c914b2353c388807b086a1f2c07c879d085210ec54883ef221e40a4402807f098e0f6491b92491e0a229c397872b1d82492c09a8fa11f362c045818d211e1a2dbc528826d1b72487c121900c87b301fc52c80f90abe050c7d08f9b16022bfc6908f0d1b9a385c13891fd035a3c2c4878ef0878f06740e290b68687348413542e986ca0d9c19082f11a6d092637b84631929033612480cd05d22a0c6c243418a8e0c741eb42e98492033417483411b3a))) (q (q (ReplayFast.packedGroup 6 0x55415b406b80d61ad404140e9963e07ba057ca651dd5020e03d83ef07b201ac06680e924b2020c2128431049602bc27a8e5f028e06fa2bccdb91f020ecc1c08920828f13142a6814714ca244c3fe8597177e38e470b8ddd1d320a7c73b83d707aa3a5448681dd03be0e043cc8331049e2abc5b3424b81d202bc049824b00f6020c21880f907b201ac2128147019a03a492c80af07de29947748eea89eb3e3441a836d8ee23e2a0dfd0df037d020e04180e906da06fe057814181263b4a041c0cd07b203a492c806b015e024c03d83ef08823b4c33c85c70b9218dc1d58a650a9e020c49382a702822efc3fe81bf1bba277c74a43ab8126092e06686b0810717242e3844114ca020c0df88c713fe204c4c141bf943e14b44c140e981d21ad403540e9819a024c057807b0cf218dc7698a8d14ae01ac1ec83ef01d2109421881470a9e244c15382cf1d261ff45df8e391c2e2fd46ee8e9907ae1a244868a3f008e12241988721123d04ee02b800e81d304ec0668093015e01ec76985c90b9619e431b8a99151a252c52b806b07b20fbc26181411ac60a9c16781450aa21ff487a8bc1177e2f0c5e28dcd1c7237746bc8b6f1b0e3a6414f890d037e01fc1558f9b03ba077c07a80e9003634b41a3822916ce1d5c199813106be0eac3c641bf8ffa0514167855121ea2efc71c829f04762f0c5b78bc11b9a130c3bf8833050220740e38fa709ea14d4319800f09e6140403280b90c9635f4653831b01ea0d7c17683ab182a1e340df414187de051c2a78913054e0b3c88887fd177e38e470b8bf51bba092c0a983d50d1228fc74a9027121a031c39089e30c3104ee0668a99151a01ac1ec807b07de1ae40668a9907b20b6c04980af00f63b4c2e485cb0b8e16b433c8a8d14ae01ac1f780831ac603e47ee813b24c61dfc0a28ca700ca18cc7d386e4827703e416d8ed5178a361c5e18b6f177e3774261807f1f3604ec0a086850d060cf43ab874b1d4e152c2a2920f06ce2244811433d9daa2f0c6bc84c31e9208a40d681a91d4e34b42a591e281070fbc16d8ed5178a361c5e18a511af22efc6ee8e170986051c2a789130f2e0d040a9926300fe064c07380f3068e01dc3ab874b02621ea42de4077963a3e94113913d0e3e07ba035c06b07b202bc0418077067a29c403d8431019a496421283ef0af20cec7498bc51b0e2f0c6bc8bbf1c2e38e45e08dcd0a9a050c04986791da619243da8d051b3a1314040875f04520aac11388f5032607740ef83d501ea03a400d83a7068e0a7c6f68c2d0fea1bcc3e0406b87b202bc0418077067a29c403d8431019a496421283ef0af20cec7498bc51b0e2f0c5288bbf1c722f047868d210a9a050c07c81931b720204035880b0eea20c219ec9a31a0901de05780830af201ec218842507b2033404983ef14ae2a3454c86791da6153c31b8649067a0b3c0a18eeb17822efc5e18bc51a421b4c71c8d7914a2361c03587b519c60204627875f044e226c0c981dd01ea03a400d8d2d053e34dc3fa888f22cd01ae16780f91dee064c30e808100ee01ac30f9167097212b44aa829f04da099c14c871f0f76325219ec0cd012602bc03d86791a3a3b4c32485d50c6e0f640418425151a153c54c894b14ae15e421883ef1cd249547d486a719c60b840408c4f0ebe003c09a8597034e004476485d717822f0c5e288490da635e45288d8710d20cf4113889b0326210407c80e90036155414081e304aa116422b4579819a024c83543578ebe229c2618a7121ea2f0c6bc8b6f17c62944155822704520d9c310853303ba008422f81c30be62f7458840838c2e24ac6ce83d906ae0b3c30b892b00f6358c26180af019a024c1f78a57151a2a6433c8ed31a3a154487a86490b5a2f0c3658d7916de2f8c5288579114e020c1b3853313ba0bbc17687b516d21d7c0e182271392188458581dd13122f2c2f947b58eea20cc40292650dc91e862ea8ed28c2f0f6426180af019a024c03d83ef0882185c167854d0f6a1f4485988a70b1e024c06690b30106050c03d83ef177e2f0c5e28e1716de361c1b2836703260c7c00e810d017e1e823e8c7b507b2185c2a68143059e033404980af00f6110433c86491a3a3b4c26183ef14ae252c5468a9922221b2c5df8bc3178a229c0418e391c2e2dbc5288d8706ca3d541b3853313ba064c18f801d021a02fc05e83d5053e0a6448487f5201a1d7c59347b5819a024c0578ed30f6a42cc3e889a321c11f46057807b07b2024c06687b52166020c453861702860b3c33c863709860fbc538859917822f0c5e28b6f14a2361c1b28193063e039c07983471a0a1eb629989dd0f591ed630b814307b20b3c0668093015e01ec33c86490c6e347476984c307de295c4a58a8d153244445e08bc3178a2dbc5288d870d96229c04189dd06ca14cc0c9831f01ce03cc1a387ad89ae04c2365c5d51b1e207c7378d49009e341a30bc0cd012602bc03d83d90cf23b4c68e86490baa130c1f78e6924aa0b8403f88351066295c4a58a8d0e7e207c7d4854f114e003c49385d7030306045e14357819a02bc04983d90cf2495403f82e11cd23b4c68e86490baa20d40668e69098601ec1f78a5712962a3454c8fa91cea341c0078bc3114e1d7c2eb818196de29448908848815f0f64066809300f60fbc3ce87c90f9629c416d8357015e) (ReplayFast.packedGroup 6 0x2e2a0a6c06b0d5e053230cc7570385185e0ef81dd1d19178e3f087e7181116de76c8372891f05bc514447d924e165c21880b5094e467a1edcf5520150f6618e848e819b17e404b863281271bec3c2407b89620c744c68b9a80ef1734315406b819a01ac54f8d61019a01ac54f8f33019a1f2c03d8093087e01ac54f8c0d058a353c38887c90856153421e843707de297c1ec8077077a244c0aa87fd17822efc7ec8e391c2e377414f81531cf20f5c51f8241047a0c844cc90c3192e303c00388e90b6e25943a043d9819a01ac54f83d91a110eae2608366812711f435a8092828335946ce409381260f6c066806b153e0eaa049c47d0d6a03340358a9f07b61df441885e3028211f4049807b0cf236744618d47103a1944399922706de285a2f1c3db019a01ac2deca9f1ec90506066806b153e0f6c23e81410d6a1df42e38f8b106105061ed814088fb0f6c23e40c985de0bb4064447d819a01ac54f8b05019a01ac54f80930cf21a446ce43db819a01dc0358d4f0ece2a7c41b86b507b303346a787330e6201ac3b387c30f922a7c6f789d3142e172478743578ece20dc3998d8881d32a7c0a6408381e6400a03bc0cd00d6353c3b38a9f213901ae0668093010603a403b806b21c23b4a035c06b01d2033403b80931da620d441c8c3f0dfa3e2a035c07701d203342be808300f601ac21e80cd01d201dc7f580851dfe229c21f84c3085610dc1f78a651346153c2c88bc316de29444e4898906ce0bbc1ec88350fba39a466182cb06ae24248d243d980ee03a44d180cd00d63fac041807b087e10ac8cc83bf8fba20d203bc0e900f601ac21e8083114e10fc261842b086e03341f7879d0f921f2c6a78a710e2201dc1df89db100e3b5419e8bc1177e2f0c042875f1a4235e45b78a511d823d241b28f5522021c8c18f8c97193e2b045cc8bad07c2090c2a089eb17490efe53888a70986153c489859117822efc5e18dcd1c2e29448fe81530a663a9c3ee87fd0fe20cf4042875f05ae0efc0768c9880ef03a468280cd0f9601ec035843f01d2353c402833d05ae020c3af843d010a1c443e48a71086e1e7445384c308560fbc2a7859117822efc5e18dcd1bba35e45b78a5123fa46641b28f55139245c4519831f064246dc8d48076867b1dd441b40e980f601ac21e8083114e10fc261842b086e033404983ef14ae2a3454c854f0b222f045e18a510a6603a433c8ed30c6e16b43698f17067a244c8088ea6867b01ec035842b019a2a64546843f086e295c1f7843d0986153c2c88bc1012603a433c86370da62f0c5b78083114e0cf404286d505d10cf606680930cf219240dfc25f0eea20cc349819c81d301ec035843d0106229c52b80cd153210fc261843707de10ac546854f0b222f0c528853313ba2f046e683a90f3a47f413b80e912263a9c3f88131249e244c4538ed71ce2178c190887881d3033454c807b00d610fc21b8a5707de10f4261842b151a153c2c88bc11b9a1e748fe882b105e353c3e58083114e2f0c52889dd16de2efc70b8f0d1a42252c04980e90cee1a9434f8135033205a485b815f0e720b1400880350baa3c2c11888af121e021413c40e9819a1f2c03d806b087a020c453843f09862a3452b843715320fbc215854f0b222f0c52889dd16de35e45e086370da606fc042875f05ae45641b28f55044e0ba48b8831f01d106fe03d806b0856033454c8a8d087e10dc52b83ef087a130c2a78591178218dc36986491b9a1e748fe87cb178629445df8e170106229c049825f1bc206743d68135216e39c4008890f1e15020e0668083037e3a7a125c1470ee220e20dfc08300f601ac21f843d085610dc06683ef0f3a1f243e587c307b629c40a3854d21ee05545e08bbf1a42373470b91fd058a06fc12542a781da2bba13ccec1243e03b4778424b8f3a1f2453887cb0f86051c87b8bc11b9a47f45df8e1702aa15348778d09122609e407f8f0a837f1c8c6d98f0a828f3e2c684408380f601ac21f843d098610ac21b80cd01260fbc52b894b151a2a642a7859117822efc70b8bf51bba020c3e586791da618dc15385ad0b961b4c78b81bf1226379c3fe8153147e2434344898b1c69020e03d806b087e10ac0668a8d0a9e295c1f7843d098610dc54c8591177e385c5e0894b0126020c76985ad0b96051c0df89131e2e0b5c125806500f22f4c0ce424b80f601ac21580cd151a024c4a580831da6172c0df8913028e2a6421f854f14ae0fbc21e84c3086e16445e086790c6e1b4c2e385ad17862dbc6bc8bbf1bba38e45e3824b106631443ee82791f1602e451f80ff1bce31c48c189b9243d092e03d806b0856033454680931296020c76985cb037e244c0a3843f0a9e295c1f7843d098610dc54c8591178629446bc8bbf1c2e1cfc31482291f4a06740d48bd2837f42dc7374147819a024c76985cb0b8e19e4053877f23120672041c07b00d610fc06681bf05ae0334035807b037e353c41785fd0e22295c21f8437153210ac546854f07de10f42618591178237343ce91fd10561f0c5e18d79177e385c690894b0126020c2e5800f0172051c48981530e463c2c560813502aa0674032824b0eae3a9c3f886e084970cf43f891ae837f20bc6a780a708d61ce431941478bea341a041c3ef0cee206423e862b014e37040cc85f50e46314448980df1e16)) (q (ReplayFast.packedGroup 6 0x194000802312f2056271fc06b0d561af46be80e5212138c63f783f50aa201ac3d882d311da284478e8a1513ca30243708c91167238b4082810301e2093c56081dd053938b673d8d2f12d9389e09a806b1afa13c40d18d7d00d62a4c3d88aa514ae37bc35e846d0b5a13c409a86ab178237345f98f0d085610dc0a7814911da284478e89e11c420ed433482ef1ef93886072819c9bff04d40358a930f620fd45528a571bde2f046e68f0d1afa12a425a84c109e2068c2158437029e05244768a1113ca37ee5cf920f1a5a040c1da4df1886e3ed26f7caa507ea154452b82d30b29379e2578fb09b5f031c27c8e3087eb0fd46bec6c500d52f762ae8bdc8fa304f43e84561975a464a23ac47503b1032e06585609ac32c840f68db1047e0a6262dcc5b142d33fe11f826c998709a4146c28d044532661cc8de8967b01bc7fc463d87e2402a1fac3f5153631c21facc15198635f464c82c70c7a01ac3d98a63167a0fd42538cff1a2630e46218d211c82358425984bf1b5e31a46d8823f0aae09ac105829c9b5f01ac6e684b31b0935866618c151afa3264163863d07ea10fc25386bd014e06940d18c8b027533fe21f873f0eba1d640538cf5834a28ae0d1813b847208dc067802f027518f603587b314c6335c6ee8df910521d743a187591ac10fd660a8cc3167a35f464c806b058e298c21f83f50e7e1d743a18759014e35840d281a31c721aac09a8cf5216e0a84017909487eb01ac3d982c714c6344c61c8c3b1b9a29440ca8dcd1a4201ac1fa8a2b0c7a27144c6894f11ea28f420f89e51b6206e46c282710cce09ea31ec95b222a107a1facdcd00d631a442089e11416256c1fa86e11316445451b43f58c7a0fd2515c55d0aae36c44ae8a0f1456271264cc06b182a330c59e8d7d14c631c454d87b1087e326467f8c391b9a36ba6ebc1a3034202447524dc5a1223a940488165034536de484841e9b5f2e5c292847b1b4b23b46c24c998eba326267fc8290d7a1aac16680a719fd36160ca8a11236a28526a0c8f51a7132663ac80a7034a35040d1421b897e12cc10d8c989afb10fc8744cfb8dee272a661c43f0fde217c8ea4b3d982a10fc59e898921d12cf621f90e9198621a460a843f14c633ec39f87430eb2029c0d181a51a820b1c6b08ddd1a0e05ac49f8163005e00cc59e4d61887e029c0d280e5034636b465f8b3b00d61ec43558fb5216e23b40089173142a09241384d418eb23a9402d904499f730545318cc3087e01ac67d8c371a26349e35e86ab09e233fa689c2c70f6620a2683c90f244933fe84881a3023642da67dcddd182a298c661843f00d6337c67a8a3f121e05ac27881a299eb10fc29f855f02d624ac7f78de901a63fc266fc6ab00d5330e60a843f00d61d741668c7114ae2a6c54787b10fde20a461b86ab1bba26244a788f5244a24aa64cc95504d531c621f8dd4874313841d08f6098d3239c46a884098a334847f04c4f9332077c2408226985f138c742823900a229f424d820508e63e72616c4e30b55305621f90be982305548a84bdd8aae2e7a5e9c4351ba92f2e07291b2971705a485b8165039647325a3d0c50d2a175c33b4b1b9a5a435a587c2bf05412c36228849b1e852c2e0ed84a48e030c641d7427d9ade08dc3808471005e076413e4aef884e3d7a545c6bf0d6640a253ec5ab0936350253bc4a3142d17863a385e113162eda514c1f50dc926a63c0806b12361f6c4d149a583f21b924d1c781152a3d94780883693071b440fa8d4e927b2a24877904e923f0b1448f4921952a1f247b2491f853238ec6c5491b953e20e248ac1111f751db66b782370e021db228dc51b08ad0c4e18985088d7b1af4488c6c900d50c661bf8318921725c450f48f183921dec11c48e989f2031c69348d78a9a055414f48c39422221e5c28cc690f309ac2ca8b43178d217e3f787ed1acd205669288c71bfd158645e86450ac20e4a409ca7d124d200e53e91108fa304dc1a347ad8f5a01ac36686cf0efd1f06367806a8f5b1b14360877e892b2414481817882db15b429385171ec214a40b684950b4e1b3c0b387ad093e0acc12c80d103411eb676683e3118a0e7406981a0892b05b47b087ad092a1b3c2b684270b551eb62948f610a2e15b43e886cf02db14a47b08517153a05b47c587ad10061f043668770900715b43e8c167084e0acc2d58259092603741f147c182da20246bd8a9d10711eb60b68e691ec22a742b684950b561aec213416d9ec22a740b681fd1af620d20b6c5290a2e15b415e82b902da09623cbc17905791dde25088830e6619f23a0ce6905751bce47a890302f20fb236ac7330e760af2365c77712e6369a35cc77712e636a235ac5f9001d143e06e850e888f2284741414d9b3e0534223854d0d69111e2238a7b00fe0b842628597177e2f0c5e286c70d9e1aec6ee8d7916de29446c382ab06ce0d947cd82ed05de0bc418d8135028604dc09e8ac1000e324c5b186b9025e27244e187570dc225bc4f187f514751ae649c880b1d423eaa35ac07f1b3e13140a686b506ca0c6c2238a7b05c214fc2a88a8b1f361aec09a89391d991ad653d82e1098a367c5b78bc30b3105361708d9f029a2dcc5b78b0717863e6c0a18a4f0c3f29942a88926829b01fc17084c51b3e0d9c0a682f105de367c0a1854d0882064c69c8aff11ea) (ReplayFast.packedGroup 6 0x344c39f820d0ec5091e03583f505a629ac3f7885f1cae0a8436286bd1b82076c11d82471bfe37bc0e28bc70f3a291c118424780d60fd4169801114d61fbc42f8e5705421b146a0842b032e389c74484c1203207742cb8bc1177e2f1c7868e171bf238c43ca86e11b5e2b041e783d5017a0c8448487ed11d6091a3cac06b07ea0b4c53587ef032e1af43ca4d4180d60fd41698a6b0fde217c36280091d4a065c35e86ab1b823a24005819f225a05ac2608597177e2f1c70b8df91c6235043cac79f0f2a20a2718c7ab0ea220a26a0c3f52032395c6d78d4107a9389e21b8dd49bff002c12f81c51ade129c2c94def80123a940e28280983f01a41a3485f90be04d43f783f514d600240cb82d300d61b1435e84f11d1225e45e78d1318860ea440987830ec52f3e39f81970ec525e6752819c8ec701ac27886bd0ec5217e3f783f514d6065c169806b09821af47448597178e37e442f87b110521b14355873f1b8218d431985cf23f5217e1fa82d314d613040cb86bd1d12165c5e38df917823c3409a885f008207844bc4ae5885637524bcc7ef07ea29ac008800905a601ac36287951b82344c4148ea51c921eac3cf86610cc6067c37083b308560e04560485f832e0fd426086bd05a629ac7448597178635e45e38df917823c3409a87ef0022002403586c50f2a37046898829044e392428e8ea50cc2198c036847b033e0ecc1da842b05da0c623cac06b0d8a370439f87638c6a1744677426183be07845cc8e3280470fd401183f907de47120cbccdf07ea008c1fc892b07de253a011cd7d14ae0fd4169806b0046130c3b18a830aa21fbc4098bc1177e2f0c5e38d211e1a38e46ee8b6f1bf21e54215843710be337c57288290f3a1eac3cf86610cc6065c1308e57053a01040a481e10dc22b041778079247a0ec2130c2d30fde15444098bc71bf220a45e18d79177e377471c8bc11e1a130c3f682890182089c112807b00f209844c58d0715951fb680c89788c1b01ac0ce819b021e3a942fc87ec832f1af41fa806b09e2065c0ce8ea50bf23eba0cbc135032e42dc3068e5695cb1cfc3ae8759208a0f1e05385f90bea05fc75283c690b342dc0ce479580d61aac1fa802305a61d8c541855110262f1c6fc8bbf1bba2f047868d2114ae1e5442f885892f336bc1d9485f8fde0fd42a882d300d61ecc689810519fe1d743a7874304e209b4120823d18121b840988b7d162a3b8c1da83ad11d623648758e71121e0e4a42ccd7d0d7a37123f6c62f0c661bf43c287291c091e566be83f500460b4c3b18a830aa2204c5e38df90f2a39243f78a5700d6344c3ae875909e2067c088811d001e17e482247958ec635f41fa802305a62a0c2a88813178e37e45df8e171c721fbc52b806b026a05ac85b8e57054200447248d13048208f43ae874f0e86444c37089091582011c1eb476380d61ec41fa8023098635f452b82d30b322f045e38dcd1bf21d8c50888ed086e1e5441486ab0eba3ed23cacd7d00d6295c1fa82d30046130c2cc8bc11b9a1ec43b18a1111da10dc42f894e8ec701ac3d883f505a6008c52b84c30b322f046e68195178629445b78d791e1a2aac6be87630fc61fa442f879510b228543f680c512b6302465d86e112f234dc4f9889109f627241d98875020603c41b2806d158125e64ad86e1162a257445d89e907663724082810322451fb652b8d7d07ea008c169806b0f621d8c42f879510b21fb43f487e3155613c44bc485990b201aa4bcc06b098616645e08dcd032a2f0c5288b6f177e385c7868a1512b625746048cbb12f237244f98549116e22ec572831d15fb10ac4a74ae587a210ac0b581a292f32d7c261854313d213ec69b8891139221c443a83d106ca0d840b58017060e38841d9479590461d8e03587b107ea0b4c0118a57098616645e38df9178237340ca8bbf1c7235f441486bd0d561d743a7874309e21d8c50a89bd136a1e544bc879909fa1b846e48afd0a922bb41508323063a03040ac497985360a7409a854d0856068a3cac95d17862dbc5df8e3917822fcc261897913d61e543cc8ae5173e2c7c0f6803b008e0d92572c5490912079c14f836506c2005c0438ae1179e001c2e180bb0cd125e65e18b6f177e38e426186e115ca25e46e4848903ce0d941b08017010d25e6226854309fa2c9c020829e8ec701ac4768df08e3308fc2b0cc09197627ca011cd7d14ae0fd4169806b15262a943d885510fde37bc5e08bbf17862f1c7868dcd1c72385c6ee8b6f1bf220a435e86ab0046395c150871911ce27844f289e30ac210dc3b18a15129e23d449583d507ae031c190839116fe31a23b1c9e313c21c643768c09175a307c3b184c103be0844819896708c234dc1af886f06cd158603587b111da28543768e310ac1239e0358a3d142223d442cc8ed018b10dc4a7402394ae0fd41698aa50fde01ac54987b11bde2f1c6fc8829177e38e45e08dcd1e1a35f471387510e8a38c421b8a5707ea0b4c55287ef00d62a4c3d88def178e37e44148e270e8a1d446ff86bd0e7e1aac5e18b6f177e37745e08dcd17e615446be8e3f0046239c4a788f5125628f451f814f0292278c772886b10ea1b841b08365002e2b02011c7b11e3a28745e680230006031433488590b85008e50e8bcd175e2fac3708afd1422278432286690b5a216431a85c31dca)))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x1fc17084c11a26141c47a8d67157624744a5854f10963a6480f80fb0cbe165c0758bc51cd2361c0c98135050a207c31992270c9d197e52f8a6512e21df44e98da709cf125c07bc46709cd03ae0a1854f09820b8403f8597177e2f0c5e28e171bba361c73c83d507ae064c18f83210cc603dc075865f068e3aa464d83891176393c51e8a390fea1fec4cc81310eae258c0d98bb09d3317e405689fa9cc3262c38f8a3e93f7207c68186348a0f344c21b80231b3a2a645468e3f1cc217e42fa800f015a207c37286350b9a21241cd864d119a141c4fd4e61886e344c40f86330c56489c04e90970dca20143534e3f80d6210c2fb881f1c6718cc04e8f5a9bef2a946ce4d139afa10da189c30b24ad008e01180c1062635f408e491792563982189c06b00460c4c48b84368627002c4a7892b157624741894bcf8d2e1a6c5e745d189821662011c0230f2a17441884cb3898a165a5e7c2b709360aea3c2c2b70576158624d8202862300246e08ea51bc1008e3ca80c10046002c00483f5062229ac3f785510282028c2e88ea5087a38cc0cf4311804617d40058311159a344c659431181820fd41698795004617dc2fa800b001201ac6828a57032e2a9454180a30eba1ec447686c51d4a10f469f819f24ae0fcc2a68e93026a0bac188803717822efc5e388490c6a3c346e68e391bf222bc3c283af1422406441486e706fe1e442b0404d83ba01b418f814f00991e5606080230bee17446e08bcf1bee10ac3ca843c979f2f3c6b38e3f1b392f3e2e88dc1004617d4689863501822f3c74c8cf102d23a5c535873f05b201ac08280110f0a13143738dd507de10ac21e85991d062f045e188ed1e1a37346bc8a511c633c747184e998ba237040b48e97004617d468986350e7e2f3c06086e519e21b9c7464e97887e068a746ca5700d62aac7418afd92562bf2741c4c505b204143d983f31dd62f045e18bc71a423c345288df904da09c44148f2903561f9c2f186e119222ce472b88eb11b225bc74e89c49caf45747c082509c7f295c0608bcf05b2174401185f500222a3c6b38aa515061314521875d0dca18dc03588ed020a1ecc373894f07de10ac2cc8bc1178e34847868bf31b9a37e41368f8122ba19a40ca88290f26395a5e7c5d11b822f3c6f0803319652f3e2e88e3f087a10ac0608795979e1e5271fc0c10ba2370401185f71bee329a719c69b129d37de00481a3034a1a6c0b580311a72065c92b4ca782d2068a48bc6c5018117466be80c08193178c6488e2c8183002c0608abb0ba2173c011869b0d2e24ac6b385f5001201ac0648dc11f0633940ce81a314b23a9408e8031087e0b5c3de88ed015e245c43340c98016030455d85d10b9e008c34b85f5019231e640f8ab3829a1b922e7cacd0efe18d2064c0230bea03243724411892e19f2064c2d500d603ec0608abb0ba2212c01186971256359c47a85f50022002c37387710c6a1604051809d082213042a7858f17822efc7868bf31b9a385c785813f02723b2c6148bcd17d6170c0648a99080f35ec41840c98f7a297c4768db90cd245cc32240c1804617d4008800b00d637bc40f8e330dca1b9c2e7863500ca02840518029013a101c47680fd019239a42c082e1098205343de8d9d14ae2a3454f8a47194e2f046ff8d211e1a37343a5826d076645cc37084f901822ce4128491792ae37da0a6c7c7106503260358635013a03f420380650dce0b2473384c10192295c5468a9f0b32329c5e08bc30fa204f46908dcd1af20aac60c81310f8e2acc74b40c99cce1304164806b01fa23b420386e71a72110441b87dd1016154452f858f17822efc5e18bc51a423c345f98ddd1af2361c1d983b51f36030c178813d1a5a3b2c63c8bcd0b8638fc064814d083e224445c89169c7f23b477b87bd1c7d399e5488d9c96ab2d54508467b8cf62f02730cd63129d395e12885c317a22cca71fc66919fe032a719c81f004617d46e08d130c69386e03580fd07de0894114803b00fe10946dc838122ce34b44288e1a9c633e944768e7b1b720ecc7c083b522ce0e04448835b1082078c1134e1b96be34dc1828989206137fe54882e119c601ac3de8a4717822f0c5e28d211af2361c1368227032608ec14481db026a0ada011c85f0046207a6f7ca991b39350607e8ca6804701ac0118abb0ba218bc3628dc092172a4c4854bcf87ea1534123402390be35f46e080230c5e35043534023979e37040b4862f0ba221244a78d9d004610f26a0c7291a27173c3724bcf90be01ac4238923179e18bc2e78ecf0dc92f3e42f8dc11afa207a523ca570b31217e319802d0c551fb65288bc28ec72a0c682414187ea0b4c0a08c43075216540cb83ef048e0fd41fc8d508283065c1fa8e8900d61b1442f819707ea0b4c123876309821fb43ad873f1b8218d42e881408fdb01ac1fa82d31c622f0c6bc8bbf1c7200440048d1310521b1435e8ea50f3e19843318dc11c4e1fb409a819f0856053c0a4834716222cd409881e1053a386c11247ed977e38e45e08f0d05a61fb414f485f87ea0b4c0cb8763177e38e4004806b0d8a13c45e78d13105225e43ce81351df237ba3cac1971a09091e1fa82d3032e29ac1238e39177e1d8e7448594848f1fbc1fa8a6b032e0b4c035885f05421b147448e27048e04143d9859517822f1c6908df904e2) (ReplayFast.packedGroup 6 0x11c74782a1053228cc11f8e8c9d1f29b42ab8a351d1b36c425e8d12945f01ac47e8d3714da03947468b4b198a45cc60487fb03d20a8414d8a2f04c62842746c06b11fa21045b088a316de116c02580471d1a1fd412084d716920a6a746c06b11fa34dc6048e9d0e221fec5dc8d4f0e7e363c4194e2f8d9a01aa62dc0fb00d61f0407c80e518b61b345518e2f210a353c22e8e5a9d0717d483c4e55a0f20a12717ce2f0d5e2012715c77d154638ac717c81d1b1d38ae3998a1686af1df455184e310720d5c6a74c5b8f8203e440687731546316a709cbd91d522d5c22d4d13914637244e142bf857e0a62681c8db119e116c1938e708963079c19184b10aba26345d18cf9969e0a62661c3cf07ae22e41c84c5180d6241448389af205121b6436803f15793136467924c988b38bc72d4485853e121414d4b2f848209aa458c8b12205116e1b2836308b60c1a57ec5f50c652a0e4b88da88f8303ec3e0487790ee012c72a48e98d3e17e42fa86770cf2172c75d800e91870f5c1ea831d063e23a41f0913f053106de138826d048208f411f8131037206dc7278ea90ab20f5a454c1ad0eae330a3bcc9291ac634e23a2c4c309821e02357c6bb0d5e01aa1aec8df06b91a2e40788308c1b047c71545618e3a21c4709447d94520af208ac06b0d8a1aac27881691d2d03ae4f288c31f0103266be860d0046065c1f58afd189a02dc1f88a5700d603ac08a847d09821584064810515262a0c2cc875d17823144741447d87d6319c0538ca701aa252c35240c9822a01ac47687b107e2065c52b84c10b322f046908f0d1b9a28442b0810504da03247c08db90f3227cc5978e568193295c1f884c10b322f04690806b020a3f843d888ed1b9a28547868aab019211f22b0c00d09a6123c1cd894b09361a9c2fa8202819304147f080c8822b00340cb8a5700d610fc54d8aa1151e27ec26988ed0342045406a80d11afe47dc2b082b68c1b008c0cb83eb15fa313400680b714ae01ac3ee88171afa03ac306843f15362a844fd84d311da0452306cd7d01d6065c8dd86e7102e1f7401183eb15fa313405b8a5700d618343d888ed15563bac6788bc1177e2f0c5e38dcd1bba2dbc6fc8a111e3a285441489df13c21d1452386350bee1a5c3458d030e061c2c4248ab7119a11f40698c668e8b153c1f88065014e13043a2813118123114174884d1152243c689460d832e205c57e854f1afa03ac8dd86e70fba008c1f58c4d016e0fc452b806b1526130c4938bc3178e35e46fc860d00ca029c3ae88291d0608a43ce8ed08c1b35f4075819723761b9c40b87dd00460fac57e8c4d016e295c0358a470d2e1a2c4a787790eba3a343064779948e17dc2a783f1124e2efc6ee8bc11e1a34845e186e7001a0fac63389791c421de406987b30c6a09b4681870b10921f5c11c8231115e233427481db13be116403d8a3d1476243c67c8aca95fb01ac3628afc9ca300342fc8eb69c7f0ecc0a585989c6317dc1a440eb8046065c1f58c4d001a35f4075843f05ca0b7c05389789bef1bb450a4c4d80d631344a586c51d1d31360cb8023001e17e403586a72376291c3628c5e948f18cc37e862e93f7029c65344d39d4a068223ec06b0f62065c52b83f1020a045455084c11cea2f046908f0d1b9a09b478e8a151cae3cc471641738c4e18943874115820a1ec41f8875d098e20a461c8c43187634847868dcd129a29443918e3081d7068c6e282d9014d02de0939107024e375403580b71522065c52340b7824e375403580b701d6049c4a780b7022a11f40328abb0efe38fa08ac0231ca23ed43bf82db0b9a04540b9447d816e049c01184d30efe173423e8fb48b9b003c283cacd1e6911f60938dd509a631344a7854f016e295c1fc847d178a361c55d850701ca03540678193028639a44fd82848a0f1dfc0b9cabb13f618ac43285cd07861b9407080d902e5134e0938dd5016e141a075c19709a502de0938c4d129e153c1fc8dd514ae008c0758df7124e2efc05b8bc29bef019403f90b7033e044474c40eb85ae0b846e240b79c2e049c6ea8d7916de03ac05b81971f8102de01190b71576212c0938dd511ea3134261854f07f201ac54c82a905ae3aac3de8bc11a42373474c80b9022202dc6fb82ab063a37b446a8ea90202400a74cd0b71d1f317c0d140eb9576212c47a83f9024e375452b802300d603ac6be8e691d1e003c2fc81751c093a3e6be8abb244e207c71fc9fb0c6537de1e8835f06fa3d5a689ca3f226e28f2626c1271baa2a7c0cb806b148f1b147e04507832e01ac269c6c50305049e2838127086a291c55d89231296344c4fd87830c56218477689d309a6409433e4a47824e10dc6ce8d7d153d10d66b38df6824f049c6898d67151a36721cdc16f1d1d049e21b806b0d8a10d453285070efe3a6475084351c7e37bc2838127086e01ac07d87bd05b6130c6ce83ef148e2f046908271178a361c6e6877f0046212471985f9001e02e41cd864d1ff623340c989df00ea01a47fb41278efe008c7508e330bf217d400781270dca072404e87c702fe3132719ce3300d53a86035884513f618cc9368cfc93f717d493589fa9d33252c80f84370a0e1dfc4a5865f02862aec21a8a650a9e0fbc03580fb05b611f45e28d87032601944fd86328cbf39a441b4507886a10dc1f7802300d6)) (q (ReplayFast.packedGroup 6 0x341c51c90750fea279484048b79882210469b8beb158219040ee845b20e22d2426b8c088db311ec0358e2f0a4e1abc4a2906b0f3a353c3888dec894b169407d806b0f8226bc482855f0286100c07c8527009a10b456983d706362b5c07280fb01f21f04293806b1cb611ec36c88cf11b6013407380f31c5e26bc2af8e41028624142018ad307ae0c6c19183d5129a16942ce8aa314ae0b0c357894520d61e746a78711094a0a6400d823f04420e4425f8b7b1c9d12960ed81dd094a3b2c6148ac1130e2f345bc85c1072241d47a787f50dc11b6607280fb01f21f04293804d01ce03cc71789af0abe39040a1806b120a100c56983d706360c8c4a686051546295c16189490d5e0634444889520d61e746a7882f0e2217d43158ded0b5a32fc6ee86d903ba469a36cc29920e2006c7728221137628e2302c0fb00d61f044d789050abe050c20180f901ca149c0268c8715a60f541be8cdb061a169407280fb01f21f04293804d01ce03cc71789af0abe321c720814300d624142018ad307ae0c6c1918c7f14a231f45518a57085a0b0c1bc8065012e1abc35d89450c0a396a35dcc871c82253463e8dcd22b645cc4a882990d76006c25982208d77321c7208c7d1b9a0a6415082630ff637b2302c47b1b9a26bc2af8aa314ae050c29382c31bca363c2ce879d1a9e1814388817b1092116c43d8b0a8c0b11ec4578dcd1a3a191c3ce8d4f0cee1c442d6845b03b607742528ea7130e41d222dc2990542090411f8e031b923caa191c42d1d61013607d806b082a1f0407980f901ce0b0c62d88a314da0c8c4d7845b0d7601fc26386050db2050c35786cd009a252446d8ea906ca42ec5b58b730aa6156470b8b2b07a60e445bc8c29089e07741e4c1ab044101364058a6d1146131c7608941120201341b383651eaa384c17a831f07920f344ac8955000e34b41a38c97173e22dc5928b231b9a2ea471c8a150f160a640f08130916f131c1558ebb133627ac4e18a51175501362638b6d16e62dc46e68b2b19520aac02689591f4a285439f879d106101364208d3715822f7c2f5804c8db315bc20d89af0d5e202c49c8e4b18b21b64250888306911b6620d856f127226bc36c4605898e01fc4d78c87042e1abc1b2831b0c0a106c2b789390db335d47e58c01073227f2302c2c3098e01fc643894d05562c24357821706ca21dc1b38c7d1b9a32147608143009a0c84754860505ee25643d48a148d7726bc258445b8f820c8c4d780fb18b6116c26384b18d5e40a222dc0fb00d6233c45787c1064626bc62d8a6d1146105407c845b1996331c10b8c8112921abc0c688f511f60d942b78d75063630044fe445b81f601ac4678c5b14da116c3d489e71421116e62d80fb00d629b4467915b107e0c8c451841508b611244ae8a0d116e252463f8a512396270c38b8c09193a266a22dc0fb00d6233c41e87c10646316c53688a3082a03cc07c82c309621c446a786bb1292321c4a6821708b6439a35dc9af00d6228c47a88f911f6202c814856f00fe1d2c72582ab130e2cac65589c88963316c07d806b14da233c8ad883d0f820c8c4d788a3082a03cc07c80e7058630240988b5f068e0c1c034836716e62dbc5958c7f0d5e252481488b103ba39ba191c0fb00d6316c53688a3082a03cc07c80e705861aec63e8c8718f6373472082171bba0c8c41e88cf13c223dc8ad9173141a257436c898b136e04c460f84b08db328dc51c87fb1d4112c61b28367060e2d5c36c8ecb143a155c09e80471f2d116e161807f098e3aec1b38b5d060d0c8e35d8c8715a6085c4a68c7d1b9a03ec0358c5b14da228c20a87c101e603e407382c301ca063435786cd03163b0c75684c71d820aac1b28ea708b6077419184b10442236c1328ac69d4f30a45608beb1d4e1b82761ca6d0abe24141ea83d7063e3aa461488db12b22de450689e507213ab67568acd0c9228bc8c689309d77131c7608eba9d5b4194747c5f51a9e41ca35dc0fb00d6316c53688a3082a331435d807f1d1d331646788f712911aee07d806b18b61aec53688a3082a03cc07382c31d5a30a45608d2d068e2fac3208e8f098e3b04662884111fa26244a48ec320b6270c0988a0312ba1fd426b8bdd19a228f2761cca3195a135c4a68ebb855604c2662c0fb00d629b445182c3098e3b0407980e7000e2d8c1a3841511b625644a4818b120a3adc5a58cc522e62854506813104c628b40f0829a9d6f2dbc5288365025e270a747c7c101f603e40358e2f0efe1aec81480e51b1e3a3a756c0fb0586039c07c80f300d6316c4518a6d1c5e1f0435d841501ca04f422d894911b6363c25890290efe3a3e4198d4f0f8636fa050c5cb014218c26dfce5b0a3e16946df81f91ed512c60358a6d1146131c0ee8ec11d1e32b46658cd920b612c45928b2916e20d941938d3717de3024753c64109ad12c6263905b1d820774113822104ca006c0d58277096240cc4da921514721fd4750cc0917b93a3e4a6821704420d941b381ab064e3a361838a3596c2210222dc03900d629b445180e511ea24144a0845b12b228bc00785cb0b9e131c0ee8a351386328c6568dcd129a2854737c265044128d651a8a27146628341508e41199528be0b88e6e88b701ac47e8a6d1146210469b8b6117de190451786db0dba456c6658cc51c82085c528845b0646) (ReplayFast.packedGroup 6 0x2c945958dcd195631344e2916712b2188a10dc7c1099226bc07d806b01f2149c62d8a6d009a03cc0738301052a1b743dd895b035a1d5c1978b5f043607740ef845b189a283c50a89e511b618145cf8d37060622245758ca322cd116e3ab81ad0586332c6648b45129a2ed4135823f12aa0f24302846510ba1aea10dc757035a1eec03582c308b6019c22e8ccb168a253410d822488bb1d5c4ad806b14da283c50a89e511b6181435d92290449116e3ab81ad12b61eec5368223164a34846e6826b189a285411f88db0c0a34dc4448ec0865f1d5c0d6895b0f7601ac53682c317aa34b409e806703ba41c41118b25165637346558a1511b6170472d88a108f6485c22d429586021f0426489af01e6039c161832f0fea090414a8d2d027a077414d429581f603e43e08527099226bc19789e304821fd4252830100d6316c53680f301ce0b0c1c781dd03be30a45f58295053e155c5ee828b12ba2d0c6648a0e852b278c12087f500d605144d3829519a228f447b88fd0c8234dc6018cbf23cd0e3e3e084c9135e316c161829d0536155c5ee81890c0a06ac75e432f894a0c043e084c9135e316c05280fb01f2149c026806b01e6039c1618951181204c43e8834700ce26041978ccb168a25341358221047e1812197c131068e30245be8b5f12a229b4626838f08ba18141108b2b065e15745ee8ded1b92236c1818ae89303006c0d58bdd0531181625984bf173d0cbe4a68b2b14da31343028ded142a28444c684b3174625641978ee48c0b29b446d8d3711fa222456b44a586021f0426489af01f601ac07c852718b629b402680f301ce0b0c3d4826304ca2544604813116be1f441a386050536019c2ae8a310aae2f746e484bf04422c946e68aeb141a236c18143018f8213244d780fb00d603e42938c5b14da029402680f301ce0b0c5a48b4b1b9a35e44c089a7094a1fd44a8813106020d1c46789e1189a019c5068265044626fc11049a79b9a01ac0a2813d0fa23a9c09887a91899129607d80e701e603e43e0852718b626045a78cd7169635e45a48dcd099226bc0358a6d014a013416184a512a204c41808347119e23dc4f08c4d00ce28dc5068265136a088a4c0cb4b1af22d246e68d211c8201ac53682c30f76256c0d6875722b62ecc13588db0d76088c0ef83c88d77020403389a70b810f26111914103ba2552180cb4b1af20b0c4a88c09143a04c45be8bcd068e0e3c033845d06022e7c25f83c886032d7c5a58d79169e01ac224855d131a12cc5d1832f06023fe469b875f11b6256444a85bf182d12965a78cd7169237344d7806b0a4e29b436e89e30f5245cc26b8c4d23ce1aec20f855d09491aee4a0806a894b01ac53682c3083e28dc73285571312019c0ee84a4899303e4293804d014a1322311c8891a6d147e0ee82a08323236c44a8a6d03222b1a252c8411a6e36c460484bf0356090475e445d8aae08fc67c905c849b0934372428b851607744a887a91cb90dce551845d1a9d0a362708aa30efa0dcc6d340a581ca03ec07c87c10a4e013471784a5014a1abc14684e10efa285c6d383730942220c3bb8ed90c4618ca1b9c4e1085a149c1b98eb3061a261471587c321090a3607280f901f61f04293804d0a3e01ac07380f3094a0a3405289050abe296c717814308060b0c814906b1b1e1e746a787c30e221d942fa898118ee3bec35d88db119e28044ad81ad0eae26dc2d686f9176a2e3466491d716170f541eb839116f231041968c28940301ac46788db120a157c52d8ad715a628041eb804712a23a9c3fa8cd1083d2b5e6568cd9083e1fd46048e9d16be28e41818a0313ca420425989c29403157c7208ad305420a641ea87f5047e390a35dc7c101f6039407c8527009a039c0798e2f20d6353c388879d094a40a4035828d014a24142af8a5b0286100c161894918fa1aec6e6806722b63134753428d894a03e4293804d051a0292311c7371a9e20c43118ed2851b03ec035894501f601ac482855f01f21f042938a5b094a039c079804d1c5e050c161828d09c21df41ab8a171b4e261c4ab8ad7147e1f748428d4f1402396a56bccd119b237347208605142927ae3fd81e1116f28fc36cd21b05410a3607d806b120a157c07c87c10a4e296c252814301e6039c161828d0db61b7c4c587fb147e336472082a112a212c2146c0fb00d6225444489050abe03e43e0852714b6129407380f3009a38bc0a18403085a0b0c36c8b2b169e27ac45b915b19962b4c1eb831b031a0a3475849eb81f601ac2af80f90f82149c52d84a501ce03cc0a182c319a23734119879d0c0a3faa45bc06b112a22247728a5b083e28e43fe87f5137226ec81481311db6019c1a346d999ae33248ad8ee5141a26cc51c428d969e181414687fb1ec518163d482630f76254414c428d96562d0c1198cbf1bba18140d6875704d60a348a146059dca107c51c87f5137226ec4a882268467456c11944a581f61f0407280f90a4e013471784a50d5e41ac6c78d4f105e17d431586330cd6028c06c8d32894b181407d806b0f8226bc4828aa314ae039407380f901e6149c0268e2f0286100c1618cdb05d60c3472d847b094a32b46658cd90db21abc4a48cc5031a41ac6c788db0f3a353c3e1882f0e2217d46df8c77116e16b44dbce3d0cee191c42448b780d624142af88b71312))) (q (q (ReplayFast.packedGroup 6 0x6a40c98b0115fe2c0c5838d211c72385c6ee8d79190a0f541eb84c90aba15240ea8a5b08b620ec25241d58efa1f2484287dd100a0a847a786e50dce25cc2e3870f03aa11640f08ba088b701cc0d48143080603cc0c98b031af224142af8aff1c2e0f5c2648ddd1c722c047868d210d9a1b3c22d87dd08e9116e0a1855f0aba241420183d707aa000c150829f1e9e28f451f88bb10ea117422d454994a22dbc6bc81a9120a157c53084d50a8615222aec2410fea0a7a2a4ca6103521324482838910de21d451f8a390fba277c27d8e030f9220c450f873f12ae27022a1c8951292215442b8ab089ab262c4f543898352132400180010712228c263894904520d9c45a875705ed132623f848904410e261988b63181e2eb41c4875722822e62252c6cf120a157c0a184750fba2014150829f147e111c37281e104821b9c8614475a10a1e74138445d916a122439288751332325c5bb8c0f11be0e4222dc4f90006000448284031ce2303c6208b3516c62de41278331072203cc7e444478916122445b442d947e0e3e6ee8c7a83f3075c372877503f10cd611082290eae25420fcc1f9046d0c260268e48831741a4329404d81f61f04050806b009a062c53a8a6914ae1f246a9418b81f601ac366818a85170f0c1ca8536831702843e080fb031601ac026841701e603e407382c301ca1abc180814306120a2c14ac06b120a15343be879d0f92353c19a85f517822efc5e286331a42373470b8ddd190231341eb894911b62c2c754823f204e02d4135891f0fea06b44a8418b814203ec3e080e503160a543578300866b1f241de830995121f7a180c30120ee24c46a78e8323190c063298a2f196a353a14ac18b014203ec035804d082e1f0407980f901ce0b0c07281430a9a1abc4a18945032301ac0c68d8b17822efc6e68e1703221e74145d0770ca506461ea8a151422213445d84fb161506363e48a9521b219e20c5c0fb1c5d062619a864282fb3b2c56f808a814303ec035804d082e039407380f901e61f040c4817d0d5e38bc0c68ccb177e385c5e0877f03220284004800d0b9902866148b791b1e1dfc0358a7b03161e743e48d4f0e2217d4050800f0c921a8433b869f026a05c42e488f50a9a43141ea8c4d1d4e0e444ad91d6832303ec035804d082e039407380f901e61f040c4817d0d5e38bc6c7818d19962efc70b8e390efe29ec1618039027a062c3ce87c91a9e1c442fa80a1001e192435086770d3e05c42e488f50a9a0f5c19490c5008e31340c88299047e2c2a0c5d0771bca40220bece2f00d629ec20b82c323a60d1c01c85990efe01ac20b82c3094e130c05a818b0516362c1de853f0a9a10643bf80b5051603846a78295125e0e646f483c302fa0c24325853713f2233214ac0b507be0dec2fd830d10910a2e3e480e18c6a19e42e5800f01be038406d8d16831b1dfc0358a7b082e0b0c1d486af0b32130c05a818b9d1e18ca0c4c0fb00d6013453d8417058613140c48bc9190d06260c6804d098a03ec0358a7b082e0b0c5e4804d098a039407d80e701f203cc3e08e2f00d629ec20b82c319961abc0c581891282250c14a8ec1051616643ee880b177e15448b98e3912a20a82145cd09098a01ac53d8aa90b322f0c5b7828b065e23d43ce8d4f116228542fa895918ee303c7098c7312310a2e47a806b10e624041b28a2f014640220c4c0e501f6039c07987c1009a062c3578ccb195a1314717806b14f6105c1618301031222246c78d090b322f045df8d211c720dc43ce8d4f105e17d41458543047e0a6413581db041a4742145c0e501f6039c07c80f30f82013471783711a9e17d43ce82c3098a01ac53d8417052a16645e18d7905562dbc5df8e17178234846c78d0915522224760883f05162c2c49c8c7706ca0c9c43a83251cba0904701428b8f8203ec072804d06e2353c2fa879d052a363c035841701e6039c161854d0a9224e41458c7704420d9400d83271cb90dc66c7832f903e20ca180c06b112a252446d8294831313140358a7b031234dc7388d2d23a607745df8bc31c7235e4110801b03560a6414dc5430a92393a0c4c06b14f603940c48949119e0a566c787c921521d944194189898a01ac53d80e5114625140c487df150a16645e18d7920d61e7450a8a11137a27a47fc418980d6228c072806b1b1e41ac6848aa90f9102963e98ed4809b03ec03580e501f21f04293804d014a0624366829484cb1f0c132429589be311421680b50efe0dc411b82390616396c0fc84750e16353c76942659a9e20bc6df421b8f521eec60441898f8213244d78c5b01f603e40728527009a03cc07382c304361c444c587fb0e9607846a781891a5a04f4033829516960a8414d855d00360f245918265176d0a563888d4f177209962f385e520d5062610d81e118b61d2c3e084c9135e1fec4c580fb00d603e42938a6d01e6039c161818916922d2c5a78dcd1af229445dc8cd7052a089415589c5139209944ac8c4d10d90a5625f860517ba2bca0c4c21b03c2316c3a587c1099226bc3fd80fb00d603e42938a6d009a0294622842d05860a54131826505360a7409a8145031214fc2ab8bdd0156315c1f1860512ba135449883971d5e0c3422342958436078462d874b0f8213244d787fb13161b7c07d806b01f2149c53682c3071e006c11f8605044a) (ReplayFast.packedGroup 6 0x27c41dd81ed163a2b8c0458d87178a1654191408b83261b3404543bb92c612fc0d983bb1c05083e244890514c239842018b1916c607b4311819300fe0844104820f066221bc43a89c9194632b469083a91966099c292462394c224142018b031b0e2c1c5b78a51178a32146598623066201fc26388a306ce252442b8c411a6e21046368c091b6223cc3ab91ca8c4721bc43a8e030a4d009e026852480331b1c00c84030abe009c64383a905921b3c36686af0c461df452d85950d6b2a8c84e465390de07740ef8d2d234e192e44c8d368c471b3435786c70c45009e36380268c8306b40d58ba0804f1b3436780270d5e188e3e48a950efa0a5641888051f0a171c83686cb0d720a362fb841082f7191c33940278d9e24142018a5b0d9a1abc36380271292238c0bd85c1031505ee36787c31f0a353c74185f50d3e1f2c3be8a5b00320b240018403028617043118633001a02e491382950519009e36786cd0efa1b1c357801905922414201855f028625140bd80270f3a1f2c6a7804d0e2217d4319806503262c0457f8d211e1a385c13883b507ae06b4428886f1de1009e3be818b004e18cc2fdd0872011009e6ac80270c82171c33686250bf51906339862b01aa1ad20c8cc0f18ca22b20bdc6cf0b82062c36786230172003400585c10efa296c00c82c900062414201855f02861f0c6a78f850bea05ec31980ad03220a36146837310fe0d2a311c5c10efa363c0c58d4f0bea3a0c699876f0c6517ee7c282848b831df409585f918a618cc3158f851ab219b414245a387ae0f545608b0b008e13e414c4549843609b222dc9731f0903ce02682c300062414201855f028629a47498bc1177e2f147868e171b0e0f541eb819307060e0401e817d06ba3aa200cc019009a0b0c367878100062414201855f028603cc534859517822efc5e286cd0d5e1b1c6908dcd1c72385c6c389210aba0f540c9853900ca382c22d8f8510661e746a7827104da49a4388824909f208f458588db1429116e2e387c30ce503ce36786cd0d8e0d5a00cc6cf00321b3c2af80f314b613243c0840302861b8c3e381c908b60394140823b0a0a0a9474285a303b6128c2a482cf1b8d15265518a1688b707243e387810806050c22d8aa309c62e5c53b8e8488b71e041678595178a1b343638d871072171c0c9870f00ca273c11c40f38d9e1f3454a8f648007000c16182cf01e6296c29442a38dc62072079c0f30fba000c16782c30592000436789050806050c3d686cd0d5e1b1c887905308ba201455186e50dce171c2e0855f190e31ec7208ad31bba0f541eb8a3d147e278c245898b164e36bc15140f38d9a1b3c00182c90efe0b0c41980198d8e1f2a001c6cf0d9a1abc36380030f96006403280730f5a132437181c91fbe31aa00cc01914d2100c2af81430712157c363801914d2000c07986cf0f961abc36680e508b5132635787ad0bcd12962af844d13ca409c51c8a11141a1fec3fa86f12185116e8598aa9031503d63fa824e81e7100c0a18e19032603d41844003803229a4201855f028603cc00183899c32064a0eacb7b0721000e36786c700061abc36687c900ca01d40399009210e0f7a001c0f3003229a436386af0d9a000c00886cf120a100c2af8143077a2f045df8bc51a423c3470b8ddd1b0e320477b83d50326019403a8073002e00543d6826704e213e43dd81d5128a17341ef83b502323a3a0eac949198a238c5038391147a2de43fd8bae80331b3c48284030286075452b8a9d1546116c07984a50712236c4a48c871612064c00c801720fd0e2636783890f5a116c07981d515462a7436386af0d9a2414201855f028613240c9806500ea137c11b81db0a9220cc2a187dd0db1152603a84030c45150e41985491f0913261c484a508b61b3c0ea8a9d14ae000c00089050806157c0a18aff160e38e470b8c8507aa0f5c4a48cc511c60c8c620884116f20e44226844b1e9e1fec6b0432386361b3419083228713129422d80f30d9e07545518a9d14ae2414201855f028601cc26a81a903262bfc5818b071c72385c6ee8d7916de2944642855d07aa0f5c2a18389099221d451c84fb1c05129622d80f30d9e07545518a9d0d8e1abc36689050806157c0a188a3112a17ec25286238f3a353c2fa83df00e63e82252c4a5106517ee36786cd103d129641688050dca171c2a4863519b20194584819288b71b3c0ea8aa3153a295c36386af0d9a2414201855f02861f2c22e84a508b60f5c70b8b9118f633544a488950a92207c2f3cf851065152637387711c46107a252c45d0fea278c51e8cd119b23734720878d053d116e36786cd0d5e1b1c0ea8a9d08ba1f2c5518a5700022414201855f02861524039845b07aa2e4c58384a48a931b3c36387cb0d5e1b3448284030abe050c3d688330fba201422386e50dce171c2a485c19292228c05a86348a93321c63d8e411bba0a847308b2688b71b3c36686af0d8e075454e845d0f962a8c52b89050806157c0a1807309aa116c4a48c87161212960c9847581ca0dc222dc7cb06e2225443780730002241420180e5025a064c1c18aff160639c46ee8d79026206c422d445d8f96238c096837088b71324451833116c6303c5d688bb0eae28e44dd822883ab1abc36686cf203e1abc36786c7205201cc3668011120a100c2af814301e6)) (q (ReplayFast.packedGroup 6 0x1343e58370800b100c482801914c2157c0a1800307aa385c36786c7177e2e3478681d5000a1f2c23a820e84cb1f2c3bf8c6b0bcd083e3e5820f014232cc63584c881432a7480f40058806157c0a1890500060f545c68f0d0d8e006436780a1000a1f24107c8e30765001600c8a610806157c0a1890500060f5470b80a103aa31ec07986cf0d8e2e4466a8b93160e00147cd900920d6420c83d90cf18960a120eac6cf0d8e17d46a785fa81e7225446f8948804f40fc0bf40038d8e0064367802700062284451877f016a0f7c31a85c70d5e47ea002c6cf0efe0064482855f01e62ef4357854280071b340ea84f906fe112c2798027000a1b1c00c8a6100061b3c48284030abe050c3bf820f04ca2cec63d8bbf15fe1abc4a48595177a132c22e80a104ce064c0d38065047109962af8e391c2e0a7c3fd88c2841f1dfc2018143016a083c1328aff1b0e38e45e282990b2a076c26f823684cb100c0a18193009a1abc3e584c9011631aa107c17d007a00ec15f41d5804e0014363801914c2000c36789050806157c0a1820f07ae2e4c70b86cd0d5e1eb45838b4f18f62efc4a488b506120cb405a817d201200ec19582a103aa1f745de90291066238c1324309916a249c5de88e308ba0e440508b79032601a4614420f804e0014363801914c2000c36789050806157c0a1820f070622d445d894918fa321c63d8c7f1b9a390456983a91bba29443578a39147a122c4c587f50d9a0c2418f88c3124e2b045de86e1239637243748a0a861302d404583de841f009c00286c70032298400186cf120a100c2af820f007a34b45be83910d9a00f45608bd71a5a05f418e8ea906aa2e7c46f8961129241f463f85bf14a21bac4e5420f8806050c0868309094e0cb46438b090326013436687ad041d0e1e0e48238865b100c0a186af12921b343d680b520120e1c0c98aff1b0e385c5e2832b03aa2ef447188db1615075687b81d523a50cae3e5908310650c2620181430656321c35789490d9a0c241968193070f039402683358f9641aa196caff1b0e385c5e28b0b0b2e238c5de430991be236c1848e9120a50cae201814316120ea40c98597009a1b343d684df041f1f2c05a823903921322086c31f063a3aa469683471c9e2df425e832d0721009e002801914c2000c4828403004e0dfc1c1810d0656083c03f84c71d520cb690f88df16de31fc4a4432b8286157c482801914c213540018403111222543298d3710822abc6968067065236c425f832b19b20cb45948b231b0e38e41c5432d897e088411381b3137230243fa8a3e81eb0a6407a82a0841f0434013838306fe001400c8a61120a100c2af8143041e019c023832d070e2abc19a8c87161239041c5c19305320a8402680f4866b04341078329008e100c00c8a61120a1b340338039004e0dfc0a1855f09aa001436380030d9e1abc4a488e3074e1f240c9906b15fe2c0c7778e391af2157419a8298870f181469b88df1292321c195cb09129a39041c58192841f0434013838306fe050c2af89050032001400184031a5a181419586af0d9a083a195cac11a5a298426a91a71a6e263422388df0fea25243708c7f0eae0c52107ccbb021a009c1c1837f0d8e006453086cf120a100c0a1883b10ea083c1958065070e336466a8b091902064c1d38948870f157c1c3420f91c6083c4a48c8119510cae3028cbb14c224142af832b1bba0e1e6838a390fea27c2195c7c9177e328465989c9153a1cfc8049083106104360138383000a1b1c00c8a610d9e2414201855f02860f5c70b8c7b177e32cc086894911c61b34096ca9d1d7d043648281430806157c1eb8b93169e2e3c00c8a6109aa000c4508889112a303c69b8bdb1a5a019c0ee8e870bd62b42013c0270d9e1b1c040832a804f043448284030abe050c0138b93025a0f5a013cb07004d04b60868143080604b457f8027804e064a096c10d025a050c2af89050032298426a80050006100c71c802703262c045818d211af20e1c27c85250abe15741dd8329066b190419a83c90c0a0f863ab8c08877734b46b5860506690e1e53084d505320a7c0ee87f515821b8429287bb1151043609681430abe241400c8a61000a1b1c00186cf080613146598bbf17862f1471c8e171af2361c1eb86af070e064c026810d008e0e2e14c801b04410e1e0408aa9103e4272096c1430abe241400c8a6109aa001436380030d9e100c3e483090d9a149c2628cb3177e2f0c5e28e391c2e35e46c38c8107ae064c357806500ce01fc83590091a5a04b48418c6f0aba20cc6b5873f044a12248d3883b107e21bc4798948800b1b1c36789050806157c0a18381017e00141eb8b93160e0e1a002c0bf07021b1c36784030286001457f838783261b34195c6af06470194181c08b20c9083e3028d37065621d45cf895d1385022e2fc812b1d1d001605f8387018e0e2c1c0800501721b1c00c8a6100061b3c48284030abe050c71c8ddd05320a7c73084890fea083c1f08bad0116303c44a830303da2c745b2833105ea0c8c83f85ad0b66173a191c6e70f921322181c89512c612fc3ab89cb195a32a41d48c811966252446d85268117000c00281430abe031c71c829909120064363838107160e1c05f8ddd053e1fd410783e1120a29847308bad184a2d64201883b10de0c8443a83031472) (ReplayFast.packedGroup 6 0x138c28085650b16127450b41c78392071c8ec847c8be325bc6048c908bd719145f790d6837309c413682511b2e2ccc0dc8bae8a3714b428d45bf9f020e0c8528e4e8b67181c02a806106ed0a0e54085b3050636a208cc39702320f0a141ca81133a0a0c50f89f71ad916ce3b986bd19e10ce619c8a810a2e13344ea459f85da167a2d8c31d095e36546f3459f89763d2469d836686c725345c482171bce0d8c18f87008a0f1c1c3ed40958d9a0252264c87f06ed12fe43e8606870f11fc3ba83870dc9122642183c488ff07d43b4823688bb19f44ec4429949a15bc7e58ecd01b223241ce44039a960ed21e4c841131a36c2168c393059f2dfc42042c9935e1abc3d682c3901620da15fc3f5152107e61fa82be822f0b3c16881f915221b3408b41f985860b3c08b81f900e60b247a286cd0851051609a8145050907e616482d10eea07e21c5c867109107e616882c3059e0dc208bc2cf05a20b24161877f022e3fb411c81c7039207140fc8b9686e326bc800883886d7001c6968bdb1a6e17c44ac898b0e2a2702191c77f004f0c8c57e8507004d0c8e3bf832286ab2bf40134117859e0b0c16883550f96045c03986c7057f2a4415f411785a2045c164877f059e26bc403883686ab045c37182c905a2132208bc2c9159a0b4416782c30dca045c35786c704c9045e18485c70efe045c87388330cea207432443098f8e1b9217acd330dc90afe2148dd484f70bbc2d88ab0846b299449341d5889a0c7466141b58f3a09b20bec4bb05ea0d9a04ac6c100d501ce04a807281eb299465940c1853213e407a407380d61b0403940759a5a2df2039c095079201cc1ff83fb077501ce04a837107920134161806b0abe050c357807300ea030452b8a9915221ef41de8bc1178a34846c38ef704e209b40c9823d00ca02dc2188355129e0f7c47a84d503a9030604a86af00e609ea03aca9f04f501ce357809506e20f240398a9f0efa030403a817d016a139411a8da70e1a11e40ec417d812a0dc41e4807300ea0eec3be8a9f0d5e0b0c035855f028633b415f817c80eb0dc41e48073012a2a7c357804d0586050c18480751b663e6c6e981b4861311046ea417d94be0c2203ac4e31fd6041c7c28cea80e71abc1b883c9009a0b0c04a806b0abe050c0398b8d1726385c6908f0d1b9a2c1c5df8193015e0eec7cd807500d233cc3de8a5911da39ec8ad827122ba2b3a039c073036a29940be41b58abe050c1ea8381070639dc1eb86af012a0dc41e4804d058601ac73383bb157639e418f8321241e212c4208f0b1b6201d40da819316023c34562865d159505f62af814300e60f541c0838307ae02541b883c9009a0b0c035859517822efc5e28d211e1a38e46ee8d870aba00640c9803d06d62a646ea844102fa09c433087b9076a04c400b834682fb35ac00a817c86d716545e28d8703262f046e68f0d1a421ef41c588ed22b609c46b5801506d501ce04a837107920b0c035855f11ea100c0398a23145a399c2ca8bc11b9a37bc223c7bd11da2842201c8f5012a0dc41e482c30abe38e45df840280e723d41b883c9058602542af80731e1a2f04201ce67015f29942ca407386e20b0c0a1855f053e08f4150855d11ea02541e4806b088e11242018073015e399a039c1dd03c235ac02682c317822f146908d8704e2064c3dc807312a1100e48788f5012a0dc41e482c300d6157c20183bb14ca16545e08def1b9a1ef46d2444786e20b0c0a1855f053e08f415088f5012a0f24026806b088e0eec53290f717822f146908d87032600ec22e817d002a37bc23ac7bd04e1117616180731e05111e1b882c30286157c14f823d1e9e0a842ae890f1212013404a806b080601fc7cd81e103ba077c6b58f031606483c6d88ab10b722102201c1430abe02541b882c307922424223890f11ea1abc201444780d62a641c58a90880701340358403088234e2201c77f19e623b441b8acb076a3e140f381eb0dce0bda1e4c0951af90dc604a806b0d8a1abc1b843bb95220e9e21d8dd487131cc43194371812a157c13282cf07fe407c52b8a9f15320dc44938bc51b0e207c1c4438b87fe03f44768d4107660ed4034807507020bc42cf8f0a871309941ff82cf00d6050c06080b701fa35047cd80650b9a0c8e319800d06450dc604a901f153e295c13283ff059e157c0a1832d19662efc5e28e171b0e0dc440f83ff00d618cc0328193061203942188e33129e0c3447a91e907850dc62af809504ca0ffc80f8a57153e0b3c1968ce301822a6403581430bf217d400780b906e20194184926a86e317e42fb855f07fe0b3c6598bc314a235e45df8e3917823734786809500d6050c1aa80fd11da0c247c083b3076a01cc03382eb1852495c59980f503be078410482111bda1e9470d43558bf217dc218894f2336495a196c77f016a0f7c195c5f9064717d4013430981fa0e2215fc77d00ca01fc3198f830bee17d4372870912fe274c268867c84f7356c0938dd484cb2a4480f40958d9e000c16482c30d9a1abc36387cb0992171c7698eef012a17e4132401993161fec51f4005931a11fc4e440038d9a1b3c36386af0806157c0a1890500060f545c98b07000a0062107c7bb04f507560338d6a800b1b3c36386af06461abc20189050abe050c00183d517262c1c36386cf000a019400cc19301ca)))) (q (q (q (ReplayFast.packedGroup 6 0x285c14e834d152e2d2466d87d9206637344718770837b1e742af806b0c6602a41fe8c5f0c5616b453382cd105230e46218c371c8206f46ee829d147a120425384c10976131c10589d9142e255c54b86f920651206166879d00d6299c4148c43042e253431980a907fa01941148481099b22347c94481986e377416686330152317c03583fd0abe310c0de80b900ca18ac2d687d30ca5087e2958285102246ec04987290c561724498855f0bfa432c3198c5f015201942d6806b1f0a299c39987110cba0b343ee88f5078a21a4392879d0fa6087c3b78025053a08ec071837d090241142638e0e8903024c498806b078a21a41fe8f8514ce19748dd82cd0fba23d42408221094e130450b8a970fb21482240c55f16522c8c5c88ddd07a2489451e831d0f32430a012c79d102246ec04987290c561724498855f0c66317c05c806b01520ff47c28a670e661c4432e82cd0fba23d40ef81dd004a2d0466a8bc5187a489451e8829208a084c4cc90c30b2e325c4f18799000e1f5454b8269142e03fc40640258f3a024c394862b0b9224c431980a900ca01ac7c2881114ce1c4432e91bb059a1f7447a8b71004a20a46218c37129a377411484c7090100965b8865d2376077440880930e5218ac2e489310abe01ac31980a907fa17f48658c5f00ca16b47c28a670e661c4416687dd11ea4114109848119a233646908dcd0752165c26680250faa1dc44718433212100963ce80b9059a009459789508ee31e743ea8a0b2122255c3e040258fb20092266c0b900d61dc444c8ee5216a1f54012ca97142e133428980ff00491dc65b88c810f3a01ac4a4836710ae22cc77290b505ee1f5400e879904d112060ef855f07fa48942408a3c8edf0f14434855f0c6602a41fe806514ce0b3447a8b4d169638e45a78b711af230dc66b8829244a28f4822876f0442077c240c9992186325c4f689ef181e1dc4130421f8cba024c47a852b050a1f747c291bb0e22204439487330c5616b431980650152317c2fe90cb0b9224c403583c510d21c943e9879d0abe02e41fe8a67059a087c9128a3d0ca612040ef831d037a310c4148b0f029e1e3414e8b4d16e20d7c1b2883b8042226485a421f8f3a20448dd80930e5218ac2e489310abe18cc62f80b900d602a41fe85fd21963e1453387330e22197416687dd19b2335c72083a91bf220a4822821f041a165c14e82a1029e14841208d6a8a431f5484887c10a4226123c6c79909fa1e32329c79d0abe01ac53382cd244a28f43298c43105241144cc90c3192e278c4f787d503562e62329c55f00d6299c51e9225059a390410b86532186278c3cc89ef0faa0a740d582608ca70ff416690451146131c329871506ce215c01090b48fa71e742af806b07fa299c16687511052310c61b8c3b129a06f46ee8a510fa6228c26389cb0dee08a23e9d2250f3a313c64f87d304522ec425391348fa706b40d987d5204e36c2392c52b050a1ca42fe8724837b2b4c72081df063a0a741e8823b03791e366b58dea8ee322640be476f894e130425d84af142e40cc54b46538abe0ff453382cd208a228c26389490e2a321c63d8c7f129a085c6ee8a5104520d9c51e89cb00421bdc42d90b48a57024c32386950c921a3462f862f1a92291c2e585c920de1b92049c65d0ede1dc4049878d0c8e1924295865318be1a9c6a48a471f891e3604987710d4617e4392d0cb0cf1194e2fc90cb0bee191c68088488a57192462f8e0a81271dc43b7865d0e4a1e3432980930a551f064ec85a91b51024e394809319e11e8e18f8ea91582279c370478d8ee21a9c35285f50c8e19243728c5f0df635223b8d0b71b82047c2e5862f0d321a3c474476fa01237040488c5f216e432c32486a30bea18947794725823e432c33790b71e4d1c661ae90c701e51c560ee8d9a81db0e0411e80ed16a11bae1fb8bc117862f147868b6f19021baa386c2f1075d1bae1d7902d12911b6607f900688070bbc07f84030e451b3612087188d9717d434f434384821e8c13642118abe299c366829d053e05243658829042608441b2834316d91b361a18b488d9730e46218c371a4239046ee829d147a077c0ee826b0d8306a476346bb975e2644620465d814e322c32e85c715fa1b9232ec0a70c69194e2e3866b0dca17d435142f58b8e19ac17a4249849221e411f89f3196e2ebc4b28c4085cf34dc7388c0919360b9a0e0cd211b9a28548ad8a1123fa257469b8e71157e32e40e089f309fa09aa311c8a307ee252463e8c871b9a2b4c8fe8f0a8bf7110c6cc458b911634da2b2c42f033d140621781a489470c8418e8998893312a418e85971e960d8223ec79904d9015e23e85a700ad0d5e24c834480af11f421f84e30aca162c3c180a70a0208dc50b873b09460814004805f00ae0d5c361819d18d60764091435789c61e0c0538237142e1cec251820500ae0034004847d086617ec1ab81330339181e45e83810c85162e35e858a8bf71e0418488388b1711f4545843e8acb138c228847308e2140435e87811f3d14062718783014e08e223ec47d0a0230b423890ad185d1406280847d09c62a8c23882390d7a1e0a280c0a70a021af45514501814e11f46168471185e1af43c0447d88fa0afc28086b71545140623e8aa30d7a138c3c180a71456424224ec8e30a4911f68568c2d1ca6) (ReplayFast.packedGroup 6 0x1a5433c43e78a9a10041628d8a86c701ac471812510b22d1c0ce421995123cca059c06b016609e45348219218909e652b806b214229b453087c90af9026e035809b009e0154109836304f20f9c4058a6914c242821f3ca5700d639144248219214220d453687c8843301ac534821886c7084c73485fc84f309e404d808f009e084c240808d08c2009403588a500aa00e403288f507ce194c10f8e451092127442583630cba0f142a6859717862f146bc8b6f1902252429580650452009403588a509021be422f88cf0e4b2a145fc46f98886068232ec8f5127215442cb8bbf17862f146ee8d7916de320451f8a3d1bce0d944a4887511660cce19985b1958621021b1c09b011a013c109865300aa391424e8849043e0f9c047848108c2009403588a500ca23d485085b1034210cc21383c5135e20d43ce866b0f921f2c471859f12921b646a18c870fca0d8a2d8c06b004a120445288f5024a19b434d85b08ca70f9c13c809b011e013c1098481011a1184012806b114a019447a86911f0a202c37387c30cf2039409281230582167c32990a10d36252463e8c8718f634844a682171bba0aac1b382f10cba107c77b8ea08d3701ac471865d953a2e72329c2c10b3e01ac2a8859704222f045df8bc3178a06a46908f0d1c7237746bc8b6f19023c0c1ae8a3f147a089c1b28949051221d445988e304da2f643c58c2b0f7d0f9e04d808f009e084c240802500d6229404688f50e7e1d7c32986911f0a1f0c33c812502460b0484e90a1152a0f9c47185208ca7026c04680250ebe1cfc047804f04261204230806b114a01540288065043e3914329884884f3026c047804f042612040468461004a01ac452805500a201943ee821f1c8a21242fe82790e7e1d7c329c833213a42843358d4f0f921f2c544873d077a27345e18c4910cd17f604d8055009e3914109805100d6492c15e81230f9606841ee8835078a291213cc09b00aa013c3ee8e451092087c0478213011a019424e827910961f742408461004a01ac45288f50a5606842fe841d0a9a165c5df8bc3178a385c6bc8c81044e08a44a4829707aa22d45b7845f86ca0d9c190845f00423a322fec06b114a23d422189390fea1fec2a8859717862f146bc8a51190208a44a488e311a6063467d8e6a8a5701ac452866f0cda20cc2e8877317862dbc29542798136015402787dd1c8a212410f808f042612040468461004a01ac452806511ea428413c81a1024a19b43088a9d11c616c64a48c8718fe085c295ca5112f909e610990a10136023402787dd00aa391424e88491096087c31b808f09021184012806b114a00e403288f50866109c1e285b1135e20d46a787c90f961c444718ec10b3e252436c820b067231f4643831906421e446908f0d042e22fc13c449d80d60b2c16081230f96068441a8427078a26ba240c06b07de102409281a088c3130426390a0867348c43ff409b804a01ac364809b0c92003c015802d00d63184117825f0c8e212434886952196009419c90a103421d7c2638433084e0f144d788350f3a1f244338a6d11c6449a19cd0cb1bca026c324825f045e13040358413001e00443238c610d2a432c03288f50f921f2c53a82d70b322f0c5e28d7916de32041b383651292238c46788491096009403581a1083a0f141908bd916ae0c1c7a4873f0ebe2a2484e409ba196019447a802500d619e43ce8461013602644d8825f114a02e410987c31a9e1f243e5877503421c44240909d07de0ce4295893d093a10741ee88e3238225246f983bc893b1274035452b87de1c4445288f51552130c8628939148a212c22191c1058a44445e08bc3178a34845b78a5119020d9c1b2853312920c7c19088cf1c260bdc00e8ef686730fbc012806b114a10cc21390a1135e238c563859b1e2a3d52109c9110049026e012806b0d92026a059c06b14f229cc5338a7f067225c4862409b88c2432c33c879d00ca23d4012806b0f86353c3e487cb1f0a1c4414287390e5612040d0883707de026c0598433135e10e421390a111c62b1c18e820a8167432c0d083ef00d60b5c1a680b308463ecc47182130a4337cc4a4409b8cf21f0c03588a1114a2a24211809b093b0f144228c748903295c84e4461a19642621a6c02d0ced087e0278055050908660358a7514f625c414142138b2a43dc29f82bc8127108c1ba4025812614ac01285f90d361a5c865867905ea19da108c4c10ba236ec114420b9146131c10c8948837b3024648813116f610244f289e11dca22341c9894918fa3c346e683af142a11844b640e3917627ca012c52b01c642dc0128a471eda1bec66040e39b823f5a012c6e50a560a147c2865d23760b343ee809311ea01ac38888110e521ccc533862b10be18cc2fe85c900ca02a462f90cb12620ff405c855f043e231468e80e3047606f482287510416009414e8213169a2d2c5a7831d17462dc46bc8cd7161e264c1b2835f044228f40a7883a804b3e1432e8751102246ec04987290c561724498855f00d618cc05483fd00ca299c38882cd0fba23d41068025111a0c841b28b6f18fe2f0c4a4859704221f6424e421184761e7403583fd059a08443ea42138abe01ac1fe82cd053a2d345a58b4f16e235e466b8221099a194a105cf850cba1d440358a6723760b343ee84a7098212ec257821313b2)) (q (ReplayFast.packedGroup 6 0xb145df8bc509ca38e46ee8c81053a48944a480f30482234c74e45db82d239a42ed91f50509181621c908c836b007c7da801f0b8a049404989370b4621f4499886911ea084c2ed8605033a216409a815f0d2a004430882c50369184609285db0f961ed433a4605812621f400f81250426066412f86a11f0a1f0c01645db82d239a46f086a104bd17162198fb48b4701ac1f783f71f69007e049893700d6007c1f783fd07ee0494846452b80d63374769401f803e048c012806b0d921f2c016c0931086009476986790d2a1a440ce8833005a1bf42ed44a5952a3e22025c8e31bea252200fc093126624dc423886911ea00940358213003e012c2a782d70b2a2efc5e28e171bba32044a488df11c6234c6078bdb008a1294230c06b05ae153c2ca8bc51902252446988df10822b0c5ec8bcd178629445f18d79177e385c3af84c522be27244e5898d21561884042806f06622b041c083d08097007c1098093126624dc47a8025009642841a68a9d17f10d3603588e3129231f463d8c7f1e1a3774528915d044601ac4718dcd22e6157c3af801922b604c46048bed0c0a18fc3699166844708fc2aa404b8426007c049887d126624dc47a802500d605a473486a1050a428431b875f0092238c4a48c7d18fe37343698a5122e6456c80684c7045e14aa024c7c9153a20d200fc125003e0b0416b81690135007e0928213012624cc49b886911ea0094035801f0e7e1d7c3aa8749031a1ad42a7849d17822efc5e28dcd1bba32044a48cc511b62f6469b8c0f1dca322410d8c97147236ac2248998803f11840928213012624cc49b886911ea0094035834d0136153c024849d17822efc5e18bc51a42373470b8ddd1af22f8c6408949198a236c5ec8c411a6e303c5e68c3117be325c02286210b5a3b4c3ce8d4f0e22012c00f85c521561b740d68a0f100221e411189e5052e08f4585401f803e400a025ca3f147a450c7728c4f133206b47df84a9091a0882022c0450be61c6c3908a3e808b012c02283d6809301ac3e4818d1da613146598b690b5a2f0c5e281ad035635e45f18a511902089c310905b1a32252402485f310a643421a6c1250426024c499893710d223d409a8169216e1a54008834d036b06d43e48678836b157c035849d17822efc5e28d211c72385c64083d51292331446d88410b4619e411e80bf03690d3634a90b7024a10cc1a681a4893b153c7554461824a024c43f802500ca02142178375033e0c2c85b409b88660682049c02500d61b2404d809320a205a4734819d022648ac230809b012641440b4819d024a432c60383ef1cd2184405988f5004a01ac0f8805f03f60b5c7228d4f10661cfc3b988a1098a16645e18bc51af2320456c89490846238c1e28a8488c3024c0b4809b00d6301c0ce84272196084c73487250c220f142d08e251c89024e012806b0d92024a1b1c3d707aa0c848e440938126026c035849d0a560d8c04d8093093a14ac012806b08c2228405988f50d36069442c819d0866109c09a86950cf21e746a787c90e22238c5ca8b468d37026c049849d0a5600940358461114202cc47a80e5023e432c09290b70072068c34d8427129231f463d8f0d1b9a377439283c50abe00644578b9d153a0ed48ad915d0e4f0bbc7534725901626bc308452b8872069486590cd02491186049821321410d8e20483fd024a17f2049c2130136024c3e4846101261f2424e8363016623d4012806b01ca049429586530ee62a542528831118205ec7c28709143d194e20682c50aa216545e28c81114a25244698bc11e1a0d745e18a5116de2efc6ee8d210032130c32987f50df23a7473589c30c3a24942f846f98ea6346c378865d8dee09c2329c40d058a15442ca8bc5190222944a488d317823c341ae8bc314a22efc6ee8d21147a39cc2be8e7121d632e43a989f11a361bc467f452b893a0b14059812506c61544035840d0b2a2f146408bbf1bba2f047868d21023e039404987c911ea009429583c5108a23040bd85db0e121b9c37e8a1f152a03cc41987dd0b7f28f4875857d84821e2c136452b858a02cc092855100d610342ca8bc519022f0c5288d79178234848658039023e42dc07288f5004a24c46918423109645b425288a10ebe13144a4915f1396272446989891ce234dc6478d2d047a0a9c13381ab1a1d129654a8d1e8127127416283630166026c47a802500d6129407290cb024a00e420688e3077a2f045e28bc71a423c3464083b512920bac452861b0c1e0be419b809285f3222c44b88e3076a0ecc8ae8db91a6e34b401082f904e216fc10d87fb03d6265439344a586c61544059809b11ea009403582c5094a14ac4528413077a2efc5e28e171902252466288db0bfa15f45e045fd82d610740cf457d9a420094035809b11ea0f1442286471a3a19dc3ce87c31a9e176c3888011036e04d40ce41b787ae0f541908ea91ce202fc0db452b813601ac69f842f078a067c4629119216d12961b185510166026c47a802500d6103447183bd17822efc5e28f0d1b9a385c6ee8c811292228444b88a5111634fc25283c522ba22bc4228647214a34dc33c86770f3a1f0c6a785db1422285438880111dca34b44b4814f1c9e0ca41eb4363804a01ac10c88a1093a1c940358939080202cc04d88f506c614841f3449d8136048c3e58461833a) (ReplayFast.packedGroup 6 0x44c06082c5098616645e18a511782348437c88a5115e211432382010d463e14405805500be1f0c0848ef715523bfc8064109915e01ac2048a7b058a130c2cc8bc11e1a0d745e18a511a421be46bc865302f623f437e870b1ce208c4647875f010a3d244b78d1a80df007c08f90b70226432c13c90a10e4a030408481e70f92012454e806f02f63e1437e909c83cf109c2af806b120a00140928409219600e407288e30b3631f463d8f0d1b9a37748ae8db9076a456c00c872680df047c85b87250f92012454e806f1f09042600f90cb023e42dc08980c10e4a428413c800500d604942048025114a45b40d1805500a61a8c35386470cde3e141dc8905069a2a74037c9ff0dfe4272002c005087201bc0ff8605219a432a037c00502461812002c21303fe009403580051016086401688a114f608bc07681c10802238c03781230f96414442c88330a9a004439f822308b616440f38bc117862f144ac8f0d14a232044e4894910e223ec084884107022d8418283ae821301ac47d890121ae210457b8b6102120c141da445b898a1dd20f3ca7b03cd088e53d84b912ba079e2c887ed1a3101be002880b005a08bc0e081ff00de079a0ffc125085e42320f3c01f02d20304865819c838305ac21181a280df0014405802d045e07fc076806b081a116c6c58bc314a235e45df8e171c722f046e68f0d1a42088c471821914f600948ae88fb1202132409a90b7002201bc29e81e7095a12e42b081c106fe393c6d88e71197a15964ac91fd141a1e2c4f941c1881a362c5df8e171c722f0478688e314f60ecc1e780470542247c3c982630381158618c91a7079d079e48088fb11c610346c58bc11e1a45745e18a5114f6226c0f38abc8a7b37348ad873f0e8e20cc3ce8a1103821b343c8829e83cf240447d8a7b11c610346c58bc11b9a456c5e18a51177e38e478688a11a32272444d895d108239c45b08305075e0dfc7278da103ce1584120891e80df29ec3af84c51136435c696806f03ba089a264c06b0446240440580ed11c610340ff821914f6007c012819d0d4a0394865866f1dee00e441985790e7e1dd4262915e88b70014405802d045e007c1b4819d0346432c211854d01810da60b4854d02d5088e035880b01da238c20681ff043229ec01288a1003e25240258c7d190e14fc6e683a90b32129c262921301da1e746a790ef105e284411b89df0e7629520ffc01f058a0b5c52192550cde3782076ca850f9220d2002c01f004a01ac534800501ca047c8658113024a048c85b8039081a433421189050a9e030416290f717822efc5e28d211e1a377464080ed0d4e1f747c28a3d0dce15f417c909f152a012c307822281db0014091812500d629a486590cd0846007c089811f216e030487b8bc519022efc6ee8bc11e1a3484162854f120a103401c80e5004a177c30186e50dce03b43ee8a3d0afa07fc84e8223152a0be607990ea844729a487b8bc11e1a34845e382c50a9e2414206804b0c360be20ffc4230a9e01ac48287750ee639cc22d40ed800a432c3018d4f0bbe048c092806b14d24334211801f0226047c85b80c121ee2f0c528802510661cfc3ba8773114213147ea845a81833ea4734805f24550016060819d000a05a2060d08d003e066411780378c923eb2002d08d0846153c0358905085e0fbc534801f004a067442c8135002200142688699099200dc18d8369110a0f5c2d98e170e562efc41990f70f95001609a84230a9e01ac482842f07de29a401286370d2603b4419873f0eea1dcc16588a1098a13546598bbf17862f1471c8e1714a232041eb83d5139203cc0028381070621d442091a710ee116c59c8047018103b6211854f00d6241421783ef14d21e746a787c90f961c4429e88e3058a2f045df804b01da373411186d31c2e225c4458a15142242940ff83d71dca34b44b483291c9d13468f08edf0d3d00de0ce8859211a01ac2178a69004a1a3c34c84c9006e1e746a787c90f961cdc395853d11c642745e08aa91b9a3a044ec40378cea00dc1bb44c989a21f2c41984c90ee9134633c85390f9113264198675106a1cac37e878713a111863af916688b701ac4508a6907de10bc211890508c1080600f802d0d4a1a9c788800e83ff225c2c541b5910a0dd2059cddf09d5024e3718ec8805b007c0af914c803f009403586c9004a01ac059801f11421dcc012806b0166007c45288a1012621f443d909d005a276426884e5036a353c415873d040205a40b281fe8403009403580b3003e2294049887d0d420a14117866f033906d6012806b0166007c45288a1012621ec01689d909ca134443e887f10661a4434e8e69100a080433c90cb011e018a016d09d005a06d4419402d804a01ac059801f1142273c01688a5012621f443f88430f8620ac4c284771d6613240cc86a1045d0ad623b898483ef04942b241b58d223e143848672805b009403580b3003e2284049887b0f922a543b9883108b636a200fc09310fa24cc49b886911ea01ac00f85a3036a084c2ed802d0f3a353c3e487cb0e22238c4a48c7d190e37341d490f700ae47f4119402d83ee084c01641f7812624dc499887d003e084c2ed855f036a168c43f88f500d6047c8658113024642dc046806322da076c0fb87750dca353c84e86e710661f7434886730e160ad42d490f70886))) (q (q (ReplayFast.packedGroup 6 0x304012825f0596458c12d408d806e048c00f802d011a02fe85b800f10b20154353408d811a00b401b852902460014035810902d602fc0d284431c9102fe3e580be821300b401b87cb0246067405fc02904b5023601b87cb0246007c0b4911d20a1012601b87cb024601ac02481691cd2068441a88330ee62aa42d34049806e1f2c02490b702be048c12d80351da5012601b87cb0246007c0ce8049005a1a9c12d80550052003a024c03702461f2c7c280491e8e096a037c2cb0b2d012601b8123003e315201bc01f00de02fc024819d006e097a024c08d003e02fc024811300d629d403780c1004a001445282d7098202142e88bc31af22dbc52881e902121f0c6a78f85005a1a9435386370c8e19ac30187370c021ce400788490022212c915818d0a1a2a243af897c831b130453a82d70ba22f0c5b7836705d60d945e28c8117823734662855109ae1b846048b6103ce34dc0258321060e107422c828a8213009408982d7000a1304042806b009229d406085d1178635e40f488a516de0d941b38bc519022efc71c8bc11a42023408481bf0aa233140c68ef70aba007405d80431d4d0636060804900d6044c53a82d7000a17445e28c81004a22940df8cc5021213040428bc31af207a45288b6f177e37745e08dcd011a02fc0378461031907a63aa81ad045106360358a75004a00144528cc50aa202142608365003e30240c687dd03ce28fc24588752185079e260836506360d9c53a890511fa34dc46d817d05e2216c20e8a0d1d9a1764819839508f616120c6c01f005a1a940c686a6837f007c05f806f10163edc01686a5031b191c3d0410980d601240898a7505ae030400285d1178635e40128085098202fc734802d106648ac39f8e10811b02fc024811300d629d403780c1000a1c446a78109011a39a4845819d005a20cc12f922b0e7e1d142e881db1b9d023608987111a9e042405f804900d629d403780c1000a00940468181898202142e8874903c2373a05fc049022601ac53a806f0182009400288a5026a05a485b816b06d20b141f3801117822efc5e28d211e1a373471c8e17190205ec0c08905120202fc36f8071025e08fc11e818d158232f442089f311b62842097c2c5025e247a0c6c23f047a098c5608d2d1082236c1ae818c80e301c418f81e90bca2b520c6ccbb16fa27cc0ea8a0d12ce2e7a05fc06b02d6001401288a5018201bc024811314ea04d40b490b706d20b141f38bc11a422efc70b8bc519020604480890502f638e46e68011017e1ea43dd821b067232ec69b82a11e9e0a7c4f988db047a28344a88959127902fe035816b000a009445280c100de01240898a75026a05a485b8369058a0f9c5e08d21177e385c5e28c8103022404482817b17862dbc6bc8dcd002202fc11e818d11c6236c86b8e1300e234b20c6c23d048208fc1628a1514221b341248755098230d205fc16b00d6001401288a5018201bc024811314ea04d40b490b706d20b141f38bc11a422efc70b8bc5190206044828e391b9a0a7c43c80bf142a284437b8791067102fe0898169058a01ac024816b07ce2f04690826d14ea03041b48879177e38e409a829f000a0094452806f216e385c5e28c81030224140bd8dcd0022238c46d90d715ee30cc08587ff017e1e441e78ba5141e118c7e7418180d605ec008894907aa0f5c46d83211d523b2469b823d017e1c442a4417b91f6233c4a44113809201bc060802500d60014452801f214229b40c0813502d242dc0af816b002206fc4718113205231444d7855f0c461e740bd4113a142044c0c68ec8837f05ac0af90b7086643ea0c6c9af213a3de4395864709a1044e0358a6d02250606024806b214229b4002802500de0304452801f013606840ce8fad11c6109c323864904be131c3af81810d4e01542ea8de5001e1e746a7802b1a8618044ab838a830301ac536880b1cd2044e482834c8183001403583fd02d61202024c06f0f9203040248a9d1f0a323484e40c18f9201bc012806b000a229400f84130212044c2608085018206fc0c68d1d0cf23b4c3af86490baa1a9c7db8f851cd215442e98181196506fe0358a5714d229ec4058b048183044c3e4810900de001401280850f92063468e86791da61d7c34780c082271f24037811302be05ee0df867882271f24037808c82130b5c162925481830014261806b004a29ec20988a5003e05a485b816b0bae0604888408d833a02346f2406f824a01bc002806b0812432c01c811f216e044c0728025114a007c06082c50212086484f8a690aa22a546c5804b11c62f045df88fd11ee34847868e3906ba0ecc1da8d3705de34b411e82a70186247c10d812f8e3e0a7a084c06f003e432c08f90b7022603041628125000a01ac204803901ca00944528a7b098616645e08bbf178634847868e391bba2dbc52886f906ba0424076855113ba194c48288fd11ee34dc4208b1f18122b0c3fa82410afa0a7451d848d03da04bc042836481db202c0764109821201ac012806f01ca001453d81250812007c865811f216e044c06082c5098616645e18a511782348437c8bc519023c3445288e31dee25241d983b511720bac0bd880b1f6e1a9410086030baa19bc3728a19106505ee0358a7b1552403439f909c821301ac012806f01ca001453d81250812007c865811f216e) (ReplayFast.packedGroup 6 0x6fc29d41cb84920734265843f04563d7408a83e9045a35640e5422d9eba07342658a9108e23a5c11687751d0908b6158822d106d08ae21f81cd099616ac08a8a908403045410041cb855a072c0b04201953a08047c587750f8a20e2100c1cd1ec214a42b48690839b08040e681150ac614143578740840304541008e6904562a4412b86ad208d095e08a82011cd2203c1158a9112062a8c52b85171f161b9c3ba81cd0a2a158c27983ef087210cc2d4842711461aa44a48c7d190e31ec63f8d211e1a373410b917304de0194053825f1eaa249412b8db105661b840ed850684df1aa48ae8237047206740ed81f1034e0394865807b1ea21ef46cb826e845707342b1822b0a0a0aca115c1cd0ac60abc2d5822b03450abe10081150eea2024734843f10721ab46a742018ac608040e6c505022a1dd408a86cf055e0732364cd4f10650abe7c582af0d910736367815b04be05842b182b903ea1b5c11c81cd0dc91b5e08a85a5106d1b3e08a85630d9e3e2c51482b88d9f045437186cf0d3a2a42367c1150c451b260ad816104be073411846c59d962b7a35bc6a91cf6221c50a46b59f9e0d92359c17912564122355c8f5120a39f2354c8ed11c601aa03ac075072506fe3728775037d1a7636386af1a9e391a34dc8a321e11a563b08a1d18391a460f980d785720af406b82588c8333fc13682710482190201dc225045200ec0f7454186fe15041ea468f92e2369a33ac32111220d9225ac2e50ba1052e25a84050b32052c7a84653885634e449487eb125518fe21b8fc0824f375409384308c471abc32f41bd94b606f217cca6105f118465ff86d68c1f2ff436b460397ee1b5a300cbfb0dad044e00281128b131b3c6be45878b0e11542c445e591462e5213bca5904ed0dae52c836a8003000468145e19bfe2a622edc04d1831175e1f88fc88ba729b4689423394b208ca2d9ca591b09169e1f8921e83030b2c0c0449987f212622d1c4090e310d8e1f88362809729d402542e987e20ba22c5ca5922cd1616204907c8af30b04781427b85aa3e8203ec07d04f515862288b8a8ab7225483f4343887a45ba038c14f00e10b1e16383428ab31cac7674549920a36ca29ec0fd1c410d76204835c8a631b146934127824e358a28cca5b1899143652d8cc48a0f1fdc2f0407b8ab601ea271c759208912462488b0c81070b54041434187f20d0226ec2d31005134648286f2877f1fac1df44c985be276a25cca5d1e3912be16c8fe0894b43bc7f5422394f6088a09dcd590275122e4d7911e890326bc726447592723c6a055c41b015511be21190fc88b7311c035418794de061a1ecc2051ba90eee1fa83ba822b081408a4005812a0012102c6cf0409078e0f18840821300d408443c191ea241c1c5c3971bd10a9623783c281db0c6c48280ec806b092401a42798f0220da111ca7f0f02088a131c41d1fdd092600280a68447295c53f8f651ae220da002c6bd0d7e1acc00241138d5201aa01ac035021310dc0848e270306065c54f40358226138c0848413040a1e041318a7504f2009447082dd04460a945e28c81006a25244828a89058500d613c80250212081435f8781049235dc2fc85f5122a37840ce817f006a42da152c4e314ea1e04253859107ce153c544865e84f3044c131820502120a9413c86ad024a0b740ce8519069b413c271854f0f0229d420984a70b222efc71c86b3069a417c8728f8284f309e411143698a9a164213cc2dd04f2044c271826314ea08140848413094e153c2c88bbf1c721ab43e186b3024a06741a6c78109ba138c82f82c50ffa43e40f381d9212909e6102827885bb10747f78e8b034509e6356821884c70b740894249914a3e0a111d0350225084e4f981d19ce232e2089c1d10226081635b80928227074408984370212065c6ea41e78a9a055415041d183a21e0411b823903ce246c38389a883cf1e0411c81a7046e076c089805703a2042420989a303ce081482785070431081653a82c50aa20ef45e08bbf178a348471c8c81040a039423a8124840b06740d28135083a0a8448287fd1292238401241e7914a11b477080350e16017c39c81d908a20812089c1130f0208dc0f8891503ce07fe21b81a483cf044c3c08239046e07c448a81e703e224543598de083cf319c01a846c839f2a244078836837f073c11c411383ce044c23881be822705840e8811303e2003c088819c83cf04740f381fe8403141415d41ff80d610dc3558fb48397072c6b741e78d6e378205ec27104d602f412841d19b3223c44d2876c837f42b411c418d885e467a084c9b1085e042427283c0822735bc11b877b03b104264d8850081db23d44818fe50bb1030654b877319d902fe7c08d4b19fd024e3618024811b01b40a781dd063e2b22024c40908060d742e14037835609c2016c559095e077c1ec402580d600943648004803f25d41414005803e00dc0918049101600b405f8005006e1f2c024880b106620d44d787450e7e03b4035821914da048c0608025011a069c0e28029010a41440ce82cb06d214c2046c049006e1f2c405802d0246023412d80370f9601244058833003e05a4353872b0dc9023601b81230125012601b87cb024601240468f851cd2042400581d104b5042601b8123003e315401b812310b201940248529011a39a42a884a50f96)) (q (ReplayFast.packedGroup 6 0xdac1b3811506c901267c684f50eca0c22016c09300620ac4204800b01420b0401281050f7a1aa4016807714da015c63e8d211e1a2fcc6e68ef719fe0a9c1d9915b088e032c45d8669072601245ea8b7c80ef00b41588205084e00c4551807719d5015e0b5842701261aa40188409114629b44a488f52122068c62f809101aa034c35185d91bd217dc7e6402d81261aa401880a100160b0401287bd056210242018105017e00b45c18b871e1a2e145b78b4318fa331c153820500ae131c4518a6d032a0f6c4a4806d1635015e0828aa319d6015c405402d8562081404980310562102435480a122ba002c16080250f7a100c0168d2d029e041473d80bf071e157c1648aa300ae34221c7c09300620ac4204800b01420b044d7880b19d6131c4518dc30e2900b615880a10062024c012800b07ea0fc408286a9076a0bc46dc8d3705821ef405f8e7b173e32ec86b802d14ae296c536880b19d500b644682c1020a1aa43de83f1017e252463e8c871a4237340168ef7088e264c4f942ad820603c469640a19b8a10fc050820505590c4640b839a855b2a8c80f40a1804a024c6e2843f11ca109c1f780310016131c45182ad203e028452b89af120a166c63e8c8718f631fc10b8ad31bba2944188855f07c60e3c09a8e7707ae0f5473c82c9063e0e0490789252396257410e8464871f157c482838e87c7157c48288a300ca317c1b383651eaa1a6c05c82f1063e483c8a89027052215521c7c81f1b8a0fbc0ce8afd1d4a0c242fc85430c620bc42d6855a8623371480f85a1004a05a473483110736003c2fc8e04855b0ab46e24031887202a4018918a851b1284441834a80630a340188604851b002405484392122070401992570bee18ba049c4330909015e02b86c31f0a20141e2877d0e0a1c0c3158da9051a041a02bc4b10f7a015c3618aa280af295c1fe88e501d61f7448288a3154e168c4a48e69071e015a03bd09102d6068c62f80d300ee159c1f184930b5501de848816b0346317c06980d5012201dc2ec8e310d4501de34b893101263e1440f8076890b42447dc811d1d3112062fc82028377223444c8840825b048c0d2404f87ea0ac4027812d022602a2096c1130a4a1ab43e58389078a06ec09643c595461df441c4389935e1f7a1b8c5531a690dae25d901a809f013c21981210349013e02781230d5a0ac208ac2f11f9d013e089804f022a069421f836b153a26bc35681ba86d73a7c1848765071220da157c11b21f2067208acaa302261df441c883706121cc46bb404f8872069409186ad0775002e027811500160ac202bc3f10abe489451e841f131226344f0895b1ce21adc727400b80ae002c10289af0d5a1292124c205135d02661e283928017015c00582af135e202c19e400b822a002c12481a28017045485b815f225a00bc0058057022a169404c820510161dfc41b40998d7e0092005c115216e02640b2837106d6002c0278561239a115429d43b185de0d821b8c057040a0dc4873876906110dae02b811508660814240427d890a043650a8a1112ba25647388e4f047e13dc14f40878b5e3c5a02bc00b009e045402b8005040a029c3bf836b04fa00942e28087084e24ec0d140878812009447088a3014e29b42af8905129231f46438f0d042e2b4c086853d1cf63e04164814f0292021c1e883b1063a483a043c0251e1a39ec248800706322b840438f5489233c3489442c9881229b447088a3120a25246438ad318fa0f541eb8e7904ae0c7c7e783190b723c5a086c9050812228c09a90b707aa0f5c12b8e7700220e0418f810d000e2b84043427d822a001405382050efe0dac005804f00ae1ab413e81bb05910dae08a84df087233d2164c115086604940d241bb87fa228c4818a6d0d52252463e8c8718f631fc5fa8ddd14a206ea13ec115084e3fca0ddcad30ffa157c0aa8153244a409c00c8a3d1fb20f5473c898913c637441c081bb0d123ad471a836b0b763c5a0ddc381241e181c7d18beb089e2ebc25e81bb08c9002e08a800b087e08141644185914627c465b8c2918822ebc4af85bb0b09002e29484cb009e145c80a81150b3a148c7b08a7d0016158c08990528017029c248827d0012002c0cf81852121132e02784cb202d158e02783f5840a0fd228bc04f022a2bbc265c2bf0963081454e4159853a0a8411e815887d30e441e2cb7f19790b2682980050d5a2ef2158c2bf18e10abe08a82ad840a10fa13acd590c61097e463869e84af0e0c47d83d4845704f409b8d2c822b162408a41cd9d9a03641f24115822a0b220e5c837037f201c6bd41158d5e02540278073022a07e436381bf159a19240b881cb0d460a1441590828397013c039809503f21b1c0df8acd0c9217d43128d4f0ce506fe3bf86330bea17e46a7817f0bce1c2c31a4115809e01cc0fc86c7096102c671e83c4809f045412f81cb04ae08ac0df81cd099609d40fa847f10123da40278acd0d8e1abc1f585f50d41013e0588e37009e48aa13ac22b022a06fc0e5869c84df1e74419425f83960734265825f046e08e40fa81f318ba115a12fc1bf012a02d212bc1bf0f5a34ac8e181cd09963a140e48257022a3e2a12bc2751d0908b66db920c845704540df81cb04032a4431141cb8f5a06fe08a81cb037e060a0e5c433037f073426581cb070e0734265847f0402) (ReplayFast.packedGroup 6 0x4dc1c988bb14da20f47ba8a12826f1aa41d98a11072649a4071404384da09c477b91528003013403982d514b6131c76086a9119e0a641b3800116022c945e08ca319a2075473a81370086106c1e1837d1cb611ec1648b431992417413b8ff9140637244da87f5146d0b2616a80830bb5000646786a9009a105469084d719fe04c46048b7b16ba39c41c68001064a2b9c1a382f3173d0a665b68b711a42135c6548cff02623a742e983251ce102ae26382d5082a298414c89490a1a1aa4055836516de2f0c73a856d0a260b22055c2d5098e1aa41718cd9199632b4760831b015639d45e08bc304ee34845b78a0312ba020c1b3830716ae2f644c48325147215146da42e3842e0ea41b28e75063602ae2b680ab059309643a0429998fa321c690821707520d9473a831b0ada1d0411d8259015603e413642879a9e1d947bd420d91ee23f4738400380063a0c164906c800733c4012806b0dc61a8c34f8f85102246ec171800302ee17fc42f800e841311442298a5513fa232442383ed00a60d220bec7910f26283c69e826a802b15345288be307fa16845608be11a5a2d7c00a86df0aba090414f82990fba1f8c3f987910f12076c2c78bc1178a34846c3826b04da07540d58209041a00942668367020a15a42f98307150a213c42d86211a360ca420385f51ad100562a68a511af20ff42d08015053e0a643ee81e112a235ac2c78bc1178a34846c3826b03aa1e743dd87af0f721bc437480251a361ff45408d11106100562a683fd0b4234b42c78bbf178a385c640801521ae0f5c1ea8ea9116a25240028a5714fe29d453d8a6906520a1c35687de802b0ff42a6858f178a361c0ea8bbf1c2e2f04786823f0b4234b45be817d0b460c741a889550356005456e88df076a1bac4ab896712c2041453482828b470d841788cc28b430c7c036836483ab01fc026819282fb0d940be831d1c9d0056260854d07fa163c5e1823f047a01b46968ac116fa0754661895506a22b744b586e112a20054150459b853e0a640f087fe879b2a144fa84071a4a292c4d6877c8493241448388f5049208142ce83cd0d8e2414483880b11ea00148428d4f1d061b2a1e6c5a1001623d448389050492166c102859d00fe0ff4026814303262c0c5b78d7915fe38e45808d21120223ec53684c711463b04155836506ce0f3418f8ef7067245fc17b45a1920e24141248205101616843e48831000a207a2d0c8f5120e241412482050d8e16764058025106e20d42ce8d7b0ab21cb44fa8d248b3b1bec3ed80248b37002c12489050ae2166a124c9050491166e4828907102e23d43558e4b0b0a372c00681751ea60aea2c2c2b90a22035a255c77d15461f2c41c43cf954648da194c205000a1df215ac41304210a4e21c85aa850f2a046764015800a1c4c143871f052612dc11f823d0ff21fa414887fb0e3a1f7438883cf063616145e18d790652005425384c1098a02a43be8a89096220c46d3810706ee218415a8d7a802b089c1128015007a2552194c31d09560ca41138225002a1b1404445859b1635ec5428d310efa29ec65943cf896e009436d87110b3a166c7278db1079e2dec6498e17177e362c2c2459d89562bb45df858e896f06ac25b82251b76163a2cdc0250dbe1b6c3888e4f1b622dec65e8c9301c615a42c2cd7b0b0a2a143be8d308b0b29ec2628cb317822efc5e18f0d1c2e294466189c5020a34bc4b745698f7a29d46c588e116a9159e35481050f7a34847868dcd04e209b41da8447142a1e6437b8e571b223b8a2b1ca990f3635ec7f5456189f2031c6cb437b8b6e0dea2adca9f1f1d15563de82db04e110ee21d90be80fb040c03e455381fe052a2a5ca3d10e228ea0dac0230b990026004830b036a495a29dc0a9084612c46c6819f0b92432c19b90128a53048c0ce45239526389a28dca9315c9145e2158dd68123024427bc20519bd139e48383d489bf02a45f481f6899723fc47c8e708123162404844bd889a152c4f88a388977146c54184970d1d12468628a81214d119601580ac862718cc067c6350bee132c4a740918e7e1d6c04880cf0eb61cfc189820507c703240934313922a0c4a1a7c41308021192189c42f015234fc319819f0bee0c4c85b40cf840a033a048c0911e69033e39f875d0eb601dc1f1849109760d3c39f875d0eb601dc1f18491004612ec2fc800f019e032425e8589087a068a265cabb1256219492b44bd8eb612f225dc633097612f60648589015112ee6ea8589033512c60548634894b12ac8f54465815234fa1a7c3db0e7e1d743ad84110f6201dc172834f1b4e11946d4434f8d52255c50a84351b3a332c1a7892a88cb1d743ad85f70bea1192248c3db00ee1d6c3ae873f0b1208142488a93094a10462fa85f7086a339c34784111505129601186330c5602a4252897312e21772252ca93094912462c4875b0eba081441280770e7e1aa424880a9080a032425a8bc11b9a28544ab84a59b4e139c6d444a1820644a2248c0770d5216243ad875d040a008c85b88250e7e18cc0cf85f50bee0fbc21e80c9096a2f046e68a1512ae369c6d48465892e19f421a43e394d629fc21a43db840a01aa1c7c62b10be314c1f591bb050a19ac164c66d0315081e006815b040d0ac662f8f36805300a43874115911a192a03bc2050eba2a842c48c7080af))))) (q (q (q (q (ReplayFast.packedGroup 6 0x353c388824c899f0a0c4198ccf1f15081e141877d033a3e0c2e386710da1074e14190db083a059c3e585290da2317c1298ab703a614d470e8455040d125614180a709290f3e14183ce893f1abc143449585060e643be8f830b8e498c235c98308d5120e14190da850f0a0c0bc83db0efa39a401489310b920a1c1c7868d21a500a6141877d0d4a1a9c3238e0b0c9217d42fb85f90baa353c3728849001e25dc01440d7850601ac06b86a705760af432385f50bf2143c101849f09a111de0b181a288eb0834647447393ca08fc2ab905d09fe2d0c66c8ef704ce00646b5446f82a234b222bc12308dd1066092846e813322ec04c440f9b7234da204c4ad0a8e16421ccc79b1a9e3faa1c6c0c7166d071e40781c686932c840f7416d8ada05b40bc874105762a9c40b42f3899e136c22b42cf91f6240442042c9859e0e42141c00500d509f64cd89c2803f01ac209892100de1544141801f04f901be260806e84fb15d413e42b195121a2a061ca95181902ee06180bb07650a6638b8a3e84ff3d3c13f837084fb355c4fb857a84c716146de42099cd21e5a0fec31d1ee106f60de8d4f09c22a8c3b38671012a1d3431541bd89c22a8c6a787670f861f2400081fd1b4d063e35483b4810300043e5804d00d6063c4518080831f00040de87cb009a0004040c0810d5e063a040c00b1a9e0194040881f0d5e0a620c7c00b0f960b5417587c30f923e140c78177026a05c4007819306162c0435491b2837b1f2c00582d505d61f0c03f84c706ce2dcc58386af03aa3e1409a818f812a353c699866b050d00ae213802a814b1f240008d4f0e221f2c3ce806b058a063c01280a508de06f420e802b83420694015893e83fb11dc4318984814b1e743e587c91a9e1c44000818f05d607f4162806b08de029410c85d10d52228c5e1841d16de069403283aa83fb0094162806b04c611bc35481bd0149063e3e587c91a9e1c443e1879d00ce1dd403580050d5e0a642fa8f85159a05c43504067809a0b140c7821900ce0ef20c7c04d05b613142cc806797822f146908d87008604f4033819281af23d448184950d4902ae53a84c51cea2f045e28dcd190228548b9915b12b204c4119820d031d0296162802500d629d4237821911463b545e08bbf178a373471c8c811292456c50888f911fe1b34342868104f900063e187c90f96353c3ce80011f16029406b80ab0016035c16a856d0e2201ac15e82bb03fa08ec72d840f0d5203e41368b411686320466480950712345452d91fd046623f40c7c8891291035e0b384270341029600087cb014a0b5c16d802502ce067408980a6814b1f2c3e48539014902ae3578178814b1f0c0008f8b0f96353c05281f50156387415c850501ad02ae23381f50eea11c474240a5814a353c35780ab0832046404a881f01460a62055c0a50002025403f81790f863e2c6a787110f921f2c3ce806b1a6617d43248e830d4e11d445188f51262212c05541378d5234847868dcd04da0ecc50887990ac1029603587c90f8600047c587cb1a9e1e7401280a502ce11bc0d0819d083a1aa409b818f056215fc15d86d5057a037c0fa81fd0cee182c22b85c91aaa0822158ca750e22240c1268d8b0ba207d46c1424d97822f146908dcd190214645088a1522e625244f281bb111a226459c8ee50dee02f209bc11318bd00063e58001049a0b1409b424d804a109c16441378002029401287cb0f92353c3ce8137049a0ac4179834902261f7a1a4c7c90d5201ac53a80250f961e74544882f1daa2f045e18bc51b9a2dbc6408a1502260d2449f8373833236321a4ca750d52044c3ce8a8909863b54451895d033a2f045df894900ca029c6e68e3911f223fc34286810d360d9408684830af10bce00082e3804a0b2608991768563009420e8d0b07860e64328867702260a2e62f85cb127e067a126c06b14ea009438883bd0aa21ff4481814517822efc5e18bc5130e37346ee8a511902146451e89e3037a1074685828b1fde0f0c23984670732093446d8a0305623a743ab8d1a85631d9c4ec424d80d629d450a8949000a26cc15841bd920629d42a887fd077a2efc6ee8a3d13c627945e08dcd0a3238e469081450d52012c1538a15114606ec4468899037a39c437b89691c9e09c424680ff05420544560414594ea0ef42a887fd120633345df4137800211ba052c3ef004a01ac0d0846f034a057484b84090cee0f0c1cc865080031f246a787110f861e7403581371a422d0c5e08cc9014a00042078e5b08f60dcc12689471bd900063e587c9026e2d046c38d21178202940058c81167e2dbc02681171a9e1c443e1879d00d6025440f86af0bea0a6403282c91f0a064c52d8135028a1a9c3508e550c6e23d449880a3098e228c4a4884b00020d92164c00b012a17d408b856f135e201c49c8a5318ee04d40ea40a58f96013408b87c900d6105c1de80a4826f1f2c02681170f92353c38887c30f3a01ac09b8417000a1abc052881f0bea0a647c283bd00ca2f146c38193026a04f43508043159902966a7880700d6105c3e480050d5e207c2fa82991272019463b86a70d3e04d474180a503250a662fa90090c6209de2e48930826f045c026826d047a3bdc1388cff0016010c0d681ab027a019c0988c0916f632ec6488b9f08f6396c20786a903262c047868dcd0766) (ReplayFast.packedGroup 6 0x30e14180970bf205dc061828484ef0f6c3e5883284c30a0c680425d87b60a0c19a425b87b6115c3e586af049f0f6c27f421587b61f2c1418049040e20b47c585c7042a0f6c267421985060f6c40f42159dde025c31a420785060f6c3e5832e83ef0a0c1ed800300d607b64078f8b15521f3a0e9c283037b207c72341758bf205d4142418b900e1a1a0aec283016a0f6c3bf87cb10660f7c31a87312041054614180a7024606740ae893f038a096a094c2830b9604a4295412f859a0b4c00541198c8e348c35240e18866120a061c2831e3d00a614180250cf219dc2e385cb0b9224c403980c2803f0a0c323864901463522001c029003e0f6c6a7800305063454399873115461f0c3e4877d0c56285c6d485c909b100d60548d768007007c3ce800300d62414200854f006a009407081550ffa0f6c6a787cb0f921c441628145077a2f045df8d211b9a38e470b851903ce46047a784e707ae123402388751332325c64e8b77000e2c7c1c8872303d9038601a802500d629a4001854f0802007c3ce890507b6353c3e587c9092a1c4440482d70b2a2f045df8dcd1c2e1464070824d02a6236c14190db0efa04641b981608233125407084c1000601ac20082d70b2a2f0c5b78207023201942668d368233125407084c1000601ac20082d70b2a2f0c6bc8283040e019462f80b91a5a06a4110887901ff076c88640e185061df4054905f040d00d6357800300e6007c1ed80351a9d030e8dd83eb05e900d6141876b0bea0e3a00fc28307b60f1400f802501861ff400181550abe01ac482840114d200d416580ff01c201bc5df8e391c2e377446b81e706e2054c27383d704ae489474a80c70f32078419084a304c2325c6128b31000e303c4f8824f11b6154a070c0ff006a030c1ed801f004a000c14180a91aee177c08c812301c10466165806b14d210043fe81550abe241487b8bbf1c72385c5fa8ddd03ce157427383d70d1248940ef81dd0c0e21d492840e185061df40548d7701c2067207fc0c3006a0b2c0358a690006100400f80250ffa05542af890501fe01bc5df8e391c2e377446b81e709ce0f5c9128e9509f2031c0f084a31176325c5bb839081ff007c092828307b61df405481f71aee038602d80e0806b030c14183db0efa007c012800300d6248401a80a710660a8c07f8443034a068c096834d027503fe141877d106635141ef40c385060f6c3be801f000601ac1e790db10663e2c2e384b10886396200fc6af05060f6c3be800300e6391a001c3db003e0a0c00183888057433c6588d468007000c00f828307b61df41e28d4f0c5a00ac000400387b60a0c00f800b0d5e030c6a785f5042a000a061c3010186007c00580ff07b60a0c25590cf196209da07fc2830d5e062a061c3db003e2a8c141877d09c210840de8a1721461ddc842402987b6086200fc3db043201ac53480c30aa200a401287fd12060f6c07f8119076e007c5df8ddd147e261c1418d0d152a24843be8a171b5216344ba825c82330f6c3e48283024a10740978d010c1a3b4c296828b062e046207fc02901fe048c0e940ff80520a541db86a900d61034012890301861ff4534855105060b141de804b17822efc7868dcd1c722fd46ee9173147a27844f2811503762fbc5bf9181072605441d983af0bbe19fc07f82ed0af23b820a8cb7f0c860e4c34483b302a23dba0e9c029052a0edc354806b081a009448180c30ffa29a42a8828307b61df414382cb00de012c5e08bbf111a3c3471c8ddd147a28fc4f089e513c604540dd8aaf16fe074c62f80b9049e0e4c14e83af05da09820e9c28303a50ede14183db0efa02a42684295805201ac14183db0efa030c01a812f052a01ac5348551004a240c3fe841300de2efc6ee8a3d13ca278451f8bc519022f0c5b78d7917823734260841d050614140328c5f01723fe438b83b7129221ac44c81151dca086c6fb43b780d625141db81188a0b107409282831e750a5620e8125050645ac096412f85060f6c3be84de80531abc14183db0efa00a43e48a95052900a6180806b082e030c08b8a690aa21aa42ca8bc1178a3c346e68d870052141407283b506ba0bb417785131dde04bc446835b032608ac6488d3713c2146450687bb12d904be3548417022e1544534859517823c341da82ef06ba2f146408d87177e38e4690804b0a1a23f44208d370456064c0348ac1047a0a9c097821a8a270a0c2fc81771482085610a89308a0b01ac20b80c314d20a0c1ed80a5031500a603584170186045c2a88a69060216545e28d87177e377471c8bc11b9a3c3469086a905060f6c3be8505009a45cc1da83b30a2600a4025885104ee028c6ac80b90c9214a44198d331a9d14a63ee8f85147a28fc37389e113ca1aec5bc839284ef0a0c1ed8f8304ee14a2014c0c307b614140268283022e01ac47a88f711fa14a403280b5014635640c980b9005204f43ee853516f20e4c225823f053a099c0d48ab88a6b30a417e8c408a530a0c804451387b6030c05284fe8a0b0a0c3be80cd0f963bbc27fc28320d50c06357828307b6170418044db884e0a0c6eb914b025913465f4853a893f452c0d2428782460a0c3c180a703a72fa40ce40c3850601ac14383db0efa0f3c24f81670186073c86d8a7512060fbc211841d0d5212540e982d70ba2081c0cd84cf0f3a)) (q (ReplayFast.packedGroup 6 0xf6c1418001004a01cc91b882f00d6191c33580b081030f6c0338001004a01cc7348283246e002c00f807f0006131c027806b11460b545368ec1049210540ba81ed244e00ac3ce8d4f0f861c442fa90411f521a7c05684650c6e191c0088cdb06fa0e7c27980810642035c46d88cf1ce23b94051813081af01ac0018a6d003e019c027802500160b540008249082a1792051c01f000601ac4518025082a019c00584c700fe000402782d50492020453688db119e3f3c754895d0356039c1218adb02fa302a040c36521720f4a015c3db03a5000604083db00021f240338a9d003e002c012804f0506028c498802b04c1028e04083db00ce007c0058025009e0a0c051800107b61f241418067153a42ca045c3db0f92019c54e808a8103000403385268003019c005801f004a013c14183db0002202c49c808103da028e8678cb1201102061ed828300ce26bc91b880b00d6009400f841500060204045c21910610006033800b004a007c03f8003098e013c03588a305aa29b47608415000203e4354900717020bc4045824f012e04c43e8820d1f36398c4a4408b809e0004354802501f201ac0018a6d00ce002c00f807f098e105445182d507b60a0c91b8e690ada05b4104823b03b6022c47a894918fa321c690894d04da089c39f826e81170f6c7348179023201ac0338003050648dc0b6850f0ada002c012801f00fe105406b83ed0636082a000c3db050605dc4028d4f2106007c14183db02ee207c04587dd0002019c20d806b000629b4005802500fe1054451804f0146081c12d812b1ab200e42fc80530d461764766863706fa14fc573821f042a23f44c4842d1291096e14183db1b1e05da10fc8f70a1a27847364215809e019c0058003004a0b54035801f1146131c03f8a6d049e35ac7608c0916ce013420a8d3705ee25641b38eb716e62cfc5818b2b04ce415c0ea42078146013c0128001009a019c035800314da002c16a809681470a0c1ed8177103e022c7c285c7100a353c033806b0002106c46d86731da618dc349812b0072014c2ec837d1282028a0bbc00105060f6c0bb89310b92207c045820702563c6410f40a380d6009400f841500ce002c03f804f15ce000c16a88a3098e29b4127804d1d820a0c4678473042a3a746048bad026235ac5b38d3717b60d1c2f6825b04ba2cfc66980a284bb019c0058003003e131c03588a314a2306c19285d284b701ac0018a6d00ce002c012801f00fe131c20a88a3009e0b540ea827b1606282475b424f8556364c82d421584821fd477b87a913c63012103c06b004a007c20a806707b6000c0408ed282ef08640bb81ed82ea0a0c0958d591cfd05de1ed800100ce01ac012801f082a000c04088328003007c033800b004a0f6c2b6820902ea01440958465000237920bac3db05060c0a00fc28307b6207c00f4151860a222451a401f85060f6c00f81511a9e20142fa8d3318ee05d4014922d218905d6141867104e9054600f828307b605448338f8482df23f44a440a384ce0a3c148841e80eb08fc11e8074812f3bdc69e917280cf009402780a3012e05bc867817519620f6c033817505063e142e388051a9e2b34324867282eb0f6c03382831f0a171c7f1416f812e019c1ed82831f0a207c09585f91ed9025e14183db1b1e019e1ed8283103e028c0278025012e0134035841705b6000c53d828307b605443ce8d4f0f921c442fa8ed500ce18cc5e28065159a361c0c981350d41028e1ed8283103e0a0c1ed801f014620147c28d4f20cd028e051801f05060f6c0a88d4f0ce217d413a8d3282a30f6c41940a3812e01ac0128417009e000c53d828307b6093c3ce8d4f0f921c442fa806707bd025e1ed8283103e0a0c1ed80970146353c33785f523ee3564319412d91ea2522091c3db1cd20a0c0ba409787b639a40358025082e013c16d80030506025c45184c30146353c3e187c90bea18cc76a806517822f0c7868b6f06ce0bac0008445099a3d54091812d244e05440b780f90d522b2a0b7c3db0a1200020a8c647125a1a7a096c3db1cd2013c1418983159a05bc9254123800601ac1ed80a30f922aa432f40a387b6391a04bc3db0506007c1278d4f23ee05bc1f580a31b19013e02781230d5e025a094cd7916de08841b2836b0c2d025e14183db103e013c1418eef0bf20f6c13b8f6d1f09013e1ed87cb0506081c04b821504b6136c0278049105a133a04bc3db0f960a0c74f820707b61f2c141817704ba0f6c12d80970f960a0c001806b155204a42218dd7025a16d462f4129842a081c0f682a307b6096c04b87cb0506054416581d7025219e449f819d18be037c297828084bb0f6c10387cb0506000c0358e49155205da12dc6af042907b610383db0506000c03581ed0091085610383db0f960a0c6678f8483af01ac209800314f6228c2a889030a42249a0aec6290339030e10c883281170f6c141808b0c65025e1ed8283042a05741c4825b02463bbc03980970d5e075c061425b82ba0f6c1418389042a097412d86af08ad096e039804e82bb0a0c103815d02463bbc04b86af03af0a0c1ed8f850bf2207c2e3863082bb081c3ee815d042a0b2c001806b14f60f6c3e5828304b615342008cb3177e38e414388d704761abc05482af050211c40eb8ffd104d0a1e1ed802500e6202a0bbc80719d1) (ReplayFast.packedGroup 6 0xb140aa81450aba0a7c8138ca5036e3b5c012801d00362baa026c06b003e10040018013114629ec00089070a9e130c0278591178a32044a488db02f62f0c5288bbf1bba38e4554828307b6092c72f83bf058a05542ae841f0eae162a009c01f0a9e01ac200800314f60004483804f07b6004c3e4804d010216445df8bc51c72385c6ee8c8101e602243fe82c502aa15741b88e951ce6095c0e889f081130f6c00987c90506022419740a3844a03fc13340898146039402780290026022416b801f00d610040018a7b0a9e0f6c3e4804d010216445e28c81177e37745e08f0d1a42000448387dd1f163a5437382f90f1611f2051c02900260f6c3e48283015238a2044c3db0f920a0c054877f1f8d02060148046809b0a0c01480a907b6000c25384c50efe08dc41981db0fba011c7e3800300d629ec00f8001009e0b140f38e3b21ed011e14180a9024a1402009c283005202a400f854f00d610040018a7b0002241c02783db155201342c88bc1177e373471c8e171bba004c3ce87c30a32051c3fe82c502aa05140f38e7307ae26340238331021a2d8c46d8c0e8027007c0358401000629ec2a7804f050600a40548aa9009a16445e18d79177e377470b8e3917823484000890707b6092c72f83bf058a0554040814503ce157400c902723023a5473983d7085e26340ee8dc91ad627848d380131aba329417f8aea809b0a0c1ed8003094e13143bf8e5f106e08dc39a8d4e803f0f6c141801f07120a0c00f83db009a2a143ef406787b62a143e48283103e437c31a4061824a1ac2026c00300d629ec0148001009e013416280611146104c76a8bc1177e2f146908f0d1b9a38e464080670d52456c4a486850d0223e404480e521960d741da83b30072132c17780b100ea2c447718266811301ac0308413009a000c53d802905060f6c052808900d60184209804f009a0b140018ed5178a320453d88a300ce1aa44a488f500021a043428bc316de2efc71c8bc11e1a130c014801f015a1b6405180b1075e0d841be831b07d902c6000804f00d60bb4178857909960a6a056c2831035019e027804d058a01ac030841300063b545e18b6f098629ec014801f05060f6c09280a50c1a340449f8d5500cd028e29f857508b215e2033c029083a0494001806b11460a0c0cf806518be0d941cb917c80c3013c02682c5000601ac53d8029003e000414183db0152108c033840d0d52028c49a8d550b9218d440c862f0efe182403084c502c60dd42cc819f05d62f2c5e040a380ce1aa4035840d0052108c027804d058a000c53d80a301ca432c0b1833722da1764262837d1c7d028e0358067081a00a42118283015201340018a7b07b6067c05280898c1a24fa033c02908310136027800300d629ec014801f07b615fc407816709060af41f78423083a228c26186a9009a0b5c2e88bc117862f147868b6f190204b4001806b0052120c21188a3083a0fbc00f857f02ce0f6c40782bd05760a0c033819d01ca432c1d9805d06fa3cfa033c16700ca317c1b280dd06363cfa026c3db05061dfc0fa86c8803f0a0c01480a3003e013c0268067058200043fe806b1206000c5308551098a10340578bbf17862f1471c8ddd16de32048c08e7301e602240eb88d31a6e02b403680791a5902b6001806b1146013c00082c12302249434d846f0af10226001804f00ce007c01482830152108c044819f21960cdc1bc8469016502260278001009a1ff403382c10aa2007c001806b081a02bc5df8e3923022f0c6bc84c500520a0c09a893f1abe15741508011047e25440ee80070eae2b840448ff8803f00a41ed801f0f920a0c092841d0c1a0984769893f0516067c685912b0151019e0148001009a1ff41ed801f0f9201ac481800314c2013c141800b014e154416282dd1fe6103421180af1146130c0eb8bbf1786237c4698e391bba2dbc30691811ce628fc49f8d37131a0674865803906660ec4696404d87b6007c3e482830052120c10c88331f161f3c0cd828307b620cc4138f8a803f0a0c0268029003e019c04080a3884e4614171408b98be11da040c04f058200043fe86a900d6240c0018551098a10340a2804b1316225405587bb1d45019e00f8029009a1aa4000804f00160b140eb84231fe5007e014804f009a1aa4000806b1206000c530801f09060fbc211842711460b5c2908ed4809b000403589030006298402782830052049420e8fef09060b043fe804d0aa213142c98bc1177e2f0c6908e391bba35e45288019147e28f44c689e313c2004c652889511b6162c0eb873f09bd004e0018dd113c62794027800109061ff4160918100263fe43ab813120662bd40d58aeb003a042a009c04f0002120c1609181024a0194009819f15e204d428f404d883a0494141849f013500a63578000804b26241e4401f87b6000c035800b15520e62000c28307b6019c000801f153a48dc143808a803f01ac00f8067009e009400582d50002092403f8003098e105445183db050629b47608081005226bc91b804d028607545808b03160e34846bc8b6f190a0aac1b384cd129205ec42b8d3708be302410d824104d10206035800314da007c033804f004a002c16a8001049201fc20a88a301f21aa41058949063a0c84864402b9e1a2b2a014c001004a01cc040802b0146048c09580288147))) (q (q (ReplayFast.packedGroup 6 0xb361108619044d038e5478bd281331aa40528d211e1a373477b82a719fe0ecc10c809901c50abe2c48a8d0d5e3412156c6a905b6029407d90f517822f146908f0d1b9a00046c3826d043e08647cd88ef0f322cd472b42a5951a1de2151ca8d1ab50996357826485071dfc8008e5e8137002404d41398d5e03fc3b18283027203fc039858905350a761f582bd073646f214dc7cd153213d214ac091044d09de64986e11316272413b89c4852322744d5428f88be08a210ec381076504e62c4813901fe0872145c81f0b010a1e0d6825b8eae08a209cc58902720a0c12d86af01fe02dc220916884b70a0c03986af04b50a0e2c486af01fe0a064958dee84fb152c69b41398b120a0407f813914ca087209cc0ff027208763578a991a0904e607f8a9904fa0a041ff82db01f601cc2a78563196613145e08bbf17861abc7868ddd14a2356c7348def11ea2aec42581390f3a02c4092815d10620ecc39f83831d3a27145248a3882730b6c1ff854f19662efc6ee8bc11e1a348403980fb04e209b404181ab043a04e409f88ef1a5a2cd45af8305076a0eb406c837f1a6e00941288e730f2228e210ec3ff0a9e32cc5e28d87178629445df8e17098a381c73b819307ae0e0c012821d1fa22722140c0ff15360e9a13ec0ff0b1209ee54c904a84ef21344b74275901642c2137c889112a34da134c77f1c8d09863bf865e84bb17d440f840684b72a747348d088003159c000424f8aaa0002125c5690001090e156800080fb01f40004087810e000211fcf910001087e250800084373c8c0004219888e000210ace510001082e2ac8000841338b400042079bf600020fbc53d000107b6298800083af16cc00041d598d200020e9cf73000106de73d800083373d6c0004195910200020c5c64f000106262788000826704cc000418799de00020c2c7db000105f60c3800082f738140004179832a00020bbc667000103ee07d800081fb03f400041758cc600020b6c65b000105763dc8000828f1edc00041458f560002096c655000104ae31c8000824b1e9c00041238f4a000208fc79f000103c6078800081df03bc00041198b5e0002086c63b0001040e0818000820304040004105820a0002085c93b000103fe363800081f31ec400040e78f660002070c8eb0001037646e800081b7235400040d991b2000206bc8d10001030e47280008167199400040b18cc20002056c669000102963de8000813f33f4000409b8bba0002044c8e1000102063f88799147901ae8d682f280cf06ac72b8061860a2d6c59940598d5a0002027ca990d1e339a026c7cd1069011e54f87810cbd007e2c887ed0b15007600086570cb237b200dce69091e027c1c340139a6e2f6458f8c8903de112424689c680072a7c826400180260f6c0008a9d05063afa000c01300160004035801f120e013c1ed8003050629b400d88a3098e0ff41c4801d0d52252436c802998fa321c63f8f0d1b9a085c528915d22b645cc2d0905b1a51007600982830052007c00d800101c20494219809b034a43e462f80db01b20a0c33b82a50786172418b401b8002006c35780468037004c1418029015210e40d281a32196047c02d80591906404a009c00100d6007c483804f05060f6c0018a7b0802004c00d88a3098600743e48a850992092c72f81550a9a44445df8bc3178a385c5b78c810682139c026854101e60e0431e807922a1013614183db0026007454280290f92018200ec0030036130c03588a30026007c2008a7b0002241c02783db009a00746a7871100ce0b140aa854d22222efc5e18bc51c72385c5288c8101120d041eb894902f60c8446d8e7105ce326c09886ed04f9019e027808105ae019a040c3db009a00746a787110006006c261806b1146007c2008a7b0002241c76a8bc3178a35e45b78c81129205ec46d80670b42020403284cd1eaa117c4208349044102061ed80290506013400e8d4f0eca0494831406787b600a4026801d0f860a0c0a38d4f0eca029c235404d800601ac00d88a30052007c2008a7b0002241c02786a9088625242418c87058a44c200ec04f000601ac00d88a3002600a400f840114f600044838125003a0b140aa854d2222381c5df8bc3178a38e470b8a51190202241eb894902f60c8446d88411ce22dfc02680670ff20b9c3ab813080cf000400f8155009e3d3c8c08390809b00a414180a700990076009802905060f6c40788330c1a0074769401b8026006c14180290152019a00dc01b00d6013c00f83e7177e38e40448bc519022fd470b8bc11b9a0004483840102aa0b140018a7b0a9a381c141802901520204354804b04ae0e04079915b111239c410c86330bbe062409887f90d11022602782c5003e000412087f311ad0136009828307b61dfc0c5883280370a0c01480a900260f6c3ef801b1a9e20bc316906280370f6c009880f0185004e00f806b0802000c53d8001120e013c2a78013003601343fe82c502aa44445df8e391c2e37742ae91811e9e054c27380191d2a39cc45d818507d227c2026c3db00361f240098029003e0a0c03584830496110c0928ed303ee1834419801d82c2057200dc0030026130c03588a3003e153c2008a7b0002241c02783db05062aa42c88bc1177e2f146908e391c2e3774640894902f6236c026879d1a9e1f0c38881470ffa) (ReplayFast.packedGroup 6 0xea447389e113c62f6463188ab051a253c47a8ca5083e05dc3ab81ad041d0a360528179142a075c1198ed7137a077c6f38bbb00f221b201fc03f01262aa400280aa82b3013c090841d049d02ae02c901e8117013c20e808a807f00140278093058a02945548551007e029c72f877f05ba20dc482840107ce1f741258bc1177e06144f089e31b9a377437381791d3a28fa01fc093058a02940448551098a164c5e08bbf17860ea46e68e391bba35e40bc80ab111200fc1198905003102ae0278089012602942a882c5098a164c5e08bc314a2348482d80590156010c1a7403f809e029428c808922e605e48ad8e9d142a222413789bd04662bec3fd801903c22eec1558903007e0562049c04f055a0a3404986bd0c7d0abe11981d703ca141a156c3f505190a764359224851b013c049843322c9010e02782c1014a039448a803900850446028922a8117013c100811101162452145c4b31fe90a060778d2c84cb013c0548375061a086a127c04f22f50806027917683f3013c7e04093809e0164002809283271ce425f417d94be17420b9c8931ce1045e052804281ff34dc4208c091b621d246f340fd8d522e047ca859105da2f045e18f0d16de36e47c086b481f72a344078d671f1a20d4184872d0e5620547bc40cf94ca12944c68315178502565468fe680ff04946044073857e412a00dc06b003501764c681170979013e04a804f00ba03fc22d404f8b12033c039804f14be01743be8a571af601fc3998836819f013c02e877d14ae20e203fc04f00e6297c6bd87c500ba1df452b8a8303361abc2fa407381fe01743be81730401013e02780fd00ba01cc07f8aa50d5e049a039c04f01f6017407f807f00e6033a03fc0ff009e03f402e85890005013e02e807f009e03fc2c4814395021df46f78d65150626745108d7b121504e63be8a811016101c2fa899d1506431424889f5013d013e03f805d01fe2a4c02785890d5e04e4899812708820a0209eca93082218ca09cc05d02e63602027c07f01fe01742c486af0efa04e4899836f009d04e602e8a930efa18cc3578410822f28e43c88a3e819f16242ad407f8d5e01fc07f858900ba2a7c80f40b5816a0cb4171407f80ba03fc35784350d5e03fc02e8589153e049c0be811700fe04e4039804680ff1abc07f805d0b122a7c09386a9028605f416d877d022e029403f81b5008e02e41de8bc11a423c346e6824f19fe0ecc50a926907261bdc1048c2716f101fe35780ff00ba162454f81270d52050c0be82db022e029403f84030ba22f045e28d211e1a2fcc6e68d8704da0ecc0c980cf24d204f403a417d80ba10d40b985891cd21df42c0414380ba03fc2c486af0efa2a7c01180cd024e412c0a184e5016a3bb450b8f4d051a0dda0a1c0ff00ba1abc2c48a9f209610ec08b8127086a04e616a86a9014a01cc24e8bc11a423c346e6824f04da28548b98e571a5e3cc47ba41178b122a7c1f78d9f217d038e54f84251c19017609c805d14e229bc0be8a5914da002c0fc81170776131c03f83fb0286038c07e8f9b16022c0c6908f0d1af22dbc33a829104ca0aac1438ef082e305c41c5404180820a5213ec63504571c0c0c2405d81fe0172101ce6923ee31e2041c9e113c6191202ec2af00ba05cc357808282e701cc0fc40838b1239a414540698d4a0adc1428bcf09010176357806900ba019e2128f2e80bb1abc034802300ba1624157807307d6019c25384c50efe02d4134863508fe0cfa033c54f00e604e4354840b01fa16445e08d211e1a2fcc6e683b50106029416d80010e4609c4136917323fa019a041c073010504fe3bf832a80d304fc26186af02720174354840b01fa1624157802304062f045e18d211e1a2fcc6e68b6f076a087c1d982f1019e045c0b980a504da0a9c67f926905a201d44488069064e0d920b9c2af0272162402e80fd0d521abc261813f0046080c5e08d2117e637345e18d7908163c341d980cf0aa20ed4178821f036e2f146c38bbf1bba08ac3bf81728457045c07e807f1f361f441158b11059a0a5c0ef8e4f13ca0e1413e4173855e04e42c4805d01fa1aa435784c3027e008c1018bc11a422fcc6e68bc308163c341d980cf0aa2045c1da82f1043e2f146c38bbf1bba24ac7f385cd001a05c41aa8065032604f411581730d461a9c06a80df1f0a20ac6a6417396ce01942fa83090dca150c0e481731172255c69b88911d6d033e06780a505b609b48b9926909f20e32101c4c3081643d42c8811705b60b8429f8e69053904fe26186af02720174354840b01fa162415780730a9e0ab42c88bc117e6033e01183eb0107207c734883315661e742fa91f70c5618dc2d680ac80bb0abc35782f50d5e245c35782e700460fac2c48e69019e13146ad843102720bbc16d80a501f60abc1ff854f093a2f045df8bc3178a34846e68ddd1af2361c13681790476020c39f8765056e0aec2f0849b0b060194101845300ba465a041c0fb0272029413881ad010609b401180cd001e02e417b8065032604fc4778d2d045a1e4c9338b531ad50bde06684310625033e218877f016a0f7c06680ce85df1abc15782f50d5e1624734891705de0b9e35782e685eb01cc48b42ef8862008c40f80cd1566003c2fa839b091e38cc6d1849b10860c341bd42e7816e245a171ce690c6617d455942d383ba)) (q (ReplayFast.packedGroup 6 0x9a4554839f09ca00d40198703047211fc11b85f703b211e40f9845c80c3000c3548105014a1034075854f05ae3bac1258bc113c634847868dcd04e209b4391915d031e2854704825110b601820bbce690062001454885810676057e37d8184803b007435e82050152038e011828d011b0c0c0cf401d814a000c08286a9003a157c03982c507e643dc04b8bc1177e34847868dcd1bba09c46dc818f142a382437b802110b60c145ab8b5f16ba2f6450e8abf191e243c00c8f751dc501ce01882d5000a459200ec29902d601cc0af808d01c60074154819e82bf0014046407380620014039414d845e0e6c247849b1db9023e14682af033e074c04780a901a203547b382b703260a1205ec28d013e023c11782cd02be068204fc0db033e059416640938532093c0e0808f05990076162855100061aa4262859317822f0c1d48dcd1af22944145801c811b02a40e0403f85aa0d2c08782cd045e05940cf4003800613dc01f808d00061af41f1403f800613dc046803f0006010c35e80a902ee27440c6408d840a000e001803f153e010a001c0590005011605480da800702f40908003007e01140b4819d000a39a40b4877d04060cd40a68ab30c9a17d404f848903350116049803f021202f4090826b0982000c48284010112153c165806f17822efc5e28dcd1c2e3774640800512921df444688990762019419a80b9076e27844f2811503762f7c5bf8045072202341e88d2d06a63f3c0d78aeb056a0eee376805a876f284451e879d1c450ec6319819d0bea1a64559426b85ba0bdc11780da817b000c4828093080202242a7803f0212029416b8d8b04962f045df8bc513c2278c4f2800500b20ca46908dcd1c2e37746408a1512922134004888d022a39c45578bdf191e01147ba826b04e2040405e804f811a08f4696400985ba02a401a80cd00120e141818182800700fc0628002806b013c01a43af809e1672016c04f00590e7e02784b08063013c0184399809e148a1c7c04f0a350e3602783c68143013c0504293809e0a4a1c5c04f09090e260278516847f013c11f41c1809e07021c3c04f0c210d0e0278342870b013c48a4109809e04221bdc04f0c1d0de6027860286ef013c3004373809e194a1b7c04f0c7d0d3e0278c70831b013c0c6434d809e17f21a5c04f0c090d2602784d2867f013c6eb4337809e371219ac04f18bd0cbe02789788657013c4fd4327809e329a192c04f1dc10c5e02784e2862b013c2364313809e37c2186c04f18290c0e02790b68603013c84842ff809e290a17cc04f22d90bde0278fb885eb013c7da42ef809e3fba173c04f1f790596027816482c7013c0b142e3809e37820b4c04f02d10586027816085c3013c6bf411b809e046a090c04f02410b76027842e85b7013c20e42d5809e10e2047c04f011d029e02780a68153013c0544199809e0662166c04f1d490afe0278d72855f013c70f42ad809e34fa154c04f136108be027822e8533013c211428d809e10f20cec04f0339068602781a084b7013c49f415f809e057a107c04f085507fe027843683ab013c21f41a5809e109a0b5c04f02d5059e027816682af013c0ab415b809e056a087c04f021d068e0278dc0833f013c0d1411d809e04720c1c04f033d036e02781a4818b0014045405b8112252444688991dca1fec14c4051809e029c6f0403f809e024c01f8aab03aa10dc1ec403f809e00fc02881d50c7e0aa4089816880a3013c01f809300a20b5c0ea843703050146027809300a2153c02d80a5007e001421b8fbd1f7e060c03284c3114e0fe43af859316d2033c5e08bc31b9a2dbc0bc867508be036c0eb4051809e024c01f841d00a20b5c0c14051809e031401f8167083a029404981d51f7a3efc0d0809d0986039448a8f8b0b26014433d82b683ab001402d40c58126016c01f8005009e059c20e8fbd0342027448a8f8b00a2360a02dc04f007e024c31f81f9011602247df83ef0a9e241426188a30a421642021c04f1c4d00fe0278093007e2aac1028e26807f013c01f843700b6010c0898fb48087013c02d8043007e04840ff8437012603142c38113009e1d7c16584c500ca3ee411784ef07f244444538bc31b3235e45b78a5102b3089c1b289c903b63b12062c05b0086044c0ac405b809e010c01f812103fe01941548135086e024c2a88dc5014e022c0548c5f0ffa1314165891307f2444405c84d5177e2f0c71c8e171bba35e446b834107aa3a540408daf1bb2096a021c04f007e10dc0218fb50226013c21b80a70efe07fc0d1891500b618ca021c04f01260b1401f84370aa213142c98bc1177e2f0c6908dcd1bba35e4528820f003a223c45381d5018a253c47a89231576247400c830d00860f0c28485030a6e0034228834b19ed0a2e447875f014a05e450a81d7046626cc0ef87fb0c290756027875f22be02940bc8ddd1c720abc3fe918103aa239c56089e5167900763af8dcd1a42029482d828b139627246f6895d1312036c0ea8db108c233fc00e84d6818b013c01f892b0189083e0278093007e10dc095848482ef013c05482f6825702942a882c5098a164c5e08dcd02f22f0c5288bbf1bba1ff4486817720b608cc06d8d3702560f842c5412b8256135a0bbc04f0aa20b142628593177e37743fe890d1c7246040528bc11b9a05e45e18d791a42) (ReplayFast.packedGroup 6 0x130c08781d8800300a40018027003a101400f80f90d52041416f802d1dd62f045e38d211b9a00046fc84af09720244030882916661f9c5d7402d8052000c013801d080a007c10286bd01f2083c1958091096a2f1c6fc882901920dca014c003004e0074202801f040a1af407c86a9025e1fbc2a881410b2a0c0c5e08bbf178e34847868dcd1c7237e410f8a11142a20a44f089e50e7e0244376818903ee0ecc0db8d2f00520cbc00681b480530a9c138826d24322b3c02d814f1b41009e00f82050d7a03e400e80030d52002c03b80a1005a075418684c7020a0b640b481a1033e01940e980b901a2035406991f70d6601a41f880eb0fba20a461c8c431a423c346e6894d042e09b40db917323fa089c33a8d9703ca08ca00fc01d000600a42028027000a01c473480470f3a04b405281231066014c04f873f0e8a153c453801f0b221b4c5e04047804e00140018029003a10140238053013e153c03a404780e239a40b48027000a000c014801d080a023c2a7808300ea011a041c54f0006041420286a9098201840428591155e03f47ca8bc111263c342074071804e00140018029003a10142a8807102ea04b4052812300a6027c26188a70b2203f45e0861d0da6007a038c0290aa2009c0028003003a10140388053013e01d6261859117822f0c6e68087035d01c60148551004e0014001801d080a1aa408283bd058a2f045e18bc5012e052c6908f0d1b9a35e4153827104da33fc10f83b3076a285437b926905e2016c03a8c9500e22b3a03ac4050982021407f889301f9016e1be820f02d624ac03a82d11bd2176401c8869245d009e014801d0006009c1bc8a8700b605a473481c1011e01843bf8261065601444a5802317e203542e640618a9e02940018105080a1aa426082d70b222f046908f0d1b9a09b48b98e5680b7009c1c3837b000600a400e84050aa2016c0ba816d028e0294091813100a6027c0cd87fb1fba01bc6ed822c80b700a42a8802706ee2f441bc8be70006007420286a900b6014c04f819b098e01bc5e08bbf1b9a28448fe8a1513c2278c4f2895d12b63f3c35d82111b69016e001801d080a1aa408283bd058a2f046908f0d17e637341538271043e0ed410c8a1501061bdc17885c30159009e01480271cd2016c3ce80a509ea20cc554832880b7009c0b4801d000600a4202805b00c224142a7844300960cac16b833e80c3016c0138e6902d200740018029080a1aa40dd806104d2098455480cb18fa252447a86a70bea1b9438183148197000c082801d080a1aa47868bf31b9a087c1d9835d22e6086450a89e5019602b437a85c322ae0822030c003020a101435482d70ba2052c5e08bc51a423c346e68137190209b41d9835d0a3211344a480c711fa0b4202dc0271cd205a40018029003a1014354894300b6110c195833f0342067c16b85d103a6093406880d50e2201a202dc0271cd200744518329106600a40dd805b04560c5202dc003020a226444684050d520b5c2e8814b178234847868dcd026e09b41d98519089a031c1684027803a000c01484050aa2016c4828443017a012c0138060817b0b1419b4061803a00a4001805b088624144518115062a029c180819f00660c0a02dc02902d601840ba8147014a048c80f8aa9004e02f42a88003003a101435484c1059601bc803804b17822efc5e188fd1e1a37346bc81b706ba08345888c8f0262070c10481e1141a0884513822e804f00a4052901f15520ca40a38175004e007444c888d128600a42a88003080a1aa4165806f17822efc5e18bc51e1a37346ee8d79190206dc1da83b700b638541ad8de680c300a400e8061203e2aa40b780bd02d61544001801d080a1aa426082cb00de012c5e08bbf178623f47868dcd16de284450a89e5144e08bc094836b06ce1bdc178847512d908be2608551080a1aa4032819d01ca06dc1da835d1c2a0d44108c1df15d905be014901f15520ca400e8943004e045644c888d0aa2000c20286a900de2f045df8bc51e1a37346ee8c811422285428c811502de0eec00186a90aa210140378bc11b9a28445e18d790596379c1088e091c2905be202806d06b6090c0c740618aa2000c20286a9020a0ef41628bc1178a092c6908f0d190227844f282a706ba0ecc168888d02dd00a60148005007f07548b240298016007400186a9014200b4082803f00c239a41fe8905045e228c2638949200e00a2117caa319d5080e35484050b222f04786821f17862dbc07e80f10b4d07663c181b4838339a40b48049066e252c01186a7032605ee2fa86271565015602a817a837739a40b48049066e2aa43be8ab30bea1a9c0bd83dd073506be4538a5113ba14cc5b780030d52284450a8ded13c2278c7728ed7063a3d54735890f0c26306a0cdc0a70645064e181819d059a05de2fc8215108a086a04fca9f1f11014e107816b1256027c127810f059a014c02a85d90772232c35140bd8f02009e0538026811f083c495824f033e1a9406a81d280c339a40b4800b03aa16040d0819f03a603543058627050900fe0b4856d034a1d040d0819f01a2074a00ec01d007e1af4102828d066d00fe05e803f000a02a480f8aa906520ec406682cc803b00740b480610d7a0814054828d033d018600e8169000639a4047801d02ee05a400280a90382067403082610efe)))) (q (q (q (ReplayFast.packedGroup 6 0x7540008a9d1ba901760028001153a011602c8031903e33b200fc0d901c20092001c031003e0a3400186bd015213dc1934031800202ec00fc0590006000400f82051b01007e1028003003e05a40008e69006235ec92a4031855207d4035847e803f0814004803100ba007c0018e69029a00140b480450339017600f854f07ee030c48280030002041416b80af17822efc5e28d211e1a37746408f8122ba0ecc0798949070622241378e71155e32e402e8e4f035600fc133812504a100c6002803080130b74002838a80070004004800300cf2a4c06840038196019c154801f00060024146800101a608fc0f680ba81a7002415480e2811b008c046406780ce007c00183f30abe0b2c07a8bc71bf22efc6ee8bc11e1a0024146800101761fbc0488829028a047c0ba84f7129e3d6447a884b21d503461468dd48007000c065c6bd0002002405dc28d22d1000e0008009051a375454c800309ee0c4a001c00100120a346ea8a9901520e64033897b09ee06340018082811f01641964009840a00140548009003e01640228071903e0ec2022c2cd023617e40c9821b108a122201ac12105ba0112004c00100120aa41028059000a1dfc1ef80cd0c6a17d46bd817f0e16179a004c01f120a019c200800100e20024061810521ee08145e08bbf178a2a5402c800506523c346ee8c81006a0ed41d989490bea21441c1840703221f7414e400980e2007c04787ef0ffa00143be8008811f08140008071152a007c033808f094e02ec4c38d8881770b1448284010abe28fc2438cd8811f01c403382c5003e2414200855f0002165c5df8ddd244a261c1028005011d026e0a4917e811f02a416e8a951aee3e0c3be84bb0d72026a038c067003e00140388401120a157c16280f5178a320403a8bbf1bba00645e08f0d1a420004061810512920ecc44483831a6e39c465c805d0c8204940ae8c0880e301c43fa87fd003e019c20089050abe0b1407a8bbf1bba00645e18d791c2e131404740a18be230242259060812f3a6c74e408f81520b74041831b07ae04d40a4814f052e060c6b58225070a1cfc066408381520b741ba830b0606099403bc18300e717e41c2407185ba007c0338401120a157c16280f5178a320403a8bbf1bba006470b8e39178234847398069244a28f44c68071000a04d40a480a903061b0403980e513722524058827080eb037444a894880e7007c03384010abe0b1407a8bbf1bba2414912898d147a38e40348e7305ba00645e18d791c2e2f0469084c500e204d40a481830d820394112828904cd01c61eb83d5066222ec2d8406780020b546d6820500cd01a60a7851e80cf0164039401f803e13dc0338205003d01860ee822480bf00046d88276807f041401b402f8002392200fc00104f60a640858005004d000e24984ea8003000427b8003007e007c1f9854f0002244c354802f0f3a0184089805902ea017c5e08bbf17863c3470b8ddd14a200b40db8f8102a6081c034877d1235017e030802f014a000c01f801f07e6153c2c8805f094e13043a28443014e0cfc09d80da80c30004089806080d31e7401f801f0a9e000448984ad131a28e451f8a0520aa1cfc4e24061805e02940918147007e007c2a7800112260164096828d00e20d0c022802700522efc16681350ffa2fd46ee8039147e3ad4344402f8002044c001803f003e0fcc2a7800112261aa402c806900be2f045df8bc31e1a373470b8ddd16de087c0168a11142a054c4f089e500ee0414017807500c2081a017c0e507e6153c254831d1cf20f4409a802e80ef000400f8913007e153c00183f302a61aa4016821f1a5a06dc697820722a234dc341914480bf000c01f801f07e6153c0008591094e130c2608745153e029c2de8325046e041c41b81950e62017c30440698002016401f801f0a9e244c00186a901520a346ea8a9f00e22f045df8dcd1bba28548fe895b00ea107c03487fd01ca0aba03acded03ae1fdc48640718006007c1468dd5015200fc1f9854f0b22129c671802701b61dfc09d4069800201641468003007e007c1f9854f12261aa4204898d17822efc7868e171bba0ed451f82eb0d062e9a030c9671822156a017c3a3033a01941af401f8002044c00084f700c2007c107801d00d2029c3bf82ef033e059c12d8163005e00cc0bf82310e7218c2034c0a50006041401f840500021aa416b817d0806052c5e083a91a423c346e6826d04e2063c1d99173142a13e406386f705e249a41c98b79184e17a42278baf0d7608243fb81e50e962eea030c03f00020a6400f8061003a01a4095916e80d302a414c877f05de009c31a803304b5018614c8167004d016e14c877f05de04ec013403f800213dc00f803e805b03c410e4029867e056c0b083350236036a013c0a9033d007e02c8000803b080419f811b04b5000600186a9003a007c07c86bd040a009c202802902d200041c4854f005a2f047868dcd043e284450a89e113ca016c0c481f7065e06dc1d98d2f007217e40f88381040e2b04031847b108221a41a2405b80061aa400f80f9004e007435e8205080a00a400081690712153c0168bc11b9a28545088f0d043e2f1c6fc8bc31af22efc70b82e50122130441487e7145a01048a88e7912ce25948194041843e02ec023806d0081011e6148af902ad00b625a859100a2) (ReplayFast.packedGroup 6 0xb7c0738003005e0fe42a788130d7a2efc6ee8bc11e1a34845e180530056025c0c4805106de03941368271034e027439f88230e861d3c11c87d70462028c27481db08b201ec56580d901c239c472782450261027602e8019000600bc1fc854f05be204c5e08d210056014c0738bc71bf21af404b836f00a20394136823b02d22f0c4148f290fba1f9c17082b703b607cc03d858309e606e405c87950265025e015805d00320b7c0738003005e0fe42a78813178e37e435e8bc314a22f047868d2100a6130c000809110523ca43f380b7020a00fc13684af04ee04c459c8e5701b2038473880971e0d00be01780758d7a0062017c01900a6015400184f7019100ae00c86bd0006017400c809d09ba2f1c6fc8bc314a202843f7812f0986000427b8075015e20a40a2811f005611244c6807b139227140f5889d0be100ae00c812f0006017404e84dd178e37e43f780530aa2091c05084f700ea02bc41480b1060600bc05381f7177e3774051802b178101d6017805d0aa200643f7809d000613745df8ddd01462f1c6fc8bc317823c340978075012220a40ba80b1159502be39f838d062d00be050802e8147243c73940a18032000c02981970fde04bc02e85510002039c04e83f909ba2f045df8bc709ee1af46908f0d1bba37e40938829020a02443a1874f19fe0b1c1388c090dc232ec58a8ee3076a036407089f11d3a28ea04ec0190006014c0cb805480a7081400cc0010032014c04e8a99053601340898e68813b001400c80010f9a014c02c81bc80a7000400c87cd01422a6441c88350e522074000801901422a6404e805d00a6161c00183f90aa23f9c16580f5178635e45b78a5101ae1472050c005013b000400c87cd013a2a6474f409d813a017400180530032110c045c059066d014e00080190f9a02740458a99187e014a045c0050115027600080191c91022e00c801d041e016400c801d041e0fbc045805d02d60274165819a813b000c45180c300320174261861f17862f146bc8b6f1902252447a88f711fa01ac03283350d36249414880b9041a21045888ac105a6029a035c19d0236064a00cc00300ba130c000801900d6229c050856305ae02143af809d07f2153c11a8b69019e2f0c0d681ab1af22dbc52882270b420eac4ee89cb03de216c58b409d8ac6059c107819f034202bc04e860b070a3e2c08840a1800601ac453801900ba130c00082c501420fe48888bc117860ea46908f0d14a2036c08280a30176037407189130ffa034a071ca99205d037600188a700ba0fe408282c522222f0478683a90176130c5e18a511a42028c4ee8001010a1d7c03a86410b3e272c09285f081b7000400c8a990085035e45384c309de02143af815881a701741628003080a187c5df8ddd17823c3469081050aa216fa05dc0e105e234bc08c8c1281471d4c0ae865d1395028600c820f00d6000454c81131c1901ae000801915320284035876517c9028600080191532015402e80031d121544162861f17822efc7868e391c2e377402181050142244c3fe81551ce609fc51e83d50aba175c45d89f101c20742050c01900022a64018407583be01ea02ac20f1ba900660028018804b0b6c0b38e6905ee093c173805507090066000802500320164053877f1c8e2bf46bd40198006228c02e8413098600042a882c50b2e2f045e18bc51a423c345288c810032022c08280c31ea20d741d98949041a23dc47e8c8f00ea04940ae8d0f061d01d60828cff054e0b4200cc00300ba130c20982c50aa2165c5e28c81178629445df8ddd1782348401288a3120a252400c80750162035c05980a10146262469b827118421bbc3b040a380ba154400c8003098628fc4e187f50dda1a52050c05d058a000c2618413114615442cb8bc5190224144a480b301ae02c403a8bc314a22f0469080011a3627244c48bd904e2322423186f712dd009600188a300ba104c261800105ae00940518105018616640a58bc117862f146908f0d1af22944640835d00b2252410681691cd223d447b8c8f0d4e17d46bd88330e7e346c68780a08147009402e82d70006228c20984c30002022c482854f0b2e01645e08bc3178a05a473480311a4235e45288c81129201d405880d70166028439f8a1b1065028602e82d70006228c26180011a3627244c4809717b21b740518c89035625ba012c05d05ae000c45184130986000430f8bc117862f146908f0d14a2320482d8059014204140618f5106ba252410688f7191e02ec3ab896f0262270c0928cff004902ee001805d08260b5c30f8bc51902228c0618949020a2f04786835d041a323c7a884c31786294482d8d210002033c68d8d0f0c810286001805d08260b5c30f8bc316de228c26180d30eae028447a890505b6032c032833503460d941cb80ec8143000c451805d0986104c16b861f1786294482d8bc519022efc6ee85510002252403a80bb01ae28fc4e18a390fea0282069c00300ba104c16b861f178629445b78d791146130c0678d1b1392262405d88f511ee241445184130986032c03283ab044e0d9442d81dd0665032e0b5834d070a04740bb40bb8006017420982d70c3e2f146408bc11a42228c4a480750162035c0598ef5012d017602e81d5000236b202ec20500b902be0d0819f0c16074a035cd7b19ca0db441c405d80ba)) (q (ReplayFast.packedGroup 6 0x37341388ef71b72063c10c91fd1c12008418289f3195e2d5a029c2cb1965007e002801e808f00041628046803f001c00f8e89003a014c6ea405d8002130c2a68a710b222f04786802d043e2efc70b8dcd1a4202941628105043247f405f857d1b7245444f9814f1569014e00080070a9a3a245388043190e0ea41f3806f05050076000800714e200741628ed517822f146408043054a011e0828098808702242b5401f803e00d46ea80070156010600086a907e6153453880a5058a43dc082824b00962f0405f889511123484786857d1b72084a01ac001000e153453882a3006a100404483e7014a0b145e08bbf178a092c6e68e17190205e402c89491112020c18d83d707a2052445d84fb0591007e018801e8077000405482bf00e60ab2018c10b004d007e0008d50803300042b8880f135e122c02688371af61cbc3968262801f00042b8880f135e122c41b86fb030a1b94397872d19c2378a003c001135e0d3c02c8001135e001c00281d512a5001e00089af10163422000c00114ae001c00788f51446289401d8a6514d2297c6c08f0900aa07fc1468913013e00c400180e2801f003c089801880070b2c26083f9020a163c5e08bbf17863c3471c8b6f005e018c0014019800200ec5348a5f003e295c3be80190b7a0c9441b87311af5006602080010076297c00f8a691b02003c52b805502aa00641fc8d0d0ffa0b1413f81050aa213042c78bc1177e34847868e391c2e026c03482a11cf2483c0f083b501621902020c001007629a452b80428077000452b834f00b2003a00cc00114ae006453480d08033007c0008a5705aa138414983a714b60e84293400f8002295c003800f003e00645348a5f013e038c1c783991b020b5c08284c107f2153c2c78bc1177e2f0c7868e391af22dbc0318031010a07a401780030ff61fd4604813105d2227c0b94003810a026c03480030b4d00be0d4807c804702141fc82d71bce186c0fe401f8002295c5308a65069d003e000800f003229a452f80668033001c000830d14b60302007c00114ae29840684007800229ac0008a6314ce0c32000c00709ee0002001c89f11262af2000c003003200046c04003800e13dc00387fd00ba154400c800300022a5400f8109080a003c2de80550f3a1f346bd891302aa0b1408290f70e2209fc703900517822efc06383830482348470b8ddd04e2054c51e88212329007e0008019152a001c3fe805d0aa2000c165800f00aa05541fc806f177e38e470b8ddd11ae244c0f383d507ae28fc51e808109fa078445d84a313e2309464b400f80b2001e01786bd0032000401d80070f06029c09e4007807600640008a9300be152403d8003003e014c202802f05ca017c2a784c10b2e2f0c5b78d79177e385c5e08f0d0076006400080750fce1f8404b800706d60194678813c800f000c02f802f00a6007c202854f09820b942cb8bc11e1a2efc70b8bc31af22dbc03d80750fce1f8404b85a100da0c7400380e105e2087c380400780be000c0178053003e10142a784c105ca165c5e08f0d177e385c5e18d7916de01ec03a87e70fc2025c2d0806d06420c74048803b00460c0c050800703620c648a88041008e02cc05c83ad066a003c1a885f91e79025e172809109821014036831d063e0d641a9829504523ae40d889a103660c6407883ac80db0f441eb838100820e941af807900da011a03ac003003e014c202802f05ca017c2a784c10b2e2f1c6fc8bbf1bba0244414879d00e901ee001801f00a6101401782e500be153c2608597178e37e45df8ddd012200ec00c800115261fbc414879d0a9201d601d801900022a4c00f805f0a9e00bc51e89df1216061a02fc02f00320004102838e80a70064000839900770814017c01f0032000c0008a951b021544017803b080a014c26082cb00de02145e08bbf178634847868e391bba35e45b78005013e0e3c0f481050302018c02f81fd05d201fc320405f820a018c001889f1126017c69b87f51811018e1c180d90765017e001809b00d2017c6d98a3c80bf224c44f81050afa42d46b5807c80a72a543c08cec807700bc0008019152a0014021402f8002006454a803080570b1467f401f8032000418682050181006600c84f700ea014c0158169012e00bc0018001003e029c0288ee7065e17e4031803b06ae0d14159849304e500ee42389230429007e015805306de05a402e802f0a9e000c1fc801909860244172881317822efc5e18f0d1c2e35e4528809d0fba1f9c03d801f0076272c4e4846312c22624003403b8fce0244448889d014206cc003401f80060174015802f02d200641fc854f05ca204c5e1809d0fba01ec3f087e714a235e45e08f0d0122130c00f89cb1392262401d86f712be001a01dc05d000600bc1fc84c30002017c2f8837f01c21c3200fc00300ba00ac017816900320fe42a782e510262f0c04e87dd00f61f9c5288d79177e385c5e08f0d0122130c448889d0142001c37b81b1138a28cc8a8804101662cb400f4007807608a458c807900da303c00380d9005902863f087e70bc604c469b80d9121201041b1407b88f601ec0ed850a813b017400c8003005e0fe42a782e510262f1c6fc8bbf1bba2f047868bc30122028c414817501620ed410f83b3005a2b2c17882ed06fe0e0c0f1807a812f006427b805d0032) (ReplayFast.packedGroup 6 0x400380230012017c5428a7b0a9a10040298bc11e1a030c08283b51f0200b45e18d791a42131402c82c100060b3c86b8b61003e1cfc3a587571a6230243ce8ef480130164004402f8002000c47a80771f6d008e0008007098a29ec02c880b000623d40b582bf0d4a008c206804b000a2f0405485f50bee00c415683cd00e9008e002803a800f00e40008a89000623d402c83ae800700040018007003b1dcc0e740078002000c544802f101609e400080070006010c01780e90a9a202c02e8039020a0b1400e8405151213042c78bc1178634846bc8b6f007e04e4011877310621e746bd87110c8100fe2028105058a13042a6858f17823c340318bbf1c2e34845e186a9014a3bdc0c781b71f02087c8ae827105e23aa40d6915112a2053c08b8d2d040e34dc4cb8b9a805f0004001804300ba001c01c8105058a00742028a89005e1e042de807d106e1e7435487dd100e3ffc37387050e0e00fc2a68155200a08f402684a70b1e2f045df8d211e1a385c138821f036e054c567404d8002275c4cf8b74807f000402180031512293a017c0010006010c02e800700720414162801d080a2a24260803f02860154042854d02aa163c5e08bbf17863c3470b8b6f005e018c0268371113e015a01cc001151200e201fc05d0d5213041658405014a041420180670a9a05542c78bc1177e348470b803f04da054c1a0895480cf00041078f2c80bb00040ff8f2c808700040018a8900861e0402c82c28087000c02c804300022a247c440438002016400e800700062a2402180050271010e00082cb082629d404480a50ba20ca45e08dcd142a255c6d480431b4d01362a68c108087267c07b4041800224bc64c401d8002000c00e828d1e5900e682787c706123ffc700401d8002000c544801d00b23e2200ec00100062a24002877d073e016409c822b1a61004e02c8092802304d414f40038002001c00e83ef002200e454280410986229c001880f008607fc107856319ca01347828837010a0b5c388872f0e5a0414041853f0b1e2f045e183a91e1a35e45b78a510176018c04081e90b4219d400940038002004402088a7000e130c01c8a85003a0fbc02181ff041e01f43af80030f9a20d4089880a80070b2c042854d0005012e162859880730004008801d07de001c5388039101e012c02084c3114e010c54681ff041e03ec7c688351e0a48ec354879d0612350c04287110e5e1cb44ac895b00f614fc2c880fd04062efc5e280f1020604341c18c231c2e1e8c1e8404b800200e44078043151a20dc0af8834807300040038a71002200741f780390082130c02181ff041e1aa42a6859117822efc5e18f0d010e385c6bc8b6f14a2087c016915102aa02543af8085059619d45564043800a0042020c01d00220014146403980720a6402f82dc802300040088027950a000468481bf1d3d007e1658ff9002e34b418281dd096d0046000801d000e004400f877f014e0104407883710662a340218027006a1f5c2fd4043814e09f2020c001003e001c00884c314e200741f7803905062a340218c8707520da40204049814e1dfc0b2835480830004003801d0022007c01c8283151a00f602c8001014e04fc15f403994e20fbc0338bc51902010c0ff820f0d52017200fc001003e00e40248a8d003a001c00880350886048453883ef0086321c1d484c30b2214fc02c800102d20c4419a819c806b0004407857f02ce00d415d8253066900e6000801f0022001c538801d07de0b2c01c8bc1177e2f147868dcd1c2e32040218a8d03fe083c80f8e9f0d52087c2a681550f3a05e48a8403994e2444487a82da803f001c0088a71003a0fbc16b8ed5178a3204021853903fd0046000801d051a007c008877f00720bcc047857704aa203c77e8ab2807300043bf80a9046e08e40e48fff10660c2439c83de8023000400f801d051a02a4008804900b205a40ce8035023629140c940358002203c0ce82bd103e0b340fd8ab28023000400384c5003e007416e828d011202a414c8a7107de1534165805300962f045df8bc300b222247868e171af229440168029033a0ec409a83030e7e095c1eb8011155a09bc01e8d2c8053022401684c501ca0b34031818f00720334137873f1a5a008600b80210451007e000801d051a0b7414c800707de017c407801f0efe20cc054827c803f0414052808914e2131416b859917822f146908f0d1b9a320401f872300c6063c0bc815112910076000801f151a001400e40278002071c0e28160803b000400e801f150a2a3452b8007005207e420680270086321c1d48ed505ae01641954027804e01640b4401d8002007c54680050002007c546808b0002007c5468a8514ae001c00e840100820f9c5e28c810086001401a401d8002007c54680050039011e2098ed480631034023401d8002007c54680310002007c5468a85000e104c00e401f803e3752041c00104c5020626182d70ebe37f2001c1050006163c5e08bbf17860ea47868e171af200bc05d8227052e454203ec0011fd61f147ff833c808b00043bf81cb1cbd007e002801f008901d606a818a803f007c03a8dd480f7000440782b904aa378a03ac00500db00044078d0880d300041f28a4d072a27f2033c2c51da9007e00f8dd480bf000435483f314e2029416290f7020a2f0405f8d211e1a))) (q (q (ReplayFast.packedGroup 5 0x16ac2928b970a2a124c24b8428800f002400880590026001c2218005066d001e0008011000e004c00180591016002447a8005066e407c54280150e7e20cc18485f515fa06647db401580020b2c53d9111178629445b78d790a9a23ec4808413114613147d291cb139627241678c0f12b62d8458a8c97051e01e40e18307044a12640f0899a80270164004800500020afc0b5880b000623d40bd806a8023000400480030026241c00a80c3000e29ec200854d00a62f046e68f0d11f6001480f8a85002232ec86b91fd0aca05d47c040118002008c0018013120e0024200800714f60b2c00a80c3000a407c542854d00a62f0c5288d79177e38e45e08dcd1e1a131400889cb12b20b3c5b080208023000480f8a851016000c47a873f0e961d5c4198c090f3a0c2450885f50f221e640088fb68043272c4ae895b00520ed4010830480532afc081824303860182011c0010006004c48380090802001c53d82cb002a001480f8a85015215340298bc11e1a2f0c6bc802900e10056090826a8027004c004c001000e000c47a82c1001200544d782490ade06942d5846709da115424984971f96073452688c9073a01a42934015800e002426388a30582000c53d841300b2008c480800522222f045df8bc31a422dbc2d08037002a04140154015800e002445184c714f6000c02c8023000a0b048888bc3006e104c5b785a1178234845df8901005e0054015c039005500de000803a8057153426382c1006e09c4136802b173e090411e81df063a35ac4c78b9a807300045ef85ef007200ee3ce80a5150a09d201cc2c104e209b40d4804e802b000442580090826001c45184c700460b0453d911117862dbc2d08bbf1c722f046e6800300b2202c00288f502ea04040778179068e005409a8fb70bea17dc1e68848805f00040048413000e228c2638023058229ec8888bc316de16846bc8bbf1c722f04690800300b200142a688fb1202435c5ef8c33003e17bc01780791a5a013c0a4826d024a166a017c4c70b42007c160845f050e0aac03f827080470004001800700120164405841314f6131c47a80230a7e00e4017804a807305ac35282db02e201040c54023800e002402c841314f601bc5e18b6f004600be0008bc110160afc53d8031000a2a1412e4023800623d40b58413098e228c16d802306ca0c6c2ec8397000a0cd4065402380ca0214017401f82020a02004c001000623d402c8009135e0eba004c00100b2001c0018a7b098a008c200854d00a62f045df8bc31e1a2fcc71c8a510012030c08283b3076a0f2c4a1801f1a5e217417d82fd139615e43a5875706721e3c09280ac803f) (ReplayFast.packedGroup 4 0x23d40068005014e0124035400d8112228c261840111f60b1476a80a517822f0c6908dcd16de28540bc895d059e435c5b0800d063e3f3c00f8cfe801b0d941b08017060d00260038009000a00f2004c0070016031420682c5001229ec002801500622f040258047094e016a004c001000e002c062840d15121e0400280451cbe20dc1118031100e3ffc5e087050e0e012c253804c800f001c004800f003100260008007000623d4004890702d23edc0068011000a0cdc2fc8443059a02a40ce40118002003400188f5000e002448381691f6e203c090819d000a05ea006c001000e000c0048907001a131453d88f505fe18dc0b48fb70802203c16b8011000a16645e08d2117e6373400a80a50e46004a00ac001004d004e08280c3014a456c05691fd0b862f5486b401182d200142fa85f9070a067419a80df0f090036000801c8013001c00480050069002600080070012131453d880f02ce15fc15d823b05ae0034082840d000a16640368bc1150a3484052826c801b0004003880f0afe059c15d800311ea009416d83c10ae637a2004c001101e15fc0b382bd0576000c47a8a891626392c288899d1b961dcc372800d056209643e340078002000c47a8009000e26bc008890710163e1c41a83090e5a1cac105825f1a490046000856f034a)) (q (ReplayFast.packedGroup 3 0x160078003001200344838007001600140088443065500460008007001a0024001890711ea0bfc007800505520b8c06a81330066173a007c001000e000c006890711ea00240b48fb7000a01cc028400d8002001c004880f0afe059c15e81f50576000c47a805905fe037c3ba86e5000a391c38185ce8013001c00580030012241c47d84010a9a088c0078089001a004400a84c3088616445e08d211e1a2fcc6e6821f005a001419b80bd020a004c1ae8ef70bd5005600380030012241c008800f001a002c02f80050efe02d2008c00110162a2413c400f80022a1403e400d80060024483800705ea0b74084800b0446) (ReplayFast.packedGroup 2 0x10006002400380051ace1af40648d9c800f00141468009000e02a4046400989ee000a003c6bd000500161028003800200140018a8d1b650016001800700160024006890702d2003c002801108860be41a44011800200140048003001a241c0b4880f000e0aa400d81f1065d)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok685280 : (runProg 6 (evenMask 217) (s685280,get4 s685280 0) p685280).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit000356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1058 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.pinC 24 0 (by decide))
  have Z1255 := (m.pinC 24 1 (by decide))
  have Z1256 := (m.upC 24 0 [25, 26] (by decide))
  have Z1257 := (m.upC 24 0 [25, 28] (by decide))
  have Z1261 := (m.upC 24 0 [26, 28] (by decide))
  have Z1271 := (m.lowC 24 0 [25, 26, 28, 16, 8, 56] (by decide))
  have Z1272 := (m.upC 24 1 [25, 26] (by decide))
  have Z1273 := (m.upC 24 1 [25, 28] (by decide))
  have Z1277 := (m.upC 24 1 [26, 28] (by decide))
  have Z1287 := (m.lowC 24 1 [25, 26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1354 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1380 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1460 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1486 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.pinC 40 0 (by decide))
  have Z2084 := (m.pinC 40 1 (by decide))
  have Z2085 := (m.upC 40 0 [41, 42] (by decide))
  have Z2086 := (m.upC 40 0 [41, 44] (by decide))
  have Z2090 := (m.upC 40 0 [42, 44] (by decide))
  have Z2100 := (m.lowC 40 0 [41, 42, 44, 32, 56, 8] (by decide))
  have Z2101 := (m.upC 40 1 [41, 42] (by decide))
  have Z2116 := (m.lowC 40 1 [41, 42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2120 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2123 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2127 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2146 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2149 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2153 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2182 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2184 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2208 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2288 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2293 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2295 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2548 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2638 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2641 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.filledC 7 (by decide))
  have Z3894 := (m.forcedC 8 0 (by decide))
  have Z3895 := (m.forcedC 8 1 (by decide))
  have Z3896 := (m.filledC 11 (by decide))
  have Z3897 := (m.filledC 13 (by decide))
  have Z3898 := (m.filledC 14 (by decide))
  have Z3899 := (m.forcedC 16 0 (by decide))
  have Z3900 := (m.forcedC 16 1 (by decide))
  have Z3901 := (m.filledC 19 (by decide))
  have Z3902 := (m.filledC 21 (by decide))
  have Z3903 := (m.filledC 22 (by decide))
  have Z3904 := (m.filledC 31 (by decide))
  have Z3905 := (m.forcedC 32 0 (by decide))
  have Z3906 := (m.forcedC 32 1 (by decide))
  have Z3907 := (m.filledC 35 (by decide))
  have Z3908 := (m.filledC 37 (by decide))
  have Z3909 := (m.filledC 38 (by decide))
  have Z3910 := (m.filledC 47 (by decide))
  have Z3911 := (m.filledC 55 (by decide))
  have Z3912 := (m.forcedC 56 0 (by decide))
  have Z3913 := (m.forcedC 56 1 (by decide))
  have Z3914 := (m.filledC 59 (by decide))
  have Z3915 := (m.filledC 61 (by decide))
  have Z3916 := (m.filledC 62 (by decide))
  intro h40 h80 h94 h109 h116 h118
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u25 := Z1254
  have u89 := Z1255
  have u30 := (R u94 Z1500 94)
  have u104 := (R u40 Z2030 40)
  have u41 := Z2083
  have u105 := Z2084
  have u49 := Z2488
  have u113 := Z2489
  have u9 := Z3894
  have u73 := Z3895
  have u17 := Z3899
  have u81 := Z3900
  have u33 := Z3905
  have u97 := Z3906
  have u57 := Z3912
  have u121 := Z3913
  have good : Claims4 f s685280 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z2404,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z561 u73 73),Z3158,(R Z561 u73 73),(R Z561 u73 73)⟩,⟨Z1210,Z3697,Z1210,Z1210⟩,Z1808⟩,⟨⟨Z159,(R u113 Z2615 113),Z159,Z159⟩,⟨(R Z719 u80 80),Z3291,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u25 Z1345 25),Z3829,(R u25 Z1345 25),(R u25 Z1345 25)⟩,(R u40 Z1985 40)⟩,⟨⟨Z265,Z2794,Z265,Z265⟩,⟨(R Z904 u17 17),Z3393,(R Z904 u17 17),(R Z904 u17 17)⟩,(R u94 (R u89 Z1474 89) 94),(R u105 Z2147 105)⟩,⟨⟨Z350,(R Z2995 u121 121),Z350,Z350⟩,⟨Z1045,Z3528,Z1045,Z1045⟩,Z1600,Z2268⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u40 Z2437 40),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z586,Z3211,Z586,Z586⟩,⟨Z1232,Z3730,Z1232,Z1232⟩,Z1842⟩,⟨⟨Z182,Z2645,Z182,Z182⟩,⟨Z749,Z3308,Z749,Z749⟩,⟨(R u89 Z1382 89),Z3858,(R u89 Z1382 89),(R u89 Z1382 89)⟩,(R Z2025 u104 104)⟩,⟨⟨Z287,Z2818,Z287,Z287⟩,⟨Z943,Z3430,Z943,Z943⟩,(R u94 Z1538 94),(R u41 Z2184 41)⟩,⟨⟨(R (R Z403 u80 80) u104 104),Z3033,(R (R Z403 u80 80) u104 104),(R (R Z403 u80 80) u104 104)⟩,⟨Z1095,Z3561,Z1095,Z1095⟩,Z1641,Z2332⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R u49 (R (R Z2505 u17 17) u33 33) 49) u57 57),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z622,Z3240,Z622,Z622⟩,⟨Z1248,Z3763,Z1248,Z1248⟩,(R Z1894 u33 33)⟩,⟨⟨(R u1 Z205 1),(R u113 Z2718 113),(R u1 Z205 1),(R u1 Z205 1)⟩,⟨Z778,Z3327,Z778,Z778⟩,⟨Z1411,Z3874,Z1411,Z1411⟩,(R u40 Z2043 40)⟩,⟨⟨Z307,(R u40 Z2843 40),Z307,Z307⟩,⟨Z981,Z3455,Z981,Z981⟩,Z1555,Z2228⟩,⟨⟨(R Z483 u9 9),Z3073,(R Z483 u9 9),(R Z483 u9 9)⟩,⟨(R u94 Z1138 94),Z3615,(R u94 Z1138 94),(R u94 Z1138 94)⟩,(R Z1735 u33 33),Z2351⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u113 Z2556 113),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z678,Z3269,Z678,Z678⟩,⟨(R u25 Z1297 25),Z3792,(R u25 Z1297 25),(R u25 Z1297 25)⟩,(R u40 Z1938 40)⟩,⟨⟨(R u65 Z239 65),Z2748,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z794,Z3352,Z794,Z794⟩,⟨Z1438,Z3898,Z1438,Z1438⟩,(R (R u41 (R (R Z2100 u9 9) u33 33) 41) u57 57)⟩,⟨⟨Z331,Z2961,Z331,Z331⟩,⟨Z1011,Z3496,Z1011,Z1011⟩,Z1581,Z2245⟩,⟨⟨Z519,Z3107,Z519,Z519⟩,⟨Z1188,Z3651,Z1188,Z1188⟩,Z1770,Z2385⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z2415,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z567,Z3175,Z567,Z567⟩,⟨Z1214,Z3704,Z1214,Z1214⟩,(R Z1817 u97 97)⟩,⟨⟨Z164,Z2633,Z164,Z164⟩,⟨Z735,Z3296,Z735,Z735⟩,⟨(R u25 Z1355 25),Z3842,(R u25 Z1355 25),(R u25 Z1355 25)⟩,Z2003⟩,⟨⟨Z269,Z2802,Z269,Z269⟩,⟨Z920,Z3399,Z920,Z920⟩,(R u89 Z1484 89),(R u105 Z2151 105)⟩,⟨⟨Z354,Z3004,Z354,Z354⟩,⟨Z1057,Z3534,Z1057,Z1057⟩,Z1604,(R u41 Z2277 41)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z2458,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z591,Z3223,Z591,Z591⟩,⟨Z1236,Z3741,Z1236,Z1236⟩,Z1859⟩,⟨⟨Z186,Z2649,Z186,Z186⟩,⟨Z764,Z3312,Z764,Z764⟩,⟨Z1399,Z3862,Z1399,Z1399⟩,(R u40 Z2031 40)⟩,⟨⟨Z291,Z2822,Z291,Z291⟩,⟨Z953,Z3436,Z953,Z953⟩,(R u94 Z1542 94),(R u105 Z2197 105)⟩,⟨⟨Z470,Z3045,Z470,Z470⟩,⟨Z1111,Z3570,Z1111,Z1111⟩,Z1650,Z2339⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z634,Z3248,Z634,Z634⟩,⟨(R u25 Z1256 25),Z3769,(R u25 Z1256 25),(R u25 Z1256 25)⟩,Z1901⟩,⟨⟨(R u1 Z212 1),(R u113 Z2725 113),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z782,Z3332,Z782,Z782⟩,⟨Z1425,Z3878,Z1425,Z1425⟩,(R u40 Z2047 40)⟩,⟨⟨Z314,Z2862,Z314,Z314⟩,⟨(R Z986 u81 81),Z3462,(R Z986 u81 81),(R Z986 u81 81)⟩,Z1559,Z2232⟩,⟨⟨Z498,Z3077,Z498,Z498⟩,⟨Z1161,Z3619,Z1161,Z1161⟩,Z1750,Z2369⟩⟩,⟨⟨⟨Z147,Z2575,Z147,Z147⟩,⟨Z693,Z3273,Z693,Z693⟩,⟨(R u89 Z1316 89),Z3803,(R u89 Z1316 89),(R u89 Z1316 89)⟩,Z1949⟩,⟨⟨Z250,Z2752,Z250,Z250⟩,⟨Z799,Z3363,Z799,Z799⟩,⟨Z1442,Z3904,Z1442,Z1442⟩,(R u41 Z2118 41)⟩,⟨⟨Z335,Z2965,Z335,Z335⟩,⟨Z1016,Z3506,Z1016,Z1016⟩,Z1585,Z2256⟩,⟨⟨Z530,Z3114,Z530,Z530⟩,⟨Z1198,Z3663,Z1198,Z1198⟩,Z1784,Z2389⟩⟩⟩,⟨⟨⟨⟨Z35,Z2425,Z35,Z35⟩,⟨Z574,(R Z3182 u30 30),Z574,Z574⟩,⟨Z1218,Z3713,Z1218,Z1218⟩,(R u40 Z1825 40)⟩,⟨⟨Z174,Z2637,Z174,Z174⟩,⟨Z739,Z3300,Z739,Z739⟩,⟨(R u89 Z1368 89),Z3848,(R u89 Z1368 89),(R u89 Z1368 89)⟩,Z2017⟩,⟨⟨Z276,Z2806,Z276,Z276⟩,⟨Z925,Z3417,Z925,Z925⟩,(R u89 Z1492 89),Z2170⟩,⟨⟨(R u40 Z369 40),Z3016,(R u40 Z369 40),(R u40 Z369 40)⟩,⟨(R Z1067 u17 17),Z3540,(R Z1067 u17 17),(R Z1067 u17 17)⟩,(R Z1628 u30 30),(R u41 Z2288 41)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z2482 u104 104),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z613 u80 80),Z3227,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1240,Z3753,Z1240,Z1240⟩,(R Z1868 u116 116)⟩,⟨⟨Z190,(R u49 Z2682 49),Z190,Z190⟩,⟨Z769,Z3319,Z769,Z769⟩,⟨Z1403,Z3866,Z1403,Z1403⟩,(R u40 Z2035 40)⟩,⟨⟨Z295,Z2829,Z295,Z295⟩,⟨(R Z960 u17 17),Z3443,(R Z960 u17 17),(R Z960 u17 17)⟩,(R u94 Z1546 94),(R u105 Z2207 105)⟩,⟨⟨Z474,Z3052,Z474,Z474⟩,⟨Z1118,Z3579,Z1118,Z1118⟩,Z1725,Z2343⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u49 Z2526 49),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z644 u9 9),Z3261,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u89 Z1272 89),Z3776,(R u89 Z1272 89),(R u89 Z1272 89)⟩,(R (R Z1923 u97 97) u109 109)⟩,⟨⟨(R u65 Z225 65),Z2737,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z786,Z3338,Z786,Z786⟩,⟨Z1429,Z3882,Z1429,Z1429⟩,(R u40 Z2051 40)⟩,⟨⟨Z318,(R (R Z2890 u104 104) u118 118),Z318,Z318⟩,⟨Z992,Z3467,Z992,Z992⟩,Z1563,Z2236⟩,⟨⟨Z503,Z3097,Z503,Z503⟩,⟨Z1170,Z3635,Z1170,Z1170⟩,Z1754,Z2373⟩⟩,⟨⟨⟨Z151,(R u49 Z2586 49),Z151,Z151⟩,⟨(R Z697 u30 30),Z3277,(R Z697 u30 30),(R Z697 u30 30)⟩,⟨(R u94 (R u89 Z1320 89) 94),Z3818,(R u94 (R u89 Z1320 89) 94),(R u94 (R u89 Z1320 89) 94)⟩,Z1968⟩,⟨⟨Z257,Z2757,Z257,Z257⟩,⟨Z896,Z3373,Z896,Z896⟩,⟨Z1446,Z3910,Z1446,Z1446⟩,(R u41 Z2123 41)⟩,⟨⟨Z342,Z2983,Z342,Z342⟩,⟨Z1036,Z3512,Z1036,Z1036⟩,Z1589,Z2260⟩,⟨⟨Z543,(R Z3130 u57 57),Z543,Z543⟩,⟨Z1202,Z3670,Z1202,Z1202⟩,(R Z1789 u33 33),Z2396⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z2429 u109 109),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z578,(R u94 Z3197 94),Z578,Z578⟩,⟨Z1228,Z3722,Z1228,Z1228⟩,Z1834⟩,⟨⟨Z178,Z2641,Z178,Z178⟩,⟨Z745,Z3304,Z745,Z745⟩,⟨(R u89 Z1378 89),Z3854,(R u89 Z1378 89),(R u89 Z1378 89)⟩,Z2021⟩,⟨⟨Z283,Z2813,Z283,Z283⟩,⟨(R Z934 u81 81),Z3424,(R Z934 u81 81),(R Z934 u81 81)⟩,(R u94 Z1534 94),(R u41 Z2174 41)⟩,⟨⟨Z385,(R Z3023 u57 57),Z385,Z385⟩,⟨Z1072,Z3555,Z1072,Z1072⟩,(R Z1632 u30 30),(R u41 Z2295 41)⟩⟩,⟨⟨⟨Z88,(R (R Z2487 u80 80) u104 104),Z88,Z88⟩,⟨(R Z617 u80 80),Z3233,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1244,Z3759,Z1244,Z1244⟩,Z1873⟩,⟨⟨Z194,(R u49 Z2694 49),Z194,Z194⟩,⟨(R Z773 u80 80),Z3323,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1407,Z3870,Z1407,Z1407⟩,(R u40 Z2039 40)⟩,⟨⟨Z303,Z2833,Z303,Z303⟩,⟨Z969,Z3449,Z969,Z969⟩,(R u94 Z1550 94),(R u105 Z2211 105)⟩,⟨⟨Z478,Z3060,Z478,Z478⟩,⟨(R u94 Z1126 94),Z3595,(R u94 Z1126 94),(R u94 Z1126 94)⟩,Z1731,Z2347⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u49 Z2530 49),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z669 u73 73) u109 109),Z3265,(R (R Z669 u73 73) u109 109),(R (R Z669 u73 73) u109 109)⟩,⟨Z1288,Z3783,Z1288,Z1288⟩,Z1934⟩,⟨⟨(R u65 Z232 65),Z2744,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z790,Z3343,Z790,Z790⟩,⟨Z1433,Z3886,Z1433,Z1433⟩,(R u40 Z2056 40)⟩,⟨⟨Z323,Z2957,Z323,Z323⟩,⟨Z999,Z3489,Z999,Z999⟩,Z1570,Z2240⟩,⟨⟨(R Z510 u73 73),(R Z3102 u116 116),(R Z510 u73 73),(R Z510 u73 73)⟩,⟨Z1180,Z3642,Z1180,Z1180⟩,(R Z1761 u97 97),(R Z2378 u109 109)⟩⟩,⟨⟨⟨Z155,Z2600,Z155,Z155⟩,⟨Z706,Z3281,Z706,Z706⟩,⟨(R u89 Z1324 89),Z3824,(R u89 Z1324 89),(R u89 Z1324 89)⟩,(R (R Z1974 u104 104) u118 118)⟩,⟨⟨Z261,Z2790,Z261,Z261⟩,⟨Z900,Z3385,Z900,Z900⟩,⟨(R u25 Z1464 25),Z3916,(R u25 Z1464 25),(R u25 Z1464 25)⟩,Z2143⟩,⟨⟨Z346,Z2987,Z346,Z346⟩,⟨(R Z1040 u116 116),Z3521,(R Z1040 u116 116),(R Z1040 u116 116)⟩,Z1596,Z2264⟩,⟨⟨Z548,Z3146,Z548,Z548⟩,⟨Z1206,Z3690,Z1206,Z1206⟩,Z1798,Z2400⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z2408,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z562 u73 73),Z3163,(R Z562 u73 73),(R Z562 u73 73)⟩,⟨Z1211,Z3699,Z1211,Z1211⟩,Z1809⟩,⟨⟨Z160,(R u113 Z2616 113),Z160,Z160⟩,⟨Z724,Z3292,Z724,Z724⟩,⟨(R u25 Z1352 25),Z3830,(R u25 Z1352 25),(R u25 Z1352 25)⟩,(R u40 Z1986 40)⟩,⟨⟨Z266,Z2795,Z266,Z266⟩,⟨(R Z906 u17 17),Z3394,(R Z906 u17 17),(R Z906 u17 17)⟩,(R u94 (R u89 Z1478 89) 94),(R u105 Z2148 105)⟩,⟨⟨Z351,(R Z2996 u121 121),Z351,Z351⟩,⟨Z1046,Z3530,Z1046,Z1046⟩,Z1601,Z2269⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u40 Z2440 40),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z587,Z3219,Z587,Z587⟩,⟨Z1233,Z3733,Z1233,Z1233⟩,Z1846⟩,⟨⟨Z183,Z2646,Z183,Z183⟩,⟨Z750,Z3309,Z750,Z750⟩,⟨(R u89 Z1383 89),Z3859,(R u89 Z1383 89),(R u89 Z1383 89)⟩,(R Z2026 u104 104)⟩,⟨⟨Z288,Z2819,Z288,Z288⟩,⟨Z944,Z3432,Z944,Z944⟩,(R u94 Z1539 94),(R u41 Z2185 41)⟩,⟨⟨(R (R Z404 u80 80) u104 104),Z3035,(R (R Z404 u80 80) u104 104),(R (R Z404 u80 80) u104 104)⟩,⟨Z1101,Z3564,Z1101,Z1101⟩,(R u94 Z1643 94),Z2333⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u113 Z2506 113),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z627,Z3245,Z627,Z627⟩,⟨Z1249,Z3764,Z1249,Z1249⟩,(R Z1896 u33 33)⟩,⟨⟨(R u1 Z206 1),(R u113 Z2719 113),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z779,Z3328,Z779,Z779⟩,⟨Z1412,Z3875,Z1412,Z1412⟩,(R u40 Z2044 40)⟩,⟨⟨Z308,(R u40 Z2846 40),Z308,Z308⟩,⟨(R Z983 u81 81),Z3456,(R Z983 u81 81),(R Z983 u81 81)⟩,Z1556,Z2229⟩,⟨⟨(R Z484 u9 9),Z3074,(R Z484 u9 9),(R Z484 u9 9)⟩,⟨(R Z1144 u118 118),Z3616,(R Z1144 u118 118),(R Z1144 u118 118)⟩,(R Z1736 u33 33),Z2366⟩⟩,⟨⟨⟨Z139,(R u113 Z2557 113),Z139,Z139⟩,⟨Z680,Z3270,Z680,Z680⟩,⟨(R u25 Z1298 25),Z3793,(R u25 Z1298 25),(R u25 Z1298 25)⟩,(R u40 Z1939 40)⟩,⟨⟨Z244,Z2749,Z244,Z244⟩,⟨Z795,Z3355,Z795,Z795⟩,⟨Z1439,Z3901,Z1439,Z1439⟩,(R u105 Z2101 105)⟩,⟨⟨Z332,Z2962,Z332,Z332⟩,⟨Z1012,Z3500,Z1012,Z1012⟩,Z1582,Z2247⟩,⟨⟨Z520,Z3108,Z520,Z520⟩,⟨Z1195,Z3654,Z1195,Z1195⟩,Z1771,Z2386⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z2416,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z568,Z3179,Z568,Z568⟩,⟨Z1215,Z3706,Z1215,Z1215⟩,Z1818⟩,⟨⟨Z165,Z2634,Z165,Z165⟩,⟨Z736,Z3297,Z736,Z736⟩,⟨(R u25 Z1356 25),Z3843,(R u25 Z1356 25),(R u25 Z1356 25)⟩,Z2014⟩,⟨⟨Z270,Z2803,Z270,Z270⟩,⟨Z921,Z3412,Z921,Z921⟩,(R u89 Z1485 89),(R u105 Z2152 105)⟩,⟨⟨(R u40 Z357 40),Z3005,(R u40 Z357 40),(R u40 Z357 40)⟩,⟨Z1058,Z3536,Z1058,Z1058⟩,Z1605,(R u41 Z2282 41)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z2464,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z599,Z3224,Z599,Z599⟩,⟨Z1237,Z3742,Z1237,Z1237⟩,(R (R Z1865 u104 104) u116 116)⟩,⟨⟨Z187,Z2651,Z187,Z187⟩,⟨Z765,Z3313,Z765,Z765⟩,⟨Z1400,Z3863,Z1400,Z1400⟩,(R u40 Z2032 40)⟩,⟨⟨Z292,Z2823,Z292,Z292⟩,⟨Z954,Z3437,Z954,Z954⟩,(R u94 Z1543 94),(R u105 Z2198 105)⟩,⟨⟨Z471,(R Z3048 u121 121),Z471,Z471⟩,⟨Z1114,Z3572,Z1114,Z1114⟩,(R Z1657 u80 80),Z2340⟩⟩,⟨⟨⟨(R u1 Z104 1),Z2522,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z639 u9 9),Z3258,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨(R u25 Z1257 25),Z3771,(R u25 Z1257 25),(R u25 Z1257 25)⟩,Z1907⟩,⟨⟨(R u1 Z213 1),(R u113 Z2726 113),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z783,Z3333,Z783,Z783⟩,⟨Z1426,Z3879,Z1426,Z1426⟩,(R u40 Z2048 40)⟩,⟨⟨Z315,Z2875,Z315,Z315⟩,⟨(R Z988 u81 81),Z3463,(R Z988 u81 81),(R Z988 u81 81)⟩,Z1560,Z2233⟩,⟨⟨Z499,Z3078,Z499,Z499⟩,⟨Z1164,Z3620,Z1164,Z1164⟩,Z1751,Z2370⟩⟩,⟨⟨⟨Z148,(R u49 Z2577 49),Z148,Z148⟩,⟨(R Z694 u30 30),Z3274,(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R u89 Z1317 89),Z3806,(R u89 Z1317 89),(R u89 Z1317 89)⟩,Z1955⟩,⟨⟨Z251,Z2753,Z251,Z251⟩,⟨Z883,Z3366,Z883,Z883⟩,⟨Z1443,Z3907,Z1443,Z1443⟩,(R u41 Z2119 41)⟩,⟨⟨Z336,Z2966,Z336,Z336⟩,⟨Z1017,Z3508,Z1017,Z1017⟩,Z1586,Z2257⟩,⟨⟨Z531,Z3115,Z531,Z531⟩,⟨Z1199,Z3665,Z1199,Z1199⟩,(R Z1786 u33 33),Z2390⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z2426,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z575,(R Z3183 u30 30),Z575,Z575⟩,⟨Z1219,Z3715,Z1219,Z1219⟩,Z1827⟩,⟨⟨Z175,Z2638,Z175,Z175⟩,⟨Z740,Z3301,Z740,Z740⟩,⟨(R u89 Z1369 89),Z3849,(R u89 Z1369 89),(R u89 Z1369 89)⟩,Z2018⟩,⟨⟨Z277,Z2807,Z277,Z277⟩,⟨Z928,Z3418,Z928,Z928⟩,(R u94 Z1528 94),(R u41 Z2171 41)⟩,⟨⟨Z374,Z3017,Z374,Z374⟩,⟨(R Z1068 u17 17),Z3542,(R Z1068 u17 17),(R Z1068 u17 17)⟩,(R Z1629 u30 30),(R u41 Z2289 41)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z2483 u80 80) u104 104),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z614 u80 80),Z3228,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1241,Z3755,Z1241,Z1241⟩,(R (R Z1869 u104 104) u116 116)⟩,⟨⟨Z191,(R u49 Z2686 49),Z191,Z191⟩,⟨Z770,Z3320,Z770,Z770⟩,⟨Z1404,Z3867,Z1404,Z1404⟩,(R u40 Z2036 40)⟩,⟨⟨Z298,Z2830,Z298,Z298⟩,⟨(R Z962 u17 17),Z3445,(R Z962 u17 17),(R Z962 u17 17)⟩,(R u94 Z1547 94),(R u105 Z2208 105)⟩,⟨⟨Z475,Z3054,Z475,Z475⟩,⟨(R Z1119 u30 30),Z3589,(R Z1119 u30 30),(R Z1119 u30 30)⟩,Z1726,Z2344⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u49 Z2527 49),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z646,Z3262,Z646,Z646⟩,⟨(R u89 Z1273 89),Z3778,(R u89 Z1273 89),(R u89 Z1273 89)⟩,Z1924⟩,⟨⟨(R u65 Z226 65),Z2738,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z787,Z3339,Z787,Z787⟩,⟨Z1430,Z3883,Z1430,Z1430⟩,(R u40 Z2053 40)⟩,⟨⟨Z319,(R (R Z2891 u104 104) u116 116),Z319,Z319⟩,⟨Z993,Z3469,Z993,Z993⟩,Z1567,Z2237⟩,⟨⟨Z504,(R Z3099 u116 116),Z504,Z504⟩,⟨Z1171,Z3637,Z1171,Z1171⟩,Z1755,Z2374⟩⟩,⟨⟨⟨Z152,(R u49 Z2588 49),Z152,Z152⟩,⟨Z702,Z3278,Z702,Z702⟩,⟨(R u94 (R u89 Z1321 89) 94),Z3820,(R u94 (R u89 Z1321 89) 94),(R u94 (R u89 Z1321 89) 94)⟩,(R (R Z1971 u104 104) u118 118)⟩,⟨⟨Z258,Z2759,Z258,Z258⟩,⟨Z897,Z3375,Z897,Z897⟩,⟨Z1447,Z3911,Z1447,Z1447⟩,(R u41 Z2124 41)⟩,⟨⟨Z343,Z2984,Z343,Z343⟩,⟨(R Z1037 u116 116),Z3514,(R Z1037 u116 116),(R Z1037 u116 116)⟩,Z1593,Z2261⟩,⟨⟨Z544,(R Z3131 u57 57),Z544,Z544⟩,⟨Z1203,Z3672,Z1203,Z1203⟩,(R Z1791 u33 33),Z2397⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R Z2431 u109 109),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z579,(R u94 Z3200 94),Z579,Z579⟩,⟨Z1229,Z3724,Z1229,Z1229⟩,(R u40 Z1835 40)⟩,⟨⟨Z179,Z2642,Z179,Z179⟩,⟨Z746,Z3305,Z746,Z746⟩,⟨(R u89 Z1379 89),Z3855,(R u89 Z1379 89),(R u89 Z1379 89)⟩,Z2022⟩,⟨⟨Z284,Z2815,Z284,Z284⟩,⟨Z936,Z3425,Z936,Z936⟩,(R u94 Z1535 94),(R u41 Z2181 41)⟩,⟨⟨Z391,(R Z3025 u57 57),Z391,Z391⟩,⟨Z1078,Z3557,Z1078,Z1078⟩,(R u94 Z1634 94),Z2300⟩⟩,⟨⟨⟨(R u1 Z90 1),(R u49 Z2490 49),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z618,Z3234,Z618,Z618⟩,⟨Z1245,Z3760,Z1245,Z1245⟩,Z1874⟩,⟨⟨(R u1 Z195 1),(R u49 Z2699 49),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z774 u80 80),Z3324,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1408,Z3871,Z1408,Z1408⟩,(R u40 Z2040 40)⟩,⟨⟨Z304,Z2835,Z304,Z304⟩,⟨Z970,Z3451,Z970,Z970⟩,(R u94 Z1551 94),(R u105 Z2212 105)⟩,⟨⟨Z479,Z3061,Z479,Z479⟩,⟨(R u94 Z1129 94),Z3596,(R u94 Z1129 94),(R u94 Z1129 94)⟩,Z1732,Z2348⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u49 Z2531 49),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z670 u73 73) u109 109),Z3266,(R (R Z670 u73 73) u109 109),(R (R Z670 u73 73) u109 109)⟩,⟨(R u25 Z1290 25),Z3784,(R u25 Z1290 25),(R u25 Z1290 25)⟩,(R u40 Z1935 40)⟩,⟨⟨(R u65 Z233 65),Z2745,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z791,Z3345,Z791,Z791⟩,⟨Z1434,Z3893,Z1434,Z1434⟩,(R u41 Z2085 41)⟩,⟨⟨Z328,Z2958,Z328,Z328⟩,⟨Z1005,Z3491,Z1005,Z1005⟩,Z1571,Z2241⟩,⟨⟨Z512,(R Z3103 u116 116),Z512,Z512⟩,⟨Z1182,Z3644,Z1182,Z1182⟩,(R Z1762 u97 97),(R Z2380 u109 109)⟩⟩,⟨⟨⟨Z156,(R u113 Z2612 113),Z156,Z156⟩,⟨(R u94 Z707 94),Z3282,(R u94 Z707 94),(R u94 Z707 94)⟩,⟨Z1341,Z3826,Z1341,Z1341⟩,(R (R Z1976 u104 104) u118 118)⟩,⟨⟨Z262,Z2791,Z262,Z262⟩,⟨Z901,Z3388,Z901,Z901⟩,(R u25 Z1465 25),(R u105 Z2144 105)⟩,⟨⟨Z347,Z2990,Z347,Z347⟩,⟨(R Z1041 u116 116),Z3522,(R Z1041 u116 116),(R Z1041 u116 116)⟩,Z1597,Z2265⟩,⟨⟨Z556,(R (R Z3154 u109 109) u121 121),Z556,Z556⟩,⟨Z1207,Z3691,Z1207,Z1207⟩,Z1799,Z2401⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z2413,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z564 u73 73),Z3164,(R Z564 u73 73),(R Z564 u73 73)⟩,⟨Z1212,Z3701,Z1212,Z1212⟩,Z1810⟩,⟨⟨Z161,(R u113 Z2617 113),Z161,Z161⟩,⟨Z727,Z3293,Z727,Z727⟩,⟨(R u25 Z1353 25),Z3831,(R u25 Z1353 25),(R u25 Z1353 25)⟩,(R u40 Z1987 40)⟩,⟨⟨Z267,Z2796,Z267,Z267⟩,⟨(R Z907 u17 17),Z3395,(R Z907 u17 17),(R Z907 u17 17)⟩,(R u94 (R u89 Z1479 89) 94),(R u105 Z2149 105)⟩,⟨⟨Z352,(R Z2997 u121 121),Z352,Z352⟩,⟨Z1051,Z3531,Z1051,Z1051⟩,Z1602,Z2272⟩⟩,⟨⟨⟨Z61,(R u40 Z2446 40),Z61,Z61⟩,⟨Z588,Z3220,Z588,Z588⟩,⟨Z1234,Z3735,Z1234,Z1234⟩,Z1848⟩,⟨⟨Z184,Z2647,Z184,Z184⟩,⟨Z761,Z3310,Z761,Z761⟩,⟨Z1392,Z3860,Z1392,Z1392⟩,(R Z2027 u104 104)⟩,⟨⟨Z289,Z2820,Z289,Z289⟩,⟨Z945,Z3433,Z945,Z945⟩,(R u94 Z1540 94),(R u41 Z2186 41)⟩,⟨⟨(R (R Z405 u80 80) u104 104),Z3042,(R (R Z405 u80 80) u104 104),(R (R Z405 u80 80) u104 104)⟩,⟨Z1102,Z3566,Z1102,Z1102⟩,(R u94 Z1645 94),Z2337⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u113 Z2507 113),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z628,Z3246,Z628,Z628⟩,⟨Z1252,Z3765,Z1252,Z1252⟩,(R Z1897 u33 33)⟩,⟨⟨(R u1 Z207 1),(R u113 Z2720 113),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z780,Z3330,Z780,Z780⟩,⟨Z1413,Z3876,Z1413,Z1413⟩,(R u40 Z2045 40)⟩,⟨⟨Z309,(R u40 Z2852 40),Z309,Z309⟩,⟨(R Z984 u81 81),Z3458,(R Z984 u81 81),(R Z984 u81 81)⟩,Z1557,Z2230⟩,⟨⟨Z496,Z3075,Z496,Z496⟩,⟨Z1148,Z3617,Z1148,Z1148⟩,(R Z1737 u33 33),Z2367⟩⟩,⟨⟨⟨Z141,(R u113 Z2558 113),Z141,Z141⟩,⟨Z689,Z3271,Z689,Z689⟩,⟨(R Z1314 u30 30),Z3794,(R Z1314 u30 30),(R Z1314 u30 30)⟩,(R u40 Z1940 40)⟩,⟨⟨Z247,Z2750,Z247,Z247⟩,⟨Z796,Z3359,Z796,Z796⟩,⟨Z1440,Z3902,Z1440,Z1440⟩,(R (R (R u105 (R (R Z2116 u73 73) u97 97) 105) u109 109) u121 121)⟩,⟨⟨Z333,Z2963,Z333,Z333⟩,⟨Z1014,Z3503,Z1014,Z1014⟩,Z1583,Z2254⟩,⟨⟨Z522,Z3109,Z522,Z522⟩,⟨Z1196,Z3656,Z1196,Z1196⟩,Z1774,Z2387⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z2417,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z569,(R Z3180 u30 30),Z569,Z569⟩,⟨Z1216,Z3708,Z1216,Z1216⟩,(R u40 Z1823 40)⟩,⟨⟨Z172,Z2635,Z172,Z172⟩,⟨Z737,Z3298,Z737,Z737⟩,⟨(R u25 Z1357 25),Z3845,(R u25 Z1357 25),(R u25 Z1357 25)⟩,Z2015⟩,⟨⟨Z272,Z2804,Z272,Z272⟩,⟨Z922,Z3413,Z922,Z922⟩,(R u89 Z1486 89),(R u105 Z2153 105)⟩,⟨⟨(R u40 Z366 40),Z3006,(R u40 Z366 40),(R u40 Z366 40)⟩,⟨(R Z1064 u17 17),Z3538,(R Z1064 u17 17),(R Z1064 u17 17)⟩,Z1606,(R u41 Z2283 41)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z2467,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z600,Z3225,Z600,Z600⟩,⟨Z1238,Z3746,Z1238,Z1238⟩,(R Z1866 u104 104)⟩,⟨⟨Z188,Z2652,Z188,Z188⟩,⟨Z767,Z3317,Z767,Z767⟩,⟨Z1401,Z3864,Z1401,Z1401⟩,(R u40 Z2033 40)⟩,⟨⟨Z293,Z2827,Z293,Z293⟩,⟨Z955,Z3439,Z955,Z955⟩,(R u94 Z1544 94),(R u105 Z2199 105)⟩,⟨⟨Z472,(R Z3049 u121 121),Z472,Z472⟩,⟨(R Z1116 u30 30),Z3575,(R Z1116 u30 30),(R Z1116 u30 30)⟩,Z1712,Z2341⟩⟩,⟨⟨⟨Z113,(R u49 Z2524 49),Z113,Z113⟩,⟨(R Z640 u9 9),Z3259,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨(R u25 Z1261 25),Z3773,(R u25 Z1261 25),(R u25 Z1261 25)⟩,Z1913⟩,⟨⟨Z218,(R Z2731 u118 118),Z218,Z218⟩,⟨Z784,Z3335,Z784,Z784⟩,⟨Z1427,Z3880,Z1427,Z1427⟩,(R u40 Z2049 40)⟩,⟨⟨Z316,(R (R (R Z2887 u104 104) u116 116) u118 118),Z316,Z316⟩,⟨Z989,Z3464,Z989,Z989⟩,Z1561,Z2234⟩,⟨⟨Z500,Z3079,Z500,Z500⟩,⟨Z1166,Z3632,Z1166,Z1166⟩,Z1752,Z2371⟩⟩,⟨⟨⟨Z149,(R u49 Z2578 49),Z149,Z149⟩,⟨(R Z695 u30 30),Z3275,(R Z695 u30 30),(R Z695 u30 30)⟩,⟨(R u89 Z1318 89),Z3813,(R u89 Z1318 89),(R u89 Z1318 89)⟩,Z1957⟩,⟨⟨Z255,Z2754,Z255,Z255⟩,⟨Z894,Z3368,Z894,Z894⟩,⟨Z1444,Z3908,Z1444,Z1444⟩,(R u41 Z2120 41)⟩,⟨⟨Z340,(R Z2970 u57 57),Z340,Z340⟩,⟨Z1021,Z3509,Z1021,Z1021⟩,Z1587,Z2258⟩,⟨⟨(R Z536 u9 9),Z3119,(R Z536 u9 9),(R Z536 u9 9)⟩,⟨Z1200,Z3666,Z1200,Z1200⟩,(R Z1787 u33 33),Z2391⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z2427,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z576,(R Z3184 u30 30),Z576,Z576⟩,⟨Z1220,Z3716,Z1220,Z1220⟩,Z1828⟩,⟨⟨Z176,Z2639,Z176,Z176⟩,⟨Z741,Z3302,Z741,Z741⟩,⟨(R u89 Z1370 89),Z3850,(R u89 Z1370 89),(R u89 Z1370 89)⟩,Z2019⟩,⟨⟨Z281,Z2808,Z281,Z281⟩,⟨(R Z930 u81 81),Z3420,(R Z930 u81 81),(R Z930 u81 81)⟩,(R u94 Z1529 94),(R u41 Z2172 41)⟩,⟨⟨Z380,Z3018,Z380,Z380⟩,⟨Z1070,Z3543,Z1070,Z1070⟩,(R Z1630 u30 30),(R u41 Z2293 41)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z2485 u80 80) u104 104),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z615,Z3229,Z615,Z615⟩,⟨Z1242,Z3756,Z1242,Z1242⟩,(R (R Z1870 u104 104) u116 116)⟩,⟨⟨Z192,(R u49 Z2688 49),Z192,Z192⟩,⟨(R Z771 u80 80),Z3321,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1405,Z3868,Z1405,Z1405⟩,(R u40 Z2037 40)⟩,⟨⟨Z300,Z2831,Z300,Z300⟩,⟨Z967,Z3446,Z967,Z967⟩,(R u94 Z1548 94),(R u105 Z2209 105)⟩,⟨⟨Z476,Z3055,Z476,Z476⟩,⟨(R Z1121 u30 30),Z3591,(R Z1121 u30 30),(R Z1121 u30 30)⟩,Z1727,Z2345⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u49 Z2528 49),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z647,Z3263,Z647,Z647⟩,⟨(R u89 Z1277 89),Z3780,(R u89 Z1277 89),(R u89 Z1277 89)⟩,(R u40 Z1926 40)⟩,⟨⟨(R u65 Z227 65),Z2742,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z788,Z3340,Z788,Z788⟩,⟨Z1431,Z3884,Z1431,Z1431⟩,(R u40 Z2054 40)⟩,⟨⟨Z320,(R (R (R Z2892 u104 104) u116 116) u118 118),Z320,Z320⟩,⟨Z997,Z3470,Z997,Z997⟩,Z1568,Z2238⟩,⟨⟨(R Z506 u73 73),(R Z3100 u116 116),(R Z506 u73 73),(R Z506 u73 73)⟩,⟨Z1172,Z3639,Z1172,Z1172⟩,Z1756,Z2375⟩⟩,⟨⟨⟨Z153,(R u49 Z2590 49),Z153,Z153⟩,⟨(R u94 Z703 94),Z3279,(R u94 Z703 94),(R u94 Z703 94)⟩,⟨(R u89 Z1322 89),Z3822,(R u89 Z1322 89),(R u89 Z1322 89)⟩,(R Z1972 u104 104)⟩,⟨⟨Z259,Z2787,Z259,Z259⟩,⟨Z898,Z3376,Z898,Z898⟩,⟨(R u25 Z1459 25),Z3914,(R u25 Z1459 25),(R u25 Z1459 25)⟩,(R u41 Z2125 41)⟩,⟨⟨Z344,Z2985,Z344,Z344⟩,⟨(R Z1038 u116 116),Z3515,(R Z1038 u116 116),(R Z1038 u116 116)⟩,Z1594,Z2262⟩,⟨⟨Z545,Z3133,Z545,Z545⟩,⟨Z1204,Z3680,Z1204,Z1204⟩,Z1796,Z2398⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R Z2434 u109 109),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z580,(R u94 Z3203 94),Z580,Z580⟩,⟨Z1230,Z3725,Z1230,Z1230⟩,(R u40 Z1836 40)⟩,⟨⟨Z180,Z2643,Z180,Z180⟩,⟨Z747,Z3306,Z747,Z747⟩,⟨(R u89 Z1380 89),Z3856,(R u89 Z1380 89),(R u89 Z1380 89)⟩,Z2023⟩,⟨⟨Z285,Z2816,Z285,Z285⟩,⟨Z941,Z3427,Z941,Z941⟩,(R u94 Z1536 94),(R u41 Z2182 41)⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z3031,(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨(R Z1093 u81 81),Z3559,(R Z1093 u81 81),(R Z1093 u81 81)⟩,(R u94 Z1636 94),Z2329⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u49 Z2491 49),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z620,Z3235,Z620,Z620⟩,⟨Z1246,Z3761,Z1246,Z1246⟩,Z1879⟩,⟨⟨(R u1 Z199 1),(R u49 Z2700 49),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R Z775 u80 80),Z3325,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1409,Z3872,Z1409,Z1409⟩,(R u40 Z2041 40)⟩,⟨⟨Z305,Z2839,Z305,Z305⟩,⟨Z971,Z3452,Z971,Z971⟩,(R u94 Z1552 94),Z2221⟩,⟨⟨(R Z480 u9 9),Z3066,(R Z480 u9 9),(R Z480 u9 9)⟩,⟨Z1133,Z3613,Z1133,Z1133⟩,(R Z1733 u33 33),Z2349⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u49 Z2532 49),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z671,Z3267,Z671,Z671⟩,⟨(R u25 Z1291 25),Z3787,(R u25 Z1291 25),(R u25 Z1291 25)⟩,(R u40 Z1936 40)⟩,⟨⟨(R u65 Z237 65),Z2746,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z792,Z3347,Z792,Z792⟩,⟨Z1436,Z3896,Z1436,Z1436⟩,(R u41 Z2086 41)⟩,⟨⟨Z329,Z2959,Z329,Z329⟩,⟨Z1009,Z3493,Z1009,Z1009⟩,Z1572,Z2242⟩,⟨⟨Z517,(R Z3104 u116 116),Z517,Z517⟩,⟨Z1183,Z3647,Z1183,Z1183⟩,(R Z1763 u97 97),Z2382⟩⟩,⟨⟨⟨Z157,(R u113 Z2613 113),Z157,Z157⟩,⟨(R u94 Z714 94),Z3283,(R u94 Z714 94),(R u94 Z714 94)⟩,⟨(R u25 Z1342 25),Z3827,(R u25 Z1342 25),(R u25 Z1342 25)⟩,Z1977⟩,⟨⟨Z263,Z2792,Z263,Z263⟩,⟨Z902,Z3390,Z902,Z902⟩,(R u25 Z1466 25),(R u105 Z2145 105)⟩,⟨⟨Z348,Z2992,Z348,Z348⟩,⟨Z1042,Z3524,Z1042,Z1042⟩,Z1598,Z2266⟩,⟨⟨Z557,(R (R Z3156 u109 109) u121 121),Z557,Z557⟩,⟨Z1208,Z3692,Z1208,Z1208⟩,Z1800,Z2402⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),Z2414,(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,⟨Z565,Z3166,Z565,Z565⟩,⟨Z1213,Z3703,Z1213,Z1213⟩,(R Z1815 u97 97)⟩,⟨⟨Z163,(R Z2626 u116 116),Z163,Z163⟩,⟨Z728,Z3295,Z728,Z728⟩,⟨(R u25 Z1354 25),Z3832,(R u25 Z1354 25),(R u25 Z1354 25)⟩,Z1995⟩,⟨⟨Z268,Z2797,Z268,Z268⟩,⟨(R Z908 u17 17),Z3397,(R Z908 u17 17),(R Z908 u17 17)⟩,(R u94 (R u89 Z1480 89) 94),(R u105 Z2150 105)⟩,⟨⟨Z353,Z2999,Z353,Z353⟩,⟨Z1056,Z3533,Z1056,Z1056⟩,Z1603,Z2273⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u40 Z2449 40),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z590,Z3222,Z590,Z590⟩,⟨Z1235,Z3738,Z1235,Z1235⟩,Z1853⟩,⟨⟨Z185,Z2648,Z185,Z185⟩,⟨Z763,Z3311,Z763,Z763⟩,⟨Z1394,Z3861,Z1394,Z1394⟩,(R Z2028 u104 104)⟩,⟨⟨Z290,Z2821,Z290,Z290⟩,⟨Z946,Z3434,Z946,Z946⟩,(R u94 Z1541 94),Z2195⟩,⟨⟨Z459,Z3044,Z459,Z459⟩,⟨Z1105,Z3569,Z1105,Z1105⟩,(R u94 Z1647 94),Z2338⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u113 Z2511 113),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z633,Z3247,Z633,Z633⟩,⟨Z1253,Z3767,Z1253,Z1253⟩,Z1900⟩,⟨⟨(R u1 Z211 1),(R u113 Z2724 113),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z781,Z3331,Z781,Z781⟩,⟨Z1414,Z3877,Z1414,Z1414⟩,(R u40 Z2046 40)⟩,⟨⟨Z310,(R u40 Z2856 40),Z310,Z310⟩,⟨(R Z985 u81 81),Z3460,(R Z985 u81 81),(R Z985 u81 81)⟩,Z1558,Z2231⟩,⟨⟨Z497,Z3076,Z497,Z497⟩,⟨Z1160,Z3618,Z1160,Z1160⟩,Z1749,Z2368⟩⟩,⟨⟨⟨Z146,(R (R Z2574 u116 116) u118 118),Z146,Z146⟩,⟨(R Z692 u30 30),Z3272,(R Z692 u30 30),(R Z692 u30 30)⟩,⟨(R u94 (R u89 Z1315 89) 94),Z3797,(R u94 (R u89 Z1315 89) 94),(R u94 (R u89 Z1315 89) 94)⟩,Z1943⟩,⟨⟨Z249,Z2751,Z249,Z249⟩,⟨Z797,Z3361,Z797,Z797⟩,⟨Z1441,Z3903,Z1441,Z1441⟩,Z2117⟩,⟨⟨Z334,Z2964,Z334,Z334⟩,⟨Z1015,Z3505,Z1015,Z1015⟩,Z1584,Z2255⟩,⟨⟨Z529,Z3113,Z529,Z529⟩,⟨Z1197,Z3661,Z1197,Z1197⟩,Z1783,Z2388⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),Z2418,(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97)⟩,⟨Z573,(R Z3181 u30 30),Z573,Z573⟩,⟨Z1217,Z3710,Z1217,Z1217⟩,(R u40 Z1824 40)⟩,⟨⟨Z173,Z2636,Z173,Z173⟩,⟨Z738,Z3299,Z738,Z738⟩,⟨Z1366,Z3847,Z1366,Z1366⟩,Z2016⟩,⟨⟨Z275,Z2805,Z275,Z275⟩,⟨Z924,Z3415,Z924,Z924⟩,(R u89 Z1490 89),Z2169⟩,⟨⟨Z367,Z3009,Z367,Z367⟩,⟨(R Z1065 u17 17),Z3539,(R Z1065 u17 17),(R Z1065 u17 17)⟩,(R Z1627 u30 30),(R u41 Z2287 41)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z2473,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z612 u80 80),Z3226,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1239,Z3752,Z1239,Z1239⟩,(R (R Z1867 u104 104) u116 116)⟩,⟨⟨Z189,Z2681,Z189,Z189⟩,⟨Z768,Z3318,Z768,Z768⟩,⟨Z1402,Z3865,Z1402,Z1402⟩,(R u40 Z2034 40)⟩,⟨⟨Z294,Z2828,Z294,Z294⟩,⟨Z956,Z3441,Z956,Z956⟩,(R u94 Z1545 94),(R u105 Z2200 105)⟩,⟨⟨Z473,(R Z3051 u121 121),Z473,Z473⟩,⟨(R Z1117 u30 30),Z3578,(R Z1117 u30 30),(R Z1117 u30 30)⟩,Z1724,Z2342⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u49 Z2525 49),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z643 u9 9),Z3260,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R (R u25 (R (R Z1271 u9 9) u17 17) 25) u57 57),Z3774,(R (R u25 (R (R Z1271 u9 9) u17 17) 25) u57 57),(R (R u25 (R (R Z1271 u9 9) u17 17) 25) u57 57)⟩,(R (R Z1922 u97 97) u109 109)⟩,⟨⟨(R u65 Z221 65),Z2736,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z785,Z3337,Z785,Z785⟩,⟨Z1428,Z3881,Z1428,Z1428⟩,(R u40 Z2050 40)⟩,⟨⟨Z317,(R (R (R Z2889 u104 104) u116 116) u118 118),Z317,Z317⟩,⟨Z991,Z3465,Z991,Z991⟩,Z1562,Z2235⟩,⟨⟨Z501,Z3091,Z501,Z501⟩,⟨Z1169,Z3633,Z1169,Z1169⟩,Z1753,Z2372⟩⟩,⟨⟨⟨Z150,(R u49 Z2579 49),Z150,Z150⟩,⟨(R Z696 u30 30),Z3276,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R u94 (R u89 Z1319 89) 94),Z3816,(R u94 (R u89 Z1319 89) 94),(R u94 (R u89 Z1319 89) 94)⟩,Z1959⟩,⟨⟨Z256,Z2755,Z256,Z256⟩,⟨Z895,Z3372,Z895,Z895⟩,⟨Z1445,Z3909,Z1445,Z1445⟩,(R u41 Z2121 41)⟩,⟨⟨Z341,(R Z2971 u57 57),Z341,Z341⟩,⟨Z1032,Z3510,Z1032,Z1032⟩,Z1588,Z2259⟩,⟨⟨(R Z538 u9 9),Z3121,(R Z538 u9 9),(R Z538 u9 9)⟩,⟨Z1201,Z3668,Z1201,Z1201⟩,(R Z1788 u33 33),Z2392⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z2428,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z577,(R u94 Z3194 94),Z577,Z577⟩,⟨Z1221,Z3719,Z1221,Z1221⟩,(R u40 Z1831 40)⟩,⟨⟨Z177,Z2640,Z177,Z177⟩,⟨Z742,Z3303,Z742,Z742⟩,⟨(R u89 Z1371 89),Z3852,(R u89 Z1371 89),(R u89 Z1371 89)⟩,Z2020⟩,⟨⟨Z282,Z2810,Z282,Z282⟩,⟨(R Z933 u81 81),Z3422,(R Z933 u81 81),(R Z933 u81 81)⟩,(R u94 Z1530 94),(R u41 Z2173 41)⟩,⟨⟨Z382,Z3019,Z382,Z382⟩,⟨Z1071,Z3553,Z1071,Z1071⟩,Z1631,(R u41 Z2294 41)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z2486 u80 80) u104 104),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z616 u80 80),Z3232,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1243,Z3758,Z1243,Z1243⟩,Z1871⟩,⟨⟨Z193,(R u49 Z2692 49),Z193,Z193⟩,⟨(R Z772 u80 80),Z3322,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1406,Z3869,Z1406,Z1406⟩,(R u40 Z2038 40)⟩,⟨⟨Z302,Z2832,Z302,Z302⟩,⟨Z968,Z3447,Z968,Z968⟩,(R u94 Z1549 94),(R u105 Z2210 105)⟩,⟨⟨Z477,Z3056,Z477,Z477⟩,⟨Z1122,Z3593,Z1122,Z1122⟩,Z1728,Z2346⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u49 Z2529 49),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z658,Z3264,Z658,Z658⟩,⟨(R (R u89 (R (R Z1287 u73 73) u81 81) 89) u121 121),Z3782,(R (R u89 (R (R Z1287 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1287 u73 73) u81 81) 89) u121 121)⟩,Z1933⟩,⟨⟨(R u65 Z231 65),Z2743,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z789,Z3341,Z789,Z789⟩,⟨Z1432,Z3885,Z1432,Z1432⟩,(R u40 Z2055 40)⟩,⟨⟨Z322,Z2946,Z322,Z322⟩,⟨Z998,Z3488,Z998,Z998⟩,Z1569,Z2239⟩,⟨⟨(R Z509 u73 73),Z3101,(R Z509 u73 73),(R Z509 u73 73)⟩,⟨Z1173,Z3641,Z1173,Z1173⟩,Z1757,(R Z2376 u109 109)⟩⟩,⟨⟨⟨Z154,(R u49 Z2591 49),Z154,Z154⟩,⟨(R u94 Z705 94),Z3280,(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R u89 Z1323 89),Z3823,(R u89 Z1323 89),(R u89 Z1323 89)⟩,(R (R Z1973 u104 104) u118 118)⟩,⟨⟨Z260,Z2789,Z260,Z260⟩,⟨Z899,Z3378,Z899,Z899⟩,⟨(R u25 Z1460 25),Z3915,(R u25 Z1460 25),(R u25 Z1460 25)⟩,(R u41 Z2127 41)⟩,⟨⟨Z345,Z2986,Z345,Z345⟩,⟨(R Z1039 u116 116),Z3519,(R Z1039 u116 116),(R Z1039 u116 116)⟩,Z1595,Z2263⟩,⟨⟨Z547,Z3135,Z547,Z547⟩,⟨Z1205,Z3689,Z1205,Z1205⟩,Z1797,Z2399⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z2435,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z581,(R Z3205 u118 118),Z581,Z581⟩,⟨Z1231,Z3726,Z1231,Z1231⟩,(R u40 Z1837 40)⟩,⟨⟨Z181,Z2644,Z181,Z181⟩,⟨Z748,Z3307,Z748,Z748⟩,⟨(R u89 Z1381 89),Z3857,(R u89 Z1381 89),(R u89 Z1381 89)⟩,(R Z2024 u104 104)⟩,⟨⟨Z286,Z2817,Z286,Z286⟩,⟨Z942,Z3428,Z942,Z942⟩,(R u94 Z1537 94),(R u41 Z2183 41)⟩,⟨⟨(R Z402 u104 104),Z3032,(R Z402 u104 104),(R Z402 u104 104)⟩,⟨(R Z1094 u81 81),Z3560,(R Z1094 u81 81),(R Z1094 u81 81)⟩,Z1639,Z2331⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u49 Z2495 49),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z621,Z3236,Z621,Z621⟩,⟨Z1247,Z3762,Z1247,Z1247⟩,(R Z1893 u33 33)⟩,⟨⟨(R u1 Z200 1),Z2705,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z776,Z3326,Z776,Z776⟩,⟨Z1410,Z3873,Z1410,Z1410⟩,(R u40 Z2042 40)⟩,⟨⟨Z306,Z2840,Z306,Z306⟩,⟨Z972,Z3454,Z972,Z972⟩,Z1553,Z2223⟩,⟨⟨(R Z481 u9 9),Z3068,(R Z481 u9 9),(R Z481 u9 9)⟩,⟨(R u94 Z1135 94),Z3614,(R u94 Z1135 94),(R u94 Z1135 94)⟩,(R Z1734 u33 33),Z2350⟩⟩,⟨⟨⟨(R u65 Z129 65),Z2548,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z676,Z3268,Z676,Z676⟩,⟨(R u25 Z1296 25),Z3789,(R u25 Z1296 25),(R u25 Z1296 25)⟩,(R u40 Z1937 40)⟩,⟨⟨(R u65 Z238 65),Z2747,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z793,Z3351,Z793,Z793⟩,⟨Z1437,Z3897,Z1437,Z1437⟩,(R u41 Z2090 41)⟩,⟨⟨Z330,Z2960,Z330,Z330⟩,⟨Z1010,Z3495,Z1010,Z1010⟩,Z1573,Z2243⟩,⟨⟨Z518,Z3105,Z518,Z518⟩,⟨Z1187,Z3649,Z1187,Z1187⟩,Z1765,Z2384⟩⟩,⟨⟨⟨Z158,(R u113 Z2614 113),Z158,Z158⟩,⟨(R u94 Z717 94),Z3284,(R u94 Z717 94),(R u94 Z717 94)⟩,⟨(R u25 Z1343 25),Z3828,(R u25 Z1343 25),(R u25 Z1343 25)⟩,(R u40 Z1984 40)⟩,⟨⟨Z264,Z2793,Z264,Z264⟩,⟨Z903,Z3392,Z903,Z903⟩,(R Z1471 u30 30),(R u105 Z2146 105)⟩,⟨⟨Z349,(R Z2994 u121 121),Z349,Z349⟩,⟨Z1044,Z3525,Z1044,Z1044⟩,Z1599,Z2267⟩,⟨⟨(R Z559 u73 73),(R (R Z3157 u109 109) u121 121),(R Z559 u73 73),(R Z559 u73 73)⟩,⟨Z1209,Z3694,Z1209,Z1209⟩,Z1801,Z2403⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p685280 ok685280)
