import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
import Mathlib
namespace Q7.Orbit344456
def adjacent (p x : Nat) : Bool := [1,2,4,8,16,32].contains (p ^^^ x)

def odd6 (x : Nat) : Bool :=
  ((List.range 6).countP x.testBit % 2 == 1)


-- Only the disjoint successive pairs of the projected walk are needed.
def paired : List Nat → Prop
  | [] => True
  | [_] => False
  | x :: y :: xs => adjacent x y = true ∧ paired xs




private theorem flip (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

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

private theorem partition (s w : List Nat) (p : Nat → Bool) :
    (s.filter w.contains).countP p + (s.filter (fun x => !w.contains x)).countP p =
      s.countP p := by
  induction s with
  | nil => simp
  | cons x xs ih =>
    cases e : w.contains x <;> simp only [List.filter_cons, e, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.countP_cons] <;> omega

private theorem subsetCount (s w : List Nat) (p : Nat → Bool) (ns : s.Nodup) :
    (s.filter w.contains).countP p ≤ w.countP p := by
  simp only [List.countP_eq_length_filter]
  apply List.Nodup.length_le_of_subset
    ((ns.sublist List.filter_sublist).sublist List.filter_sublist)
  intro x hx
  simp only [List.mem_filter, List.contains_iff_mem] at hx ⊢
  exact ⟨hx.1.2,hx.2⟩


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

def mult (z : Nat) := (adjacent 0 z).toNat + (adjacent 17 z).toNat + (adjacent 33 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 0) +
      (l.filter w.contains).countP (adjacent 17) +
      (l.filter w.contains).countP (adjacent 33) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 0 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 17 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 33 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0, 17, 33, 62], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs true
  have paid := charge w (columns true)
  have total : (columns true).countP (fun z => decide (0 < mult z)) + allowance = 14 := by decide +kernel
  have bound (p : Nat) (hp : p ∈ [0, 17, 33, 62]) :
      ((columns true).filter w.contains).countP (adjacent p) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (degree p hp)
  have h0 := bound 0 (by decide)
  have h1 := bound 17 (by decide)
  have h2 := bound 33 (by decide)
  unfold PoolCut
  omega
end Q7.Orbit344456
namespace Q7.Orbit344456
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
    (ports : Ports p a b c d e len = [0, 17, 33, 62]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x (ports.symm ▸ hx))

end Q7.Orbit344456
namespace Cert344456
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
end Cert344456
namespace Cert344456
open Q7.Orbit344456
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0, 17, 33, 62]
def pin (x : Nat) := ports.contains x
def goodNs (x : Nat) (ns : List Nat) : Prop :=
  ns.Nodup ∧ ∀ y ∈ ns, adjacent x y = true
instance (x ns) : Decidable (goodNs x ns) := by unfold goodNs; infer_instance

def present (f : Assignment) (x : Nat) := f (slot x 0) = true ∨ f (slot x 1) = true

def project (x : Nat) := (x-1)%64
def sheet (x : Nat) := (x-1)/64
def near (x y : Nat) : Bool :=
  if sheet x = sheet y then adjacent (project x) (project y) else project x == project y
def cycleOK (xs : List Nat) := xs ≠ [] ∧ xs.Nodup ∧
    ∀ x ∈ xs, 1 ≤ x ∧ x ≤ 128 ∧ 2 ≤ (xs.filter (near x)).length
instance (xs) : Decidable (cycleOK xs) := by unfold cycleOK; infer_instance

def eligible (x s : Nat) := x ∈ columns true ∧ s<2 ∧ mult x ≠ 1
instance (x s) : Decidable (eligible x s) := by unfold eligible; infer_instance
def satisfied (f : Assignment) (x s : Nat) :=
  if mult x = 0 then present f x else f (slot x s) ≠ true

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
  forest : ∀ xs, cycleOK xs → (∀ x ∈ xs, f x = true) → False
  unit : ∀ x s, eligible x s → allowance = 0 ∨ 3 ≤ mult x → satisfied f x s
  pair : ∀ x s y t, eligible x s → eligible y t → x ≠ y → satisfied f x s ∨ satisfied f y t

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
theorem cycleC (xs : List Nat) (h : cycleOK xs) : Valid f (lits neg xs) := by
  apply Classical.byContradiction
  intro no
  apply m.forest xs h
  intro x hx
  exact Classical.byContradiction (fun ne => no (anyOk (g:=neg) hx (negOk ne)))
def atom (x s : Nat) := if mult x = 0 then both x else neg (slot x s)
omit m in
theorem atomOk (x s : Nat) (h : satisfied f x s) : Valid f (atom x s) := by
  unfold satisfied at h
  unfold atom
  split
  · rename_i z
    rw [if_pos z] at h
    exact h.elim (fun a => left (posOk a)) (fun a => right (posOk a))
  · rename_i z
    rw [if_neg z] at h
    exact negOk h
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem unitC (x s : Nat) (h : eligible x s ∧ (allowance = 0 ∨ 3 ≤ mult x)) :
    Valid f (atom x s) := atomOk _ _ (m.unit x s h.1 h.2)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pairC (x s y t : Nat) (h : eligible x s ∧ eligible y t ∧ x ≠ y) :
    Valid f (atom x s ||| atom y t) := by
  rcases m.pair x s y t h.1 h.2.1 h.2.2 with a|a
  · exact left (atomOk _ _ a)
  · exact right (atomOk _ _ a)
end Model
end Cert344456
namespace Q7.Orbit344456
open Cert344456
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
end Q7.Orbit344456
namespace Q7.Orbit344456
open Cert344456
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
end Q7.Orbit344456
namespace Q7.Orbit344456
open Cert344456

variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 17 33 62 = [3, 4, 4, 4, 5, 6] := by decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.forest (h : Physical t p) (xs : List Nat) (ok : cycleOK xs)
    (all : ∀ x ∈ xs, assign p x = true) : False := by
  have slotEq (x : Nat) (hx : x ∈ xs) : slot (project x) (sheet x) = x := by
    have := ok.2.2 x hx
    unfold slot project sheet
    omega
  have seen (x : Nat) (hx : x ∈ xs) : Seen p (project x) (sheet x) := by
    have := ok.2.2 x hx
    apply (cell (by unfold project; omega) (by unfold sheet; omega)).mp
    rw [slotEq x hx]; exact all x hx
  have earlier (n : Nat) : ∀ i : Fin 52, i.val < n → ∀ x ∈ xs,
      col p i = project x → layer p i = sheet x → False := by
    induction n with
    | zero => intros; omega
    | succ n ih =>
      intro i hi x hx ci li
      let r : Fin 52 := ⟨(i.val+1)%52,by omega⟩
      have sub : xs.filter (near x) ⊆ [slot (col p r) (layer p r)] := by
        intro y hy
        obtain ⟨mem,edge⟩ := List.mem_filter.mp hy
        obtain ⟨j,cj,lj⟩ := seen y mem
        have close : i.val+1=j.val ∨ j.val+1=i.val := by
          apply (h.ord.2 i j).mp
          unfold near at edge
          rw [← ci,← cj,← li,← lj] at edge
          split at edge
          · rename_i eq
            exact Or.inl ⟨(layer_eq p i j).mp eq,(adj_pack _ _).mp edge⟩
          · rename_i ne
            exact Or.inr ⟨mt (layer_eq p i j).mpr ne,pack_injective (beq_iff_eq.mp edge)⟩
        rcases close with f|f
        · have jr : j = r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show i.val+1<52 by omega)];omega)
          subst j
          rw [cj,lj,slotEq y mem]
          exact List.mem_cons_self
        · exact (ih j (by omega) y mem cj lj).elim
      have b := List.Nodup.length_le_of_subset (ok.2.1.sublist List.filter_sublist) sub
      have a := (ok.2.2 x hx).2.2
      simp only [List.length_cons,List.length_nil] at b
      omega
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil xs ok.1
  obtain ⟨i,ci,li⟩ := seen x hx
  exact earlier 52 i i.isLt x hx ci li

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.failure (h : Physical t p) (x s : Nat) (hx : eligible x s)
    (no : ¬satisfied (assign p) x s) : bad (walk t p) x := by
  have bx := List.mem_range.mp (List.mem_filter.mp hx.1).1
  have cond := hx.2.2
  unfold satisfied at no
  by_cases z : mult x = 0
  · rw [if_pos z] at no
    have nw := mt (h.present_iff bx).mpr no
    simp [bad,nw,z]
  · rw [if_neg z] at no
    have yes := Classical.byContradiction no
    have hit : present (assign p) x := by
      have := hx.2.1
      rcases (show s=0 ∨ s=1 by omega) with rfl|rfl
      · exact Or.inl yes
      · exact Or.inr yes
    simp [bad,(h.present_iff bx).mp hit,show 2 ≤ mult x by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.model (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b) :
    Model (assign p) := by
  refine ⟨?_,?_,h.upper,h.lower,fun _ _ => bits,h.conflict,h.forest,?_,?_⟩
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
  · intro x s hx free
    apply Classical.byContradiction
    intro no
    have cap := cut true
    unfold PoolCut at cap
    have b := h.failure x s hx no
    have pay := List.countP_pos_iff.mpr ⟨x,hx.1,b⟩
    have one : allowance ≤ 1 := by decide
    have expensive : 3 ≤ mult x := by omega
    have occ : (walk t p).contains x = true := by
      unfold bad at b
      split at b
      · assumption
      simp at b
      omega
    have e : costly (walk t p) x := by rw [costly,occ]; simp [expensive]
    have more := List.countP_pos_iff.mpr ⟨x,hx.1,e⟩
    omega
  · intro x s y u hx hy ne
    by_cases a : satisfied (assign p) x s
    · exact Or.inl a
    right
    apply Classical.byContradiction
    intro no
    have cap := cut true
    unfold PoolCut at cap
    have one : allowance ≤ 1 := by decide
    have sub : [x,y] ⊆ (columns true).filter (bad (walk t p)) := by
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact List.mem_filter.mpr ⟨hx.1,h.failure _ _ hx a⟩
      rw [List.mem_singleton.mp hv]
      exact List.mem_filter.mpr ⟨hy.1,h.failure _ _ hy no⟩
    have m := List.Nodup.length_le_of_subset (by simp [ne]) sub
    rw [List.countP_eq_length_filter] at cap
    simp only [List.length_cons,List.length_nil] at m
    omega
end Q7.Orbit344456

namespace Q7.Orbit344456
open Cert344456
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0, 17, 33, 62]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))


end Q7.Orbit344456


open Q7.Orbit344456 Cert344456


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

theorem lsb_pow2 (m : Nat) (hm : m ≠ 0) :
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

theorem spliceBase {f : Nat → Bool} {depth n : Nat} {s base : Store4} (hb : Good4 f base) (hs : Good4 f s)
    {p : Prog} {a : List (Nat × Nat)}
    (ok : fits4 (runProg depth (evenMask n) (s, get4 s 0) p).1 a = true) :
    Good4 f (carry4 depth base a) := by
  have r := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).1
  induction a with
  | nil => exact hb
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

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s2526713 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 102264782405656) (lf 90119) (lf 90119)) (lf 58827831861259) (lf 113813011087502) (lf 130307900154029)) (node (node (lf 43433863536651) (lf 131955757547606) (lf 43433863536651) (lf 43433863536651)) (lf 11879702673) (lf 16443416787) (lf 133056612221114)) (node (lf 47832446984199) (lf 11584834534455804051482) (lf 12765570287955625000986) (lf 3309873)) (node (lf 8117414157133615939724) (lf 14027399367) (lf 194620672491619) (lf 3424615))) (node (node (node (lf 13355786375) (lf 123155772080156) (lf 13355786375) (lf 13355786375)) (lf 4094009387) (lf 132505178595529) (lf 132506990739664)) (node (node (lf 26940249612303) (lf 131957099724906) (lf 26940249612303) (lf 26940249612303)) (lf 63225610002451) (lf 12617996333166656897046) (lf 8658034785)) (node (lf 48929945329673) (lf 11658617006051033448476) (lf 53332555816989) (lf 3350935)) (node (lf 15100813465) (lf 58829979607051) (lf 127558852821190) (lf 3482023))) (node (node (node (lf 1812045835) (lf 1982578) (lf 1812045835) (lf 1812045835)) (lf 1433647) (lf 50033618231379) (lf 16309313747)) (node (lf 7674638256168252850312) (lf 11363716799950764785684) (lf 53332287348809) (lf 3408135)) (node (lf 32437539397643) (lf 1679561) (lf 123709890863261) (lf 3408207)) (node (lf 56628003266567) (lf 6241755211) (lf 132506789404873) (lf 3539321))) (node (node (node (lf 13624500363) (lf 123157785346106) (lf 13624500363) (lf 13624500363)) (lf 96218677297294) (lf 133605092909203) (lf 134706416484532)) (node (lf 7748434236364146507923) (lf 100617327796375) (lf 136904298930391) (lf 3227941)) (node (lf 981886983818403986) (lf 127008023060679) (lf 106390194929471084095537232) (lf 3473755)) (node (lf 3288670247) (lf 44535523106831) (lf 1630362445917274154) (lf 3539327)))) (node (node (node (node (lf 1138823) (lf 123155503644696) (lf 1138823) (lf 1138823)) (lf 129204361732267) (lf 62128917192783) (lf 130307833036972)) (node (node (lf 113809185431691) (lf 128657491050586) (lf 113809185431691) (lf 113809185431691)) (lf 16174686381) (lf 14564368533) (lf 1711438234930479196)) (node (lf 118209782161559) (lf 12685107371) (lf 14832853203) (lf 3408183)) (node (lf 18143888220177) (lf 14564335817) (lf 16242229475) (lf 3309929))) (node (node (node (lf 11208417415) (lf 133051376877596) (lf 11208417415) (lf 11208417415)) (lf 7315267629) (lf 132505178595473) (lf 132506722107568)) (node (node (lf 44531361882121) (lf 136355548954736) (lf 44531361882121) (lf 44531361882121)) (lf 100617462112403) (lf 119311441748167) (lf 3195139)) (node (lf 10330573015638421438472) (lf 103916399665309) (lf 6241869853) (lf 3227973)) (node (lf 160532187676712) (lf 129206509478091) (lf 127008761233574) (lf 3391859))) (node (node (node (lf 2885902347) (lf 102266795671606) (lf 2885902347) (lf 2885902347)) (lf 11142112670088899674150) (lf 50033618214931) (lf 2007157)) (node (lf 5570224147) (lf 2007221) (lf 66526426882073) (lf 3522833)) (node (lf 50031738707979) (lf 1630279) (lf 995415378645057692) (lf 3539279)) (node (lf 100617059377319) (lf 100344827939109294114947084) (lf 136905372803273) (lf 3391869))) (node (node (node (lf 24740957921293) (lf 133053390143546) (lf 24740957921293) (lf 24740957921293)) (lf 26941189333009) (lf 1089990970819895442) (lf 13872528070710125199448)) (node (lf 46731190542357) (lf 1499305) (lf 136903762043033) (lf 3162411)) (node (lf 33537319477275) (lf 127007486173319) (lf 106390194929469984315408416) (lf 3342687)) (node (lf 1384615) (lf 12322785372643846045710) (lf 15772442795) (lf 113259361976336)))) (node (node (node (node (lf 1543626759) (lf 133051108442136) (lf 1543626759) (lf 1543626759)) (lf 129205167055019) (lf 62128917192777) (lf 62129454063665)) (node (node (lf 113811198697611) (lf 128657893703776) (lf 113811198697611) (lf 113811198697611)) (lf 132503030800529) (lf 1761367) (lf 1056863)) (node (lf 963853893275631750) (lf 1548349) (lf 14698569931) (lf 3522871)) (node (lf 88521223381137) (lf 14564270217) (lf 57731273252903) (lf 3441003))) (node (node (node (lf 22541666230281) (lf 1523770) (lf 22541666230281) (lf 22541666230281)) (lf 11611234445) (lf 132506252353737) (lf 64329148424243)) (node (lf 82209907356971112272592904) (lf 133602945163411) (lf 118761685926086) (lf 3326211)) (node (lf 10268876937) (lf 4228341815) (lf 6241820701) (lf 3162439)) (node (lf 12081004712) (lf 120410416439435) (lf 62129454243881) (lf 3539315))) (node (node (node (lf 10403029131) (lf 123157516910646) (lf 10403029131) (lf 10403029131)) (lf 97318524510375) (lf 12470512451469814947858) (lf 7852679221)) (node (lf 10134659219) (lf 30239992635415) (lf 66526963769417) (lf 3522841)) (node (lf 102814874558611) (lf 47834057990151) (lf 6376087639) (lf 3408215)) (node (lf 100617059360903) (lf 14832771277) (lf 1080992019110232232) (lf 3506557))) (node (node (node (lf 112711552835723) (lf 126457662455886) (lf 112711552835723) (lf 112711552835723)) (lf 62125695639569) (lf 6241820755) (lf 16712016089)) (node (lf 117108525670547) (lf 2039989) (lf 123709622395033) (lf 3522861)) (node (lf 85837127663781805736280084) (lf 1035945575462789254) (lf 123709622460577) (lf 3473761)) (node (lf 1384585) (lf 114912858300615) (lf 7584194667) (lf 126453501706256)))) (node (node (node (node (lf 4764917767) (lf 102265050841116) (lf 4764917767) (lf 4764917767)) (lf 1053937981860438154) (lf 123709085573325) (lf 13577380161131920359472)) (node (node (lf 927837190414786698) (lf 128658296356966) (lf 927837190414786698) (lf 927837190414786698)) (lf 63225610018867) (lf 52232775720983) (lf 1056889)) (node (lf 1253401) (lf 4094124077) (lf 1810525) (lf 3473723)) (node (lf 123705863938193) (lf 58829979623499) (lf 1612345298024710182) (lf 3375473))) (node (node (node (lf 756688309946753158) (lf 1835104) (lf 756688309946753158) (lf 756688309946753158)) (lf 15906250925) (lf 8265082710607389065360) (lf 1666395641519685682)) (node (lf 114909770817679) (lf 1482805) (lf 118761685827734) (lf 3482023)) (node (lf 7969714099905612644488) (lf 1548449) (lf 123709890977949) (lf 3244363)) (node (lf 30239321546759) (lf 1053955576194228362) (lf 66528037642281) (lf 3424633))) (node (node (node (lf 11476787339) (lf 136351656640566) (lf 11476787339) (lf 11476787339)) (lf 96768768688294) (lf 120410819158163) (lf 136905641320629)) (node (lf 14161207443) (lf 11437260579116744491030) (lf 123709622509781) (lf 3490077)) (node (lf 120409073868947) (lf 12027736550504451858438) (lf 1843297) (lf 3539287)) (node (lf 819750800968704134) (lf 14832738445) (lf 59930565173323) (lf 3408255))) (node (node (node (lf 918820095555379338) (lf 119861129461846) (lf 918820095555379338) (lf 918820095555379338)) (lf 97318524526737) (lf 7852466261) (lf 1990843)) (node (lf 1237015) (lf 1116992775226982552) (lf 1794139) (lf 3457327)) (node (lf 121508719730837) (lf 5973352521) (lf 123709555343520) (lf 3309923)) (node (lf 58827831877675) (lf 114363102478534) (lf 7584194637) (lf 136349106503696))))) (node (node (node (node (node (lf 155655) (lf 113259898847256) (lf 155655) (lf 155655)) (lf 10994520702001000833034) (lf 1712209) (lf 132507057627309)) (node (node (lf 9961593089371192508422) (lf 136353804124246) (lf 9961593089371192508422) (lf 9961593089371192508422)) (lf 16174686383) (lf 14295916693) (lf 7852630109)) (node (lf 10256777027746147745798) (lf 11584834534455803985946) (lf 12765570287955624935450) (lf 3162419)) (node (lf 8117414155484147122316) (lf 14564270279) (lf 194621209362531) (lf 3457383))) (node (node (node (lf 10134610055) (lf 126454307012636) (lf 10134610055) (lf 10134610055)) (lf 3020251149) (lf 114912858284177) (lf 132506990739632)) (node (node (lf 44532435656719) (lf 133056611369066) (lf 44532435656719) (lf 44532435656719)) (lf 63225878437907) (lf 12617969311018801217558) (lf 8657969249)) (node (lf 10330320810210796666888) (lf 12685107381) (lf 6241869909) (lf 3547567)) (node (lf 15100813457) (lf 12175256455500821782538) (lf 127558852821158) (lf 3506545))) (node (node (node (lf 1812062219) (lf 2031736) (lf 1812062219) (lf 1812062219)) (lf 26941189349415) (lf 63227757764691) (lf 16309313715)) (node (lf 7674638256168252833928) (lf 1482931) (lf 66526963769431) (lf 3211535)) (node (lf 50029725442059) (lf 1745097) (lf 1008927827197329612) (lf 3440975)) (node (lf 56628540137479) (lf 7315497035) (lf 132506789404841) (lf 3187075))) (node (node (node (lf 7453250302387237781643) (lf 126456320278586) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 1450033) (lf 1089990970954121427) (lf 136355885252788)) (node (lf 1220629) (lf 100617260679318) (lf 123709622509721) (lf 3309861)) (node (lf 981886983818403978) (lf 118210990497927) (lf 106390194929471084095537184) (lf 3490139)) (node (lf 7046766631) (lf 52232104534087) (lf 1630361895557480490) (lf 83572547584016)))) (node (node (node (node (lf 1204359) (lf 126454038577176) (lf 1204359) (lf 1204359)) (lf 102815948431499) (lf 53331750412305) (lf 131957301805228)) (node (node (lf 96216999387271) (lf 131956025983066) (lf 96216999387271) (lf 96216999387271)) (lf 132503030833297) (lf 16443482325) (lf 1711438234930479164)) (node (lf 118209782145171) (lf 12550824107) (lf 121510733439131) (lf 3424567)) (node (lf 53328528777241) (lf 15638077641) (lf 16242262243) (lf 3342697))) (node (node (node (lf 13355901063) (lf 136349911810076) (lf 13355901063) (lf 13355901063)) (lf 90673421238059478307651596) (lf 132506252353741) (lf 1085497268139327664)) (node (node (lf 44533509398541) (lf 136355683172466) (lf 44533509398541) (lf 44533509398541)) (lf 133602945179827) (lf 119311441748119) (lf 3227907)) (node (lf 10268893333) (lf 12685058205) (lf 6510321749) (lf 3260741)) (node (lf 1417385) (lf 113813212455051) (lf 1908841) (lf 3424627))) (node (node (node (lf 5033385995) (lf 113261912113206) (lf 5033385995) (lf 5033385995)) (lf 11142112670088899674126) (lf 63227757748243) (lf 8121131123)) (node (lf 3422773267) (lf 12685058197) (lf 66526963769429) (lf 3293463)) (node (lf 10404224881745549475850) (lf 56630151028807) (lf 6510338139) (lf 3162451)) (node (lf 127005338443943) (lf 14027432139) (lf 136905372803241) (lf 3416479))) (node (node (node (lf 42333143965709) (lf 136351925076026) (lf 42333143965709) (lf 42333143965709)) (lf 62125695688745) (lf 1089990970954113170) (lf 1693423836756607080)) (node (lf 46732801187861) (lf 1499289) (lf 136904298930389) (lf 3244331)) (node (lf 15944730714125) (lf 127008023044231) (lf 123709890961617) (lf 3375457)) (node (lf 15637749927) (lf 12322848423588720623630) (lf 15772246187) (lf 117657408552976)))) (node (node (node (node (lf 2617368583) (lf 136349643374616) (lf 2617368583) (lf 2617368583)) (lf 129204361715851) (lf 53331750363153) (lf 13577380161132188991568)) (node (node (lf 113811198697607) (lf 131956428636256) (lf 113811198697607) (lf 113811198697607)) (lf 16174686353) (lf 52232775721043) (lf 1056831)) (node (lf 963870386017198226) (lf 33539064504349) (lf 14698569883) (lf 3359035)) (node (lf 10805813401) (lf 8560262142083443769480) (lf 1612345848116297798) (lf 3457387))) (node (node (node (lf 40133852274697) (lf 1687630) (lf 40133852274697) (lf 40133852274697)) (lf 15906218155) (lf 123709085524113) (lf 63228563054643)) (node (lf 88520417992845) (lf 837769598330101906) (lf 972895731106496662) (lf 3350935)) (node (lf 14563877013) (lf 4228341807) (lf 6241755165) (lf 3211591)) (node (lf 1368103) (lf 129206509461643) (lf 66527500755017) (lf 3252619))) (node (node (node (lf 11476770955) (lf 126456051843126) (lf 11476770955) (lf 11476770955)) (lf 97318524510351) (lf 120410953392339) (lf 8121131093)) (node (lf 12013707411) (lf 1396149973036711974) (lf 53332287234073) (lf 3244315)) (node (lf 120407060603027) (lf 56630151012359) (lf 6376087631) (lf 3424599)) (node (lf 127005875364007) (lf 15906513101) (lf 1117020816129196200) (lf 3539325))) (node (node (node (lf 95118293082253) (lf 128656685744206) (lf 95118293082253) (lf 95118293082253)) (lf 11215841098488869093392) (lf 7852433491) (lf 136905574121688)) (node (lf 117108525703317) (lf 1384601) (lf 136904298930329) (lf 3359023)) (node (lf 85837127663781805736280076) (lf 1646665) (lf 123709823844560) (lf 3490145)) (node (lf 1908905) (lf 114912858300559) (lf 62129722712109) (lf 128652524994576)))) (node (node (node (node (lf 4765048839) (lf 113260167282716) (lf 4765048839) (lf 4765048839)) (lf 1053944578930204810) (lf 132505178595533) (lf 132507057856721)) (node (node (lf 927837190414786694) (lf 131956831289446) (lf 927837190414786694) (lf 927837190414786694)) (lf 63225878454323) (lf 52232641470535) (lf 1056881)) (node (lf 13745439023113) (lf 4094124061) (lf 53332555817045) (lf 3506491)) (node (lf 15100813469) (lf 58829979639883) (lf 128108608643271) (lf 3408241))) (node (node (node (lf 900812294115631238) (lf 1884262) (lf 900812294115631238) (lf 900812294115631238)) (lf 12684992653) (lf 8855378520966094717072) (lf 1666395090623021106)) (node (lf 6493974569610265067656) (lf 4094074931) (lf 118211594469526) (lf 3514795)) (node (lf 1269787) (lf 1450145) (lf 121510733455517) (lf 3342667)) (node (lf 56628540153895) (lf 1053962173263995018) (lf 62129453998121) (lf 3449251))) (node (node (node (lf 13624270987) (lf 113262180548666) (lf 13624270987) (lf 13624270987)) (lf 792729753094504590) (lf 133604958691475) (lf 134706483601589)) (node (lf 12013756563) (lf 12282388647) (lf 136903762043093) (lf 3522845)) (node (lf 120409073868939) (lf 118211393167559) (lf 53332690018385) (lf 3359067)) (node (lf 1035923583082487942) (lf 15906480269) (lf 59930564976683) (lf 3441023))) (node (node (node (lf 918828891648401546) (lf 123159664394326) (lf 918828891648401546) (lf 918828891648401546)) (lf 132503030849709) (lf 7852499029) (lf 1925339)) (node (lf 30238247673863) (lf 1531963) (lf 52233044189267) (lf 3506479)) (node (lf 6936696433977169445004) (lf 7047094345) (lf 1013430876934635680) (lf 3342691)) (node (lf 32438747488267) (lf 936862535504150670) (lf 7584194605) (lf 85772107743256))))) (node (node (node (node (node (lf 155659) (lf 117657945423896) (lf 155659) (lf 155659)) (lf 102816082665643) (lf 53331750412365) (lf 131957302051020)) (node (node (lf 9961593105863866925062) (lf 123159932829786) (lf 9961593105863866925062) (lf 9961593105863866925062)) (lf 132503030849681) (lf 14832836821) (lf 7852630077)) (node (lf 118207768879251) (lf 11584834533905444192282) (lf 12765570287405265141786) (lf 3522869)) (node (lf 8117414157133615890572) (lf 15638012103) (lf 133606435250403) (lf 3506535))) (node (node (node (lf 11208351879) (lf 128653330300956) (lf 11208351879) (lf 11208351879)) (lf 7315234859) (lf 132506252353743) (lf 1085497268139327664)) (node (node (lf 44533509398543) (lf 136355146301546) (lf 44533509398543) (lf 44533509398543)) (lf 11289920813158069854226) (lf 12617996333166656798742) (lf 3162371)) (node (lf 10330573015638421454868) (lf 12685107373) (lf 51133398294557) (lf 3178821)) (node (lf 1008894837687255184) (lf 12175328513094859710474) (lf 1044962122311188646) (lf 3539313))) (node (node (node (lf 2885804043) (lf 100067235512366) (lf 2885804043) (lf 2885804043)) (lf 26941189349391) (lf 63228026200147) (lf 16309182643)) (node (lf 1204243) (lf 1548469) (lf 53332287348761) (lf 3244303)) (node (lf 50031738724379) (lf 1745101) (lf 1008927827197329564) (lf 3457359)) (node (lf 10847144907794660253702) (lf 5436448781) (lf 136904835915977) (lf 3219847))) (node (node (node (lf 1155085) (lf 128655343566906) (lf 1155085) (lf 1155085)) (lf 26941189365777) (lf 981902380739747986) (lf 2039929)) (node (lf 15944596496403) (lf 1499317) (lf 136903762043081) (lf 3326245)) (node (lf 981886983751221386) (lf 127008023109831) (lf 106390194929471084095471648) (lf 3539291)) (node (lf 7046832169) (lf 43435743043599) (lf 15906726059) (lf 1179664)))) (node (node (node (node (lf 1204363) (lf 128653061865496) (lf 1204363) (lf 1204363)) (lf 129205167038635) (lf 62127843434513) (lf 1974385)) (node (node (lf 113809185431687) (lf 136354072559706) (lf 113809185431687) (lf 113809185431687)) (lf 11879653521) (lf 14832803989) (lf 1711438234930348092)) (node (lf 118209782145159) (lf 12550758555) (lf 14832853195) (lf 3473719)) (node (lf 53328528777233) (lf 14027399305) (lf 1892455) (lf 3359083))) (node (node (node (lf 13356032135) (lf 1425454) (lf 13356032135) (lf 13356032135)) (lf 11879686315) (lf 123709085556881) (lf 1990771)) (node (lf 44533509529617) (lf 102816485367955) (lf 119311441649815) (lf 3260675)) (node (lf 10805780631) (lf 12684992669) (lf 6510321741) (lf 3293509)) (node (lf 1482921) (lf 120410282221707) (lf 66528037642343) (lf 3473779))) (node (node (node (lf 5033517067) (lf 117659958689846) (lf 5033517067) (lf 5033517067)) (lf 11142112670088899641358) (lf 63228026183699) (lf 66528306159669)) (node (lf 5570256915) (lf 1499191) (lf 53332287332377) (lf 3375385)) (node (lf 10404368996933625331722) (lf 56630687899719) (lf 6510338135) (lf 3277139)) (node (lf 100616656707719) (lf 14832738507) (lf 136904835670185) (lf 3441021))) (node (node (node (lf 86321394720907) (lf 119860592590926) (lf 86321394720907) (lf 86321394720907)) (lf 62125695688721) (lf 1744981) (lf 1693423836756607064)) (node (lf 86321931657363) (lf 2039991) (lf 123709622493337) (lf 3309867)) (node (lf 33537051025429) (lf 963883583378350214) (lf 123709890961569) (lf 3408225)) (node (lf 1450153) (lf 12322848423588720590862) (lf 1062978719843958954) (lf 119856431841296)))) (node (node (node (node (lf 4764852231) (lf 1277980) (lf 4764852231) (lf 4764852231)) (lf 837765199746654346) (lf 62127843385361) (lf 13577380161132188991536)) (node (node (lf 783705509597364358) (lf 133055940280416) (lf 783705509597364358) (lf 783705509597364358)) (lf 1466419) (lf 48934106587207) (lf 778303)) (node (lf 963870386017198214) (lf 4094124085) (lf 14698504347) (lf 3391803)) (node (lf 123705863938201) (lf 1663051) (lf 1612345848116297766) (lf 3539307))) (node (node (node (lf 110511187370119) (lf 1753174) (lf 110511187370119) (lf 110511187370119)) (lf 12685025453) (lf 132506252353681) (lf 1666395641519816786)) (node (lf 88520417992841) (lf 1089971177462849682) (lf 118761685926038) (lf 3416479)) (node (lf 10805780617) (lf 4228309039) (lf 123709890978005) (lf 3424585)) (node (lf 30239724216359) (lf 1053962173398221003) (lf 66527500754985) (lf 3375481))) (node (node (node (lf 13624254603) (lf 128655075131446) (lf 13624254603) (lf 13624254603)) (lf 97318524477583) (lf 133605092925651) (lf 8121131061)) (node (lf 10403111059) (lf 1396149973036711958) (lf 66526963769369) (lf 3277083)) (node (lf 102814874558603) (lf 56630687883271) (lf 6376054863) (lf 3473751)) (node (lf 127005338427527) (lf 14027432077) (lf 1117024664621220008) (lf 3359103))) (node (node (node (lf 112711552966797) (lf 131955220676686) (lf 112711552966797) (lf 112711552966797)) (lf 11216124826914660876304) (lf 5704933397) (lf 1990891)) (node (lf 117110136348821) (lf 2039977) (lf 9150562459341049888920) (lf 3408175)) (node (lf 85837127663781805736230924) (lf 5973286983) (lf 123709823844512) (lf 3514795)) (node (lf 1400875) (lf 114912858267791) (lf 7315742797) (lf 131951059927056)))) (node (node (node (node (lf 79187223900077411688054791) (lf 117658213859356) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 1417261) (lf 114912858316945) (lf 132507057856689)) (node (node (lf 1187857) (lf 133056342933606) (lf 1187857) (lf 1187857)) (lf 32439284424723) (lf 52232641470487) (lf 1056865)) (node (lf 48929945346069) (lf 4094074909) (lf 53332555817037) (lf 3522875)) (node (lf 10805780625) (lf 50033081278475) (lf 128108608643239) (lf 3441009))) (node (node (node (lf 900812294652502150) (lf 1917034) (lf 900812294652502150) (lf 900812294652502150)) (lf 15906349229) (lf 8855446076609772716176) (lf 16443662547)) (node (lf 7674638247921714299016) (lf 7852171315) (lf 1777753) (lf 3547567)) (node (lf 32437539397651) (lf 12617908384) (lf 121510733389981) (lf 3457357)) (node (lf 30239724199943) (lf 1679437) (lf 13282196226605859799080) (lf 3473785))) (node (node (node (lf 11476885643) (lf 117660227125306) (lf 11476885643) (lf 11476885643)) (lf 96768768688270) (lf 133605361377491) (lf 136905641074869)) (node (lf 14161240211) (lf 12282388631) (lf 119311441764505) (lf 3178789)) (node (lf 837755303000948874) (lf 127007486189767) (lf 53332555800657) (lf 3391835)) (node (lf 1035927981128999046) (lf 8707854109071898132620) (lf 1630362445917470794) (lf 3473791))) (node (node (node (lf 1171471) (lf 126458199326806) (lf 1171471) (lf 1171471)) (lf 11879702697) (lf 14564368595) (lf 1925307)) (node (lf 47832447000599) (lf 33539064422427) (lf 51133398212635) (lf 3522863)) (node (lf 8117288054694580748428) (lf 7047159881) (lf 1859683) (lf 3359079)) (node (lf 58827831894059) (lf 114363102478478) (lf 132507057873101) (lf 1245208))))) (node (node (node (node (node (lf 141838208024582) (lf 119856968712216) (lf 141838208024582) (lf 141838208024582)) (lf 96218878664843) (lf 53331750412361) (lf 131957302050988)) (node (node (lf 96216999387275) (lf 126458467762266) (lf 96216999387275) (lf 96216999387275)) (lf 11879686289) (lf 16443449557) (lf 7315628093)) (node (lf 118207768879239) (lf 12685107379) (lf 121510733439179) (lf 3359031)) (node (lf 1318945) (lf 13490512009) (lf 15705358563) (lf 3539303))) (node (node (node (lf 13355835527) (lf 131951865233436) (lf 13355835527) (lf 13355835527)) (lf 4094042157) (lf 123709085573265) (lf 132506990543024)) (node (node (lf 26939175837705) (lf 133057014022256) (lf 26939175837705) (lf 26939175837705)) (lf 102816619602099) (lf 12617996332616565440534) (lf 3187075)) (node (lf 10330573015638421454856) (lf 12685107357) (lf 6241869901) (lf 3195205)) (node (lf 368681) (lf 120410416455883) (lf 127558852591782) (lf 3359091))) (node (node (node (lf 5033287691) (lf 136351119769646) (lf 5033287691) (lf 5033287691)) (lf 34637770743847) (lf 63228026216531) (lf 1099011914909499570)) (node (lf 1812127763) (lf 1482901) (lf 48934106505241) (lf 3490065)) (node (lf 50031738707987) (lf 14228750536) (lf 1008927827197264028) (lf 3490127)) (node (lf 10847144912192706764806) (lf 7315628109) (lf 136904835915945) (lf 3375485))) (node (node (node (lf 15944059559947) (lf 131953878499386) (lf 15944059559947) (lf 15944059559947)) (lf 62125695688749) (lf 1089988771796639890) (lf 66528306077785)) (node (lf 29139004497941) (lf 16711606453) (lf 119311441666201) (lf 3326247)) (node (lf 1286173) (lf 118211393151111) (lf 106390194929471083827036192) (lf 3318163)) (node (lf 11879653543) (lf 12322848423588720623686) (lf 15772442827) (lf 102264245534736)))) (node (node (node (node (lf 9799024774) (lf 131951596797976) (lf 9799024774) (lf 9799024774)) (lf 102816082649227) (lf 62127843418129) (lf 62129722499121)) (node (node (lf 113811198713999) (lf 126458870415456) (lf 113811198713999) (lf 113811198713999)) (lf 16174686377) (lf 9003002018649834406036) (lf 1711438234393477180)) (node (lf 819738705199775878) (lf 846779546229620890) (lf 14832853147) (lf 3506487)) (node (lf 53328528744465) (lf 15638143177) (lf 57731273482279) (lf 3391851))) (node (node (node (lf 13745036271623) (lf 1490998) (lf 13745036271623) (lf 13745036271623)) (lf 12684992683) (lf 132505178579089) (lf 64329148555347)) (node (lf 82208726765350394861289480) (lf 102816619585683) (lf 118211661586583) (lf 3293443)) (node (lf 14563877015) (lf 851282596235411612) (lf 6510321693) (lf 3342661)) (node (lf 1482925) (lf 129207314800843) (lf 62129454243913) (lf 3506547))) (node (node (node (lf 9597722763) (lf 119858981978166) (lf 9597722763) (lf 9597722763)) (lf 11142112669538808283150) (lf 12470404365078758055954) (lf 7852679253)) (node (lf 5570453523) (lf 34638307680279) (lf 66526426865689) (lf 3490073)) (node (lf 10404369013426299748362) (lf 56630687948871) (lf 6510338127) (lf 3359063)) (node (lf 127005875314855) (lf 15906480331) (lf 1117024664621465768) (lf 3473789))) (node (node (node (lf 95118293049483) (lf 123159127523406) (lf 95118293049483) (lf 95118293049483)) (lf 62125695672337) (lf 5973385299) (lf 1693423836756508760)) (node (lf 99516339626131) (lf 1482905) (lf 136904298930377) (lf 3326251)) (node (lf 51131384569883) (lf 1035941177416278150) (lf 123709890896033) (lf 3440993)) (node (lf 15637815465) (lf 12322848423038629232654) (lf 1941613) (lf 123154966773776)))) (node (node (node (node (lf 2617434119) (lf 100066027552796) (lf 2617434119) (lf 2617434119)) (lf 1053944579064430763) (lf 62128917192721) (lf 13577380161132188794928)) (node (node (lf 927820697673220230) (lf 136354475212896) (lf 927820697673220230) (lf 927820697673220230)) (lf 32439284441139) (lf 52232775721031) (lf 210015311609918)) (node (lf 963870385950048390) (lf 33539064438813) (lf 990912328639266970) (lf 3440955)) (node (lf 10805813393) (lf 50033081294923) (lf 1612345848116068390) (lf 3285391))) (node (node (node (lf 110512261243017) (lf 1785946) (lf 110512261243017) (lf 110512261243017)) (lf 11879686285) (lf 8855446076609906966728) (lf 1666395641519816754)) (node (lf 97317584773263) (lf 1089973376486105234) (lf 972895731106496662) (lf 3449251)) (node (lf 14563942553) (lf 1548465) (lf 123709890977997) (lf 3162443)) (node (lf 56628003282983) (lf 981897982156300426) (lf 66528037642313) (lf 3408249))) (node (node (node (lf 10403045515) (lf 131953610063926) (lf 10403045515) (lf 10403045515)) (lf 96218744414351) (lf 118211795902611) (lf 136905641320661)) (node (lf 12013723795) (lf 1396149973036613654) (lf 66526426767385) (lf 3293467)) (node (lf 120407060603019) (lf 12027664488512367419398) (lf 12913153249393756520526) (lf 3490135)) (node (lf 127005875298439) (lf 15906611405) (lf 1925227) (lf 3383707))) (node (node (node (lf 774704907479523466) (lf 136353267253326) (lf 774704907479523466) (lf 774704907479523466)) (lf 11879702701) (lf 6241853525) (lf 1990875)) (node (lf 954862087519248530) (lf 2039961) (lf 9150593986187708924056) (lf 3440943)) (node (lf 88521223397517) (lf 7047028807) (lf 123709823778976) (lf 3539297)) (node (lf 58827026571307) (lf 113813078204559) (lf 7315742765) (lf 133050571571216)))) (node (node (node (node (lf 9597689991) (lf 119857237147676) (lf 9597689991) (lf 9597689991)) (lf 3288703019) (lf 123709085573321) (lf 132506789224625)) (node (node (lf 44531361898509) (lf 136354877866086) (lf 44531361898509) (lf 44531361898509)) (lf 63225878470707) (lf 12617996333166656897094) (lf 8658034801)) (node (lf 48930482233367) (lf 4094009373) (lf 6510321755) (lf 3244349)) (node (lf 123705863905425) (lf 58829174300683) (lf 128108608413863) (lf 3457393))) (node (node (node (lf 1138699) (lf 1966192) (lf 1138699) (lf 1138699)) (lf 8707709976289488486540) (lf 1728595) (lf 134706483716307)) (node (lf 7674638256168252850316) (lf 7852236853) (lf 53332287348821) (lf 3383707)) (node (lf 50029725442067) (lf 178126521466952) (lf 123709890928797) (lf 3359055)) (node (lf 56628540203047) (lf 5436448843) (lf 136905372803303) (lf 3506553))) (node (node (node (lf 13624369291) (lf 119859250413626) (lf 13624369291) (lf 13624369291)) (lf 96768768655502) (lf 120410953375891) (lf 136355885498548)) (node (lf 14161436819) (lf 12282290327) (lf 123709622509769) (lf 3195173)) (node (lf 981870491076804746) (lf 113812943986823) (lf 53332555800609) (lf 3440987)) (node (lf 1035927981531652230) (lf 1695823) (lf 1630362445917470762) (lf 3506559))) (node (node (node (lf 43433863553039) (lf 128657222615126) (lf 43433863553039) (lf 43433863553039)) (lf 132503030849705) (lf 14832804051) (lf 1794235)) (node (lf 47832446984211) (lf 11584834534455804051498) (lf 12765570287955625001034) (lf 3211569)) (node (lf 8117414157133615939732) (lf 99135754527527676485877768) (lf 63229100089443) (lf 3408231)) (node (lf 58827026554891) (lf 114363102445710) (lf 132507057873069) (lf 100065759117336))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd1a456c45d0961 0xe041fe48af8712 0x41c00748b18802 0x22d63eb877c9167) (w 0x1bda45bc5ad1075 0x22ee3c088b98f76 0x22f644785ad112d 0x203a45fc4d51015)) (q (w 0x2306454889309aa 0xff2461c0590129 0x1ef2462c08f083a 0x231e3c1866b0d72) (w 0x210c464c4d50ff9 0x227c45f888e9197 0x23363dd87b8917f 0x233e3dc87bb0f39))) (q (q (w 0x1bca468c4e7068d 0x1eec3b746f38fae 0x234e2b3876f8f72 0x16b433448d58cda) (w 0x2366011800e91af 0x236e35f87d50d2d 0x19b246ec7d70f69 0x1daa46fc6b70f72)) (q (w 0x1f5c3ea48e18fae 0x239634b876b11c7 0x22d43da48e78ace 0x16b446b859311d3) (w 0x1c4e3eb871291d7 0x23b644d84170fe1 0x20fc477c4170fc9 0x1cb43b386e291e3)))) (q (q (q (w 0x1e0a479c33f0352 0x23de2cc88f58d72 0x238c3da48f98f7a 0x19aa47dc69711c7) (w 0x237438348fd8f6a 0x231e463859491bb 0x175247fc38b0ba9 0x8c1ff490183d6)) (q (w 0x24161e588ae9207 0x1f5c3cc490787fe 0xd1a485c7d51213 0x6a2486c41d0846) (w 0x243e37181b1043a 0x922363c7750d8d 0x1bcc3cc4911837e 0x1a5a48ac2491227))) (q (q (w 0x84441849178fbe 0x63c2b34919905a 0x241c200491b882e 0x20e42a58836920f) (w 0x247e0fe824a923b 0x1c0a490c82d1062 0x6a415286dd0f86 0xe142cf85d2854b)) (q (w 0x248e1d583f88e07 0xb2433149258836 0x195418a868a924f 0xf4c31149298d32) (w 0x16e430a492b8c52 0xe2425c492d84d6 0x24243be492f8702 0x16b42cb86130efb))))) (q (q (q (q (w 0x1852498c6990be2 0x16b4499c66f119e 0x24de34c89358be2 0xe041b7841b068d) (w 0xace16182b29273 0x168a49dc47d1209 0xbbc0d8493d83a6 0x1f243e5876c927f)) (q (w 0x250e21285789283 0x1dca4a2c6bf0f8d 0x1e843a249478eea 0x252621885788e8b) (w 0x1bec3a3c7750e8d 0x252e35b870a8df7 0x20c24a6c551106d 0x55c007494f8662))) (q (q (w 0x554007495182a6 0x1f5c3ad495382a2 0x1c6a4aac76b0eb7 0x1f2c38a49578d76) (w 0x255e4ab876292b3 0x1cba4adc75b0f8d 0x107c1a3495d8d66 0x25861b283f892bf)) (q (w 0x1a5a4afc53712bd 0x8e419e47db8fb6 0x2596179893e92c7 0x1be2468c4dd11a1) (w 0x340b049678d72 0x10641a3416182c6 0x20cc2aa883482c7 0x1c1e3eb870692d3)))) (q (q (q (w 0x1d4a4b5c6bb0e1d 0x1f5c3a7496d8f76 0x1f724b7c7b50e9f 0x1be634b86f90f42) (w 0x1af437e4971849a 0x25ce103825c8dfb 0x210a4bac2770679 0x1d3c3b549778986)) (q (w 0x25ee3e587c892f3 0x1aee35d87730ac9 0xcfa4bec2770361 0xbcc0d8497f8e4a) (w 0x260e19a882e9303 0x1acc3724985905a 0x153441c46b38352 0x261e13e897c8dcb))) (q (q (w 0x12d24c4c20f001d 0x2564384498b88be 0x15a24c6c2d90602 0x1f5c39f498f9282) (w 0x1d724c9c76b1323 0x265e3a889958f96 0xd941ff49998a02 0x1a7434c88969337)) (q (w 0x21042238836933b 0x1c2e45c870a933f 0x3da45cc2890679 0x5e6165848d02f2) (w 0xffc1fc805b0129 0xfe41e683468597 0x129441a448d8aee 0x1d4e37b86b70ea6)))))) (q (q (q (q (q (w 0x18a246c4190919 0x26861e6853702c2 0x268e41683331061 0x169a4d2c94d1069) (w 0x74c13049a783a6 0x227422388869353 0x19fc33c899e9357 0x189c1198258933f)) (q (w 0x165a4d6c42504f6 0x1b9441a49af8b5a 0x26c62bf883c8dcb 0x15fc44849b39082) (w 0x244107825c936b 0x26e613d892a936f 0xea410486010bd9 0x188c1c585d28c03))) (q (q (w 0x9f412f49bb8c4e 0x1f7a4dfc1c9137b 0xe3c31447df8eea 0x1ae43cf49c18712) (w 0x208429488848f3f 0x10842e083929387 0x182e1e9860a938b 0x271e1a183450879)) (q (w 0x1ed44e4c7d70f19 0x184c467866e9397 0xc6c0fe8302939b 0x6ac0d782f8939f) (w 0x1eae3dd87aa93a3 0x18543c6c9090f19 0x1f5e3eb87a693a7 0x18a431183d30c11)))) (q (q (q (w 0x18a24ebc1f313ab 0xd041e989d98ba6 0x12ca4edc9bb0c12 0x22400749dd88a6) (w 0x27243e349df811a 0x1e624f1c5dd13c3 0x1f2c38449e58fae 0x1e9a4f4c7a913cf)) (q (w 0x18dc3468945928a 0x27ae348829f0636 0x19ba4f6c2c5065d 0x1e342f049ef8f6a) (w 0x1adc3e6478d8c2e 0x27323dcc7b90d1a 0x27c634885f10b5a 0x1a244f9c97b0f6d))) (q (q (w 0x7b40d849f58cd6 0x93c38582d293ef 0x27e634a829f03fa 0x1b744fdc7c30d49) (w 0x7fc4fec1a9000e 0x135433649ff83ee 0x280e32588429403 0x1ed2502c7cb0f51)) (q (w 0x282631b8a078fae 0x1a5431b89e905a9 0x19b424c82d49417 0x1afc35a87b50e12) (w 0x1a5434887a70f52 0xb5446e866c8933 0x126431c849d0926 0x189a24cc6950d22))))) (q (q (q (q (w 0x7f4127449d84c6 0x1e9e0d985988d7f 0x1ea63d487cb0efd 0x1a506c3950bb9) (w 0xdc2352c6a70d4a 0x237c3e646a78702 0x283e26a856891bf 0xffa508c97b0f35)) (q (w 0x192c31c4a138056 0xb5c46e866e942b 0x100435383fc942f 0x2866116821a8d4f) (w 0x1c5450dc7cb0de9 0x286650c825e8e2b 0x7f44234a1d84c2 0x984416484790d6))) (q (q (w 0x28862f8883e943f 0x3a511c421068d 0xa7c1824a2581aa 0x1af438e4a278d2a) (w 0x14bc18d868c8d7b 0x6fc2cc471d8d22 0x28ae38987c69453 0x1c32516c52f0d11)) (q (w 0xebc20046b98d72 0x28c63258498945f 0x1862519c76f0cdd 0x1a4451ac41704da) (w 0x28e62d6866e946f 0x20ca39fc9090e7d 0xebc484c8390a9e 0x105c30c4a3b923a)))) (q (q (q (w 0x234408284b2947b 0x1e4e3d087928967 0x8d412e4a3f8e32 0x79c12e4a41845e) (w 0x1ae635c87829487 0x17823c1c29f0601 0x1f2c3c74a4583fa 0x177a524c709148f)) (q (w 0x119a51fc303147e 0x10841ff4a4b8902 0x293e35e82fe949b 0x1e3a489c9130495) (w 0x1a542f1824b1436 0x1d2e3e1874a9437 0xcfc2278a518e4a 0x1cde3e1873694a7))) (q (q (w 0x15e44afc53512bd 0x10942b94a558aea 0x18a42d5866e94af 0xe461c880c294b3) (w 0x1a3a51cc6911471 0x13641a34a5b8be2 0x297625d84b506b6 0x297e26f835b0971)) (q (w 0x1e042f183e30b31 0x1bdc35a86b70f1e 0x15fc0fe824f0dea 0x17c430b46b58d2a) (w 0x1bde3dd87808d6f 0xd1a3c0c3650801 0x14dc1a3478f86b6 0x298e242834694c3))))))) (q (q (q (q (q (q (w 0x29961e8892f096a 0x12e2533c35b07f1 0x7bc2e9493b9276 0xd1a534c6210c4e) (w 0x29b626c8a6b89be 0x922537c3670975 0x189a538c2d70e16 0x13bc1a34a73884a)) (q (w 0x1d764f3875c94eb 0xd1a4f3c5ef0939 0xb243304a7788fe 0x14d45304a798ce6) (w 0x29f6264866c94f7 0x1e6251fc695147d 0x1ae416b4a7f8e0e 0x7cc2e84a818b2e))) (q (q (w 0x278c3474a838ce6 0x1e4c2f049e38d22 0x2a1e2c78614950b 0x258a0b1c41f02c5) (w 0xfe24b1c60b047a 0x7a40ed4a89884a 0xcf2545c2e303b7 0x27ec3924a8d858a)) (q (w 0xbc392c33f000e 0x3a4072803313f7 0x2a3e0c48125024e 0x2a4614b829d13f9) (w 0x2a4e037832d02f5 0x28fa54ac431068d 0xf442ba4a9783fa 0xd1427a8a998af2)))) (q (q (q (w 0xe242ba4a9b8682 0x51440e4a9d8aee 0xd142a34a9f90f2 0x105c2b345458a8a) (w 0x2a863ba87a28a8f 0x3a551c1e90361 0x261a552c10b021a 0x10b42bb4aa785ca)) (q (w 0x238c3364aa98346 0x2aae32588e38d2e 0x1f62472c8e50ac5 0x1a5c27f8aad932a) (w 0x152c34e851f155f 0x14043ae82d49563 0x1d761988447053e 0xe5e1cb839d0e49))) (q (q (w 0xe761c583810b4d 0x6c2559c4e10969 0x66421d4ab5847a 0xd141a185730aea) (w 0x2ae61eb8608956f 0x2aee25784ad091d 0xf255ec5f10bb9 0x7c455fc021070e)) (q (w 0x2b062df862883e3 0x110622484410e49 0x112627884ed068d 0x2b0e13185ab0c51) (w 0x2a5253ac4eb14e9 0x8e455c4a958856 0x17b2562c6290c42 0xe24482834707a6))))) (q (q (q (q (w 0x19ec33a8468920b 0x234e469866e958f 0xf2564c5ad09aa 0x2b2e06180bf003e) (w 0x140a566c3650975 0x290c1304acf8a3e 0xffc01282ca9487 0x17c02b83fc95a3)) (q (w 0x14044aa856295a7 0x1dce550877295ab 0xb544b5c96b0ead 0x2b5e2ff81b09543) (w 0x184a56cc2f50361 0x170c2d14adb8812 0x101c2b34add839e 0x2b860d0811095bf))) (q (q (w 0x1f7e34b87df0ead 0x2392571c7d90d2d 0x147c4724ae58a5e 0x1f243e587d895cf) (w 0x1a24574c6970fb3 0x1cbe397833e95d7 0x19ca576c7c70d15 0x23842b04aef8c36)) (q (w 0x1df42c947d58faa 0x1dd43ab48e18c26 0x2bc635e87e08eaf 0x184a579c697060a) (w 0x2bd62d688d7119e 0x1f84388c7230e21 0x12d257bc69705aa 0xfe257cc4b10056)))) (q (q (q (w 0xfe257dc3490806 0x100257ec3fd004e 0x2bfe53783670046 0x1f6634b87d90d15) (w 0x2bf2580c31b0601 0x1f243474b03884a 0xdbc25847c98f96 0x12f425847cb95f2)) (q (w 0xfe457e8370960b 0x2c262708a82960f 0x15ca585c4e10ae5 0x1a5a586c3d707a6) (w 0x16b42c9490b9216 0x2c4616181b0961f 0xcfa0e7c1cf0b45 0xb41b647298e52))) (q (q (w 0x16a2589c5a10b46 0x24042d4436986d2 0x16ac30949018b42 0x2c5e2df8672962b) (w 0x2c1a58cc76b0ac9 0x1cb419f4b1b8752 0xcfc4ae86e68e5b 0x2c7627087ca92bb)) (q (w 0x1a5a10ac22d0429 0x172c0d847d58faa 0xfac4c98564963f 0x2946528833e9327) (w 0x1a5a3b1c7750ec5 0x13643e54af195e2 0x2bc657883009643 0x1402591c2890361)))))) (q (q (q (q (q (w 0x15e2556c697155a 0xf9a592c577090a 0x35c0074b27869e 0x2cae1b284b09653) (w 0x235a596c5bf0c41 0xd744e248d78d3e 0x28063508a00938b 0x246a567c54b159d)) (q (w 0x1a7c496491b8d46 0x23ae34f88ea925b 0x2ada2a3c6a30a8d 0x268c4904ab78a7e) (w 0x26862a089a09243 0x2b9a4c6c3311319 0x152c56a4ae78a96 0x12361a0848c95ab))) (q (q (w 0x1a564c6a11591 0x1ac400346af8d5e 0x1aa635480068d63 0x1a355c6ab000d) (w 0x1b0400e40078d5a 0x1ab636e81a8803b 0x6a2360c6df0351 0x1b8c0d446dd8dc2)) (q (w 0x8ae378822a8353 0xcfa160c7050581 0x1cac19f46df8e4e 0xdfe39a837e867f) (w 0x155a1e4c73d0791 0x1f8434b45578ed2 0x1a5e3ee86968dc3 0xf221bfc7bb06fd)))) (q (q (q (w 0x1dd436743c98f42 0x1b663ba86d88d9f 0x1b42364c7230d91 0x1c8c36d46d18e46) (w 0x8ae391822a8db7 0x1cc2160c7230581 0x1f0c37446e38f86 0x1aa63e286a88dd3)) (q (w 0x1b7a360c7c50d81 0x1ecc35546df8f8a 0x1b763d986dc8d57 0x1a378c7b30e51) (w 0x1e5c19f40078f2e 0x1b2e3b386ca867f 0x1aba36bc7670dad 0x1d9c39646af8ece))) (q (q (w 0x1b9e39086e68e0b 0x1ac2377c7210ddd 0x7ac38146b18e42 0xcce19989ce8e07) (w 0x2b9a390c3d91341 0x15443ae47238d3a 0x1ca61e685728e4f 0x2c9a395c34907f1)) (q (w 0x26543a0472d8736 0x8e40d589d88e63 0x1cf653487358c12 0x189a3a0c1451601) (w 0x1d9e19d875d87ae 0x1da62d985b511e5 0x1dd600580d91515 0x17823cbc90b0c2d))))) (q (q (q (q (w 0xa3c0d847a185fa 0x19b44b784a08f67 0x1ece14487b28f77 0xb523e1c3a7160d) (w 0x16c1dd47c58e22 0x1f861ff83f90fbb 0x188431482390c11 0x256e4ad850292df)) (q (w 0xc6c29481450d1e 0x273e32b8b169343 0x2b8a4ecc32d0679 0x3642324ae7932a) (w 0x2c9e358877a9603 0x6642bb4b2f8b06 0x169a598c541085a 0x2cd62d58b338366))) (q (q (w 0x1e5a59bc5bf1589 0x118425d47978be2 0x2cee1b584ba9673 0x18e259ec4eb139d) (w 0xcf259fc4a7059e 0xf9a5a0c2630622 0x3f43dd4b438692 0x13fc3b187848f77)) (q (w 0x1e161cd834f0b26 0x1a225a2c2f115b1 0x25ec27f86350bb2 0x241b883fe8bb3) (w 0x18c42804b4780b6 0xf9a5a4c68d0e82 0x23ca5a5c6130e7e 0x3f42504b4d8b72)))) (q (q (q (w 0x2d46012800e969f 0x1e223dcc7b90cd9 0x2c9c2c047898e0a 0x235c4e58abc964f) (w 0x15da4e5c64b0afe 0xcac0d84b538806 0x17ec2fc88f28657 0x2d5e2fb88f296ab)) (q (w 0x2d6614483250679 0x184a5adc90b0c25 0x16fc5894b5d8be2 0x2d8621f84b496bf) (w 0x2d2629481451691 0x12ea3bac0df0ee9 0x16ac3104b63804e 0x2946528845096cb))) (q (q (w 0xd62557c39b155d 0x6cc2d14359802a 0x10243ea4b678b56 0x2da62be863a8fab) (w 0xa2e148828b0361 0x12c2148c5f10d11 0x13fc5b5c349087e 0x12c406c846896db)) (q (w 0x17042d04b6f8972 0xa4c19e4b7186c2 0x2dd61b085a096e7 0xf9a228c74d08a1) (w 0x18a21acc3eb06b2 0x441f7474d8526 0x113a1a8c351094a 0x113e31b8635019e)))))))) (q (q (q (q (q (q (q (w 0x12e259dc10d1675 0xf042ee4b778692 0x1acc3c543c1878e 0xa4632582908f17) (w 0x2de62d483850b45 0x12e25bdcb650b25 0xd8c1a34b7d86d6 0x2dfe54a857686c7)) (q (w 0x127a5c0c38f12dd 0x13642ba4b83869e 0xe045b74b8596fe 0xd845b74b878686) (w 0x17044b74b898686 0x3e45b04b8b8682 0x2e36297856496c3 0x14f629e853b068d))) (q (q (w 0x102435dc6bb122d 0x25064a0868e971f 0x168c2d0802d03b1 0xb8c16182b69723) (w 0x2e4e2e48346856f 0x2e5627284db068d 0x2df25bac5c516e9 0x122c53c4b97821a)) (q (w 0x2e6e2df8b171733 0x22be24283d1115d 0x2e761a185c914f1 0x29e25cfc5fd0c41) (w 0x80a5d0c3430716 0x18d2374c6ad0dd2 0x2c2a5d1c7db0f56 0x19825d2c3cb079a)))) (q (q (q (w 0x1c920d6c5d1035a 0xa9c0d840418082 0x2e9e2018628854f 0x2e7a5c1c4471705) (w 0x1f7c5c14b9f952a 0x2e0e20186268fbf 0xcaa5d4c0f90975 0x10245ae4bab865a)) (q (w 0x2eb62d88b5496bb 0x1caa5bac58516e9 0xc6c5a44baf872a 0x2ec61ca83f89693) (w 0x2c1a5d9c3650b41 0x1bfa5dac3f90706 0x240c25c4bb78d82 0x224200490386ce))) (q (q (w 0x25fc39b83a49773 0x1cde2628b4e874b 0x18da3b9c7730c2d 0x2dba5a7c6510532) (w 0x2b325ddc34306b6 0x192c3464bbd8216 0x1dbe3b78562977f 0x1b7c00d873306ad)) (q (w 0x6ec2ca401b8b2a 0xd242c943578b6a 0x1b7e01281d88b6b 0x19ba399c3cd14c5) (w 0xe141fc4bc1966a 0x118408584b49787 0x2f1e1e78620978b 0x2f2620d85bf12c2))))) (q (q (q (q (w 0xfe25e5c4a907f1 0x106c5114bcd8752 0x10842e4896e9447 0x10845334bcf868e) (w 0x2c6e1a08b1a97a3 0x191c33c80d70565 0x7b43144bd3896a 0x25843ee83fe97ab)) (q (w 0x2f0416b47dd86ca 0x18962f786249783 0xd045ebc35b0fc1 0x1cd61e7873497b3) (w 0x25ba5edc23d0679 0x1cd45344bc7978e 0x2f761e68a768e6b 0x25ba5efc3490949))) (q (q (w 0xe9c2c98be18b56 0x2f8e1ff83fd0692 0x2f9625d83f70a2d 0x178a1bdc37b0b25) (w 0x75c1b44be78402 0x2fa623e846886d3 0xd9425c80d91655 0x37406a8acc97d7)) (q (w 0x16841c7890097db 0x2fc63ab87ae97df 0x184a5f9c1e703b1 0xf3c1fc4bf58f3e) (w 0x2fe619681b097ef 0x127a5fdc4470941 0x11842584bfd888e 0x111c3dd4bff86b6)))) (q (q (q (w 0x265c25347bb8c96 0xd245444c0189fe 0x255c1814c03872a 0x301e05b88c2980b) (w 0xc0a604c3830fc1 0x1c4416b4c0b8d7a 0xd1c1eb8620981b 0xb5435c8592981f)) (q (w 0x304e14f898c9823 0x29e260ac41914e9 0x25042b14c178cee 0xc8c0d849418a5e) (w 0x105c3b985469833 0xa3414381b09837 0x19543298b54983b 0x30860a28500983f))) (q (q (w 0x308e3468c1f0d1d 0x3a612c3251689 0x1c8a613c02901b2 0xc6c3474c2989aa) (w 0x12e423e89069857 0x2d52616ca6f06ce 0xa925aac5b70b72 0x2441fe4c2f8196)) (q (w 0x30ce047825c9863 0x30d62a0853f068d 0xea44624c378ae6 0x9412a8bf29873) (w 0xd1433b87e097e7 0x30f613d825c9877 0x98261fc0910801 0x2662521ca4303ba)))))) (q (q (q (q (q (w 0x29824cccbfd088e 0x2e7c53a4a61890a 0x61c19e4b9f89d6 0x31060e585a297fb) (w 0x2e0a621c5e50c4d 0x11f45804b838bde 0x31161e583ba9603 0x15da623ca9d09e9)) (q (w 0xa1c4ec4c49884e 0x3bc0a8817e9897 0x19bc4748596989b 0x313e0f581dc91d3) (w 0x3062628c1cb04b1 0x8ec03d4c19864a 0xcca629c17d02fe 0x6cc1304c55828a))) (q (q (w 0x3c2898afe98af 0x2fb41b2840100ae 0x316648e89090dca 0x20ba62dc18d1029) (w 0x272c41d4c5d85c6 0x12f45ca88431202 0x24241ca83f10962 0x1b941a38453107e)) (q (w 0x19dc2c58841107a 0x20ea62fc91d0cf6 0x210c5018c5915ea 0x12f44578b950a2e) (w 0x100c48e86e50d22 0x3186176882e95eb 0x55c40a852f13d6 0x122c28b80d5001e)))) (q (q (q (w 0x16b44218a830c92 0xd2441d89b311c2 0x2bd425884b51656 0x21042f88c5f15fe) (w 0x19ec33b8831107a 0xd1c41f84530cfe 0x100c20e84230852 0x247448486e50d22)) (q (w 0x289428b441d9072 0xff424580890847 0x24244b0891d1506 0x289637284b515f2) (w 0x280c475855b11c1 0x210c2d686910afe 0x2bd633b88408ab7 0x20f262fc5f10ab6))) (q (q (w 0x247462f8c638cf6 0x24244b0883b1072 0xd2441f86e5083a 0x107437284b1144a) (w 0x1cac62f4a25868e 0x28945ca867b107a 0x24244b0883b1072 0x247441f86e5083a)) (q (w 0x289618d88148e57 0x7f40078a3f02a6 0x2b4c41889b30be2 0x19dc41e813b15fa) (w 0x247433d85170cfe 0x1b9448489611076 0x296c4f085de98bf 0x26cc18d85f103fa))))) (q (q (q (q (w 0x19ec33b8831107a 0x319648e86910cfe 0x296a54bc31b152d 0x319e18d83331456) (w 0x146429e8c651029 0x1cac462882d18be 0x20fc4b0883b123a 0x299c3728909083a)) (q (w 0x1cae20e89090dca 0x1074484808907f9 0xd9c04683fa918b 0x92c4f385de94cf) (w 0x1e1c3bf86fd148e 0x26cc2d581fd0b26 0x19ec5628831107a 0x1a5433b85170cfe))) (q (q (w 0x1f41a489611076 0x1b9448483f907fa 0x23d45bd49e7923a 0xccc54b87190bde) (w 0x19ec33b883d1366 0x54c4188815123a 0x20b44f3813b02b2 0xfe41fe8349011e)) (q (w 0x20ec48e845f0e56 0x1b9420e890912c2 0x1cac462800e8e57 0x107448486e514ce) (w 0xd9c04683fe8e57 0x7d40fe8a1e811b 0x291c08585e3189e 0x20c426d877f096a)))) (q (q (q (w 0x19fc39a896f17c6 0x20ec1a386771366 0xe541ff836506b6 0x117c51d883d074e) (w 0xec420e808d001e 0x1b9448e89090e56 0x27e40d985a8918b 0x162c33f88310e6a)) (q (w 0xe9c1a38c3b1082 0x1f451d883d1702 0x12c45ca808f105a 0x12ec085882f074e) (w 0x3c22f88c507ee 0xec4372841d011a 0x2316484891d0e56 0x290a4fccaa50dc9))) (q (q (w 0x6fc416867f1432 0x27e42cc882f0366 0x136c3c884b50dee 0x21044d9855b157a) (w 0x3c1a3845f0cee 0xd9c1ad83f71076 0x20e4372834906ca 0x24741d883a7072a)) (q (w 0x231441f85f11212 0x156e3958a3b107a 0x2e5442189cb15e9 0x286622f84b1097a) (w 0x3a533c6f70b29 0x10743728a19011a 0x24741d883a7072a 0x1cac51d883d1212))))))) (q (q (q (q (q (q (w 0x28662ad88c5107e 0x2e545f786770b15 0x1b94046800f17d6 0x20ea046c91d1212) (w 0x23142ad808d1432 0x1cac51d83a70762 0x23648e8909083a 0x108a20ecb810e69)) (q (w 0x247448486e515fe 0x280c14f8a0a8847 0x19fc42089b31062 0x24744fc882f0cee) (w 0x12c45ca84bb01f2 0x15c28b455b8dca 0xec41fc8401115e 0x2474484855b0e57))) (q (q (w 0x108a2adc6e50962 0xe9c1fc872b115e 0x1b9425884bb0ab6 0x296a2adc91d1212) (w 0x15a441f876d12f6 0x296a462c4030836 0xf724c7c417131e 0x5cc34780650bde)) (q (w 0x1ddc3b686db12f6 0x8dc03b40658d22 0x1b723bbc62707ba 0x164c37880eb03c6) (w 0x22d439c81710b32 0x1f4c3e383a30db6 0x28fc347820103f2 0x104c3bb85ef13c6)))) (q (q (q (w 0xef446280650ad2 0x14bc4c7883f07be 0x1f9440a831b031a 0x22d43d340658d22) (w 0x1c7441787c705c6 0x1945ca8a0313d6 0x21044d988150a5e 0x4ec06d81531062)) (q (w 0x13e428b867f0cee 0x20f40468839123a 0x24241b3800f0692 0x1b942ad84ad097a) (w 0x3ae141862680cb 0x20c418d898f107e 0x2541eb818d0cfe 0x14f41fe8347102a))) (q (q (w 0x19428c8a65090a 0x247434884bd095a 0x20f404687e51072 0x1b942ad836706b6) (w 0x16ac60840659212 0x27ac3248a030ce6 0x26cc33f8831053e 0x14f433b88151082)) (q (w 0x27e4211882f0a32 0x1a5403284b501f2 0x156c1ad8349123a 0x43a032c6e51212) (w 0x1c7450182ed05ee 0x19ca0f1c77f12f6 0x283c3fe42019732 0x2b1408489470806))))) (q (q (q (q (w 0x1c7441f882f0fa2 0x210c50185ad13d6 0x78c2c985ab0402 0xd9c1a48691095a) (w 0x14f440a818d0a32 0x2474372890906b6 0x210404687e51072 0x279c41641099366)) (q (w 0xff44c78091107e 0x42425a8a65097a 0x19dc33f88310636 0x194006883d0d22) (w 0x14f440a818d0a32 0x1b94484855b06b6 0x2343f28839123a 0x2aea084c91d0a1e))) (q (q (w 0x1c7407184238c92 0x24e436c87c702e2 0xccc41f871b0e26 0x6cc130882d18ca) (w 0xd242c681e30b32 0x210448486e506ce 0x19fc418831b0cee 0x2343f2818d123a)) (q (w 0x1c72071c8390a5e 0x1db45ca897b1406 0x12d425e8569118a 0xc6c0c6852f01c6) (w 0x21044d988150806 0x2b4c02e80571062 0x19fc33b813b02ae 0x19400681090a2e)))) (q (q (q (w 0x247448486e50d22 0x20f404687e51072 0x108c38e40658ab6 0x1dfc25a897b01a2) (w 0x20fc39a8be3172a 0x14bc18d89e30be2 0xfdc1f883950b1a 0x38e1ad83a7068e)) (q (w 0x1924417829f0c6d 0x12d42478a0513f2 0x1cd45f18b950efe 0xd1c1d8858d0dca) (w 0x42648e8909074e 0x9b40c6c25f1059 0x166435b833b0366 0x1e444e486f70f32))) (q (q (w 0x42441f8417157a 0x38c40a80f118a6 0x143441888411366 0x3c33f86770a2a) (w 0xec41f883f7068e 0xd6c0328395074e 0x1a442ad834906ce 0x20e448e89090dca)) (q (w 0x19641e808d0fca 0x38e53c81ad1505 0x18d4078c9e50c25 0x1a444218a030b5a) (w 0xa5414f8c5c8213 0x1f5c2ca863b0366 0x1a443098799116a 0x194432788f2835b)))))) (q (q (q (q (q (w 0x1f5c2ef863503f2 0x24c00741e39392 0x20b428ac0910847 0x1e6435b826d0ab7) (w 0x6b42d885af03c6 0x38c25484ab120e 0x24243488347077a 0x20c4229845f0b1a)) (q (w 0x20f42f881090cfe 0x20e404687e5082e 0x117442089b3107e 0x19421f86e5123a) (w 0x13945d083f8835b 0x17c408481ad06b6 0x20e4484883f082e 0x10fc41e808d0fca))) (q (q (w 0x1b9422e89b31082 0x426032891d0a22 0x164a0d6c42107f1 0x1bf437b89211586) (w 0x177a0f1c7950f22 0xf740fe81e30bde 0x3c048804f105a 0xff457e834900fa)) (q (w 0x2f441a3841b07f2 0x142428888310212 0x117c41e89090cfe 0x19422e89b308a6) (w 0x18d2032c6e5123a 0x19ec03241098f52 0x17bc30b4065923a 0x18d44f482d683c7)))) (q (q (q (w 0x2fba2b4c6730c92 0x162c5ca834716e2 0x20ec1b28a3b074e 0x114c22e890900ca) (w 0x12e238ec91d0dca 0x1f0239cc4b1184e 0x27e4334882f181a 0x2b344218a0301f2)) (q (w 0x1ce425e871d172a 0x16842d485ab0366 0x1a5434888410b16 0x1b94032883b06ca) (w 0x24741d883a71476 0x1c7648e86771212 0x22bc007845f0a2d 0x258448e8739004a))) (q (q (w 0x242437283650802 0x19441d871d18b2 0x16a433d858a8eef 0x24241b287770eff) (w 0x2474032883b0cee 0x19dc3bf47778dca 0x20ec3728365123a 0x20fa3d3c90900ca)) (q (w 0xd1c3cc8925146e 0x93c2d5838b0de6 0x20f42c581fd0b42 0x1a5433f867b1062) (w 0x1f44b0808d0fca 0x20b448e88390cee 0x1c7420087770122 0x19441d86e506ca))))) (q (q (q (q (w 0x2363d381b31212 0x234229872b1655 0x19441d83650eee 0x19648e89090dca) (w 0x16a42d581b3142d 0x1ae42cc408d8b42 0x9ec4dd46b985ae 0x281c31a46e58356)) (q (w 0x90c2ef46f391ae 0x23d43c986150b2a 0x244a121c6910f3e 0x1f3a38ec6b703fa) (w 0x31141ff42438486 0x1e9e49d83fe8eef 0xdba3d4c5f70d15 0x231625d84b50706))) (q (q (w 0x16fc627490988be 0x24761dc85169227 0xff41b280611485 0x7ac0ec492587fe) (w 0x12e249cc5a10b52 0x24ee1b38a6f08fa 0x16a24c7c69514e1 0xd9449c49e386ca)) (q (w 0x76e0ed82b693cb 0x6de0e081b713f9 0x1f9a0e0c57f0c69 0xa7c31c49e784da) (w 0x10f61e8843c93d3 0x9224f5ca050c71 0xa7c16949f98dfa 0x1e043d38acc940f)))) (q (q (q (w 0x12a448347a786ca 0xd942d34a0b88fa 0xe3c1c284b8941f 0x1a544a582d4942f) (w 0x76c01282b69433 0x9401385a8946f 0xd044978bd69477 0x2aee201861694e3)) (q (w 0x1a2a518c29f1461 0x6fc44749f393e6 0xd7e1af8a4c9587 0x10844b7838507fd) (w 0x29362df85a28843 0xcc414b831505fd 0x15e429f81628663 0x2dee2f383ba95ff))) (q (q (w 0x15da5ccc8df0521 0xf341dd4bd7982a 0x30ee1c283709823 0xdc2622c5f10d15) (w 0x1a44fe4c538706 0x3940b84c5980ce 0x15fc31b4c5d827e 0x18862e4862098bf)) (q (w 0x20cc632c07f0fc9 0x2b0e561885098d3 0x158a635c51f106d 0x10241f54c6d8a5e) (w 0x2b6e3518ada98df 0x1bb2527ca4f0dc1 0x86a376c2030d5e 0x20ba638c259045e))))))))) (q (q (q (q (q (q (q (q (w 0x1cc41f5494f929e 0xbac192894e98e7 0xbbc0d881a1067a 0x251c3d74c7585e6) (w 0x267c26186390ac6 0x280c06f84b5106a 0xa5442082b50a5e 0x1a54349830f0cf2)) (q (w 0x130c56a46399086 0x20dc41a8529133e 0x3c04b815917d6 0x96401281dd00ae) (w 0x18e409d869304ba 0x81441c8843102a 0x96402b8b508c73 0x4dc31c47af84ba))) (q (q (w 0x61c096819d0326 0xbac0d88325067a 0x31d417982f705de 0x2b5617589848c73) (w 0x2b525a8cc190679 0x18e6175894f0c72 0x18e417982ef12f9 0xc3c33c82b48c73)) (q (w 0xbac31c898492fb 0x2b5623f84688c73 0x1cfc1f5450b8a16 0x1cfe206839b0d6e) (w 0x21044d98a03118d 0x210c349867d0cf2 0xe6c4ad8a5a918f 0x19aa4adc6950d26)))) (q (q (q (w 0x27cc3354a099412 0x9ec3d749f38d26 0x1a54349873e98eb 0x96416d830e8e7f) (w 0x17c42d689f298ef 0x1dbe3b7866c93e7 0x1a4c205839b1325 0x2de41b649938d2a)) (q (w 0x7b40f4825898f3 0x31f601a813898f7 0x31fe205841710e9 0x1fea640c5ff1375) (w 0x201a641c82b09aa 0x174a642c88d09aa 0x2a543144a17942e 0x322620b8ac8990f))) (q (q (w 0x3222645c3f50975 0x26441f54c89831e 0x1acc3bd8582991b 0x323e1cd83e68ef7) (w 0x612648c39b07d5 0x324e2a0857707aa 0x32565f586711765 0x6c264bc457068d)) (q (w 0xb940d84c9985e2 0x207a64ec2e91937 0x228a64fc51f0a5e 0x192c3fb4ca18c96) (w 0x1a54349876e8fef 0x15d454c85489947 0x1a5434987ba994b 0x1fc39f47bb8992))))) (q (q (q (q (w 0xc3c06b897c8e7f 0x32a62bf8852994f 0xc3a655c6390ff9 0x9f40d88323055a) (w 0x31ea656c25304ee 0xf6403d4caf8612 0x32ce0bd817f1963 0x1a4c1cd840d0f19)) (q (w 0xd041a185488f1b 0x270e64f89c2996b 0x328a64fccb51539 0x210426a818b1406) (w 0x261265bc843102a 0xc9419181b1195e 0x32ca65dc33d1973 0x20f2659c00d02a2))) (q (q (w 0x14a41484cbd8cfa 0x19f433f883d106e 0x2e1a65fc7b712f6 0x15e454c843b0cfe) (w 0x16b441a883b17d6 0x19ac41c84bd0992 0x205465f8a010cda 0x19e44208a031966)) (q (w 0xa0417882c71086 0x1a4c191828304ee 0x6c4141883f1956 0x261465d827704fa) (w 0x12f428c8b989967 0x192c34985790aee 0x96410889d49733 0x103457e88329977)))) (q (q (q (w 0x178430b83950806 0x1f1c3e789c90f3e 0x330620b8838997f 0x12f430b88cf0cd9) (w 0x1a4c5cc85750806 0x63c60d4cc38be2 0x14646614c1b89aa 0x19e44208a030522)) (q (w 0x7d4107800f197e 0x17c460d88391966 0x6c41788843107a 0xa0c41f827704fa) (w 0x98c4c282810fca 0x32fe34986951956 0x331625a8af9021d 0x330c2b588350a16))) (q (q (w 0x21045018b990f76 0xc3c33f8679106e 0x17c460d8839197e 0x46434a8693107a) (w 0x98c4178cb31956 0xa0c41f82810fca 0xc8c17888430586 0x261413b827d0362)) (q (w 0x75412f4c1b8cfa 0x32bc0d84cab9476 0x306c19e83250646 0x162c2d14c1b930a) (w 0xd1a657c67d0cf2 0x97a216c42d0866 0x6c2659c0230052 0x19d42c44cbf8466)))))) (q (q (q (q (q (w 0x130c46a4cc38bda 0xd1421c48d5906a 0x33262048564998f 0x185c664826317f9) (w 0x1f3c3e8879f128e 0x16410d4bfd8812 0x7a40d58c7b04be 0x16b430a4ccb83da)) (q (w 0x333e25d8968999b 0x33461a18a951715 0xfaa669c5bf0c45 0x154c1cd89170e8e) (w 0x335e54a857299ab 0x20ea66cc39b106d 0x337633c8cdb9366 0x329266fc39b0a05))) (q (q (w 0x32f2670c5750916 0x2cfc46d4ce38be2 0x1a243e3874f0fae 0x33962f888e0967f) (w 0xdba084c1090b25 0x339e2348b6f0016 0x2d6e34d85f116b5 0x19c40f9838f0ba9)) (q (w 0x33ae0fe85de99d3 0x28922e3c5c70b45 0x1bec1264ced8306 0x33be33f88308df7) (w 0x33c627787c314e9 0xc6019803111e5 0xff2019c3af07f9 0x33d62138cf3811e)))) (q (q (q (w 0x318e2f88c63106d 0x2c1c1b883cd0fc1 0x15fc47b869699ef 0x30062238c0091ef) (w 0x33e643584c91001 0x1ffe42c84c90ffd 0x26ea67dc2fb129d 0x8bc12c4cfd847a)) (q (w 0x9dc19e84b505be 0x132441a82e50362 0xd1c23f82ed1086 0x15d454c8cfb0ffa) (w 0x14242584cff897a 0xcb441a8cb51a03 0xb9442181b10992 0x340e25e833d05da))) (q (q (w 0x1ff468182771935 0x15e42ba8cff0702 0x202267fccfb097a 0x225a404c4c30992) (w 0x340e4048813098a 0x201643d84d51009 0xbb442188c91071 0xba467d8cff10f7)) (q (w 0xd1421d48c999f6 0x29e42b98cff8686 0x20144414d058402 0xbb44214d039a06) (w 0x20e4684c4d51a0f 0x23243fe81610336 0x341a685c2fb19f6 0x34363fe88350992))))) (q (q (q (q (w 0x17c41a4840311c1 0x26cc41e84b10ae6 0x19dc33d85130a1e 0x143e141883f0b5a) (w 0x22b445a89b30b29 0x24c430983490f32 0x343e2d6883d0be2 0x26a441d850f04b9)) (q (w 0x143e421805d00ae 0x57408580dd0969 0x66c68682ed0a1e 0xbec25e8d0b10f6) (w 0x143e4648cfb0d26 0x2be4685c10b001d 0x43415b4d0d896a 0x117422f800f03a2))) (q (q (w 0x16b441f4d0d9a1a 0x280c4d98cd70212 0x74c41d867b0a12 0x210c25c82b70692) (w 0x114c21f8d0d001a 0x20fa688c45d1082 0x15cc66b84031a1e 0x20ec229867b0a12)) (q (w 0x1a2a687c1b303a6 0x17c45fa4945928a 0x100c41f87ad0b5a 0x26cc2b98cd70c6a) (w 0x19ec2848a03107a 0x210421f88430d26 0x2fd43bf883a97eb 0x114c68884af1a1e)))) (q (q (q (w 0xbec421869308ba 0x14dc1d685168eff 0x17c420688e097eb 0x20cc41f89b30b5a) (w 0xe141ad896f1076 0x20f41a4838106c2 0x18402d82609a1f 0x343c1a385350a2e)) (q (w 0x210c5fa86770cf6 0x145a688c1a30fca 0xd1c3e585350762 0x74c33b867b1a1e) (w 0x1dfc2588bf51a22 0x20e40d187e51a1a 0x210c26484d5106a 0x33ec34982fb097a))) (q (q (w 0x143e3fe850f1192 0x165433d86771365 0x12c41c287ca8eff 0x33ec176850e9a1b) (w 0x2ad655a86268a1f 0x15ca687c05904b1 0x2d343354d118806 0x23340b9806b00d2)) (q (w 0x2efc3e987cd0db6 0x210c26784d71406 0x31742288c209a27 0xe6436d875b067e) (w 0x296c4d087d30f8e 0x210433a883d0be2 0xc6c29486950d26 0x39c14d82c0867f))))))) (q (q (q (q (q (q (w 0x280c5df8d130fa6 0x13240a28693067e 0x14a442184cf09ae 0x81c04b433f8636) (w 0x74c12f8259135a 0x2444194451972e 0xe6c5e28025001e 0x1a044d0825d04b2)) (q (w 0x32042f78233107a 0xcfc41f84510dca 0x68c3f28187097a 0xcec41b819b102a) (w 0x20d417282e90362 0x1ff417688430992 0x33ec464850f10f6 0xcfe17d86930d2a))) (q (q (w 0x1d6c1f38b6b0a09 0x268a228c6951322 0xcfe31c82fb067e 0x1f9440a84171719) (w 0x143e0c3819d0326 0x97a43dc0911249 0x11244a448c99a1e 0x10d463449258682)) (q (w 0x19d44204b6b884a 0x2fec5f8863a971b 0x7ac12f4b97888e 0xd042104bf183de) (w 0x343e2e589d48843 0xb940d8820518ed 0xe1c01d4c7785d2 0x15dc26c81629a27)))) (q (q (q (w 0x345e53685789a2b 0x142a580c4ab1601 0x2024402450b81ba 0x1ade34d86b6900b) (w 0x2efa404c3291899 0x1a6c52d4bbf8d32 0x2fee2a88bfa94b7 0x2e1a396c5530e59)) (q (w 0x1a8c6644b878712 0x12361a2848c989b 0x1f7a5aec6a316b9 0x2443d47df8aa6) (w 0x319e34d8c6690f7 0x32023dcc6930f71 0x6ac6874c818356 0x2aae34c8aaa9993))) (q (q (w 0x1f0a1a8c55506a1 0x1a8c3ea47c38682 0x143e351850e8fab 0x26a3c2c5550f09) (w 0x45204cc0990012 0x1cda04dc1130016 0x13945dd41138a9a 0x13962a78c6e822b)) (q (w 0xa422a6c54f1899 0x153c3ea42918d3e 0x1f562a98aae8e6f 0x30024ccc5511331) (w 0x1a6c38e4aaf8aa2 0x2d8e0118b628e3b 0x253c600c1d1056d 0x24005815c989b))))) (q (q (q (q (w 0x31be2bf859482bb 0x343e016859f189d 0xcf454682e91569 0x158a55ac40319f6) (w 0x34663df852f128e 0x250634a86931281 0x232468dc2330435 0x19dc41b4d1d84b2)) (q (w 0x158c4d9851f1a3f 0x1efc45a89470b2a 0xbb4421866f0f6a 0x34740d981d31076) (w 0x33ec19f86950d26 0x34862d582fb1346 0x326c0e485e504b1 0x61c67d8d210bfe))) (q (q (w 0x268c3138629156a 0x3272691c40305f6 0x189c67d8d258bfe 0x1edc28c87c89a4f) (w 0xd0c1c7866f19ae 0x1a4c17685d31086 0xc6c2f785ab067e 0x74c0e4819b102a)) (q (w 0x33ec17d89a31a3a 0x34a61cd89a08f93 0x348c41c8d270f91 0x100c3138629156a) (w 0x348e1a78596956b 0x26ea693c1b304bd 0x26fc12e823305da 0x191a695c25f03a6)))) (q (q (q (w 0x127c4d98649087e 0x25b437b85990cda 0x161c0d982db119a 0xfb42ff8d1d0e86) (w 0x1a4c2c6834f1376 0x210c55a833f0d2a 0x3274695807d05d2 0x34b667d82fb1346)) (q (w 0x25c19e80b90c4d 0x964464822f0466 0x34b441d8d2f83a6 0x268c64e8d2b1066) (w 0x16a2696ccfb05f6 0xac4313858b07ea 0x96417182090466 0x116c3234d3183a6))) (q (q (w 0x23543248a031082 0x1a4c2128a231072 0x20e222dc8430d2a 0x116c3148d210f92) (w 0x347419e82db030e 0x26ec2ff823d0b0e 0x34b4048800f1a62 0x34ac1748ab5106a)) (q (w 0x33ec17d89a3193a 0x12ec23e873888b7 0x18a468e83f51446 0x34c44dd8a170bfe) (w 0x20e23e4c091001e 0x2e43a681a31a42 0xdbc25c48d5830e 0x34b653684311a43)))))) (q (q (q (q (q (w 0x18a4696892f0871 0x180c19e88d5142e 0x1f244dd85ff047a 0xba464e8d2b08b6) (w 0x34bc17d8cfb1346 0x34ac174845b0f92 0x33ec17d89a3193a 0x1f262b3883888b7)) (q (w 0x1b9446ac6431475 0x313412c82e30466 0x34ac22d800b03a2 0xbec67d89a3193a) (w 0x1f264a387c888b7 0x19bc04b87bf135a 0x189c0c385ab0172 0x8bc119833d0c46))) (q (q (w 0x8c16f82591192 0x1a4c64e8d2b08b6 0x2ad467d833f0d2a 0x116e42182fb1346) (w 0x2ad60e981c91375 0x116a626c425012d 0x33ea22dccfb05da 0x25ec52d4d2d85da)) (q (w 0x34c617d89a29a5f 0x162a699c05d0f5d 0x2de42ea4d358bd2 0x190c2c54b798b46) (w 0xba45bc8c9d0412 0x33ec696845b05c6 0xd244d34d3784b2 0x25b433784a50b56)))) (q (q (q (w 0x17c42ef8791119a 0x2de4104857d107a 0x20fc42181b1106a 0x3c08582e905ca) (w 0x7d469b80f90046 0x1a4c12f82591192 0x116c67d833f0d2a 0x82464e49a79a5a)) (q (w 0x347a69bc2590b0e 0x1ed44c883eb0736 0x20cc2d6840d0cde 0x20fc421883b107a) (w 0x1a4c04580930fca 0x34b422d833f0d2a 0x3274104800f00fa 0x122c676408b99f6))) (q (q (w 0x192441e866313e6 0x191c104822f0462 0x20fc42181b11076 0xb8c06a80d901a2) (w 0xba4172808b0562 0x96412f8d2d08b6 0x33ec4d38d371192 0x27242f885de8117)) (q (w 0x20f42d6866f0f6a 0x20fc421883b1366 0x34b422d833f0d26 0x9640fa89a70412) (w 0x22e67d8c9d0116 0x34641c81a30fc9 0x2d4a331c409081a 0x137c56549a78a32))))) (q (q (q (q (w 0x1f9419e84b90476 0x100c204840d1072 0x17b4399857696a7 0x13642f8883d120a) (w 0xcf425c822f09be 0x82411f49058bde 0x17c45d58073107a 0x159c3f2818b102a)) (q (w 0x17bc48288391236 0xd3c41a8b530c26 0x1e7c19f86950d26 0x15f43df89470f7a) (w 0x22d42cb83490b2a 0x210c2d681b30f6a 0x20ec22d883f1a5a 0x18e43fe82df03a6))) (q (q (w 0x22c0e482e50362 0x82441e407399f6 0x1f94047825d0be2 0x20fc19f86951236) (w 0x307c3dc4b5388b6 0x20dc3f2852904e2 0x1dfc1a68815011e 0x20d41888bab1482)) (q (w 0x2d4c41c8905067a 0x1ef43cf86190c26 0x16542be87bf128e 0x1ed445a85970692) (w 0x18e43fe82df0366 0x20cc0e482e50362 0x20fc2d6866f00e6 0x22c0e9883b08b6)))) (q (q (q (w 0x210c19f869319f6 0x327c399434d9a5a 0xfe42bc8bab0a1a 0x2fa3bfc33d0aee) (w 0x1f94047825d0462 0x100c3bf88391236 0x6c40398833069a 0x1a5431c82e50ffa)) (q (w 0xd243df89470392 0x19bc3da88b50b2e 0x16b40d9833f0d26 0x116c41f8d2d1086) (w 0x33ec04581d31076 0xd3634988e880e7 0x64c41c8ac90ff9 0x210c0c386950336))) (q (q (w 0x22c0e9883b1a5a 0x20fc039866319f6 0x1a4c469477f88b6 0x16b40c3833f0d2a) (w 0x74c41d8d2d1086 0x1cc3318cfb0116 0x8fa3dcc45b107e 0xce40d8820700e2)) (q (w 0x29b45bb407185ca 0xcfc2f78071069a 0x16b403981c90366 0x74c41d8d2d1086) (w 0x33ec22d883f0116 0x16b419f8693139a 0x74c41d8d2d1086 0x20fc03986630116)))))))) (q (q (q (q (q (q (q (w 0x1ee441c8cfb08b6 0xe6c41e40719066 0x20dc563814508a2 0x21020e4c45d08aa) (w 0x2c040e444519406 0x192422886770c8e 0x23342ca88d70afa 0xcfc3cc879d116a)) (q (w 0x34b442185ad0366 0x1cc33181d31076 0x1dfc40a845b107e 0x7260458cfb05c2) (w 0xd1423f843b0ae5 0x16c12e47b98686 0x17c441e82131986 0x1c40e486130bde))) (q (q (w 0x210c2d68693001a 0x22c0e9883b1a5a 0x20fc039866319f6 0xe5a038c83308b6) (w 0x1d6c2828c210a4a 0xd343da834b06a6 0x117c41b81450cde 0x31408588c5087e)) (q (w 0x1a543498071001e 0x16b40e881b3067e 0x74c41d8d2d1086 0x116c41f8cfb0116) (w 0x1c6419877f102a 0x1c441a834f0699 0x16b40d9833f1066 0x74c41d8d2d1086)))) (q (q (q (w 0x116c41f8cfb0116 0x72668f884080e3 0x100c3f2808f07fd 0xd244a385670a8e) (w 0x1a4c337834d0f7e 0x16b40c3833f0d2a 0x1a2c2948c628697 0x235c3db897b0d1a)) (q (w 0x296a1a6c33f0d26 0x19dc41e88370a52 0xc6c1a684510cea 0x20e44bd819b102a) (w 0x1c4337834b0f6e 0x20fc421883b0b5a 0x22c0d981d300e6 0x116c67d833f0d26))) (q (q (w 0x29c0ba40719a5a 0x1c44d140738252 0x1034437407185f6 0xc6c5df408b8fde) (w 0x1c45538d30867f 0x16b4455407199f6 0x31e42d4434b913a 0x78e3cf81e2869b)) (q (w 0x178a1cbc6750b0d 0x196c323445b8736 0x196e32486468a4b 0x32dc05c8c4d1071) (w 0x20542d585290c52 0x20dc41d8151118e 0x19fc0d981d3001e 0x96401280570cf2))))) (q (q (q (q (w 0x1ff41028d2b18ee 0x18e464e833905da 0x1dfe03888310506 0x21c41989930fc9) (w 0x1f40388831136e 0x27444898258810f 0x135465147ef840a 0x19e442088431406)) (q (w 0x20c433f88370a3e 0xfd404b48c780e2 0x97405c85a1010e 0x96431482f503ba) (w 0x231c5a282050fde 0x19fc2c588370a3e 0x18e43fe81870cf2 0x1c4418867d107a))) (q (q (w 0x25f2043c8390506 0x2c0d7820518ea 0x234c5a288c691a7 0x18e43fe8187010e) (w 0x20e403888310672 0x2bbc24084b4810f 0x10942b8836d068e 0x26e42c585a119a2)) (q (w 0x19e40ee86230c52 0x274446982590fde 0xdb633e81ab040a 0x20cc25c839b1685) (w 0x189c20184250ae2 0x26444bd86890bde 0x19ac41a87b50f6e 0x20dc50187bb0a52)))) (q (q (q (w 0x1a4c33c867f1082 0x210c03888310d2a 0x1ff441789d50b56 0x66c40a867d107a) (w 0xce4043836d168a 0x1c4418877f0c72 0x2d6464e436d8506 0x57a482cc1b0fdf)) (q (w 0x2db41f3491381aa 0x10942b888330736 0x1a242f786270806 0x1edc4c8875b12f6) (w 0x280c294866b0f6a 0x19e433f8841106e 0x1c441886950d26 0x2d144ea85ab1086))) (q (q (w 0x20f431c836d0136 0x66c40a82830cfa 0x20c4482877f010e 0x354087408780e2) (w 0x6bc10288d3194e 0x18e419c877f010e 0x1c4418890506da 0x10a421281a4810f)) (q (w 0xfe42868a5686db 0x234e33e858a8eff 0x241604382ed1309 0x261248dc67d1345) (w 0x264e3d9808705ca 0x6c248dc0871235 0x1fbc4d149b985d2 0x26124e6c087130a)))))) (q (q (q (q (q (w 0x3232564c087193a 0x19ac41987b50736 0x100c2128b6b1406 0x188c31388410b56) (w 0x268c34a86930cf2 0x20dc421883d105a 0x2dac64888329687 0x16ac4b78403084a)) (q (w 0x1f344c888cd0cd6 0x210450186890f8e 0x20f434a86930cf2 0x17bc30185291086) (w 0x268c0cd88151686 0x20b456489cd1326 0x20dc482891b010e 0x246c46388389237))) (q (q (w 0x61c48286390ffa 0x68441c4905939a 0x268c33f89049237 0x135c5a64087810e) (w 0x2416349866d0cd6 0x264e5cc84030d6d 0x8fa4e6c54114d9 0x33da302c60500f2)) (q (w 0x1982564c573096a 0x192c45346618902 0x20ac294888c9687 0x5cc36d87d2969b) (w 0x2d4e18f806914b6 0x1ff442087bb1085 0x88437447bb906e 0x1b7438f83208443)))) (q (q (q (w 0x1c7e33f88368643 0x251c2b28b778a3e 0x1f9420b86170f46 0x20fc0c386950d26) (w 0x66c41c8197010e 0xc7c40a894f1836 0x21c41f82270bf6 0x9c415f8320863f)) (q (w 0x1a4c2f886b70d12 0x1e7c4bd8cbd00e2 0x1a4c2b287710eda 0x105c18f81870d2a) (w 0x66c41c81970fca 0x20fc4a78c1b102a 0x2d144214321810e 0x20e45bb83208bf7))) (q (q (w 0x253c60d88150336 0x1e8e294871e8643 0x31361908b99929e 0x20d2631c64b10b1) (w 0x31d634a84ff133e 0x210441a80fd17f5 0x25b463bc7fd105e 0x20dc33c8c750ebe)) (q (w 0x241263cc94f0cfe 0x1ff44208843088a 0x1f343ad88cd09fe 0x2e9422886890f8e) (w 0xf342b984bd18f2 0x1a5434983bd0796 0x3134190831d063e 0x20dc33c83950342))))) (q (q (q (q (w 0x19f441e85f10cfe 0x21c41f894f1836 0xeec19d89b6991b 0x19f433f8c8d076a) (w 0xed64a78c1b130a 0x2441318abb07f9 0x213255dc693136e 0x1eec41a47ff8ffe)) (q (w 0x253c33f8679105e 0x1ac1cc83c88f77 0x19b42678905081e 0x1a4c3fe87e51086) (w 0x6840d18087107e 0x1f34466894f1836 0x1a4c22886890f9e 0x3134190831d063e))) (q (q (w 0x17c433f88370cf2 0x20fc4a7867d107a 0x28ec00743c9810e 0x21c5848c950f02) (w 0x1e7c58a8672909b 0x129c59f87550c92 0xff41a484030ae2 0x241634a86930802)) (q (w 0x2a3c09184c713f5 0x1b444ca850102da 0xe843ac87510c9e 0x2abc2538b3f0732) (w 0x31407e86950d26 0x2d141028604898f 0xfe4327c4190676 0x24428a84c70692)))) (q (q (q (w 0x61c4cf80fd120a 0xed4626832102ce 0x20f42f8867f106e 0xf24043883f0cfa) (w 0x6843fe89850622 0x20bc60d81a30fca 0x131e4a786791082 0xc840b383110c9d)) (q (w 0x17c455d83c90346 0xed460d867d107a 0x253c4c28087107e 0x1d4624580e28c9f) (w 0x1e7c32789611616 0x1a4c32486890f9e 0x20f42f883b5189a 0x1384043883f0cfa))) (q (q (w 0xf242638835022a 0x193e4a786790cfe 0x2c2442680910f01 0x131c41a81150c9e) (w 0x19fc1da8087130a 0x253c33e86790b16 0x36408741158792 0x96425c84b1004a)) (q (w 0x2d2c102834904ba 0x34142d5833b168a 0x261434a869309c2 0x1f94419840d0342) (w 0x20fc4a78c1b0346 0x2c5468243b5810e 0x31e43b084bd0f3e 0x21c41f869318ea))))))) (q (q (q (q (q (q (w 0x19e460d81a10346 0xed44a7867f106e 0x454419840d0736 0x20dc2f883c90fca) (w 0x19f433c867f107a 0x68c6268087107e 0x306a08ac94f1836 0x21c41f894f0cc6)) (q (w 0x17441c58bc2876b 0x131e2b88bb48793 0x9ca327c5ad0cd5 0x2b6c30b81e5176e) (w 0x260c67184090d26 0x1e7c190831d063e 0x306c0c3854d0ee2 0x21c41f8c4d129e))) (q (q (w 0x253a139c1151072 0xc7e043883f19c6 0x9cc04e86390349 0xc840b3894f1836) (w 0x19e44a74273822a 0x6941028c32909b 0x253c60d8639168a 0x21342284905930a)) (q (w 0x4541398833120a 0x1ff2228c32102ce 0x251c466850f1402 0x114434487d10f9a) (w 0x1a5434989051086 0x21c41f894f1836 0x20e4626832102ce 0x9ce1398833022a)))) (q (q (q (w 0x1f9428784170ee5 0x9cc1318281034a 0x306c4c286950d26 0x59c043883f129e) (w 0x338c08a88390642 0x456043883f129e 0x9ce34a83b507d5 0x1cba190c67d129d)) (q (w 0x88c23a82030dde 0x1a540b981710a02 0x253a111c04d00e2 0x12f463b44519972) (w 0x6c4302834514f2 0x23c5d987bb05e2 0x77431c86790b16 0x1d3c0b3825903d2))) (q (q (w 0x20dc2948a5b0f8e 0x97404984510cfe 0x20f44a78985136e 0x21c41f81150642) (w 0x100c5d88c7482cf 0x33a468786130e72 0x1d6c3cf81670b56 0x14a452d87c70f9e)) (q (w 0x454043883f0d26 0x964190883d063e 0x26144db867f106e 0x23bc2b24167929e) (w 0x147c52d87d1128e 0x59c40a819b1072 0x974047867f106e 0x306c0c386950d26))))) (q (q (q (q (w 0x454043883f129e 0x59e4c28321107a 0x20d44b08cdb0bbd 0x140c4cf83950446) (w 0x61c4c186950a02 0x20dc33c883d1836 0x59a111c94f0cfe 0x59e4a78c1b0676)) (q (w 0x185c00a821f0dd9 0x1e7c13983e70bc2 0x50c09f89911392 0x296c4ad87c70f9e) (w 0x1c434a86930a52 0x454043883f1306 0x20cc1cd83b5063e 0x4fe190883d02ce))) (q (q (w 0x147c52d832717f9 0x4fc40a819b1072 0x1a54349867f106e 0x21c41f894f1836) (w 0xc8441e831f022a 0x316209fc1671066 0x5cc0b880e501ce 0x53c00386d481cb)) (q (w 0x1ff407d80e48287 0x20e40cd81a1102a 0x61c34a86930aca 0x20e20b3c94f1836) (w 0x9ce0cd821f96ee 0x9c40b38b99102a 0x1b6c3cf89470c2e 0x1a4c3e987cf0fa2)))) (q (q (q (w 0x454043883f1836 0x59e417894f063e 0x9ce4a782731835 0x9cc190c7a31029) (w 0x454043883f14b6 0x253c09f8211107a 0x2e641114273930a 0x20cc41c819b102a)) (q (w 0x198c20b8415081e 0x1b6c3ad89c90806 0x9cc3e987c702ce 0x454043883f1836) (w 0x253c09f8211063e 0x1b6c0b84167930a 0x250452d811d0fa6 0x20e440a87fd0a5e))) (q (q (w 0x1f940d18197033a 0x20fc60d818702ce 0x20f418f8115010e 0x26144a7813f0422) (w 0x15941e2804082cf 0x1f4436d894702ea 0x134c266811d0fa6 0x14bc4a080fb14b6)) (q (w 0x67441c88150ffa 0x1a5434981a3032e 0x21c41f8c1b030e 0x84441e831f022a) (w 0x20bc4c2894f027e 0x3372020c167018e 0x20d44a7840312c2 0x1cbc23c82c08447)))))) (q (w 0x184c138837d0d5a 0x5d403482230c2e 0x306c0c38693023a 0x1b6c043883f129e) (w 0xd3 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,220453289410566),(13,59485062437019035034756677438475403335),(14,125730867955240634914242567),(24,25390246351217788077613065),(25,1058466322915647630),(32,100065289429015),(50,1835103),(52,802299876769988172275784591955113668593885201084219789670701313585271856112525329),(56,516155),(57,386607293668238145668508312490921693446161),(67,1974335),(69,8265069165717538734161),(70,4685796227187843842207020829040662),(76,113261375783055),(77,117659959230615),(104,10805313552),(113,75264561576132710451806408),(114,47189459980612944594928172468646584326),(117,132506990543023),(120,13688060625574446301264),(132,35063091988392191936053318),(137,12618009843415447429145),(138,12214329405),(159,12215205951),(161,3320675156890721796102),(174,102265051635847),(176,119859250954395),(177,123709286916303),(179,100059786199063),(188,121508719665298),(198,96768164479022),(212,222104838832168),(214,1085481323207401670),(219,31131758528153741401669642),(224,13651113095330943262802),(228,933978),(231,1044962122311065769),(237,599232499111764944048062873734),(241,15680799886141133815856),(248,13355909257),(256,1121529363693281496),(266,837766849148313738),(271,15033917533),(272,18438258805648117498970122),(277,130870204740245898366631948),(289,7727877866085110128723784175968303),(313,25502859327),(325,132503232192657),(328,14020070494803673833564),(338,34456378341592113233592338),(339,842273747646120104),(345,102266796662930),(347,8929061901822569136274),(357,7674777888649368436870),(399,12214706239),(400,12550635613),(405,103915392925853),(408,1414162722278776874),(409,11585037195888474431514),(415,14020070494802264154141),(421,9150675058121249792105),(422,8523413693231168536710),(424,103375480398456633684475911),(427,13208413748962376736809),(428,6775131975356348764950071230414920),(431,1085481323139809415),(433,968390481809039495),(436,1040455772629557383),(438,8892272009660383592600),(445,13208332681419164295238),(447,127243279833567804797796360),(456,65591900464948588764602508),(459,16309338339),(462,127007620407462),(466,32039633624114613744893962),(474,100060994592831),(480,1630361895557636173),(484,8855486620551492485288),(526,614091105900292571479078961355),(528,1085496166949920910),(529,932341339932188810),(534,123709286916241),(542,8855446083207178027152),(544,27506272503542194532073478),(548,123709622419609),(551,916177787583101432530488442964),(557,13355924648408021327914),(582,1013423729370775712),(588,36574286205933822939684914),(590,132506990542897),(601,7933045819780329840787),(611,69521536640073127620591777),(626,12322934001327489499150),(645,133055739748507),(647,12987232991551754608734),(650,113811198722191),(658,8966135550450710519986),(670,121510733349021),(674,123160135155868),(675,106389641527148872540094481),(678,12987016787981905813536),(683,15052975561944064507982),(685,113809252540462),(692,41376927422658410936198717563786805270),(730,1612398074985767010),(739,1121523315976249510),(748,567652471836961079992657672206893076668498),(765,1409144),(768,8670987641972487217325),(773,131957301846188),(784,1121528814205796553),(786,1085495067505197165),(796,1253439),(807,13872528070710125273191),(813,1094498968359288949),(816,134706416476340),(817,88518270001231),(843,233105055793214),(850,213856219643910),(851,8486466158039661658246),(852,216055242899462),(853,218254266155014),(854,213308745809960),(855,222652312666118),(856,224851335921670),(857,224853617901608),(858,2332742054721694262400277683683342),(859,1657386792460615728),(860,31133455732201210788495382),(861,38689205319407381120532512),(862,3547451),(863,91277847263391892178780174),(864,216057524879400),(867,3514641),(868,3547409),(869,3318039),(871,3514649),(872,3547417),(875,3318043),(876,3514653),(877,3547421),(878,218256548134952),(879,819750800968704143),(880,237503102304318),(881,3187015),(882,9150670557827942441133),(883,3350823),(884,17531343052985563827470346),(886,17531121683048928624328710),(888,218258695880776),(889,299616552599090951114170499154),(891,3449191),(892,166584602312766),(893,12359597778953730048014),(894,3547439),(897,136355079839911),(898,222656742391880),(899,3383607),(901,2548015),(904,3547447),(905,3383611),(906,2580783),(910,279806790595928940866865324046),(911,1531994),(912,68010231737543660301041803),(913,436899197540089888),(914,3099395317538511470598),(915,284754017687187866719820660758),(916,1013428677374484683),(917,8080651300866537078923),(918,100949254004974105169363023),(919,224306009833544),(920,2842959),(921,121510599155912),(922,74962293200719307437859016),(923,4169401060405654708286),(924,972895730300936330),(926,74962293200719307437867208),(927,279806791001833873881164013585),(928,11584965139944509423645),(930,3481935),(931,3514703),(933,3187027),(934,132506722107537),(936,616568195199875894981376540872),(937,11179690730671198224406),(939,3514711),(941,3383643),(942,1085489020191482032),(945,3514715),(947,1085489020191482017),(948,36573880323514957748928556),(951,316949224343182218854402818080),(954,1035943925054292115),(955,70730204160228680669446282),(957,4206317070397085155368),(958,3023207),(959,72846082653021656684552390),(960,1040449725315760270),(961,94904919870141509616984090),(962,2170475350252355925755882562535503),(964,198467486580808),(965,198465338834984),(966,2292179712603247737977171568050193),(967,968390482010407111),(969,3481963),(971,38689795673765634493628464),(975,3481969),(976,109411771653769707727052827),(977,12550119453),(979,1040449725315334286),(980,14020102020550418202669),(981,3449203),(983,792729753094414482),(985,16174710961),(988,72543851184605551442641040),(993,8486488679886492393677),(994,1950092727203282966),(996,129665558871526436122525728),(997,8486475169637500305608),(1002,38689574245281106435366974),(1003,3383667),(1004,4722888959806356832316),(1005,230906032537662),(1006,70730683825120790760251596),(1007,316947410474810426097557692478),(1008,8634058125577939419334),(1015,132503702003872),(1019,1089950282781990928),(1023,9150548930945954291766),(1026,1008923974476701785),(1028,8117409665079062012051),(1059,9150422825756194070571),(1085,7933036814229268979851),(1110,1094495120471548102),(1111,14832836817),(1112,113813011112078),(1113,968358042658816138),(1114,3383655),(1115,126451958292585),(1116,132503769030816),(1117,2941231),(1118,9150621011627119288416),(1119,9150621011629736509529),(1120,9150666047626010296409),(1121,783720353071489158),(1122,8486470663288824971398),(1123,1116946038129950745),(1124,96768768655499),(1125,136349643186265),(1126,3449209),(1127,3088753),(1128,119311441690777),(1129,16242204859),(1130,1094501715057696903),(1131,13872496542763753201752),(1132,83022926962826),(1133,227057741840446),(1134,3088695),(1135,1715941834893459544),(1136,316946806196426614562297086022),(1137,4722911482202540408894),(1138,38689205319407381657403424),(1139,38689205319405182097276960),(1140,38690090808164963303604262),(1141,36574286196931022469922886),(1142,8855473062466563088465),(1144,131951059804241),(1145,3099395317540793450536),(1146,3481959),(1147,316947410622438425180156444710),(1148,1697913690944749606),(1149,207266532540478),(1150,1855553423341944936),(1151,1117024664621293736),(1152,9150666051479267770566),(1153,972895730972352647),(1155,977397681265098894),(1156,69521315270132641979064454),(1157,202868486029374),(1158,116562259992721),(1159,1819553216778895400),(1160,91277699689437103546294314),(1161,981870491076845706),(1162,13613976375965979590694),(1163,235304079048766),(1164,129204092354606),(1165,10805780576),(1166,579422437386256546727319519370),(1167,91277847263391892245962766),(1168,11142671185715952746510),(1169,936862535705477259),(1170,1085491218744606873),(1171,16645005524),(1172,1711434386102509621),(1173,132506722082992),(1174,13577348635934796931113),(1175,118211527385238),(1176,36574175489444981240283174),(1177,38690090848700109802897456),(1178,38690090848699559979974704),(1179,4464621031426389377072),(1180,8523413684433464967302),(1181,968391031765778567),(1182,1044962122311065775),(1183,11544101017),(1185,1085491219751624864),(1186,1670905838284144700),(1187,3514721),(1188,1085491219751575712),(1189,3449143),(1190,14630510679),(1191,12483739711),(1192,120407060603014),(1193,102814874558598),(1194,2892123),(1195,2842939),(1196,3416379),(1198,162183602864200),(1199,1013431426891784399),(1200,1040449725382910154),(1201,131957301846176),(1202,1409177),(1203,3481903),(1204,14362984543),(1205,2810167),(1206,3449175),(1207,1085496168627699916),(1208,38689094494803559316766734),(1209,792729753295634571),(1210,103365838479520),(1211,136345952133207),(1212,2892119),(1213,3416445),(1214,56826413423925238221193362),(1215,213310893555784),(1216,12081004697),(1217,12214329391),(1218,12215238719),(1219,12081045679),(1220,842269349062525062),(1221,986407080079573139),(1222,18136064257745605194104854),(1223,28714017573894174405869590),(1224,3383631),(1225,7464483855522990551763384514633776),(1226,3416411),(1227,2842967),(1228,34760011924706101771681818),(1229,1040449725382910094),(1230,16644833409),(1231,12550070355),(1232,38689611147776452572176413),(1233,12483674175),(1234,14631485535),(1235,123705796304977),(1236,1040432130981970062),(1237,8929260079443331440723),(1238,8892344067255361183910),(1239,13208413754460270542886),(1240,128650578813027),(1241,133056611278947),(1242,8634085096041432768608),(1243,932347939015483531),(1244,12282396844),(1245,9150670557827942449320),(1246,96218610188430),(1247,100617059377294),(1248,132505715417264),(1249,123159933321309),(1250,8892371093803075444872),(1251,1080987070167130256),(1252,3383659),(1253,36574249303445074409619530),(1254,1013431426757615773),(1255,9187573055923462799573),(1256,136351657074840),(1257,13392912720395093475376),(1258,1085496168627437740),(1259,1085496164869308585),(1260,96768634388637),(1261,74962293200719305290121384),(1262,8080646800016091431062),(1263,113809252556943),(1264,3121515),(1265,1040455773166624934),(1266,69823804979453883109982342),(1267,6862837375892594237487),(1268,13651113095329265180727),(1269,1878064824006098994),(1270,103916332482716),(1271,1855553423341846616),(1272,36574175489444982247063632),(1273,36574286196933221828517948),(1274,4722911482203480064092),(1275,12081045676),(1276,15975159617400802197542),(1278,1918659564040838266886),(1279,32340684347767820887670790),(1280,1693419988130209817),(1281,16643956851),(1282,3416435),(1283,11437499273745889943590),(1284,38690090862214756975788082),(1285,977399330801049742),(1286,1630414672786972770),(1287,1044962121573064870),(1288,3121521),(1289,936862532081139847),(1290,1666398390298755122),(1291,9150634525731381903510),(1292,1896067673616695318),(1293,264948790594866604011866636302),(1294,8633913992245169733770),(1295,93469629595694),(1296,16107020395),(1297,132505379938511),(1298,10469482555),(1299,94904920018759747295854618),(1300,13208332681418425950255),(1301,3121467),(1302,14020102020550485614621),(1303,1058466322848465038),(1304,4464630032027500372023),(1305,1589841045326987352),(1306,111225898279992692725637137),(1307,599232499111764944048062873743),(1308,13872496541113814605912),(1309,127008760782983),(1310,111225898279992692725645329),(1311,267427390867306544109615136794),(1312,103915594293390),(1313,8486322025257252274310),(1314,13355929156954310008879),(1315,3416427),(1316,2974007),(1317,1103514963975757970),(1318,1121528813870399654),(1319,38689094494810157191938090),(1320,34457559077345613054541842),(1321,27204004159657838006304786),(1322,1013430327178813600),(1323,1085491220020134095),(1324,113647919311264158533492824),(1325,1711429987989159996),(1326,8302003222551797006486),(1327,1013428127551529110),(1328,1013431426891849928),(1329,121510599164104),(1330,995413729243439254),(1331,1896072624640639014),(1332,9150670557827942711496),(1333,1013429227600117964),(1334,123709622509772),(1335,968389382498336903),(1336,8634058129426230091926),(1337,1085497267669557424),(1338,136904298930380),(1339,121510196510920),(1340,1121529363693240532),(1341,123709890977992),(1342,13872528070710125060121),(1343,3023159),(1344,31435871654545605177688086),(1345,9187577558973267247304),(1346,1914089222441615402),(1347,911162558709718156508953706535),(1348,1085491219147604166),(1349,8486326530506415587462),(1350,12148146336),(1351,693273021171880193123770572810),(1352,17833685210871661313736710),(1353,6383294111765882896523),(1354,132506252378321),(1355,267427390867306543559053910042),(1356,123709555318944),(1357,9150598488137598763160),(1358,123709823721632),(1359,8043744272225300602907),(1360,1544768760739938326),(1361,12081004711),(1362,118209782145162),(1363,12282372271),(1364,123709823754385),(1365,544998783139381310),(1366,38689094629935189986885658),(1368,436899197137535038),(1369,1121520016703504534),(1370,74962293209700666021634215),(1371,8855450584058294812829),(1372,130307833176236),(1374,1630365194696540234),(1375,109412682498185),(1376,1121528813870252208),(1377,8486511180284925698087),(1378,1085496168627806416),(1379,129206845071506),(1380,318542515306959186101561716760574478696582),(1381,515043509127709532471063355532),(1382,1040449725517127830),(1383,1558298803491651610),(1384,7674777888649368625296),(1385,114363102093451),(1386,1089992620489990290),(1387,1085497818096238760),(1388,16711581868),(1389,13577312604388730871887),(1390,1085494518957400233),(1391,871548476862227118711013711904),(1392,8301998692010376183942),(1393,228707009282110),(1394,38689205319405180889071645),(1395,190773858123838),(1396,209465555796030),(1397,4722888959806357078078),(1398,1855553423006335036),(1399,9187577559523492823249),(1400,38689094494810157191938074),(1401,38689094494809606832078874),(1402,1794162),(1403,4722789855323169898518),(1404,118761685926023),(1405,113813010128967),(1406,114363102478471),(1407,8302030247448095752349),(1408,119861331779735),(1409,1085491219147604103),(1410,118211594469465),(1411,8486466158589753508040),(1412,75264635363109005894017224),(1413,1121520017039089872),(1414,130307229155533),(1415,13208413754460270772294),(1416,12013895848),(1417,8560329705974331457736),(1418,13577853047339735679056),(1419,1121530463808970968),(1420,124524082223690521716064288),(1421,8671005660219488985293),(1422,75264118786712700272099528),(1423,1121528814004240556),(1424,69521536631065378811396296),(1425,132503232192680),(1426,123709354016928),(1427,3911169165215450349574),(1428,98416425255046),(1429,1040450275608510671),(1430,1121528814205984976),(1431,4206317070394803175430),(1432,123708816728209),(1433,127558852591655),(1434,127006881423399),(1435,9187564044875917402320),(1436,1094492920239800467),(1437,1040449725516931207),(1438,9187573055923462873301),(1440,10737918001),(1441,1090003059340124272),(1442,2039980),(1443,69521130771167260804972683),(1444,63145348290971401981518527232611934237),(1446,1117012564825276509),(1447,1666395090622799925),(1448,102816149733536),(1449,279806791038574222597547048977),(1450,4464621032526035189812),(1451,32947176566074573828030504),(1452,132503701921952),(1453,4169446102999400841278),(1454,13577312603838975057999),(1455,75264524642109967228846280),(1456,118761684885527),(1457,118211594018951),(1458,132506990542953),(1459,127008760471591),(1460,1666456664415027250),(1461,1085491219280551951),(1462,856719797112265680849350508615),(1463,8929206035155875692742),(1464,1085494518957662409),(1465,132503768924305),(1466,9187573052624927908041),(1468,9150666051479267508390),(1469,1022436975872401546),(1470,1040450275608019079),(1471,1085491220020101280),(1472,8892384605151780503753),(1473,132502963200081),(1474,1085491220020125856),(1475,1089990971021205705),(1476,8929264583050610270409),(1477,1085496168560591049),(1478,1925234),(1479,316946805790553202895824076832),(1480,8560329705972183711912),(1481,1121528814004502732),(1482,136903762043084),(1483,284755831186615783449415794710),(1485,9187568552323835470040),(1486,1121529364297220297),(1487,9187564045425740357849),(1488,1121529362619441353),(1489,38689906390261073732845630),(1490,1121520016703463627),(1491,132506721845329),(1492,118211594469399),(1493,12684951709),(1494,34156176267255934228168756),(1495,114363101438023),(1497,1044962122311327951),(1498,8486479672687237652682),(1500,932356186828841099),(1501,8929206035155875651785),(1502,8523364151436311453843),(1503,1711434386572542012),(1504,62480003920856322745138433435848073238),(1506,1094493471136735379),(1507,1085496168627699915),(1508,9187564043225576104141),(1509,8006855317922267128010),(1510,1058460275534569670),(1511,9187564044874642219212),(1512,1085485721589465289),(1513,73753441132044479970820278),(1514,132506722107561),(1515,9187491979584358441120),(1516,8634058129426297249993),(1517,130303940468896),(1518,121510196502728),(1519,12618469214426132832278),(1520,1085496167017054313),(1521,7261699395936474623288240319029346),(1522,544759813907237043329574289551),(1523,13355924648406880313355),(1524,1089990971155439762),(1525,1040450275608486035),(1526,1040449725315375251),(1527,9150666051479267909830),(1528,128104850071694),(1529,100067437764751),(1530,8302021236950171861131),(1531,1067467474789310662),(1532,103915929796765),(1533,12618090910408166268950),(1535,8966090515553747280019),(1536,73146875099735434166681735),(1537,1085491219146563655),(1538,12802319643320634392602),(1539,6530931122447393611910),(1540,70730204205267426326708425),(1541,15975159623998677270554),(1542,1950092727203184662),(1543,8892375600151817486536),(1544,1053963823470960778),(1545,34758831188952051053969430),(1546,1121520016837714127),(1547,1121523865262686420),(1548,12685107368),(1549,102816552321087),(1550,12081045649),(1551,4464639049123836264488),(1552,104575551798932480008347677),(1553,940873119947737700234896572456),(1554,16711655611),(1555,116009685147786),(1556,4464548965033506504729),(1557,14020102016151365050397),(1558,968387729405624455),(1559,34456378341592113233592347),(1560,936862535503962251),(1562,123709890822301),(1563,1013428677374443677),(1564,1058459725644292241),(1565,1049465171377447046),(1566,1085463729074946190),(1567,932356186829086859),(1568,1044962122311000233),(1569,1085496716772638891),(1570,14020102020550821240892),(1571,614086269680446730454357508248),(1572,1013430876330262673),(1573,95118494507153),(1575,1049465169229701254),(1576,1040428282691272873),(1577,1035947225669755014),(1578,11585037213481465929757),(1579,96218677100583),(1580,15717511525130361974661126),(1581,85768416796689),(1582,703177750965524787600633831443),(1583,13651113095330943262770),(1584,2039862),(1585,1116992770998689846),(1586,79170139185167),(1587,34156102421708652494954522),(1588,113259361722383),(1589,14630527069),(1590,106390194929471083826642973),(1591,13208386729564038815782),(1592,70729134154481968390389898),(1593,12802463769505168965646),(1597,11745444009),(1598,65289410570967669760229511),(1599,1080977166776803345),(1600,9150670557278186635437),(1601,9150287705671201398812),(1602,9150566928848098377817),(1603,1085495068646342832),(1604,36574175471427285135073297),(1605,7933045822529712865423),(1607,100949253964441708053258310),(1609,8301958174457740894356),(1610,9187519004480523329683),(1611,968389932053233811),(1612,16711516328),(1613,12282331304),(1614,1499308),(1615,1013429776415981724),(1616,1089999760805240938),(1618,8302016736649549185180),(1619,56826413423925238221193367),(1620,8486321992267675230262),(1621,1040455770549117063),(1622,6899879516919020281999),(1623,127558852501670),(1624,995390085313699978),(1625,96768768532615),(1626,121510666248348),(1629,72846340763301508094984358),(1630,1532010),(1631,130304208887976),(1632,123152886276113),(1633,1062978720112394410),(1634,7969961829223346929810),(1635,8265100726655300206736),(1636,1121528814071316649),(1637,128655344132265),(1638,111225898316026438285582384),(1639,945869184734249055),(1640,1085496168560730313),(1641,1121528814205984944),(1642,38689574240771459292577806),(1643,1085491220020134100),(1644,119853948723275),(1647,104576031423286146071388186),(1648,9039918025895102906524),(1649,12550283373),(1650,316946806159533126414877982790),(1651,4908912642396202648349303235002568),(1652,16108036313),(1653,13355929156955920621615),(1655,1794106),(1656,616563661100768458876376449231),(1657,936862535503962257),(1658,1013423729169260689),(1659,4746653366473757432139193024839814),(1660,9150422813659485626426),(1662,74962293182682366792278184),(1663,1080981022584717456),(1664,995415928669397190),(1665,1117015867252736089),(1667,1499256),(1668,100611824230425),(1669,968374535333167238),(1670,8597218685024632193230),(1671,128106460790951),(1672,123709823844433),(1673,896308694488260742),(1674,8302025744398761451680),(1675,1013428127618662560),(1676,113945981302062516168556573),(1677,1067481767030907018),(1678,8744810635517526139046),(1679,1990746),(1680,69521204589668203077222534),(1681,13208337187767973437478),(1682,132507057873079),(1683,96768768458791),(1684,316945295002213565533790887965),(1687,1878063174201868348),(1689,792729752087707787),(1690,16242204843)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2526713,get4 s2526713 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2526713 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5d409480a90d6d 0x1054058407380e6 0x5ac074811b0e5e 0x214419806900e6) (w 0x50c361839b0732 0x3ec35886a50d52 0x61c4c1807101fa 0x454043883f1836)) (q (w 0x20bc3f280c7059e 0x1f4c36d86d10d92 0xe542ef87cf0f3e 0x1f1c4e485e10096) (w 0xc7c0fa804104e6 0x253c09f8211107a 0x20e2020c167130a 0x306c34a81a10a1e))) (q (q (w 0x1a6043883f129e 0x1b5427e80410295 0x1ff407d80070286 0x251c2f0804b00d2) (w 0x9cc3e387d11392 0xc7c0388167018e 0x4fc108883d03ea 0x1e4178985129e)) (q (w 0x1063f286cf151e 0x1ab462c826f0455 0x2a4053861680e7 0x1b3c349812302ea) (w 0x9c403940a78db2 0x5ac0738121015e 0x306c0c38041014e 0x1e7c3e986c7000e)))) (q (q (q (w 0xe6435287e50f9e 0x27242f0839b010a 0x20fc08a8a5b0f8e 0x20f418f81f5010e) (w 0x26144a7813f0422 0x1064c186a90d86 0x9c439785bb0c29 0x1040b880e501d2)) (q (w 0x306c0c386930732 0x17843e7879f0db2 0x45452d87c71392 0xc7c0fa8087107e) (w 0x253c09f8211107a 0x10635887e5130a 0x9c41d183b50d6d 0x50c0b980e500d6))) (q (q (w 0x1c4358873b0082 0x1e7c36c8c1b030e 0x1f1c4e485e10f9e 0x21c41f811514b6) (w 0x84441e831f03ea 0x1f944c2894f027e 0x10462e871e8083 0x306c08a86d9030e)) (q (w 0x19c0b94041929e 0xdf454740678096 0x2ac0d486130e0a 0x1f3c3cf869304e2) (w 0x6e400e407380d6 0x1cbc1fc86b30692 0x198c20a809f1066 0x39c03986b70806))))) (q (q (q (q (w 0x5c45a9806b01d2 0x25ec367800702e6 0xbc1ca87cf0f3e 0x27242f080670082) (w 0x21c41f8a5b0f8e 0x84441e831f03ea 0x45436c8985027e 0x1f944a78c1b030e)) (q (w 0x5ac053401d905e 0x306c0c38087107e 0x1e0441a406b929e 0xddc03e84a51076) (w 0x184c058837d0b5e 0xe644198705082a 0x6a4369814f0736 0x1a4c138826f0dba))) (q (q (w 0x306c0c380710d2a 0x1b1c043883f129e 0x20ca039c3950eae 0x100c331807d07fa) (w 0x39c03986b7015e 0x74035817501d2 0x19c0208003005e 0x1c60d81870fca)) (q (w 0x1f3c3cf86d90d8e 0x1f1c4e485e1072a 0x21c41f811514b6 0x84441e831f03ea) (w 0xe4c2894f027e 0x15342018cf31065 0x1a4c0d188390aca 0x306c0c389850d2a)))) (q (q (q (w 0x1e043883f129e 0x66c41c84170ac9 0x1c3f28003102a 0x1f1c4e485e1072a) (w 0x61c34a869314b6 0x454043883f1836 0x84441e81f5063e 0xe4c2894f027e)) (q (w 0x20e42a384d50bf5 0x1a540cb819b0fca 0x21c41f8c1b030e 0x253c4c2813f040a) (w 0x253c3d18002800f 0x296a001c007102a 0x205400187d10f46 0x454043883f000e))) (q (q (w 0x253c09f8211107a 0x66c1904003930a 0x1db44bd8a5b1836 0x4fc108883d0006) (w 0x20fc08a8985129e 0x25ec52d821f010e 0x21c41f80030eda 0x4fc108883d022a)) (q (w 0x34ba001c985129e 0x20e440a876d0a5e 0x1ff40d0819300d2 0x4fc108883d0006) (w 0x306c043883f022a 0x20c2001c94f130a 0x284435b40078cfa 0x106671883e803b)))))) (q (q (q (q (q (w 0xcf2033c6791081 0x5441874069832e 0x2334335406b864e 0x16b42ef879100e7) (w 0x20f42f886931366 0x27e33c8830810b 0x264a053c6931411 0x20e40cd833d04c6)) (q (w 0xa44294851f102a 0x1edc3de897b0f3e 0x1ee2054c087107e 0x142c23485750346) (w 0xb7c18784b501ba 0x20ec5d98b7905b6 0x16ac2d688351072 0x19ac25e84c909aa))) (q (q (w 0x280c41b80a90cda 0x19f433f883d0b16 0x1ff434986791082 0x210c043883f0c72) (w 0xb940d8832505da 0x20ca055c0711062 0x1f941b2826d0f1a 0x16ac0d185a1106a)) (q (w 0x19ac41c883b0992 0x2a446380850cda 0x20dc0c3864b0be2 0x19fc69a833d1082) (w 0x1c441886930cf2 0x21c41f86390ffa 0x21641e81f51086 0x20dc054c5291029)))) (q (q (q (w 0x834042882c815f 0xbb40558205045a 0x20c417281b1064a 0xe0c531408580e2) (w 0x20e2055c4b50976 0xba404240b18ae6 0x138441a40858006 0x3a6301862681cb)) (q (w 0x1e1207dc26d0fc9 0x17bc5344115888e 0x16403083fc8237 0x1a645748bbe8243) (w 0x4a613e8c508247 0xd3c419413f905a 0x52e33a883c8287 0x90c345414f9082))) (q (q (w 0x17c434d864b0b5a 0x5ae14f82d482cf 0xfe20b9c9450c6d 0x212a0bac4b10a0e) (w 0x9320dcc871037e 0x15fc08a420d9176 0x87e2df8b90822b 0x2212111c57f110d)) (q (w 0x2122115c86f0736 0xb4a121c071066a 0x15fc0df8ceb1492 0x1e22138c29f066a) (w 0x7942de83c308e6 0x178c31d863706ee 0x9c412485950b32 0x23d44b3857f03fa))))) (q (q (q (q (w 0x1c24502870d0f26 0xcd40df829f05a6 0x9ce0fa825884e3 0x29dc57c42c18366) (w 0xc7e0df8a80859f 0x1ea190c0f90969 0xe8e0c2817f00a2 0x9721dac071140d)) (q (w 0x2401283c38436 0xf9e0a28814878b 0x158220ac5531065 0xed2228c4d50d42) (w 0x7f40df82490e16 0x21444308891111e 0x1b82121c243112a 0x10a4314447393f2))) (q (q (w 0xe041c488ac88eb 0x1c434d86968a17 0x18160388af08b77 0xb6231cc20513ed) (w 0x111c4f4429d853a 0x21540df88988d53 0x33aa358c24d123e 0xa0419e46c38be2)) (q (w 0x35e06b84b48d8f 0xfb2364c2870679 0x10343cb46d1869e 0x301428146d38d36) (w 0x1b660d98b788dab 0x1c1236ec8fb0cd5 0x8c410d46ef8a56 0x1c2e29687688463)))) (q (q (q (w 0x14ae296852b0e5d 0x1bba38fc4d115bd 0x19543bd46ef8a5a 0x4c0e3473b8c96) (w 0x7120e3c2490496 0x2fc45bc4017802e 0x13437441c58b46 0x13ec2388a528493)) (q (w 0x11c63c985de8497 0x97227dc51f0ac9 0xec461346e98122 0x2241d883fc8e9f) (w 0x171e0e585c68ee7 0x1e16669823313a9 0x1e262f884710b75 0x1b823c6c4350c4d))) (q (q (w 0x278434547a39816 0x25a41d789a48f77 0x1f3e2138578875f 0x176e34785db0a05) (w 0x26023e8cb3d1529 0x1094560484d865a 0x1a6c20b84fa90df 0x22ee216857889f7)) (q (w 0x5ea463c4190891 0x9462748ef846e 0x25060d98258920b 0x321a4a2c5211841) (w 0x13ac2ba495b8b92 0x340c471498396fe 0x12240c2498580ca 0x1e0e03887828913))))))) (q (q (q (q (q (q (w 0x15d42bb84ed0859 0x1ab618b86ac9327 0x10f6458843d07f9 0x278603885210d75) (w 0xd1a4f4c5f50ed1 0x189c4e089f987ae 0x11d6149847493f7 0x29d2503c1b505a5)) (q (w 0x7f45274a098a6e 0x29d44a44a1180e2 0x58c53a85789493 0x29d2527c53f0a82) (w 0x294e2bb85790a82 0x27ea531c1a31891 0x12f42b94a77890a 0xcf41798b229503))) (q (q (w 0x180c5c94aaf85de 0xbfa55dc6270c52 0x15fc3c44adf83fa 0x2cfe2bf863a95e3) (w 0x2d2e464821b04b1 0x20a0e7c1f3039d 0x15e2041c6ab0d8a 0x1aae2bb8b2513f6)) (q (w 0x2912362c07111b5 0x29d42ba49fb8736 0x264e0cf8992948b 0x7f448f87150605) (w 0x2d4e36481b08e2b 0x20b25bbc64b1051 0x14c0c14b938f5e 0x1a3628f868c9733)))) (q (q (q (w 0x334a5d8c34f1451 0x98211ac23d046a 0x10243fa4bb78126 0x224a3f4cc7f0fd2) (w 0x102c4364bc38d36 0x2fc62b185670a3e 0x9724dec1e91379 0x2ff6102827984f2)) (q (w 0x1862602c0fd0ff9 0x6fc4b8490b9216 0x2e9e2d58ba692e3 0x10e2605c51f0fd9) (w 0x8342cb4c1b87a2 0x1bec368420d837e 0x51440d46fb837e 0xefc2814c3390da))) (q (q (w 0x147457186bb132a 0x24005815e9893 0x240058164989b 0x14ec079817c98b3) (w 0x211e42388a48a77 0x181262ecb550c31 0xe6c4124605853e 0x169c41d4c759036)) (q (w 0x31e60df883a98ef 0x1f5263fc1bf1a45 0x18ea24acc8f092a 0x2962646c29f088e) (w 0x8f44ea4a598806 0x5243574c918c46 0x110c3924ca3828e 0x1c9611e86228887))))) (q (q (q (q (w 0x32de41986d11075 0x20d265cc1bf18dd 0x280c31b4cb7996e 0x1a7441c4cdb853e) (w 0x210c501866a99bb 0x219c327886a99c7 0x3ec41f4ced90c6 0x33ce37e824d01f7)) (q (w 0x223267dc19d0679 0x21ac452882b18aa 0x348e490883c9a0b 0x34ae43381fd1141) (w 0x20fa62dcc5b0fc9 0x219a696c8310e3a 0x102441f49e793ce 0x2136177884c9a5f))) (q (q (w 0x1b22698cb590361 0x34de0d886c9864a 0xcf4143828d1935 0x1ff40c588149a73) (w 0x200c26a88769a77 0x1fe426a87e29007 0x158c2b288030816 0x34f6297882a9007)) (q (w 0x189a69fc51f1005 0x63c3fe4d4186da 0x1fb26a2c7e51a87 0x209a3f6c86d00fe) (w 0x1a20c5c80f0316 0x1a641281b1065a 0x6c26a3caab1081 0x20f26a4c2e51896)))) (q (q (q (w 0x65c5b94d4b9442 0x121e24384b49a9b 0x3a6a7c40911cd 0xd94595810b0e56) (w 0x2fc2395cb3b159a 0x200c69f8c0b190a 0xcb419d88ee97e3 0xb7c25785a891df)) (q (w 0x25841e78626990b 0x2fbc25c4d3f8fba 0x354e1e885429aa3 0x2402625c1971895) (w 0x2b341b28a710c82 0xe5428b4a718cea 0x355e0ab85169aab 0x35426accaab114d))) (q (q (w 0xecc5dc4d5186ca 0x2e243a789609773 0x2fbc48088ff1656 0x1d3e5bc83651766) (w 0x22944238af11151 0x211e43588ab113e 0x22a2578c7231119 0xd9425c4d599ab2)) (q (w 0x27be46d89ee9ab7 0x32243f34d5d8b5a 0x3226435886310ce 0x347a6afc365120d) (w 0x210c6a380850e46 0x6c26a3c08505da 0xb941748d619896 0x351c69d8d430fca)))))) (q (q (q (q (q (w 0x117442041198232 0x46668481189a87 0xa3c684c5c313a9 0x11743954d478356) (w 0x11cc2be86d88e57 0x185a36cc1fd0f12 0x16b451a478998ba 0x242e2d6890a946b)) (q (w 0x1fcc3fa85f11999 0x22845a18c5e98bb 0x17c46504d63914e 0x31163258c449943) (w 0x359644d889d1132 0x46608c82eb0ff9 0x1ada6b3c5f115d5 0x131440e4d6991da))) (q (q (w 0x32244004d6b8ff6 0xa24392833c9913 0x2fc1c6803c8e4b 0x296469e403d8176) (w 0x236c47288e70f6a 0x2fe19688b88177 0x22e63fc807f10ed 0xc0a180c0710601)) (q (w 0x1c4182430380e2 0xbfe03882fe860b 0x247a3a0c0710e81 0x1554368491f80e2) (w 0x29662a98c8e8da3 0x1c7a4a2c54b1289 0x1a74516454f8a9e 0x28b634f8ccc8e3f)))) (q (q (q (w 0x1c5227dc54b09f5 0x1a7c51a454b80e2 0x1ee623e87b88e2b 0x1b5238ec0710e39) (w 0xd0c4ad46d580e2 0x25c619a897092b7 0x1ac251ac07115e5 0xcd418f46b180e2)) (q (w 0x1e8e03887a2863f 0x59a579c0711691 0x21469641678afe 0x323e0428cf29693) (w 0x1e2224ac5550929 0xcc5f145558d32 0x5ae038816a8067 0x281a2a7c6a10a9d))) (q (q (w 0x1a743464789866a 0x154e2a98cde8d1b 0x2e82503c07115bd 0x15445cb4adf8712) (w 0x1e5e34d87968aa3 0x331a37dc3350df5 0x358c44d4b978686 0xba450b4ba19152)) (q (w 0x331e2f8889097c7 0x17664ca8a050bb1 0x238a666c1191071 0x210c42080851406) (w 0x33ce26487fc99bf 0x337e4218cdf106a 0x337a696caf3106d 0x20ea6b1cccd0342))))) (q (q (q (q (w 0x315441b41438286 0x20f433c86771062 0x21437086bd0cea 0x33340cd8d63102a) (w 0x177c12385949ac7 0x146468842478afe 0x358e1768d629a23 0x7f4695826d0fe5)) (q (w 0x272412388da9adb 0x17c45168799116a 0x4ec14a830e848f 0x35c659284f49adf) (w 0x14a440c4d738af2 0x1e7c2aa4d7590be 0x27046b84d778b76 0x35e623e85169ae3))) (q (q (w 0xabc0354d7b8aea 0x14fc244857480d7 0x21040548122855f 0xbac66f4489906e) (w 0x35f619689b899bf 0x15e2195cc4b0655 0xa2464d4d7f8892 0x13b45bf4d81867a)) (q (w 0x35c42bc44ed8aea 0x337a6b8c4350526 0x1b6445e4d8385da 0x1c433a89ef1122) (w 0x225c4498d0310c2 0xefc4ae4d8584c6 0x7f435b85e1038e 0x1c120e3c0710be2)))) (q (q (q (w 0x1cec0d48abd0732 0x25ec52d8689063a 0x1e6c6ba88191392 0x1adc23682af0f32) (w 0x217c2f8840302c6 0x15e46048d72863b 0x1cfc42d831d0733 0x21944358a9b10be)) (q (w 0x16e42db867700e2 0x21942f889371266 0x217467c886710d6 0xc7633a80710fce) (w 0x16e42db840f11e5 0x19bc3cb86550ca6 0x33e43f3886514fa 0x2174400886b10ce))) (q (q (w 0x71a236c8db0f6a 0x16e42d685b70ca6 0x236c3cc89ef11c6 0x1a5c4b38ae3148e) (w 0x15e420187968e77 0x1b0a39fc73b097a 0x1cfc44f85f1150e 0x236c3cc81fd08e6)) (q (w 0x3572239cae3148e 0x203444c873f8992 0x28b2239c473114a 0x220c43e887f0be2) (w 0x11ce46d879908e6 0x1b0c49689290ef5 0x2f7c2d3477b8be2 0x25b426489ef0b56)))))))) (q (q (q (q (q (q (q (w 0x103c38247e78fb6 0x16e42db81a90aaa 0x29f44f786550ca6 0x21fc3f9880d0992) (w 0xb3423986d9114a 0x20fc46d87b50f32 0xc7433a840f88da 0x326c10e8287046e)) (q (w 0xbac33c8d8504c6 0x360c1748d63067a 0x2a6c1cc431d8232 0x11b6206871c8733) (w 0xc722aac77b1121 0xc766b182e91b02 0x1b664338a111141 0x308a38ec3370639))) (q (q (w 0xdce1b98a9d0a32 0x20c4400c3251939 0x201439d4883863a 0xb3420788971122) (w 0x201449b440f80e2 0x11cc44788971122 0x155444b447380e2 0x100c1b98aca8aab)) (q (w 0x194c4f78d770b72 0x203453e84c90caa 0x1ed43cc877b10fe 0x2b8c52388db0f8e) (w 0x11cc2c6855500e2 0x291c46d87c70f32 0x103c421807115c6 0x8743168119059a)))) (q (q (q (w 0x220c1748c9b0476 0x1c741758d831002 0x20fc6b1831d0622 0x1fcc39f877a86e7) (w 0x1f1c3cc87eb0fc6 0x1c45718a4711b6 0xc0c4948c2e881f 0x11ce2f88a1103fa)) (q (w 0x1c142aac5331855 0x27bc0d485b716aa 0x29f426486550ca6 0x11cc43f8069101a) (w 0x236c3e387b5081e 0x210c0388ae312b2 0xb34136826b04ce 0xba454683110c5a))) (q (q (w 0x360c18e8d6305d6 0x27bc0f282a480d3 0x87426486550196 0x6c44078a7d0606) (w 0x22a44408d2b0db2 0x1ed44ac837300d2 0x220c03888db15c6 0x2a34188862d059a)) (q (w 0x1c7440082eb05d2 0x1a66c1831d1ac6 0x27ba1b9c14518cd 0x2b2a207c805117a) (w 0x1a21c8c5790722 0x1c12034cd830cea 0x360a239c1a90a66 0x33f464d46d9813e))))) (q (q (q (q (w 0xc7419b806905d2 0x2fc62a8820866f 0x1c7644881b1110a 0x1fb454f84951865) (w 0x259c0fe891f0f46 0x125603886970e8a 0x1cfe43f84c91019 0xa9426482690fc5)) (q (w 0xaf43d180cb153e 0x1cfc50881fd092a 0x19ac25e85750a32 0x1c9468285ab13de) (w 0x10940d8821d017e 0x33446b88d730806 0x256419b86770e3a 0xb3446d8ae30f6a))) (q (q (w 0x19e4188862d0232 0x1a433a8d6305d2 0xb9436c80711b06 0x221a034c31d05d6) (w 0x235a152c823028a 0x20c215eca2d119e 0x15fc379431d80e2 0x12560e98b78866f)) (q (w 0xd2e4f78aab0695 0x1b6643e84c91015 0x3592379c64b1081 0x1254416471d8636) (w 0x2a2438186288fd7 0x15c04b83bb06da 0xb6c33f8603061e 0x97433e8ab503a2)))) (q (q (q (w 0xb940d8820504b2 0x68c0d0819b05d2 0x143466b47ed8506 0x1c0c1a189c11512) (w 0xdb61b686290e7a 0x33e4264831b0ff5 0x207418d885c8e07 0x30ec31447038e06)) (q (w 0xcf419289b88fe7 0x316c41c47fb951a 0x2a346be833c9003 0xd2c6ac4805954e) (w 0x203654681b08697 0x2076174882d0506 0x206242eca210d15 0x16b40cb866f1a32))) (q (q (w 0x219c43088631912 0x208a43ec86b030e 0x239c57288ed032e 0x61c2d6840f10ff) (w 0x2392441cd0313de 0x1954329821d0e16 0x220c44d81b11126 0x340c0c389ef11c6)) (q (w 0x34f40cb87f88e17 0x225c45488e50a8e 0x1c446d876b0e16 0x1c2e0c38d0310fa) (w 0x21f65ad8d1114b5 0x16b439f84bd0e06 0x20fc421873f9aba 0xc7446d87c71076)))))) (q (q (q (q (q (w 0xbac174870b0336 0x337c33c867505ca 0x21845728818863b 0x61c43f888e8e17) (w 0x210c3f387fc9033 0xb8c07c8085106a 0xbac17484950c86 0x1a4416831d03a6)) (q (w 0x269c309431d99be 0x25ec3cf831114b6 0x98c3db87bd067a 0x16b42f889370cde) (w 0x2394377890e8fcf 0x103c32a85b90b6e 0xb9417489850cde 0x21fe68188db0f6a))) (q (q (w 0x225c39186771119 0x340c0428cdf10fe 0x103c44b487f907e 0x220e4ec81b0881f) (w 0xcae69c82e90655 0x20b420788051a75 0x21fc042831d00d2 0xba4625880c881f)) (q (w 0x63c0c587f50502 0x21fc207880f1126 0x62e18e8069105a 0x6c4615821d08e5) (w 0x194c4318823183e 0x35742dc85b70caa 0xb94174866f0cda 0x19e446d87c70f6a)))) (q (q (q (w 0x2d32207c08519be 0x20ac2f88c2b0cee 0x1b62239c86b114a 0x19d4239840f0e7e) (w 0x19e404288db0f8e 0x20b4402818b19be 0x15520c5c31d00d2 0x194c10e87690bea)) (q (w 0x29f40d8866f0caa 0x1ed441382e505d2 0x226c04288db0f8e 0x19e433a88a110ce) (w 0x22a440784c919be 0x25d20c5c18b1102 0x20140c5440f865a 0x62e18e8069105a))) (q (q (w 0x74c19e88c918e1 0xbac0c54473954e 0x20b433a831d08e6 0x62e66f80690cf2) (w 0x1c2c05d8c2b1041 0x236c3e38d031386 0x100c2128cb68177 0x1d144f785ab0c52)) (q (w 0x2bc347431d8d2e 0x2ec421831d0e06 0x61c04388db0f8e 0x9745ed807d0506) (w 0x6c44dd85ef0466 0x2be14182e505d2 0x276c05dc1eb1695 0x239c41c431d93aa))))) (q (q (q (q (w 0x27bc2d586290806 0x225a2aacd03030e 0x21c681855515e2 0x2bc05f81870336) (w 0x20b433b8283063a 0x62c33a80690cf2 0x235417140af99be 0xa0c0e9825f1966)) (q (w 0x194e3e487be8aab 0x340c329866f1085 0x2e42aa8097135a 0x100c117833d030e) (w 0x188c313821b0b56 0x347412c88c904be 0x19e4416828303a6 0x62c33a8069015e))) (q (q (w 0x20f2034c2eb19be 0x20ec2d68841048e 0x98c4168843107e 0x14e45c38346815f) (w 0x2a642bc85750a7e 0x224c62288908317 0x68c07d4247912a 0x19ac04288fa8ca7)) (q (w 0x2254449864b117a 0x1854650866a8cdf 0x236c3da8799116e 0x1fc43fb864e8db3) (w 0x1ed441f86d904da 0x19bc0d1808511b6 0x2bc3fd88430232 0x22f436e40af905a)))) (q (q (q (w 0x225444988970c96 0x19e433e80ae8cdf 0x1adc3be8598815f 0xff420084030692) (w 0x108e4db84228dbb 0x12d418780dd0f5d 0x261c12c82df05b6 0xc941a584bd00d2)) (q (w 0xb9417481b1040a 0x19e442180af010a 0x1c0e45f8818815f 0x1c2e431871d1045) (w 0x261c4d186d9107d 0x1b6613182e5015e 0x2bc36c8aa7108d 0x17841df87048db3))) (q (q (w 0x184c26b81fd0352 0x20444518869125a 0x11e432586551942 0x62a1dfc5ad0cd6) (w 0x27a4675418b8336 0x19ac2bf84cf0536 0x22844078ba110ce 0x1c2c1df88a71686)) (q (w 0x12f40d8821d0316 0x1ed43e38a47140a 0x2b8c1a5866f0f32 0x20b408c89a311b6) (w 0xbac17280af00d2 0x78412443bf85d2 0x16542ee85df145a 0xaec45a89c90f3e))))))) (q (q (q (q (q (q (w 0x33b405387b50f7a 0x17c42bf89f3043a 0x218c0d8864b0b5a 0x1c4434886710ca) (w 0x21f418d8b76814f 0x100c33785790336 0x228c434861309aa 0x1e643258ca11022)) (q (w 0x19ac1a584bd0f8e 0xbac2d688db0f6a 0xba41df8241014e 0x1c2a124c0af05ca) (w 0x236c3e388bf0316 0x14cc5754479897a 0x62c3b488270bea 0x230433584cf0536))) (q (q (w 0x22844078ba110ce 0x11e412488a71686 0x281425e81b1043a 0x236c571834b0f6a) (w 0x1a41df8241014e 0xba417582e5015e 0x11ec32888f2814f 0xc6c615868b0782)) (q (w 0x1d2c328844e8317 0xf04377897f0352 0x13ec20b84cd0d76 0x61c0cd88970a8e) (w 0xcb4625833d0ff2 0x16c42d7818b1056 0x1dac10e857f0be2 0x16ec3c986c50f8e)))) (q (q (q (w 0x9260388ae3140a 0x7d412489410b29 0x15fc47a87930bbe 0x211c0d885bb0be2) (w 0x227c409886b114a 0x1b6405388ab1152 0x124417282eb05d2 0x302a053c0af00d2)) (q (w 0x19dc4434249882e 0x331a1dfcc2b0a52 0x186425e84030af2 0x1e642d68d5d145a) (w 0x69c0e3444f91b6 0x1cec3bd84d7099e 0x113c43188991016 0x1bf43cc87c7148e))) (q (q (w 0x46437088db15c6 0xb344c3882d1346 0xb94053862d015e 0x69e19d826305d6) (w 0x20820e3c0af1061 0x105c3f142cd9906 0x113e0cb883909aa 0x113c4e18c2b0599)) (q (w 0x21f40cd8a24859b 0x1c45ad85f1059a 0x2fe44e142cd897a 0xcf42bc831114b6) (w 0x12f42018677059a 0x236c6ae8b5b0f8e 0xb9405381c700e2 0x16b40d382e905d6))))) (q (q (q (q (w 0x66c38142cd907a 0x1f1c1df88231106 0x226403885f111b6 0x29c05782cd10c6) (w 0x69c17482eb05ca 0x19aa053c843107e 0x236c3da86f3116e 0x48a057c1c700e2)) (q (w 0x2bc41f41a78a32 0x71e0cd8838815f 0x210c0538675015d 0x35440f5874e814f) (w 0x20ca057cbb313c6 0x20f407d87e50da6 0x33341dfc1a3059b 0x19f42c580af010a))) (q (q (w 0x20fc4168069014e 0x11e61748494889f 0x29c33e858b089e 0xc6c5748246889f) (w 0x2bc1df882110c2 0x2052123c1190b16 0x1f1c4ca88411a5a 0x1b8446d8ae30d7a)) (q (w 0x91c33d83bf9062 0x20b405380691346 0x9b42364247889e 0x19ec04283be88db) (w 0xba412384950b16 0x91e41f80a7089e 0x1f94419840d1691 0xefe634883d01f6)))) (q (q (q (w 0x205441b852906e5 0x19dc1b9c831107a 0x91c33a8679105a 0x2a94171444f907e) (w 0xcec24a88c90c86 0x91c22781d305d2 0x20fa123c0a700d2 0x20b404282cd859a)) (q (w 0x19f42c580af089f 0x91c69b8069014e 0xb32267c2e905ca 0x1f62166c58b015e) (w 0x20542f88a030636 0x20fc418883d1082 0x12222fac4cf1346 0x194641888150636))) (q (q (w 0x268c2fa86558cf6 0xdcc41f44cf899e 0x17d641686750cee 0x1cac2d382df14e1) (w 0x19e42fa466f86ca 0x8bc4f644cf899e 0x2a9c19e82590612 0x29c12384cf03a6)) (q (w 0x358433e844e848f 0x162c05782e505d2 0x29c034867d0cf2 0x71c123444f848e) (w 0x21416644cf8232 0xb36053882d00d2 0xabc54c8b89068d 0xcf45558237097a)))))) (q (q (q (q (q (w 0x2eac41c88410362 0x19ec17280850232 0x91c26782e9059a 0xba46a48069014e) (w 0x20fa157c4cf048e 0xd043ee42cd877e 0x1cac33785d511fe 0x20b417482cd0cea)) (q (w 0xcac03480a70cea 0x91c22784cf055e 0x17a45538258848f 0x74c17484950b16) (w 0x2a92157c247014e 0xb8c239833b1192 0xabc2c286430cf2 0x91c0e982e9092a))) (q (q (w 0x29e42180a700d2 0xc3c15d815b0911 0x23dc01f820b036e 0x2be40858349001e) (w 0x12f410e84b50962 0xba419c88e30362 0xa54067843f05ca 0x280c4d986370c6a)) (q (w 0x281441d883d1082 0x21c33e882d15c6 0x333201fc0a700d2 0x29c3f7803f0336) (w 0x4ec21f8d54807f 0xccc5d185e3019f 0x1b8435e857f03fa 0x69c0388ae3148e)))) (q (q (q (w 0x205441e86510636 0x20b432588311076 0x33340cd80871082 0x20e40cd80870caa) (w 0x82e01f8119014e 0x210418d81a71709 0x21c0d3c831102a 0x82c01f8ccd014e)) (q (w 0x2fc64e403f80d2 0x210c105803f014e 0x2dac4cd8c68807f 0x14a4436420b80fa) (w 0x17bc1f68aeb1036 0x18a431183490806 0x19ac2d58bb30b42 0x1d1c420864b0676))) (q (q (w 0x91e46d89170f6a 0x91a157c3651511 0x19fc41c81a30416 0x21c08c867d0b16) (w 0x91e03480a7007e 0xd944f1842515a1 0x4640e382468657 0x135c1bf4247905a)) (q (w 0x100c2d58349005e 0x188c2d486af0e0a 0x17bc0d981a90c4e 0xa6c0a085310a66) (w 0x98c13282690196 0xccc091868b049e 0xc6c0fe891f1422 0x20543fe883d0fca))))) (q (q (q (q (w 0x236c3e387db1062 0x192c37086bd0dfa 0x32e2298c86805f 0x68c10581a1005d) (w 0x19542c58841010e 0x14a419f402f810e 0x1a40178ccc8417 0x91c41680a7007e)) (q (w 0xbe4218119038e 0x20e404387ef034d 0x4640538069005e 0x69e05f8c9a807f) (w 0x29c01782e9007e 0x14dc6688346805f 0x210a01fc67b0a6a 0xf9c3d1402f805e))) (q (q (w 0x20f441b831b03fa 0x19d433b8831102a 0xbe0178679105a 0xba08cc119038e) (w 0x29c08c82e9034e 0xe6c1578832805f 0xf9c29486d5072a 0x20f441b81fd0636)) (q (w 0x1aea08cc831102a 0x21045018aeb1706 0x19fc14189c31072 0x61c053802f010e) (w 0x25c0aa830e810f 0x1ac0e882db0846 0x32fc0cb825904ba 0x1fb417289bb010e)))) (q (q (q (w 0xbc141833905d2 0x2d6440e406b814e 0xbc12080a700d6 0x2f8c05c862880d7) (w 0xbac16f825d034a 0x26ec18e8d1d0466 0x326a043c28305d2 0x26ec04381a78bfe)) (q (w 0xbc035828305d2 0x2312043c0a700d2 0xb7c1b68be30196 0xc7468e860303a2) (w 0xa0c17489bb0d02 0x320464d40cb8342 0xa0c17480870196 0x1ac03480a7005e))) (q (q (w 0x10e42298c8a810f 0x2f8c314892f068e 0x180c68e825d05be 0x1a0418e86e50466) (w 0x66c0cb81a70506 0x1ac17489bb010e 0x29c017828300d2 0x1ac5ed881c80d7)) (q (w 0xa0c12082e91376 0x191a035c0a7005e 0x24bc1a38455090e 0xb7c16d8a170c52) (w 0xba437286031a3a 0x19d433c8587063a 0xbc141806900d6 0x28ec04b406b814e))))))))) (q (q (q (q (q (q (q (q (w 0x2ef2043cd3513c6 0x1554007809708c2 0x189c19e80b9010e 0xb940d88cbf045e) (w 0x96412f88c905d2 0xbc141806b03a6 0x1f92017c069014e 0x1a63fe88150312)) (q (w 0x20da035ccf31085 0x28f462e408787ce 0x35a444c40a78b5a 0x42c4c541a7814e) (w 0x91e20486d0838f 0x330c1fe82390c15 0x84c1d9809104ba 0xb8c06f82b68427))) (q (q (w 0x9a632282e284cb 0x3482157c4bd0641 0xb6e234834308fa 0x2312172c447167d) (w 0x1f5441e42db85b6 0xf3c53442eb9066 0xc863f083f90682 0xfe219fc0850e45)) (q (w 0xfcc1db436d9446 0x20f42a9883286ff 0xfce2258442877f 0x2872211c4290ee5) (w 0x19fc33d82b70046 0x74400580090cee 0x112e1d38a748887 0x1a4436185f113a5)))) (q (q (q (w 0x105620a8836889f 0x25640db82a30609 0xe7c37a83170626 0x15fc50d891f0a96) (w 0x1cd20dbc6b503fa 0x194581842506be 0x205418d81668547 0x2104418867b107a)) (q (w 0x298c07d844e82cf 0x16b42bf81670a72 0x20c441f883b1082 0x19ec41e82ed1086) (w 0xbb4151896900ca 0x19dc4b4867b105a 0x19ec33b858b06d2 0x19dc15b416792d2))) (q (q (w 0x2c0b380250046 0x125c08441678886 0x19fc0b341098926 0xe9c51b83fa82cf) (w 0xc5e53680648547 0x2c18b84190545 0xd9c25c80650cee 0x2872151c167021a)) (q (w 0x2415181d10126 0x12e4229836283a3 0xa8e0328a6d15f2 0x20b40328aa90599) (w 0x74415185371802 0x59c086800b00ca 0x3ec49a41d18cee 0x1a4441f883d105a))))) (q (q (q (q (w 0x20f45018c5e86bf 0xd8e3da87d71082 0xda612f863904c1 0x24aa0e8c67f03a1) (w 0xadc0e68a170676 0xbb433b8b7f0016 0x4341518537068a 0x19fc0e8816700ca)) (q (w 0x11742c585a8839b 0x7340eb8b3b06d6 0x26940b3c67b02ce 0x4341348a6e839b) (w 0x9450541d1839a 0xd9c25c8a6f03a2 0x29bc23481cd021a 0x59c20a893b0016))) (q (q (w 0x29ba086c1cd021a 0x59e005893b08d2 0x12b40e6c16307f1 0xffa0e8c06509b2) (w 0x12bc0e641d780b6 0xdca0e6c06508aa 0x9a641680650336 0x73625781d70399)) (q (w 0x732151c3731059 0x736032845502c6 0xdce256892314d9 0x110e20a809104d1) (w 0x191c17082610545 0x110c39085490916 0x15cc2bc835b186e 0x19409083730962)))) (q (q (q (w 0x3c0e686750cf2 0xa8e20a810d0216 0xb864c389730361 0xb821b9c2ab0a49) (w 0x2c22221c269137e 0xb74323444f8cae 0xdcc22185750916 0x58c53684b107ea)) (q (w 0x161c0e682a30832 0x3c41f86790cea 0x434032810b082a 0x29720e6c677134a) (w 0xa8e20c816308aa 0x191c27084d9124d 0x1941588461178a 0x2a2c1d58c308563))) (q (q (w 0xb7622a8645068e 0xff4048808906bd 0x12f427083ab1086 0x3c16e84b514ba) (w 0xa8c33a85870562 0x73452f810d1076 0x105433b89a500ca 0x272c41f41cd8cee)) (q (w 0x702158c83b1082 0x23ac3da849b0fae 0x26cc501810911ae 0x20f442185ad1082) (w 0xb76086800e8213 0xd7e52f8c9714b9 0x19a41a4843f1609 0x1f5c4668b0f0382)))))) (q (q (q (q (q (w 0x1a443e387cd116a 0xa441b9c5ad0afe 0x117621f81c08887 0xcda239c4530f95) (w 0x12f427088430c96 0x192c221433780ca 0x121e34889f48887 0x137c5dd44898b5a)) (q (w 0x117622e84b08927 0x20ec41f81091069 0x23a2084c67b039a 0x3c06d82e30366) (w 0xd24254851700ae 0xe9c1fe81d107f2 0x434032869114da 0x13640b185ad097a))) (q (q (w 0x137c530884300ca 0x23e4336449780ca 0x3c06d82e30366 0xd242548be500ae) (w 0xe9c1fe83f903a2 0x434032869114da 0x15fc5308163097a 0x22a44508b43114e)) (q (w 0x137c26c867b092e 0x237c385449780ca 0x2f9402b800f02a6 0xff41fc81d10952) (w 0x1943488a6d074e 0x12f433d867f021a 0x58c0e6889d0c96 0x137c24b889f14c2)))) (q (q (q (w 0x4240e6806509b2 0x126e12e882c892f 0x20a435e83331059 0x15fc3d2826110d2) (w 0x24c447086130366 0x133e2d686910be2 0x135e131826d0935 0x19ec33f84cf1079)) (q (w 0xb740ab805d107e 0xfc41fa85170276 0x73422984b10692 0x15cc2018109038e) (w 0x15cc0b1849700ca 0x12c216ec49700ca 0x14dc29a85090f1e 0x20b2292c065099f))) (q (q (w 0x135c54b86dd18ae 0xfd409d805d1056 0x114c25885170336 0x58c2f8857f0762) (w 0x22ac435800f0ff2 0xb7421388a9114a 0x19429285730aea 0x19ec33f81cd021a)) (q (w 0xb760848497038e 0x17438584d70039 0x12c428b83f502ae 0x109c0b187f108a6) (w 0x19434885730806 0x226c33d88990cfe 0x227c00784cf0762 0x19424b81c705ba))))) (q (q (q (q (w 0x7608481cd021a 0x216c4a8831b1035 0x10fc1f183950a2e 0x12f419b88eb1396) (w 0x117216ec64b0afe 0x23843cc83490fae 0xb742b984030c26 0x17c41b985190d16)) (q (w 0x16b42bf864b0886 0x20fc41e88411086 0x1a44084801d1076 0x19fc0e6810d00ca) (w 0x343200ec2ed0cf6 0x342c25d41098a12 0x10544d2810d1246 0xcde0fe883085bb))) (q (q (w 0x12a40e08bcd1079 0xdce20a89a5087e 0x43404a86011371 0xff40d183e3801a) (w 0x19f41d482c3056e 0x15fc0d9883d05c6 0xd2425688eb135e 0x22d43eb837305ba)) (q (w 0x15dc32586690f6a 0x12f426c8a6d02c6 0x26942c480650d22 0x20ec2d68841082a) (w 0x1ce039879c85bb 0x330c2f783738c26 0xecc10984011186 0x16b408686910d02)))) (q (q (q (w 0x15cc21384031076 0x19420a883f05ba 0x73400e88410c96 0x17c407881c088bb) (w 0x12bc0ed40f18d22 0x20f433e821308ba 0x10fc22b800f01e2 0x100c41d85ad134a)) (q (w 0x20fc16e857302c6 0x192c0868065082a 0x3c60e6801d1082 0x20b407d80730c31) (w 0x16b434886810426 0x15cc21384031076 0x21043258065082a 0x12d4086810b001e))) (q (q (w 0x73441f82dd01e2 0x3392039c01d134a 0x1cc33e883d0afe 0x100c07884b10692) (w 0x19434882dd0ae6 0x16b40e68841134a 0x1ce00e883b107e 0xf8c67a82150185)) (q (w 0x6cc17181f10586 0x22d402c800f135e 0x7443da83491986 0x12341eb83d907fa) (w 0x15b453687330cd2 0x1a4425e84e30ad6 0x192c2d6810d00ca 0x99412b8cc28187))))))) (q (q (q (q (q (q (w 0xd1c0858775161a 0x2f7423f8ac707fa 0x1222078c67d00ca 0x4841d98cc30bde) (w 0x3c425a810b001e 0x20f433e80c30c96 0x43403985190886 0x20fc42080650926)) (q (w 0x744d2883b082a 0x2efa0f8c1cd0b12 0x1e6c4bd8831144a 0x84c41680fb0c32) (w 0x14fc25a810b001e 0x100c213816308fe 0x20f433e80c303e2 0x16b403985190886))) (q (q (w 0x20fc41d85890d22 0x269420a84931082 0x43400e8065039a 0x1ce0f18cc2803b) (w 0x10ea00ec01d1a0d 0xebc20e40c395be 0x10943e18a75098e 0x2e020e6c9a500ca)) (q (w 0x15dc5da8a61075e 0x19421287c31286 0x7343bf41e3934a 0x19ec4b781e31876) (w 0x109408689a50f86 0x1cf20f1c01d00ca 0xc841ad8a6907ae 0x856603862683e3)))) (q (q (q (w 0x2a2c17182550639 0x2f9402b800f01b6 0x74453484a90c06 0x1cd429b8a8907fa) (w 0x43427084df0e7a 0x78c00e8065084a 0xd1a16ec67b0cfe 0x14dc29a850d17a2)) (q (w 0x7403282dd14ae 0xaac4dc42dd83c6 0x1a0417482a68557 0x276a153ca8b0556) (w 0x180c153828305d2 0x29a41e781d10bfa 0x29b4270842509be 0x43416e801d00ca))) (q (q (w 0xbb40f841d183c6 0x295c16e81e3084a 0xa9e032801d03a2 0x4841d98d250bd9) (w 0x3c425a810b001e 0xa9c33a85890926 0x78c16e81d114ae 0x740328425021a)) (q (w 0x24220e8c96901e3 0x954031410b8216 0x76c15b831d04a2 0x76e1d68bf50956) (w 0x98c40a81b71061 0xba463489db1066 0x20ec032801d0346 0x105433b8841107a))))) (q (q (q (q (w 0x55c065882d01e2 0x29b400e81db0276 0x194086810b001e 0x74407884150cee) (w 0x17f430183db0cfe 0x15dc26f8a6d14d2 0x19400e8b0b0ae6 0x32e07881d1082a)) (q (w 0x19ec2848d0d1589 0x1054065853714da 0x7440788065003a 0x2a5453684728197) (w 0x10c40e880f1082a 0x19400e80cb0856 0xc6c3dd85e0803b 0x210440a81fd1406))) (q (q (w 0x13d2065c6911062 0x145a078c47d026e 0x32a085c3b115a6 0x32e03283950336) (w 0xff20dbc1a300c9 0x25a441680950196 0x42c23c80cb836e 0x2fbc2f8835d01e2)) (q (w 0x19ec33b858b107a 0x7433f883f021a 0x15dc2b989a512d2 0xfe20e8c2ed00ca) (w 0xd1c1ae81db8a1a 0x1940e885370a6a 0x74600e8969134a 0x17bc0f1c33b0c4d)))) (q (q (q (w 0x42c33f883d0196 0x15dc33d8b8b01e2 0x1940e88a570cee 0x4344b489a5003a) (w 0x86c14182588197 0x42c06581d3135a 0x19fc33d8b8b01e2 0x25a452b89a5003a)) (q (w 0x32e03281d10aee 0x25400684670215 0x2dc33b858b127a 0x2e7c1e7862907fa) (w 0x2cb42df84eb14ea 0x43452b85770196 0x74400e8969134a 0xebc0d640cb80ca))) (q (q (w 0x14d41a38cd106ba 0x26940e880cb0a6e 0x32e00e806512d2 0x2ce2078cbeb001d) (w 0x7462c5800f154a 0x74c69f80b70655 0x7444808b8513c6 0x29b439983a7179a)) (q (w 0x16c07884e109be 0x1944b0836507fe 0x746065801d021a 0x19fc17482cd0fd5) (w 0x1940d186770b16 0x1942bb81d1003a 0xd8468042558cf6 0x14d453682a7868e)))))) (q (q (q (q (q (w 0x7403282550a6e 0x22b410042558196 0x14d41a383610b8a 0x9542708b0b0a6e) (w 0x1054065801d00ca 0xf6c031425583a2 0x93c13181f50c4e 0x19a43e086fd049a)) (q (w 0x2fd425485a10b56 0x2c2c42186950d22 0x15cc53683ad097a 0x95400e80650196) (w 0x20c2031c1d1082a 0x1bd44bd868b144a 0x17bc3148263049a 0x14466783dd0b3e))) (q (q (w 0x26463480630a26 0xadc0d981d3105a 0x1a54348800d075a 0x19ec2c588410c96) (w 0x15cc53688430346 0x2e1420a867f1616 0x95400e81d10196 0xcec314406380ca)) (q (w 0xcec07481b08557 0xaac2cf82e30552 0x18c007845f199e 0x4342b98a6d170a) (w 0x19ec2c58add0196 0x740e8841500ca 0x1bf4127406384aa 0x20b43e08c6903fa)))) (q (q (q (w 0x6cc0e982a98cd2 0x12b42d085a90b56 0x20c40cd81a300c6 0x19fc33d883d0b16) (w 0x12f45c286950d22 0x95400e85730c96 0x1945858843082a 0x19dc0e888410196)) (q (w 0x105401f81d1082a 0x7403281d104aa 0x114c16f84b4807f 0x29b420a8431068e) (w 0x19421289690856 0x4ec6aa4063807e 0x1af44c8833307d2 0x205467187c10f6a))) (q (q (w 0x23244168b6b1066 0x18c2d185ab0c3e 0x3c201869105da 0x12c41a48535038e) (w 0x29b4218834708a6 0x21044b4810d0856 0x162c41e867f1062 0x109420a801d0cf6)) (q (w 0x15d40cd803f00ca 0xd1c29a896914da 0x109420a842b0862 0x105433b803f00ca) (w 0x18e01f8065084a 0x20b40e9833b1191 0x19fc031801d059a 0x15c40e3800f0cf6))))) (q (q (q (q (w 0x10544b48065007e 0x24f2065c1b7021a 0x10b4166882d19d2 0x162c065857509b2) (w 0x74032867f0cf6 0x10544b48063007e 0xa9a065c4150cee 0x32c2b585370a6a)) (q (w 0x740328969082a 0x114c0b140cb807e 0x71e6428b2a836f 0x1e7c1268b350c31) (w 0x1a443d887ad0dfa 0xfc201801d0d2a 0x18d43258d0683a3 0x1f441680fb03a2))) (q (q (w 0x162c2f38781187e 0x12e421f81c70afa 0x21045368b2b01e2 0x18c0868365107e) (w 0x32c20c8427003a 0x1ada0e3c065007e 0xcdc0e8c695122a 0x20b40d9825581f6)) (q (w 0x17408889a9056e 0x100c00e810d001a 0xfc03280cb084e 0x20b2153c063107e) (w 0xb8c0d981d304aa 0xa9c00780d501b6 0x11f41fa83f10a2e 0x43460a844917de)))) (q (q (q (w 0x1064213801d0806 0x58c031883f134a 0x36e0658065007e 0x7440d982ed16f1) (w 0xfc201801d00c6 0x109c07d81fd05d2 0x20fc01f80650196 0x145a12ac83100c6)) (q (w 0xfc44d48a1d00ba 0x20b40e985a907ea 0x74065803f04aa 0x9562c5883d134a) (w 0x7440d98ae104c9 0x100c08680fb03fa 0x20c4031883f084e 0x19401f816308b2))) (q (q (w 0x442031c9a50196 0x20b40e98265025a 0x15d412a845900c6 0x58c41e858b01b6) (w 0x71c4d2867f0cf6 0x32c01f810d00ca 0x257c56a4063803a 0x15ac00e8beb1656)) (q (w 0x269206dc03f00ca 0xfc03280db12be 0x2caa031c0630196 0x740b18a6d08aa) (w 0x19401f80cb0832 0x19dc4d2401d80c6 0x205a00ec063003a 0x4ec35e8a270666)))))))) (q (q (q (q (q (q (w 0x12a43348bf50f82 0x2e4449c81fd0b56 0x12f400e8691105a 0x25a453680090c96) (w 0xc6c40b403f80ca 0x25ec50a868b053e 0x1ed43db843f0fae 0x16ac6878669199e)) (q (w 0x189c31488c90bde 0x34087803f0506 0x12f400e86910012 0x192c4b4806509c6) (w 0x4ec5138816807f 0xf3c34585170636 0x247c13186270bde 0x1edc37e86bd12f6))) (q (q (w 0x7f42d586690f82 0x1a444168b9118d2 0x12f40d1819b003a 0x2c2c421864b0ae6) (w 0x18e032857712d2 0xa0c12e8d1b0c4d 0x25c536845f00c6 0x66c01f81a3001e)) (q (w 0x25a458588430aee 0x20c441e80650ae6 0x6cc0ea82a8807f 0xdac2d085a90b56) (w 0x18e4b486950d22 0x68c0318d47007d 0x15cc25e864b0aee 0x25a40328b0b1086)))) (q (q (q (w 0x20ba01fc831107a 0xc6c42e4063803a 0x317c41d8815007e 0x1ed43db87d712f6) (w 0x12f4325866d0336 0x2c2c2b985771086 0x20f44b480650d22 0xfe4188063053e)) (q (w 0x32e00680d51239 0x32c06dc1a1021d 0x335c2298af9096a 0x10ac4b4801d0ae2) (w 0x25a40328b8500ca 0x32c1e58516821b 0x7425a8cc501aa 0x2d9c309411192d2))) (q (q (w 0x1eb4388879f05a6 0x1a543488a150f62 0x3c103823e838f 0x2c345be8b450676) (w 0x30c07c833907aa 0x16ac309879d1432 0x117c0e38843182e 0x33fc4168111087e)) (q (w 0x1a440d181a1059a 0x100c031829f12d2 0x20c4086883f0be2 0x162c01f8571107a) (w 0x194420867f0cf6 0x3242db824a83a3 0x1e7c0b582910c26 0x1edc3de871112f6))))) (q (q (q (q (w 0x192c0e3866d0f82 0x13845368843077a 0x1a440e88575097a 0xa7c4b4849100ca) (w 0x20fc2f8840300c6 0x20c42c5803f021a 0x19ec41e88410cfe 0x16bc0c588148193)) (q (w 0x1adc30981e504de 0x1f5c3cf87930f8e 0x44421f863b0f5a 0x66c0d181a10fca) (w 0x20c4031829f0d22 0x20f42bf85f10806 0x20ec41f80650ae2 0x13844f888428223))) (q (q (w 0x20ec0888575097a 0x100c086883f0192 0x19ec41e858b007e 0x21044b480650cfe) (w 0x16ac0d985a4807f 0x436108882c8193 0xc72088c3a714d9 0x2a5c422818b8506)) (q (w 0x214c2bf8153102e 0x19fc00e8855001e 0x19b20e3c13b0cf6 0x71c14f883b06c6) (w 0x210c33d86910c96 0x145c33f88311082 0xfc0328b030216 0x1cf42f786030952)))) (q (q (q (w 0x4444b083f914d2 0x138425e867b007e 0x181a0e3c06509be 0x1da0e8c01d13a2) (w 0xf740bb80b313a2 0x4441fe851714da 0x138c2708577003a 0x138c0e8810b00ca)) (q (w 0x138433d803f038e 0x14445e540b380ca 0x20ba059c03f0166 0x168a088c01d1462) (w 0x7342df892b17e6 0x5de0328a75003a 0x185451f826304e5 0x128c34585ab0c5e))) (q (q (w 0x1d5c3e385a3012a 0x1c4c0d981a30f3e 0x1e0c4c687190e36 0x4ec0a988150636) (w 0x1a440858517001e 0x74417829f00ca 0xfe41a48afd07fa 0x1c440b5410b8be2)) (q (w 0x42c21f84a30eb2 0x2ed41fc883f0692 0x13cc1fe8c0502ee 0x210408888430896) (w 0x20d4418883d105e 0x7403285770166 0x19ec2c5867f007e 0x58c03240b3897a)))))) (q (w 0x1262085c06509b2 0x21045018843053e 0x20d44188c15105e 0x7403280b30216) (w 0x59c67f007e 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1491007),(3,1925178),(11,10847144907794660253719),(13,59485062437019035034756677438475403335),(14,1499231),(23,136351723815006),(24,25390246351217788077613065),(25,886437913989574825051809439842),(30,435805674616520401644369838214),(31,1089992070801244255),(32,16107659373),(49,778294),(50,1835103),(51,1532018),(52,85772108693537),(53,136349643120727),(56,516155),(57,8620605982891111937036053570519088),(65,2877773149089082458118),(66,63),(67,119857236893723),(69,8265069165717538734161),(70,4685796227187843842207020829040662),(76,113261375783055),(77,117659959230615),(79,1990714),(83,61149356163810470992452447970161074224),(84,10469744731),(85,995413729243398294),(87,74962330121229603585056975),(88,120960776274016),(89,1089992070801334367),(93,70730757467960454830981289),(95,132502762291357),(97,75264561576121164908560528),(100,1040455772024938535),(101,579422437386256546727319494803),(103,990912320115400731),(104,10805313552),(107,972895731106341011),(109,8301854576822300328070),(113,75264561576132710451806408),(114,136904298930262),(116,1085481873164337325),(117,132506990543023),(120,8523368657784717525126),(125,131951059410991),(132,70428415490241984489775310),(134,129205167022126),(136,544998783206481979),(137,12618009843415447429145),(138,284758551638698843234070356047),(140,40047740028864153433054193564519219247),(141,9150670554527931367533),(144,114363102224523),(145,4464630031478080127036),(148,127005338452137),(159,127005002899502),(161,126457662332999),(165,1990762),(167,933994),(174,102265051635847),(176,119859250954395),(177,123709286916303),(179,8929206034605582499975),(181,1396179110363324438),(185,38689906390266571559239730),(186,66801232180508277658476742),(188,121508719665298),(197,74962293200719305961234604),(198,96768164479022),(211,61149356163836463487901502452232101936),(212,222104838832168),(214,1085481323207401670),(219,8302021239699354034383),(220,8486430115490425069607),(224,13651113095330943262802),(226,74962256293718159898493070),(228,933978),(231,127008761110697),(235,936862535571259531),(237,995415928132460742),(241,132506990543009),(248,5030634339535196763576511657279695),(256,1121529363693281496),(261,14020070494802197045277),(262,257522660594037597616292093966),(265,8855495627750747005067),(266,596758433233539810640071352454),(271,75264524642109965081100456),(272,18438258805648117498970122),(273,8486484121854260568154),(277,8265123242997524987979),(280,1053944578862850186),(282,1121528813870096557),(289,4908922549543589407519679717965871),(291,100949475365906288218857486),(292,8043428996612623147089),(308,70730204065637143092797535),(312,297140370178357800864439525423),(316,788225053955334286),(325,132503232192657),(328,14020070494803673833564),(334,93694038682141518159069203),(337,8966131047950527881366),(338,8486484144393913065499),(341,132506722107553),(343,118211593576471),(344,73148867559734887584563274),(345,102266796662930),(350,36574286196933771584536624),(352,96768767647783),(357,7674777888649368436870),(359,8154433776310325674119),(365,599232500292500697545736077446),(368,810744151469572235),(370,111829881547431942942285874),(373,70729761082525511001456702),(383,1414163272303001642),(384,1414163272303001626),(385,1414163272302936090),(386,1414162721943142426),(395,119311441690719),(399,3837386676579804241942),(400,614091105900292572028834799814),(408,1414162722278776874),(415,53332421574688),(421,5030636817228663644870905437028414),(422,8523413693231168536710),(424,103375480398456633684475911),(427,13208413748962376736809),(428,6775131975356348764950071230414920),(431,8302003220902327795859),(436,842272098110193806),(438,1085484072322023622),(441,38690090862213657732644944),(445,13208332681419164295238),(447,8043721780623295242378),(456,557135888315051691075982991500),(459,16309338339),(460,5030617005654120920731282910216344),(462,127007620407462),(465,544755279439118145865691332752),(466,32039633624114613744893962),(474,1396179110363324454),(479,12766200854575686836250),(480,1630361895557636173),(481,70729023428980979902038154),(482,70729023428980979902242951),(484,8855486620551492485288),(499,85768014356507),(505,34759827421229969580310534),(519,96218878574749),(522,14631419999),(528,1085496166949920910),(529,1085487920612253835),(534,123709286916241),(542,72543814313632103021019278),(544,27506272503542194532073478),(545,532350791142016963281033093212),(551,616567590663134072626495529160),(552,106389936675054052161749017),(557,13355924648408021327914),(566,34156102363161857339039758),(568,1914089222441812010),(569,69521315274641193637101768),(570,132506722099345),(579,4464634542775094468700),(585,8929237561452778873033),(586,74962256293718160435437736),(589,96768432914478),(590,132506990542897),(601,7933045819780329840787),(626,12322934001327489499150),(630,1085491220019675289),(637,12987016787981838319633),(645,1094495120404390089),(647,12987232991551754608734),(650,113811198722191),(661,224306882388040),(669,66196547657538609962229900),(670,121510733349021),(674,123160135155868),(675,106389641527148872540094481),(678,12987016787981905813536),(679,12987052816778052313120),(680,34760233285634986286137366),(681,12765628834750780792858),(683,15052975561944064507982),(685,113809252540462),(692,41376927422658410936198717563786805270),(730,1612398074985767010),(733,233104049160251),(739,1121523315976298665),(748,8458081752435895626034420575330386),(749,63145347830451359732031829871780257818),(765,1409144),(768,8670987641972487217325),(770,38689869402176441069002778),(784,1121528814205796553),(786,1085495067505197165),(807,13872528070710125273191),(809,1080987616431972399),(813,1094498968359288949),(816,134706416476340),(817,88518270001231),(838,1711431636585504828),(843,233105055793214),(850,213856219643910),(851,8486466158039661658246),(852,111829918476942290041921591),(853,1085491219214500000),(854,14314948153214964662301),(855,222652312666118),(856,747786514375139103323181146126),(857,224853617901608),(859,1657386792460615728),(860,31133455732201210788495382),(861,38689205319407381120532512),(862,3547451),(863,91277847263391892178780174),(864,216057524879400),(866,227057741840443),(867,103365838373009),(868,102815948341393),(869,3318039),(871,3514649),(872,12322888959833724805134),(873,34156102430726847872761873),(874,232760536037143348928926007322),(875,3318043),(877,3547421),(879,819750800968704143),(880,237503102304318),(881,3187015),(882,9150670557827942441133),(883,3350823),(884,932341891634380939),(886,17531121683048928624328710),(887,222657614946376),(888,218258695880776),(891,3449191),(892,166584602312766),(893,2089320948200596116642836349575182),(894,3547439),(898,222656742391880),(899,3383607),(904,3547447),(906,111225640025575111036100625),(911,1711431637323751453),(912,68010231737543660301041803),(914,132506721820832),(915,284754017687187866719820660758),(916,1013428677374484683),(918,100949254004974105169363023),(919,224306009833544),(920,2842959),(921,121510599155912),(922,74962293200719307437859016),(923,4169401060405654708286),(924,972895730300936330),(926,74962293200719307437867208),(928,1414180314733232157),(930,3481935),(931,3514703),(934,132506722107537),(936,616568195199875894981376540872),(937,11179690730671198224406),(939,3514711),(941,3383643),(942,1085489020191482032),(945,3514715),(947,1085489020191482017),(951,316949224343182218854402818080),(955,70730204160228680669446282),(957,517290349550164463064450039035320150122540),(960,1040449725315760270),(961,11585073225236054728730),(962,75264524655624065786445995),(964,1396146124410445865),(965,198465338834984),(966,1085497267669303441),(969,3481963),(971,4169446097500903030832),(975,3481969),(976,109411771653769707727052827),(977,4722789854223926640666),(979,1040449725315334286),(980,14020102020550418202669),(981,3449203),(985,16174710961),(988,8855450582408893153424),(994,1950092727203282966),(997,8486475169637500305608),(999,1013428677307007121),(1000,9187573055923462873297),(1002,38689574245281106435366974),(1003,3383667),(1005,230906032537662),(1006,70730683825120790760251596),(1007,316947410474810426097557692478),(1008,8634058125577939419334),(1011,557121379434117189425739653208),(1012,1080977169931051089),(1017,72846267097939996992471174),(1023,9150548930945954291766),(1024,123155772473377),(1025,58491062362195244701993486051009331232),(1028,8117409665079062012051),(1062,12684861593),(1079,9187564043226247192752),(1085,7933036814229268979851),(1111,14832836817),(1112,113813011112078),(1113,968358042658816138),(1114,3383655),(1116,9150512881256066572303),(1117,1013428677642551441),(1119,9150621011629736509529),(1120,9150666047626010296409),(1123,1013429227197423769),(1124,96768768655499),(1125,136349643186265),(1126,3449209),(1128,119311441690777),(1129,16242204859),(1131,13872496542763753201752),(1132,83022926962826),(1133,227057741840446),(1134,3088695),(1137,4722911482202540408894),(1138,38689205319407381657403424),(1139,38689205319405182097276960),(1140,38690090808164963303604262),(1141,36574286196931022469922886),(1143,797232252337733780),(1144,131951059804241),(1145,3099395317540793450536),(1146,3481959),(1147,316947410622438425180156444710),(1150,1855553423341944936),(1152,9150666051479267770566),(1153,972895730972352647),(1154,1049465169229701263),(1155,977397681265098894),(1157,316949224232528776009104212016),(1158,116562259992721),(1160,91277699689437103546294314),(1161,981870491076845706),(1163,235304079048766),(1164,129204092354606),(1165,10805780576),(1167,11142315338119512449038),(1168,11142671185715952746510),(1170,1085491218744606873),(1171,16645005524),(1172,1711434386102509621),(1173,132506722082992),(1179,4464621031426389377072),(1180,8523413684433464967302),(1181,968391031765778567),(1182,1044962122311065775),(1183,11544101017),(1185,1085491219751624864),(1186,12765583798204147130397),(1187,3514721),(1188,1085491219751575712),(1189,3449143),(1190,14630510679),(1191,12483739711),(1192,120407060603014),(1193,102814874558598),(1194,2892123),(1195,2842939),(1196,3416379),(1197,1121528813467541680),(1199,1013431426891784399),(1200,1040449725382910154),(1201,131957301846176),(1202,1409177),(1203,3481903),(1204,14362984543),(1205,2810167),(1206,3449175),(1207,1085496168627699916),(1208,38689426680315922522431502),(1211,136345952133207),(1212,2892119),(1213,3416445),(1214,56826413423925238221193362),(1215,213310893555784),(1216,12081004697),(1217,1121528813467697312),(1219,12081045679),(1220,842269349062525062),(1222,18136064257745605194104854),(1223,28714017573894174405869590),(1224,3383631),(1225,123709823328401),(1226,3416411),(1227,2842967),(1228,34760011924706101771681818),(1230,16644833409),(1231,12550070355),(1232,38689611147776452572176413),(1234,14631485535),(1237,8929260079443331440723),(1238,8892344067255361183910),(1239,13208413754460270542886),(1240,128650578813027),(1241,133056611278947),(1242,8634085096041432768608),(1246,11745435790),(1249,123159933321309),(1250,8892371093803075444872),(1251,1080987070167130256),(1252,3383659),(1254,1013431426757615773),(1255,9187573055923462799573),(1256,136351657074840),(1258,1085496168627437740),(1259,1085496164869308585),(1262,8080646800016091431062),(1263,113809252556943),(1264,316941969976580762539573641245),(1265,1040455773166624934),(1266,69823804979453883109982342),(1267,8855274904080005603375),(1269,1878064824006098994),(1270,103916332482716),(1271,4722911475605470642238),(1274,4722911482203480064092),(1275,12081045676),(1276,130306960687304),(1277,109411771653779054783848495),(1278,1918659564040838266886),(1279,32340684347767820887670790),(1280,1693419988130209817),(1281,16643956851),(1282,3416435),(1283,11585037196439035723823),(1284,1121520017106231513),(1285,977399330801049742),(1286,1630414672786972770),(1287,1044962121573064870),(1288,38689574254271261716135983),(1289,936862532081139847),(1290,1666398390298755122),(1292,1896067673616695318),(1294,8633913992245169733770),(1295,93469629595694),(1297,132505379938511),(1300,13208332681418425950255),(1301,3121467),(1303,1058466322848465038),(1305,1589841045326987352),(1306,4722789853673566847002),(1308,13872496541113814605912),(1309,127008760782983),(1312,103915594293390),(1313,8486322025257252274310),(1314,1121520017038999712),(1315,3416427),(1316,9187564039926302974112),(1317,1103514963975757970),(1318,1121528813870399654),(1319,9187491980133442781341),(1320,34457559077345613054541842),(1321,1121520016233332893),(1322,1013430327178813600),(1323,1085491220020134095),(1324,12322906976431257542726),(1325,1711429987989159996),(1326,8302003222551797006486),(1327,1013428127551529110),(1329,123709823770769),(1330,995413729243439254),(1331,1896072624640639014),(1332,9150670557827942711496),(1333,1013429227600117964),(1334,123709622509772),(1337,1085497267669557424),(1338,136904298930380),(1339,1085489020795486384),(1340,1121529363693240532),(1341,123709890977992),(1342,13872528070710125060121),(1343,3023159),(1344,123709823778905),(1345,9187577558973267247304),(1346,1914089222441615402),(1348,1085491219147604166),(1350,12148146336),(1351,693273021171880193123770572810),(1352,17833685210871661313736710),(1353,6383294111765882896523),(1354,132506252378321),(1356,123709555318944),(1358,123709823721632),(1360,1544768760739938326),(1361,12081004711),(1364,123709823754385),(1365,544998783139381310),(1366,38689094629935189986885658),(1367,132503768924313),(1368,436899197137535038),(1369,1121520016703504534),(1371,8855450584058294812829),(1372,130307833176236),(1373,9187564032779745624237),(1374,1630365194696540234),(1375,109412682498185),(1376,1121528813870252208),(1377,8486511180284925698087),(1378,1085496168627806416),(1380,318542515306959186101561716760574478696582),(1382,1040449725517127830),(1383,1558298803491651610),(1385,114363102093451),(1387,1085497818096238760),(1388,16711581868),(1389,13577312604388730871887),(1391,136905439715529),(1393,228707009282110),(1395,190773858123838),(1397,4722888959806357078078),(1398,1855553423006335036),(1399,9187577559523492823249),(1401,7708172398800219968447085843800093),(1402,1794162),(1403,4722789855323169898518),(1404,118761685926023),(1405,113813010128967),(1406,114363102478471),(1407,8302030247448095752349),(1408,119861331779735),(1411,8486466158589753508040),(1412,75264635363109005894017224),(1413,1121520017039089872),(1414,130307229155533),(1415,13208413754460270772294),(1416,12013895848),(1417,8560329705974331457736),(1418,13577853047339735679056),(1419,1121530463808970968),(1420,124524082223690521716064288),(1421,8671005660219488985293),(1422,75264118786712700272099528),(1423,1121528814004240556),(1424,69521536631065378811396296),(1425,132503232192680),(1426,123709354016928),(1427,3911169165215450349574),(1428,98416425255046),(1429,1040450275608510671),(1430,1121528814205984976),(1431,4206317070394803175430),(1432,123708816728209),(1433,127558852591655),(1435,9187564044875917402320),(1438,9187573055923462873301),(1440,10737918001),(1441,1090003059340124272),(1442,2039980),(1443,69521130771167260804972683),(1444,72542411847602314250936334),(1447,1666395090622799925),(1448,102816149733536),(1449,846775697267753105),(1451,32947176566074573828030504),(1452,132503701921952),(1453,4169446102999400841278),(1454,13577312603838975057999),(1455,75264524642109967228846280),(1456,118761684885527),(1457,118211594018951),(1458,132506990542953),(1460,1666456664415027250),(1461,1085491219280551951),(1462,856719797112265680849350508615),(1463,8929206035155875692742),(1464,1085494518957662409),(1465,132503768924305),(1466,9187573052624927908041),(1468,9150666051479267508390),(1469,1022436975872401546),(1470,1040450275608019079),(1471,1085491220020101280),(1473,132502963200081),(1474,1085491220020125856),(1475,1089990971021205705),(1476,8929264583050610270409),(1478,1925234),(1479,316946805790553202895824076832),(1480,8560329705972183711912),(1481,792727003308638254),(1482,136903762043084),(1483,1008923428546789520),(1484,66497856824778177679360139),(1485,9187568552323835470040),(1486,1121529364297220297),(1487,9187564045425740357849),(1488,916150591401302634678472015922),(1489,38689906390261073732845630),(1490,1121520016703463627),(1491,132502963167313),(1492,118211594469399),(1493,12684951709),(1494,34156176267255934228168756),(1495,114363101438023),(1496,108202661326189092844003375),(1497,1044962122311327951),(1498,8486479672687237652682),(1499,932341341542989959),(1500,1058459725174284427),(1501,8929206035155875651785),(1504,62480003920856322745138433435848073238),(1505,131956428775520),(1507,1085496168627699915),(1508,9187564043225576104141),(1510,1058460275534569670),(1511,9187564044874642219212),(1512,1085485721589465289),(1513,73753441132044479970820278),(1514,132506722107561),(1515,9187491979584358441120),(1516,8634058129426297249993),(1518,121510196502728),(1520,1085496167017054313),(1523,13355924648406880313355),(1524,1089990971155439762),(1525,1040450275608486035),(1526,1040449725315375251),(1527,9150666051479267909830),(1528,58491062391922126438627389958469173280),(1529,100067437764751),(1531,1067467474789310662),(1533,12618090910408166268950),(1534,842269349196734606),(1535,8966090515553747280019),(1537,1085491219146563655),(1538,83568722632727),(1542,1950092727203184662),(1543,8892375600151817486536),(1544,1053963823470960778),(1545,34758831188952051053969430),(1546,1121520016837714127),(1548,12685107368),(1549,8265136755452319170704),(1550,12081045649),(1552,104575551798932480008347677),(1554,16711655611),(1555,116009685147786),(1556,4464548965033506504729),(1557,14020102016151365050397),(1558,968387729405624455),(1562,123709890822301),(1563,1013428677374443677),(1564,1058459725644292241),(1565,1049465171377447046),(1566,1085463729074946190),(1567,932356186829086859),(1568,1044962122311000233),(1569,1085496716772638891),(1571,614086269680446730454357508248),(1572,316941969976580760890507526170),(1573,11611119761),(1574,119857237680263),(1575,1049465169229701254),(1576,1040428282691272873),(1577,1035947225669755014),(1580,119859250946183),(1581,85771571437601),(1583,13651113095330943262770),(1584,2039862),(1585,1116992770998689846),(1586,79170139185167),(1588,113259361722383),(1589,14630527069),(1590,106390194929471083826642973),(1591,13208386729564038815782),(1593,12802463769505168965646),(1594,8634004053787322966044),(1595,127556637737062),(1596,126447528566823),(1597,11745444009),(1598,65289410570967669760229511),(1599,108202698242195238399959087),(1603,1085495068646342832),(1606,111829881506892948957519927),(1607,15975961310911032246286),(1608,1085496168627544240),(1609,8301958174457740894356),(1610,9187519004480523329683),(1612,16711516328),(1615,1013429776415981724),(1617,1824007880823758854),(1618,8302016736649549185180),(1619,56826413423925238221193367),(1620,8486321992267675230262),(1621,1040455770549117063),(1622,6899879516919020281999),(1623,127558852501670),(1624,995390085313699978),(1625,96768768532615),(1626,121510666248348),(1628,108203104088588605979025455),(1629,72846340763301508094984358),(1630,1532010),(1631,130304208887976),(1632,123152886276113),(1633,1062978720112394410),(1634,7969961829223346929810),(1635,1053965465691201632),(1636,1121528814071316649),(1637,128655344132265),(1640,1085496168560730313),(1641,1121528814205984944),(1642,38689574240771459292577806),(1643,1085491220020134100),(1644,119853948723275),(1645,13651707570481151828023),(1646,1835137),(1648,9039918025895102906524),(1651,4908912642396202648349303235002568),(1653,13355929156955920621615),(1655,1794106),(1656,616563661100768458876376449231),(1659,4746653366473757432139193024839814),(1661,103365905424529),(1662,74962293182682366792278184),(1664,995415928669397190),(1665,1117015867252736089),(1668,8892384612846214152361),(1670,8597218685024632193230),(1671,128106460790951),(1673,896308694488260742),(1674,8302025744398761451680),(1675,1013428127618662560),(1678,8744810635517526139046),(1679,1990746),(1681,11142887365099632590862),(1683,96768768458791),(1684,316945295002213565533790887965),(1687,131947905556559),(1688,1085470326614458528),(1689,792729752087707787),(1693,85772108308513),(1694,1116978477548707933),(1696,72846488427326089379152024),(1697,120410953375858),(1698,83572548182049),(1699,132506856513705),(1701,16108044397),(1702,132503768899729),(1703,316946805790553200696800821280),(1705,1008927827197329617),(1707,8117553796212875042955),(1709,1040450275608486038),(1710,38690090848697360352739390),(1711,8523373161384681005198),(1715,38689906381258822280511550),(1717,7895909108658951888924),(1718,594281947880267333963476230187),(1719,846779545691775003),(1721,74961702814824861019668632),(1724,8117553800061904306330),(1725,68010194907120753219731610),(1727,1013424279059169433)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2526713 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x145c06a81a11989 0x114c25a84b107e2 0xfc2b9801d02c6 0x42e03280b30aea) (w 0x6cc3cf8b150b45 0x1a44180898d0e32 0x184c53f82d882a7 0x16842d485ab0366)) (q (w 0x54c09d851707e2 0x54e20186950d22 0x2a0c4d9864902e5 0x20fc2f886911076) (w 0x2c520b9c841107a 0x292c50c86730f3a 0xc6c0b9815308b2 0x66c0d08815180a))) (q (q (w 0x210414f81111086 0x20fc0b185f1105e 0x42c41a8831107a 0x15d452b8403083e) (w 0x19ec2c580b30ae6 0x7403286910cfe 0x444420403f807e 0x189a059c8351062)) (q (w 0x357c3ee83cf17e6 0x882085c96113c6 0x1a2c2ee804d037e 0x177c14f82990b32) (w 0x317c1a485ef06ae 0x20ec1908a690afe 0x27243eb897b0216 0x19b43da87b7116a)))) (q (q (q (w 0x295c25e84d909be 0x269400e80650d22 0x210c3258063082a 0x162c01f883d1082) (w 0xac45d788ea8223 0x15fc41f864b082a 0x2bc54088411076 0x10544d280650222)) (q (w 0x162c01f883d1086 0x20ec2d683728223 0x109441f80af0be2 0x20f42c581110806) (w 0x10544d280650d22 0xfc42088430c96 0x54e1d48a6c8223 0x258453485fd14d9))) (q (q (w 0x5ce52b84df02a6 0xecc0a9890301e1 0x9620bbc06512c2 0x17bc2f282bd04c6) (w 0x1940cd807707ba 0x26bc0d980650aee 0x1ed445a83f90692 0x2443008c3911ae)) (q (w 0x26bc0df882d07fa 0x1ed41a488b514da 0x12f40a988d707f2 0x105403189a500ca) (w 0x5dc41d85890ae6 0x26940328173107e 0x2104421864b082a 0x269203bc03f0222))))) (q (q (q (q (w 0x8c06d4153862e 0x12e45f5801d00ca 0x36e4d2841506ca 0x1ce42d385ab0cd5) (w 0x269420a83650d22 0x36c2ba417382a6 0x1ed40b983b30f02 0x15f421f86350fae)) (q (w 0x269403280af1656 0x54c20a88431082 0xfd469340db807e 0x115c07c84b105ae) (w 0x58c20c869506be 0x32cc49d417380ca 0x84c0b18173001e 0x3ec4168065084a))) (q (q (w 0x1c443cf861904c6 0x1a4433587c10f7a 0x16b40a98063134a 0x109c20c80db1076) (w 0x210432581110806 0x1dc212883f1086 0x1de01f841500ca 0x12e4014812d021d)) (q (w 0x741b28beb13c6 0x269403284e1082a 0x6fc1b4882c81b7 0x1ae2088c0630366) (w 0x44434041538d2a 0x3e41a483f502a6 0x120432e8a5d0962 0x36c41d8a830afe)))) (q (q (q (w 0x18c420883d0b16 0x13840b1841915be 0x44620a8065134a 0x43c01185e70f01) (w 0x2fac06d84b9025a 0x194270801d06ca 0x1ca06dc415134a 0xb5c4c7870d03ea)) (q (w 0x1a5434881bf01f6 0x1ce41d883f00c6 0x290c10489bd0361 0xfc400e8073105a) (w 0x12c457c80f907ea 0x2a0c240865d14ba 0x10640b1811101b6 0x15d452b8403084e))) (q (q (w 0x1dc2708b0b15be 0xfc20a89a500ca 0x20d2039c677007f 0xa0c1654077980a) (w 0x19045b18627016e 0xd940858d5f079e 0xfc20a801d12c2 0x1cc4d28a6d09b2)) (q (w 0xaaa06dc0650aee 0x20b40df88e90b56 0x62c03184bd0d22 0xd24301883b1086) (w 0x105406d832114d2 0x26945858a6d09be 0xfc33c80650aee 0x23345e040db80e6)))))) (q (q (q (q (q (w 0x1e543c880f90e22 0x15f43208abd159a 0x25841b28bef072a 0x42e25e86950d22) (w 0x347412c823107b9 0x6cc0df882d10f6 0x741fc8349135e 0x11845d482d68223)) (q (w 0x9641fb800f0366 0x7f4416825d0126 0xe541d585e103ea 0x1c4445a89c90222) (w 0x24dc3e087b504c6 0x17c4085883b1472 0x19e441880db107e 0x20f401f84150d2a))) (q (q (w 0x2c2c4218a6d097a 0x1cc03189a500ca 0x1f741d580f081b7 0x36c2b9410b92c2) (w 0xa5432d40db80ca 0x1a5434882d50cd6 0x1e943ce8711119a 0x17c442185ad0c26)) (q (w 0x2cac41d8587089e 0x20fc536845501f2 0x107c20c81630546 0x20f406d8403084a) (w 0x18c20a80650d22 0x1ce01f8073134a 0x240c4b083b301e1 0x446521882c81b7)))) (q (q (q (w 0xfe01f867500e5 0x233416b80c90cd5 0x3e43e987cd0e22 0xd8441f84b90522) (w 0x19434a869119a2 0x20f4031803f0a32 0x34344b740738c96 0x19401f853714da)) (q (w 0x1ed45f0866a8193 0x32421f81c10fae 0x14643488443107e 0xfc032864b0a6e) (w 0xd1c039883d1076 0xfc29b8a6d0a6a 0x1714084407380ca 0x2104039884314f2))) (q (q (w 0x29b429a83470b16 0x1ce01f80650a6e 0x1ca064c4431075 0xd6c0ba40738cf6) (w 0x14d45358073068e 0x19dc032803f0a6e 0xe042b58d0080e7 0xfc29a8537068e)) (q (w 0xcf2039c07300ca 0x19fc059410984c6 0x14341e440b380e6 0x25a453c85c50b9a) (w 0x2cc4218a75173a 0x1cc29a8537068e 0x20b2039c03f00ca 0x19dc03940b384b2))))) (q (q (q (q (w 0x25841e687dc80e7 0xfc032842503e2 0x54e0398415134a 0x54c41f80af0191) (w 0x210c28c883d0b16 0xfc4d284151082 0x258453440c980e6 0x1a0b9c3cd07ae)) (q (w 0x1f4c0bac71102d6 0x29a407c85ef0d12 0x29b423f80db0156 0x1a442128173068e) (w 0x192c03189a50a32 0x10544218065007e 0x21c182417380e6 0x12f446b87c10d7a))) (q (q (w 0x2d8450a418b80e6 0x1ed438887d705aa 0xa7c0c5866b0f82 0x19f4661883103ea) (w 0x1a441e683d70a82 0x192c03189a50d2a 0x20ec2d68065007e 0x1f020c5c073107e)) (q (w 0x18c348866b02ea 0xd1c23f80ab01f2 0x5dc41d85ad0316 0x20fc421803f0c96) (w 0x105424980c902e6 0x1cc4208065134a 0x19ac46e816a8157 0x20ec33e85ad1062)))) (q (q (q (w 0x11fc5328b2b01f2 0x20fc055856b02c6 0x124c32580c902e6 0x269401f80650d22) (w 0x21044218063082a 0x1f9c41d40ab80e6 0x12f42b6873312c2 0x269442184150d22)) (q (w 0xfc0a9883f107a 0x9a2064c07300ca 0x2ca4323417380e6 0x21ec00784611592) (w 0x161c00e867902e6 0x20ec2d684870c92 0x269420a80ab0216 0x54c41f883d0be2))) (q (q (w 0x1464039884300ca 0x10540648903007e 0x3242bc8073134a 0x10544d28bd900ca) (w 0x1f143d240c980e6 0x16b43238613052a 0x2cac2f8883b0b0e 0x20fc22a848b01f2)) (q (w 0x15ac21281630546 0x1a4441e80c90806 0x105401f80650d2a 0x2694055884300c6) (w 0x19d405540c980e6 0x127412640ab8192 0xff41a3807d07ae 0x3e425a8bdd08fe))))))) (q (q (q (q (q (q (w 0x1e1c37e871105ae 0xfc34a81bf0b2a 0x2ac2708063082a 0x32603989a500ca) (w 0xfc4d68ab901d5 0x20b40398065082a 0x21042bf80c901d7 0x313c2d5883d1076)) (q (w 0x240c085803f0402 0x1054055806509c2 0x32600e8073134a 0xfc06487511505) (w 0x19427089030216 0x1cc4d284150156 0x3ac34a820c8193 0x189c1a4807d04c6))) (q (q (w 0xf341eb8a8907fa 0x313c2d5883b00c6 0x240c085803f158a 0x1054055806509c2) (w 0x3ae00e8073134a 0x7422a848b17a5 0x19405584e1007e 0x9320a9c073134a)) (q (w 0x19434a81bf0ca6 0xe842ab417380c6 0x7d42f089fd0d66 0x6ec0e18297043a) (w 0xb540ee81b104b2 0x20c417a833b05ae 0x118425a80f90cf2 0x20b4048800f018a)))) (q (q (q (w 0x1bf438889c902e6 0x196434487d30f8e 0x2a0c03e85f10c92 0xf3407583fd107e) (w 0x161c0648153068e 0x1a44481810b1076 0x146400e85590d2a 0x10541ef8063129a)) (q (w 0x269405584e10af2 0x1cc41e8065007e 0xff410a85ec8193 0xc7a075c3cd07ae) (w 0x12d425880f90692 0x20b4075834708fe 0x20ec481857900c6 0x105406480db0b12))) (q (q (w 0x2ac27082010b56 0x19401f8073134a 0xa0c621825880c7 0x741008c4f00c6) (w 0x32448180db007e 0x19405584e1082a 0x32433a8073134a 0x122c33a80e280c7)) (q (w 0x32406d80631506 0x26942708415007e 0x18e03280ab00e6 0x43a064c1951969) (w 0x2ffc52f80c91206 0x742bc80631776 0x2ac2708415007e 0x7603989a500ca))))) (q (q (q (q (w 0x11fc2458b2b1505 0x74212841f02c6 0x269420a80ab09c2 0x76032803f00e6) (w 0x15ca01fc07f08d9 0x39c01840638a0e 0x1782018c125024e 0x79c66440658be2)) (q (w 0x87c2df85a300e7 0x273c22a8b1c8157 0x122c32340c989c2 0x2cac58440db88fe) (w 0x39e270847f0916 0x12c2075c20f1485 0x27444f6410b8702 0xb1c07b4127867a))) (q (q (w 0x18f425840f78272 0x54e1c583810ce6 0x29a20b9cd0f0e71 0x19042a485a9161a) (w 0x5d665a84b108fe 0x19e408cc1191059 0xac33a8cb506de 0x2b140b98175003a)) (q (w 0x3a0bbc6750ade 0x15245868a6916fa 0x32d425a846108fe 0x6ee68e86268317) (w 0x5dc50e8097016e 0x19e40ba818b0056 0x15bc33a8ac502e6 0x152458681e2816f)))) (q (q (q (w 0x15bc65a80b70192 0x9c01184b8816f 0x17c434d8d28804f 0x20cc41e8815107e) (w 0x19d40b9c01d106e 0x19e405b81759062 0x8b41418216816f 0x152458687210c4e)) (q (w 0x15bc0d08cc508fe 0x5de33c8675001a 0x12e41418d0f1191 0x6840d1810f0132) (w 0x2b140bb800d0012 0x5d405b856f0cea 0x1a6457340998cf2 0x20f442183e70aa6))) (q (q (w 0x1c433a88371066 0x26417680b7803a 0x1a6c45440998a32 0x26441841758d32) (w 0x2dc41840998cf2 0x154a05bc0c90cf2 0x2dc0b941778e62 0x32d404c8ca51062)) (q (w 0x26633c86750a32 0x2a542bc40b78336 0x62e04c853f016e 0x10fc0e0c2eb106d) (w 0xe040a984b102ea 0x30d433c894f0cea 0x26428c80b70af2 0x66c2bc418b8316)))))) (q (q (q (q (q (w 0xba0e1c53f152a 0x20fc61a869b02a6 0x62c05b8579003a 0x354a04cc0990386) (w 0x2db452c40b7972e 0x741cd89910eb6 0x74038891682a7 0x7441c8803128e)) (q (w 0x11fc3b385428317 0x2b1404c8b371a1a 0x26740c541c38cea 0x61c0c981c30317) (w 0x26405b85450a32 0xbbc178818a8387 0x351441c418b8f66 0x71c17787b2838f))) (q (q (w 0x2fc55c86270316 0x2dc2a285190386 0x6c205bc6750132 0x2a344ea818b83e6) (w 0x19d41498c4b032e 0x2de04c8545016e 0x34bc00e81531631 0x2e3c44541c38a32)) (q (w 0x1a7403885190386 0x20cc41c883d003a 0x2d0452d41c38cea 0x1e643e38617039b) (w 0x10240a981d18be2 0x20dc34e8187107e 0x70c4198839107a 0x26405b86750a32)))) (q (q (q (w 0x5ca04cc6791062 0x2de41c84df186a 0x740a2831b0da9 0xbf452d41538736) (w 0x1d8c3e385e10aa6 0x16ec48b88db0f26 0x742f8869b00e2 0xa0c08c85d280e3)) (q (w 0x2b1453b8c35051e 0x19d42b584e109be 0x20e400e80990cf2 0x2de04c8675016e) (w 0x1ecc177867109ed 0xd0433a8ac514ee 0x2dc2ac854307a2 0x154a08cc099090a))) (q (q (w 0x27243ad839b0f42 0x20fc2f88a5b106e 0x158c3b6897b0ed6 0x20f400e8519097a) (w 0x70e0e686b682e7 0x1dc43b6879f12f6 0x61c41f84090ac2 0x14640b9883d003a)) (q (w 0x46434e8833097a 0x20c404c8675016e 0x196458b40998cf2 0x6fc37c824e816f) (w 0x172c56b4119803a 0x1d720b9c6290c4e 0xbdc0e341cd87a2 0x1c61cd807083c7))))) (q (q (q (q (w 0x224a0f8c19b14a5 0x17c44fd420d998e 0xbbc20789808423 0xe6c55e42138326) (w 0x88641f883d042b 0x15e2118c4330af1 0x4e20cfc433033e 0x20ca076c0ed020a)) (q (w 0x68c118424b9a5e 0x61c36381c68463 0x9960cb86c684ab 0x2c82134c3e7077d) (w 0x1a64421427388fe 0xaa634d883e854f 0x342206bc0d71989 0x41c5be42b18356))) (q (q (w 0xdac0ea85a8856f 0x11fc24287ca857b 0x226c0df8856859b 0xb7e34e8bc285bb) (w 0x20f2171c01d1559 0x31cc27f42e999b2 0x339a175c01d0736 0xb3604c87cb059a)) (q (w 0x82e1058a2b0e81 0xc1661a89cd1711 0x127a18bc01d0edd 0x742b3431d803a) (w 0xcae00e85628643 0x1402199c01d0a05 0x7427f4337803a 0xd8600e856486bf)))) (q (q (q (w 0x12921b1c01d0ac1 0x742534369803a 0xdce00e84a086d7 0xfaa1c5c01d0a09) (w 0x741f643a1803a 0xea600e83ee874f 0x23921d6c01d0ea5 0x742a343af803a)) (q (w 0xf7600e8aaa8793 0x236a1f1c01d15ed 0x7447143e9803a 0xfb600e86e087d7) (w 0x2b8a1f7c01d0fb5 0x7448b43f1803a 0x107600e8696882b 0x28d21acc01d06b1))) (q (q (w 0x745794443803a 0x112e00e89a08893 0x239a227c01d0d89 0x746104457803a) (w 0x117600e8b5a88b3 0x2e8a236c01d11ed 0x7435d4479803a 0x122600e850e890f)) (q (w 0x48a246c01d15d5 0x742284123803a 0x124e00e86d288a3 0x284224bc01d0bb5) (w 0x743cb4499803a 0x127e00e89e0893b 0x1bea250c01d12e1 0x7462444a3803a)))))))) (q (q (q (q (q (q (q (w 0x129e00e87a2894b 0xd2a263c01d0c09 0x746ae434b803a 0x135e00e8d66899f) (w 0x2fc227bc01d18d9 0x744f744ff803a 0x140e00e85d88a03 0x353a017c01d005d)) (q (w 0x744854505803a 0x141e53d82cc803b 0x20ba286c75706d1 0x1094678407780ee) (w 0x2a841b9450f89c2 0x15c415545138d26 0x20b2155c67116fe 0x1c940d845258506))) (q (q (w 0xa2455d453185e2 0x2de05b81b08a67 0x8e4339865913ed 0x14d64ad86210b92) (w 0x20ba155c2ab19ad 0xc7e41d8143063e 0x150e15584eb0ae5 0x29641f3852902ed)) (q (w 0x50c41b8831102a 0x5de41a883d1066 0x66c33a86770cf2 0x295c0648b3d0aea) (w 0x13ac2a184030686 0x632064c8410556 0x165c03e8b6b0366 0x100c3a288f50da2)))) (q (q (q (w 0x2460842ab869e 0x18aa2a1ccf7160e 0x7b60d581ed1572 0xdac0df8c0d0eb1) (w 0x1a4c41d8143105e 0x152e0cd80be8a8f 0x210429ac4310a69 0x96c18f882c8aab)) (q (w 0x2c00681dd012e 0x20d403b85430566 0x32fc2a482ed01b6 0x6bc1448627039a) (w 0x16ac59b85870cf2 0x5da12dc675158a 0x19e433a8ce1162e 0x35c32341779082))) (q (q (w 0x2cdc32b847f0b0e 0x15bc0d1825b0a92 0x19d42aa82f50336 0xa240e682ed05ee) (w 0x5da06bc0c91082 0x15e405f80990806 0x210406480d71286 0x29ec17882f50362)) (q (w 0x2b1206bc5550192 0x15ac42086750ce2 0xeb2064c0c901ae 0x2ec206bc6b10286) (w 0x15ca0bbc36b0c66 0x50c0bb425b94f6 0x25b437b82d9106a 0xe843a487430e22))))) (q (q (q (q (w 0xdaa0bbc1bf0d26 0x20ec155834f0eaa 0x940ee42ab9066 0xcec53d8a44863f) (w 0x35a1d6c4310856 0x20d4418807718d2 0x96a06bc4bd09c2 0x19fc06b825b973a)) (q (w 0xa4c13182f70cf6 0x35e064862d075a 0xeb406b850f04b5 0x2ec206bc0c90c5a) (w 0x1d0c37b882f1366 0x20d4419883b0da2 0x68c2018c6908e6 0x15d466b8a570ae6))) (q (q (w 0x20ba12dc62d14f6 0xda43aa88f518fe 0x1dc419883b069e 0x143c41a8c870b56) (w 0x96c25e84eb09c2 0xbdc05580d712b6 0x324316867b0b16 0x295a06bc2ed105a)) (q (w 0x256c437850f14f6 0x232404b825e84b7 0xaac41a43ad83ba 0x19cc2d5845300ee) (w 0xee428b843f0902 0xbb41d6800902ba 0x15cc0cd81a3068a 0x19fc53d857519ae)))) (q (q (q (w 0x256c17b82f50cf6 0x57606b828304b6 0xa0c68e86710c45 0xf1454a85328557) (w 0x13ac17682ab03ba 0xbd433d867f02ba 0x33120aec0d70506 0x29d422984b50196)) (q (w 0x24ac5898a7b190e 0x5742df85a303a6 0x35c141895b04b6 0x18b433d82f70b16) (w 0x3466240cb8192 0x75404b8b1301af 0x17fc12c825d0b16 0xbdc0d88cbf0902))) (q (q (w 0x10d453a82f1162e 0x21bc31483d3190e 0x256c2df82f519a6 0x96e102868082bb) (w 0x774012825d168a 0x3262155ccc902ba 0x3324155825904b6 0x964482825c84b7)) (q (w 0x17fc10486230557 0x18b40ae825b168a 0x20ba0aec0cb0192 0x1dc41d883302ee) (w 0xbdc634810f05b6 0xe541db8009001a 0x100c21a84250856 0x17fc3138cd31986)))))) (q (q (q (q (q (w 0x20b406580c90c5a 0x1444be417782ba 0xc9411f8079001a 0x10d42158681035e) (w 0x5dc2a580cb0c4e 0x151a03cc0c90c5a 0x2c7403b8835133e 0x1a045778a790902)) (q (w 0x18b4212861b0ae2 0x8fe17b80cb0192 0x221c43c8c7f109d 0x20dc223854685b7) (w 0xede03b83ad906a 0xedc585827316dd 0xeea139c62d06de 0xffc1fe837101ae))) (q (q (w 0x25402b8ca681af 0x11fc06b8cf714ba 0x9cc52b8bcf0d02 0x20b406580c90c5a) (w 0x25f434040d785ee 0x19c406b800b189a 0xcf40d1823f0c52 0x87c03c8603047a)) (q (w 0x6ac2a581770b16 0x32c064862d035e 0x1e60ae882d12b6 0x3182054c0a9066d) (w 0x11643b286bd0f06 0x111c1f385290636 0x5de41b88151062 0x8fe3b286bd0e81)))) (q (q (q (w 0x32c064819b02ed 0x1522139c83502ef 0x6e21dbccd7039a 0x259c3a2824f074e) (w 0xf9c05441b98d26 0x7d40dc87611062 0x2d14416807918d2 0x2c2c52b840302ba)) (q (w 0x198458b83b708fe 0x10fc17682f10676 0x138425c84b50692 0x32c0d1819b04e6) (w 0x304a054c0c90c5a 0x2054417831b037e 0x20b441883e71076 0x2c5c339861f02ba))) (q (q (w 0x11fc2408b0b05da 0x2c0406c846b08d2 0x32431680cb0336 0x1e20dcc0a901f2) (w 0x162c0d8833b0bd2 0xbb458b821f0592 0x12c417a8b9d06de 0x20d4064862d15f2)) (q (w 0x5dc12080e502ee 0xa0c176815c843f 0x6e410f882d04e7 0xcec6218078843f) (w 0x2e941dd82f10362 0x43c006809507fa 0x2be417a827305da 0x6e405481a30342))))) (q (q (q (q (w 0x20d410f84250196 0x20dc0bb80e502ee 0x96c05540a98196 0x39633e833b0b16) (w 0x35a0bbc0cb106d 0xce46a081cd197e 0x295c33e82f10676 0x66c212890304e6)) (q (w 0x2e7417a81a30342 0x18b405480e509c2 0xbaa06bc0cb0192 0x2054419883d0a52) (w 0x57433e882d18d2 0x10fc585833b0806 0x5dc06b8b1d059a 0x32c0d1819b01ca))) (q (q (w 0x3243168b9d0152 0x1542054c2ed09c2 0x35041d640d79366 0x1dc0648cbf19a6) (w 0x39403c81b081cb 0x20b417a82f10676 0x2a417680cb0336 0xa0c0ae40798342)) (q (w 0x3c203cc2ed00f2 0xb243304027804e 0x1b40be40a9962e 0x32e29c830480db) (w 0x39626684d30e5d 0x16fc33e8073195d 0x107c073816280e7 0x57604483fe81cf)))) (q (q (q (w 0x2b020bbc22d13ed 0xd8a0dccb2d0472 0x1a842618415128e 0x8b6042849c843f) (w 0x110a11cc00d1a65 0xf2c1bf425b83fa 0xc1628f835e84e7 0x29f21b7c7770801)) (q (w 0x111c171437f8c96 0xede47a85b4875b 0x224444a827110a1 0x1d8c2a94271911e) (w 0xf1614f85128773 0x2122215cd0d0ce5 0x11ce35888630942 0xdaa266c447066d))) (q (q (w 0x1e7c20e44d3888e 0x9e6104827889d7 0xfc2289c75706d5 0xc9c132453393d6) (w 0x151e214862684cb 0x13b22a4ca850839 0x25f22a5c925186a 0x147c195455185de)) (q (w 0x15563c9841c8aa7 0x17c434d83e915d9 0x97418f82588aaf 0x140008102863f) (w 0x1606f82b48003 0x67a081c41706c1 0x7a45c8419f89e2 0x105e33e8caf0b16))))))) (q (q (q (q (q (q (w 0x2eda199c5210665 0x6542a5452183aa 0x15863a384148a97 0x2d122b1cbf307fd) (w 0xe6c2a4456596b2 0x159e0d080768a93 0x2104223839b0715 0x15b64198837107a)) (q (w 0x279a2c2c3cd07f1 0x93e126824f1ada 0xcf22c4c5610e59 0x25e45fd417782ee) (w 0x121a2cac4c50642 0xcca2cbc69d0a5e 0x143420a4333828a 0x12322ccc34f0a1b))) (q (q (w 0x10c453d45a58c96 0x1106220831c8863 0xff41ff83830e65 0x105e33c84168707) (w 0x16a658584e10a0d 0x2d400f81350071 0xe4c2d383ff03d2 0x13bc2e2835d0af2)) (q (w 0xe60428122803f 0x178a05ac5291049 0x8f455c45558aaa 0x16ee13d882c8b6f) (w 0x110a2e2c31f1059 0x1a6c20a4443853e 0x9fe13f8c508b9b 0x9ca21bcab7086d)))) (q (q (q (w 0x22bc53b427380b6 0x176653383ee8bab 0x223a24ec4090939 0x2d7441f45db936a) (w 0x29122f1c83d1066 0x179e61a8b310332 0x17a641f8d4b0c29 0x224a2facc6b1071)) (q (w 0x162a045c7e90116 0x17f64f187810766 0x2e8218bc6a1062d 0xfbc3cf87ab034e) (w 0x1f440dc41a7883a 0x180620683a68bff 0x1314301c0fd06d1 0x182e1028b448c0b))) (q (q (w 0xf2c1ff461384ba 0x13ac30c43cb8802 0xbe153802e89d7 0x20f230ac69910ed) (w 0xcaa310c83f0d6e 0x574165432b8986 0x7e20f801e82bb 0x2442165c69d09ed)) (q (w 0x1a8c08144f7866a 0x154e34e85528207 0xdfa0a9c52902a5 0x2d1c583437f8d32) (w 0x7b60f981ec8c67 0x135a0aec00902b9 0x1a7c00e44d78d36 0x70604281c0803b))))) (q (q (q (q (w 0x74221bc343086d 0x1a8405341d18d36 0xd2e34c834a814f 0x69a018c1890061) (w 0x2d140ba41898d42 0x133e34f84ce834f 0x169208cc3350231 0x1a8c28243358d32)) (q (w 0x10de1a284368a0b 0x6221a5c6650695 0xf3c1dd41898cca 0x210c26183168b4b) (w 0x64c0bb43179072 0x18fc258417785de 0x18f618c87a88c73 0x223231fc19b0ae9))) (q (q (w 0x1a643fc46418d32 0x191661e882c8c87 0x194613b8a410679 0x209a329c69910d5) (w 0x165c6b546558d36 0xbb4017465788ae 0x22542ed85d8805f 0x50c18e42ed911e)) (q (w 0x19662fa84868bb3 0x210a32dc02f105d 0x28cc2a9465d9852 0x20dc32e88388cdb) (w 0x1440c2465d8ffa 0x6c20b0c16502c2 0x64c20741659996 0x7640f382b08cdf)))) (q (q (q (w 0x31040f78c5083b3 0x826104831e83cf 0x2e005800d012d 0x210a001c0030cb1) (w 0x2334327c83b0c9e 0xf9c253465987de 0x1a261c084388cef 0x20e2345c8d101d9)) (q (w 0x21432e40038006 0x5860b0817e8cbb 0x15ca348c2ef038d 0xdaa34aca6909be) (w 0x303a34bc2d912d6 0x2f4234fc485115e 0x75e1ad8a2303ae 0x1b1a351c2f3038d))) (q (q (w 0x14a468f46b1830e 0x280c4bd884114b6 0x21441e855707e2 0x31ea35ac83f054e) (w 0x7cc65d86b51232 0x20540d882f503d2 0xc8c19383250502 0x1ad618882fb0482)) (q (w 0x20d403b84c90b31 0x294c21985e68d73 0x179e35a86b08867 0x1ae2358c2f316a1) (w 0x10da35ac7fd010a 0x29b4213842d086a 0x107221bcb311a2e 0x1e454483b7876e)))))) (q (q (q (q (q (w 0x1ae62b98a99079a 0x15dc3ab80790829 0x1dc41a854317f6 0x1ae425e84f309c2) (w 0x15fc418867f106e 0x20f441d8085053e 0x125c1814543905e 0x146440a83e70636)) (q (w 0x20da35cc573186e 0x1dc41a8b1b01ae 0x12f427984e10a1e 0x149206bc62d1076) (w 0xff4131807d0942 0x2a641e681cd00f2 0x2d920e6c83b0ae6 0x2c6c5838543079e))) (q (q (w 0x20bc0e684e101ae 0x1f8206bc0c90682 0x20ec04289b3076e 0xf9c18d84c6839b) (w 0x73433e83419062 0x29ec2d58815106e 0x18b45ce8201186e 0x15cc4a180790192)) (q (w 0x35e41780d714ea 0x1dc28641cd805e 0x20d403c8349005e 0x15dc54484bd09e6) (w 0x2ae45e38a571616 0x7342df8b2d0372 0x6e45a241cd810a 0x16640178076876f)))) (q (q (q (w 0x12f4279883500f2 0x2142b98b0b0aee 0x3221e6c83b1066 0x20d42d58837022a) (w 0x13bc270869f0a6e 0x20ec419883d14ea 0x1ae441841158a32 0x29ec4d988370cf2)) (q (w 0x20f42d585c90b26 0x1f1c41a81431076 0x26541f686bd07d2 0x1e420e88f507e2) (w 0xedc1e681150af2 0x17242d481cd010a 0x7341db83cd158a 0x73606482a6822b))) (q (q (w 0xede2df869f1735 0x19dc3e38995092d 0xf361f383e907e2 0x73433c88310636) (w 0x29ec41b8519010a 0x52c3168c35102a 0x1f1c615809e8a1b 0x20fc6a5869b07d2)) (q (w 0x146404286750a1a 0x852286cc35102a 0x20dc41981c10c5e 0x3312287c83d0d36) (w 0x111c41a84e1192a 0x2bec1b54543887e 0x16ac41a807708ba 0x166604282011656))))) (q (q (q (q (w 0x12f427080770249 0x11a45f58462824b 0xe54092859908fe 0xcdc1af816902da) (w 0xbdc3fe850f0a86 0x2654523875714b6 0x105450186cd0f8e 0x162c26b83e907e2)) (q (w 0x20dc28c8085107a 0x210461a881514f6 0x20fc34d802f0a1a 0x11644ab8782824b) (w 0x82a0b4c31b07ce 0x1124003416d853e 0x1f1c42083f1132a 0x1af453d883707d2))) (q (q (w 0x20fc34d808507da 0x30d440a850d000f 0xe44204125824a 0x14341db88430a32) (w 0x16ac20b4039824a 0xa0c1f487b50cd6 0x82e4218085067a 0x189c2d585ef13e9)) (q (w 0xfa447e450f8c52 0x19f456285ab0a87 0xe4188820b0ade 0xa9c501816d1062) (w 0x210409283b71086 0x214017882f0a1a 0x30d440a8a7b106e 0x46e08d83348073)))) (q (q (q (w 0xe428c80850ade 0x48a092c8411086 0x210c042833d0622 0x20b45b584a082db) (w 0x5b413182830236 0x20ec28c8085024a 0x210442182a70072 0x196441f411b905e)) (q (w 0xa9c01c80850236 0x2aba08dc8411406 0xc8c4c041258342 0x4960d08b59024a) (w 0x20ca08dc02f0235 0x1ccc41a87df176a 0x21425e84e1115e 0xe441d8a7b106e))) (q (q (w 0x32f20b6c11b1082 0x1a6c1f487c714b6 0x2052105c085107e 0xb92003cc35000e) (w 0x2c2441a83ad1ade 0x135c2ef864903ea 0x1c41e8d4b1366 0x1124418820b0622)) (q (w 0x1f1c35e8a47140a 0xfa41f683f10ec6 0x21441f869b0b9a 0x205453d88370a32) (w 0xe441d8841186a 0x300c0e040078236 0x1dc223836b06be 0x35a105c837106a))))))))) (q (q (q (q (q (q (q (q (w 0x4941058507084a 0x26543ab84491062 0xfc420a87c70d7a 0x146404283e907da) (w 0x30d440a8a7b106e 0xbc08d80391082 0xd0433e800702da 0x30d440a8a7b106e)) (q (w 0x35e017882f1082 0x49627089430a0d 0x111c0b485651061 0x35c03c8125106a) (w 0x205453d88370a32 0x46c4208039186a 0x1e003802f105e 0x45608a80d78cea))) (q (q (w 0x16240a541698ade 0x45420184251066 0x2140b48125106a 0xe441d8a7b106e) (w 0x456003862d039a 0x35c1df83e7013d 0x146404283f1132a 0x73461a8a7b106e)) (q (w 0x29a204fc0070c5a 0x27c2128b2513f2 0x1cf204fc1150072 0x45453483d70cea) (w 0x27c003856f0072 0x27e28680068073 0xdaa06bc3a71065 0x4562238459132e)))) (q (q (q (w 0x2c3a092c39b0741 0x129a0a5c34f0afe 0x50c269416983fa 0x221a0b6c8371082) (w 0x223444488790296 0x7360d089248297 0x25841ff805b01e1 0x6c2c9405b9206)) (q (w 0x26e04d80e08037 0xa72070c62d1739 0xf4c56040f181fe 0x351c591420b99a6) (w 0x21942bf8862853b 0xd06654885485cb 0x13da1d0c4c308ad 0x1d1c1d443a783fa))) (q (q (w 0x24e049882c8753 0x2e721ebc19f14f5 0x87a269c4ef0a6a 0x63c22b44f78a3e) (w 0x16ac2da418f8816 0x174c1c789428a1b 0x280c32745358b9e 0x293c60a85748b33)) (q (w 0x16d633c88d28b53 0x284a2e4c75706e5 0x244075462f8046 0x7540e240eb8012) (w 0x7cc5bc464f9476 0x231c2ba46598b46 0x111c1e246778aee 0x117622e883e878b))))) (q (q (q (q (w 0xd1c1c0863916e1 0x2c5c1a38b7512de 0x16fc1058b95139e 0x278c30f85628c73) (w 0x30b22b1c3651766 0x278c4f286df0052 0x1aee1e583468d73 0x1f2a2e5c5cb17a9)) (q (w 0xd9435d410b8216 0x1b0e4aa835e8d77 0x1b1659584550d75 0x25b40b8811d06d5) (w 0xcdc3b2875f0db6 0x19ca08ec4471332 0x5c62ba8ca50916 0x1b4611782350555))) (q (q (w 0x162c2d083f50d11 0x30f418f80b90cf2 0xf4c0d5820516b2 0xbc311862913aa) (w 0x2c02b897c8d13 0x96461e8025012e 0xbc0d78205064a 0x25e0f9893e804b)) (q (w 0xc5a012c0250d12 0x13e44e188411406 0x2104501850283e7 0xc5e33c883d133e) (w 0x356c33c81f31069 0x814155812d026e 0x64c0c38689005e 0x9404b82f70d62)))) (q (q (q (w 0x135433640258d12 0xd9412b836e812f 0x25c3fe412d93c6 0x1a242d588391086) (w 0x964ce8187004a 0x33242df860b063d 0x96344802f004a 0x62e5468b590315)) (q (w 0x25c408864b0a85 0x19e441c8843010a 0x61c2d58b45133a 0x1a240c58025033a) (w 0x27442df82aa812f 0x6740178097040a 0x96344818b004a 0xb2a04bc199086d))) (q (q (w 0x5dc18741998986 0x2aa453a41f3864e 0xc9c6a644378aea 0x249453d84ec89ab) (w 0x14dc5248a7a8a07 0xa0c01245439306 0x182e12889d4804b 0x180a204c4090b2d)) (q (w 0x68433b46038992 0xe0e1c185788cdb 0xdba05dc1ab0175 0x1e12030c40100c2) (w 0x343c1ff46898b7e 0x1682369c62904be 0x1b5656085bf07ea 0x1b6653684191799)))))) (q (q (q (q (q (w 0x35fa139c2730bd9 0x1a1431b45ed8342 0x48e18d81228db7 0x275236ec64b0aad) (w 0x1b86017828313a2 0x36a379c34303ad 0x158452c40db872e 0x2642858a7a872f)) (q (w 0x30e1e880c28a17 0xb061da82c105fd 0xf4614f87110d7a 0x146e28d851d12fd) (w 0xd8e28e840506c5 0x147617a8c4b1931 0x158640780fd10ad 0x2232350c6a10641))) (q (q (w 0xdac22388070992 0x2a5452946f586d2 0x1a74430453f8a7e 0xbaa34ec83d03fa) (w 0x46c5c242eb888e 0x138426f81750cf2 0xe3e1c78ac48237 0x15ac24282ef09ea)) (q (w 0x13d40f681b089eb 0x7b62b5817516b2 0x904338802f082d 0x1b3227ac11b03da) (w 0x195454782d70e0e 0x203c3fa856105ba 0x1ecc017869310ae 0x20f40ff83bd0a82)))) (q (q (q (w 0x7b42798835097a 0x12141a38c1d0236 0x1a6c08d81ed09de 0x18ac0d341ff89ea) (w 0x7fc19e83250b6e 0x46c0f6856b0ce2 0x7b608d81ed05e2 0x21dc45c84a3113d)) (q (w 0x187c20b869910b2 0x69c2018425086a 0x2a34131857705e2 0x7fe120802f035e) (w 0x6c416ec28f13ad 0xaa20bac17516b2 0x7fc0ba82f51a62 0x46e08d883503da))) (q (q (w 0x1fc32082eb1081 0x190c20184310cf2 0x7fc5b985790a32 0x2d640d88c190c2a) (w 0x20f416e8c991286 0xeda0f6c11b16b2 0x42a0ffc5070a16 0x6c4546861f082e)) (q (w 0x141a085cb59005e 0x2a5423f810b1a8e 0x20d42bc85751292 0x46c120894303da) (w 0xbc34d88568217 0x42e08582a88237 0x3240f6c62d0d01 0x194c34d88670a86))))) (q (q (q (q (w 0x42e41e81fd0216 0x1a7416f85651339 0x1e4153410b8216 0x337408582a905bb) (w 0x10b427983908217 0x252c1da42df9176 0x6fc14f82ff0e2e 0x2a3467e81b085d7)) (q (w 0x33740d082f305ee 0x27444eb43918b1a 0x212a1dbc02f05f2 0x205c427815314e6) (w 0x6c45d58543047a 0x32417a883d05d6 0x3374085802f076e 0xbae16283390622))) (q (q (w 0x260a1c8c3911062 0x30941c843b78baa 0x1a6444f4391854e 0xc8c56c8c191a8e) (w 0x1e45464417864a 0xede1db89428863 0x100c1968b1f0c55 0x27ec09288230bde)) (q (w 0xedc438807f02a6 0x1c643a287930862 0x150c14f888705fe 0x1fc443188531132) (w 0x324316858b0156 0xc44085802f00f2 0x90466e8391082e 0x5d419740c9854e)))) (q (q (q (w 0x68c546410b8356 0x6c411e878c82a7 0x5d666e80c902a6 0x54c0d182f50215) (w 0x3260ba8cdd0192 0xbcc44f82eb10d5 0x5d46a3869905ea 0xcf2064c0c9064e)) (q (w 0x3260648cdd05ba 0x3262085c42507f9 0xa9c0648289051e 0x54e13488368193) (w 0x15820bac69b1115 0xaa2134c02f0d36 0x1a6c43340c98192 0xd3c223869685bb))) (q (q (w 0x5c2175c69301fa 0xb6c1b485ab097a 0x260c47a87570a7e 0xbac16c870d0e1e) (w 0x19ec34981bf069e 0x3f406486751082 0xcda0b8c02f106a 0x146441182a5047e)) (q (w 0x26ac2698983186a 0x116440d423f910e 0x260c3b185190a7e 0xb64436870f088e) (w 0xa7c11f81bf02e2 0x210433d869301fa 0x5c641a80c90cea 0xc6c4cc811f0239))))))) (q (q (q (q (q (q (w 0x14fc40b8145022a 0x214c4c1834f0a32 0x19ec0b8884b109e 0x20d406486751082) (w 0x32433e8831005e 0x2e7c5cd8982822b 0x47606486750b7e 0x10944a18b1b14e9)) (q (w 0x45608e80c9022a 0x250c4a482cd0ae9 0x19ec08e811509c2 0x9cc01e41158192) (w 0x12c4117823b0b36 0xb3c143847f067a 0x69c2e880c3068e 0x8044b180e715be))) (q (q (w 0x15d454c857905ea 0x5140ba403d89c2 0xcf44ac83110602 0xb5414386550e12) (w 0x2b7c21d81a7186a 0x1a4c2ba8a990af2 0x39e420811b053e 0x46a08ec1450ca9)) (q (w 0x4743934171878a 0x15d40738519149e 0x39e0ba811b1082 0x5d407384bd02e1) (w 0xb7401e883504d2 0x19ec33a8841022a 0xf63fe80c90cfa 0xa9c01e80790551)))) (q (q (q (w 0x3260d084ec807b 0x337401e82f7054d 0x13845fd8834807b 0x62c64840e7897a) (w 0xa0c1544115867a 0xc7a08dc03d105a 0xcf417a8b45046a 0xaa408d82a7005e)) (q (w 0x337208dc03d105a 0xaa408d807980f2 0x8bc5a2411b854e 0xa0c08d82a7067a) (w 0xaa403c803d105a 0x1a0c23c403d854e 0x10743c985dd0faa 0x1e601e839b010a))) (q (q (w 0xd4c378837b072d 0x155410186ed0dd6 0xf41f786f70736 0x5ec65888088237) (w 0x6bc0a8832901de 0x4743588068823b 0x6e405b411d830e 0x5c665a809e816f)) (q (w 0x71a0bac09f1325 0x14740e3418b8bce 0x6020d3c5591a76 0xf420a406f80de) (w 0x8fe01e84ea8407 0xf4223864b08f1 0x149c2fc848c84d3 0x14f46ab4273807a))))) (q (q (q (q (w 0xa1c63442a58762 0xaa63238840854f 0xad2166c62d0b15 0x18b423442b58c5a) (w 0xb6e01e8320859f 0x19aa16ec03d0cd1 0x115442042eb807a 0xc8631684628603)) (q (w 0x11aa194c62d08cd 0x118442043378c5a 0xdee01e861686d3 0xd821c8c03d0d1d) (w 0x18b432f4361807a 0xf1601e8618876f 0xeba20ac62d1495 0xf41f143af807a))) (q (q (w 0x105e3168b6e87c7 0xfaa1f4c03d07d1 0xf41f643eb807a 0xfbe01e83ee87db) (w 0x10721f8c03d07e1 0xf4224441d807a 0x112601e844a8863 0x2e1a225c62d15bd)) (q (w 0xf43ef44558c5a 0x113e01e844e88c3 0x38a22bc03d08ad 0xf404640e38c5a) (w 0x8063168200811b 0x11b2231c03d19a9 0xf42434467807a 0x11ae3168b4288d3)))) (q (q (q (w 0x29f2121c62d0485 0xf424b446d807a 0x121601e849888f3 0x1282243c03d093d) (w 0xf4252448d807a 0x126601e84a6892f 0xd2a24fc03d098d 0x18b4057434b8c5a)) (q (w 0x128601e84fe815f 0x1402251c62d1741 0xf461544a5807a 0x59e3168166894f) (w 0x2102151c2a31081 0xf408c40998132 0xb8e01e82e28233 0x2a20e0c03d0381))) (q (q (w 0xf41d640a98c5a 0x11ce01e8472875b 0x1982138c62d04e1 0xf422144c78c5a) (w 0x134e01e85948887 0x1522275c03d0aa9 0x18b42b644ed807a 0x13d601e858889e7)) (q (w 0x2102195c03d0655 0xf432b44ff8bfe 0x149e01e85e88a03 0xbb22a4c62d17d1) (w 0x14ca176c03d0c5a 0x18b42fe4533807a 0x158601e863c8aab 0x1ad20c4c62d0311)))))) (q (q (q (q (q (w 0xf42874565807a 0xf3601e83cc8a1f 0x1a12dc03d04b5 0xf400140078c5a) (w 0x5b6316816c8007 0x16620b4c03d02d1 0xf418b456b807a 0x15b63628840862f)) (q (w 0x2102002c62d0009 0xf40c745898c72 0x32e31680ca831f 0x21021d0c03d0741) (w 0xf41cb40db81b6 0x142e2858840872f 0xd8a061c62d0185 0x2dc420403d807a))) (q (q (w 0xd8e1eb8992816f 0x116a167c7b9059d 0xa0c08a43d78afe 0x116e0d589d6822b) (w 0x21429483b90405 0x162e32582ea8773 0x14a418d84790605 0x1745cc4145828a)) (q (w 0x11e65ca8b168607 0x11c620e857f08e1 0x1656042887110e6 0x1e4c27682230bbd) (w 0x17bc111c085083a 0x313c4ea459983ea 0x2401782831192 0x86c10b86070b37)))) (q (q (q (w 0x8cc2f285990cfe 0x17bc0fa85e50b2a 0x16662f2883c8b2b 0xb9c24a45958b2a) (w 0x73c12f8cbf0c3a 0x16416681d3127a 0x73e2f28233042e 0x1a22077c0ef0305)) (q (w 0x168a0e9ca4d04a2 0xbac42c42518c16 0x1c4446683b518c6 0xbaa173c3ed07de) (w 0x21ac1f7864b119a 0x23240d9808505ce 0x74c12885ab0c3a 0x16541668607039e))) (q (q (w 0x73e2f28233042e 0x60a173c08509d9 0x13b442f40f581ea 0x1294421449590b6) (w 0x12841158573097a 0xbbc0c38abf017a 0x251c3c985e1067a 0x21465f8203083a)) (q (w 0x168c2d585c30c3a 0x17bc05581d91272 0x16642ca82cd03ea 0x19fc02c80530012) (w 0xf4c55c820f0612 0x17940e786070c12 0x21410140538466 0x14e017805280b3))))) (q (q (q (q (w 0x162c43b84ed1119 0x7d42f783ef119a 0x16ac0e9867f0b32 0x1654166821904a2) (w 0x1794029821b0c0e 0x2192029c0850466 0x13b440d40bd892a 0x2d629480b5039f)) (q (w 0x8ae22c8c7506bd 0x1f1c25381cf1049 0xaa421f822b0eb6 0x1b8405a88c90b3a) (w 0x2f42cd828305de 0x21430381f50bde 0x18241a2892715ea 0x2ae416383030586))) (q (q (w 0x332c65f82c50436 0x19c2f28233042e 0x21c24c40b580a6 0x2d442f881f0636) (w 0x32fc16282c70606 0x2ae410b81f51996 0x2bd411985e50436 0x8cc5a2805300ce)) (q (w 0x20ec4d8859280a7 0xd24042841d11ea 0xff412989d50b56 0x48410d80670432) (w 0xd141e7836d0836 0x179402982330c12 0x66425e80b0816b 0xc5c3db876d05ba)))) (q (q (q (w 0x280c40a88350a52 0x3bc08e883700ce 0x74c1588843197e 0xb342d580b5025a) (w 0x19fc033830913aa 0x23c129800f061a 0xff457e821b0432 0x106c1e783db0242)) (q (w 0x8cc2f28ab90c12 0x1794119860700a6 0x20e4478837a80a7 0x26c467540b1907e) (w 0x31ba05ac83b107a 0x7bc05d40bd8b5a 0x3be14f83408177 0x21944318cb91091))) (q (q (w 0x48614f83e2823b 0x48a096c29f04b5 0x15f448041998a5e 0x73e1cb82150692) (w 0x7be0cd8d150c7d 0x30d42a0841f1a2d 0x15d20f7c19b03de 0x16a40f8421595fe)) (q (w 0x14e404c41f18336 0x8662788c34842f 0x1ba210dc51f08d1 0x81418f422b840e) (w 0x5c16942338356 0x130c267401785aa 0x28e051891e84a3 0xb02158cd3b1071)))))))) (q (q (q (q (q (q (q (w 0x11fc19042c1853e 0xc0e223853285ab 0xfc2184c5290999 0x11c218bca5b12f6) (w 0x1dc07343218be2 0xd06193833c81cf 0x196a1afc5ed00d1 0xf3e07d883b091a)) (q (w 0xfea1e9c6c306c1 0x15b21edc089121a 0x19da22cc555073a 0x144c10144958a72) (w 0x1b60c8806c8933 0x8c01585110801 0x64601780d9022e 0x1172266c68505fd))) (q (q (w 0x20f43f2883f1982 0x10045c683ba89db 0x2423283450046 0x45c0158191066e) (w 0xf4a0c8c02f01b2 0x18bc2008403072a 0x1452015c0230056 0x31ac015433781b2)) (q (w 0x43c0e38839106e 0xae06c802f087e 0x86a1e9c19302f9 0x3c1d983f90806) (w 0x144e0428839106e 0x100402b804f07a5 0x144c400800f0766 0x120c06c802b020e)))) (q (q (q (w 0x12bc5c6841708fe 0x22ca015c1910956 0x21821d9c19101b2 0xb6414f885f060a) (w 0x80c1f687630e22 0x278c416883b037e 0x19f45bd85eb176e 0x8c2008395010a)) (q (w 0x20bc06c83b3021e 0x105c1a28c27005e 0x6445c684ab095e 0xac5dc80f9087e) (w 0x2c2011c191095e 0x19ec011402b81f6 0xc1606c88d88047 0x10021a2c5ab0ad1))) (q (q (w 0xece0c884af060a 0x15fc0df83451085 0x3ec41d8715047e 0x1f9441c883f11e2) (w 0xfa43cc882f107a 0xf6c61f882d13ca 0x2141b683b30012 0x12ac017843f01f2)) (q (w 0x350c1668453095e 0xd1628880230322 0xb5a1d9cc6b09ad 0x100428a882d037e) (w 0x20dc21f8ab1072a 0x20ec04283ed0e22 0x64425780d901f2 0x20e4017882f068a))))) (q (q (q (q (w 0x9c1ce86ba87b7 0x12bc255805b184e 0x6cc60683ec804f 0x107220bc08508b2) (w 0x20b40d9824d12ce 0x169c2d5823e88b3 0x145441680fb08b2 0x20fc013841700fa)) (q (w 0x2141808a23121a 0xbc41780d901f2 0x12bc255805b0806 0x1172013c19107b6) (w 0x100c41e823f810a 0xc042b186e88603 0x16ac4f2851500c2 0x278c2d087390052))) (q (q (w 0xf6c02d8027059a 0x12bc255802f01b2 0x8e1a280230322 0xcdc1b781b707fd) (w 0x9e0118191095e 0x114c0b1806307f5 0xfec39483ba8053 0x3ec00e884280b7)) (q (w 0x2a0c00ec83b107e 0x106424083bb0f02 0x107c2138163084a 0x20b4014805b0806) (w 0x36401388d9010a 0x8c0c884af0956 0x10042f58260804f 0x16e5bd89e28053)))) (q (q (q (w 0x20b402d8b090039 0x58c21284810052 0xf2c201841f084e 0xc1451783ff0802) (w 0x12bc0428c27004e 0x58a00ec0230322 0x684336857908fe 0xbc00e8009021e)) (q (w 0x644255802301b2 0x8e1948af4803b 0x312c49f402788ca 0xc9c0bb85508053) (w 0x290c103896480b7 0x74004802f1656 0x137448340638122 0x18e0488063095a))) (q (q (w 0x21aa06cc0b50239 0xa7c17b8867135e 0x20ec41781bf05b2 0xbc1f786f71296) (w 0xa2402b843c82ef 0x8dc143817b030a 0x64c19e812b12ca 0x2e342c382a880af)) (q (w 0x5de01782b302ee 0x43c0f7884d00ad 0x15e0178009022e 0xd1c24580f307a5) (w 0x12c41a4835b02ee 0x2cac042802f00b6 0xa6179802880b7 0xeac02f80f900b5)))))) (q (q (q (q (q (w 0x43c031882d00aa 0x2408b801d00ae 0x21340bd405b805e 0x16c379834701e6) (w 0x15c02f83ab00aa 0x2408b810f0326 0x24087812f005e 0x2a4c4b24055805e)) (q (w 0xbc004810f0326 0xbc004810f0256 0x31a407d8d2280af 0xa7c418405b905a) (w 0x4ac0b0809907c6 0x21340c9808501f2 0x15402b815702aa 0xbc0048117021e))) (q (q (w 0x20b202ac02f105e 0x2fc4b240578d8e 0x2fe33781b080c7 0x3a2079c0551165) (w 0xc4c35640e98512 0x50409e84850d4a 0x6d40de812d053e 0x4be07e82d68257)) (q (w 0x31da09eca8d02c9 0x6cc1a485910b56 0x1ff40978603094a 0x80c3ab83ed0e22) (w 0x1dc269412f810a 0x4ba0a0c7fd106a 0x1ae332883500d6 0x19f408a88f10b2d)))) (q (q (q (w 0x62c41c8815034a 0x1b544788140825f 0x19fc18f8837192a 0x19f45a282cd040a) (w 0x544656806705ea 0xbc042818b025e 0x4be04785151072 0x23c409782810c25)) (q (w 0x20dc012821b0496 0x20e4042867d0cfe 0x4be41882f70316 0xa720a0c4a918a5) (w 0x4f20abccd305e2 0x746ad4161881e 0x2f245ca801d9656 0x5de270801c82cb))) (q (q (w 0x62e00e88af12c1 0x8220c8c5390af5 0xafc18142038356 0xdd416e42098576) (w 0xfba130c5b30b26 0x130c3504287810a 0x2141d08842853b 0xaee26282da8553)) (q (w 0x157428d8375072d 0x13a405742bf810a 0x15fc4504301803a 0x279421f8b68860b) (w 0x85410c86768627 0x41425a4195832a 0x936042824c8433 0xb4a16bc08505ad))))) (q (q (q (q (w 0x21416c42d3810a 0xcde04283ae85b3 0xf8a1a2c08507b9 0x2141f4435b810a) (w 0xe5e04283ea86eb 0xfb21d5c0850e6d 0x2141f843af810a 0xf6e042841c87a7)) (q (w 0x115a1eec08508c1 0x21404643e3810a 0xfa60428462811b 0x11a21f5c08508cd) (w 0x21424943ed810a 0xfc6042849687df 0x133a1a5c0850695 0x21426b4417810a))) (q (q (w 0x107604284a48833 0xb8a20fc0850a09 0x2141d642e3810a 0x87e042821e875b) (w 0xcd2127c085049d 0x2142ab4335810a 0x115e04284ea884f 0x165a22cc0850b99)) (q (w 0x21427a445d810a 0x118e042850088c3 0x14ca176c08505d9 0x2140c44465810a) (w 0xf3604283cc8313 0x13da078c08501e1 0x2140c74467810a 0x10260428408831f)))) (q (q (q (w 0x9ca234c0850939 0x21408d4273810a 0x9a604282688237 0x1b721d0c0850741) (w 0x2142764481810a 0x66604281988927 0xc82128c08504a1 0x2140e74321810a)) (q (w 0xece04283b2839f 0x1262091c0850245 0x2140904497810a 0x86e042821a8243) (w 0x11c218bc085062d 0x21435f4471810a 0x5e04280168933 0x822181c0850605))) (q (q (w 0x3402a4085810a 0x826017856680ab 0x260a159c02f0565 0xbcc05f449d8a7e) (w 0x7660ec81de817f 0x49a053c60d014d 0x15245664127805e 0xd740ae41df803a)) (q (w 0x12ae1f68838894b 0x1a9a116c4030459 0x93a256c3b10012 0x290a127c07d0112) (w 0xec43c0800900ba 0x166a02ec02f0122 0xbc52182070cf6 0x24400483b10f02))))))) (q (q (q (q (w 0xec4140843c840f 0x16bc5d644af8122 0x230445f837b078a 0x1a441f682db08ee) (w 0x261c17788390572 0x1e6402c894704c6 0x50448680e306ea 0x81c257851708a6)) (q (w 0x100c4588c3f0012 0x1743c08af507fa 0x145a0a0c0910762 0x22c453d816308a6) (w 0x81e1d8809107fa 0x50446481e903b9 0x1e04004805d040e 0x17601780910762))) (q (q (w 0xa0c1ba87990c41 0x100c33d823904c6 0x5061d8809107fa 0x22c453d8d7b02c5) (w 0x2441d8814107fa 0x2a340b0832e83bb 0xb820f4c2810d8e 0x7740f486a30d22)) (q (w 0x19fc33d81870ca2 0x9c28b41dd8122 0xff400689c7087a 0x1741d88091040f) (w 0x67423142398282 0xa0411581e9032e 0xff420188390472 0x2441d8867f0cf6)))) (q (w 0x125a0eec1dd00ba 0x19b428b8077087e 0xd2445881dd14f6 0x2441d88141187e) (w 0x176017805d106a 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1252047977019793419),(1,1008926175512887328),(2,950359589014364275),(3,123709890822259),(5,113259563843727),(11,93702598165046504173453352),(13,7261360160768925175141195976376392),(14,127008090284239),(15,1121523315909451977),(17,986405980367118482),(18,8892384608998661677147),(19,117661972979858),(20,10537345169),(21,13577884625315765780527),(23,183),(24,5679292591859628260814357327429649),(25,886437913989574825051809439842),(28,132506252452040),(30,12986944727089064566861),(31,4169446089253156413457),(32,16107659373),(41,1941675),(42,10537328779),(43,103364831617070),(44,428),(45,91282754872015458261123216),(46,1080984320985129099),(48,8634058125027579355278),(49,132501889851545),(50,1630365194696343594),(51,1532018),(52,85772108693537),(53,117657945710647),(54,66496713050082214595928203),(55,66497856833787026402918539),(56,4169446096402129739835),(57,1121528813870080169),(59,117659959230487),(60,4243233075995502854223),(65,2877773149089082458118),(66,517963990765641781),(67,119857236893723),(69,1080987069696835665),(70,69823804902845404135481366),(73,113809051148334),(75,123709487816849),(76,995415378846400626),(77,529901812135089093925043077267),(79,15101305032),(81,747748125482682656079890096145),(83,911194596387694629045058412592),(84,9187564043225643245683),(85,75264524655623515695136942),(87,74962256293718162583183475),(88,13577884625315765780528),(89,96768433111086),(90,109416420787241579843117103),(91,75264524642104469267742834),(93,1053970418393014441),(94,108203325485551235583762470),(95,98967791837337),(97,75264487703576477149823091),(100,132506252443801),(101,8523409193480435769459),(103,990912320115400731),(104,10805313552),(107,1504315530608689166),(108,60154828491331009030103366205283565615),(109,1035949424625729650),(112,1121528812863561843),(113,75264487744112722489966707),(114,1837521980254421017),(115,6937200646598519608488126743208027),(116,132505111470253),(117,8486434621845811880075),(118,65289927079803932852248712),(119,70730646769448073858342963),(120,11437373171306787553299),(121,968360241816330386),(122,66498779238556251163148428),(123,534854175943384603354314457224),(125,131951059410991),(129,12987016787981905428497),(132,12617777201),(133,1085491219147604110),(134,129205167022126),(136,8486322022506594091054),(137,12618009843415447429145),(138,1085496165607530656),(140,463901001343385614),(141,1193230080741448620356065272052773300587347978),(142,7261682063565781206096727329161263),(144,63225878470678),(145,544998783004925981),(146,12322906976431257542670),(147,9150422826858390454424),(148,127005338452137),(149,34760565182894980355907613),(150,4243233054552609906714),(151,136904231477306),(158,8633913992795529773216),(159,127005002899502),(161,126457662332999),(162,114860719424477891580616733),(165,59487983428382150590640564383324520527),(167,933994),(169,104580717454789898616406075),(171,1121528814206009575),(174,936862535235518603),(176,8633913992795529674909),(177,123709286916303),(178,1121528813870309583),(179,8043748803866770071667),(180,481918149437284378),(181,1396179110363324438),(182,103371644061222677013782550),(184,123709890969756),(185,9187564045424129376432),(186,123708481151121),(187,1121523315909517519),(188,121508719665298),(196,4868357730333334294849182335647792),(197,1040453024387555530),(198,96768164479022),(199,436897547668365329),(200,8302021240248908120221),(202,123708950945945),(204,544998783340470301),(207,123708548259985),(211,136899399000097),(212,222104838832168),(214,1085481323207401670),(219,8302021239699354034383),(220,1121528813870252205),(221,72846414644858892733243558),(224,1053962173397303378),(225,114861530387666091794726992),(226,74962256293718159898493070),(227,123155504037921),(228,933978),(230,132506252288153),(231,60152597441130190565434280254116593743),(232,15200837754806638182480),(233,75264524655623515695079595),(235,8892299034010014261387),(236,8892384585908045013126),(237,995415928132460742),(239,69823509831548701609443443),(241,136904231223329),(243,1040455770481967273),(246,128657491705971),(247,123709488226461),(248,136904298848413),(249,842270997390508185),(255,5050916746418433275954568686584008),(256,1121523865396904051),(257,8671005642625155195053),(259,39881383675581116537496977371904983179),(260,123709420740631),(261,1121528813870227632),(262,1080992568462647392),(264,109411956121219791879364655),(265,11745337497),(266,1013428677307007133),(267,8302030246898272804978),(268,972895731106128019),(269,53332421509152),(271,544988887400505424),(272,13356523701925722153039),(273,69521277926230652866912298),(277,932341891634405515),(278,114906549280816),(280,123709555286161),(281,8486344547104082747565),(282,1121528813870096557),(287,131948576833616),(289,4746653367379271061063124677689391),(291,100949475365906288218857486),(292,8043428996612623147089),(293,131955220553809),(294,1360113478899384334),(295,6125881982251459687814499043500070),(296,544997684231807063),(298,1008909682369298465),(301,481917599077490714),(304,113652235457531251960594505),(306,102816082534545),(308,544998783407841367),(312,38884584385569777319013246389786730543),(313,63779258458189),(316,1058442131310518414),(319,1085494515534741673),(323,420),(325,132503232192657),(328,14020070494803673833564),(334,12987052816778589241376),(337,8302003222002040750194),(338,8080619774019407945867),(339,927838841627598863),(340,1116946039740956704),(341,8597218666330316988586),(343,118211593576471),(344,123155772538913),(345,12483715218),(346,819754100241612915),(347,1040450275608043655),(349,12986944724889504055321),(350,1040455773166362759),(351,117269752542751101043810383),(352,777520042916281053504187359287),(357,1585320401054203933),(358,15705333875),(359,594279228978066643760893263987),(361,170427993702438),(362,995415378779332723),(363,170427993604118),(364,1396146124410372118),(366,1693419988130267224),(367,616562149463684912947823517836),(368,810744151469572235),(369,50583642456090),(370,8634112156672665083962),(371,486447589735653418),(372,128657490829387),(373,206716307144808),(374,70730646958599258543751206),(383,1414163272303001642),(384,72544072590571531473723507),(385,522480784801194034),(386,8855491060922825105507),(388,12765664862997775097882),(393,61481480574048798025138995563043119154),(395,62129588371516),(398,1540279456911474758),(399,8486322025807343861928),(400,517976086736068650),(404,963886882650996851),(405,12987052816778924843040),(408,1414162722278776874),(409,12765583798203610259485),(410,66528171884636),(411,53332488683552),(415,53332421574688),(416,102816149667997),(418,8121114712),(421,1080990362527227992),(422,8523413693231168536710),(424,103375480398456633684475911),(427,13208413748962376736809),(428,827042477460455760500823244872),(429,3691397142),(431,8301971694052447485985),(432,1585320401323032608),(433,123709756219537),(436,118211661160562),(437,1540278906820018198),(438,1085484072322023622),(439,8634058125027579117706),(441,1540279456911474710),(442,413),(445,1657386792527724592),(447,1693419988063019033),(449,8302030243050049241230),(453,1558295504352788506),(455,8892384607351407771849),(456,208914457788476),(459,8121122904),(460,5030617005654120920731282910216344),(462,127007620407462),(464,544988887064903712),(465,544755279439118145865691332752),(466,32039633624114613744893962),(467,91277847448039477437923375),(468,1932087675817869326),(469,508960090381549647),(470,517964540790104090),(471,432),(473,981848498025357409),(474,1396179110363324454),(475,136355884990579),(476,481935193209544730),(479,12766200854575686836250),(480,1630361895557636173),(481,70729023428980979902038154),(484,12987016787981636993041),(485,113813212414094),(486,5755866086741151023163),(487,1080990364070174734),(488,130872714015390714659561527),(489,416),(491,109412029908202684592807978),(493,424),(494,4243215057748501389391),(497,53332220182560),(499,85768014356507),(500,481935193277063182),(501,517972787932479526),(502,53332488618016),(503,508965587066945553),(504,436899196801646618),(505,34759827421229969580310534),(516,508960089508675613),(519,96218878574749),(522,1103499570611110003),(523,66528037625944),(524,63779258589276),(526,8121024600),(527,508960090113040416),(528,1085496166949920910),(529,1085487920612253835),(531,63779258589244),(533,75264635318065312367788238),(534,123709286916241),(536,114860719424482289627127837),(537,1121520013012082833),(539,1121520017038639249),(542,72543814313632103021019278),(544,6936809416135599331503817682403334),(545,517946396431958042),(548,486438792501616669),(549,136903225057395),(551,3383355),(552,12987052816778924785689),(554,981902930294153331),(555,58830449360938),(556,3506289),(557,132506856063145),(558,53331682918429),(560,3948067152569081397327),(561,7895909108658951815200),(562,63779392602162),(563,544988887333396560),(564,508965588275159088),(565,1080930438875078768),(566,1693419988130127897),(568,517973337956999210),(569,747786514375157185341655736334),(570,132506722099345),(572,9187577559523090161868),(576,544998784414605372),(578,481918149437308975),(579,3579078221850168524829),(580,1585355589789032545),(582,463901001410535438),(585,1080992568462934120),(586,8302021235297884545177),(587,47834259308566),(588,11142315338119445266446),(589,96768432914478),(590,1121528813467205789),(591,517946946456313882),(592,871584749101432061770966245408),(593,916150591327488634579128811570),(594,8523332624589249691787),(595,1711427238203187229),(597,123151476981792),(598,8486488679886424752267),(601,7933045819780329840787),(611,134704335847539),(614,11585082259373344309290),(618,132503701790865),(626,12322934001327489499150),(633,104580717454789895864901658),(637,12987016787981838319633),(639,9187564043226246914162),(641,1085491219952566425),(643,69521536658088626178605256),(645,8302030246898474532978),(646,1612416773058781282),(647,8892267489015641309276),(654,16711393425),(656,1040445325121503367),(658,16174686254),(659,1657456619972001840),(661,224306882388040),(664,1121528813937033376),(666,74961998034796980729086112),(669,66196547657538609962229900),(670,121510733349021),(673,1121528813467689120),(674,123160135155868),(675,1085497266461343889),(677,132506251927705),(678,12987016787981905813536),(679,12987052816778052313120),(681,1585320401255989280),(685,113809252540462),(688,1711431637256331309),(690,7896026202250874249295),(693,1693489814769131633),(706,995409880751382726),(708,9187564043225575850098),(709,206716307136616),(722,1067481769178652810),(730,1859771),(733,132503030833198),(738,8486322025807008301102),(739,1121523315976298665),(740,1932092624492707862),(741,136905372598441),(746,132505983983792),(748,12618608887587232473170),(749,8634112177563386011744),(753,13577884630817484636257),(755,102816082436129),(758,123709018439833),(762,15034171485),(765,1409144),(768,12322933991431280402446),(770,12618009843414642122777),(786,1085495067505197165),(793,8486466158589753491595),(799,123709823844509),(802,1085462629361762350),(807,9150666051479267565703),(808,96218878574734),(812,1117024664487215270),(814,1117015867521171488),(817,88518270001231),(822,123709823770777),(823,96218878550169),(837,64987289796530653948436616),(838,1711431636585504828),(842,614091105974079552172769075408),(847,1085495068377948360),(852,111829918476942290041921591),(853,1085491219214500000),(855,222652312666118),(856,102816149667993),(857,224853617901608),(859,1657386792460615728),(860,69823804979453883109982376),(862,3547451),(864,216057524879400),(867,103365838373009),(868,102815948341393),(869,3318039),(871,3514649),(872,616566985941785177053134708909),(873,72845455409661261185933454),(874,75264524642109966758838415),(875,3318043),(876,8670983143871089336518),(877,13651108588432176685106),(879,819750800968704143),(881,3187015),(882,9150670557827942441133),(883,3350823),(886,17531121683048928624328710),(887,222657614946376),(890,846825948315481241548315213846),(891,3449191),(894,3547439),(898,222656742391880),(904,3547447),(906,111225640025575111036100625),(911,1711431637323751453),(919,224306009833544),(921,121510599155912),(922,74962293200719307437859016),(924,972895730300936330),(931,3514703),(934,132506722107537),(939,3514711),(945,3514715),(957,517290349550164463064450039035320150122540),(960,1040449725315760270),(964,1396146124410445865),(965,198465338834984),(969,3481963),(975,3481969),(979,1040449725315334286),(981,3449203),(985,16174710961),(997,8486475169637500305608),(999,1013428677307007121),(1008,8634058125577939419334),(1017,72846267097939996992471174),(1023,9150548930945954291766),(1024,123155772473377),(1062,12684861593),(1111,14832836817),(1112,113813011112078),(1119,9150621011629736509529),(1120,9150666047626010296409),(1124,96768768655499),(1125,136349643186265),(1126,3449209),(1128,119311441690777),(1143,797232252337733780),(1144,131951059804241),(1145,3099395317540793450536),(1146,3481959),(1158,116562259992721),(1161,981870491076845706),(1165,10805780576),(1168,11142671185715952746510),(1172,1711434386102509621),(1180,8523413684433464967302),(1185,1085491219751624864),(1186,12765583798204147130397),(1187,3514721),(1189,3449143),(1192,120407060603014),(1193,102814874558598),(1199,1013431426891784399),(1200,1040449725382910154),(1202,1409177),(1206,3449175),(1211,136345952133207),(1214,56826413423925238221193362),(1217,1121528813467697312),(1220,842269349062525062),(1226,3416411),(1240,128650578813027),(1249,123159933321309),(1250,8892371093803075444872),(1256,136351657074840),(1258,1085496168627437740),(1262,8080646800016091431062),(1263,113809252556943),(1265,1040455773166624934),(1266,69823804979453883109982342),(1278,1918659564040838266886),(1279,32340684347767820887670790),(1280,1693419988130209817),(1281,16643956851),(1282,3416435),(1283,11585037196439035723823),(1284,1121520017106231513),(1285,977399330801049742),(1286,1630414672786972770),(1287,1044962121573064870),(1290,1666398390298755122),(1295,93469629595694),(1297,132505379938511),(1300,13208332681418425950255),(1309,127008760782983),(1312,103915594293390),(1315,3416427),(1318,1121528813870399654),(1320,34457559077345613054541842),(1321,1121520016233332893),(1322,1013430327178813600),(1323,1085491220020134095),(1325,1711429987989159996),(1329,123709823770769),(1334,123709622509772),(1341,123709890977992),(1350,12148146336),(1352,17833685210871661313736710),(1354,132506252378321),(1358,123709823721632),(1361,12081004711),(1364,123709823754385),(1369,1121520016703504534),(1374,1630365194696540234),(1376,1121528813870252208),(1377,8486511180284925698087),(1378,1085496168627806416),(1382,1040449725517127830),(1383,1558298803491651610),(1385,114363102093451),(1389,13577312604388730871887),(1402,1794162),(1416,12013895848),(1425,132503232192680),(1427,3911169165215450349574),(1431,4206317070394803175430),(1433,127558852591655),(1442,2039980),(1444,72542411847602314250936334),(1447,1666395090622799925),(1449,846775697267753105),(1451,32947176566074573828030504),(1452,132503701921952),(1455,75264524642109967228846280),(1461,1085491219280551951),(1465,132503768924305),(1468,9150666051479267508390),(1473,132502963200081),(1474,1085491220020125856),(1478,1925234),(1480,8560329705972183711912),(1481,792727003308638254),(1482,136903762043084),(1491,132502963167313),(1493,12684951709),(1497,1044962122311327951),(1498,8486479672687237652682),(1499,932341341542989959),(1507,1085496168627699915),(1515,9187491979584358441120),(1523,13355924648406880313355),(1526,1040449725315375251),(1531,1067467474789310662),(1534,842269349196734606),(1538,83568722632727),(1548,12685107368),(1549,8265136755452319170704),(1562,123709890822301),(1565,1049465171377447046),(1567,932356186829086859),(1571,614086269680446730454357508248),(1577,1035947225669755014),(1580,119859250946183),(1581,85771571437601),(1583,13651113095330943262770),(1586,79170139185167),(1588,113259361722383),(1589,14630527069),(1596,126447528566823),(1598,65289410570967669760229511),(1606,111829881506892948957519927),(1607,15975961310911032246286),(1608,1085496168627544240),(1609,8301958174457740894356),(1612,16711516328),(1615,1013429776415981724),(1617,1824007880823758854),(1619,56826413423925238221193367),(1621,1040455770549117063),(1622,6899879516919020281999),(1626,121510666248348),(1628,108203104088588605979025455),(1636,1121528814071316649),(1637,128655344132265),(1640,1085496168560730313),(1645,13651707570481151828023),(1653,13355929156955920621615),(1655,1794106),(1661,103365905424529),(1665,1117015867252736089),(1671,128106460790951),(1673,896308694488260742),(1675,1013428127618662560),(1693,85772108308513),(1694,1116978477548707933),(1696,72846488427326089379152024),(1699,132506856513705),(1701,16108044397),(1721,74961702814824861019668632),(1724,8117553800061904306330)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2526713 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23241158d0f13a9 0x30fc017805d0506 0x35e202ec3b10cf6 0xec41034141915e) (w 0x7a647883ec83bb 0x1f9441d87151085 0x23c435b4207907e 0x8ae41f883d01f6)) (q (w 0x10fc03b84971069 0x58c28b866d08a6 0xff4458802f14f6 0x8e61d884010692) (w 0x18d423280ef05c9 0xa1c07187ab1406 0x1e042298a0b1446 0x22c41fe867f0cf6))) (q (q (w 0x10fc0178af50762 0x1ed42c5884281c7 0x168c05485ab06ea 0x9c25681d90282) (w 0x3400480e303ba 0x19ec16683fd00ba 0x8e40178af50762 0x146440084aa804f)) (q (w 0x8e40138517054a 0xec445883fd0806 0x20842538860804f 0x74441e40a9841a) (w 0x2a41f68187107e 0xff420183750f8e 0x145c152851914f6 0x9c21183b10cfe)))) (q (q (q (w 0x157c0e840a98cf6 0xc7441f883d1072 0x100c4868453106a 0x1d5c20083fd0692) (w 0xec40c3805906ea 0x10fc33d80270846 0xbdc69e40e38152 0x1b441c83ed0742)) (q (w 0x1d5c41a836b00ee 0x243402c848308a6 0x10041fe83490806 0x10fc013802f0762) (w 0x2a407185090152 0x9e1d888b10472 0xc743aa879f040d 0x210c41688390986))) (q (q (w 0x1b4144862880db 0x1740e382f712ca 0xfd461d8349106a 0x9c0448009087e) (w 0x61c07b806880db 0xebc37e84728153 0x19ec28b81790212 0x71c03681390cfe)) (q (w 0xd0c1c380a90322 0xec41fa837118a6 0x22403e805d105a 0x240068117030e) (w 0x90a036c027005e 0x19fc57a8109043e 0x14f41c984030cf6 0xcb42e781810a32))))) (q (q (q (q (w 0xbdc4b282f31086 0xdb40178835105a 0x2240e388010a76 0xec40c38027009e) (w 0x5ea054c05d00da 0xde01b8bab0262 0x8e00680230549 0xdc054838902b9)) (q (w 0x71c400853b0046 0x9c027808900ba 0x311a01bc06d030e 0x5f431f81f10906) (w 0xec424a85390a2e 0xdc0c38027009e 0x257c29b85ec80db 0xdc03680690cda))) (q (q (w 0x129201bc0270112 0x1b602e8a7b12be 0x15d4054c47d0651 0x34036851715ea) (w 0x1b7c1ce40e38762 0x8c1ae83f905e6 0x38c0e388010a76 0x17401783b1006e)) (q (w 0x61c013804f0112 0x279433d82cc8047 0xde02e802f0012 0x2b0a071c84d0301) (w 0x14f40eb824f0456 0xdd437e879901c6 0x14ec01b867b075e 0x20b40e388010cfe)))) (q (q (q (w 0x9c027808900ba 0xbc0118af5030e 0x257c29b835e806f 0x6dc2bb40e38a72) (w 0x8c01b80e30a2e 0x9c04483b1030e 0x1bf407d84728047 0xfd42128939075e)) (q (w 0x174416802f0012 0x19fc013808900fa 0xde57a867b059a 0x5742b984a90151) (w 0x3428b8af5006e 0xf3a01bc05d0762 0x19ec0ed8385158a 0x22403e805d105a))) (q (q (w 0xdc036895f14f6 0x1bdc06c4037804e 0x1b61e98a47050e 0x1b2054c08901f5) (w 0x189c31485ef0b56 0x11cc13180a91446 0xb344f283af0dfa 0x24229867b0cfe)) (q (w 0x1f402e882d005e 0x20c2036caf5004e 0xfd431385ef016a 0x98c05485d50962) (w 0xf4c37e8a4708e6 0x19ec28b818b075e 0xec457a806d0cfe 0x1f402e882d005e)))))) (q (q (q (q (q (w 0xfd43f9406d804e 0x80419a884281b3 0xdb40a085170a32 0x3641fc861b0bde) (w 0x2a41d8800904c6 0xebc37e807d08e6 0x19ec33f806d15ea 0xbc02e882d004e)) (q (w 0xe842ed863481df 0x105433988430c96 0x3430d80ef087e 0xa1c3d580370046) (w 0xfe4201836d0282 0x11cc13180a901b2 0x20d457a83af0dfa 0x174416807d005e))) (q (q (w 0x9c036867b0cfe 0x9c2006c3b10012 0x174c33282f708c6 0x16ac08e860d08b6) (w 0x5f2077c2870dee 0x120c07781830672 0x2bd433d867f0a12 0xd8456182ec81df)) (q (w 0x16ac07785170a32 0xfe4201800d0c46 0x2a406c836d035a 0x251c37e847304c6) (w 0xec40048059075e 0x13c03e805d105a 0x19ec01b8023004e 0xbc0368af50cfe)))) (q (q (q (w 0x8e2d58492801b 0x1bf412781b30b46 0x13e044882d075e 0x280c42184c305b9) (w 0x16ac1ba87b51072 0x13c0ec80ab0b46 0x19fc57a82cd001a 0x9c02e80090cf6)) (q (w 0xbc0368835006e 0x3622e88148013 0x4b457a40279072 0x20bc41e80379062) (w 0x174416802f0cf6 0x26004815b0276 0xd6c02c86310b91 0x20d2027c0fd072e))) (q (q (w 0xe7c5f3405d82da 0x100c312839080db 0x71c0c380628113 0x84c41640a98ab2) (w 0x3be466828681b3 0x3de1a783a900b1 0x11e207ec58f0c6d 0x6cc16941098416)) (q (w 0x47628f8334822f 0xcf4140821318b5 0x2dcc1254131830e 0x1dac57a85f508a2) (w 0x15640e3818706ea 0x50642188cb068a 0x20cc1d58af518d5 0x11420aec83f1196))))) (q (q (q (q (w 0x16ac57a85f50112 0x10740ae876b0f8e 0xc445d5828d06ea 0x210c46583450282) (w 0x2262ac81c71a76 0x20ec566834506d1 0x16ac23a883f082e 0x232c2ac81c7083a)) (q (w 0x20fa0a0c0891086 0x107420b85ab08ea 0x277c3d3883b02bb 0x232c2ac81c70282) (w 0x283a0a0c0891086 0x16ac41d82d70366 0xebc20e815d0e22 0x15640e3814101f2))) (q (q (w 0x20bc04488431196 0x2263fe81a7005e 0x1ccc14789610a69 0x1aac26f84e10d3e) (w 0x5062128943170a 0x30e22581ff0185 0x19cc258859f04b1 0x8c4283848b08fe)) (q (w 0x138416f84370f9e 0x49c0d5822f0476 0x1b1c1628281065e 0x49e0c385e7012e) (w 0x85c06580ef0ad5 0x20fc1638c930746 0x9f41418b450362 0x32e0f7840f067a)))) (q (q (q (w 0x3be1a2811f0241 0x20ec41b81cf029d 0x100c41f841715ea 0x15d42bb8b85097a) (w 0x3bc3c98217153a 0x20c417a884307b6 0x20cc06583271756 0x61c093806903de)) (q (w 0x20e43fe802f105e 0x22441c40ef8112 0x27c5544089812e 0x27a04bc4df14da) (w 0x25e04b85750462 0x2260c380890562 0x150429c84551a2d 0x7bc0c38217186a))) (q (q (w 0x47e04481c700d2 0x9341a48b331075 0x3ec4198601082e 0x1d1c37e87e5107e) (w 0x107402c83af0b56 0x12f4270884318d2 0x7bc08f8575170a 0x20b40448069038e)) (q (w 0x3a044c18701de 0x3cc25b405580aa 0xe041c680ed059e 0x7bc2a58c35042e) (w 0x138c2ba85390af2 0x138c0b8857481db 0x3be0c3808901da 0x2054421812319dd))))))) (q (q (q (q (q (q (w 0x15e407780e30186 0x3b427185750a32 0xaca061c1870112 0x7408280db00ce) (w 0x15d428582a302c6 0x22406184e30af2 0x30e0c38097030e 0x2d4a014c0290111)) (q (w 0x5aa06dc2f3030e 0x222076c345055e 0xf3441b40db81b6 0x20c45c68af5107a) (w 0x20c40cc88150a5e 0xbdc0d888430d92 0xc44044818705e6 0x2054061883901b6))) (q (q (w 0xa604482ef0052 0x15206dc0c31071 0xbbc0444055820a 0x200402a808881df) (w 0x200202ac0c30052 0x8dc1a040f3909a 0x12ca082c96518b2 0x6c403a868b1a26)) (q (w 0x41400780dd05e6 0x61c0bf818500a2 0x30c01488010112 0xa4400884d01de) (w 0x2002028c0890186 0x3cc044410592a2 0xd1a08fc0c30052 0x4e401a802113ba)))) (q (q (q (w 0x41c4b2807511a2 0x47c0bf8185020a 0x2004044818700a2 0x31f201ac0c30052) (w 0x2592028c4e7020e 0x414079833d11de 0x2240c3853d00a2 0xd406180291002)) (q (w 0x139c1c384b880eb 0x414179803a820b 0xee02a80290112 0x25621e8ad30129) (w 0x30c01480f30679 0x262082c1870112 0x36c0988095068a 0xf640bd81051646))) (q (q (w 0x234445787331086 0xbdc07984bd09ce 0x15401d813905e6 0xa44008089030e) (w 0x1d401a80ef0186 0x26402083348077 0xb8c44340418a32 0x12f409d8519082e)) (q (w 0x10fc08383670972 0x12e4399818b0976 0x104028810706ce 0x316417b883f1086) (w 0x1d411b828902f6 0xd40c38965065a 0xec06180291002 0x2594196833d0112))))) (q (q (q (q (w 0xa404481871002 0x1ecc08240358186 0x2a4400403b81de 0x14617b80888083) (w 0x156044810700a9 0x1d60458c6901ad 0x1d1c03a801d040d 0xd241ba80590f32)) (q (w 0x4cc02a80510972 0x6c4337882d0076 0x3bc044803505e6 0x20e406180291002) (w 0x15ac41f40298186 0xee1888480806b 0x127a028c4bd0039 0x23c4164055810e))) (q (q (w 0x226142882c80eb 0x972012c0251059 0x25614181d30daa 0x2a61f18ba70839) (w 0x4e009801507d5 0x20b200ac2051059 0xf7441b40c38c9e 0x35e41a883b1066)) (q (w 0x80a06dc3e51579 0xfc2077c02f04ee 0x16043bc87051946 0x3ce1e98a05191a) (w 0xf8a082c27b0465 0x111c03c41078822 0x20d44d88837107a 0x146028883480f3)))) (q (q (q (w 0x1b6208fc5850fc1 0xd82090c01d06ca 0x177a091c4050a5a 0x42a093c1f90452) (w 0x42e21284210e6a 0x189a05bc5cb016d 0x131c25a413380a6 0x4261058109172a)) (q (w 0x4e622984db0f95 0x68c2ba823114f5 0x7f4597845682bb 0x5b60d0850282c7) (w 0xe620b8c19b1709 0x5e6212854b0336 0xbc16680950155 0x295453d8bd6812b))) (q (q (w 0x574504843682f7 0x15dc54e843a82fb 0x49e2c1812682ff 0x10a42a38bf70fc1) (w 0x6160df82d68303 0x1b4a083c4d1020d 0x12120c8c429011e 0x1aaa0d3c29b062a)) (q (w 0x35ca0d5c4350526 0x29542a18577071e 0x5b6212816d0282 0x66c24e81ef02f1) (w 0xe0c1fb8bb482f3 0x5044a18577023e 0x147432e411f884a 0x183c1c841418426)))))) (q (q (q (q (q (w 0x46417e85f50006 0xdd43e3802f091a 0x4404141ad9076 0x17bc2fa83908023) (w 0x98c17e883f0a8e 0x442468119035a 0x20dc0a48141105a 0x31c418883b010e)) (q (w 0x2741ba87c707be 0x5040c2882c835b 0x6b41d787111076 0x6b6418867b010e) (w 0x6de0808b271919 0x20d456681670625 0xa7c2c680f9036e 0x5240a0816b02cf))) (q (q (w 0x19ec41b8087028e 0xbc2eb81ad029e 0xa1c3d583af0e22 0x19441e141ad9062) (w 0x420e3c08f0502 0xb5c021c043018e 0x20b40fe81bf0232 0x20c400481c7039f)) (q (w 0x20ec41e83df013a 0x21c0a081ce83af 0xebc388883b03ae 0x20f41ef809d1062) (w 0x12c03241cf835a 0x6a437f86af04ea 0x281c11383310d82 0x12640f081bd05a2)))) (q (q (q (w 0xf7c06380431242 0x291c1d786bd0dfa 0x20b40fe809d07a6 0xd6c14f8af480cb) (w 0x71c0328831018f 0x19641e88310012 0xb3404289e31069 0x33ac30783ec810b)) (q (w 0x2140b1858309fa 0x1c0411382750352 0xb446518a070ef2 0x12640f081b3037a) (w 0x1bf41ef80431242 0xf4c52383af0d7a 0x5240a3858d107a 0x1de40934043905a))) (q (q (w 0xd6c6518a91053e 0x248424c81e1037a 0xf4c52383af0dfa 0xb5a042c82d0292) (w 0x10c0428083037a 0x51c0a48141105a 0x16340328837010e 0x1c440d6883d039e)) (q (w 0xf7c04e8831075e 0x2a3455140439072 0x23c140825f04f2 0x1f40fd811880cb) (w 0xe5423783fd074a 0x154c171840306f2 0x20ec2fa8003159e 0x251c3b183df005e))))) (q (q (q (q (w 0xfc441885d700b2 0x10c33d88371072 0x20d2041c065105a 0x59c06280ff03be) (w 0x110c0fd816b01f2 0x1944168083029e 0x1eac1d78711005e 0x20dc41885d7050e)) (q (w 0x352a032c0430cf6 0xda041c5ef02ae 0x71c416883d0086 0xb82004c0650012) (w 0x71c3638ccb058a 0x126201bc82d011e 0x1cbc03e86b3036a 0x100c1bc846f07fa))) (q (q (w 0x86c18c82e3072a 0xa5c2fa8acf0aa6 0x20dc1f8825b02d2 0x251c3b188311072) (w 0x20f41d786fd00b2 0x1940218009006e 0x6ec12b831e8013 0x23c417a80330506)) (q (w 0x1bdc01783ed0806 0xce41d882d050e 0x14643418a0d0a2d 0x18ec501843f0066) (w 0x1eac41d857f0c6e 0xce1e98a47050e 0x280440a82130ff9 0x10e4218a030332)))) (q (q (q (w 0x9c032c26302c1 0x2544788d4b0162 0x1e6441680330086 0x20f441c83750f6a) (w 0x1b6a019c831053e 0x21641d80b50afe 0xd6c343832b0001 0x1b5c0a6804b0bc2)) (q (w 0x28040d480cd0d96 0x210c5018789142a 0x1ed43888059128e 0x291c14387ab06ea) (w 0xc6c0d381fd07a6 0x1af414f8a070632 0xaa000c831075e 0x21400080950106))) (q (q (w 0x1af414f8033140e 0x1eac1ba8799075e 0x13e41e98a47050e 0x4ec41e88391062) (w 0xcdc19580508003 0x2bd2015c059128e 0x6004867b0002 0xcf413b8b450085)) (q (w 0x4b424f882d0622 0x457a83750f6a 0x20c441c867b107a 0xa0c54681728003) (w 0x13ec10d883f0806 0x1644a3882d0086 0x20dc41883750f6a 0x6fc1da40338fca)))))))) (q (q (q (q (q (q (q (w 0x21e418883b0097 0xd6c25f810101e5 0x21c2c6801d106a 0x154c10d84bd0826) (w 0x1644a3829f0066 0x20e441883af0e22 0x243f28001106e 0x582019cb8d0bae)) (q (w 0x5140f488150506 0x1643b1882d0bea 0xdd43e383af0d7a 0x20f441b88391062) (w 0xe9c0528118810f 0x2dc421408f83fa 0x100c047883b0056 0x154c10d81e9097a))) (q (q (w 0x20f40f680870bea 0x20e441b87e50066 0x1bf402c89471062 0x60008009075e) (w 0x20dc3f284fb107d 0x20d420182ba8013 0xbc000882e8067 0x205403187fc8003)) (q (w 0x210c50181991402 0x2d12031c44f0f6a 0x92c001408781de 0x4052c02f1072) (w 0x147440a40b58cf6 0x1af43e387e50862 0xdd4031840b0ec6 0x20cc0018059075e)))) (q (q (q (w 0x20e40178831106e 0x2d6000867b016a 0x2de41a824b0551 0x33612585f507d9) (w 0x3b441a40ef8cf6 0x192c50a8303087e 0x1eac1d78711053e 0x16fc29840ed850e)) (q (w 0x117c10c40f385ea 0x19342f986b281f3 0x18dc23b8adb0e5e 0x16b408383570782) (w 0xa7c4d8841f0a9a 0x20cc41d883f1086 0x1e6402c89471062 0xa1c3d586f706ea))) (q (q (w 0x317a07fc3d3148e 0x49e43888770c96 0x2d400080ff1079 0x130400983f281ff) (w 0x10fc2158835048e 0xf0431b863b0c92 0x15344d884bd00da 0x20ec41f829f083e)) (q (w 0x251c3a388311066 0x291c14387ab00b2 0x20f407f806d87a6 0x3fe41c80b50002) (w 0x4ec40a806f12c9 0x281c096831102de 0x3e40078043105a 0xdd43da83af0d7a))))) (q (q (q (q (w 0x1be15b8519053e 0xba415f86e306b1 0x1bc02c8747106e 0x153408384bd1196) (w 0x20fc1258843083e 0x163402c89471066 0x2ec5bc406f8922 0x1bc41840bb8b46)) (q (w 0x405a883d01fe 0x11a2037c001016e 0x19641e802700ca 0x98c5a282a71691) (w 0x20b45038311067a 0xebc35e883d00ca 0x20fc1258831053e 0x2d4000806f1066))) (q (q (w 0xa0c09e40659072 0x18c41c406f905a 0x1b445a240639062 0xbc141833d1922) (w 0x20b40428a06816f 0x18c418829f016e 0xf4c35e87ab148e 0x2de41e83af050e)) (q (w 0x2d405b80f300c5 0x214242406380ca 0x291c14387ab053e 0x18c5c6406587a6) (w 0x24a42b081a8810b 0x17c42dc86670dde 0x178c20f854f0a9a 0x20c4419883f1086)))) (q (q (q (w 0x1f1c3cc8059128e 0xcac42140b586ea 0x51c3f28a510a3a 0xefc1bc840b08de) (w 0x86c19f81530382 0x48c57a883718d6 0x20cc02c8763128e 0x404288391062)) (q (w 0xcc4479400180c6 0x11dc1be826b04ce 0x8fc23486bd0a5a 0x7f41d7841f07da) (w 0x44174063907e 0x11141d24001805e 0x110c1f88411009a 0xf9c2438333128a))) (q (q (w 0x13602c8763102a 0x251c02681970011 0x175c1ef800100b2 0x20dc41f88391062) (w 0x7445f404d8cf6 0x14bc253401d897a 0x1acc18a82c0810b 0x794137852b105a)) (q (w 0xf241be826301f6 0x1f9424980b10206 0x352c0428815032e 0x1c4435e87990f8e) (w 0x1641d78375128e 0x44188839107e 0x17c4042404d809a 0x13407788388163)))))) (q (q (q (q (q (w 0x16343738016816f 0x79403687fd01ca 0x18c23484890a5a 0x2dc41e85e3016a) (w 0xfb44a387110f32 0x107c02c83af06ea 0x20cc41f824b053e 0x13400088311072)) (q (w 0x22026cb8d002f 0x2c440a819715ea 0x251c3e38831107e 0x5c000805906ea) (w 0x2641c804d107a 0x5e42188cb0689 0x100c19d82f102e5 0x5c017867b0006))) (q (q (w 0x152026c0010012 0x64c40a831b0cf6 0x2e340008831009a 0x7d42668470809b) (w 0xa0c0218cc9063e 0x26c414f882d0c6e 0x1af441d802f00ca 0x1eac1ba87b5075e)) (q (w 0x5140e44043850e 0x40c98063902a 0x1643b18831107a 0xdd43e383af0d7a) (w 0x4cc18f406d809a 0x23c17a882d0a4a 0x2bd432e80030806 0xebc37e802f0fca)))) (q (q (q (w 0x20f4418804300da 0x1b6026883b0012 0x151c40a85ef0109 0x1f1c0368293032e) (w 0x24000883106ea 0x1f94205802680db 0xa013c19d0326 0x54a047c02f15ea)) (q (w 0x65c40a852f15ea 0x10c047840b0fca 0x20c441980590ec6 0x1b441e80090002) (w 0x116c18f406d809a 0x7f44168283005e 0x232c054408f83ea 0x340a054c293033a))) (q (q (w 0x5c57a401d803a 0x17d429788150326 0x1b400088430056 0xbdc15d87fc802f) (w 0x20d43d98ac10806 0x251c00b816505e2 0x5e004806d00b2 0x2a4465818f0fc9)) (q (w 0x2932015c7fd1086 0x2a6166829f022e 0x1ecc56085890065 0x1ff401580a905e2) (w 0xebc01389470e22 0x20c400b883300b2 0x24026806d0002 0xed407e82ea8003))))) (q (q (q (q (w 0x20e2004c29f0c96 0x132402740018002 0x3ec634848c802f 0xdd43da8034804f) (w 0x26c466d402b971a 0x1eac019c8311076 0x105a01acaf5050e 0x20540cd8215097a)) (q (w 0x210c41e8837028a 0x1d8c418883f1076 0x1f1c1d786bd00b2 0x159201ac03506ea) (w 0x1f9404f809709e2 0x198c20685770af2 0x20cc2d6823f0806 0x20fc41d8843107a))) (q (q (w 0xd601a804d805e 0x2e32015c0010056 0xc6c33d805580aa 0x2c60f8806d902a) (w 0x10cc01380871059 0x20dc41d8431102a 0x20c40588b8d0cf6 0xebc35e84590ec6)) (q (w 0x9e41f83750f8e 0x15640a831b00a9 0x9c043c19b00d9 0x2a740bd40279062) (w 0x51425388370a32 0xc2058c1f1102a 0x12f4270847b00ee 0x15d42138815077a)))) (q (q (q (w 0x14641888bab02fe 0x9bc0e1833d05ea 0x1f941f7840d04c6 0x20cc3fe883f005e) (w 0x5f428c81528063 0x2c40188433086e 0xc66a5883d05ee 0x127c55e80cf0c75)) (q (w 0xa1c3d589b1053e 0x2bd441e83d3148e 0xc6c25388370a32 0xc40cd8815028a) (w 0x20fc41d883d1a96 0x1643b186cf1062 0x1f1c3cc83af0d7a 0x5ea013c02706ea))) (q (q (w 0xaa018ca5509de 0x2e32015c001004e 0x1c443da87ab0012 0x210c1d78375050e) (w 0x47a004c8311076 0x66c03140b182da 0x1643b188310162 0x1f1c1d786bd107a)) (q (w 0xa1c3d5803306ea 0x159404c817080c7 0x20dc0a288150a96 0xcc031883315ea) (w 0x1d8c35e87c70f56 0x1641d78375050e 0x20c441d8843107a 0x40048033805e))))))) (q (q (q (q (q (q (w 0x327c04f40098056 0x18e24e89830a86 0x18c0cd806d1061 0xa7c04782fe80db) (w 0xc6c1d786bd107a 0x20dc57a8831102a 0x1af43e38815028a 0xebc1ba819b0ec6)) (q (w 0x20c441e806300b2 0xac004806d80da 0x3b441b40098002 0x2e3442188310cf6) (w 0x12f41a28af48057 0xcf204cca55011f 0xfbc1318af50076 0x12f40278af48077))) (q (q (w 0xd8c0ae88350ffa 0x20cc01d87e5012e 0x20f4421883f0132 0x6540f7806a8077) (w 0x32a027c145102a 0x1ac26c842d1756 0x84c31f85770252 0x20b440a851903ea)) (q (w 0x8440a2807105ce 0x20dc02788331a96 0x210c41f88310076 0x1af402c8763107a) (w 0x291c1ba87c7075e 0x11b4028403b87a6 0x280c57a4051872e 0x1ff41ba87b500a2)))) (q (q (q (w 0x146421803b0342 0xb341da81b30175 0x20c4028805b15ea 0x68c1d787110dfa) (w 0x51441b40518076 0xec0cd881500a2 0xdd43b186bd0f8e 0xac41e8059075e)) (q (w 0x16e00480011062 0x20b2038c1d51059 0x95c4164099841e 0x246048882c816b) (w 0x20b205bc2531059 0x9dc41640bb8396 0x33e520882c8197 0x20b2072c2411721))) (q (q (w 0x32b441640ed8dca 0x3ce5db882c81df 0x20b207ccbfd1059 0x90405540fd881e) (w 0x3fe12a882c8157 0x20b2081c5c71059 0xaac4164107857a 0x47e132882c822f)) (q (w 0x20b2094c27f1059 0x79c416412d8a42 0x50612086b8827b 0x20b20a6ccab1059) (w 0xf4441640eb81d6 0x55e4c4882c82a7 0x20b205fc0bf1059 0xb04416415d838a))))) (q (q (q (q (w 0x416082882c82c3 0x20b20b1c1d31059 0x4bc4164115822a 0x4c6098882c825f) (w 0x20d20b2c1911059 0x280c35441678052 0x1ff402580d882d3 0x2e340b384470226)) (q (w 0x20c433d883700aa 0x25b41d787111076 0x12e0008839050e 0x20ec41c8251107d) (w 0x5ae421800102ce 0x2bd441e80431061 0x10e41c804b02d6 0x20e40c380370081))) (q (q (w 0x4c411e80ec8083 0x1be41c818700de 0x11d406080211875 0x2843f284290302) (w 0xe9c24c826300fa 0xa40c38041037e 0xebc37e883d1076 0x5ac00088310096)) (q (w 0x20422040218086 0x3dc1a8806f080e 0xe6c2b2803d08c2 0x20dc01088330286) (w 0x210c261816b0086 0x20ec41c8029005e 0x25b41ba876b107a 0x59c02c8747050e)))) (q (q (q (w 0x78a010c04b0002 0x2bd201bc187006e 0xf641e883100ca 0x178402380110309) (w 0x1264078826d0be2 0xdc0df81fd074e 0x1bf441e883b07be 0xf4c52383af0e22)) (q (w 0x40b388310096 0x1ff2008c83f0042 0x50c302803785ee 0x25b441c80110087) (w 0x840008167050e 0x18cc2d283fc8023 0x10842148547007a 0x98c050807d0fca))) (q (q (w 0x1040df83a70932 0x1bf441e883b0052 0x4418804b075e 0x25b401080430022) (w 0x40b38839050e 0x59c26183448023 0xac419680fe8043 0xf642182f7168a)) (q (w 0x2e3400088390042 0x51406c88148043 0xd1457a883700d6 0x1af41ba87c70986) (w 0xf41e98995075e 0x40b380291062 0x860108839107a 0x5240a387ab036d)))))) (q (q (q (q (q (w 0x111c171828706b6 0x59c33d88370bea 0xa7c2eb858d0002 0xf60088b8d1062) (w 0x130c020c3451085 0x59c41c80439086 0x1960008af50097 0x1be3bd831914b5)) (q (w 0x2063a685ab0839 0x2043f280ad0145 0x119c201806f107e 0x12c03288370bea) (w 0x442c688430986 0x1e6441e88391062 0xebc37e83750f8e 0xf401083d3148e))) (q (q (w 0x8aa000c00102ce 0x15f440a80ab0a3a 0xbc0418ceb010a 0x1e64418883d1072) (w 0xf4c52383750f8e 0x44000803d0042 0x31a000c02f105e 0xc441a81a1180a)) (q (w 0x20c4000805102ee 0x25402040118cf6 0x29ec52b84bd15ea 0x433d801119a2) (w 0x152010c0090023 0x48441a816903e2 0xa1c3d58831106e 0x840048001171a)))) (q (q (q (w 0x14a43e384a68013 0x352c0f8881506ea 0x20c4010883700b6 0x512018c0010012) (w 0x20543e387630d7a 0x5e41ba8059075e 0x20c441e88370062 0x2600080090042)) (q (w 0x10c40b481f11029 0x1eac33d814f106e 0xa1c3e387630d7a 0x20c41ba8059075e) (w 0x175c00481670002 0x2c401380348043 0x7c442140278002 0x20dc0a2804f102a))) (q (q (w 0x20c441e80270022 0x1d8c1ba87c7030e 0x841d786bd00b2 0x39a004c0090002) (w 0x112c003857509c2 0x19ec41b805514a6 0x1d5c418802f05ee 0xac0008b8d00b2)) (q (w 0x464188001010e 0x400880330069 0x16c0c3803a8043 0x1fc09240278002) (w 0x44013402b881a 0x27c06440278042 0x44000802719a2 0x23c2ba40318042))))) (q (q (q (q (w 0x4ac29281528067 0xc6c57a8711076a 0x210c019819b102a 0x334453d83af107a) (w 0x840088001004e 0x5c440a40339062 0xe441b814500d6 0xdd43e3883d1086)) (q (w 0xebc35e80590ec6 0x334441880310066 0x840008011004e 0x15d427080768043) (w 0xa7c0e8851906b6 0x1f942068af5089e 0x3262013c02f02fa 0x1f9401f82f501fa))) (q (q (w 0xba422488150866 0x20f417b8027106e 0x582013cd4b107e 0xfbc38886bd04c6) (w 0xc641f803f075e 0x2bd441b82e90891 0x34440a831b0062 0x20cc6a580270336)) (q (w 0x242ac8831107a 0x2601080010022 0x20c2013c4ff1931 0x9c1d787110152) (w 0x44004806d1a8e 0xbc41780210002 0x2604481648003 0x2e540708139068d)))) (q (q (q (w 0x86182889a8023 0xff2013c78b0b79 0x67c0ba4031978e 0xd617d80008067) (w 0x227a01cc67f0001 0x1024438403b8642 0xfe41f8321007b 0x11c201dc03b1151)) (q (w 0x29a020c88f041a 0x287c059807504c6 0x178a025c0bd0366 0xf41ba87990b5a) (w 0x1c7c2658b56807b 0x153c16583570532 0x84251846b0246 0xf442b88751136))) (q (q (w 0x23d41ba87c70ed6 0x8614387ab07b6 0x20f441f83211075 0x1060208890807b) (w 0x2027c2ad0001 0x19f400040518646 0x16e086800080ab 0x2032c15b0001)) (q (w 0x554000406d82b2 0x206186800080df 0x2042c3270001 0xc3c000408782a2) (w 0x19e03380008113 0x200ac0150001 0xc94000408f8132 0x2661858000812b))))))))) (q (q (q (q (q (q (q (w 0x204fc3070001 0x306400040a196b2 0x29e01a86ec8147 0x2054cca70001) (w 0x3bc00040ad92fa 0x3062da80008163 0x2063c0f90001 0x1b2400040d992a6)) (q (w 0x1ce039800081c3 0x2073c11f0001 0x1ac400040ed89aa 0x3c60f9800081df) (w 0x2012c0250001 0xd408d40eb81d6 0x3e60ab800081ef 0x207fc1050001))) (q (q (w 0xd40974001822a 0x20d44bb85d8806b 0xb6016836e820b 0x20cc41d83d7106d) (w 0xc8400e410d907a 0xec1a589651182 0x15400a883d03ea 0x221c2f8811c803b)) (q (w 0x49c2f88222822b 0x46e14387ab0946 0x4760c981970941 0xa5407880e70941) (w 0x1dac01f88150236 0x35a01fc05506ea 0x35e01481670986 0x10441e803b007e)))) (q (q (q (w 0xe40fa801d00aa 0xee0258114803b 0x1a3414a83110111 0xec445846b0946) (w 0x210c02a883d1072 0xf6c47a82870f56 0xfe1ba87990f8e 0x15c14a82630311)) (q (w 0x21408e8089067a 0xdd43b58021102a 0x20e406b884300aa 0xfc4218055107a) (w 0x2040338039003a 0x8650183b2803b 0x210c41e803b107d 0xf6c47a83750f32))) (q (q (w 0x19c01c801d00aa 0xee01c80cd003b 0x154436814b1115 0x1d5c0828067088e) (w 0x59c1ed88f500b2 0xe400e803b0052 0x275200ec0351072 0x20da01dc0ff022e)) (q (w 0xe402a801d004a 0xfe0c38000803b 0x31a020c0ff1689 0x15441e404b80ea) (w 0xc428683fe80af 0xbc00e40318afe 0x1d60d080ee803b 0x31e02a81f50079))))) (q (q (q (q (w 0x33641a80770de9 0x109408580b70265 0x2de00e8055018e 0x43206bc2c30569) (w 0x7d405b83db0f26 0x20f205bc03900aa 0x6cc41f883b017a 0x39e1ed88f50166)) (q (w 0x44407380b1001d 0xb407940e781d6 0x3ac0738093005b 0x15405b8843009a) (w 0xea049c039003a 0x2dc049803b8a4a 0x352c173409380aa 0x2de41e8833106e))) (q (q (w 0x204049c09300cd 0x3ac016811081cf 0x9a4291801a805b 0x16b4148827304c2) (w 0x280c41f88371362 0x1f1c47a883b107a 0xf7c1ba83db0f6a 0x39c02a803b1086)) (q (w 0x13400e401b8072 0xfa2026c01b00aa 0x11403c86950806 0x11342f7822501ee) (w 0x177428c83c7088a 0x4341df89b10716 0x20f4419883705d2 0x1d8c3c9804d1076)))) (q (q (q (w 0x6c02a805907b6 0x24c09d801d0072 0x545a2401b80ce 0xbd42e240458036) (w 0xb6016855b0162 0x20cc41b89b10441 0x1e4c016804d9076 0xe4022803b07b6)) (q (w 0xb6033801b00aa 0x20dc40a83091069 0x57c48980dd1566 0x4ec00e80eb03e2) (w 0x6c01680590ec6 0xf6c3c9804d0072 0x6c020803900aa 0x194007401b80ce))) (q (q (w 0xbc00d401d80da 0x6c417780cc8037 0x1840ae83490176 0xb616680af002a) (w 0x1d5c01680b50cb1 0xe402c8055059a 0x2da016c0670036 0x15401681f50072)) (q (w 0xee09e80a2805b 0x6c01680890182 0x222a020c099005b 0xe8419b833f0492) (w 0x35c01640458986 0x11448d833c809b 0x6c402580cb13a2 0x2bc41a804d009e)))))) (q (q (q (q (q (w 0x4fc02a82cd1086 0x10404f80390036 0x4744e14045805a 0x33ec41c808b06c2) (w 0x32c4e8833d0342 0x251c06b804f0362 0x27c01c804500b2 0x10400d813f005a)) (q (w 0xcf40658b10808b 0x4fc04f8045030e 0x19c020802d0036 0x62c16a809a805b) (w 0x288c1dd807b01ea 0x6c0048d410836 0xe4047801500b6 0x270c1f6400980a6))) (q (q (w 0x100c21a80ed1072 0x306c1ea81828083 0x1ffa022c1a50872 0x1d5c388837305ae) (w 0x82441a8059075e 0x15c42478739087e 0x167c0228a950ade 0x104005818d0366)) (q (w 0x189c0a680f90012 0xb24163803900a6 0x275417782c30b82 0x429281b10146) (w 0x54016801b1a8e 0xfc02d82cd011e 0x222004c02d00b6 0x6c01681290146)))) (q (q (q (w 0x3a41a3403f8012 0x2c24789c51446 0x2fc67d81370a8a 0xedc17c81350342) (w 0xe406f80d30362 0x35c05182c30936 0xb409480010a4a 0xfc02a80090036)) (q (w 0x14a41d6400980ce 0xfe40a802d906e 0x12ea020c0810011 0x3a022c0d501ba) (w 0x30c007404d825a 0x2400d806d00ca 0x132029c055059a 0x20d401f808700de))) (q (q (w 0x2409d801b015e 0x14c02a82cd0082 0x41c06c8814807f 0x20cc27988350772) (w 0x1643b1883d106e 0x1541668053007e 0xfe004813b0036 0x13600d812d0039)) (q (w 0x9429484250a1d 0x36441b8a03102a 0x13400d812d00aa 0x24020803f1086) (w 0x1d32012c03f0a4a 0x167c026c0010172 0x2e4c24d80b3008a 0x340c04640458036))))) (q (q (q (q (w 0x6740d1859f00ee 0x210c0598001009a 0x2c41780450936 0x2400d849b1726) (w 0x154166803f0082 0x19c01f8525004a 0x40c64c4001805e 0x5400d805b059a)) (q (w 0xb441a40098002 0x77c180810e8017 0x33c048800e802b 0x30409e80ad0362) (w 0x4178801b0012 0x5dc0118bb2801f 0x12c166801b0002 0x9601a80008047))) (q (q (w 0x1d403b835b105d 0x32c0518089052a 0x4f40d88023004a 0x2400d8055059a) (w 0x13c02880888047 0x3e004800f0046 0xea011c039014a 0x2aca012c01b059a)) (q (w 0x9404480a9000a 0x15400480010046 0x6c404a8088800b 0x6c02a82cd027a) (w 0x12405340238012 0x31408080b709e6 0x8c14a82b505b2 0xd340d981b1043a)))) (q (q (q (w 0x143b18711106a 0x4f44178059075e 0x2400d8055059a 0x222002c00f0072) (w 0x2400280510586 0x52007c0d9000b 0x2c40a401597da 0xb3400e800f002a)) (q (w 0x1409d801b00aa 0x205429483be8017 0x4ec02c8763106e 0x2c00e80d900aa) (w 0x30451d4005800a 0x3f2005c071143e 0xbdc034400f830e 0x3c0c380e1002b))) (q (q (w 0x154166813d0362 0x4004800b000a 0x19c00082f10036 0x2a406a8b92800b) (w 0x112c36a8b5f0212 0x6e411a85bb0c8a 0xb340b180730362 0x2600d805500ce)) (q (w 0x1400481af1689 0x20da000c02f0002 0x31e416940058a52 0xa5441782871296) (w 0x1418b40098112 0x2141888815107a 0x15401c8009107e 0xb4a002c001018e))))))) (q (q (q (q (q (q (w 0x11c4fe40098532 0x11c422b80130bee 0x6416b400b8232 0xa8400589ff001f) (w 0xd5c51486370012 0x210c41e89b1037e 0xf6c47a883b1406 0x414387ab1296)) (q (w 0x2e02a882f0013 0x4640f281f7004d 0xe40014013891a 0x23d4018840316d6) (w 0x20ec41e800107b6 0x44001401980fa 0x17bc315842f16d6 0xf941f088350bba))) (q (q (w 0x31a441981430516 0xddc5a780130032 0x26c465c8a290b56 0x1e4c3d5883b107a) (w 0x1541ed828711ea 0x2c332860d0002 0x2752001c82f000a 0x32e42d587b30142)) (q (w 0xf6c47a8055107a 0xc0c3882f1076 0x2417880050002 0x6c2001c82f00aa) (w 0x34404b400581c2 0x27fa004c09d1072 0xd5c31b800b8542 0x2d3c08c80130c96)))) (q (q (q (w 0xfac1bb82870f56 0xf6c47a8cb9037e 0xa1c4a5800f0023 0x3e30681bf07d6) (w 0xf2c02f80390775 0x26c4007807d0802 0x6fc41e83eb0692 0xd5400582d8801f)) (q (w 0x6fc1f5883500ee 0x2437783608017 0x323c30882f70016 0x1644a383af091a) (w 0x210c1f583771296 0x7dc0d481bf017a 0x1eac4d88b4f007a 0x32e441f85b1050e))) (q (q (w 0x1541ed88f5107a 0xfea005c0011076 0x2c03e8245045a 0x20fc01e8abd072a) (w 0xf6c3c98003001e 0x20f41f583491362 0x441d81bf00aa 0x24076800c8007)) (q (w 0x18340088c6507c2 0x40df83eb06a6 0x20fc06d800a801b 0x20cc0a18835001a) (w 0x26c41ed87930006 0x6fc02a883d07d6 0xe41780011076 0x1ff2005c24b0539))))) (q (q (q (q (w 0x1a006c03306fe 0x20e2007c0c9039a 0x243f24011801a 0x20dc174802b09ca) (w 0xfba009c83d0002 0x6641f87e501f6 0x1643a380390025 0x10da009c833107e)) (q (w 0x111c0d181c10a32 0x20cc00c8837014a 0x20d401c8001107a 0x2c008401b8026) (w 0x6c4218013106a 0x1ed402c89470032 0x15441e800106ea 0x16ac175400b9066))) (q (q (w 0x280c4218d4701ca 0xb34001800b0156 0x15400083750f6a 0x156401c80a48017) (w 0x38400685fa8023 0x20e400480d1106a 0x31a41ba87b50022 0x4419800b00fe)) (q (w 0x1c7c5c1845c8013 0x6aa008c3750f8e 0x2054008883901a2 0x2ac501829301da) (w 0x2c634807f0012 0x402a82cd1066 0x7ac0a040098006 0x19b2005c9e31766)))) (q (q (q (w 0x44c01b4011800e 0x1643ab88390042 0x149a009c837088e 0x1c2d58a6301f6) (w 0xb3417a801f01ca 0x1ac28c866c8037 0x6c50188430832 0x20d441f80390026)) (q (w 0xc00482cd0016 0x15441e83750f32 0x130c1cb40138002 0x20e466880108037) (w 0x210c00b87fd0036 0x20d400980ab1406 0x2402a82cd0016 0xbc41780030002))) (q (q (w 0x61c00288008007 0x61c0be8014800b 0xbc417a80048013 0x1428e81e2800b) (w 0x160b388390086 0x1a464f8007086d 0x61c00282f70012 0x20c02e40098006)) (q (w 0x100c1bd805503e2 0x1474529803901f6 0xdd43ab87990012 0xbdc41f807700b2) (w 0xa4017818700c6 0x260008003000a 0x2e419801900ad 0x6540718cb5000d)))))) (q (q (w 0x1ff4006800b0cda 0x59c1ba80170f6a 0xc002802f105e 0x600488430002) (w 0x4001800f0009 0x400b87fc8003 0xbc41780091086 0x33800302ce)) (w 0x0 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1981 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2321 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h15 h55 h59 h79 h92 h95 h96 h123 h125 h126 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u28 := (R u92 Z1394 92)
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u61 := (R u125 Z3124 125)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u97 := (R (R Z3968 u15 15) u79 79)
  have u50 := (R (R Z3973 u15 15) u79 79)
  have u114 := (R (R Z3974 u15 15) u79 79)
  have u62 := (R (R (R Z3980 u15 15) u79 79) u126 126)
  have good : Claims4 f s2526713 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3924,(R u1 Z8 1),(R u1 Z8 1)⟩,Z1043,(R (R Z2010 u111 111) u119 119),Z2789⟩,⟨⟨Z316,Z4120,Z316,Z316⟩,(R u96 Z1216 96),(R u98 Z2151 98),(R (R u125 Z3175 125) u126 126)⟩,⟨Z532,(R Z1470 u61 61),(R Z2299 u61 61),Z3550⟩,⟨Z721,(R u98 Z1826 98),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3787⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3952,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u18 Z1081 18),Z2043,(R (R Z2906 u119 119) u128 128)⟩,⟨⟨Z361,Z4158,Z361,Z361⟩,Z1251,(R Z2193 u59 59),(R u63 Z3270 63)⟩,⟨Z580,(R Z1521 u32 32),Z2333,Z3613⟩,⟨(R u96 Z822 96),Z1872,(R (R Z2641 u119 119) u123 123),Z3830⟩⟩,⟨⟨⟨(R u1 Z199 1),(R (R Z3978 u15 15) u79 79),(R u1 Z199 1),(R u1 Z199 1)⟩,Z1129,Z2065,(R u125 Z2955 125)⟩,⟨Z404,(R Z1311 u28 28),Z2228,Z3342⟩,⟨Z626,(R u98 Z1735 98),Z2370,Z3682⟩,⟨Z936,(R u34 Z1910 34),Z2679,Z3864⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4056,(R u65 Z239 65),(R u65 Z239 65)⟩,(R (R Z1181 u95 95) u119 119),Z2106,(R (R Z3016 u114 114) u126 126)⟩,⟨Z455,Z1381,Z2255,Z3491⟩,⟨(R Z667 u79 79),Z1780,Z2456,Z3738⟩,⟨(R u18 Z971 18),Z1965,(R (R Z2724 u55 55) u61 61),Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3931,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1053,Z2019,(R (R Z2804 u114 114) u126 126)⟩,⟨⟨Z330,Z4128,Z330,Z330⟩,(R u96 Z1223 96),(R u98 Z2158 98),(R u62 (R Z3198 u61 61) 62)⟩,⟨Z548,(R u125 Z1482 125),(R u125 Z2308 125),Z3574⟩,⟨Z788,(R u98 Z1836 98),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3799⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3958,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u18 Z1089 18),Z2047,(R (R Z2910 u119 119) u128 128)⟩,⟨⟨Z366,Z4163,Z366,Z366⟩,Z1264,Z2198,Z3319⟩,⟨(R Z591 u28 28),Z1532,(R u62 Z2339 62),Z3635⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z1881,(R (R Z2646 u119 119) u123 123),Z3835⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4034,(R u1 Z211 1),(R u1 Z211 1)⟩,(R Z1151 u55 55),Z2077,Z2965⟩,⟨(R u1 Z421 1),(R u92 (R u82 Z1329 82) 92),Z2233,Z3399⟩,⟨Z638,Z1746,(R Z2380 u126 126),Z3688⟩,⟨Z948,Z1929,Z2690,Z3874⟩⟩,⟨⟨⟨Z261,Z4062,Z261,Z261⟩,Z1188,(R Z2115 u97 97),(R Z3092 u59 59)⟩,⟨Z472,(R u96 (R u92 Z1425 92) 96),Z2259,Z3517⟩,⟨Z674,Z1791,Z2461,Z3757⟩,⟨(R u92 (R u82 Z998 82) 92),(R Z1981 u55 55),(R u125 Z2744 125),Z3906⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3937,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1064,Z2028,Z2878⟩,⟨⟨Z342,Z4136,Z342,Z342⟩,Z1227,Z2170,(R u63 Z3235 63)⟩,⟨(R Z560 u79 79),Z1500,(R u125 Z2319 125),Z3579⟩,⟨Z814,(R u98 Z1840 98),Z2604,Z3805⟩⟩,⟨⟨⟨Z158,(R (R Z3965 u15 15) u79 79),Z158,Z158⟩,(R u82 Z1108 82),Z2054,Z2922⟩,⟨Z375,Z1277,(R (R Z2217 u111 111) u123 123),Z3327⟩,⟨(R u92 Z605 92),(R u63 Z1566 63),(R u62 Z2348 62),Z3642⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z1893,Z2654,Z3841⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4041,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1156,(R Z2088 u33 33),(R u62 Z2972 62)⟩,⟨(R u65 Z434 65),Z1355,Z2240,Z3439⟩,⟨Z650,Z1764,(R u63 Z2394 63),Z3718⟩,⟨Z960,(R u98 Z1942 98),(R Z2696 u114 114),Z3878⟩⟩,⟨⟨⟨Z283,Z4108,Z283,Z283⟩,Z1201,(R u34 Z2122 34),(R u92 Z3117 92)⟩,⟨Z492,(R u96 (R u92 Z1433 92) 96),Z2267,Z3534⟩,⟨Z694,(R Z1796 u97 97),Z2479,Z3761⟩,⟨(R u92 (R u82 Z1010 82) 92),Z1985,(R u62 Z2755 62),Z3912⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3945,(R u1 Z103 1),(R u1 Z103 1)⟩,(R Z1072 u81 81),Z2039,(R Z2884 u55 55)⟩,⟨⟨(R Z350 u79 79),Z4153,(R Z350 u79 79),(R Z350 u79 79)⟩,Z1239,Z2177,(R u63 (R u62 Z3265 62) 63)⟩,⟨Z565,(R u62 Z1509 62),Z2329,Z3594⟩,⟨Z818,Z1860,(R (R Z2620 u55 55) u59 59),Z3826⟩⟩,⟨⟨⟨(R Z188 u66 66),(R (R Z3972 u15 15) u79 79),(R Z188 u66 66),(R Z188 u66 66)⟩,(R u82 Z1115 82),Z2059,(R (R Z2935 u59 59) u61 61)⟩,⟨Z388,Z1288,(R (R Z2221 u111 111) u123 123),Z3335⟩,⟨Z613,(R u96 (R u92 Z1644 92) 96),Z2359,Z3665⟩,⟨Z925,(R Z1901 u97 97),Z2665,Z3860⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4048,(R u65 Z232 65),(R u65 Z232 65)⟩,(R (R Z1177 u95 95) u119 119),Z2097,Z2995⟩,⟨(R u65 Z447 65),(R Z1367 u59 59),Z2250,Z3456⟩,⟨Z663,(R Z1770 u33 33),Z2435,Z3724⟩,⟨(R Z964 u81 81),(R u98 Z1949 98),Z2706,Z3882⟩⟩,⟨⟨⟨(R Z295 u66 66),Z4114,(R Z295 u66 66),(R Z295 u66 66)⟩,Z1211,(R u34 Z2131 34),(R u127 (R u125 Z3163 125) 127)⟩,⟨Z512,(R u92 Z1444 92),Z2276,Z3540⟩,⟨Z716,(R u34 Z1810 34),(R (R Z2486 u111 111) u128 128),Z3773⟩,⟨Z1032,(R (R Z2005 u111 111) u119 119),(R u62 Z2767 62),Z3916⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3928,(R u1 Z9 1),(R u1 Z9 1)⟩,(R Z1044 u17 17),Z2011,Z2795⟩,⟨⟨(R Z322 u15 15),Z4122,(R Z322 u15 15),(R Z322 u15 15)⟩,(R u96 Z1217 96),(R u98 Z2152 98),(R u62 Z3194 62)⟩,⟨(R Z534 u15 15),(R Z1471 u61 61),(R Z2300 u61 61),Z3553⟩,⟨Z722,(R u98 Z1827 98),(R (R (R Z2512 u17 17) u33 33) u50 50),Z3789⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3955,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u18 Z1082 18),Z2044,(R (R Z2907 u119 119) u128 128)⟩,⟨⟨Z362,Z4159,Z362,Z362⟩,Z1254,(R Z2194 u59 59),(R u63 Z3272 63)⟩,⟨(R Z586 u28 28),(R u96 Z1527 96),(R u62 Z2335 62),Z3620⟩,⟨(R u96 Z823 96),(R Z1874 u33 33),(R (R Z2642 u119 119) u123 123),Z3831⟩⟩,⟨⟨⟨(R u1 Z205 1),(R (R Z3979 u15 15) u79 79),(R u1 Z205 1),(R u1 Z205 1)⟩,Z1130,Z2067,(R u125 Z2956 125)⟩,⟨Z405,(R u92 (R u82 Z1316 82) 92),Z2229,Z3384⟩,⟨Z627,(R u98 Z1736 98),(R Z2376 u126 126),Z3683⟩,⟨Z937,(R u34 Z1911 34),Z2680,Z3866⟩⟩,⟨⟨⟨Z244,Z4059,Z244,Z244⟩,Z1182,(R Z2111 u97 97),(R (R Z3017 u114 114) u126 126)⟩,⟨Z459,(R (R Z1393 u95 95) u123 123),Z2256,Z3495⟩,⟨(R Z668 u79 79),Z1781,Z2458,Z3739⟩,⟨(R u18 Z974 18),Z1969,(R (R Z2726 u55 55) u61 61),Z3895⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3934,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1057,Z2020,(R (R Z2805 u114 114) u126 126)⟩,⟨⟨Z332,Z4129,Z332,Z332⟩,Z1224,(R u98 Z2160 98),(R u62 (R Z3199 u61 61) 62)⟩,⟨Z554,(R u125 Z1491 125),Z2309,Z3575⟩,⟨Z790,(R u98 Z1837 98),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3800⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3959,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1100,Z2051,(R Z2911 u128 128)⟩,⟨⟨Z369,Z4165,Z369,Z369⟩,Z1265,Z2200,Z3321⟩,⟨(R u92 Z594 92),(R u96 Z1538 96),(R u62 Z2341 62),Z3637⟩,⟨(R u82 Z906 82),Z1882,Z2647,Z3837⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4038,(R u1 Z212 1),(R u1 Z212 1)⟩,(R Z1153 u55 55),Z2080,(R u62 Z2966 62)⟩,⟨(R u1 Z423 1),(R u82 Z1331 82),Z2235,Z3428⟩,⟨(R Z639 u15 15),Z1752,(R u63 Z2385 63),Z3697⟩,⟨Z950,(R u98 Z1932 98),Z2691,Z3875⟩⟩,⟨⟨⟨Z262,Z4063,Z262,Z262⟩,Z1189,(R Z2116 u97 97),(R (R Z3093 u28 28) u59 59)⟩,⟨Z478,(R u96 (R u92 Z1426 92) 96),Z2261,Z3521⟩,⟨Z676,Z1792,Z2472,Z3758⟩,⟨(R u82 Z1000 82),(R Z1982 u55 55),(R u125 Z2746 125),Z3907⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3938,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1065,Z2029,(R Z2880 u55 55)⟩,⟨⟨Z345,Z4137,Z345,Z345⟩,(R u96 Z1228 96),Z2171,(R u63 Z3236 63)⟩,⟨(R Z561 u79 79),Z1506,(R u125 Z2321 125),Z3589⟩,⟨(R u96 Z815 96),Z1850,(R (R Z2615 u55 55) u59 59),Z3806⟩⟩,⟨⟨⟨Z159,(R (R Z3969 u15 15) u79 79),Z159,Z159⟩,(R u82 Z1109 82),Z2055,Z2932⟩,⟨Z381,(R Z1282 u81 81),(R Z2218 u111 111),Z3328⟩,⟨(R u92 Z607 92),(R u63 Z1568 63),(R u62 Z2349 62),Z3644⟩,⟨Z917,Z1894,Z2655,Z3854⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4044,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1158,Z2091,(R u62 Z2977 62)⟩,⟨(R u65 Z440 65),(R (R Z1363 u28 28) u59 59),Z2241,Z3445⟩,⟨Z651,Z1765,(R u63 Z2396 63),Z3719⟩,⟨Z961,(R u98 Z1943 98),(R Z2697 u114 114),Z3879⟩⟩,⟨⟨⟨Z287,Z4109,Z287,Z287⟩,(R Z1203 u32 32),(R u34 Z2125 34),(R (R Z3118 u123 123) u128 128)⟩,⟨Z498,(R u96 (R u92 Z1437 92) 96),Z2268,Z3536⟩,⟨Z695,Z1799,(R (R Z2482 u111 111) u128 128),Z3762⟩,⟨(R u92 (R u82 Z1011 82) 92),Z1988,Z2757,Z3913⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z3949,(R u1 Z104 1),(R u1 Z104 1)⟩,(R Z1074 u81 81),Z2040,Z2897⟩,⟨⟨(R Z351 u79 79),Z4154,(R Z351 u79 79),(R Z351 u79 79)⟩,Z1242,Z2181,(R u63 (R u62 Z3266 62) 63)⟩,⟨Z567,(R u62 Z1510 62),Z2330,Z3595⟩,⟨(R u96 Z819 96),Z1866,Z2623,Z3827⟩⟩,⟨⟨⟨(R Z190 u66 66),(R (R Z3975 u15 15) u79 79),(R Z190 u66 66),(R Z190 u66 66)⟩,(R u82 Z1119 82),Z2060,(R (R Z2938 u59 59) u61 61)⟩,⟨Z400,(R u18 Z1293 18),(R (R Z2222 u111 111) u123 123),Z3337⟩,⟨Z618,(R u96 (R u92 Z1649 92) 96),Z2362,Z3670⟩,⟨Z926,(R Z1903 u97 97),Z2666,Z3861⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4053,(R u65 Z233 65),(R u65 Z233 65)⟩,(R Z1178 u119 119),Z2100,Z3001⟩,⟨(R u65 Z449 65),(R u92 Z1369 92),Z2252,Z3458⟩,⟨Z664,Z1777,Z2440,Z3733⟩,⟨(R Z966 u81 81),(R u98 Z1950 98),Z2710,Z3883⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4115,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1212,(R u34 Z2134 34),(R u127 (R u125 Z3164 125) 127)⟩,⟨Z520,Z1447,Z2277,Z3542⟩,⟨Z718,(R u34 Z1811 34),(R Z2487 u128 128),Z3774⟩,⟨Z1037,(R Z2006 u111 111),(R u62 Z2768 62),Z3918⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3929,(R u1 Z12 1),(R u1 Z12 1)⟩,Z1051,Z2013,(R (R Z2800 u114 114) u126 126)⟩,⟨⟨(R Z326 u15 15),Z4124,(R Z326 u15 15),(R Z326 u15 15)⟩,Z1218,(R u98 Z2154 98),(R u62 Z3195 62)⟩,⟨Z542,(R Z1473 u61 61),(R Z2302 u61 61),Z3570⟩,⟨Z723,(R u98 Z1828 98),Z2525,Z3791⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3956,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u18 Z1083 18),Z2045,(R Z2908 u119 119)⟩,⟨⟨Z363,Z4160,Z363,Z363⟩,(R Z1259 u17 17),(R Z2195 u59 59),Z3317⟩,⟨(R Z588 u28 28),(R u96 Z1528 96),Z2336,Z3632⟩,⟨(R Z825 u79 79),(R Z1875 u33 33),(R Z2644 u123 123),Z3832⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4017,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1132,Z2070,(R u125 Z2957 125)⟩,⟨Z406,(R u92 (R u82 Z1325 82) 92),Z2230,Z3385⟩,⟨Z628,(R u98 Z1739 98),(R Z2378 u126 126),Z3684⟩,⟨(R Z940 u17 17),(R u34 Z1918 34),Z2681,Z3868⟩⟩,⟨⟨⟨Z247,Z4060,Z247,Z247⟩,Z1185,(R Z2112 u97 97),Z3071⟩,⟨Z460,(R u96 (R u92 Z1421 92) 96),Z2257,Z3496⟩,⟨(R Z670 u79 79),Z1789,Z2459,Z3741⟩,⟨(R u18 Z983 18),Z1971,(R u125 Z2735 125),(R (R Z3897 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3935,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1058,Z2021,Z2859⟩,⟨⟨Z333,Z4131,Z333,Z333⟩,(R u96 Z1225 96),(R u98 Z2161 98),(R u62 (R Z3200 u61 61) 62)⟩,⟨Z558,(R u125 Z1493 125),(R u125 Z2310 125),Z3577⟩,⟨Z792,(R u98 Z1838 98),Z2594,Z3801⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z3963 u15 15) u79 79),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z1103 82),Z2052,Z2912⟩,⟨Z373,Z1267,Z2205,Z3323⟩,⟨(R u92 Z597 92),(R u96 Z1540 96),(R u62 Z2343 62),Z3639⟩,⟨(R u82 Z907 82),Z1887,Z2652,Z3839⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4039,(R u1 Z213 1),(R u1 Z213 1)⟩,(R Z1154 u55 55),Z2083,Z2969⟩,⟨(R u1 Z424 1),Z1341,Z2236,Z3432⟩,⟨(R Z640 u15 15),Z1754,(R u63 Z2388 63),Z3703⟩,⟨Z951,(R u98 Z1936 98),Z2693,Z3876⟩⟩,⟨⟨⟨Z275,Z4104,Z275,Z275⟩,Z1192,Z2117,(R (R Z3094 u28 28) u59 59)⟩,⟨Z486,(R u96 (R u92 Z1427 92) 96),Z2262,Z3524⟩,⟨Z677,(R Z1794 u97 97),Z2474,Z3759⟩,⟨(R u92 (R u82 Z1007 82) 92),(R Z1983 u55 55),(R Z2749 u119 119),Z3908⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R (R Z3940 u15 15) u79 79),(R u1 Z101 1),(R u1 Z101 1)⟩,(R Z1070 u81 81),Z2030,(R Z2881 u55 55)⟩,⟨⟨(R Z347 u79 79),Z4138,(R Z347 u79 79),(R Z347 u79 79)⟩,Z1235,Z2172,(R u63 Z3246 63)⟩,⟨(R Z563 u79 79),(R u62 Z1507 62),(R u125 Z2322 125),Z3591⟩,⟨Z816,Z1852,(R (R Z2616 u55 55) u59 59),Z3809⟩⟩,⟨⟨⟨Z176,(R (R Z3970 u15 15) u79 79),Z176,Z176⟩,(R u82 Z1113 82),Z2057,(R (R Z2933 u59 59) u61 61)⟩,⟨Z384,(R Z1285 u81 81),(R (R Z2219 u111 111) u123 123),Z3331⟩,⟨(R u92 Z608 92),(R u63 Z1571 63),Z2356,Z3654⟩,⟨Z922,(R Z1899 u97 97),Z2656,Z3858⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4045,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1161,Z2093,(R u62 Z2978 62)⟩,⟨(R u65 Z443 65),(R (R Z1364 u28 28) u59 59),Z2242,Z3446⟩,⟨Z652,Z1766,(R u63 Z2399 63),Z3721⟩,⟨Z962,(R u98 Z1944 98),(R Z2699 u114 114),Z3880⟩⟩,⟨⟨⟨Z293,Z4110,Z293,Z293⟩,(R Z1208 u32 32),(R u34 Z2126 34),(R u127 (R u125 Z3161 125) 127)⟩,⟨Z504,(R u96 (R u92 Z1438 92) 96),Z2273,Z3538⟩,⟨Z697,(R u34 Z1801 34),(R (R Z2484 u111 111) u128 128),Z3763⟩,⟨Z1023,Z1991,(R u62 Z2761 62),Z3914⟩⟩⟩,⟨⟨⟨⟨Z113,Z3950,Z113,Z113⟩,Z1076,Z2041,Z2898⟩,⟨⟨Z353,Z4155,Z353,Z353⟩,Z1247,Z2183,(R u63 (R u62 Z3267 62) 63)⟩,⟨Z569,(R u62 Z1519 62),Z2331,Z3596⟩,⟨(R u96 Z820 96),Z1867,Z2624,Z3828⟩⟩,⟨⟨⟨(R Z191 u66 66),(R (R Z3976 u15 15) u79 79),(R Z191 u66 66),(R Z191 u66 66)⟩,(R u82 Z1120 82),Z2063,(R u125 Z2944 125)⟩,⟨Z402,(R u18 Z1297 18),Z2223,Z3339⟩,⟨Z624,(R (R u96 (R Z1656 u95 95) 96) u128 128),Z2364,Z3675⟩,⟨Z934,Z1905,(R Z2673 u50 50),Z3862⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4054,(R u65 Z237 65),(R u65 Z237 65)⟩,(R (R Z1179 u95 95) u119 119),Z2102,Z3007⟩,⟨(R u65 Z450 65),(R u92 Z1370 92),Z2253,Z3488⟩,⟨(R Z665 u79 79),Z1778,Z2446,Z3735⟩,⟨(R Z967 u81 81),Z1955,(R (R Z2721 u55 55) u61 61),Z3884⟩⟩,⟨⟨⟨Z300,Z4118,Z300,Z300⟩,(R u96 Z1213 96),(R u98 Z2145 98),(R u127 (R u125 Z3165 125) 127)⟩,⟨Z522,Z1455,Z2285,Z3543⟩,⟨Z719,(R u34 Z1813 34),Z2488,Z3784⟩,⟨Z1038,(R (R Z2008 u111 111) u119 119),Z2782,(R (R Z3919 u15 15) u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z3930,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,Z1052,Z2016,(R (R Z2801 u114 114) u126 126)⟩,⟨⟨Z329,Z4127,Z329,Z329⟩,(R u96 Z1222 96),(R u98 Z2157 98),(R u62 Z3197 62)⟩,⟨Z547,(R u125 Z1480 125),Z2307,Z3572⟩,⟨Z777,(R u98 Z1829 98),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3792⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3957,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u18 Z1087 18),Z2046,(R (R Z2909 u119 119) u128 128)⟩,⟨⟨Z365,Z4162,Z365,Z365⟩,Z1262,(R Z2196 u59 59),Z3318⟩,⟨(R Z590 u28 28),(R u96 Z1529 96),(R u62 Z2337 62),Z3633⟩,⟨(R u18 Z890 18),Z1880,(R (R Z2645 u119 119) u123 123),Z3833⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4032,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1140,Z2076,(R Z2962 u123 123)⟩,⟨(R u1 Z417 1),(R u92 (R u82 Z1328 82) 92),Z2232,Z3397⟩,⟨Z637,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R Z2379 u126 126),Z3686⟩,⟨(R Z941 u17 17),(R u34 Z1922 34),Z2682,Z3873⟩⟩,⟨⟨⟨Z249,Z4061,Z249,Z249⟩,Z1186,(R Z2114 u97 97),Z3085⟩,⟨Z471,(R u92 Z1424 92),Z2258,Z3506⟩,⟨Z671,Z1790,Z2460,Z3756⟩,⟨(R u82 Z997 82),(R Z1979 u55 55),(R u125 Z2743 125),Z3902⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z3936,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,Z1063,Z2027,Z2875⟩,⟨⟨Z336,Z4135,Z336,Z336⟩,(R u96 Z1226 96),Z2166,(R u62 (R Z3201 u61 61) 62)⟩,⟨(R Z559 u79 79),(R Z1494 u95 95),(R u125 Z2312 125),Z3578⟩,⟨Z795,(R u98 Z1839 98),Z2598,Z3803⟩⟩,⟨⟨⟨Z146,(R (R Z3964 u15 15) u79 79),Z146,Z146⟩,(R u82 Z1107 82),Z2053,Z2920⟩,⟨Z374,Z1273,Z2211,Z3325⟩,⟨(R u92 Z601 92),(R Z1551 u126 126),(R u62 Z2345 62),Z3641⟩,⟨(R u82 Z910 82),Z1892,Z2653,Z3840⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4040,(R u65 Z221 65),(R u65 Z221 65)⟩,(R Z1155 u55 55),(R Z2086 u33 33),(R u62 Z2971 62)⟩,⟨(R u1 Z426 1),Z1353,Z2239,Z3437⟩,⟨(R Z644 u15 15),Z1763,(R u63 Z2390 63),Z3716⟩,⟨Z952,(R u98 Z1937 98),(R Z2695 u114 114),Z3877⟩⟩,⟨⟨⟨Z281,Z4105,Z281,Z281⟩,Z1198,(R u34 Z2119 34),(R (R Z3096 u28 28) u59 59)⟩,⟨Z491,(R u96 (R u92 Z1432 92) 96),Z2266,Z3525⟩,⟨Z681,(R Z1795 u97 97),Z2476,Z3760⟩,⟨(R u82 Z1009 82),(R Z1984 u55 55),Z2753,Z3909⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3944,(R u1 Z102 1),(R u1 Z102 1)⟩,(R Z1071 u81 81),Z2031,(R Z2883 u55 55)⟩,⟨⟨(R Z348 u79 79),Z4139,(R Z348 u79 79),(R Z348 u79 79)⟩,Z1236,Z2175,(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63)⟩,⟨(R Z564 u79 79),Z1508,(R Z2324 u111 111),Z3593⟩,⟨(R u96 Z817 96),Z1854,(R (R Z2619 u55 55) u59 59),Z3823⟩⟩,⟨⟨⟨Z187,(R (R Z3971 u15 15) u79 79),Z187,Z187⟩,(R u82 Z1114 82),Z2058,(R (R Z2934 u59 59) u61 61)⟩,⟨Z387,(R Z1286 u81 81),(R Z2220 u123 123),Z3333⟩,⟨(R u92 Z610 92),(R u96 (R u92 Z1643 92) 96),Z2357,Z3661⟩,⟨Z924,(R Z1900 u97 97),Z2664,Z3859⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4046,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1167,Z2094,Z2994⟩,⟨(R u65 Z446 65),(R (R Z1366 u28 28) u59 59),Z2243,Z3447⟩,⟨Z653,(R Z1768 u33 33),(R Z2404 u15 15),Z3722⟩,⟨Z963,(R u98 Z1948 98),Z2700,Z3881⟩⟩,⟨⟨⟨(R Z294 u66 66),Z4112,(R Z294 u66 66),(R Z294 u66 66)⟩,(R u96 Z1210 96),(R u34 Z2128 34),(R u127 (R u125 Z3162 125) 127)⟩,⟨(R Z510 u66 66),(R u96 (R u92 Z1439 92) 96),Z2275,Z3539⟩,⟨Z699,(R u34 Z1802 34),(R (R Z2485 u111 111) u128 128),Z3764⟩,⟨Z1027,Z1997,(R u62 Z2762 62),Z3915⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3951,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u18 Z1077 18),Z2042,Z2904⟩,⟨⟨Z357,Z4156,Z357,Z357⟩,Z1248,(R Z2191 u59 59),(R u63 Z3269 63)⟩,⟨Z572,(R u62 Z1520 62),(R u62 Z2332 62),Z3601⟩,⟨Z821,Z1868,Z2630,Z3829⟩⟩,⟨⟨⟨Z194,(R (R Z3977 u15 15) u79 79),Z194,Z194⟩,Z1126,Z2064,Z2946⟩,⟨Z403,(R u18 Z1306 18),Z2224,Z3341⟩,⟨Z625,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2368,Z3680⟩,⟨Z935,(R u34 Z1906 34),Z2678,Z3863⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4055,(R u65 Z238 65),(R u65 Z238 65)⟩,(R (R Z1180 u95 95) u119 119),Z2103,(R (R Z3013 u114 114) u126 126)⟩,⟨(R u65 Z452 65),(R u92 Z1375 92),Z2254,Z3489⟩,⟨(R Z666 u79 79),Z1779,Z2448,Z3737⟩,⟨(R Z969 u81 81),Z1958,(R (R Z2722 u55 55) u61 61),Z3885⟩⟩,⟨⟨⟨Z310,Z4119,Z310,Z310⟩,Z1215,(R u98 Z2148 98),(R u127 (R u125 Z3166 125) 127)⟩,⟨Z528,(R Z1469 u61 61),(R Z2297 u61 61),Z3546⟩,⟨Z720,Z1824,Z2499,Z3786⟩,⟨Z1039,(R (R Z2009 u111 111) u119 119),Z2783,Z3923⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
