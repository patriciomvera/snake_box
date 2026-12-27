import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2570094 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 7852236853) (lf 1925227) (lf 133053792796736)) (node (lf 14161436819) (lf 102816283967642) (lf 16376463576) (lf 14161436819)) (node (lf 121508719730837) (lf 128656552321162) (lf 3244331) (lf 121508719730837)) (node (lf 4094009357) (lf 119311441764505) (lf 3375473) (lf 4094009357))) (node (node (lf 10134610055) (lf 101717107957927) (lf 1071986469458690218) (lf 10134610055)) (node (lf 5838921751) (lf 139101174472891) (lf 68727732019293) (lf 5838921751)) (node (lf 1482921) (lf 63228026216531) (lf 3277113) (lf 1482921)) (node (lf 1360113478899417126) (lf 122610245066955) (lf 3416479) (lf 1360113478899417126))) (node (node (lf 13624254603) (lf 106115288719529) (lf 16040935598) (lf 13624254603)) (node (lf 101715631349909) (lf 1581121) (lf 1958111) (lf 101715631349909)) (node (lf 11879653543) (lf 7852466261) (lf 3342661) (lf 11879653543)) (node (lf 4362477613) (lf 8389369885) (lf 138548666662936) (lf 4362477613))) (node (node (lf 11678113926) (lf 67624059232299) (lf 134156727894194) (lf 11678113926)) (node (lf 102814874558611) (lf 5839052807) (lf 3490073) (lf 102814874558611)) (node (lf 96218878664843) (lf 1540278906820018198) (lf 3342685) (lf 96218878664843)) (node (lf 133602945179827) (lf 23623073880) (lf 117659958689846) (lf 133602945179827)))) (node (node (node (lf 9799024774) (lf 16443154611) (lf 13355992207901063725098) (lf 1917034)) (node (lf 954862087250813074) (lf 35738222026781) (lf 134155989614776) (lf 954862087250813074)) (node (lf 8117414157133615890572) (lf 7315628109) (lf 3440943) (lf 8117414157133615890572)) (node (lf 11611234445) (lf 14564368537) (lf 3539313) (lf 11611234445))) (node (node (lf 13355901063) (lf 101167352135830) (lf 1941613) (lf 13355901063)) (node (lf 118207768879239) (lf 139100906021037) (lf 14020088513050675347516) (lf 118207768879239)) (node (lf 3691372583) (lf 133605361361107) (lf 3522875) (lf 3691372583)) (node (lf 97318524510375) (lf 999920078253867210) (lf 3441023) (lf 97318524510375))) (node (node (lf 11476885643) (lf 12416639145) (lf 24696913968) (lf 11476885643)) (node (lf 7969822190145161576584) (lf 175926222979120) (lf 3227907) (lf 7969822190145161576584)) (node (lf 11879653513) (lf 16443416787) (lf 3227987) (lf 11879653513)) (node (lf 106114751783081) (lf 121510733389981) (lf 1277980) (lf 106114751783081))) (node (node (lf 1812111379) (lf 11584825526706189451290) (lf 1675403390463148084) (lf 1812111379)) (node (lf 120409073885339) (lf 14564270279) (lf 3359007) (lf 120409073885339)) (node (lf 129204227498123) (lf 999917878962176198) (lf 3440993) (lf 129204227498123)) (node (lf 102816619585683) (lf 7718396003) (lf 138550679928886) (lf 102816619585683)))) (node (node (node (lf 1543626759) (lf 16443220149) (lf 131407546245291) (lf 128657491050586)) (node (lf 1677910023) (lf 68723839311925) (lf 8389615675) (lf 1677910023)) (node (lf 19193315342) (lf 13758980237) (lf 3309875) (lf 19193315342)) (node (lf 15906250925) (lf 50033349713947) (lf 3309941) (lf 15906250925))) (node (node (lf 109962438189190) (lf 35737953558581) (lf 8389501005) (lf 109962438189190)) (node (lf 819738705199775878) (lf 106115557073053) (lf 139104664527037) (lf 819738705199775878)) (node (lf 100616656707719) (lf 133605361344659) (lf 3408193) (lf 100616656707719)) (node (lf 1071953480082866342) (lf 999919527894007962) (lf 85772107743256) (lf 1071953480082866342))) (node (node (lf 112161729912970) (lf 12416622745) (lf 13651140117479000129586) (lf 112161729912970)) (node (lf 3959660571) (lf 106115489988768) (lf 3350935) (lf 3959660571)) (node (lf 8560118009301034123400) (lf 16443482325) (lf 3424599) (lf 8560118009301034123400)) (node (lf 1466419) (lf 1135028616763703500) (lf 133051376877596) (lf 1466419))) (node (node (lf 3422773267) (lf 103916399648939) (lf 16443662517) (lf 3422773267)) (node (lf 33537051025429) (lf 15638012041) (lf 3490079) (lf 33537051025429)) (node (lf 129205167022219) (lf 999917328870719638) (lf 3359079) (lf 129205167022219)) (node (lf 837769598330101906) (lf 6644359207) (lf 119859250413626) (lf 837769598330101906)))) (node (node (node (lf 9597689991) (lf 1396146674501828646) (lf 131407411962059) (lf 138554169589866)) (node (lf 3691175955) (lf 95509714816837451367415836) (lf 8255266907) (lf 3691175955)) (node (lf 12886220956) (lf 1712332) (lf 3506487) (lf 12886220956)) (node (lf 26941189349415) (lf 122610379350171) (lf 3187075) (lf 26941189349415))) (node (node (lf 2885902347) (lf 11511056563710483300376) (lf 130307900154029) (lf 2885902347)) (node (lf 10330573028832560988168) (lf 139100905906333) (lf 139104597409980) (lf 10330573028832560988168)) (node (lf 1384489) (lf 5973385299) (lf 3547567) (lf 1384489)) (node (lf 1450033) (lf 6241869853) (lf 1245208) (lf 1450033))) (node (node (lf 3154239499) (lf 12416524441) (lf 134706483716275) (lf 3154239499)) (node (lf 3959644171) (lf 1745097) (lf 3547567) (lf 3959644171)) (node (lf 58827831861259) (lf 48934106587159) (lf 3391835) (lf 58827831861259)) (node (lf 11289668611578937106450) (lf 1135028616360984732) (lf 1425454) (lf 11289668611578937106450))) (node (node (lf 12013723795) (lf 103366643826858) (lf 16443416757) (lf 12013723795)) (node (lf 121506840682651) (lf 120410282221707) (lf 3260709) (lf 121506840682651)) (node (lf 3288703019) (lf 5973401625) (lf 3539303) (lf 3288703019)) (node (lf 3825639475) (lf 1908841) (lf 1572928) (lf 3825639475))))) (node (node (node (node (lf 1138823) (lf 12416622771) (lf 59930564976683) (lf 138551351017536)) (node (lf 86321931657363) (lf 1548349) (lf 16376463544) (lf 86321931657363)) (node (lf 6936696433977169445004) (lf 1679437) (lf 3309867) (lf 6936696433977169445004)) (node (lf 7315365933) (lf 14564384969) (lf 3457393) (lf 7315365933))) (node (node (lf 11208351879) (lf 101717107957911) (lf 1071986469458493610) (lf 11208351879)) (node (lf 100615582834835) (lf 103916399665309) (lf 68727732019261) (lf 100615582834835)) (node (lf 1482925) (lf 63227757748243) (lf 3359035) (lf 1482925)) (node (lf 1360113478899417102) (lf 122610245066907) (lf 3359103) (lf 1360113478899417102))) (node (node (lf 10403045515) (lf 106115288719513) (lf 24696946792) (lf 10403045515)) (node (lf 119307817394325) (lf 1441187618913452080) (lf 1949918) (lf 119307817394325)) (node (lf 12416524455) (lf 7852499029) (lf 3244363) (lf 12416524455)) (node (lf 4362477609) (lf 105181121517887267174711324) (lf 100066027552796) (lf 4362477609))) (node (node (lf 149536802717708) (lf 67624059232283) (lf 134156727763122) (lf 149536802717708)) (node (lf 120407060603027) (lf 118210990497927) (lf 3522841) (lf 120407060603027)) (node (lf 129204361732267) (lf 122610110882003) (lf 3318163) (lf 129204361732267)) (node (lf 102816485367955) (lf 2883676) (lf 119858981978166) (lf 102816485367955)))) (node (node (node (lf 1105927) (lf 12685090997) (lf 13355992207350703931434) (lf 1982578)) (node (lf 954862087519248530) (lf 68723839311931) (lf 8389615731) (lf 954862087519248530)) (node (lf 1812127759) (lf 6241755149) (lf 3457327) (lf 1812127759)) (node (lf 15906218155) (lf 14564270233) (lf 3391859) (lf 15906218155))) (node (node (lf 13356032135) (lf 101167352037526) (lf 8389501035) (lf 13356032135)) (node (lf 118209782161559) (lf 139100906021021) (lf 14020088513050675216444) (lf 118209782161559)) (node (lf 3691307015) (lf 133605361377491) (lf 3277117) (lf 3691307015)) (node (lf 131403519221927) (lf 999920078253867162) (lf 3473791) (lf 131403519221927))) (node (node (lf 13624369291) (lf 12416639129) (lf 1990771) (lf 13624369291)) (node (lf 7969822190145161560200) (lf 106115557105825) (lf 3260675) (lf 7969822190145161560200)) (node (lf 15637815465) (lf 14832836821) (lf 3277139) (lf 15637815465)) (node (lf 97318457409704) (lf 139103053766813) (lf 117658213859356) (lf 97318457409704))) (node (node (lf 1812127763) (lf 11585104750433446281258) (lf 1675407238955171892) (lf 1812127763)) (node (lf 120409073868947) (lf 15638012103) (lf 3408159) (lf 120409073868947)) (node (lf 102816082649227) (lf 999917878962176150) (lf 3490145) (lf 102816082649227)) (node (lf 133603213631667) (lf 1917155) (lf 105565599039546) (lf 133603213631667)))) (node (node (node (lf 2617368583) (lf 1499191) (lf 130307900334283) (lf 133055537627226)) (node (lf 3691192343) (lf 35738221912093) (lf 8255332459) (lf 3691192343)) (node (lf 157231907782670) (lf 15906611405) (lf 3326259) (lf 157231907782670)) (node (lf 15906349229) (lf 12765696388745191374874) (lf 3342709) (lf 15906349229))) (node (node (lf 1812062219) (lf 35737953558569) (lf 8389500973) (lf 1812062219)) (node (lf 963853893275631750) (lf 139101174472877) (lf 139104664395965) (lf 963853893275631750)) (node (lf 100617059360903) (lf 981902380739747986) (lf 3473729) (lf 100617059360903)) (node (lf 1071953480082866318) (lf 1810525) (lf 100065759117336) (lf 1071953480082866318))) (node (node (lf 1171471) (lf 106115288604825) (lf 13651140117478999998514) (lf 1171471)) (node (lf 6107144219) (lf 106115221553312) (lf 3449251) (lf 6107144219)) (node (lf 1400875) (lf 14832803989) (lf 3490135) (lf 1400875)) (node (lf 63225610018867) (lf 995415378645057692) (lf 138548935098396) (lf 63225610018867))) (node (node (lf 5570256915) (lf 103916399648923) (lf 139104664576181) (lf 5570256915)) (node (lf 33537051025421) (lf 1663051) (lf 3522847) (lf 33537051025421)) (node (lf 1053937981860438154) (lf 1777753) (lf 3424615) (lf 1053937981860438154)) (node (lf 1089971177462849682) (lf 196819561496614) (lf 128655343566906) (lf 1089971177462849682)))) (node (node (node (lf 10134560903) (lf 1396146674501828630) (lf 131407411962027) (lf 138554706460786)) (node (lf 5838659603) (lf 106115557187765) (lf 8255266875) (lf 5838659603)) (node (lf 12886220952) (lf 1712328) (lf 3522871) (lf 12886220952)) (node (lf 26941189316623) (lf 121510733439179) (lf 3219847) (lf 26941189316623))) (node (node (lf 5033385995) (lf 106115288719541) (lf 130307833036972) (lf 5033385995)) (node (lf 101715094462613) (lf 7084401006900703232156) (lf 139104597278908) (lf 101715094462613)) (node (lf 3825541159) (lf 6241820755) (lf 3178821) (lf 3825541159)) (node (lf 4362477615) (lf 68725718605853) (lf 117657945423896) (lf 4362477615))) (node (node (lf 3154239495) (lf 7084382990303170461848) (lf 134706483585203) (lf 3154239495)) (node (lf 6107127819) (lf 1745101) (lf 3383707) (lf 6107127819)) (node (lf 10994520702001000833034) (lf 48934106488855) (lf 3440987) (lf 10994520702001000833034)) (node (lf 11289920815357093109778) (lf 14967070935) (lf 102266795671606) (lf 11289920815357093109778))) (node (node (lf 14161207443) (lf 103366643826842) (lf 1135041812513849524) (lf 14161207443)) (node (lf 103914386186389) (lf 129206375243915) (lf 3309861) (lf 103914386186389)) (node (lf 4094009387) (lf 5973385241) (lf 3391851) (lf 4094009387)) (node (lf 4094107701) (lf 860233) (lf 117660629778496) (lf 4094107701))))) (node (node (node (node (lf 1204359) (lf 12685058227) (lf 13355992207901063921738) (lf 1753174)) (node (lf 99516339658901) (lf 35738222026805) (lf 16376332472) (lf 99516339658901)) (node (lf 8117414157133615939724) (lf 6241755211) (lf 3359023) (lf 8117414157133615939724)) (node (lf 11879686315) (lf 119311441666201) (lf 3482023) (lf 11879686315))) (node (node (lf 13355835527) (lf 100617327796375) (lf 1062978719843958954) (lf 13355835527)) (node (lf 118207768879251) (lf 139100906021045) (lf 68727731888189) (lf 118207768879251)) (node (lf 12081004712) (lf 12470404365078758055954) (lf 3391803) (lf 12081004712)) (node (lf 1360113478899384334) (lf 122610245001371) (lf 3383707) (lf 1360113478899384334))) (node (node (lf 11476787339) (lf 12953526455) (lf 202317388120112) (lf 11476787339)) (node (lf 7969822190145161576596) (lf 175926223011896) (lf 3162371) (lf 7969822190145161576596)) (node (lf 15637749927) (lf 14564368595) (lf 3260747) (lf 15637749927)) (node (lf 532529) (lf 139103053766869) (lf 102265050841116) (lf 532529))) (node (node (lf 149536802717704) (lf 32439015923739) (lf 133605831098546) (lf 149536802717704)) (node (lf 102814874558603) (lf 13423403142) (lf 3244315) (lf 102814874558603)) (node (lf 102815948431499) (lf 119311441748119) (lf 3375457) (lf 102815948431499)) (node (lf 133603213615283) (lf 2883672) (lf 128655075131446) (lf 133603213615283)))) (node (node (node (lf 1006706695) (lf 16443187381) (lf 131407546245347) (lf 2064508)) (node (lf 1237015) (lf 68723570860061) (lf 8389615723) (lf 1237015)) (node (lf 19193348118) (lf 14832738507) (lf 3506479) (lf 19193348118)) (node (lf 12685025453) (lf 977398781112287384) (lf 3424627) (lf 12685025453))) (node (node (lf 92919001325703) (lf 100617260679318) (lf 7315742797) (lf 92919001325703)) (node (lf 118209782145171) (lf 106115557138589) (lf 14020088513050138345532) (lf 118209782145171)) (node (lf 100617059377319) (lf 120410953375891) (lf 3350935) (lf 100617059377319)) (node (lf 131403384971431) (lf 999920078253801626) (lf 3506559) (lf 131403384971431))) (node (node (lf 13624500363) (lf 106115288703129) (lf 67627683307571) (lf 13624500363)) (node (lf 1269787) (lf 106115490054320) (lf 3293443) (lf 1269787)) (node (lf 15637881001) (lf 16443449557) (lf 3342675) (lf 15637881001)) (node (lf 105564995961004) (lf 139103053717661) (lf 119857237147676) (lf 105564995961004))) (node (node (lf 3422740499) (lf 11585104750433446281242) (lf 16980549875) (lf 3422740499)) (node (lf 120409073868939) (lf 13490512009) (lf 3440927) (lf 120409073868939)) (node (lf 129205167055019) (lf 972895731106496662) (lf 3514795) (lf 129205167055019)) (node (lf 133602945163411) (lf 1982691) (lf 1523770) (lf 133602945163411)))) (node (node (node (lf 4764852231) (lf 31339772796951) (lf 130307900334251) (lf 138553095848026)) (node (lf 5838675991) (lf 68723839311917) (lf 8255332443) (lf 5838675991)) (node (lf 106113677893785) (lf 15906480269) (lf 3359031) (lf 106113677893785)) (node (lf 15906218125) (lf 122610379350227) (lf 3252619) (lf 15906218125))) (node (node (lf 2885804043) (lf 35737953558553) (lf 139104127639757) (lf 2885804043)) (node (lf 1253401) (lf 139101174472861) (lf 139104127525053) (lf 1253401)) (node (lf 95668787273862) (lf 1089988771796639890) (lf 3506497) (lf 95668787273862)) (node (lf 1071953480082833550) (lf 6241869901) (lf 102264782405656) (lf 1071953480082833550))) (node (node (lf 122887) (lf 12953526441) (lf 13651140116928103333938) (lf 122887)) (node (lf 3959644179) (lf 178126521466952) (lf 3482023) (lf 3959644179)) (node (lf 58827831877675) (lf 16443416725) (lf 3539287) (lf 58827831877675)) (node (lf 63225878470707) (lf 1135028616763703452) (lf 100067235512366) (lf 63225878470707))) (node (node (lf 12013707411) (lf 103916399583387) (lf 16980549845) (lf 12013707411)) (node (lf 88521223397525) (lf 1486237360156401674) (lf 3178789) (lf 88521223397525)) (node (lf 1053944578930204810) (lf 5973401685) (lf 3457383) (lf 1053944578930204810)) (node (lf 1089973376486105234) (lf 196819561267238) (lf 133053390143546) (lf 1089973376486105234)))) (node (node (node (lf 11208302727) (lf 1396146674501730326) (lf 131407411765419) (lf 11208302727)) (node (lf 3691175943) (lf 106115557187757) (lf 8255135803) (lf 3691175943)) (node (lf 160532187676712) (lf 1728595) (lf 3178809) (lf 160532187676712)) (node (lf 25841409253391) (lf 121510733439131) (lf 3375485) (lf 25841409253391))) (node (node (lf 9597722763) (lf 101717107974297) (lf 138554371571884) (lf 9597722763)) (node (lf 101715631349911) (lf 9298010295745849426076) (lf 139104060407996) (lf 101715631349911)) (node (lf 3288670217) (lf 7852433491) (lf 3227973) (lf 3288670217)) (node (lf 4362477615) (lf 8389369941) (lf 119856968712216) (lf 4362477615))) (node (node (lf 9597698182) (lf 1531963) (lf 133605898215603) (lf 9597698182)) (node (lf 6107389979) (lf 14228750536) (lf 3457297) (lf 6107389979)) (node (lf 10994736881380184383498) (lf 1540279456911474710) (lf 3490139) (lf 10994736881380184383498)) (node (lf 102816619602099) (lf 14967062742) (lf 105565330604086) (lf 102816619602099))) (node (node (lf 12013756563) (lf 103366643761306) (lf 16443449529) (lf 12013756563)) (node (lf 121508719730843) (lf 129207314768011) (lf 3326245) (lf 121508719730843)) (node (lf 7315234859) (lf 5973286937) (lf 3457387) (lf 7315234859)) (node (lf 7852204085) (lf 15638012073) (lf 119859653066816) (lf 7852204085))))) (node (node (node (node (lf 1204363) (lf 12148170901) (lf 13355992207901063921706) (lf 1785946)) (node (lf 117108525703317) (lf 35738222026797) (lf 15571026104) (lf 117108525703317)) (node (lf 8117414155484147122316) (lf 7315497035) (lf 3408175) (lf 8117414155484147122316)) (node (lf 12684992683) (lf 14564384921) (lf 3506545) (lf 12684992683))) (node (node (lf 11208417415) (lf 101167352135846) (lf 1071985919098699946) (lf 11208417415)) (node (lf 100615582834823) (lf 103916399599773) (lf 14020088513050675347548) (lf 100615582834823)) (node (lf 1368103) (lf 12470512453668838203410) (lf 3506491) (lf 1368103)) (node (lf 1360112928808026126) (lf 120410684874907) (lf 3408255) (lf 1360112928808026126))) (node (node (lf 13624270987) (lf 101717107875993) (lf 24696946736) (lf 13624270987)) (node (lf 7969822186296669536392) (lf 175926223011888) (lf 3187075) (lf 7969822186296669536392)) (node (lf 12416589993) (lf 14832804051) (lf 3342667) (lf 12416589993)) (node (lf 106114751783085) (lf 139103053766861) (lf 105563585773596) (lf 106114751783085))) (node (node (lf 1204243) (lf 67623924949019) (lf 2007157) (lf 1204243)) (node (lf 120407060603019) (lf 5973286921) (lf 3277083) (lf 120407060603019)) (node (lf 129205167038635) (lf 122610110881943) (lf 3408225) (lf 129205167038635)) (node (lf 133602810945683) (lf 1859683) (lf 133053121708086) (lf 133602810945683)))) (node (node (node (lf 4764803079) (lf 12685058197) (lf 131407546245323) (lf 138552827412566)) (node (lf 1677910035) (lf 35738221977629) (lf 8389615707) (lf 1677910035)) (node (lf 19193348110) (lf 15906480331) (lf 3522863) (lf 19193348110)) (node (lf 11879686285) (lf 1794139) (lf 3178869) (lf 11879686285))) (node (node (lf 110511187370119) (lf 1515577) (lf 7315742765) (lf 110511187370119)) (node (lf 118209782145159) (lf 139101174472885) (lf 139104664527069) (lf 118209782145159)) (node (lf 96218610196615) (lf 133605092909203) (lf 3375425) (lf 96218610196615)) (node (lf 792729753094504590) (lf 990912328639266970) (lf 3539327) (lf 792729753094504590))) (node (node (lf 7453250302387237781643) (lf 12953526453) (lf 63228563054643) (lf 7453250302387237781643)) (node (lf 1946378251) (lf 106115490054304) (lf 3326211) (lf 1946378251)) (node (lf 15637749897) (lf 14564368533) (lf 3359063) (lf 15637749897)) (node (lf 105564995961000) (lf 139103053652125) (lf 128653330300956) (lf 105564995961000))) (node (node (lf 5570224147) (lf 11585104749883086422042) (lf 16443662549) (lf 5570224147)) (node (lf 981870491076804746) (lf 15638143177) (lf 3473695) (lf 981870491076804746)) (node (lf 129204361715851) (lf 999917878962077846) (lf 3539297) (lf 129204361715851)) (node (lf 133603213598867) (lf 7047241799) (lf 117660227125306) (lf 133603213598867)))) (node (node (node (lf 2617434119) (lf 31339772698647) (lf 130307900137643) (lf 133056611369066)) (node (lf 47832447000599) (lf 68723839311901) (lf 8255332411) (lf 47832447000599)) (node (lf 10805805208) (lf 8707854109071898132620) (lf 3424567) (lf 10805805208)) (node (lf 1433647) (lf 122610379350219) (lf 3449251) (lf 1433647))) (node (node (lf 5033287691) (lf 11511025036863824265240) (lf 139104127639725) (lf 5033287691)) (node (lf 10330573028832560988180) (lf 139100905971869) (lf 139104597410012) (lf 10330573028832560988180)) (node (lf 100066833784966) (lf 1089990970819895442) (lf 3522881) (lf 100066833784966)) (node (lf 1071952929991475342) (lf 8389369947) (lf 105563317338136) (lf 1071952929991475342))) (node (node (lf 385039) (lf 12953526425) (lf 134706483716307) (lf 385039)) (node (lf 6107127827) (lf 1679561) (lf 3514795) (lf 6107127827)) (node (lf 58827831894059) (lf 1761367) (lf 3359067) (lf 58827831894059)) (node (lf 63225610002451) (lf 1135028616763637916) (lf 105564793733166) (lf 63225610002451))) (node (node (lf 10403111059) (lf 102816351084699) (lf 16980549813) (lf 10403111059)) (node (lf 103914654638235) (lf 129207314784459) (lf 3195173) (lf 103914654638235)) (node (lf 1417261) (lf 5973401673) (lf 3506535) (lf 1417261)) (node (lf 1482805) (lf 196819158614054) (lf 138550948364346) (lf 1482805)))) (node (node (node (lf 13355786375) (lf 1396146124410372118) (lf 1071986469458690250) (lf 13355786375)) (node (lf 5838659591) (lf 106115557187741) (lf 2072701) (lf 5838659591)) (node (lf 1417385) (lf 63227757764691) (lf 3211577) (lf 1417385)) (node (lf 11142049619144025096206) (lf 121510733373595) (lf 3391869) (lf 11142049619144025096206))) (node (node (lf 11476770955) (lf 12416639157) (lf 16040943791) (lf 11476770955)) (node (lf 119307817394327) (lf 9298023808193998979228) (lf 3129466) (lf 119307817394327)) (node (lf 3825541129) (lf 6241853525) (lf 3293509) (lf 3825541129)) (node (lf 401455) (lf 8389369933) (lf 128653061865496) (lf 401455))) (node (node (lf 11678113930) (lf 33539064422427) (lf 134156727894226) (lf 11678113930)) (node (lf 85232590957988797898440714) (lf 5839069255) (lf 3490065) (lf 85232590957988797898440714)) (node (lf 102816082665643) (lf 1540279456911376406) (lf 3244381) (lf 102816082665643)) (node (lf 100617462112403) (lf 23623073880) (lf 1490998) (lf 100617462112403))) (node (node (lf 14161240211) (lf 846779546229620890) (lf 15638143161) (lf 14161240211)) (node (lf 121508719763613) (lf 119860459298954) (lf 3162411) (lf 121508719763613)) (node (lf 4094042157) (lf 14564384981) (lf 3285391) (lf 4094042157)) (node (lf 4094074901) (lf 15638003880) (lf 128655746220096) (lf 4094074901))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x175e0df81c50bad 0x15c230ec0570345 0x169427445718b4a 0x14ba30fc52f09d3) (w 0x136429b46218b4a 0xb2426b85348a6f 0x33413d462389e2 0xe161c282dc8c4b)) (q (w 0x1592313c5a50a09 0x18ae088862989d2 0x136e26d85a3097d 0x12fc2b285a50b45) (w 0x148a317c3e50c5b 0x13542ba45238b4a 0x1884282457587ee 0x168c2d285808a0b))) (q (q (w 0x18ce26c84f28c63 0x15b426f4635821e 0x18de0b681b689bf 0x18e605381330455) (w 0xb2231dc6270b01 0x16b425f463d837a 0x12fc26c85ae8c7f 0x161427744f389e6)) (q (w 0x2a41b746418a16 0x126424d85f08153 0x191606e810e8c87 0x22323c1570345) (w 0xac09a464983de 0x6cc02384228c97 0x193e320810e8c9b 0x442312c2830c49)))) (q (q (q (w 0x80c0f846518126 0x61c0c584b88ca7 0x195e1c384868cab 0x44232cc46d08c5) (w 0x49232dc2c70c3e 0xaac13d465d849a 0x19862b6856a8cbf 0x134c28b46638a6a)) (q (w 0x145e31483e289a7 0x14c62cf85a10a61 0x38e07180e70011 0x1594073c5a50aad) (w 0x17c424785f68aaf 0x199e2d085248ccb 0x38c2f8466989d6 0x384072800881c7))) (q (q (w 0x1672071c0e30cd7 0x13442a0466d81ce 0x12fa337c4fd05aa 0x94c32e45a98b52) (w 0xe061c083848cbb 0x142a1c2c32b06d1 0x14cc0d2867189aa 0x14562d285148ce7)) (q (w 0x19de10e86758a5e 0x146233cc1d104d9 0x19ee278821d09ae 0x13b42a8c5970aa1) (w 0x153e2d2854e8cfb 0x16aa33fc4d309d9 0x142e25f850b0b0a 0x13642874681834a))))) (q (q (q (q (w 0x1a0e1e382dc8a1f 0x167a342c54f0ac9 0x135c27846878b42 0x1a261c3848489af) (w 0x13da345c1450249 0x13de08e851f0b36 0x13f228fc2530249 0x6da268c11d09a2)) (q (w 0x11b424244fd8086 0xb340c282788b37 0x11c4345468d853a 0x9ea347c485090e) (w 0x12413c46918542 0x189c2b2469384f6 0xf8c34bc1a50d2b 0x1a6e33182c68d33))) (q (q (w 0x108a34ec16d0361 0x11b4230469f82da 0x1a8e2d085588d43 0x22a352c46d0901) (w 0x40610783530202 0x190c2f9849d0c21 0xa2c14485d2841f 0xb1c31085a286a7)) (q (w 0x5ac0db4621897e 0x13de27b82368c87 0x13040b584fd04f9 0x1a9e103808a89fb) (w 0x1aa60d286410221 0x13c6278856d0b59 0x8a22d6c4f30221 0x160a355c0a303d2)))) (q (q (q (w 0x64c21146ad89aa 0x165c2c646af830e 0x1ac609485e28b1b 0x9ea359c1d104f1) (w 0x49235ac2030416 0x166426246b7828e 0x47400084f50d73 0x1af6141827a8d77)) (q (w 0xb1a2c5c5a10b15 0x235fc1a30a0a 0x5d2262c4c7098a 0x16842834175830a) (w 0x136429444c78a4a 0x124025842689b3 0x11402384268a0f 0x135626a85328a4b))) (q (q (w 0xf4a294c153036d 0x13542c146c186a2 0x160e1e2868289ab 0x1a0e075832d0761) (w 0x1b0e16286750435 0xeaa362c39d04f9 0x16142be46c781d6 0x61c0c681b28afb)) (q (w 0x1b2e0ea826c8d93 0xcd22bdc5a10af5 0x18ec0d146cd8692 0x1b3e15084ba8c77) (w 0xec2368c42b0959 0x10ac22346d38656 0x15ce2cb85728dab 0x165e013802b06e1)))))) (q (q (q (q (q (w 0xc0236bc34b05b9 0x12c18046d9861e 0x73c08f81cc8db7 0x73e1fc8486839b) (w 0xffa36ec20304b5 0x1b7e2408485029a 0x4d2370c14b090d 0x8b4371c2290286)) (q (w 0x435c853a8dcb 0x10fc1f5453b85aa 0x1b9e0f5822c8d73 0x9f2374c1eb0501) (w 0x19bc08e46eb853a 0xb4c0c682ce8cdf 0x1bbe1fe84808ddb 0xf5a34dc69b07c1))) (q (q (w 0x161a1eac3d505b6 0xcac1b543d78ada 0xf1c17b83ac8b0f 0x2a61c080a88de3) (w 0xf82379c35108bd 0xe0c24046f586f2 0x53424246f787fa 0x15c2ea46f98902)) (q (w 0x19f633e835c8bab 0x18a41f046fb821a 0xc341d546fd821a 0x25408646ff8762) (w 0x1c0e0f584648e03 0xf82382c5a109d5 0x1a8c2d3462d8c5a 0x1c260c984b68e0f)))) (q (q (q (w 0x1b6e1d586db0751 0x1c2e10d867f0221 0x1012386c2970589 0x432387c48d0856) (w 0x454167471181ba 0x156638285588e27 0x1c16104821104f1 0x432314c62907c9)) (q (w 0x155c1f0471581a2 0x13c408745578726 0x10d420f44f1897e 0xf5e1eb856a8e2f) (w 0x110a2b5c1eb08c1 0x19fc10d43fb87f6 0x1c660b886e88cff 0x1c4238dc46f08bd))) (q (q (w 0x12fa38ec49d09e6 0xf04316471f8b4e 0x4c4123822a8e43 0x1c961db862c8e47) (w 0x169a393c29f0e25 0x167e25f859f0b42 0x4322a0c54105a9 0xad438945a1819a)) (q (w 0x12a62ce84a88b4f 0x154a392c48f0e49 0x13642d745538ada 0x9be25f826f0e53) (w 0x1c32395c2e506d1 0x146a386c56f0a6e 0xa41b5451b8a72 0x1c341f0472d86d2))))) (q (q (q (q (w 0x1cbe10184848e1b 0x1b7a398c0a10435 0x146c10f473386a2 0x1cde1b984868e6b) (w 0x4d2395c72d0e55 0x1ce61138229004e 0x12fa39dc0a10219 0x15441ae46318c62)) (q (w 0x89a2b4c5690e7b 0x784230473f8482 0x14f416a474188e2 0x1d0e23684b68a7b) (w 0xf8a3a2c47d0451 0x12fc2d185a50aca 0x16961db848f0b47 0x12aa3a3c14507fd))) (q (q (w 0x784231474988ce 0x14fc16a474b88e2 0x14fe17b83a885ab 0x118a2cbc5970455) (w 0xe24242472f8e5e 0x15762b6855c8e9b 0x12fa3a7c0ed0761 0xdcc31647298e52)) (q (w 0x1ca6394826c8ea3 0x1c1e25f87070725 0xa023a9c29f04f5 0x8d41644755819a) (w 0x8a401382268eaf 0x1d6e12284848eb3 0x1b4a353c0750d4d 0xb042eb46d387b6)))) (q (q (q (w 0x1c8e05387228ebb 0x2266c4cd0001 0x132400044cf899e 0x626580008993) (w 0x472265c4f50239 0x13ec08e44f589f2 0x13e62d784be823b 0x137225fc5ab097d)) (q (w 0x15b427044dd8b0a 0x138e29c84e289c3 0x152227dc59909fd 0x165426444ff8b2a) (w 0x14e62ca853c8993 0x229ec57f0a89 0x15fc27a40018afe 0x13362b184cc89eb))) (q (q (w 0x144a16ac56305a9 0x14b426745138a5a 0x14b61118652899f 0x1b922a2c01d0269) (w 0x5ca2a4c00500f6 0xa042b1c27b030e 0x14ba2b6c00700fe 0x18c4223457f89b6)) (q (w 0x135626a84468b0b 0x1bca288c4cd0a21 0xd242324595868e 0x64c21d459988c2) (w 0x26c26745ab8976 0x13422d7c111013e 0x1a8c38f4631852a 0x1d7e35684468de7))))))) (q (q (q (q (q (q (w 0xcca3b0c07b0665 0x135416347638102 0x1d962bf82c889ab 0x7443b3c31d08c5) (w 0x1dae15084bc8ed3 0x1ba23b6c42b0b09 0x1bea2b1c1eb0ac6 0x135c086476f812a)) (q (w 0x14dc16247718c7e 0x1dd62ce84aa8ee7 0xd722bfc57f0589 0x8c0044777812e) (w 0x10cc218866e8ef3 0xb3c0c681ca8863 0x16ac25b443385a6 0x12da3bdc4750b57))) (q (q (w 0xc741b5477d88ea 0x34c1dd83928eff 0x152604085488f03 0x1e0e1e683cf05b9) (w 0x157e29c855f0785 0xc1618483050809 0x15ba331c66307c1 0xbf41d647738ee6)) (q (w 0xbf41d7478581da 0xa8413e478781da 0x15a62b483e08f13 0x9f43c5c20503e5) (w 0x145c086478d8502 0x1e46072827c8f1f 0x1fc19a479382e2 0xa2c3104795875a)))) (q (q (q (w 0x15b6040856c8f2f 0xa743ccc16704f9 0x1dfe046877e8f37 0x89a3cec3010759) (w 0xf041f1479f83d6 0x1e8e171836e8f43 0x12123d2c2450599 0x18b411787a786e6)) (q (w 0xdfc16e47a9858a 0xe2416e47ab8706 0x82423d47ad8716 0x1ec612b82d28f5f) (w 0xea23d9c47b0909 0x10d416e47958f2a 0x1ede12b84868f6b 0x120a3dcc28b0589))) (q (q (w 0x1c5a3ddc477047e 0xaa425e471785ee 0xa9425d47bd886e 0x9d421247bf88ee) (w 0xbdc3788435097a 0x1f0e1ed84c28f83 0x1f1613e807d03e5 0x104425887c784f2)) (q (w 0x1c5c26087c08f93 0x10923e5c3ed0f83 0x8fc24247cd87da 0x1f4618e836c8f9f) (w 0x1f4e15181dd04f5 0x11823eac21108f5 0x11c43e747458e8a 0x7ac0b382788f9f))))) (q (q (q (q (w 0x1f6619884648faf 0x4323edc5830e85 0xc3c1d447dd8126 0xf1c3a147df8626) (w 0xf6c3ef87aa8fc3 0xbac39547df8656 0x7ac13d47e386d2 0x11c40f284628fcb)) (q (w 0x1fa622084c28fcf 0x1f7e3d587df0fc1 0x1d0c25c82ab07a5 0x1d8c23047e188da) (w 0xa74166476388be 0x1fb60f587388fd7 0x1b7a3f7c14b07fd 0x12e23f8c2d908ea))) (q (q (w 0xde43bb47f3886e 0x1dee3bd82dc8eef 0x1df62c1877d05b9 0x33e08780cf0b5d) (w 0x16be104821104f5 0xf4a3fac11705a5 0x70c26847f785b2 0x33408747f98382)) (q (w 0x1ff605081108ff7 0x11a23ffc245059d 0x1b5a16ac2d50b22 0xd0416a4591861a) (w 0x3b438c42d58402 0xcbc056836a8683 0x12b416a84a69003 0x200e10281f085ab)))) (q (q (q (w 0x118a402c1ef0501 0x74422a41e783ce 0x20261a28336900f 0xf5e1f283d70891) (w 0x1212405c32106b9 0x64425c480d88ee 0x20461a6847a901f 0x48c0e548138906)) (q (w 0xc4402848158242 0x205e1fc84488623 0x5ac13e48198d5a 0x1c361e0870c9037) (w 0x207614b83c10d35 0x1b4240fc16d0501 0x36426746d1891a 0x36c266482181aa))) (q (q (w 0x81414040db81ae 0x3a413e482384fa 0xd341a2845e904b 0x20a60b6827c904f) (w 0x12ea415c3450665 0x5d40db482d840a 0xd143b04175836a 0x20be0f282788ec3)) (q (w 0x109c210830f05fd 0x1e5e24887969063 0x1182419c24d059d 0x49241ac1e508e2) (w 0x9e241bc29d0536 0xf8241cc27d00fa 0x34c087483b8aca 0x20fe09381a4907b)))))) (q (q (q (q (q (w 0x8240f948418a1e 0x211628781a29087 0x18ee36a81570c75 0x211e16e834b0755) (w 0x21260c68205057d 0xb22425c2250501 0x20241b746778cee 0x213603c80089013)) (q (w 0xdac427c2e905c9 0xcac232485186e2 0x117c104846490a7 0x5ec35d48558656) (w 0x21540f8846490af 0x5ac3c648598656 0x211e37f884690b7 0x10f233bc2350ced))) (q (q (w 0x131c135485d8626 0x12e418983d2898f 0x13ec265485f8976 0x21862c5845289f7) (w 0x862431c50f0341 0x6f43ab486583aa 0x141628281a08eaf 0x219e17782eb06dd)) (q (w 0x213a434c4b30fa9 0x213e1b8836b004a 0xeb2263c4c7034d 0x21ae3a78335068e) (w 0x15aa436c3e908a1 0x9c40f8456b88da 0x12e41868205084a 0x1092437c435096e)))) (q (q (q (w 0x12dc25c839b04e2 0x1b1625a86c490e3 0x21ce21384c10759 0xe8620783a10985) (w 0x1b1425d827310e5 0x130c1ca84ba8d8b 0xe84362841104e2 0x1d8c241865310e2)) (q (w 0x21bc16e87ab05de 0x11b4230845f0102 0xaa425c43a1904e 0x194c1018125086e) (w 0x2041d084850df2 0xe86236846108be 0x1b16210830f084d 0xd72437c0930b59))) (q (q (w 0x95409248718142 0x17b406885c890e7 0x21de1e083e090eb 0x21e629986ad0889) (w 0x284385487b8592 0x21f60de85f88e17 0x140a43fc1bd10f5 0x1daa440c15b099a)) (q (w 0x492441c4290766 0x1de2442c1c9038e 0x1de60d981b10086 0xcda443c27d1072) (w 0x8b2444c39d068e 0x9ea445c133014e 0x9e2446c281030e 0x50c0d8488f8416))))) (q (q (q (q (w 0x15c41f94891828e 0x225615487c69127 0x10ea44bc3470665 0x12ec25c88998626) (w 0x227621b84209137 0x9f244fc43f02c6 0x223a450c15f0d92 0xee42e9488f8406)) (q (w 0x1ae423048a3876e 0x229e2128440914b 0x2142454c3b90b89 0x1bfc18048ab865e) (w 0x4cc11643018762 0x20c621f8830915b 0x228c2e683c10c29 0x22be23684b89147))) (q (q (w 0x12ec25c816d1131 0x22c6106888f1133 0x20c2459c2a504f1 0x10fc31b483182da) (w 0x22d60b684268c6f 0x22423b3c4670ecd 0x95416948b782da 0xa6c45882ce9173)) (q (w 0xdac39680b09163 0x22f612782ce9177 0x130401080270369 0x22fe1158227109a) (w 0x120c24282ef0e8d 0xb643a384869183 0x230e460847b069a 0xc6618c82d70635)))) (q (q (q (w 0x844382804904f5 0x11641f6431b8412 0x20961558824918b 0x12e2463c2a10599) (w 0x231a464c477054a 0x124c26d48cb84aa 0x233e1248486919b 0x12fa15bc2b70975)) (q (w 0x8d43b248d18922 0xfa42ba84be91a7 0x91424345758926 0x116c04081f491ab) (w 0xde430248d78412 0x89a46dc5b911b3 0xacc16648dd8412 0x1140d848df838e))) (q (q (w 0x89c03c81f4808b 0x10fc26148e18456 0x19360b7864c91c7 0x6d2022c0450369) (w 0x1612472c14b028a 0xbac2434585838a 0xeac45148e786d2 0xa7c16748e98766)) (q (w 0xd943b048eb84ae 0x21a61a888688ec3 0xc42444c07f1111 0xf6c1c240418082) (w 0xe1621f869e8623 0x22b234fc11511d5 0x10fc32648ad815e 0x239e1c188e68c9b)))))))) (q (q (q (q (q (q (q (w 0x213a458c1231161 0xc030484f8042 0x123c3c0405f80be 0x1e061e387c080c3) (w 0x1f2a3e0c00710b5 0x62c21d47cb878e 0x23ae1d983aa90b7 0xb32476c3e907e5)) (q (w 0xb941b748ef8476 0x23ce460822a91e3 0x120a47ac14111c1 0x1b1421e48f78422) (w 0x1dc07748f98842 0x23f603b80b091f7 0x19b6030866d0955 0x8a247fc07704f5))) (q (q (w 0x62c13c49018156 0x1fb40a0879e9207 0x241e0af8886920b 0x1faa484c1dd0249) (w 0xd2423d490b838e 0x14ae27a852a921b 0xb32487c3f90911 0x244e12a89118392)) (q (w 0x20e413e804b01dd 0x5b421f8886922b 0x2466195872c922f 0xeb2048c091099d) (w 0xbf43a7491b81d2 0x1d263a48484923b 0xa0413e82a71211 0x248608b88b8923f)))) (q (q (q (w 0x8a2491c1eb04f1 0x24960f5879f004e 0x9c09889090451 0x24a617783fe924f) (w 0xbbc3f7492b890a 0xdc417486d68fdf 0xe7c48a42e986d6 0x11d41a584848daf)) (q (w 0x24be08b82ce925b 0x24c601180210455 0x24ce0f581dd08f5 0x149249ac133036d) (w 0x108249bc637087e 0x8a249cc8f90322 0xc74475493b815a 0x1b562c086d491d7))) (q (q (w 0x8ac05f83670165 0x24240a5814111aa 0x24f613d87a5059e 0x1d9e1c987670955) (w 0x1de249fc81311a9 0x136c3ba494181d6 0x75410d4775891e 0x251612481249287)) (q (w 0xd243964947847e 0x9ea4a4c81108f6 0x19cc161494b854a 0x1c2638484ba8ce7) (w 0x4fc17383750cdd 0xf941f1830b0302 0x18c03282c70592 0x13a426e852f0aca))))) (q (q (q (q (w 0x4b4115406589de 0x57c41c413f848e 0xb9e1ed86068303 0x89a185c1290bbd) (w 0x29c08b41df83be 0x3442e644dd8456 0x253608786450cdf 0x19ba4a7c46d0905)) (q (w 0xa8413c466f81ba 0x254e15084b892a3 0x255624b84930be5 0x16ee05080930b75) (w 0x17ba4abc0d30b89 0x17824acc5b5012a 0x16ce2dd85b3012a 0x13e22ddc6950345))) (q (q (w 0xba41d545e190c6 0x1a561ed832b0dfe 0x218e17582ef0621 0x215a4adc0a10439) (w 0x25760d281a1006a 0xb1a44ec1671139 0x8d4162495f837a 0xc5618a843c92c3)) (q (w 0x10f609d81fd0239 0x1824b1c245044d 0x8840d845598ab2 0xeec336496584f2) (w 0x492336c297091e 0x25a6128896784b2 0x5ca4b5c1eb08c5 0x18c24b6c6b90836)))) (q (q (q (w 0x1fe42c946318522 0xefc1de85408b27 0x11a21dfc5a3077b 0x109a0fec1fd0b26) (w 0x112c470446985fa 0x111c25083e28b27 0x14d433085330d5a 0x25be2be84068943)) (q (w 0xef23b6c48d0ed9 0xcc42314971899e 0x25d61b9862e92e7 0x166623285990665) (w 0x1d9a4bbc141026d 0x147a3b3c6870d46 0x147e16882d30562 0x1c4a4bcc0530369))) (q (q (w 0x147c4bdc2ad049a 0x25ec442451f822a 0x49c0d7451f8a3e 0x11c4127848492fb) (w 0x26061e085a292ff 0xf8a4c1c09d0989 0x9b429389858cc2 0x124414680d10782)) (q (w 0x1e3e1db878e8a4f 0x80c092498781ba 0x262e23684ba9313 0x26360a58147129d) (w 0x4da4c7c4290e85 0x26460d981b10046 0x264e29784e90fb9 0xf92235c33d08d5)))))) (q (q (q (q (q (w 0x26560a5848706e6 0x492365c4970d95 0x10dc45749978566 0x13e429b87a89333) (w 0x266e10b81108f53 0x12aa4c1c0991305 0x11ac22a499d876e 0xabc4cb446b88a2)) (q (w 0x267e0dc81a4932f 0x7c2439c24f10e5 0x19040d149a18102 0xedc06e87669347) (w 0x124406e86790922 0x6140c884228cf3 0x189c41f822a934b 0xb1c32d852f011a))) (q (q (w 0x230410488c2907f 0x83410584b8934f 0x11602288be9353 0x2245fc3e908a9) (w 0x1fbc4a749ab8146 0xbbc3c147ef8b36 0x26b62cd894f1316 0x24aa4d7c3b30b45)) (q (w 0x121a495c7bb08ee 0x49c1fa49b192ea 0x1dce117877287eb 0x1a6c22283b3131d) (w 0x166c4a7837307f2 0x1c7c2bd840a931f 0x73e0e784488817 0x26ce102820b044d)))) (q (q (q (w 0x8aa4dac12d11c1 0x26de0888127011a 0x26e623a840f0f29 0x26ee246848f0c21) (w 0x184a4dec1bb0d35 0x14440ed49bf8916 0x144631583e483b7 0x8ac0a98127033d)) (q (w 0xa0c066808d04fa 0x18cc163810f0222 0x6ec0cfc5370a1e 0x270609980448c57) (w 0x41a3c8c16b0f21 0x270e153891f0312 0x9ec1408187057d 0x132427280de938b))) (q (q (w 0x44432081a689cb 0xa04093808d02a6 0x18b2320c2270452 0x62c13e49c7891a) (w 0x123c3b349c98326 0x233646686188ecf 0x1ea625584670f51 0x136c29781c5058d)) (q (w 0x1ea62cf87a89397 0x12860e284a1058d 0x49c0cd81b50bb1 0x76a0cdc1b900a6) (w 0x239409241db80e2 0xa0c25089ca939b 0x6ec32d49cf84f6 0x27462ec865b80ae))))) (q (q (q (q (w 0x1041c48335075d 0x78c0838613090a 0xa8c04281e50412 0x5b430440418246) (w 0x1ff2042c0570bb2 0x14dc31e41e38a2e 0x14842b785d9046e 0x179427a83e302da)) (q (w 0x1ff20f1c13903c6 0x17642f281bb1346 0x78c092815f02ce 0x129413e8153010a) (w 0x128414182950522 0x1234247848b0082 0x1064e780b506ae 0x2842d649d39396))) (q (q (w 0x214215858493ab 0x20ea2c2c27d13aa 0xa0c2c2483b86e6 0x275e02b85ac8b0b) (w 0x16164e980410b09 0x136c29781c50591 0x13d4290823713b3 0x13e209cc0b50272)) (q (w 0x13d60dd8237908a 0x4940af85d90baa 0x4e44ba84850412 0xa4413e81530b0a) (w 0x1044e98283052a 0x129428b4041939e 0x1de42ec45218942 0x1cea2c2c1b90376)))) (q (q (q (w 0x3343b880cd0a42 0x175427845218142 0x6400e81b709e3 0x13c200cc0cd04ee) (w 0x49400c827902be 0x7642294019819a 0x156c2a0858d0a26 0x155c1c9837706ea)) (q (w 0x179c16e83210606 0x640fb847108f2 0x26c063802f005a 0x1214233878f011a) (w 0x178c1db848f12ea 0x3d407b85210012 0x33407280e101d2 0x1cea00cc25d0082))) (q (q (w 0x1762016c0a10cfe 0x57c297802f8c7a 0x178c39d812509d2 0x2842d285e28083) (w 0x1aca07ac0cd0ee2 0x123c2f1802d0082 0x33407480f701ea 0x1061538124805b)) (q (w 0x9f408381890249 0x964060802d0082 0x6600c822f04a2 0x23e2016c52b0531) (w 0x1832020c48508b2 0x67c27c40198032 0x122c2c285d900ae 0x1aac00486130c72))))))) (q (q (q (q (q (q (w 0x1e3a060c27703d6 0x15941c983e106b2 0xedc27584e90d46 0x269c11540f5891e) (w 0x334086808d0313 0x3d406041d983d6 0x92c0ec80cd0496 0x29c3c780e28183)) (q (w 0x3a40608229011a 0x92c12e80cd01ca 0x5144e189088183 0x120c05f80c30456) (w 0x492071c24b090a 0x41a07ac7231386 0x12aa14cc27d007e 0x27421acc3b7091e))) (q (q (w 0x52c115808d0362 0xa9c1388909028a 0x3d400482990506 0x24cc4088087090e) (w 0x1aac0f581dd01c6 0x1a2c24340878496 0x89c15182a7017e 0x21e043827b0452)) (q (w 0x30600c824b0182 0x186c0ec849509e5 0x185405389250452 0x1aac07280e90012) (w 0x92c06080870496 0x10e421140198032 0x30624789be810f 0x38e246848b0c2d)))) (q (q (q (w 0x46207ac2970b91 0xff424340198032 0x228c2d1429985ba 0x11e60b3808688a7) (w 0x170a00cc0190bf1 0x16b42b280a10f42 0xd72278c60d09b6 0x14741b984c500e6)) (q (w 0x7dc1048239090a 0x4ec00981b5110a 0x86c0298033024e 0x2843fe873b043e) (w 0x18320fbc1d10582 0x168c11cc5c90782 0xc2289c11509e7 0x4a410f403185e2))) (q (q (w 0x2843fe84ed09a6 0x14760e880570bbe 0x146c2a781f70bbd 0x7de2b785650c66) (w 0xf940b683730081 0xf8c1e085cf0ba2 0x14742ec890b03ee 0x95c05a848d0916)) (q (w 0x2143aa40418c1a 0x18cc2ef87fd0e76 0x183424683e30ade 0x14761e085c883ef) (w 0x106020823903ed 0x1baa0fbc513022a 0x49211cc7eb030a 0x514115431b8636))))) (q (q (q (q (w 0x1d6c24180bf0a27 0x24f414184ab08ce 0x1aac11c89090e46 0x18cc34381d90486) (w 0x90c1f1856f0ace 0x76630681150a3a 0x1d6c0a2831b0011 0x1a3405f80a70f6e)) (q (w 0x76418dc229044e 0x7660fb82430d56 0x30430a84950c35 0x7ac245860a8183) (w 0x7660ec81f70c1a 0x90c355831b0032 0x1bf200cc01903ee 0x1ff42f2431b81a6))) (q (q (w 0x8dc286848d09ae 0x176402b81bb0346 0x12ae0a9815f02ce 0x13d60a9805709e9) (w 0x147602988e51361 0x275414a82910271 0x13d42ec851d0f52 0x4e625581e5024a)) (q (w 0x1d4424283510f5d 0x78a09cc3b30272 0x49425082950522 0x2162468085016a) (w 0x2140f1c1e50c15 0xecc25581390916 0x4e64098486810b 0x9f42fc80850c19)))) (q (q (q (w 0x6408c80ff01f2 0x3fc07c827a810b 0x21414ac1190523 0x261428c40858032) (w 0x12860e880a10436 0x6ec11b848d0bd1 0x59c2ec85d50bca 0x54c250812502be)) (q (w 0x17e407f80f904fa 0x8bc00c83b30232 0x8de042825904a2 0xa444e2839907a9) (w 0x21400c8251046e 0x8de1a88932810b 0x271c02b862b0bfd 0x186a250c3e10ade))) (q (q (w 0x59c2ec84a1119a 0x15940a2890902be 0xdcc05f83e10456 0xecc12584850906) (w 0x9f4042823703d6 0x46400c80f901fe 0x764042c019052a 0x1a3c434848483b3)) (q (w 0x8a4113827b017e 0x90c1cc823903b2 0x21408a81f707aa 0x25c36140198032) (w 0xbbc1c64085846a 0x1214241834b03b3 0xa561db877483ef 0x7ca250c1bd0c41)))))) (q (q (q (q (q (w 0x38407c87bf1316 0x94424240e18556 0x10d402844ab88ee 0x1c0418173020e) (w 0x262c25e81f30316 0x20e37c812480a3 0x126430b44f588da 0x4a4340451d892a)) (q (w 0x14ae1dc85a28a43 0x4922abc22f0c79 0x240a2adc247047a 0x156c11445858552) (w 0xc6e1dc831a8ab7 0x1efc028c05104f5 0x20941e582ab01d2 0x62c3e245d58232))) (q (q (w 0x5cc41c45e78246 0x226c23b81f3000e 0x2041d745e78bce 0x12d421d81f3061e) (w 0x179c15482a504e6 0x1824249860a8877 0x9e434981728bcf 0x18ae15487988bff)) (q (w 0xd5c2eac5d507b9 0x182231cc4c10032 0xf8a33fc6070932 0xecc0a986818b76) (w 0x13ba345c4bd04fa 0x105c36c46a38ebe 0x1b341d7804d809a 0x3a425d898b097a)))) (q (q (q (w 0x105e41283cb0556 0x1304359c2fd0845 0xf7420b81188db3 0x1aac260801906ae) (w 0x183231cc6390496 0x1d5617386fd8b4a 0x1a9a3afc3db0c09 0x18d42b746a786aa)) (q (w 0x176402b83e30c6b 0x175c3404775819a 0x1dd413e81530bb2 0x1a063aa83dc8baf) (w 0x18cc31e899b0349 0x18f60dd85370a1e 0x1a0631c875f0d01 0x15c2eb45d58baa))) (q (q (w 0x14413e45d78bb2 0xff416e40518556 0x10d412c86570ebf 0x3842c285ff024a) (w 0x12ec25e847500a2 0x46415585d70766 0x1a042ea83870956 0x67c2c4844880a3)) (q (w 0x195c0dd805707f2 0x92c31c86050bf2 0xf8a028c5d900a2 0x49c34c40e18766) (w 0x1756325836c833f 0x20f22ebc8410455 0x24242ad46398c66 0x196c13081a28ab7))))) (q (q (q (q (w 0x16b427786710376 0x177c02b80a10ffa 0x9862ec86050bda 0x175a325c5f900a2) (w 0x175e2d684f9011a 0x13da340c0510bd9 0x69414782930276 0x143429a82c70592)) (q (w 0x13de24b85d68527 0x92c41f828b0c19 0x1dd62ec875d00ae 0xa0c3bcc98b0c15) (w 0x13de02b883f09ee 0x92c08c83cb0eba 0x1a043ba85d907ba 0x263c30541198c96))) (q (q (w 0x8a40e8826d092e 0x148c3568715011a 0xb1c297853309d2 0x92c2e488750512) (w 0xdcc1fc83d68a47 0x18521ebc59b129e 0x14bc2ab45338922 0x17e22abc4db0bae)) (q (w 0x127427c41198232 0x15c2ef82e70c7a 0x235c0a285d48baf 0x240432b84850456) (w 0xe1c2eb80ab0496 0x46402885ed0bb2 0x74435e40518bf2 0x134c297821f058e)))) (q (q (q (w 0x20fa08cc4ed09d2 0x4622eac0570376 0x177c05087fd0252 0x155a08cc1bb00ae) (w 0x19040f5860b0916 0x92c35584170c1a 0x4642ec81bb01d2 0xf74302805701d2)) (q (w 0xa3c03241198bb2 0x1ff40dd80a10cb6 0x181402b85c90bbe 0x18a032c1190bb2) (w 0x137c26b810f01e6 0x2d412582930baa 0x17242ec81bb0426 0x176408c806500ae))) (q (q (w 0x19633a895a80c7 0x1624079c373039d 0x19603282c88233 0x184a109c3b50b45) (w 0xa3e28e86110926 0xa4e154816504f9 0x105e001800501dd 0x137e09289091295)) (q (w 0x1f4c48f81650249 0x155e07580088a3b 0xaa4092463d81da 0x8240924641854a) (w 0x19d614b85d48c97 0x1762130c06304c1 0x18342f6828b0baa 0x1a06130824b00c6))))))))) (q (q (q (q (q (q (q (q (w 0x121c2cd814511c1 0xf2c0dd84f68eeb 0x176434083dd0bda 0x13de130824b00c6) (w 0x19d62fb86750b89 0x176433a83530ba9 0x1d7429145d58496 0x13dc13085d50bda)) (q (w 0x1274299406380c6 0xfe40c1844284c3 0x8cc1188657005a 0x14dc2c082c9045e) (w 0xb9c27c84db0a56 0x177c12e8755093e 0x2662016c62100c6 0x182c2cd89690552))) (q (q (w 0x19fc24784950c1a 0x17640de802c8307 0xf6c1c382e70306 0x39428e402d80c6) (w 0x51400e86a70012 0x3143558657090a 0x92c11582290192 0xe1c028802d0156)) (q (w 0x5142a2401d80c6 0x92c11586570192 0x17642eb85ec805b 0x22ba00ec063003a) (w 0xb2062c4370572 0x14400e80ab070e 0x1d64004401d80c6 0x11741d7402d8d26)))) (q (q (q (w 0x89c42682fd084e 0x1212028c4c10456 0x75439440639266 0x94423884848307) (w 0x185424c8618884f 0x10ac30444999376 0x14762c0881689ef 0x148e22f89a108c1)) (q (w 0x17e2299c7f10531 0x11c4241401d803a 0xc7e18f853a8a8b 0x4922eac3970979) (w 0xabc09245d7830a 0x25d43db4675859e 0x43a340c2d30296 0x45402b875d90ea))) (q (q (w 0x19d23c7c4f90c66 0x1e3c16786810566 0x1f1a33ac5d9003a 0x168c0a983b30f7e) (w 0x231c0dc80570346 0x19d427c850f0542 0x185a33ac5d9003a 0x185e4aa85f50936)) (q (w 0x10ec0f9807d0d15 0x176444d85ff08ee 0x48c0c287c68877 0x231c0dc80570876) (w 0x19d414786170542 0x7412b85d9003a 0xfcc1f48608851f 0xf7432b83f90877))))) (q (q (q (q (w 0x185c2d48573071e 0x28430246758252 0x18440ea83db043e 0x7542f646818be6) (w 0xfe4241846708a2 0x19d434083e907e6 0x16342b984d30252 0x182c2ef86170b52)) (q (w 0x48c10485fe8c2f 0x120c1c488110faa 0x4a421d43898f6e 0x10ee2ef85a90ae6) (w 0x122c2ffc4930c31 0xe241fc860b0876 0x176400e86170bb2 0xa3e00e8257051e))) (q (q (w 0x148c21dc12107fd 0x166c236894f0716 0x1ff42ed452384ae 0x182230bc6090936) (w 0x1a062f686758936 0xa3c00e83eb0a45 0xee428b883c8a47 0x15c31486168d17)) (q (w 0x231c3f7828e8f33 0x7412b8523003a 0x18bc24d85ec851f 0x12442f945238c12) (w 0x1edc1b985228be7 0x25ec0c681250296 0x7412b82cf0f62 0x195c0a581248a47)))) (q (q (q (w 0x126c24685f68f53 0xaf409084328f5f 0xb3c3d8818d0a46 0x148e147801d04ae) (w 0x191e2f686470c11 0x11223ccc7990c5d 0x185c27786ad037e 0x1edc1fc84f100ae)) (q (w 0x181402b879906e6 0x185e32285f689e3 0x181c345894d0b89 0xf8c2b786330d17) (w 0x15c27883db1146 0x176400e8523022a 0xa6c41944f1851e 0x1814020862e8a47))) (q (q (w 0x1edc1b9869f0982 0x1ec429181250296 0x1ea412b82cf053a 0x148c12b82cf053a) (w 0xa3c278801d0f62 0xf6c24c84528083 0x454229c0190c0a 0x130414784f10082)) (q (w 0x253c4704041803a 0x18d2147c14b0282 0x1dd41b983e510ea 0x15c15982af024a) (w 0x7412185a70bb2 0x11b447a44f18082 0x148e40a889b0396 0x22bc1d9819f11c1)))))) (q (q (q (q (q (w 0x17642918191097a 0x13c416688150372 0x10400e824300ae 0x38425e419f8bb2) (w 0x1edc1b9851081c3 0x504115808d00ae 0x45416984330296 0x16b2278c2430bb2)) (q (w 0x55c2634523811a 0x189c36a85f6898f 0x74409381a5098e 0x6fc29182290456) (w 0x191a36ac7af00ae 0x23408884ef0ce2 0x1b5414182cd0372 0x104121860900ae))) (q (q (w 0x191e2ec819f003a 0x69428684d70eb9 0x191c11581270ebb 0x1b5414182cd0372) (w 0x67c27880570c12 0x7402082430bb2 0x3b4149893c833f 0xa8401680a7109a)) (q (w 0x2ac1ee82430d56 0x8e426b87fa805b 0x69448482938a1a 0x8a411581270282) (w 0x231c0dc8057005a 0x7402082430bb2 0x2ac302402d833e 0x130422982d289e3)))) (q (q (q (w 0xe22229c2430e4e 0x72c0a581410f3e 0xb42298243053a 0xe2600e8041033e) (w 0x5040d282930395 0x64278822b024e 0x114c0dc8389059e 0x13040cf802d00ae)) (q (w 0x7402082430bb2 0x10624b8182805b 0x1040c1c94f0c15 0x52c2f685df10ea) (w 0xb3c14182d30866 0x19920cfc01d0b4e 0x15c3fe426184c2 0x19e2149c63f09ae))) (q (q (w 0x124427c871f09b2 0xb9c06e80410c16 0x183424882930c0a 0xb3c14185ed0bbe) (w 0x67e0cf801d0bb2 0x182a149c4910c19 0x17b424b81bf07ae 0x740cf85d90f1e)) (q (w 0x181c4a688a88713 0xf6c31f85a309ae 0x135c3fe85de87af 0xf5c02b86050c7e) (w 0xa4c2f643d780ae 0x4541c483d708a7 0x67e00e85d9033e 0xe2624b84910c35))))) (q (q (q (q (w 0xe242fb848b0be9 0x12e418686c08713 0x7412b819e87af 0x183424782e6833f) (w 0x26941d2891489e3 0xb340e5879b02ce 0xb42608727106e 0x7412b819f003a)) (q (w 0xf7415087548b4f 0xa02323c19f003a 0x68c0a988f908b2 0x15bc31a850f019a) (w 0x120c1b9881107ca 0x13040dc814b0f6e 0x94c02b811f0242 0xb4c00c86048c6b))) (q (q (w 0x6612984c10c6a 0xb432383db0542 0x742d3819f0bb2 0x191e32b83dc8c6b) (w 0xdcc0a985bb07c9 0x6e44a787b70f8e 0x642ec8057059a 0x52c32383db0242)) (q (w 0x169c1298635059a 0x7401685d9033e 0x67e10287388033 0x7400c8243024a) (w 0x90c0cf45a7831a 0x8a43ac89aa8b77 0x8ac26e884c8c6b 0x17b4149826c89bb)))) (q (q (q (w 0x15c08784eb0cce 0x18d40e8829390ea 0x4940c981870db2 0xb4c08a82830b76) (w 0xf744cb85d90b4e 0x7401680190486 0xacc08a82928b77 0x24040e88205024a)) (q (w 0xa0c2d382d30b76 0x7400c85d90486 0x183429385c8840b 0x228c02b86988527) (w 0x26941eb84bc8a4f 0x49c29381cb0322 0x13041ee80ab0456 0x6e4389802d0bb2))) (q (q (w 0x641218205059a 0x3cc1f243d7803a 0x143431385810cc2 0x18d426e8127034a) (w 0x72c0c281910db2 0xb340dc805707ae 0x176410282cf0e26 0x7400c8243005a)) (q (w 0x59c48a89a481e7 0xf7448081dd024a 0x18f413d42058982 0xe944d243d78eb2) (w 0x8141eb89090f36 0x3cc3938837059a 0x64121802d0982 0x51432b40f3803a))))))) (q (q (q (q (q (q (w 0x90c1ee80ab0456 0x81600e801901e6 0xdcc06580fb00a1 0xf8c1f281530766) (w 0x13a433885650346 0x2384046811109de 0x6e40a481410456 0x484121811505a6)) (q (w 0x22028c0570e46 0x2fc3ba40fb85fa 0x1d720a4c1210456 0x15c0a48127037e) (w 0xb4c090811f057a 0x176410280510486 0x3cc00e802d0032 0x81402882bd051e))) (q (q (w 0x47c0908243005a 0x7400c85d901e6 0x8ac05f87b680a3 0xb3c166814b0282) (w 0x3cc12180510293 0x23e2028c01d0032 0xfb446382cd04e2 0x240411581eb0282)) (q (w 0x90c08f84c10156 0x1b6418a804e840b 0xa8400480ed02e2 0x8141ee80fb023e) (w 0x52439182430d56 0x90c079805f00a2 0x6600e802d0032 0x7613d869301dd)))) (q (q (q (w 0x12ea016c0bf0455 0x12742fa404f83ee 0x125c3094051892a 0x16d2028c0510be2) (w 0x176a02fc5bd093a 0x1112079c5e3093a 0x1d0c1f984290332 0xecc1fc83e704d2)) (q (w 0x253c236845f03a2 0x1594305865907c2 0xc7433385730d5a 0x13b427784e9092e) (w 0x1c543b8876f09d6 0x2542f685c910ea 0x18140cb80190b72 0xabc4cb877506e6))) (q (q (w 0x6449782830542 0x24ba0ccc245032e 0x21d43944205848a 0x5144a780510bda) (w 0xd9c114822b03a2 0xa8415789970eea 0xf6c12282050506 0x1460cb80190332)) (q (w 0x6920ccc0f90979 0x8162878633136e 0x38615a819101c1 0x15bc07081970395) (w 0x15bc4ca82b5059a 0xb340dc8057040a 0x14602882b5048a 0x17e2070c23f1019))))) (q (q (q (q (w 0xb9c302405180a2 0x16e443a8700851f 0xc5602b811085cf 0x8121ebc1910395) (w 0x13762b781b900ae 0x15c1f282050231 0x91416684dd0372 0x17041bc860e8233)) (q (w 0x16e404a828e840b 0x1e7c49f44dd821a 0x1fd2286c1410296 0x63415881970032) (w 0x65c0cf81250232 0x131a0cfc2450232 0x256407d86090f5e 0x1842263c3db075e))) (q (q (w 0x1eac0a981570d8a 0x9841ee85f104d6 0x11640f680ff098e 0x120c49f88b911ae) (w 0x4c40a081d111aa 0x8ac1148127028a 0x137408880cd011a 0xa0c0cb80190982)) (q (w 0x15c14f82410242 0xf942b7863309b2 0x236a0abc19f0232 0x65c00c860707b6) (w 0xd9c289415782ae 0x9ae120875b0906 0x18cc343899d0c2d 0xe3c130856f0ace)))) (q (q (q (w 0xf8c1db860c898f 0xf741358467098e 0xa0c02b8157071e 0x55e08c829f033e) (w 0x9ae12081210a19 0xaf40cb80191242 0x67c08f812102ae 0x26cc47041198232)) (q (w 0x14408c85f882af 0x4663d785f280a3 0x2540cfc0570a21 0xff41c644c786f2) (w 0x13764a7859b104e 0x158a286c2450fd9 0x1dc40287030836 0x8a405980070a92))) (q (q (w 0x14460f589250986 0x1b9a289c8750ee1 0x17fc30d45278042 0x46430c40e381c6) (w 0x3e408b41198f5e 0x159e1d883a90ac7 0xbf400480af0b2d 0xcac09286ed0ace)) (q (w 0x1ce40f081ed0c0a 0xb0402880b5098e 0xac42841e1832e 0x1fa21b8c22b06e2) (w 0xb040288567832e 0x169e43a810c8b2f 0x78612281e10b2d 0xc422cbc4c70c09)))))) (q (q (q (q (q (w 0x43417284e91076 0xea406683b311ce 0x2bc05680fb0da6 0x9041958371011a) (w 0xb04028856701f7 0x18ea0f0c1e10b2e 0xffa2b3c057037e 0x1d6c2cbc4830706)) (q (w 0xdcc0cf45bb848a 0xffc04688d50bb7 0x16ec46b88e706e2 0x1440cb82450e72) (w 0x64416645f38582 0x5a60b484250326 0x17ce26385f30c09 0x47c39f85db0d1d))) (q (q (w 0x1d6a2fac08d0482 0xda22ffc8d70ec2 0x17fc47382e50bb6 0x14404680af0bea) (w 0x120a1b4c2410582 0x8ac1b8814511ae 0x1441b485db8452 0x18142f982410582)) (q (w 0x18520f0c1e1098e 0x1ba21b4c5f701ba 0x15bc20d86330b42 0xdcc1b283e10e06) (w 0x228c46a84c3011a 0x3ec1668145053e 0x1e7c3f689050a22 0x3ee0f582450452)))) (q (q (q (w 0x1c0c288832b0ec1 0x51411483eb11aa 0x3ec28682410e7e 0x1440cb81e103d6) (w 0x23ba07dc0b50582 0x10cc0e58117055a 0x65c39c42ad8246 0xab2288c2450a1b)) (q (w 0x1e40fa8245032e 0xab607d80b50a22 0x144612281890451 0x1442149c2930bd9) (w 0x2382156c0fb055a 0x3ec09085119186 0xb32156c2ad0482 0x15bc14f850f133e))) (q (q (w 0x15c21983e5022e 0x2340cf45a1832e 0x9140c487388be7 0x17cc0cb80fb0313) (w 0xb6417787b28beb 0x1ce40ee893f07fe 0xa7c08b45ff848a 0x9ac3d288b90c1f)) (q (w 0x17d605a82ad0bea 0xab407d81970bfd 0xdcc3f188da855b 0x2354242847b0692) (w 0x4841b982c100a2 0x3ec2fa82ad0482 0x203c44d40fb816a 0x166c3b0845e855b))))) (q (q (q (q (w 0xacc3f9434988da 0x17b424e860688f7 0x185e23688c08beb 0x89c39c81410599) (w 0x16ec10481f48c33 0x176c1b885490e72 0xb0402881970be6 0x7d21b8c605048a)) (q (w 0x51409a8739000a 0x2354242847711c2 0x65c1b88373048a 0x7860f080fb098e) (w 0x8ac09381410b41 0x9143d281f58be6 0x7d446343718542 0x1ef407c879a83eb))) (q (q (w 0x52c39c8909022e 0x9143d287ff11aa 0x50448444c78542 0x168646382290456) (w 0xdcc26184c70881 0xb04028819706e2 0x3ee07d81e1016a 0x4920f0c0dd04d9)) (q (w 0x1a5a1b8c97b0562 0x131e02b83e5037e 0x16ee2e280d30be1 0x1e921b8c3710e25) (w 0x16fa2edc8150422 0x159e2da85c10ace 0x8aa30dc0fb0b71 0xdc43d881410be6)))) (q (q (q (w 0x74414945f3822a 0x17cc0cf808d0452 0xdc40a587b0833f 0x23a41f14293822a) (w 0x5a4274804b0aca 0x234053884d0b4e 0x231435382f1018e 0x1ce409283ff11ae)) (q (w 0x235414987cf090a 0xb04028819f06e6 0x1e920b4c61b032e 0x5a408f814b057a) (w 0xdcc46a87cf0526 0x1d6a0b4c61b033e 0x176c0c48433017e 0x186c0b485110242))) (q (q (w 0x3ec2b38169832e 0x8ac04689d681f7 0x45408c82d30282 0x62607d816906e2) (w 0x5a408c878f0865 0x23520b4c19701f6 0xaf40a4419f817e 0x3ec0b48121023e)) (q (w 0x26b207dc2450312 0x23520a4c0fb056a 0x6941b986270a3a 0x15c4708127098e) (w 0xb340dc88150292 0x91407d82b5032e 0x185c01687b08293 0x186c121859b0fde)))))))) (q (q (q (q (q (q (q (w 0x1c442e6402d81f6 0x50409241698e2a 0xb3c16986ed055e 0x144c046822b0f1e) (w 0x3ec30d81490486 0x182c24b85ec81f7 0xb601680fb0293 0x8a40a2819f05a5)) (q (w 0x7ac3cf87ed120a 0xb430d8243032e 0xeac06085a281f7 0x1214366823711d2) (w 0x8ac13980bf0156 0x230c16682d312c6 0x1aac2ff812104d6 0x1c9c1608051032e))) (q (q (w 0x186c07d802d0486 0x3ee19184e48183 0x220c4c64f0345 0x2414463424382e2) (w 0x1dac07c87888527 0x231c0e583d7030a 0xdc615082cf022e 0x30446a837303e9)) (q (w 0x65c1b8814b005a 0x7d601680c1118e 0x130c36b87cd0881 0xf5c0c2876b0f12) (w 0x1440cb82930396 0x1c9c15088c70582 0xa4e01680c103ea 0xa84167819f0b41)))) (q (q (q (w 0xa4c0fa814b023e 0x914060802d118e 0x16d41bc85ee805b 0x16c41bc85ca8183) (w 0x7d61ed8918833f 0x23fa149c4c11381 0x130402242c180f2 0xdc636b827c808b)) (q (w 0x1e72263c04710d5 0xc0419a834705b6 0x213c01288088a23 0x144e0c58124804b) (w 0x16d20b9c18502e5 0x20f224dc5bf0936 0x147630a85d300ae 0x63414d826b0249))) (q (q (w 0x159e0c988f884d7 0x169e096843f0d39 0x10822d8c1e90011 0x238c08c45b5887e) (w 0x172e09089b48b7f 0xac615881c70599 0x9b22edc32b0751 0xa36146826d81a2)) (q (w 0x24ea2f7c47b0249 0x6a413c45f383d2 0x57c09241a9844e 0x6a648481a88c2f) (w 0x186e0f586e30dcd 0x18d613e82a909bd 0x59631a816509bd 0x9ec0a982830d7d))))) (q (q (q (q (w 0x16c413d44df8502 0x18ee24a86068c6b 0x141416346478c16 0x17b438e86068a0b) (w 0xc741d985688c9f 0x11a22b4c3b1075a 0x7a4140446982de 0x12742fe466582da)) (q (w 0x7b43ec45eb8bd6 0xd561aa810683db 0xcdc16c834511e1 0x1a6619088be8d2f) (w 0x2142332c6650011 0x206c31a46978d2e 0x1a9e104882c8c6b 0xf0630183c10b8d))) (q (q (w 0x1aae03e807f08c9 0x19e218fc323063d 0xdba191c6670516 0x10e43e646678056) (w 0x14012443982ce 0x19e60b58280804b 0xeb235fc3fd119d 0xb9217cc2f901da)) (q (w 0x8bc48746c185d6 0x1be436e84608dab 0x3741c946d7890a 0x1b764c989608db3) (w 0x1b8e16b82d907a1 0x142e094850b034d 0x14b2376c22f0e91 0x92c480452d80f2)))) (q (q (q (w 0x1bce37986d88e47 0x1b8612a86e11171 0x1ca612e8261135d 0x432054c2e30151) (w 0xb5c3fb42e38cf6 0x1ce605787a28cf7 0x2343e8849d0db1 0x127431f871d0aba)) (q (w 0x19ec23686de8db3 0x1d2633d86de8e7f 0x181a3adc1b10031 0x1cfc3c182eb0db2) (w 0x1ca41d9846d0902 0x78624e81e08db3 0x1a8239fc47b07d5 0x1da41c9475d87d6))) (q (q (w 0x15bc26c80dd03c2 0xdcc1f0856501ce 0x181c24e828308da 0x11b41a583b310be) (w 0xe0c3c186d90e52 0x18320f0c7290db2 0x199c30d40f581ea 0x1842e446678dce)) (q (w 0x129e27b84a680c3 0x9f413d81e50c2d 0x1ca63b087448db3 0x1d162ef886f0b71) (w 0x177c2dc86630ead 0x1ca438147698bf2 0x5ac004472983d6 0xfec16a862c8edf)))))) (q (q (q (q (q (w 0x1c7c26d86870b02 0x1b7a16ac60d09ee 0x6c227bc72b08b6 0xc0c16a47758296) (w 0x12641f5859507a2 0xb4216ac3b30896 0xa0c443430381f2 0xe1224cc2c50372)) (q (w 0x1caa3c7c313061a 0x25aa3ccc3470696 0x17b21a8c34706a2 0x6f42f0479d83c2) (w 0x54c3d1c5f90616 0x1cac36f8457084a 0xdcc1c387688f53 0x1ea62ec83b30f52))) (q (q (w 0x115e39584570dbd 0x1ea4247c48f0c19 0x1e743c7830d0626 0xb54371879907a2) (w 0x3e437081248e57 0x11c413c827b02ce 0x13de14f86df09ee 0x13dc1b9848f0c59)) (q (w 0xf541d9872b0f3a 0x1cca27bc2d50dc6 0x1cae37183d10f56 0x17640a984f10f45) (w 0xc4c186878f0846 0xb540f085ed0e56 0x1b820f0c4f70982 0x11c446281250522)))) (q (q (q (w 0x13c431683730dbe 0xc4c186841f08f2 0x13040f0879d0e56 0x1b8c1ea83b309ee) (w 0x90c21241e185aa 0x199c22b8801015e 0x248c07e86e88523 0x130c14887290836)) (q (w 0xc3418986e307aa 0x7841a883d10f1e 0x17cc12140fd85aa 0x108c23c8947124a) (w 0xc4c18680fd0982 0xb543ce835107a2 0xb2207ec60703c2 0x19fc31641e18932))) (q (q (w 0x11b41d986df06e6 0x171a121c0fd0cf6 0x1a6c2b785fd0c72 0xdcc43e805707c2) (w 0xa9415481250df2 0x19ec3cc885f0506 0x1e741d988e30bb2 0xa4607e824308da)) (q (w 0x1be416ac3630cb1 0xc34211812504e2 0xf4c25a82a50552 0xd46260846d10be) (w 0x19ec1a8834b0dbd 0x11b43ce82430522 0x1eac3a4424381fa 0x1e7412189530626))))) (q (q (q (q (w 0x40a121c0fd08da 0x2ec05e800901ca 0x62054c8670152 0x7bc05484c1110e) (w 0xfac0ca86a10dae 0x26b444d82ad10b6 0x11b415587ab0902 0x2ee44781248153)) (q (w 0x2a41d08437082a 0x11b41e789ad0dee 0x1e22054c2ab0f06 0x17bc28982ad0606) (w 0x26b437b80a9049e 0xf3415587e10f06 0x1e742368243079e 0x12449140a981fa))) (q (q (w 0x187c4af40bd8fca 0x6562fc810d0207 0x8a2121c2a90fad 0x90c4a3859b0ec2) (w 0x15ac0f5896b07d6 0x3f4054879d08da 0x242444782288153 0x224411540fd824a)) (q (w 0x24d207ec0fd025a 0x1cd42bc42438042 0xc0e23786f88523 0xd46302870b0bbd) (w 0x1834303832100c1 0x1c444ab40618c0a 0x93c3e34321821a 0x185a1e6c8c70542)))) (q (q (q (w 0x231c46583cd049e 0x960108024879b 0xdee1bd837d0a81 0xdf611f88dd0909) (w 0x16041f18309088d 0x212c0d743098aca 0x1b421e8c16b01da 0x219c1ff43d58766)) (q (w 0x115e33083e0883f 0x247a23cc0d1021d 0x61435b449981d2 0x15c4d18110830b) (w 0xcec039853a89ef 0x5c09d88568677 0x6940d1806b0072 0x18cc2878111021e))) (q (q (w 0x1524428401783f6 0x5c163406b800a 0x43200bc5370592 0x1a604780b700d2) (w 0xd3c10380c30111 0x9ec01f8107020a 0x4ee072800704fa 0x22ca0d1c1bf0c39)) (q (w 0x1752103c1251212 0x130421b89a5031a 0x14ee1b887cc8a1f 0x152618e854f06b9) (w 0x15e60f480770501 0x14922eac1e90452 0x149621f863707da 0x16c21eac28307a9))))))) (q (q (q (q (q (q (w 0x17be11582290266 0xd261a487df0b35 0x12ea2f9c0eb07b9 0x185e23b84850416) (w 0x49230ec30d05fd 0x121410586f9030e 0x199e10581248c73 0x1f1a34dc6f9090a)) (q (w 0x75410f46b7911e 0x1b8602b810e8daf 0x17c2371c5830975 0x17620b4c1690642) (w 0x12e436c842910fe 0x49438482a9073a 0x20d411783f9029a 0x166c352846d08be))) (q (q (w 0xfac2f3867f0d02 0xe6c21243218bf2 0x17d421b86550e12 0x8fc0a681eb024a) (w 0x11b422f84610742 0x87225cc59b0d4a 0x68428484d30126 0x5b42ec830b037a)) (q (w 0x177c24b85ed02a6 0x24c33b45098b72 0xc2c33bc1bd0be3 0x14242da85d90db3) (w 0x182c11789690b72 0xff446784870bbe 0x1df446485f9024a 0x181c24b85ed0f02)))) (q (q (q (w 0xc8425c860b092a 0x10941cf827c8a13 0x14240b387bd0552 0x125c2f684950c0e) (w 0x109619084b90c16 0x160c37780bb0909 0xb7205dc437095e 0x11d442181250d7e)) (q (w 0x20e405d84bb0f7e 0x17b421b878104f2 0x182c24a8607092e 0xa9404140bb8972) (w 0x125c2f680bb0962 0x109421b84b90c16 0x12c434d40838642 0x642f885b88177))) (q (q (w 0x233c2ef830b0986 0x11d428982dd07fa 0x125c2f684bb0f7e 0x1112284c5d90c16) (w 0x14bc2c082c90daa 0x38437c85128be3 0x17c431381a10616 0x6f405d8509095e)) (q (w 0x54c208816d0bb2 0x109421484370106 0x125c30385ed0f02 0x17e425c860b092a) (w 0xc2c44940838642 0x10dc22289470b02 0x236a05dc3e70852 0xfcc1f0830b0496))))) (q (q (q (q (w 0x17d42b8866110c6 0xb0c154852f0a6a 0x26a414183b3024a 0x6f405d88af0e86) (w 0x8bc1f683e70bf2 0x238a05dc14d07f2 0xaa435785f5072e 0x22bc3a189a9024a)) (q (w 0x21ea0a6c6b9029a 0x8bc2fc814d0852 0x2ec2ec81c507f2 0x166c352846d0dbe) (w 0x17e4190808307da 0x92409680448107 0x17d437985ec8177 0xeec3b3414d8c0e))) (q (q (w 0xc862a983608587 0x1c7a1ddc2830589 0x904488442590c2 0x12540d482cc892b) (w 0x1f720d4c29b1216 0x1c02e449581a6 0x94c3934497800a 0x12e614f827c84a7)) (q (w 0x221a284c20b11ed 0x144e0af829d038e 0xe322a2c24f0a89 0x136c25445718032) (w 0x17c624684a98856 0x1a6e0c98191122d 0x7ca352c7ad0b35 0x10fc0f040818102)))) (q (q (q (w 0xbdc1c246bf82da 0x220c2234385886a 0x244c09246d587c6 0x1bce0af889b0412) (w 0x1c2609184771135 0xcca385c0e9075d 0xcce1a3839d00fe 0xd1e1ba83770a81)) (q (w 0x6161688185059d 0xb461f286851015 0x7fc35d454186f2 0x2dc09e800d02fe) (w 0x44405c82c900d2 0x213402181ae827b 0x269a021c0a7044a 0x4f4162417f8442))) (q (q (w 0x7fe0ea826e827b 0xb4a0d0c1bd0341 0x9ae12287ff04d6 0x6a2137c5590929) (w 0xa744b241a98476 0x130448581c702be 0x34433481128ab3 0xce41934113851a)) (q (w 0x43a146c35f06c2 0x98c36143278d46 0x24c11a82e304ce 0xb8e049871c84cf) (w 0x18da19cc3cb1235 0x5b421f81b30282 0x3340a981888283 0x43a0c4c4df04f2)))))) (q (q (q (q (q (w 0x62406682830206 0x462081c1bd09be 0xb42ec41198c9a 0x38c02985228313) (w 0x7ac11283ed126e 0xb64177806286c3 0x7740f5813907fe 0x137e21f88b480c7)) (q (w 0x18b2291c3670ae1 0x216c25e83b30bce 0xdcc1a6838d05ae 0x52c24384830272) (w 0xa4c12185d704e2 0x8940ee81eb0c6e 0x16c405780a71262 0x732121c2230982))) (q (q (w 0xbbc0a885d9005a 0xf5c0cc811682a3 0xaa411c88c70866 0x6661cc83dc822f) (w 0x66413e815309ed 0x3342f387708333 0x66425e89c9039b 0xaa408b85d910fa)) (q (w 0x5440928199913a 0x7ac177813907da 0x6c0578225011a 0x29c11182430982) (w 0x66200dc1dd0b62 0x24cc1fe812507da 0x7ac00d8485090e 0x90c26080af011a)))) (q (q (q (w 0x16c405382d90446 0x1a64302401b83ba 0x191c303860b0c12 0xd7c16f833a82a3) (w 0x1544182805908aa 0x16b43b8857b0b16 0xfa438f85a90c5a 0xa3c305860911b6)) (q (w 0x2c04681d1071e 0x179c2d880af014e 0x16c405783dd03d6 0x16407d835c8333) (w 0x16a42d687710aa2 0x196a07dc48b0e42 0x11d437180510506 0x3ec306871705ba))) (q (q (w 0xe3c147860b11b6 0x1304005808d04ba 0x2bc1f680a70036 0xf740cc85b103d6) (w 0x90c2ec85b1015e 0x3ee11b81f68037 0x666163853106b1 0x243419a83450909)) (q (w 0x1ab443e84488473 0x234016810d09de 0xeac066813907f2 0x7ac0f481dd0472) (w 0x16c405380af01f6 0x110207dc01b0446 0x103c25b4239832e 0x90e1d583ad0d9a))))) (q (q (q (q (w 0xcd413e841d0761 0x90c49681f70966 0x12bc1cf87cc8487 0x26e425d433583ee) (w 0x9cc13b8335097a 0x130c07d82390486 0x29c11181e903d6 0x3ee2d8801b015e)) (q (w 0x154431688eb06b9 0xcd646d82438b52 0x7a40f581cd0a21 0x18dc00d80af011a) (w 0x24c411280fb0bb2 0x17ea00dc2230b62 0x18042fe85b70a82 0x1cdc1fc8449037a))) (q (q (w 0x18fc356866107ca 0x6c0538647097e 0x23411185b1015e 0x16340a840fb83d6) (w 0x3ec2ec86370b52 0x88c498822503a2 0x6c32385b1015e 0x9c4166401b83d6)) (q (w 0x62407dc885035e 0x8942d889310036 0x2ca00dc1dd0446 0x18420e6c7ab0f5a) (w 0x173a19dc61310da 0xcec06985d110da 0xcee38f87710b16 0xd3611b83551265)))) (q (q (q (w 0x160c25983650ddd 0xd841d6874f02ca 0xc31a83db008e 0xbe21aac01b01da) (w 0x121c24181cd10d2 0xf440c681250296 0x3b41ed863506aa 0xc0ee81e903d6)) (q (w 0x17e217cc2230036 0x7ac32382830c42 0x6e40ee822301f6 0x89400d816b035e) (w 0xcee323833a81f7 0x52c241835588ce 0xd961aa82ac86b3 0x3ec3c8835900c6))) (q (w 0x89404681d1035e 0xbe400d816b0446 0x14c2d6435983d6 0xbe4323808d06b2) (w 0x7ac29242f983d6 0x2cc17c801b044a 0x17640f4801b0006 0x5f3)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,220453289410566),(11,1950094376000937998),(12,14966702233),(13,842273747645948042),(14,8043627195683594010770),(18,8929224050653896237191),(22,12953509935),(23,175933537919032),(24,128104380047494),(32,517946946456313882),(33,453140160302919072618091061399),(34,8228076619823022727334),(38,15906463915),(39,9335151497266473664664),(40,122607827943471),(47,981886983549706264),(48,12766281925974237085811),(49,9298001287447284441256),(50,3210026233591258021926),(52,10552798666439797186579),(53,8191322743263917686931),(64,1089987120515678387),(65,139102718001275),(66,3210026235790281293849),(67,8781708637711677890730),(72,1841985993033531402),(84,133605495619799),(93,1004403334030155945),(94,1094478076094898315),(96,963872585039945786),(98,1139544312159510685),(103,1842129483596013582),(109,222657211752454),(112,139102717927605),(113,138554707361915),(115,3383643),(121,981886985562972214),(122,138548934615101),(125,539798985773309131801740107918),(126,71937986173608953887670422),(128,121508719665298),(129,842270991215616014),(137,37783433134251014592053262),(139,626455997449109866524567732376),(140,76171034336690728374198395),(142,222104838832168),(156,1135040162575089844),(157,8117544776917985763467),(158,6491079259499060065926141603659786),(159,824254950418882710),(160,1058448728514699406),(164,16241868923),(166,119859250430034),(168,13651680614312383791154),(171,8929075414271926919334),(178,9334894775043940892811),(180,1288149352678916118),(185,1053939631262097546),(186,71939720181062681064751242),(191,1135040159286714535),(192,846779546028318867),(193,139103791677554),(194,869298094256513184),(196,12953510062),(202,864724116958298134),(204,4612208486016304513072),(205,130845172359183),(207,963856092365529116),(208,1360122824748253222),(209,20267261994),(212,869297544702107823),(230,977393279460065414),(231,202324636532784),(236,1049458024551973016),(237,34456525915544701768908806),(239,828762948898177171),(240,96722847061618768717815864),(241,102816485367922),(243,1099011913835520147),(246,1094498968963309715),(250,1094495120471548039),(251,1098999819476074648),(254,4317051569789406224433),(255,4501523500381562552346),(258,1135024764043100249),(259,9334894775044209459368),(263,128657491705979),(265,8188026957),(283,9298262516566905512115),(284,16040935471),(289,67103463356137622710444054),(297,869297543762387097),(304,138553096355963),(307,4538191808547613098009),(309,1135013221520302240),(310,11585104750433446281245),(311,4612095891077146583065),(326,846853145309220564801958363154),(327,14966014038),(328,1616822506151526422),(329,8228076619823022727303),(330,68727262109756),(332,972894081436287145),(342,1139544861848338609),(344,869295894897729693),(347,1139544860908757149),(352,103366643605651),(353,1032515441575152628214060523546),(360,517963990832963606),(362,9335146998616595030194),(369,50031738937369),(371,1288131758479573079),(372,8191349782456284315798),(380,6899906540715673575470),(384,8634076146023963771018),(385,133605160034473),(386,13355992207350704087117),(388,27649482800),(389,12214198311),(392,1094495120471548102),(394,19193520150),(396,209),(397,50033684881430),(399,34759827421229969580310534),(400,1932092074401251350),(401,15385679000908801253435),(403,59376849338382),(409,121510397894811),(410,549711574027232844463901171734),(412,9335052420824390131869),(413,73148646144782049598652438),(416,8966176086144348250251),(419,224306345467980),(420,9335147000265728000151),(422,5111773867565884211597695115280524),(424,963870379573919758),(425,1134992872366907451),(426,74055635729489882415251478),(432,623978303834213213991473373323),(434,5132048863433090815957697030406166),(436,1135026965348057115),(440,8154375214670621786268),(445,224306345377817),(446,118759538204838),(448,119311441690777),(450,9335110967619747274927),(452,138554706968699),(464,1139544312159944886),(477,175934544551992),(478,224308761436232),(479,224308761673800),(480,1135012669683376192),(486,76473487184054515358105775),(490,1711489367120257131),(491,130304007585960),(506,196823789404230),(509,24696946761),(517,549497984988561450),(523,119857237680263),(527,1049460773397790870),(530,549502933931802674),(531,133605159772313),(536,4612176956971091918888),(540,8929282590301354418349),(541,15638003893),(542,1819518574713471015),(553,16912957563),(555,28790456408),(564,8781708649257690849419),(565,921139219441979310386612437042),(572,157234122432526),(573,1139544861915488429),(583,16912441435),(586,1288079524898250777),(587,1204367),(588,8080516178031825715357),(589,1053944577587634200),(592,67074571862063),(595,14020579407059728891996),(596,563017031416111164),(597,139102717911193),(604,869297543829495962),(607,3473530),(610,213856219643910),(611,4908892835657731624059587538313355),(612,218254266155014),(613,213308745809960),(614,222652312666118),(615,224851335921670),(616,224853617901608),(617,3449143),(618,59377990467632),(619,3514655),(620,3547451),(621,3383418),(622,76473524226176294021570712),(623,1058470170803527855),(624,3514649),(625,3547417),(626,27202970889757340920266758),(628,3383583),(632,138553432137851),(633,16912711802),(634,1139544310884499628),(635,26391433527318),(636,3539066),(637,164380478373928),(638,8228094636420488282251),(639,3252563),(642,2398346971951317467174),(643,1071985919098314891),(644,15570804917),(645,549469394263425038),(646,828762948696866863),(647,9335110969819709972653),(649,1071962826737049773),(650,3383607),(651,2351196),(653,3547447),(654,10552672637125198315567),(655,106114617417881),(656,549469394330574862),(657,8228225254555255160983),(659,8965959893569615552647),(660,1071952929722843179),(661,8188026909),(662,102266997989527),(665,1139529466672251049),(667,3547457),(668,218258695880776),(669,599234314308446429700265689244),(670,3285323),(671,8670969634721743126733),(674,133606233612469),(676,1860102650487037974),(679,3383639),(680,3449175),(681,3514711),(683,986391133134340230),(684,8228117154419162079405),(685,6899906536868456636566),(686,3514715),(687,37480131907821365445066780),(689,121506840666264),(691,76171108353383043224281258),(692,67103463572327997010272278),(693,1139544311555645623),(694,1053958323832209555),(696,8228225255655572308142),(697,3449191),(698,63229099819046),(700,842273747041968275),(701,3416427),(702,3481963),(703,67074571862072),(705,139103053766856),(706,1139541010403442861),(707,8966117539351138853014),(709,3416435),(710,3449203),(712,121510599155912),(713,6863017558368784269427),(714,133605831188693),(715,1098997620519927976),(716,8966135553199758000274),(717,139104530137272),(719,3121274),(720,76471679376112044857458838),(721,999516),(722,1024091),(723,8670811988390934077609),(724,3440762),(725,1139544861848600780),(726,8187461646),(727,134702725243034),(728,842273747645841542),(729,117659959230487),(730,1062978719843737770),(733,981886983817609243),(735,1135029164371730555),(741,8929061902373466005673),(746,842274297670353043),(749,8966117539901095993546),(752,549465545972727846),(755,16242262139),(757,981890284366291008),(759,6899911046515867697290),(760,68727262240828),(761,1004420377198420115),(762,14631256187),(767,76171255729150858131521704),(775,869298644482007192),(779,139102986633397),(780,7121289990349184712878),(781,8965959893570152480902),(782,121510666264714),(783,2629919),(784,67074571862064),(785,157784281120816),(786,102816283074587),(787,3383599),(788,2351192),(789,1139539910891774106),(790,8188035160),(791,999512),(792,1842040971433844776),(793,3547423),(794,6936818045462168944774),(795,1058448728514674830),(796,134154915651755),(797,14630740083),(798,120409073868934),(799,3506298),(800,139100906021032),(801,8781492448434473517195),(802,157236270161934),(803,16242131067),(804,1094477525801844870),(805,134702188298408),(807,14631256086),(808,157233853964302),(809,837771247731761298),(810,139104596893867),(811,127557778735257),(812,139104530088114),(814,106115288629401),(815,1139513522008596634),(816,3514721),(817,21542699096),(818,71031291808897980798419078),(819,103916265373864),(821,102814874558598),(822,4612208486017445404701),(823,119857236893723),(824,3481903),(825,19647258430254539801411598),(826,15704481851),(827,292764215503274009),(828,842270998598467723),(829,121510666248348),(830,1292581477406097430),(831,15705260155),(832,15704998011),(833,8191340775256492564627),(834,2892119),(835,3416445),(836,134154848501913),(837,1288149352678916110),(838,869297544769192109),(839,1094493469056270503),(840,1139516821147631770),(841,103366643826827),(842,1094495120403939478),(843,73148203422956718444920966),(845,1067482316853862573),(846,8781708627814328426662),(847,106115422724249),(848,139104530219186),(850,1139544310079226009),(851,139102986346675),(852,216198623187353614),(853,133605830647955),(854,3481969),(855,1071985917487980717),(856,981884780365078567),(857,8781713157805120503947),(858,102816753819802),(859,8929070911222122463402),(860,16040878255),(862,102816283836477),(863,11806974655902626881592),(864,15637995654),(865,2398346976349900914710),(866,1071985919098724522),(867,8191345281055680061587),(868,1071960626908471438),(869,11585073225236054728730),(870,1103514963975757970),(871,1139544860908855483),(872,1711436585058926652),(873,1094495120404332698),(874,13578389044420238860336),(875,11437499272096353927190),(876,819690870000705561),(877,8634076146574324023500),(878,292766964819116057),(879,16376332488),(880,19193520154),(882,824256600021844102),(883,1094477526070509718),(884,1094477526070542490),(885,869297544030929050),(886,114855922419846643928498233),(887,134154915750057),(888,9335110969269954388122),(889,626468389160139866903860863147),(890,193520221216793),(891,134154848641193),(892,16376332457),(893,396364601467551766),(894,2064475),(895,999919527894032538),(896,157236001456153),(897,1094498968359362743),(898,134702725243050),(899,549489738181656602),(900,139103925928117),(901,8117553796212875288733),(902,562998336295469085),(903,1630371791766306890),(905,869298094524833945),(906,157234122432534),(908,8966176068551893532811),(909,133605831123154),(910,6107389974),(911,3407994),(912,68727664738333),(913,118209782366361),(914,8389353560),(915,869297544769020057),(918,999917878962176135),(919,1099011914238410933),(920,1396163716999209010),(923,15570763865),(924,8191327264457543311495),(925,157236001693722),(926,1896063827473743894),(927,1139544861378617517),(928,133605830877365),(929,139104530301148),(930,100065759674382),(931,15638003879),(933,133604757135541),(934,134154714284185),(936,14563623004),(937,869297544366366874),(938,16913260759),(939,1441187618577834009),(940,101167352135815),(941,8781654578571083301017),(942,139104530284722),(943,128107333386409),(945,9003105606939157643476),(946,67074571829296),(948,7084369463005707698223),(949,1139540462862344379),(950,8389484592),(951,842269349062525062),(952,8187494422),(953,194076217974844),(954,8781699614017601216678),(955,1540278906819895321),(956,139102986403954),(957,1139539363350806728),(959,999917878961135639),(960,9335110971468977643707),(961,139103053611165),(962,8670969634721742938251),(963,8670960626972128403595),(964,1139516821147566234),(965,1089975025887764626),(966,8929066404872709161106),(967,1058467422225785007),(968,846779546028187787),(969,1058449279075721355),(970,73148203431966121018425546),(971,68723839295536),(973,1058452027854921882),(975,1094477526137757862),(976,23623344157),(978,106115490046128),(979,16376070233),(981,14564384972),(982,14564294809),(986,1139541013624946888),(987,127557845917849),(988,1441220604597854264),(989,139103791669429),(990,1139539913106481325),(991,139102986395829),(992,8929066404873044705419),(993,15973703895),(995,8929070911221921120426),(996,5132056293491953151427970235547828),(997,9335142501614171562171),(998,1090000867967975594),(999,133605159788725),(1000,972895730300797011),(1003,8966176069101918019757),(1005,1139544312226996424),(1007,1139544311086129367),(1009,1049460773465284818),(1010,1094478076094898330),(1011,133604757168309),(1012,15705292974),(1016,16980312277),(1020,224854490382385),(1022,157236001693710),(1025,851282596369686674),(1027,13651396825956295131218),(1030,139102717935797),(1034,12148154542),(1036,28523175984),(1038,562998336295403549),(1039,1058448728716075162),(1040,224854087524358),(1041,102816485294234),(1042,1139531114798727325),(1044,1058449279075868826),(1045,981904030141407378),(1047,1094478076094881962),(1048,8670987648018593210506),(1050,133605830910133),(1057,1103514961828012178),(1058,1950085030084952078),(1059,8191340776356541169818),(1060,9298023808193931911324),(1062,98416425255046),(1064,999917328870326406),(1065,1094498968963571890),(1066,1094498968963571893),(1068,73450582456316567458594962),(1070,138554371711148),(1071,9335151499467107565724),(1073,1094502817254269129),(1074,11437499272096421175334),(1076,134706416558269),(1078,13651140117479000203314),(1080,1540279456911474743),(1081,12953526444),(1082,12483526683),(1083,193522435817501),(1084,176478864867376),(1086,12885303343),(1088,17531121683048928624328710),(1090,106114953126063),(1091,8781496958631842013354),(1092,133055739748507),(1093,824256600088977543),(1094,102816283992218),(1096,1071958427885191337),(1098,76473487157030168680571050),(1099,995415378779332754),(1100,76473560948512811589664939),(1101,1139544861848338604),(1102,9335124487216131694765),(1103,1139539913509036205),(1104,8781492448434943377550),(1105,138553096110173),(1106,1099011915781652655),(1107,8818606641003596464298),(1109,8966117537147685855366),(1110,968374537145409671),(1111,139104530301116),(1112,9334921798841600958624),(1115,8781708627814932406441),(1117,67103352950441142543122578),(1118,106115490029728),(1120,16376070311),(1121,1135040159353831591),(1123,1139516821147680944),(1124,139104060137653),(1125,1139516821147615401),(1127,127557845835945),(1128,28455182395),(1129,549474892358483993),(1132,14362026009),(1133,14362542169),(1135,1139516820946280621),(1137,15772401839),(1138,1071984816164249742),(1142,1612351895698735142),(1143,869298094457921712),(1145,134152768118934),(1149,981870491076845706),(1150,819740354534367366),(1155,8781496958631842013357),(1156,842273747646120104),(1157,869297544769167533),(1161,106115489980585),(1163,1058449279075877039),(1165,8191345281055143190685),(1166,8670969634171383144587),(1169,1094478076094898346),(1170,1094477526137757831),(1171,6899911046515666509959),(1172,15638143144),(1173,1139511873076895912),(1180,9298230999068712509610),(1184,71939166783244619765596315),(1185,11437499272096421175318),(1186,101717107966124),(1187,12416639148),(1188,76171366630310925731004551),(1191,139104530268344),(1192,1139516821147631786),(1193,1139544861982597307),(1197,1396163716999208998),(1198,6125438744705404038538038238920710),(1199,175926223011887),(1201,106115154460838),(1203,101716906573977),(1204,12416549017),(1206,1076485117055426698),(1207,15680281961188467425322),(1208,4612104892776360001542),(1209,1099011914439475347),(1210,1777786),(1211,100067437764742),(1212,1071953480082833423),(1213,106115020071065),(1214,792729753094307879),(1215,133605159870645),(1216,8389607453),(1217,213858702778378),(1219,68725584125974),(1220,101716839465128),(1221,139104530170044),(1222,139104529817769),(1224,8781469930986696687784),(1234,1071985917487882413),(1235,1135040159353823399),(1236,139104060121269),(1239,1810554),(1241,103916131229862),(1246,414379548592275503),(1250,76169411027718040785748122),(1253,8187813948),(1254,8781699616766715854990),(1259,8187666454),(1260,8187813944)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2570094,get4 s2570094 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2570094 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18d407683650085 0xc04681eb03a2 0x13f4471816b05f2 0x10e2ec801b044a) (w 0xd840d7814b00c5 0x88c0ee81eb0272 0x4e600d816b044a 0x4e400d87910085)) (q (w 0x130437f40438bb2 0x9cc0b581b701f6 0xc5a07dc2250036 0x12c407d8047007a) (w 0xc640e686cd10d2 0x7ac0a584870906 0xbe4055800303d2 0x6c111827302ca))) (q (q (w 0xf62ec81390086 0x131c02986470b59 0x59401e80bb035e 0x7a40f5804304e6) (w 0xbe40558225011a 0x176409c801b02d6 0x41c00c8088807b 0xff422087830986)) (q (w 0xf3c09d4043890e 0x226c23a8043039a 0x59413e811f007e 0x10e001879301ca) (w 0xc4c22081710f99 0x10d42204047861a 0x148c2618047097a 0xc0e682d705b6)))) (q (q (q (w 0x2cc1ed833a808f 0x74422084c30032 0xc04681e903d6 0x119c01e81970036) (w 0x10c0238223090a 0x6c01e819703ba 0x2ae11181eb03d2 0x1ef421a875f0249)) (q (w 0x11d424384bd0156 0x65c0ee8047090a 0x7ac0f4801b007a 0x5c429d40ab8446) (w 0x3ee1aa84848177 0x2340e8827d01da 0x11c24284af0176 0xf40cb80430156))) (q (q (w 0x6c0f481dd0446 0x191c4eb404383d6 0x9dc0b283fd0b06 0x11c24380ab0086) (w 0x6c04681e903d6 0x10e01e81970446 0x8dc023c7510909 0x10c07182230766)) (q (w 0xd3c04440ab83d6 0x41c08284850186 0x2ee0ee81e9069a 0x39405d803f04f9) (w 0x88c021801b0156 0xf6c1b380fa807f 0xfc26180190166 0x2340f481d10882))))) (q (q (q (q (w 0xf40cb801b0006 0x1dc201fc1eb0446 0x9f406680ed0c8e 0x2340f5803f02e2) (w 0x1f343f4403f8036 0xbbc18683130a46 0x121424181cd0696 0x2ca021c00310d2)) (q (w 0x1102055c01907b6 0xc05584c30f0a 0x47c01682be8157 0xf401f802d80c6) (w 0x1f32031c22303ba 0xff422082dd05f6 0x18c0b284750962 0x65c00d81eb0986))) (q (q (w 0xfc1398271007a 0x18e1118487090a 0x12c41f684210675 0x18c260802d08ce) (w 0x65c02180ab090a 0xfc13881e903ba 0x23400d8223007a 0x181a016c1d103d6)) (q (w 0xb41b985c90636 0x9c402180ab011a 0x6c01e8197007e 0xb60f581e90446) (w 0xa7c32384a10bf1 0x10c14180ab005a 0xf40cb803f04e2 0x7ac0f482230036)))) (q (q (q (w 0x181c0de81988037 0x1d92016c60d0bf2 0x2514115403d837a 0x7ac0bf801b03ba) (w 0x47c0f585fe807f 0x91408b40438ab2 0x10c2ac8019023e 0x90400d85a08087)) (q (w 0x18e02181dd024a 0xfa055c16d0b69 0x492021c04300c6 0x1862031c1a9025a) (w 0x18c00c826b0c1e 0x91402189630d1a 0x30e16080088177 0x1d6405d82a10d26))) (q (q (w 0x10e02182450452 0x2ee26087c30151 0x165422f83950ec5 0x4b4120804481c7) (w 0x46402e40458392 0x237c0c982930c7e 0x1e943648043048a 0x3ee26b81c70982)) (q (w 0x1304364805308f1 0x1e9415885c90bda 0x3ec0e38043048a 0x41610888c081f7) (w 0x45e16781079366 0x8ec114820911e5 0xca405f81d88233 0x1d2c3e7854507b6)))))) (q (q (q (q (q (w 0x4e6021838904c2 0x30439b881911a1 0x25ec27940c1840a 0x10c1ed862f0182) (w 0x46409c81b90476 0x46404680430c9e 0xd9c05f804e8087 0xb2c02180e108ee)) (q (w 0xb32021c1190476 0x45c11d8043020e 0x11409240438476 0x10e0c4804301f6) (w 0x1160a186b50249 0x1e2435380f906e1 0x1822027c2a112a2 0xa0c471860d0952))) (q (q (w 0x71c46f82cd0b7e 0x4b42338209024a 0x914115822911e6 0x6bc0298112817f) (w 0x30604681d1044a 0x258c46084670951 0x61c47186090182 0x16fc30685c90506)) (q (w 0x71c46f82b1059a 0x3062f680bf048a 0x84447781ab0985 0x91409688c1024a) (w 0x24a424140e18182 0x724442837d0412 0x181207cc963048a 0x181c1d5832b066a)))) (q (q (q (w 0x45407b80ff130e 0x17b42df860d057a 0xc7439e85a881ef 0x11b4302837308be) (w 0x3dc1a4859b0d02 0x26cc0ab88e307d6 0x38407c82d3059a 0x2fc04682450182)) (q (w 0x30645186d0817f 0x49205fc0bf0311 0x38612288df1256 0x382021c043017d) (w 0x62402182a11226 0xfc0318226817f 0x2fc12281891216 0x6c115403f8086))) (q (q (w 0xac01486e68087 0x8e01185268053 0xae2bc81870581 0x11637481870089) (w 0x1ec015896d0e05 0x1f92003c0070af2 0x7ac114822d008a 0x1aac35c861a8057)) (q (w 0x1e00280070056 0x6f414180570ce5 0xfac20d85f91246 0x130c01f86b90bb2) (w 0x8b4114822f024e 0xe9c453404583d6 0x64c23e836f0b32 0x1c0c015800704ea))))) (q (q (q (q (w 0x118410681250052 0x7ac11682290286 0xa43eb84408053 0x8b40a184c3024a) (w 0x7ac1148461041a 0x1832014c0450c36 0x172415486070cda 0x248c092866b0c7a)) (q (w 0xa40d681330bf2 0x118418e8467041a 0xac0a180450e06 0x7ac01f822d0452) (w 0x8bc49240298986 0x14bc30383bb0c7a 0x43427584e90586 0xa0c2fc85c90c1a))) (q (q (w 0x7ac15389c5019a 0x23401f81230552 0x26cc4528134808b 0x1762031c1210422) (w 0xafc2b586b9032a 0xa0c046803f01ca 0x7ac2618063008a 0x1c0048029019a)) (q (w 0x5ac22040638986 0x18c37480090e32 0x2492031c4c3000e 0x18c492820b128a) (w 0x2512022c029008a 0x7ac0af88a5041a 0x30c49289230986 0x18e0148045017a)))) (q (q (q (w 0x18140de86230e01 0x18c2ec85f90b72 0x249405380af045e 0x1f9405e80cd0186) (w 0xa601f8029008a 0x1ce2022c1231129 0x10c11340638f56 0x18e03182dc8087)) (q (w 0x2fe09882490085 0x179a05ec0bd0185 0x3c427240c38eba 0x2dc1318033001a) (w 0xb1408880690172 0x155429b863309c6 0x3604a86fb06ba 0x176a05bc43f08d1))) (q (q (w 0x11b422f40e187b6 0x38e05d80e281cb 0x1bca055c69b0155 0x10fc0d940f182da) (w 0x8fc49540f782da 0x1ae056806a81f3 0x1ff2056c38703e9 0x182207dc4e50066)) (q (w 0x30c083c60d091a 0x44e07686788187 0x25e208bc6410975 0x4540c241198372) (w 0x4b42ec413192f6 0x3e609080f8826b 0x67a09cc2eb0e8d 0x4ee31782051302))))))) (q (q (q (q (q (q (w 0x178a0a1c9390365 0x17a20abc5bd0126 0x221a0bfc5c10126 0x5ac26084fd12ee) (w 0xaa42c284bc830f 0x181c06e85ec8313 0x42608d8108832b 0x46e02b84f10e89)) (q (w 0x4940b1c1631321 0x1bf430341998982 0x6a605f8124833f 0x6ae19781ef08c9) (w 0x5860ba8161036d 0x5820bac0570bb1 0xb8c2dc41618982 0x6ce0fc81da835b))) (q (q (w 0x181a0e6c21f043a 0xf8c0ecc60d076e 0x4920edc63f0cc2 0x7764c587430326) (w 0x3940ee83630df1 0x7a63aa80bb08da 0x3be0778417030d 0x1b7c1c380890211)) (q (w 0x12c17f82d705b6 0x63c1f589a501de 0xf6c26089070a26 0x11640f581ef024a) (w 0x22613e80bb03d2 0x3be12d85970909 0x6408b81eb0235 0x7a422c80890bb2)))) (q (q (q (w 0x59c1f540898176 0x2260f481250112 0x3ba084c3eb03d1 0x212408481990032) (w 0x45c044829d054e 0x49405d845903d6 0xb42ec408983d2 0xdb423e82290332)) (q (w 0xb5c23182e508ce 0x2417f88fb065e 0x63435784170096 0x9e4141829d054e) (w 0x6241ed84c102ce 0x494044888d0176 0xfaa016c1e907d6 0x7a409281c70332))) (q (q (w 0x6b42f6404b807e 0x12c00c86070bbe 0x12e01f802d07b6 0x2264c581930e85) (w 0x18342f683230bf1 0x16e414586dc81df 0x177c0ca85ed0bf2 0x45e05d80888213)) (q (w 0x98438f80ef0c0d 0xb402583db022e 0xdfc181402d824a 0x12c37b87b48097) (w 0xb405d846d0e86 0x1e7a016c3db033e 0x12e09685a7028e 0x3be0ab85a502fd))))) (q (q (q (q (w 0xb60f4802d07d5 0x2ec35382d50c2d 0xe0c21d4117805a 0x46e016897f0a8a) (w 0x94401684710d11 0xcbc0f34147805a 0x42c1c9417f805a 0x39c0b4868b02ae)) (q (w 0xb1400e852f09d2 0xd8c242822f0416 0x5fc0a38463063a 0x45c451802d08e2) (w 0x80c02340e787b6 0x228c016847101ce 0x17da023c3db022e 0x39e1a985c5052e))) (q (q (w 0xa0c07381e50039 0x5fc08b83db008e 0x1cba023c02d08e2 0x9bc18d831d06e6) (w 0x16dc2e386030126 0x39e23885dd0bfa 0x741b1820b0909 0x11c13081e50fce)) (q (w 0x11c408b817f01ce 0x46c01683db028e 0x11e23982b6803b 0x2ec016801d09e2) (w 0x1834344810881cf 0x74023811b07b6 0x80c0f282090176 0x3bc3b84109805a)))) (q (q (q (w 0x1f9c1b1848504a2 0xa8c13d80cd08e2 0x2ec02380e70212 0x39e1ed802d003a) (w 0xb400e804703b1 0x53200ec3db0176 0x742388463063a 0x39c1ed802d0212)) (q (w 0xb41b187ce803b 0xb400e874b003a 0xb60f78972803b 0xfe41f984570aed) (w 0x4841ff8508808f 0x253c3b983e08177 0x17ac36f83ff06e6 0x524236811f08f6))) (q (q (w 0x4a402340e7841e 0x17644a7837307ce 0x95437c83a101e6 0xaec092803f11c6) (w 0xecc14180bb01ce 0x11b42c18783041e 0xd2c3f840478292 0x160c3c1804710be)) (q (w 0x1962023c14908da 0x19ec02340e79312 0x4944bf808281df 0x4260a4846d0df2) (w 0x177c2dc80970ad1 0x1eec073839b073a 0x130a08bc1490242 0x49412483a1081a)))))) (q (q (q (q (q (w 0xbbc30281f7022e 0x4241b9838b0706 0x11c0a4846d086e 0x2541ae410981de) (w 0xde437a85650a9e 0x181419582e8822f 0x30c1d9852d022e 0x424077804705ae)) (q (w 0x7da08bc149115e 0x46e236894f10c6 0xc740a3c3eb01c9 0x11c24d811b022e) (w 0x524457810901de 0x7c41988146822f 0x1c2408b86a50496 0xb5c07781090186))) (q (q (w 0x3be0a488af008e 0x4261c584ab12cd 0x3be07783cb0be9 0x744297854908c5) (w 0x17ac04b86c3058a 0xaec1e5805f01e6 0x11b4092824904aa 0x26a411782830292)) (q (w 0xdcc3314117896a 0x51e16285f88237 0x45c159822f0236 0xdcc1c583830c0a) (w 0x3bc14180470766 0x49415980828237 0x12d44d4846d0df2 0x3be0a4811b01de)))) (q (q (q (w 0x253c08dc2ef0b35 0x114c0a4804701de 0x1a940628108808f 0x22ba077c2d70cf6) (w 0xf4a084c4370d5e 0x1ac4133414d8fe2 0x224412a85d90bd6 0x17c2f6849d0982)) (q (w 0x83c457841501e6 0x524023846d01c6 0x1ddc34283e082d3 0x3cc0b480e7063a) (w 0x17c0fb8117128e 0xecc3c180c501de 0xdcc107801d0c0a 0x3160a4846d008e))) (q (q (w 0x2394029862908f1 0x25a44a780bb024a 0xc341c685710212 0x217c1e9867b0b9a) (w 0x13041b9834b018a 0x11c236820f003a 0x3162f6849d0292 0x49418682b90299)) (q (w 0x12d431c820b0846 0x11c37c820f0982 0x524062859b08da 0x17ac1bc800c829b) (w 0x3bc127831d00be 0x10dc36f84f501ce 0x1be4117814d115e 0x7430280c50b36))))) (q (q (q (q (w 0x11b410785ed093a 0x39a006c149008e 0x316236859b0df2 0x105444887690bb1) (w 0x9544a38117115e 0xdcc3d681f701ce 0x13041d98109018a 0x11b4071801d0c0a)) (q (w 0x341ca8397078e 0x38c1f58149008e 0x114c0a4804708da 0xeac03b8008801b) (w 0xcac39682fd06d6 0xfd2023c01d01c2 0xbbc05d407787f2 0x3164c586170a12))) (q (q (w 0x25c094829107e5 0x1f41d7805f01e6 0x1352070c1d103e2 0x38401f805110fa) (w 0x105432c81b10bb2 0x13741a283e70826 0x11fc0a58145071a 0xa0c21483f905de)) (q (w 0x7430284c11316 0x1be43a184350f5a 0x3404480c5024a 0x3860a4845308da) (w 0x17c07980850bd5 0x744329807d075e 0x18144c582830cb2 0x1be421a87ad003a)))) (q (q (q (w 0xe84209825508da 0x3844a787430492 0x3404480c5024a 0x51a073c14908a6) (w 0x16cc1ae85550a6e 0x95412480e7063a 0x1eb4070894f045e 0x262c1418743086a)) (q (w 0x1be41b9801d0c0a 0x3404480c5024a 0x1a040a4845308da 0x33418e86fa818b) (w 0x3861d683a90b66 0x1f603f807d0cb1 0x74429785490cb1 0x17ac04b8085058a))) (q (q (w 0x104c070805f01e6 0x8bc12a82490742 0xdcc062898b0506 0x1be43d586050f5a) (w 0x11b43a18681086a 0x17e229800d0292 0xb741a283a90be9 0x253c26e82ef0826)) (q (w 0x1be43d687ab00be 0x1a0421a80c508da 0x340a484530e86 0x142408d80ba80bf) (w 0x262c02f81250416 0x52400684530112 0x17e43885de801b 0x1be2042c66f0b75)))))))) (q (q (q (q (q (q (q (w 0x2842ef409788da 0x8d42fe40bb8ee2 0x1b4c05440c58b7a 0x1400e88aa81c3) (w 0x3be09f855a81cf 0x3ce2f381e50185 0x262c2cd80970ccd 0x45e1f485e48213)) (q (w 0x42208dc50302b9 0x7432341478112 0xa6c417414987b6 0x4944c688ca829b) (w 0x1a940fb4169829a 0x53c018417f88da 0x6ec02b80168063 0x626323862e830f))) (q (q (w 0x10820c3c18709f1 0xcbc401418f8ace 0x262c23680e508c2 0x6b601884888333) (w 0x22140a1814d07d9 0x3de0b6843f01ee 0x10fc0c78939122d 0x22f40c2414382da)) (q (w 0x63e0df84f6830b 0x137c3e3804f1161 0x12f2027c03f02da 0x8431b404d809a) (w 0x5b43824021804e 0x6c61258228804f 0x54c1d683d504f9 0x10ac387840705e6)))) (q (q (q (w 0x3ee07d810c8377 0x1ee20f2c1c50f2d 0x182a0f3c28b0dda 0x159436a41e990a6) (w 0x144c43941f18b02 0x226a0fcc2a1059a 0x816150891708da 0x82e4c5833301c9)) (q (w 0x836199845b0d9d 0x8140af820b0dd5 0x7e60fc82a10d72 0x4940a684731131) (w 0xa840fc81c9038e 0xfb4150804e829b 0x11dc0a682a11136 0xfc1e681c9024a))) (q (q (w 0x57c022404f829a 0x13e01f814d009e 0x1dac0b385e7135d 0x53601f80450316) (w 0x3920c5c46d0ca9 0x9e4106846d0e7e 0xa840a6818b0dd6 0xe8420a8168829b)) (q (w 0xfc23688af1136 0x17620b4c14d0542 0x54c02785b3031e 0xa840b4803f0f8e) (w 0x231a0e3c4770317 0x62c090820307ae 0x62e0e38953009e 0x9ec13c85630309))))) (q (q (q (q (w 0x63a0c2c2a10316 0xa843df87c702a6 0x13c2d9803f0bb2 0x6160c28169007e) (w 0x1dac3e484110e09 0x130a0c5c03f0d9e 0x63e0c2804f0032 0x205401f81690f8d)) (q (w 0x1974463804f0542 0xf7a0e3c14d030a 0x21141d9856f0e6e 0x5cc208876b00ae) (w 0x52c0e381530092 0x6e402785d90396 0x6140a6865d118e 0x189c0f84049831e))) (q (q (w 0x1e240a985d90346 0x197446380490372 0x126027814d030a 0xf9c22784650c15) (w 0xabc384404f863a 0x53632c860a8297 0x20320b9c7ab0a65 0x39c30541858f56)) (q (w 0x63e472848681cf 0x130432141c784b2 0x13740a2875a8397 0xb1c11781b9129e) (w 0x17c2aa8537058a 0xa0c13883730bf2 0xc7425d814703ba 0x5a423680e501c6)))) (q (q (q (w 0x740f586050982 0x341f580f3020e 0x130428941698186 0x12421a818483bb) (w 0x52e127814b1192 0x182a0f8c32b0c15 0x118c30541f988e2 0x82e324860a840b)) (q (w 0x7ca106c45d0c15 0x112c19b41f38896 0x846236860a841f 0x182a111c3290c15) (w 0x11bc30541eb83d6 0x7be0f7860a844b 0xfb2116c68f0c15 0x1d0c30542378896))) (q (q (w 0x906188860a8477 0x1e52122c7df0c15 0x112c3e5424f8896 0x96e42c860a84a3) (w 0x182a130c8550c15 0x20d430542638ad6 0x9ae22587c084cf 0x2222137c44b10d1)) (q (w 0x112c46142918896 0xa5e350860a8527 0x182a0fac1f50c15 0x248c30542af924a) (w 0xace457860a8563 0x182a15bc44b1291 0x1f5c30542b98fb6 0xaf634a860a8577)))))) (q (q (q (q (q (w 0x182a161c44b0f99 0x1d0430542c58b36 0xb3e22589a68597 0x172a169c44b0f8d) (w 0x186c30542d58896 0x7b60f6860a85af 0x1a5a012c44b0049 0x112c21c42e58896)) (q (w 0xbe6355860a85d7 0x1e2a054c0a90c15 0x1ba430542fb8896 0xc0e22586b685ff) (w 0x182a072c0e50c15 0x112c421430d92fe 0xa6014860a8623 0x542071c0e30c15))) (q (q (w 0xac30541518896 0x2f605e860a8057 0x179a189c44b0f19 0x2b430543178896) (w 0x1e003860a815b 0x112011c0230c15 0x1c6c30540458896 0x226044860a8633)) (q (w 0x182a084c1090c15 0x13d4305407d80fa 0x11e023860a8637 0x182a070c0e10c15) (w 0x743054097812e 0x6ae0d5860a803b 0x182a016c02d0c15 0x664305404b8096)))) (q (q (q (w 0x5fe0bf860a8333 0x182a0a3c1470c15 0x161c30543238682 0x20622580808653) (w 0x62a0c4c44b0311 0x109c305418b8896 0x5a60b4860a8657 0xa1c1348179058d)) (q (w 0x8cc11882150996 0xc02134c4d90a6e 0xfa44b7428783e2 0x94418b432f897e) (w 0xbdc48d42518c76 0xcd602b85208663 0x21e219bc67d0221 0xaf219dc95f037a))) (q (q (w 0x96c0f482f900f2 0xbe62cf86d084b7 0x5721a0c42b065d 0x6fc19a434582fa) (w 0xc86190863e837f 0x15fc310834303f9 0x10a0fec5f105f2 0xbe6091823f124e)) (q (w 0x16a219ac2170ec9 0xf143bd43438ae6 0x9b6144826c8693 0x18cc16481190221) (w 0x155c33241198a6e 0x8407e4289816e 0x5b40a1889d0512 0x8dc31d800d087e))))) (q (q (q (q (w 0xa2617c81a881fb 0x2421a5c3d90db5 0x14f4273408f811e 0xc1c01d80df05ea) (w 0xf72048c32f0816 0x6a433540df803a 0x6a615882a3054e 0x22151c48b0c19)) (q (w 0xd360b88167124e 0x20a1a7c39b05d1 0x130c1a7818b0f56 0xbdc00682a30292) (w 0x137a0c5c3170c76 0x340c58175046e 0x207c0ba418b862e 0x18ec426800901d6))) (q (q (w 0xd3e006818b062e 0x62c1a7802102e9 0x9f2010c00d062e 0x3b43c282c3096a) (w 0x8417e800d02e2 0xa8c0a483170c76 0x228441181248043 0x5d621f816d0282)) (q (w 0x6ca0b1c11f02c5 0x1ff410f895b0066 0x62e319851b0e76 0x1a720d9c4c1116d) (w 0x34317434f8982 0x63e029818e86a7 0x86c18e81d10299 0x5362a7851506ba)))) (q (q (q (w 0x5b41168775090d 0x86e08f84c10366 0x21a116c0a90ef1 0x5fc1f582ef0b22) (w 0x38c0c182c50caa 0x21e26082110112 0x73a071c2a904f9 0x12fc3568765045e)) (q (w 0x20a400685f902ff 0x6e44d2818d074a 0x25c20c1c4c102c6 0x4dc0f380d50016) (w 0xcc45081610bda 0x1ff439d8053019a 0x13042fc85df0c1a 0x14dc38f8687023e))) (q (q (w 0x60c0b484f90c66 0x18141bb801901be 0x39209bc01d06e6 0xfac09b8147072a) (w 0xdcc00c80df0306 0x4940c787fc826f 0x58626085df12d2 0x5a40c1c4f90c66)) (q (w 0xcac00e80190c0a 0x73e10d8124831f 0x63c0e7800d0305 0x181400c832b026e) (w 0x17e209bc373003a 0x6c401f81d104da 0x1c5439d808d0bbe 0x21d427c863309b2))))))) (q (q (q (q (q (q (w 0xf6c30285ed0b92 0xb9c3024183801a 0xf920c7c18307b6 0xf6c30285b906f2) (w 0x63c27485650306 0x20c4283826a8307 0x3340ba418f8982 0x5d63fe873b00a6)) (q (w 0xc0a0f3c4350475 0xfc00e87270262 0x4ac266401d853e 0x284398821f087a) (w 0x1e00384c28263 0xa5210dc0a506d5 0x6a417f426d8506 0xa56312857e8353))) (q (q (w 0xca214fc49d0a55 0xf6c34142e787b6 0x58e21f816285df 0x3c2143c3db050d) (w 0xed41bd40f18542 0x87a17fc3e507c6 0xc5c0b441d783ae 0xd560f883aa8653)) (q (w 0x136a1acc1ab04b5 0xd0c47643618c76 0xabc05e82288687 0x3c07d42af83d6) (w 0x154c05c806906be 0x1cc428c84e109ae 0x1eb4065400f8126 0xe44403406984b2)))) (q (q (q (w 0x32e0b786b28173 0x37a07dc1e10bf1 0x16e20b7c3db046e 0x6d41bd82210e46) (w 0xa1410980530ff2 0x241c2f6862f0c8a 0x1d942bf81b90506 0xd5c14784c1045e)) (q (w 0x17e40a4863f09ae 0xd9c11441e1807e 0x11441fc81d1090e 0x227c30483e90686) (w 0x49c460829308ce 0x16a42c683db01be 0x164a109c1230292 0xf6c06f82130086))) (q (q (w 0x5be0b781e10246 0x4b409280f903b5 0x4b60b7814907b6 0x1dc402981cb0329) (w 0x234057884d0b5a 0xf6c096822b044e 0x8bc4ec412d8292 0x52401f85f9025a)) (q (w 0x95c0af80fa825b 0x17b404985b912d2 0x13041178865043a 0x183207dc1270bbe) (w 0x57c02282d304da 0x1f44212416f8246 0x17b438e81d5011a 0xe1c09c846702de))))) (q (q (q (q (w 0x177c14786570d12 0x13e428d812d01f6 0x37c0a484db0a5e 0x223209cc35707b6) (w 0x24c2f68771019a 0x52409c85b905c6 0x4b42ef8357051e 0x8d43a985f88397)) (q (w 0x1dc410e85c9019a 0x18fc26b8093092a 0x129a0edc4f90a36 0x12ac013860d03b2) (w 0xe1c0a28467024a 0x76c2dc86570d12 0x49c2ef859d051e 0x13e428d812d01f6))) (q (q (w 0x37c0a484db0a5e 0x72e0e5835707b6 0x131438982690bf1 0x2642dc8283006a) (w 0x1b2c0ff80110b92 0x191414f871d05c6 0x135c2f6819510ca 0x13e426c851b0c7e)) (q (w 0x13e428d80fb0396 0x177c09384db0a5e 0x5241ab828f025a 0xf8a0e5c3db01be) (w 0x192a0ecc5c90772 0x195c3448139028a 0x74410f80930b72 0x37c09380fb0396)))) (q (q (q (w 0x146c26d852f07b6 0x4b42ef814909f2 0x5bc24b89cc81f7 0x1a2423382090622) (w 0x37c260822f0cae 0x4e61ab828f07b6 0x36c08e820110d9 0x70c0e08609021e)) (q (w 0x1d942bf86bf0336 0x13040e881390432 0x146c29783db01be 0x17e42d4858d09f2) (w 0x177c04e81d9003a 0x159431f84d7025a 0x5241ab828f09b6 0x85c14a810e81b7))) (q (q (w 0x18fc26b83350336 0x5161a18608823b 0x119c22883e7031e 0x85432b868907f2) (w 0x36c08e89d9045e 0x13040ec801d0bf2 0xd5c14783db01be 0x16a42c684db0aca)) (q (w 0x36e09685df0292 0x46431081390d79 0x17240dc801d0bf2 0x14c06680d3036a) (w 0x130406d85ad0ee2 0x52427c8357051e 0x67a00ec0fb025a 0x234c2fc875301e2)))))) (q (q (q (q (q (w 0x3340da81b70372 0x12543b880530b92 0x742dc80930ca2 0xd5c14783db0982) (w 0x177c0a4863f09ae 0x14a200ec0fb025a 0x65432281ff00a6 0x177c07d801d0bda)) (q (w 0x130431f84d7025a 0xa3c0a483db01be 0x23c17f401d86ae 0x133c17f408f8ee2) (w 0x16c02c808f01ae 0x5a047c3610aca 0x37c27c808f037a 0xd5c147814907b6))) (q (q (w 0x176402880190b72 0x24c4eb4051803a 0x642dc80510bbe 0x760a4801d0bb2) (w 0x12aa028c01709f1 0x7c018408f870e 0x7e00e80c906de 0x51a018c07f041d)) (q (w 0x6bc2ec407f870e 0x29605280e68193 0x14206bc1f304fd 0x1dfc3834051837a) (w 0xf9206dc01d0ee2 0xc5c31f40e78cc2 0x4c00a857481e3 0x18b444887a681f7)))) (q (q (q (w 0x1304256860d0c82 0x100c1d783b10766 0xa0c26d859d05e6 0x466303815304fa) (w 0x13fc192809f0b59 0x22040ad80fb0a02 0x17b408c840502fa 0xc742bd85d9019a)) (q (w 0x119c22a8073067a 0xfa438f858b08a2 0xddc1af41198926 0x132429c809f05c2) (w 0xbd41d88543051e 0xcbc205830705e6 0x154c30380cd0232 0xcf418e840101e2))) (q (q (w 0xfa422a807308a2 0x1ce249871f0b16 0xee01c803b0815 0x1dbc17780cf0c09) (w 0x151c264800b01f6 0xc1c17982f50a86 0x54c197840b0122 0x1cc0e880710502)) (q (w 0xfa407884d70076 0x176406684010926 0x32005c5ed0c0e 0xf7201dc3290f7a) (w 0x6cc14c4071803a 0x57c2ec4073870a 0x5a435782ba8123 0x33e00e8604813f))))) (q (q (q (q (w 0x2362078c0ed02c9 0x121207dc5b9003a 0x13a08cc6b50b5e 0xcc09e404f83a2) (w 0x1afc30f8174823b 0x4e607d8352825b 0xca401d83990c55 0x49c02b86a88077)) (q (w 0x9242ec8043037a 0xec07c812501fa 0x6242fc862f0652 0x4e407d80cf012a) (w 0x1834245862e81fb 0x3f607d80fd027b 0x138426b852f0239 0x136c3b885ad018a))) (q (q (w 0x18ec2fe85e30c7e 0xe6435a81f6818b 0x47600e87bf08ee 0x5261a8844d066d) (w 0x17643ab80e70a69 0x4940a480530282 0x742fc85df046a 0xec194809501f6)) (q (w 0x31409c862f023a 0x33c04a82d101fa 0xee07d813d01f6 0x22062c2230631) (w 0x49419181f9005a 0x18bc0b4800d0512 0x6f4282402d81f6 0x17e405985d502a6)))) (q (q (q (w 0x176416b8283024e 0x12c14482af0086 0x9243178169001a 0x1c407d801d005a) (w 0x27c3b8402d8076 0x7ac44680cd074a 0x1304038802d0272 0xb606780950076)) (q (w 0x18ba025c03b01bd 0x1afc017409f81f6 0x177c11a814d0a5e 0xd4c04f81690bf2) (w 0x33c04a802d01f6 0x4a433b402f8076 0x3a40e8881f0bb2 0x8d438685c9001e))) (q (q (w 0x183412e838f01f6 0x5a42fc802f0bbe 0x12c0168353013e 0x3e07d803b019e) (w 0x3424580490c19 0xb600e80fb0c5e 0x7407d804906a5 0x1764185818a805f)) (q (w 0x19440ba835f002a 0x15bc2b286330a9e 0x181407d85df07ca 0x5a4007803f003a) (w 0xb43178491001a 0x3ec00e803f0b66 0x3e007802f0c1a 0x16e2016c7250b81))))))))) (q (q (q (q (q (q (q (q (w 0x2284092400f801e 0x1c2a017c4c10232 0x21dc1ae85c9063a 0x13a430685510aca) (w 0xe143c782f709da 0x28436b403b82ea 0xdcc0e2817e8097 0x256006862f0bf2)) (q (w 0x1eb43f880730249 0x50c36283970f7e 0x2540b680ab09be 0x6400e84c107ba) (w 0xb52039c237001e 0x2204fc00f048e 0x29c1ee801b0226 0x3c00c80ef0146))) (q (q (w 0x14c01740ab803a 0x135c08685ad019a 0xef4306402f8c7e 0x49c1fc81448167) (w 0x8f41be848701bf 0xdcc18b800f024a 0x3c00c809f00e6 0x27e03983170c5e)) (q (w 0x92c24380df0b25 0x1cc18b800f06e6 0x1cc18b862f0246 0xd6c03b409f813e) (w 0x92c0178043090e 0x15cc007801906e6 0x2ac08f862f0b52 0x1cc18b80cf013e)))) (q (q (q (w 0xcc184831e80ef 0x12c09584550336 0xfa40ea87fd0e76 0xddc30485df0bda) (w 0x135c26d84c10c5e 0x146c38f858b0c7e 0x1814039831709f2 0x1cea025c01d00ee)) (q (w 0xe3c30485df0016 0x3c00c819700e2 0x1cc18b863f09ae 0x97400e80770c0a) (w 0x14c0e3400b8096 0x130405087fd005e 0xbe31f84d7001e 0x242c14e815f0605))) (q (q (w 0x1db2025c00b007e 0xa6c12682cd0372 0x177a039c00b001e 0x147c0c140778e76) (w 0x640058071013f 0x12c09240ab801e 0x8dc0a1860900e6 0x124306800f0032)) (q (w 0x12e00580ab003a 0x260401782530b85 0x122c31783730096 0x6405580490c1a) (w 0x2c01f8605001e 0xa2c0fe400b803a 0x642878162805f 0xae2025c071001e))))) (q (q (q (q (w 0x1ce1c587ad086a 0x2ae005800f058a 0x2ac30681e50bd9 0x17e4038800f0496) (w 0x12c4b480aa819f 0xd4a025c071001e 0x33c005800f026e 0xb1405985a28157)) (q (w 0xdcc1bb80551042 0x2c31785ad0ee2 0x21c017860c8167 0x2cc046813f024a) (w 0x18142fc85ed0c12 0xfac165800d003a 0x64125800b0156 0x4dc317402f801e))) (q (q (w 0xbc005800f010f 0x17cc015402f801a 0x44c44580090146 0x64005801d03d6) (w 0x812015c071001e 0x78c01388230746 0x640b680710016 0x5a40434027801e)) (q (w 0x2c09b800e810f 0x73a055c02f0056 0xef43d684d102ee 0xd7c1f0803b05be) (w 0x8c42a885650156 0x183427684e90466 0x12c0ba8027025a 0x17e400780190016)))) (q (q (q (w 0x181403885df0142 0x21c00e802f0056 0xbc015800b001e 0x3c04f80188057) (w 0x1e1a017c02b00e2 0x2dc065820d10ba 0x2504097881f00ba 0x49407b81c9069e)) (q (w 0x2c260802702da 0x77400e804900e2 0xbc00780190056 0x135c1b98160804f) (w 0x5a4133863f0c5e 0xbc0ee802707d6 0x181400780190016 0x2e00e802b007e))) (q (q (w 0x1762007c48f0c0d 0x10b4221401992fa 0x9e18785aa803b 0xedc392837301b5) (w 0xbe00584c28057 0x1fa01dc1c30591 0x8cc01d404b8152 0x17600588e28077)) (q (w 0x1eac0a340718bb2 0x1eb42dc407f83ce 0x12c015860c810f 0x9143f184808057) (w 0x12e00581f10422 0xdcc1c3802d02ad 0x27e005853e805b 0x177a055c2250e99)))))) (q (q (q (q (q (w 0xcf419240b3807e 0x2de1f4845508a2 0x28404e88210a9a 0x35406e85a90b1a) (w 0x55419740cb83aa 0xfa4228843d085e 0x250c10f8013099a 0x163426980cb0b5a)) (q (w 0x75406a80d90b52 0xbcc4d783ac8027 0x10ac38f857b0812 0x4c42f840cb8016) (w 0x32c132825f02aa 0x35406c85a909a6 0x1814304860d019a 0xfac01f801304b6))) (q (q (w 0x4e33a80b30c12 0x208404e80550b59 0xda421583fb077e 0x136c2c086090026) (w 0x2da009c6750166 0x7fc0ac80010a96 0xfc1c7825b03aa 0x630285a90b1a)) (q (w 0x15626783bd07c5 0x15401b80350811 0x16042b2842b07f6 0x43c38f857b09b6) (w 0x1eda01bc63f09ae 0xfc0168257003e 0xa7c2e98115011a 0x182401b86150b82)))) (q (q (q (w 0x1dc4049809d0132 0x181404c809d0002 0xfac009873b0ee2 0x2cc31f84d70c12) (w 0x26bc1d540138cea 0x7541f48455063a 0x7e00585a90b1a 0xf0c18283ef0039)) (q (w 0x15342b083e3051a 0x136c2c085651042 0x1c7c2bd863f0aa6 0x7606e80d501a2) (w 0x87c1fb804f0641 0x15cc269812b05c2 0xdd400e402d8b52 0x18140508243005a))) (q (q (w 0x127c01f801f04b6 0x761f5800b019a 0x157c18283e9028d 0xdcc25e842907f6) (w 0xf8c1f283b3067e 0x37400e8085056a 0x136c2c0856501a2 0x7624f871f0af6)) (q (w 0x260c100858f08d5 0x7fc1f4815908a2 0x16a42c6804103aa 0x2a40cc401f8ee2) (w 0x26404e8001003e 0x7439d87710c0a 0x18fc26b8013093e 0x19d41f5803f0166))))) (q (q (q (q (w 0x1762000c05d0c12 0x16e2000c001037e 0x2ca009c6070056 0x62f6800d0002) (w 0xcc094805b0399 0x5e4266811a801b 0x42c28585210072 0x44200ec099013a)) (q (w 0x18cc28d810d001a 0x2c196821a803f 0xb6005836e8057 0xdaa019c00b0759) (w 0x2c37f40378016 0x10600586f08073 0x1b1a027c00b0f09 0x2c423405d8016))) (q (q (w 0x27600588ba810b 0xc02059c00b10a1 0x2c48e40b78016 0x33e00582b68197) (w 0xb92012c00b0049 0x2c20f40d18016 0x1ae005806a81ab 0x18a014c00b0051)) (q (w 0x2c12740638016 0x37600581ba81b3 0xd2a06fc00b0661 0x2c19c40e78016) (w 0x3de00582e881df 0xd52003c00b000d 0x4cc2ec400b8016 0x3f60b585d881f7)))) (q (q (q (w 0x1762085c1970ad9 0x22142ec411584d6 0x46e44585d88233 0x176208ec8ad0bb1) (w 0x6042ec41239226 0x4b60cb88148257 0x1762097c1970dc9 0x65c03541318c6a)) (q (w 0x4ce2f785d880d7 0x1762089c1130bb1 0x12c05441378ede 0xb641a4407f80fe) (w 0xae1c3802a8273 0x51a09cc2db0271 0x25209ec82b112e 0x1c8430640018002))) (q (q (w 0x97400040958b92 0xa840918124827f 0x1832091c0010296 0x48c0a981418682) (w 0x1c430483170122 0x11409141438002 0x20405b40458002 0x44118281022a)) (q (w 0x177c04c8054822b 0xd421583fb0022 0x136c2c085650282 0x33408787710c1a) (w 0x18240a18045022a 0x1c418b84f90c66 0x1561528000808b 0x2091c1670001))))))) (q (q (q (q (q (q (w 0x82c000414382e2 0x3b60768000828b 0x2075c0eb0001 0x9dc00040e981d2) (w 0x52e13980008293 0x20a6c2790001 0x9ec000415584fa 0x566155800082af)) (q (w 0x5720adc2810001 0x7ac000415d827e 0x246048800082bf 0x207ec0fd0001) (w 0x9c4000416183de 0x596154800082c7 0x20b3c2a70001 0x13c000416984ea))) (q (q (w 0x42e0858000809f 0x20b5c7810001 0x1ef4000416d8f36 0x17602e800082df) (w 0x20b8c2630001 0x99c00041758ed6 0x5fe3c4800082ef 0x20c0c13f1101)) (q (w 0x1bac0004183918e 0x63e46480008313 0x20cac8250001 0x242400041978d6a) (w 0x32e06580008333 0x20cdc2c10001 0xac400041af8d3e 0x4ae09580008367)))) (q (q (q (w 0x20dac9510001 0xdc400041b78c7a 0x4c609880008377 0x20e0c2eb0001) (w 0xb4c00041338266 0x71624c80008387 0x20e3c4b90001 0x44c00040298052)) (q (w 0x72632080008227 0x205fc0bf0001 0x6c00040438086 0x2f605e80008037) (w 0x20e5c3130001 0x8c00041038206 0x3ce07980008047 0x20d5c1ab0001))) (q (q (w 0xc8c00041cd8d22 0x1260248000839f 0x206ec0dd0001 0x4dc00041d59046) (w 0x76609f8344826f 0x20edc2510001 0xbe400040df81be 0x7862d8800083bb)) (q (w 0x20f1c2890001 0xd3400041a98352 0x7ae177800083cb 0x62a077c0ef0001) (w 0x38c000418b827e 0x7be103800081c7 0x2003c0070001 0x35c00041f78cbe))))) (q (q (q (q (w 0x6078800081af 0x72006c13f0019 0x4fc00f401d827e 0x3c60388608803f) (w 0x56407783cb0099 0x12cc3d586ee809b 0xcc0ab83c70b06 0xf1c14880f681df)) (q (w 0x5a43b884bd011a 0x7ac0f980ef019a 0x26bc06c40ef831e 0xbcc0c7812501de) (w 0xfa4197840b0852 0x3c4048831702a6 0x50206cc0710272 0x3c406c80ef862e))) (q (q (w 0x17e206cc15300e2 0x63c0e182831396 0x3c618b832f0852 0x16042178179088d) (w 0x45c22a413989b6 0xc5c04c806d00de 0xd409c818080db 0x4430480f1006b)) (q (w 0x1b427c8633021e 0x163408a80cd0ee2 0x3ba037c3170b52 0x1bc18b8609006a) (w 0x13e4319810f0022 0x454066877100da 0x36418b85a90b1a 0xa1a008c071008a)))) (q (q (q (w 0x226a01ac1e90292 0x116108829702c6 0x62c30483f101b9 0xc74190860d002a) (w 0x1cec3fe80cd016e 0x18cc26d859d0142 0x177c25f857d09f2 0x11407e80350c0a)) (q (w 0x11408383eb0122 0x4403883eb0122 0xc6c19980e2802b 0xc7402f8373028e) (w 0x18fc0bb80e50aa6 0x1c41f5804b0c0a 0x12a01ac0150022 0x9c01940458022))) (q (q (w 0x15941f083b30476 0xc6c1b9805f0a9e 0xc74108815502ca 0x1de2013c3eb01ca) (w 0x62019c14b073a 0xcc013401980a6 0x30c022860501ca 0x1c41f5803501e6)) (q (w 0x1a2013c0150022 0x3fc120812505da 0x39c3d582dd02ce 0xe400180b10202) (w 0x55414382bd0016 0x41c04a400b83e2 0x3b40a281f506e6 0x984062800b01d2)))))) (q (q (q (q (q (w 0x1c41f5835903d2 0x2e01380150022 0x2843fe8019043d 0x177c00cc51b0c66) (w 0x17e2019c1d10232 0xd614181b9058e 0x17a42f281fd0bb9 0x74401980350032)) (q (w 0x660aa815b0506 0x6406680bb0c09 0x13e426d852f0c0a 0x54013800b02ee) (w 0x41c008807107d6 0x30a005c071004e 0x7ba008c31702be 0x14c087401582ca))) (q (q (w 0x10a00cc4f90c66 0x77a013c249026a 0x4c4092823f020a 0x2440f1813701d6) (w 0x4ea019c00b004e 0x2408e811b002a 0x56c08980eb004e 0x7140388011029a)) (q (w 0xd60058033004e 0x15fc11782cf0085 0x55407182830bf2 0x440138199007e) (w 0xb2425e83c0808b 0x3241d981b90322 0x3ec11780190b46 0x3b40a581e10266)))) (q (q (q (w 0x136c2978045019a 0x7140388011007e 0xd40cc801b0066 0x322008c00b004e) (w 0x240c680fb0046 0x6cc1658113057e 0x440af817103da 0xfac0138033038a)) (q (w 0x2e005803f00e2 0xfa40fb80b90815 0x16a42c686090b92 0x17240ac815502a6) (w 0x1c4008c60701a6 0x2040fb85c88033 0x23c06d80370772 0x43404685b9070e))) (q (q (w 0x177a011c4f90c66 0x43430380230126 0x6627c86330032 0x64302801100ed) (w 0x4603884f90c66 0x2a404489750211 0xa5c0728161027a 0x19fc03883eb0022)) (q (w 0xc2008c00b00e2 0x25d400cc0370fe2 0x43403b808d0c0a 0x8e27c8633019a) (w 0x1f40a5822d0279 0x44011829701ca 0x2c03883eb0cfe 0x4da008c00b033e))))) (q (q (q (q (w 0x56a011c09103c6 0x23400d8771019a 0x6423e82ac8063 0x5409980e30192) (w 0xc0f180fb004a 0x9c011803101a2 0x4aa00ac0710c76 0x5400cc12502ca)) (q (w 0x54200ac02701f2 0x4940b2814d03a2 0x8c31d85a90b1a 0x3e403880270032) (w 0x44005819f002a 0x652005c0110052 0x6b40634011809a 0x7cc10182cc802b))) (q (q (w 0x53c1ff401985f6 0x12fc33881a28047 0x1e400280b2804b 0x73402481f30102) (w 0x2c1518024804f 0x1822012c02702a6 0xff404240278182 0x17413784830df2)) (q (w 0x18fc2ae80608067 0x95405980330c76 0x494002808100f2 0x70c0e381cb02b6) (w 0x5201ac17f02da 0x16cc18a40158f5a 0xe413780f7002a 0xc5c31f84d700ba)))) (q (q (q (w 0x1472002c0050016 0x1e412a8005004e 0x494141810b00ea 0x6240e181cb02b6) (w 0x18fc26b817f038e 0xd418b84db0b3a 0x682002c00b004a 0x6fc2ee40158616)) (q (w 0x2a012c00b000a 0x19c4ae4015802a 0x540a9819d01ae 0x7ec141852f0076) (w 0x5c02d84a1007a 0x6f425f867109f2 0x177c005802509b6 0x5e00285f8802b))) (q (q (w 0x10433b80870105 0xc2c00583170c76 0x2c00a8017000a 0x13ec0ec40158bbe) (w 0x61c2ee401782fa 0x862012c2a3037e 0x92013c1d30462 0x16002800b002a)) (q (w 0x19c40ea81530345 0x560058005097e 0xb32012c09903ad 0x1540058197025a) (w 0xde0cb8182806b 0xe62db83810955 0xe4164822f0309 0x24c050852f0c0a)))))))) (q (q (q (q (q (q (w 0x69435480350c4e 0x2c09482a30082 0x2c02b83170c76 0x21f201ac005002a) (w 0xa8c00581b9006e 0x177c01a8005002a 0x18fc26b86e0800b 0x560058005019a)) (q (w 0x640da40358546 0x6940d381b902a6 0x43c27786710252 0x33400580490042) (w 0x257200cc63b01d6 0x6f401d8027004a 0x16c2fc830b12be 0x4a443e81a4804b))) (q (q (w 0x5400c800b004f 0x1cec2778671006a 0x14bc0128005019a 0x13bc27484d30ce2) (w 0x334005873b09da 0x1401a80150032 0x13bc3388026804b 0x943028021021e)) (q (w 0x33400580150032 0x162ef8035000a 0x5617e81430585 0x540aa819310b9) (w 0x6602780ed0286 0x96002803f0bf1 0x1b0400488cf0001 0x6c3f8802d00c6)))) (q (q (q (w 0x840ed81030f56 0x6e005806b0c76 0x24000824902e5 0x5ac3d587f100c6) (w 0x6005806b046e 0x5bc21b861d0585 0x1ac00481e30246 0x50c01880d08043)) (q (w 0x1ac00080210006 0x14012801b0016 0x1eac17b81c08003 0x2bc06780d50902) (w 0x2405f81dd03c6 0xe005806b0032 0x354241822f0079 0x2fc0ee80af019e))) (q (q (w 0x50c01840198546 0xc00c80d10012 0x415185f900d6 0x60058005007e) (w 0x3b400a84b502a9 0xb0a001c143009e 0x59421b816f0376 0x92401940158246)) (q (w 0x4940db819b00f6 0x140f1863b0012 0x540f181e1025e 0x2c31d80110006) (w 0x1dc2001c00501f2 0x140406684c90136 0x54c0bd815d02aa 0x49c02c805b0bc2))))) (q (q (q (q (w 0xa0c021860500a2 0xf425081bd045e 0x4601f85f90802 0x4424580030c19) (w 0x600080050016 0x4001c239005d 0x92c02140018016 0x6f41858504800b)) (q (w 0x5600080288023 0x17e42dc86d90bbd 0x13e200ac0150016 0x1fc0244019803e) (w 0x2a00dc0150002 0x6c010c02f0472 0x38420c81aa8037 0x7d4023809d11fa))) (q (q (w 0x7c400a803f05ce 0x15bc1f040258002 0x2c0008093003e 0x1eac04f83b30b72) (w 0xbc0f8802506e6 0x6c00740258002 0x400c401b804a 0x24c00d80198016)) (q (w 0x5401f85df0b72 0x7c2b783e48037 0x177c000800b11b6 0x5401f801b0b66) (w 0xaca001c00b0006 0x25c18d81c9086e 0x5600180010656 0x6e001800100e6)))) (q (q (q (w 0x7c401580cb0011 0x960008003015a 0x8a013c30b00c9 0x2074306402385e2) (w 0xa62fc81bd0b92 0x183407a84310675 0x8cc118848707f2 0xddc1ba8027045e)) (q (w 0x2c2fc8029037a 0xac1b980288057 0x6c01286050016 0x5c00840298bbe) (w 0x1642c484450946 0xc2c30686a9003e 0x8cc118848707f2 0x17e40de8027045e))) (q (q (w 0x4200800b0032 0x28401286050036 0x37a008c0250c0a 0x1eb400840178792) (w 0x177c0018029002e 0x1c05380088023 0xc0af81b1039e 0x22003c0110002)) (q (w 0x40f880cb03ea 0x1454006873a8013 0x284000800b09d2 0x18c41a383e0801b) (w 0x14bc184895f094a 0x1aa400f856f001a 0x9c119830b0c1a 0x2842fc8019037a)))))) (q (q (q (q (w 0x36302800b0002 0x241c083c7013d 0xc00081f1014a 0x2c4de85f88013) (w 0x10d41d982b30506 0x541b987ad03ce 0x4a008c0030002 0x2c0078019003a)) (q (w 0x177c0018001016a 0x3c00685de801f 0x1e00880070802 0x48408f81a9057d) (w 0x29c05e850d03ca 0x6c412580050146 0x40af80030016 0x1601080070022))) (q (q (w 0x60c06681b9064d 0x10a4208865d02fe 0x24054817502de 0x15c0248001005e) (w 0x8e400180050016 0x1722003c02f0016 0x1ff427485650f42 0x183430285df00ae)) (q (w 0xc0d780250013 0x2c0038005007e 0x145c088400d8042 0x22c01180c7011a) (w 0xe1c0528657061a 0xc12b80ab035e 0x228c0048001000a 0x1401f8003035e)))) (q (w 0x2c02b800d000e 0x0 0x0 0x0) (w 0x0 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  intro h15 h16 h31 h39 h55 h59 h72 h79 h95 h97 h103 h112 h115 h120 h123 h124 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u8 := (R (R (R Z3906 u39 39) u72 72) u103 103)
  have u17 := (R (R Z3993 u39 39) u103 103)
  have u81 := (R (R Z3994 u39 39) u103 103)
  have u33 := (R (R Z4079 u39 39) u103 103)
  have u48 := (R (R (R Z4105 u39 39) u103 103) u112 112)
  have u50 := (R (R Z4106 u39 39) u103 103)
  have u114 := (R (R Z4107 u39 39) u103 103)
  have u51 := (R (R (R Z4108 u39 39) u103 103) u115 115)
  have u56 := (R (R (R Z4110 u39 39) u103 103) u120 120)
  have u40 := (R u56 (R u48 (R u8 Z2031 8) 48) 56)
  have u47 := (R u63 (R u48 (R u15 Z2392 15) 48) 63)
  have u64 := (R u63 (R u56 (R u48 Z3272 48) 56) 63)
  have good : Claims4 f s2570094 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u18 Z1306 18),Z2700,Z4076⟩,⟨(R u65 Z452 65),(R (R Z1499 u95 95) u125 125),(R (R u124 (R Z3118 u123 123) 124) u128 128),(R u65 Z452 65)⟩,⟨Z716,(R (R Z1901 u97 97) u103 103),Z3521,Z716⟩,⟨(R u18 Z1093 18),Z2253,Z3826,(R u18 Z1093 18)⟩⟩,⟨⟨(R u65 Z125 65),Z1369,(R Z2748 u125 125),(R u65 Z125 65)⟩,⟨(R u15 Z531 15),Z1530,Z3185,(R u15 Z531 15)⟩,⟨(R u82 Z907 82),Z2076,Z3585,(R u82 Z907 82)⟩,⟨(R (R Z1151 u31 31) u55 55),Z2313,Z3875,(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨(R u65 Z227 65),Z1425,(R (R (R Z2855 u103 103) u115 115) u120 120),(R u65 Z227 65)⟩,⟨Z603,Z1606,(R u127 Z3260 127),Z603⟩,⟨(R u82 Z997 82),(R u34 Z2131 34),Z3641,(R u82 Z997 82)⟩,⟨(R u56 Z1197 56),(R u48 Z2345 48),Z3939,(R u56 Z1197 56)⟩⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u103 103),Z1456,(R (R Z2960 u123 123) u125 125),(R (R (R Z351 u72 72) u79 79) u103 103)⟩,⟨Z650,(R u51 Z1766 51),Z3437,Z650⟩,⟨Z1052,(R (R Z2196 u47 47) u59 59),Z3749,Z1052⟩,⟨Z1265,(R (R u48 (R (R Z2458 u16 16) u47 47) 48) u64 64),Z4039,Z1265⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u82 Z1323 82),(R Z2724 u55 55),(R (R Z4109 u39 39) u103 103)⟩,⟨(R Z509 u66 66),Z1503,(R (R u124 Z3123 124) u128 128),(R Z509 u66 66)⟩,⟨Z723,(R u34 Z1922 34),Z3539,Z723⟩,⟨(R u82 Z1108 82),(R u124 Z2265 124),Z3832,(R u82 Z1108 82)⟩⟩,⟨⟨(R u65 Z129 65),(R (R Z1390 u95 95) u123 123),Z2753,(R u65 Z129 65)⟩,⟨Z547,Z1535,(R Z3199 u64 64),Z547⟩,⟨(R u51 Z935 51),Z2096,Z3596,(R u51 Z935 51)⟩,⟨Z1156,(R Z2323 u125 125),Z3883,Z1156⟩⟩,⟨⟨(R u65 Z237 65),(R u124 Z1429 124),(R (R u56 (R (R Z2884 u40 40) u55 55) 56) u64 64),(R u65 Z237 65)⟩,⟨Z616,(R (R (R Z1631 u16 16) u31 31) u64 64),Z3321,Z616⟩,⟨(R u82 Z1008 82),(R u98 Z2151 98),Z3701,(R u82 Z1008 82)⟩,⟨Z1213,Z2364,(R (R Z3949 u39 39) u103 103),Z1213⟩⟩,⟨⟨(R u1 Z411 1),(R Z1468 u31 31),(R (R Z2989 u50 50) u60 60),(R u1 Z411 1)⟩,⟨Z654,(R u98 Z1827 98),Z3460,Z654⟩,⟨Z1059,(R Z2217 u123 123),Z3760,Z1059⟩,⟨Z1273,(R u51 Z2499 51),Z4049,Z1273⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u82 Z1332 82),Z2730,Z4128⟩,⟨(R u15 Z517 15),Z1513,(R u63 Z3128 63),(R u15 Z517 15)⟩,⟨(R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47),(R u98 Z1938 98),Z3560,(R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47)⟩,⟨(R u82 Z1115 82),Z2294,Z3848,(R u82 Z1115 82)⟩⟩,⟨⟨(R (R Z190 u66 66) u72 72),Z1395,(R u56 Z2767 56),(R (R Z190 u66 66) u72 72)⟩,⟨(R Z559 u79 79),Z1540,Z3221,(R Z559 u79 79)⟩,⟨Z951,Z2109,Z3615,Z951⟩,⟨(R Z1177 u95 95),(R Z2328 u125 125),Z3918,(R Z1177 u95 95)⟩⟩,⟨⟨(R (R Z296 u66 66) u72 72),(R u124 Z1436 124),(R Z2934 u59 59),(R (R Z296 u66 66) u72 72)⟩,⟨(R u15 Z621 15),(R (R Z1656 u95 95) u128 128),Z3328,(R u15 Z621 15)⟩,⟨Z1021,(R u98 Z2160 98),Z3719,Z1021⟩,⟨Z1235,(R Z2376 u112 112),Z3958,Z1235⟩⟩,⟨⟨(R u1 Z423 1),Z1478,(R u124 Z2995 124),(R u1 Z423 1)⟩,⟨Z677,(R u98 Z1841 98),Z3465,Z677⟩,⟨Z1069,(R Z2222 u123 123),Z3784,Z1069⟩,⟨(R Z1282 u81 81),(R u51 Z2610 51),Z4055,(R Z1282 u81 81)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z1363 u31 31) u59 59),Z2738,Z4161⟩,⟨(R u15 Z524 15),Z1525,(R u63 Z3138 63),(R u15 Z524 15)⟩,⟨(R (R (R Z827 u72 72) u79 79) u112 112),(R (R (R (R Z2061 u72 72) u103 103) u112 112) u120 120),Z3578,(R (R (R Z827 u72 72) u79 79) u112 112)⟩,⟨Z1130,Z2306,Z3866,Z1130⟩⟩,⟨⟨(R u1 Z211 1),(R Z1420 u60 60),Z2789,(R u1 Z211 1)⟩,⟨(R Z590 u16 16),Z1546,(R (R Z3225 u125 125) u128 128),(R Z590 u16 16)⟩,⟨Z970,(R u34 Z2119 34),Z3620,Z970⟩,⟨Z1182,(R u48 Z2333 48),(R (R Z3928 u39 39) u103 103),Z1182⟩⟩,⟨⟨(R u15 Z314 15),(R u124 Z1440 124),Z2947,(R u15 Z314 15)⟩,⟨(R u15 Z632 15),(R u98 Z1736 98),Z3339,(R u15 Z632 15)⟩,⟨Z1043,Z2174,Z3735,Z1043⟩,⟨(R Z1256 u17 17),(R Z2381 u112 112),(R (R Z4022 u39 39) u103 103),(R Z1256 u17 17)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z1495 u95 95) u125 125),(R u124 Z3007 124),(R u65 Z446 65)⟩,⟨Z701,Z1887,Z3493,Z701⟩,⟨(R u18 Z1077 18),(R u48 Z2230 48),Z3792,(R u18 Z1077 18)⟩,⟨(R u18 Z1290 18),Z2647,(R (R Z4067 u39 39) u103 103),(R u18 Z1290 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u82 Z1316 82),Z2710,Z4078⟩,⟨Z486,Z1500,(R (R u124 (R Z3119 u123 123) 124) u128 128),Z486⟩,⟨Z718,Z1905,Z3524,Z718⟩,⟨(R u18 Z1094 18),(R u124 Z2257 124),Z3829,(R u18 Z1094 18)⟩⟩,⟨⟨(R u65 Z126 65),Z1370,(R Z2750 u125 125),(R u65 Z126 65)⟩,⟨Z541,Z1532,Z3186,Z541⟩,⟨(R u82 Z910 82),Z2080,Z3589,(R u82 Z910 82)⟩,⟨(R (R Z1153 u31 31) u55 55),Z2315,Z3880,(R (R Z1153 u31 31) u55 55)⟩⟩,⟨⟨(R u65 Z231 65),Z1426,(R (R u56 (R (R Z2880 u40 40) u55 55) 56) u64 64),(R u65 Z231 65)⟩,⟨Z604,(R (R Z1628 u31 31) u64 64),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),Z604⟩,⟨(R u82 Z998 82),(R u34 Z2134 34),Z3665,(R u82 Z998 82)⟩,⟨(R u56 Z1200 56),Z2354,Z3944,(R u56 Z1200 56)⟩⟩,⟨⟨(R (R (R u8 Z377 8) u16 16) u40 40),Z1457,(R (R Z2961 u123 123) u125 125),(R (R (R u8 Z377 8) u16 16) u40 40)⟩,⟨Z651,Z1781,Z3439,Z651⟩,⟨Z1053,Z2197,Z3756,Z1053⟩,⟨Z1267,(R (R u48 (R (R (R Z2459 u16 16) u40 40) u47 47) 48) u64 64),Z4040,Z1267⟩⟩⟩,⟨⟨⟨Z88,(R u82 Z1325 82),(R Z2726 u55 55),(R (R Z4111 u39 39) u103 103)⟩,⟨(R Z510 u66 66),Z1504,(R u63 Z3125 63),(R Z510 u66 66)⟩,⟨(R u15 Z735 15),(R u34 Z1923 34),Z3540,(R u15 Z735 15)⟩,⟨(R u82 Z1109 82),(R u124 Z2269 124),Z3835,(R u82 Z1109 82)⟩⟩,⟨⟨(R u65 Z130 65),(R (R Z1392 u95 95) u123 123),(R u56 Z2755 56),(R u65 Z130 65)⟩,⟨Z548,Z1536,(R Z3200 u64 64),Z548⟩,⟨(R u51 Z937 51),Z2102,Z3602,(R u51 Z937 51)⟩,⟨Z1162,(R Z2325 u125 125),Z3884,Z1162⟩⟩,⟨⟨(R u65 Z238 65),(R u124 Z1430 124),Z2912,(R u65 Z238 65)⟩,⟨Z617,Z1646,Z3323,Z617⟩,⟨(R u82 Z1009 82),(R u98 Z2154 98),Z3703,(R u82 Z1009 82)⟩,⟨(R (R Z1231 u72 72) u120 120),Z2365,Z3950,(R (R Z1231 u72 72) u120 120)⟩⟩,⟨⟨(R u1 Z417 1),(R Z1469 u31 31),(R (R Z2991 u50 50) u60 60),(R u1 Z417 1)⟩,⟨Z663,(R u98 Z1828 98),Z3462,Z663⟩,⟨Z1063,(R Z2219 u123 123),Z3762,Z1063⟩,⟨Z1274,(R (R (R (R Z2537 u81 81) u97 97) u114 114) u115 115),Z4050,Z1274⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1341,Z2732,Z4130⟩,⟨(R u15 Z518 15),Z1514,(R u63 Z3135 63),(R u15 Z518 15)⟩,⟨(R (R (R u15 Z750 15) u31 31) u47 47),(R u98 Z1948 98),Z3561,(R (R (R u15 Z750 15) u31 31) u47 47)⟩,⟨(R u82 Z1120 82),(R Z2299 u47 47),Z3849,(R u82 Z1120 82)⟩⟩,⟨⟨(R u1 Z205 1),Z1399,(R u56 Z2768 56),(R u1 Z205 1)⟩,⟨(R Z560 u79 79),Z1541,Z3222,(R Z560 u79 79)⟩,⟨Z960,(R Z2112 u97 97),Z3617,Z960⟩,⟨(R Z1179 u95 95),Z2329,Z3923,(R Z1179 u95 95)⟩⟩,⟨⟨Z300,Z1437,(R Z2935 u59 59),Z300⟩,⟨(R u15 Z622 15),(R (R Z1657 u95 95) u128 128),Z3333,(R u15 Z622 15)⟩,⟨Z1023,(R u98 Z2161 98),Z3722,Z1023⟩,⟨Z1239,(R Z2377 u112 112),Z3960,Z1239⟩⟩,⟨⟨(R u1 Z424 1),Z1479,Z2998,(R u1 Z424 1)⟩,⟨Z679,Z1852,Z3467,Z679⟩,⟨(R Z1072 u81 81),Z2223,Z3787,(R Z1072 u81 81)⟩,⟨(R Z1285 u81 81),(R (R (R u51 Z2616 51) u55 55) u59 59),Z4060,(R Z1285 u81 81)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z1364 u31 31) u59 59),Z2739,Z4166⟩,⟨(R u15 Z525 15),Z1527,(R u63 Z3139 63),(R u15 Z525 15)⟩,⟨(R (R (R Z828 u72 72) u79 79) u112 112),(R (R (R (R Z2062 u72 72) u103 103) u112 112) u120 120),Z3579,(R (R (R Z828 u72 72) u79 79) u112 112)⟩,⟨Z1135,Z2307,Z3868,Z1135⟩⟩,⟨⟨(R u1 Z212 1),Z1421,(R (R Z2802 u114 114) u120 120),(R u1 Z212 1)⟩,⟨Z594,Z1547,(R (R Z3226 u125 125) u128 128),Z594⟩,⟨(R u18 Z972 18),(R u34 Z2122 34),Z3632,(R u18 Z972 18)⟩,⟨(R u8 Z1190 8),Z2339,Z3929,(R u8 Z1190 8)⟩⟩,⟨⟨(R u15 Z317 15),Z1441,Z2948,(R u15 Z317 15)⟩,⟨(R u15 Z633 15),(R u98 Z1739 98),Z3341,(R u15 Z633 15)⟩,⟨(R Z1044 u17 17),Z2179,Z3737,(R Z1044 u17 17)⟩,⟨(R Z1260 u17 17),(R u127 Z2420 127),Z4034,(R Z1260 u17 17)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z1496 u95 95) u125 125),(R Z3016 u114 114),(R u65 Z447 65)⟩,⟨Z703,Z1888,Z3495,Z703⟩,⟨(R u18 Z1081 18),(R u48 Z2236 48),Z3803,(R u18 Z1081 18)⟩,⟨(R u18 Z1299 18),(R u56 (R u51 Z2653 51) 56),Z4068,(R u18 Z1299 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u82 Z1319 82),(R Z2721 u55 55),(R (R Z4103 u39 39) u103 103)⟩,⟨Z497,Z1501,(R (R u124 (R Z3120 u123 123) 124) u128 128),Z497⟩,⟨Z721,(R u34 Z1910 34),Z3536,Z721⟩,⟨(R u82 Z1103 82),Z2258,Z3830,(R u82 Z1103 82)⟩⟩,⟨⟨(R u65 Z127 65),Z1381,(R Z2751 u125 125),(R u65 Z127 65)⟩,⟨Z542,Z1533,Z3187,Z542⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R Z2086 u33 33),Z3591,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R (R Z1154 u31 31) u55 55),Z2317,Z3881,(R (R Z1154 u31 31) u55 55)⟩⟩,⟨⟨(R u65 Z232 65),(R u124 Z1427 124),(R (R u56 (R Z2881 u55 55) 56) u64 64),(R u65 Z232 65)⟩,⟨Z614,(R (R (R Z1629 u16 16) u31 31) u64 64),Z3317,Z614⟩,⟨(R u82 Z1000 82),(R u98 Z2145 98),Z3666,(R u82 Z1000 82)⟩,⟨(R u56 (R u8 Z1202 8) 56),Z2361,Z3945,(R u56 (R u8 Z1202 8) 56)⟩⟩,⟨⟨(R (R (R u8 Z378 8) u16 16) u40 40),Z1464,(R (R Z2964 u123 123) u125 125),(R (R (R u8 Z378 8) u16 16) u40 40)⟩,⟨Z652,(R (R (R Z1795 u97 97) u103 103) u115 115),Z3445,Z652⟩,⟨Z1057,Z2200,Z3758,Z1057⟩,⟨Z1268,(R (R u48 (R (R (R Z2460 u16 16) u40 40) u47 47) 48) u64 64),Z4045,Z1268⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u82 Z1329 82),Z2727,(R (R Z4113 u39 39) u103 103)⟩,⟨Z512,Z1510,(R u63 Z3126 63),Z512⟩,⟨(R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47),(R u98 Z1936 98),Z3542,(R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47)⟩,⟨(R u82 Z1113 82),(R Z2271 u112 112),Z3837,(R u82 Z1113 82)⟩⟩,⟨⟨Z175,(R (R Z1393 u95 95) u123 123),(R u56 Z2756 56),Z175⟩,⟨Z554,Z1538,(R Z3201 u64 64),Z554⟩,⟨Z948,Z2103,Z3613,Z948⟩,⟨Z1168,(R Z2326 u125 125),Z3885,Z1168⟩⟩,⟨⟨(R u65 Z239 65),Z1432,Z2931,(R u65 Z239 65)⟩,⟨Z618,(R (R Z1654 u95 95) u128 128),Z3325,Z618⟩,⟨(R u82 Z1011 82),(R u98 Z2157 98),Z3706,(R u82 Z1011 82)⟩,⟨(R (R Z1232 u72 72) u120 120),Z2374,Z3951,(R (R Z1232 u72 72) u120 120)⟩⟩,⟨⟨(R u1 Z420 1),(R Z1470 u31 31),(R u124 Z2992 124),(R u1 Z420 1)⟩,⟨Z664,(R u98 Z1829 98),Z3463,Z664⟩,⟨Z1064,(R Z2220 u123 123),Z3763,Z1064⟩,⟨Z1277,(R (R (R (R Z2538 u81 81) u97 97) u114 114) u115 115),(R (R Z4053 u39 39) u103 103),Z1277⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1344,Z2733,Z4132⟩,⟨(R u15 Z519 15),Z1515,(R u63 Z3136 63),(R u15 Z519 15)⟩,⟨Z815,(R u98 Z1950 98),Z3572,Z815⟩,⟨(R u82 Z1121 82),Z2303,Z3854,(R u82 Z1121 82)⟩⟩,⟨⟨(R u1 Z206 1),Z1400,Z2787,(R u1 Z206 1)⟩,⟨Z565,Z1542,Z3223,Z565⟩,⟨(R (R Z966 u81 81) u115 115),(R Z2114 u97 97),Z3618,(R (R Z966 u81 81) u115 115)⟩,⟨(R Z1180 u95 95),(R u48 Z2331 48),Z3924,(R Z1180 u95 95)⟩⟩,⟨⟨(R u15 (R u8 Z305 8) 15),(R u124 Z1438 124),(R Z2938 u59 59),(R u15 (R u8 Z305 8) 15)⟩,⟨(R u15 Z630 15),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3335,(R u15 Z630 15)⟩,⟨Z1032,(R u98 Z2163 98),Z3724,Z1032⟩,⟨Z1248,(R Z2378 u112 112),Z4017,Z1248⟩⟩,⟨⟨(R u65 Z440 65),Z1481,(R u124 Z3003 124),(R u65 Z440 65)⟩,⟨Z698,(R (R Z1874 u33 33) u39 39),Z3488,Z698⟩,⟨(R Z1074 u81 81),(R u48 Z2224 48),Z3789,(R Z1074 u81 81)⟩,⟨(R Z1286 u81 81),(R (R (R u51 Z2619 51) u55 55) u59 59),Z4062,(R Z1286 u81 81)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z1366 u31 31) u59 59),Z2742,(R u65 Z117 65)⟩,⟨(R u15 Z529 15),Z1528,(R u63 Z3140 63),(R u15 Z529 15)⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z2064,Z3581,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨Z1141,Z2309,Z3873,Z1141⟩⟩,⟨⟨(R u65 Z221 65),Z1423,(R (R Z2805 u114 114) u120 120),(R u65 Z221 65)⟩,⟨Z597,Z1551,(R (R Z3227 u125 125) u128 128),Z597⟩,⟨(R u18 Z982 18),(R u34 Z2125 34),Z3635,(R u18 Z982 18)⟩,⟨(R u56 Z1191 56),(R u48 Z2341 48),Z3930,(R u56 Z1191 56)⟩⟩,⟨⟨(R (R (R Z348 u72 72) u79 79) u103 103),Z1447,Z2958,(R (R (R Z348 u72 72) u79 79) u103 103)⟩,⟨(R u15 Z634 15),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3395,(R u15 Z634 15)⟩,⟨(R Z1048 u17 17),(R (R Z2193 u47 47) u59 59),Z3739,(R Z1048 u17 17)⟩,⟨Z1262,(R (R (R Z2430 u79 79) u103 103) u112 112),Z4035,Z1262⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z1497 u95 95) u125 125),(R u124 Z3113 124),(R u65 Z449 65)⟩,⟨Z707,Z1898,Z3496,Z707⟩,⟨(R u18 Z1083 18),(R u48 Z2241 48),Z3806,(R u18 Z1083 18)⟩,⟨(R u18 Z1303 18),(R u124 Z2693 124),Z4069,(R u18 Z1303 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u82 Z1322 82),(R Z2722 u55 55),(R (R Z4104 u39 39) u103 103)⟩,⟨Z498,Z1502,(R (R u124 (R Z3122 u123 123) 124) u128 128),Z498⟩,⟨Z722,(R u34 Z1911 34),Z3538,Z722⟩,⟨(R u82 Z1107 82),(R u124 Z2259 124),Z3831,(R u82 Z1107 82)⟩⟩,⟨⟨(R u65 Z128 65),(R (R Z1389 u95 95) u123 123),(R Z2752 u125 125),(R u65 Z128 65)⟩,⟨Z546,Z1534,(R Z3198 u64 64),Z546⟩,⟨Z917,(R Z2089 u33 33),Z3595,Z917⟩,⟨(R (R Z1155 u31 31) u55 55),Z2320,Z3882,(R (R Z1155 u31 31) u55 55)⟩⟩,⟨⟨(R u65 Z233 65),Z1428,(R (R u56 (R (R Z2883 u40 40) u55 55) 56) u64 64),(R u65 Z233 65)⟩,⟨Z615,(R (R (R Z1630 u16 16) u31 31) u64 64),Z3318,Z615⟩,⟨(R u82 Z1007 82),(R u98 Z2148 98),Z3670,(R u82 Z1007 82)⟩,⟨Z1210,Z2363,Z3946,Z1210⟩⟩,⟨⟨Z406,Z1466,Z2965,Z406⟩,⟨Z653,(R u34 Z1814 34),Z3446,Z653⟩,⟨Z1058,Z2203,Z3759,Z1058⟩,⟨Z1271,Z2488,Z4047,Z1271⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u82 Z1331 82),Z2729,Z4123⟩,⟨(R u15 Z513 15),Z1512,(R u63 Z3127 63),(R u15 Z513 15)⟩,⟨(R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47),(R u98 Z1937 98),Z3543,(R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47)⟩,⟨(R u82 Z1114 82),Z2276,Z3842,(R u82 Z1114 82)⟩⟩,⟨⟨Z176,Z1394,(R u56 Z2757 56),Z176⟩,⟨Z558,Z1539,Z3220,Z558⟩,⟨Z949,Z2106,Z3614,Z949⟩,⟨(R Z1176 u95 95),(R Z2327 u125 125),Z3886,(R Z1176 u95 95)⟩⟩,⟨⟨Z244,(R u124 Z1433 124),Z2932,Z244⟩,⟨(R u15 Z620 15),(R (R Z1655 u95 95) u128 128),Z3327,(R u15 Z620 15)⟩,⟨(R u82 Z1012 82),(R u98 Z2158 98),Z3716,(R u82 Z1012 82)⟩,⟨(R (R Z1233 u72 72) u120 120),Z2375,Z3956,(R (R Z1233 u72 72) u120 120)⟩⟩,⟨⟨(R u1 Z421 1),(R Z1473 u31 31),(R u124 Z2994 124),(R u1 Z421 1)⟩,⟨(R Z666 u79 79),(R u98 Z1839 98),Z3464,(R Z666 u79 79)⟩,⟨Z1065,(R Z2221 u123 123),Z3764,Z1065⟩,⟨Z1280,(R u51 Z2597 51),Z4054,Z1280⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1349,Z2736,Z4159⟩,⟨Z522,Z1516,(R u63 Z3137 63),Z522⟩,⟨(R (R (R Z825 u72 72) u79 79) u112 112),Z1955,Z3575,(R (R (R Z825 u72 72) u79 79) u112 112)⟩,⟨Z1129,Z2304,Z3861,Z1129⟩⟩,⟨⟨(R u1 Z207 1),(R Z1418 u60 60),Z2788,(R u1 Z207 1)⟩,⟨(R Z588 u16 16),Z1545,(R (R Z3224 u125 125) u128 128),(R Z588 u16 16)⟩,⟨(R (R Z967 u81 81) u115 115),(R Z2115 u97 97),Z3619,(R (R Z967 u81 81) u115 115)⟩,⟨(R Z1181 u95 95),(R u48 Z2332 48),Z3925,(R Z1181 u95 95)⟩⟩,⟨⟨(R u15 (R u8 Z308 8) 15),(R u124 Z1439 124),Z2946,(R u15 (R u8 Z308 8) 15)⟩,⟨(R u15 Z631 15),(R u98 Z1735 98),Z3337,(R u15 Z631 15)⟩,⟨Z1038,Z2170,Z3733,Z1038⟩,⟨Z1251,(R Z2379 u112 112),Z4019,Z1251⟩⟩,⟨⟨(R u65 Z443 65),Z1490,(R u124 Z3004 124),(R u65 Z443 65)⟩,⟨Z700,Z1886,Z3489,Z700⟩,⟨Z1076,(R u48 Z2228 48),Z3791,Z1076⟩,⟨Z1288,(R (R (R u51 Z2620 51) u55 55) u59 59),Z4064,Z1288⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z1367 u31 31) u59 59),(R Z2747 u125 125),(R u65 Z118 65)⟩,⟨(R u15 Z530 15),Z1529,Z3177,(R u15 Z530 15)⟩,⟨(R u82 Z906 82),Z2067,Z3582,(R u82 Z906 82)⟩,⟨(R Z1150 u31 31),Z2311,Z3874,(R Z1150 u31 31)⟩⟩,⟨⟨(R u65 Z226 65),(R u124 Z1424 124),(R u127 Z2847 127),(R u65 Z226 65)⟩,⟨Z598,Z1552,(R (R u63 (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) 63) u64 64),Z598⟩,⟨(R u18 Z984 18),(R u34 Z2128 34),Z3639,(R u18 Z984 18)⟩,⟨(R u56 (R u8 Z1192 8) 56),(R u48 Z2343 48),Z3935,(R u56 (R u8 Z1192 8) 56)⟩⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u103 103),Z1455,(R (R Z2959 u123 123) u125 125),(R (R (R Z350 u72 72) u79 79) u103 103)⟩,⟨Z643,(R u51 Z1754 51),Z3397,Z643⟩,⟨Z1051,(R (R Z2195 u47 47) u59 59),Z3745,Z1051⟩,⟨Z1264,(R u48 (R (R (R Z2457 u16 16) u40 40) u47 47) 48),(R (R Z4038 u39 39) u103 103),Z1264⟩⟩,⟨⟨(R u65 Z450 65),(R Z1498 u125 125),(R u124 Z3117 124),(R u65 Z450 65)⟩,⟨Z713,(R (R Z1900 u97 97) u103 103),Z3517,Z713⟩,⟨(R u18 Z1087 18),(R u124 Z2252 124),Z3823,(R u18 Z1087 18)⟩,⟨(R u18 Z1305 18),(R (R (R Z2696 u114 114) u115 115) u120 120),Z4074,(R u18 Z1305 18)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
