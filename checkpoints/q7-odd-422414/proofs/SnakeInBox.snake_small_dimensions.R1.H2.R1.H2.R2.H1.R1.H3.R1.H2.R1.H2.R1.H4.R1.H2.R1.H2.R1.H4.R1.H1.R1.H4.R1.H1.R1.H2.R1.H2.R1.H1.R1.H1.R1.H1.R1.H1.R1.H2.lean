import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s1872411 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 91880723694654925561987088) (lf 16443449557) (lf 3227973)) (node (lf 7674638256168252850316) (lf 66524279021593) (lf 14832853197) (lf 10939924496)) (node (lf 121506572230797) (lf 106115489988768) (lf 130307900137643) (lf 105564793733166)) (node (lf 127005338427527) (lf 14027432139) (lf 66528306159701) (lf 16241279072))) (node (node (lf 11208417415) (lf 8855234388183685070992) (lf 122609976631495) (lf 3539287)) (node (lf 954862087250813074) (lf 7084382990303170461848) (lf 133606435250403) (lf 102264782405656)) (node (lf 53328528793629) (lf 56630687883271) (lf 130307900154029) (lf 117659958689846)) (node (lf 12416524425) (lf 114912858267791) (lf 1693419987324829752) (lf 12416524425))) (node (node (lf 10403045515) (lf 7852171315) (lf 119311441764505) (lf 3424615)) (node (lf 963870386017198226) (lf 106115557187757) (lf 127008828350631) (lf 1335326)) (node (lf 106113677893785) (lf 14027399367) (lf 1974385) (lf 126456320278586)) (node (lf 7315234829) (lf 132505178595533) (lf 16376365244) (lf 7315234829))) (node (node (lf 43433863667727) (lf 101717107957911) (lf 121510733439131) (lf 3424627)) (node (lf 7969822190145161560200) (lf 532511) (lf 136905372803273) (lf 16643981342)) (node (lf 1482915) (lf 99739700883462732043010058) (lf 64329148555347) (lf 136352327729216)) (node (lf 97318524477583) (lf 133605092925651) (lf 3440927) (lf 97318524477583)))) (node (node (node (lf 1204363) (lf 106114751783081) (lf 16443416725) (lf 3162443)) (node (lf 1812127763) (lf 136901614297269) (lf 995415378645057692) (lf 105562780467216)) (node (lf 6936696433977169445004) (lf 11953940565911115726914) (lf 1071986469458690218) (lf 119858445107246)) (node (lf 8486322021408760414342) (lf 14832771277) (lf 16443662549) (lf 16644874360))) (node (node (lf 13745036271623) (lf 102816619602099) (lf 8191327264458147414166) (lf 3473755)) (node (lf 47830836387863) (lf 9150449853405299277976) (lf 1876195) (lf 10201333784)) (node (lf 35736342749201) (lf 118210990497927) (lf 8855504637150434525356) (lf 15369420854)) (node (lf 90067113590792198824411146) (lf 8191291231262545068174) (lf 136904835801273) (lf 90067113590792198824411146))) (node (node (lf 13624369291) (lf 12148170901) (lf 136903762026649) (lf 3391851)) (node (lf 84628054252200188107210772) (lf 12685107381) (lf 1071984270166769830) (lf 12885426206)) (node (lf 105563922071704) (lf 14564335817) (lf 1657386792259289136) (lf 136351925076026)) (node (lf 15906218155) (lf 132505178546321) (lf 1949918) (lf 15906218155))) (node (node (lf 113811198697611) (lf 101167352135846) (lf 122610245001371) (lf 3375481)) (node (lf 50029859659787) (lf 450607) (lf 8855486620552901755048) (lf 12215148598)) (node (lf 1876141) (lf 129207314800843) (lf 1666395090623021106) (lf 131955220676686)) (node (lf 131403384971431) (lf 133605092909203) (lf 3195173) (lf 131403384971431)))) (node (node (node (lf 1105927) (lf 132504104607919) (lf 1540279456911474710) (lf 3457359)) (node (lf 12013707411) (lf 101717107875993) (lf 122610177982670) (lf 126453501706256)) (node (lf 8117414157133615890572) (lf 1745101) (lf 1071985919098699946) (lf 126455514972206)) (node (lf 7046897705) (lf 15906480269) (lf 136905641074869) (lf 131957099724906))) (node (node (lf 900812294652502150) (lf 102816619585683) (lf 999917328870719638) (lf 3375457)) (node (lf 100615582834835) (lf 102816351084699) (lf 1892455) (lf 136349643374616)) (node (lf 53328528777241) (lf 127007486173319) (lf 16175194287) (lf 133053121708086)) (node (lf 129205167038635) (lf 8781650092016033906830) (lf 1121530463204868280) (lf 129205167038635))) (node (node (lf 95118293082253) (lf 12685058197) (lf 1794139) (lf 3375473)) (node (lf 88520954929289) (lf 106115557138589) (lf 62129454243913) (lf 14630469662)) (node (lf 417827) (lf 15638012041) (lf 132507057660081) (lf 119859653066816)) (node (lf 12684992653) (lf 1080978823225868432) (lf 3482023) (lf 12684992653))) (node (node (lf 927837190414786698) (lf 1515577) (lf 990912328639266970) (lf 3539321)) (node (lf 120409073885339) (lf 4362543153) (lf 1630362445917470794) (lf 13825761358)) (node (lf 88858040197222780681601030) (lf 981897982156300426) (lf 133605898215603) (lf 131955757547606)) (node (lf 1071953480082866342) (lf 1089990970819895442) (lf 3162411) (lf 1071953480082866342)))) (node (node (node (lf 13355786375) (lf 132503030833297) (lf 119311441748119) (lf 3408215)) (node (lf 12013756563) (lf 136902151184565) (lf 1585320401054597152) (lf 10200793112)) (node (lf 10551681742394114621454) (lf 1630279) (lf 16175177963) (lf 136351119769646)) (node (lf 15637749927) (lf 1504246261309063238) (lf 66528306077785) (lf 15637749927))) (node (node (lf 5033517067) (lf 6863008549520194945170) (lf 66526426882073) (lf 3514795)) (node (lf 118209782145171) (lf 103366643761306) (lf 1612345848116068390) (lf 102265050841116)) (node (lf 35736342700049) (lf 1035945575462789254) (lf 16040911055) (lf 117660227125306)) (node (lf 129205167022219) (lf 53331750412305) (lf 16443482301) (lf 129205167022219))) (node (node (lf 1171471) (lf 1499191) (lf 1558295504352788506) (lf 3506545)) (node (lf 119309428072601) (lf 12953559197) (lf 136905372803303) (lf 15435874334)) (node (lf 1859747) (lf 58829979623499) (lf 1085498367919390896) (lf 126456722931776)) (node (lf 1433647) (lf 63228026200147) (lf 3457297) (lf 1433647))) (node (node (lf 82209907429036952849072136) (lf 66524816023605) (lf 53332555816989) (lf 3383707)) (node (lf 1286173) (lf 106115557105825) (lf 131407546245323) (lf 16107462768)) (node (lf 100616656707719) (lf 7315497035) (lf 1099011914909499570) (lf 136354072559706)) (node (lf 1450033) (lf 14832804051) (lf 3522881) (lf 1450033))))) (node (node (node (node (lf 1138823) (lf 106114751783085) (lf 14564368533) (lf 3293509)) (node (lf 7674638256168252850312) (lf 94298575369917379513745432) (lf 14832853149) (lf 95667175669776)) (node (lf 121506840682645) (lf 106115221553312) (lf 131407411962027) (lf 11677491246)) (node (lf 127005875298439) (lf 14832738507) (lf 66528306159669) (lf 16643981408))) (node (node (lf 13355901063) (lf 8855301943827363070096) (lf 122609976631447) (lf 3359067)) (node (lf 954862087519248530) (lf 9150449853405433594008) (lf 1053968771944571042) (lf 105563317338136)) (node (lf 18144022437905) (lf 118211393167559) (lf 16175177933) (lf 119858981978166)) (node (lf 15637881001) (lf 122609573945487) (lf 136905641238745) (lf 15637881001))) (node (node (lf 11476787339) (lf 7852204085) (lf 136903762043081) (lf 3457383)) (node (lf 963870386017198214) (lf 106115557187741) (lf 1071984270166999238) (lf 11677319198)) (node (lf 106113677893777) (lf 14564270279) (lf 1657386792527921232) (lf 128655343566906)) (node (lf 11879686315) (lf 132505178595529) (lf 15839494332) (lf 11879686315))) (node (node (lf 96216999387275) (lf 101717107859607) (lf 121510733373595) (lf 3473779)) (node (lf 1269787) (lf 483383) (lf 136905372803241) (lf 11677319203)) (node (lf 1417385) (lf 129206509478091) (lf 1666395641519816786) (lf 13825212494)) (node (lf 131403519221927) (lf 133605361361107) (lf 3473695) (lf 131403519221927)))) (node (node (node (lf 1335435) (lf 97318524493969) (lf 1761367) (lf 3359055)) (node (lf 5570256915) (lf 106115288719529) (lf 14967070935) (lf 113259361976336)) (node (lf 8117414157133615939732) (lf 1679561) (lf 8781713157805590528170) (lf 11677728814)) (node (lf 1384489) (lf 15906513101) (lf 16443662517) (lf 128658296356966))) (node (node (lf 40133852274697) (lf 100617462112403) (lf 999917878962176150) (lf 3490139)) (node (lf 47830433718279) (lf 1531963) (lf 1908965) (lf 15369175064)) (node (lf 53328528793617) (lf 127007083520135) (lf 16175194347) (lf 126456051843126)) (node (lf 102816082665643) (lf 8781587041621250719886) (lf 136905574121688) (lf 102816082665643))) (node (node (lf 13624500363) (lf 16443154611) (lf 136903761928345) (lf 3441003)) (node (lf 84628054252200188107210760) (lf 103916399599773) (lf 1071983720075411622) (lf 548894)) (node (lf 105563922038928) (lf 15638077641) (lf 132507192107217) (lf 12885450816)) (node (lf 12685025453) (lf 941365585509941392) (lf 3162371) (lf 12685025453))) (node (node (lf 113811198697607) (lf 101167352135830) (lf 999920078253867210) (lf 3424633)) (node (lf 102814874558611) (lf 450591) (lf 9150634525732254580904) (lf 12483584058)) (node (lf 1876149) (lf 120410416439435) (lf 134706483716307) (lf 136353267253326)) (node (lf 131403384971407) (lf 133605361344659) (lf 3309861) (lf 131403384971407)))) (node (node (node (lf 4765048839) (lf 132503030849681) (lf 1540279456911376406) (lf 3490127)) (node (lf 10403111059) (lf 136901614297257) (lf 1585320401323098192) (lf 131951059927056)) (node (lf 2080595991) (lf 1876173) (lf 1941613) (lf 128654538260526)) (node (lf 11879653543) (lf 8707854109071898132620) (lf 16443416757) (lf 136355146301546))) (node (node (lf 900812294652559497) (lf 133603213631667) (lf 1777753) (lf 3440993)) (node (lf 100615582834823) (lf 846779546229620890) (lf 57731273482311) (lf 10469228572)) (node (lf 35736342732817) (lf 127008023044231) (lf 16040943847) (lf 136351656640566)) (node (lf 102816082649227) (lf 1712209) (lf 136904768684216) (lf 102816082649227))) (node (node (lf 918828891648401546) (lf 16443220149) (lf 1558296054712647754) (lf 3441009)) (node (lf 101715631349911) (lf 12953559221) (lf 66527500755017) (lf 786462)) (node (lf 1368227) (lf 1663051) (lf 132506789224625) (lf 12885688384)) (node (lf 15906349229) (lf 1728595) (lf 3547567) (lf 15906349229))) (node (node (lf 927837190414786694) (lf 35737953558553) (lf 999919527894007962) (lf 3187075)) (node (lf 120409073868947) (lf 11806208974138999439392) (lf 1630362445917470762) (lf 14362632278)) (node (lf 100617059377319) (lf 1053955576194228362) (lf 134156727894226) (lf 136353804124246)) (node (lf 1071953480082866318) (lf 7852433491) (lf 3211569) (lf 1071953480082866318)))) (node (node (node (lf 10134610055) (lf 106114751733905) (lf 122610110881991) (lf 3424599)) (node (lf 14161240211) (lf 106115288604825) (lf 12986944727638820388896) (lf 10939990040)) (node (lf 1318945) (lf 56630151028807) (lf 132507057873069) (lf 102266795671606)) (node (lf 12416589993) (lf 1504246261309063182) (lf 1693419988130267224) (lf 12416589993))) (node (node (lf 9597722763) (lf 8929043885775664726162) (lf 66526963769369) (lf 3539297)) (node (lf 118209782145159) (lf 102816283967642) (lf 1612345298024710182) (lf 105563585773596)) (node (lf 53328528744465) (lf 7047028807) (lf 16040911023) (lf 119859250413626)) (node (lf 8633859947400709554314) (lf 62127843434513) (lf 15906611389) (lf 8633859947400709554314))) (node (node (lf 25840603766799) (lf 3825655859) (lf 122610379350227) (lf 3539313)) (node (lf 119309428007049) (lf 532539) (lf 132506789404841) (lf 15704342558)) (node (lf 10773348927599370633250) (lf 58829979639883) (lf 1085498367650955440) (lf 128655746220096)) (node (lf 97318524510375) (lf 63228026216531) (lf 3490065) (lf 97318524510375))) (node (node (lf 114909770817679) (lf 66524279119897) (lf 53332555767837) (lf 83572547584016)) (node (lf 51131384569877) (lf 106115288670369) (lf 131407546245291) (lf 16644333688)) (node (lf 127005875314855) (lf 5167996941) (lf 1099011914909499570) (lf 15435874400)) (node (lf 62125695688721) (lf 16443416787) (lf 3547567) (lf 62125695688721))))) (node (node (node (node (lf 1204359) (lf 97318524526737) (lf 16443482325) (lf 3342661)) (node (lf 7674638256168252833928) (lf 106115288719541) (lf 14832803997) (lf 100065222246416)) (node (lf 121508719763613) (lf 614467) (lf 131407411765419) (lf 113261375242286)) (node (lf 6715398561535624495238) (lf 15906480331) (lf 16712114419) (lf 16108003440))) (node (node (lf 13356032135) (lf 1466419) (lf 122609976533143) (lf 3391835)) (node (lf 1237015) (lf 9150418326558640242840) (lf 1089997568963535010) (lf 113259898847256)) (node (lf 35736342749209) (lf 113812943986823) (lf 16175177901) (lf 12214599734)) (node (lf 8560118009301034123400) (lf 122609439662223) (lf 136905641238713) (lf 8560118009301034123400))) (node (node (lf 13624270987) (lf 12416622771) (lf 119311441666201) (lf 3506535)) (node (lf 963870385950048390) (lf 12953559227) (lf 1071984270166999206) (lf 12214255646)) (node (lf 106113677861009) (lf 15638012103) (lf 1657386792527921200) (lf 131953878499386)) (node (lf 12684992683) (lf 132505178595473) (lf 134156258083004) (lf 12684992683))) (node (node (lf 96216999387271) (lf 100617327796375) (lf 122610245066955) (lf 3506547)) (node (lf 50029859676187) (lf 483375) (lf 136904835670185) (lf 11678277678)) (node (lf 1482921) (lf 113813212455051) (lf 1666395641519816754) (lf 15369617486)) (node (lf 131403519221903) (lf 120410819158163) (lf 3522847) (lf 131403519221903)))) (node (node (node (lf 1335443) (lf 132503030849705) (lf 48934106587207) (lf 3408207)) (node (lf 10134659219) (lf 106115288719513) (lf 14967070927) (lf 9664462864)) (node (lf 8117414157133615939724) (lf 1745097) (lf 1071986469458493610) (lf 11677769774)) (node (lf 3288670247) (lf 15906611405) (lf 16712114389) (lf 131956831289446))) (node (node (lf 110512261243017) (lf 133602945179827) (lf 972895731106496662) (lf 3244381)) (node (lf 47832447000599) (lf 103916399648939) (lf 1941733) (lf 126454038577176)) (node (lf 53330676293663) (lf 127008023109831) (lf 16175194343) (lf 128655075131446)) (node (lf 129204361732267) (lf 8781650092566125297806) (lf 136905574121656) (lf 129204361732267))) (node (node (lf 7453250302387237781643) (lf 12685090997) (lf 977398781112287384) (lf 3457387)) (node (lf 88520954929301) (lf 12685107373) (lf 1908841) (lf 13825064990)) (node (lf 319523) (lf 15638143177) (lf 132507057856721) (lf 113262583201856)) (node (lf 11879686285) (lf 1080978823360118928) (lf 3293443) (lf 11879686285))) (node (node (lf 783705509597364358) (lf 101167352037526) (lf 999920078253867162) (lf 3449251)) (node (lf 102814874558603) (lf 385055) (lf 9150666052578913616040) (lf 12885426211)) (node (lf 1026919682631073954) (lf 129206509461643) (lf 134706483716275) (lf 14362083414)) (node (lf 131403384938639) (lf 981902380739747986) (lf 3326245) (lf 131403384938639)))) (node (node (node (lf 10134560903) (lf 106114751766673) (lf 1540278906820018198) (lf 3539279)) (node (lf 12013723795) (lf 136901614297241) (lf 1585320401323098144) (lf 136349106503696)) (node (lf 2080595983) (lf 1876181) (lf 62129722712141) (lf 131953073193006)) (node (lf 12416524455) (lf 1695823) (lf 9150688575524852891828) (lf 133057014022256))) (node (node (lf 1138699) (lf 133602945163411) (lf 66526963769431) (lf 3473761)) (node (lf 118207768879239) (lf 103366643826858) (lf 1612345848116297798) (lf 95667980976156)) (node (lf 53328528777233) (lf 963883583378350214) (lf 16040943823) (lf 105565599039546)) (node (lf 129205167055019) (lf 44535523123217) (lf 16443613405) (lf 129205167055019))) (node (node (lf 918828892453707914) (lf 16443154581) (lf 1558296054712647706) (lf 3457393)) (node (lf 119307817394327) (lf 106115557073053) (lf 66528037642313) (lf 827422)) (node (lf 1400995) (lf 50033081294923) (lf 1085498367919587536) (lf 12885729344)) (node (lf 15906218125) (lf 50033618231379) (lf 3383707) (lf 15906218125))) (node (node (lf 1187857) (lf 66524816023607) (lf 1810525) (lf 3219847)) (node (lf 120409073868939) (lf 106115557171377) (lf 1630362445917274154) (lf 1335392)) (node (lf 96218610196615) (lf 1053962173263995018) (lf 134156727894194) (lf 14630518874)) (node (lf 1071953480082833550) (lf 5704933397) (lf 3309875) (lf 1071953480082833550)))) (node (node (node (lf 11208351879) (lf 132504104607913) (lf 122610110881943) (lf 3473751)) (node (lf 14161436819) (lf 136902151184553) (lf 1859683) (lf 95667712540696)) (node (lf 18144022470681) (lf 56630687899719) (lf 15906726093) (lf 105565330604086)) (node (lf 11879653513) (lf 1504246261309030414) (lf 1693419988130267192) (lf 11879653513))) (node (node (lf 11476770955) (lf 8929061900174174208146) (lf 66526426767385) (lf 3359079)) (node (lf 819738705199775878) (lf 1548349) (lf 128108608643271) (lf 10469769244)) (node (lf 53330676293657) (lf 4899528713) (lf 16040714415) (lf 12483035194)) (node (lf 8633913990596238000266) (lf 62128917192777) (lf 16376496348) (lf 8633913990596238000266))) (node (node (lf 43432789811215) (lf 3691405351) (lf 122610379350171) (lf 3359091)) (node (lf 7969822190145161576596) (lf 532535) (lf 136904835915977) (lf 16107044894)) (node (lf 1384611) (lf 50033081278475) (lf 1085497268139327664) (lf 131954281152576)) (node (lf 97318524510351) (lf 50033618214931) (lf 3522833) (lf 97318524510351))) (node (node (lf 7674566190327676371080) (lf 66524816023593) (lf 12839352759550854397980) (lf 85771570872336)) (node (lf 121506840682651) (lf 106115490054320) (lf 130307900334283) (lf 100067235512366)) (node (lf 100617059360903) (lf 6241787981) (lf 133605831098546) (lf 15704342624)) (node (lf 62125695639569) (lf 14295916693) (lf 3178821) (lf 62125695639569))))) (node (node (node (node (lf 1335431) (lf 132503030849709) (lf 14832803989) (lf 3375433)) (node (lf 3422724115) (lf 101717107974297) (lf 14832738461) (lf 102264245534736)) (node (lf 121508719730829) (lf 680003) (lf 1071986469458690250) (lf 117659421818926)) (node (lf 8486285992611741450374) (lf 13758980237) (lf 136905641320629) (lf 16242221170))) (node (node (lf 7305658333200028598407) (lf 92484965266054652776169490) (lf 999917878962176198) (lf 3440987)) (node (lf 30238650343447) (lf 9150449853405433495704) (lf 1089999767986790562) (lf 117657945423896)) (node (lf 53328528793625) (lf 127008023060679) (lf 15906480301) (lf 12214640694)) (node (lf 1400875) (lf 8781650092566125297862) (lf 136905641107641) (lf 1400875))) (node (node (lf 11476885643) (lf 12685058227) (lf 136903762043033) (lf 3359083)) (node (lf 1253401) (lf 103916399665309) (lf 1044962122311188646) (lf 12482723870)) (node (lf 88521156264080) (lf 13490512009) (lf 1657386792527724592) (lf 133053390143546)) (node (lf 11611234445) (lf 132505178579089) (lf 1958111) (lf 11611234445))) (node (node (lf 113811198713999) (lf 828762948696850582) (lf 122610245066907) (lf 3252619)) (node (lf 50031738724379) (lf 483359) (lf 9150666052579048063144) (lf 12214255651)) (node (lf 1482925) (lf 129207314784459) (lf 1666395641519685682) (lf 126457662455886)) (node (lf 96218744414351) (lf 133605361377491) (lf 3178789) (lf 96218744414351)))) (node (node (node (lf 89070240874630) (lf 106114751783057) (lf 1540279456911474758) (lf 3440975)) (node (lf 10403094675) (lf 136902151184567) (lf 14967038159) (lf 15369109520)) (node (lf 8117414155484147122316) (lf 1876169) (lf 1062978719843958954) (lf 15369355310)) (node (lf 2751782921) (lf 14832738445) (lf 16712114357) (lf 136354877866086))) (node (node (lf 900812294115631238) (lf 133603213615283) (lf 999917878962077846) (lf 3318163)) (node (lf 47832447049751) (lf 103916399648923) (lf 2007269) (lf 131951596797976)) (node (lf 35736342732825) (lf 118211393151111) (lf 16175194319) (lf 131953610063926)) (node (lf 102815948431499) (lf 8781650092566125265038) (lf 136905573990584) (lf 102815948431499))) (node (node (lf 24740957921293) (lf 16443187381) (lf 1117012018828214424) (lf 3506539)) (node (lf 101715094462613) (lf 12685107357) (lf 66528037642343) (lf 14362001438)) (node (lf 352291) (lf 14564270217) (lf 132507057856689) (lf 117660629778496)) (node (lf 15906250925) (lf 1080978823360086160) (lf 3350935) (lf 15906250925))) (node (node (lf 927820697673220230) (lf 100617260679318) (lf 999920078253801626) (lf 3506553)) (node (lf 120407060603019) (lf 1581121) (lf 1925227) (lf 12886237248)) (node (lf 1368103) (lf 129207314768011) (lf 134706483585203) (lf 15369683030)) (node (lf 792729753094504590) (lf 1089988771796639890) (lf 3211559) (lf 792729753094504590)))) (node (node (node (lf 11208302727) (lf 132504104607917) (lf 122610110882003) (lf 3359063)) (node (lf 14161207443) (lf 106115288703129) (lf 1585320401323032608) (lf 85772107743256)) (node (lf 2080563215) (lf 125358554317000) (lf 62129722712109) (lf 133052584837166)) (node (lf 11342766217) (lf 44535523139655) (lf 2039929) (lf 136355548954736))) (node (node (lf 5033385995) (lf 133603213598867) (lf 53332287348761) (lf 3490145)) (node (lf 118209782161559) (lf 103366643826842) (lf 1612345848116297766) (lf 100066027552796)) (node (lf 53330676293661) (lf 1035941177416278150) (lf 16040943791) (lf 113262180548666)) (node (lf 129204361715851) (lf 62128917192783) (lf 16443613373) (lf 129204361715851))) (node (node (lf 918828892453732493) (lf 9002857885867424759956) (lf 1558296054712582170) (lf 3482023)) (node (lf 119307817394325) (lf 12953559213) (lf 66528037642281) (lf 1875998)) (node (lf 1466531) (lf 58829174317131) (lf 1085498367919587504) (lf 15369502784)) (node (lf 8707709976289488486540) (lf 63227757764691) (lf 3375377) (lf 8707709976289488486540))) (node (node (lf 82209907429036952849072140) (lf 66524279136281) (lf 53332555817037) (lf 3416479)) (node (lf 981870491076804746) (lf 106115557171361) (lf 1630361895557480490) (lf 15436374118)) (node (lf 127005338443943) (lf 1679437) (lf 134156727763122) (lf 131956025983066)) (node (lf 1071952929991475342) (lf 14564368595) (lf 3211577) (lf 1071952929991475342)))) (node (node (node (lf 13355835527) (lf 132503030800529) (lf 119311441649815) (lf 3490135)) (node (lf 99516339658901) (lf 136902151184537) (lf 63229100089443) (lf 100065759117336)) (node (lf 35736342749213) (lf 56630687948871) (lf 15906726061) (lf 113261912113206)) (node (lf 15637815465) (lf 1504245711217672206) (lf 1693419988130136120) (lf 15637815465))) (node (node (lf 13624254603) (lf 1482805) (lf 136903762043093) (lf 3408231)) (node (lf 963853893275631750) (lf 106115557187765) (lf 131407143526599) (lf 286750)) (node (lf 53330676293649) (lf 99135754527527676485877768) (lf 8855513644349823500462) (lf 15369453626)) (node (lf 1417261) (lf 62128917192721) (lf 16376496316) (lf 1417261))) (node (node (lf 43433863553039) (lf 101717107957927) (lf 121510733439179) (lf 3391859)) (node (lf 7969822186296669536392) (lf 532527) (lf 136904835915945) (lf 16241279006)) (node (lf 1417379) (lf 58829979607051) (lf 1990771) (lf 133053792796736)) (node (lf 131403519221931) (lf 63228026183699) (lf 3522841) (lf 131403519221931))) (node (node (lf 7674638247921714299016) (lf 66524816023577) (lf 14832853205) (lf 9663922192)) (node (lf 121506572230805) (lf 106115490054304) (lf 130307900334251) (lf 102266258800686)) (node (lf 127005875364007) (lf 7315496973) (lf 2007157) (lf 16107044960)) (node (lf 62126769446929) (lf 14832836821) (lf 3195205) (lf 62126769446929))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe623ccc3e7084d 0xd2418b479b876e 0xec41a083ac8f3b 0x1e8618c84b48f3f) (w 0x1ab23d1c6790c79 0x1e9e26787a58876 0x1e5c3bf843b0d5d 0x1ea617086e08d5f)) (q (w 0xada3d5c04300d9 0x174c2fc47ad8126 0x1e3c3d2877a8bf3 0x1ebe336866a8f4b) (w 0x1ec6335866d0ca5 0x128426147b38a92 0x111622283168f6b 0x19ac3dbc66d0c65))) (q (q (w 0x167c3dcc4990cd7 0x1ef6267859a8f77 0x17aa3dfc7a30cd1 0xc240ad86030c5e) (w 0x180e2e886428bd7 0x11aa321c19504d5 0x66427647c186d2 0x1f161f3846a8f87)) (q (w 0x19423e3c3810f39 0x174c2f247c98cf2 0x176e31c85da8ba7 0x1ef22f2c1b503ed) (w 0x5f413647cb8f66 0x8cc15a47cd8166 0xefc09d84988f9f 0x1c7417586c88fa3)))) (q (q (q (w 0x1f5605a842e8fa7 0x4a609681290d19 0x1f5e0ab8237001d 0x150c31ec7c90c79) (w 0x16843d885448fb3 0x7cc022850c8fb7 0x1f7e12282388fbb 0x1f860e281c90b7d)) (q (w 0x13123f1c5190aa9 0xa5c0b647e582fe 0xb6416787348fcf 0x1fae379800e8fd3) (w 0x18da3f6c2d90d91 0x195c30847ef8c72 0x1fc610e83028c23 0x1b1a309c6390c25))) (q (q (w 0x19e431147f385c6 0x3a3fac6310c47 0x1bd400746ef8dde 0x1fde375800e8deb) (w 0x1f9a3fcc32d074d 0x110422247e78536 0x11160bf81f08883 0x1fee3a6853d0e01)) (q (w 0x17843fec66d0c35 0x19e430b47ff8826 0x167c20986690c2f 0xb6c17386c89003) (w 0x2016374800e9007 0x104c403c7fd0c1d 0x80c1804809873a 0x120418b480b85ae))))) (q (q (q (q (w 0x1c8421a8732901b 0x185c318480f8e4a 0xafc104816c9023 0x1c6c39486e90dfa) (w 0x80c0b646e98396 0xba410186fe9027 0x1bac39f871b0fce 0x1ffe3ff81188dd7)) (q (w 0x1bce3b786f302d9 0x1dbe0aa81570569 0x205625684af0b7d 0x1b0a3b7c76f0fce) (w 0x1b123f3c6fd05d6 0x1f9c174c2ed05d2 0x56c2e785ec902f 0x6cc03481f68b9f))) (q (q (w 0x206602081f68bdb 0xad404c825f001e 0x1b1240dc1ab0572 0x16142d742dd85ba) (w 0x204e1048812903b 0xb0417e81c30569 0x208616282b6903f 0x208e15b80470569)) (q (w 0x1bd2412c2c505fd 0x9ba413c70b0366 0x7c2414c15302ae 0x6d4286482b836a) (w 0x20be29e85c8905b 0x15d2418c21105f9 0x19e430548338b0a 0xe7441bc631106b)))) (q (q (q (w 0x189633b86249073 0x187241dc6110bc5 0x20f620984b90c06 0x20fe0a9815704d1) (w 0x1bfa420c24704d1 0x1b1a37fc6c305ce 0x210e37f82ed05ca 0x211636788090d99)) (q (w 0x20fc0bf88411025 0x20fe1b5846a9027 0x21060bf853b0991 0x3a423c17f03ed) (w 0x212629e86c70bda 0x212e36482df0d85 0x212c17082ed0e01 0x1b7426784b88e03))) (q (q (w 0x18f42a4484b8db2 0x1b6436e84cf1096 0x6cc40c82b88c7b 0x1b9400748198b8e) (w 0x20a6414800e8dcb 0x23c20380ff0145 0x1d3c404874c811f 0x1bc6378800e81ff)) (q (w 0x212e36f849f0db5 0x1b82051c2490145 0x12bc2b9463d8c7a 0x6cc0f9484d8952) (w 0x54c0c3484f80d2 0x155c1a584ea830f 0x8240fa48518ab2 0xad242ac17310a7)))))) (q (q (q (q (q (w 0x216615f88578452 0x216e25584af0b59 0x2176058823104d5 0x217e1a4834d0ab5) (w 0x15242e8c5d10ca9 0x12428684a68cab 0x1c1c21a871890c3 0x7140e9850c90c7)) (q (w 0xc3418883d090cb 0x21a633c864690cf 0xa8e15381650545 0xa9e0b181670549) (w 0x51a330c66d0cc1 0x1f24323486b81e2 0x19e633c865c90db 0x11b4239838306e5))) (q (q (w 0x21c611882b690df 0x1682439c6790ca1 0x21b427a48758cd2 0x93415b486d8a8e) (w 0x19cc2e54877848a 0x21e62c0859e8b97 0x19a243dc6770cbd 0x159243ec5650cf2)) (q (w 0x18fa32ec5d50cba 0xce232fc65f0cee 0x70c17e487f8682 0x191c27948818582) (w 0x8442ad45d58baa 0x220e01183ae8c8f 0x21fe1d8887f0759 0x9ce13982750d61)))) (q (q (q (w 0x129213ac3c3062d 0x1442252c1590952 0x1442442c0470092 0x1682443c043008a) (w 0x168224dc49b0cd6 0x15fc2b24889899e 0x182a446c5bf1117 0x1014244460b8f92)) (q (w 0x203623f880c8f93 0x1b72447c4010b29 0x92c2e048918422 0x225623082b89127) (w 0x11b244bc57f0b81 0x195c326489981e6 0x7140e581f28c9b 0x22760c981f29137))) (q (q (w 0x170c2de82530b29 0x228616985c0913f 0x16fa324c6770c91 0x228e28986778afe) (w 0xbf2452c3fb07dd 0xf0c1d748a78516 0x22ae2a885289153 0x126a456c4050b85)) (q (w 0x1822457c3bf099e 0xc241b085fd0ce6 0x182626685a086c3 0x1d72458c2c50b81) (w 0x9dc3b048b38ab6 0x22de1f38472916b 0x1fe2320c66d0c81 0x94218466d8a72))))) (q (q (q (q (w 0xffc18b47f98042 0x15640cf84ea9173 0xd3c18b48bb8aaa 0x9b438e434f8802) (w 0x10c245ec27104ee 0x58c15448bf865e 0x230e21c859e9183 0x1d82462c49f0eb5)) (q (w 0x91415048c78b5e 0x16bc0d184e89193 0x6dc0fb48cb8b56 0x9ac0ca8186919b) (w 0x3a468c26f119f 0x934180469b8d36 0x172c2fe48d38606 0x128a2e5c3090002))) (q (q (w 0x3a2fec53b0a6e 0x66c152415d82ba 0x15d246ac30105fe 0x8cc13748d7893a) (w 0x236e11982ba91b3 0x16f246ec2c10571 0x12a425148df8802 0x23861a183348947)) (q (w 0x1962471c3bf0931 0xf9c21548e58c72 0x1f5622087d491cf 0x11b4474c4050ae5) (w 0xda41d343e387c6 0x110c2d543698a6a 0x68c2d743a789ca 0xe0c23648eb8b56)))) (q (q (q (w 0x8cc2be48ed88e6 0x23c6115826a91df 0xd561aa835d0b95 0xd761a583410991) (w 0x11b4235804906e5 0x92c2b7859491e7 0x641a3803091eb 0x104c408849891ef)) (q (w 0x23ee0a082fe91f3 0xf561ee83d50b95 0xf761ad80e508ad 0x23f612582530569) (w 0x1ee621d87b90b41 0x22740fb48ff899e 0x1fd424a489d8a7a 0x239431b490188aa))) (q (q (w 0x239611985748c6f 0xef626883bd0a85 0x1264268c8370731 0x186c3db84949207) (w 0x1ede1db85428c37 0x61a482c43b0929 0xbac37e49078326 0x242636188430466)) (q (w 0x242e0bc829104d9 0xc22486c2c311f5 0xb6447d46058c0a 0x243e29a85c891f7) (w 0x133c25a87bf0b41 0x1f663ec84b49223 0x150a30fc6390c3d 0x218c38549138f62))))))) (q (q (q (q (q (q (w 0x109c011842a90c7 0x245e1388302922b 0xedc3cd860b0a85 0x245419b84268f37) (w 0x123c19c83aa9233 0x840c3491b8b8e 0x125a48ec26904d6 0xb14421491f8fea)) (q (w 0x133c25a49218e02 0x24960cd826c9247 0x16ca493c28b04d1 0x24a626f84c5032a) (w 0x137c495c17b0989 0x18063008308925b 0x130c26280250669 0x24c608d8498925f))) (q (q (w 0x1f0e26187c30995 0x15ca499c28f04d9 0x16142de49358b0a 0x24e60cc84e8926f) (w 0x24ee2c3822d0aed 0x24f620988110925 0x166a49fc3bf0d05 0x14ac2e449418cd6)) (q (w 0xe6c41b84969287 0x12624a3c05d128b 0x18e431548399072 0x18e607a84728c57) (w 0x1424283804b06e1 0xe6618f83989293 0xe724a5c16f096d 0x84134494d8632)))) (q (q (q (w 0xa3c2d7494f84d6 0x28e04880a292a3 0x8f2251c1590945 0x54c0c2423d82ae) (w 0x16562578594830b 0x8ea253c159094d 0x5540de423b82ae 0x6ee0aa81ba837b)) (q (w 0x8e20c4c1530311 0x12b4294423982ae 0x139e25584e68a53 0x13b2274c4ab09d1) (w 0x12ac27544ed8956 0x1f7e0ab87de89d7 0x19b245bc48b116d 0x12bc1a7466d891e))) (q (q (w 0x223e257888e869f 0x23d22fec1590bf9 0x54411348f5895e 0x5360a6817082a3) (w 0x213a0b8c14f0351 0x123441f41a98a7a 0x20fe24788be844f 0x242a427c4ad1155)) (q (w 0x12343e048ab8166 0x1dbe162876e8f83 0x204a375c28d0dd5 0x9fc45e481385ea) (w 0x21263608848917b 0xd52430c15910c1 0xc1c1ea4305860a 0xd560af881a860f))))) (q (q (q (q (w 0x56a000c5cd0001 0x17a40ad43d58bce 0xc262ff830882b7 0x176219fc607067d) (w 0x17ec2ee45cd8cae 0x17762fd85de8bb3 0x56a2efc6730be1 0x19d4184415b8cea)) (q (w 0x179e33386008613 0x3a000c62f0001 0x584007415382a6 0x5660ac800e82c3) (w 0x3a0aac155001d 0x57c007415782ae 0x17a6360800e82bf 0x3a2f8c6f7001d))) (q (q (w 0x1bec00745fb8df2 0x3e340800e8bff 0x5b2003c00702d9 0x340b6400b8016) (w 0x5b625484a6801b 0x23d2253c4a90bf9 0xe2c42745fd87f6 0x181e02388608c03)) (q (w 0x18321ccc35b0731 0x1c0ab462f8c4a 0xe342ac46578016 0x19ce02381ba8ccf) (w 0x19d6002809711a1 0xadc340c04701ed 0xadc0e281ba8d83 0x42fa46f78576)))) (q (q (q (w 0x17d6403839e8003 0x23a237cc5231175 0x14b42e446fb87f2 0x206e16a8300900f) (w 0xfb2427c09707d9 0x1c3724861813a 0xaa245dc00b001a 0x22fe46c826b02f6)) (q (w 0x170a474c0e308b1 0x2ec37248f5858a 0x64c134490b8172 0x25561f4843092a7) (w 0x183a4abc3330861 0xc124acc5630cc2 0x18ac322430587be 0xd6c18f84b508a6))) (q (q (w 0x256e308839e87bf 0xbf24aec3fb0b81 0x54a4afc1f904e2 0x193430e4961803a) (w 0xc7c24f840f09e2 0x1ffa4b1c3db06b6 0x8823ffc31f00ba 0x259618182ff0396)) (q (w 0x259e10b82c10601 0x19d24b4c31f0969 0x94c2ca4675813a 0x25b6330862692d7) (w 0x10c24b7c3190861 0x25ac2e14971803e 0x1c3c45d496b8b7a 0xf4c1ad84529177)))))) (q (q (q (q (q (w 0x1214243831692e7 0x25ac1ff88de92eb 0x109c04b83f091bf 0xd042aa496b885e) (w 0xd2c2ab4977868a 0x14cc3da49798ab2 0x25ee25085068f6b 0x25f62c483e10ae5)) (q (w 0x8b44bfc58b0ae9 0x179c316847c9303 0x179e29587e288fb 0x2032316c0bb12ad) (w 0x14cc2e447e3864e 0x260e05180de92af 0x261626583450989 0xada4c3c2c50571))) (q (q (w 0xe0c4a4498981e2 0x8ea4bdc4a112f6 0x262e15d82b9048e 0x179a4bbc977084d) (w 0x14644bb8349069a 0x8bc2ba45e78a56 0x3b415c49778b16 0xfba4c7c1b9131b)) (q (w 0x103a4c8c46f0136 0x6c415c4993863e 0x11ba4cbc2c1132b 0x8cc134499986e6) (w 0x267641d839a9337 0xbf24cfc60b0a8d 0x91411e49a1851e 0xc5a4d1c26f04da)))) (q (q (q (w 0xc5a21fc443087e 0x1e724d2c44b0892 0x11aa3cec3ff0712 0xa7c2d949919322) (w 0x163c14485ac934f 0x147c16685c29353 0x163c16485c09357 0x26be02a807e935b)) (q (w 0x8ea4d8c48b0b91 0x26ce15a82b90132 0x5c24dac5330949 0x9ba0b8c3d50bbe) (w 0xa242d743d58462 0xb1c11482b68bbf 0x26e614985b2936f 0xf6418249bb89be))) (q (q (w 0x5ec11488ba860b 0x6c4485826d04d6 0x1fd422b43d98372 0x106c26147f5892a) (w 0x264e1ed89928837 0x125a4dec3eb0af9 0xe1423549bf8c6e 0x120449b446b871a)) (q (w 0xf9c245843f08d6 0x270e3f7864e9383 0xada4e2c389062d 0xb3c24449c78466) (w 0x27262c289370b7e 0x15d24e5c5250b7d 0xbf2430c57310c2 0x67c27449cd8582))))) (q (q (q (q (w 0x27462bf85ac939f 0x232a4e9c3f70f81 0x61a4eac30d0b1a 0x16fa4ebc4e309b2) (w 0x14e42e449d98a3e 0xefc09a849693b7 0x277e31b854693bb 0xc8c4b549e1892e)) (q (w 0xffc4e9496b861a 0x19ae335849493a7 0xad24f1c30d0911 0xa3c17f49e5858a) (w 0x27a61c188b893cf 0x27ae1f480b90855 0x8e213ac3c104e9 0x15fc2bb43c1848e))) (q (q (w 0x27be24285c093db 0x27c62a186370931 0x17224f9c3f707e1 0x250424c49f5891e) (w 0x27de30f86649283 0x17224fcc57f0acd 0xe2c18b49fb891a 0x27fe188852893fb)) (q (w 0x238c500c6370a91 0xf6c2084a03877e 0xf9c1918426940b 0x28262c785ae940f) (w 0x1702505c79d0b55 0x184c3274a0d8b16 0x193e04e83ee8c27 0x16fa507c29d0b65)))) (q (q (q (w 0x242438b4a11839e 0xefc4ef88e29427 0x1f2e26787ca93bf 0x14a50ac1930441) (w 0xa343f34a17870e 0x8404b81528fcf 0x286e0d982b89433 0xaea50ec27f0e65)) (q (w 0x25342174a1f836a 0x11e4392494d906a 0x288e1ad87229443 0x1ca4006800b1009) (w 0x289e07882b8944b 0x2892514c4791201 0xfdc2b94a25800e 0x1940fa4a2b8802))) (q (q (w 0x28be0da82b8945b 0x28aa518c4a50a21 0x81c0f94a338942 0x28de0bb84c4946b) (w 0x21d2427c3f7109d 0x104426688758c2e 0xe061c083749473 0x264a451c8a30b3d)) (q (w 0xad22fac31f0bea 0xe141b84a3b845e 0xe6a51ec5110a12 0x1ca45124837906e) (w 0x1b140938724944b 0x86c14d8302947f 0x206e10a881a9483 0x1efe2d087bf0971)))))))) (q (q (q (q (q (q (q (w 0x26f2521c1990311 0x7c24dec8050fae 0xafc5124a4582ee 0x26415a4a478582) (w 0x740f84a498572 0xe6c38f4a4b83e6 0x2892526c05900d6 0x7da527c2970536)) (q (w 0x6840194a5182de 0x4d4359403381b6 0x20fc00d83a881b7 0x2034236483f865e) (w 0x29562dc82b894a7 0x295e2138a19085d 0x296604a801b02ad 0x296e0b1820710a1))) (q (q (w 0x10c4215834314a5 0x27ce4f9842e94bb 0x8e252fc09502ad 0x29862be85730496) (w 0xcda1c0c381075d 0x10c42158a638686 0x299e1f3857c94cb 0xf9c2b9824b0af9)) (q (w 0x1704194880c94d3 0x15941e9857f0862 0x15f2535c49f0ad2 0x29b61f38a690472) (w 0x9b2537c53103e5 0x54c0fb4a7182fe 0x6640c24a7382aa 0x198a0c2c4c30996)))) (q (q (q (w 0xc9c18b46558caa 0x16fc1c68488864f 0x15d41578a758b82 0x1e2642d878894ef) (w 0x10ba53cc24b0b7d 0x224a53dc34d068a 0x7c5314893848e 0x143a531c4310856)) (q (w 0x29f61b3846f071a 0x29fe00e801f0995 0x18e41f783f908dd 0x2a0e2c2823c9503) (w 0xbf42df81cf0a51 0x2a1e0b684ca950b 0x22a629783251151 0xc3423f895d14a5))) (q (q (w 0x294e2c288e492bb 0x91c28782ad0471 0x14742de85bf0706 0x117c156850e9513) (w 0x225222fc5bd0b7e 0x171c23748958b76 0x11942e44a8b8a22 0xabc545446589f2)) (q (w 0x170244ac8950b82 0x13ec15685c908b6 0x1f7c22f8465112a 0x10fc1a688610b5a) (w 0x15cc04e8a89062e 0x116e51585850aea 0x12b411c845f1391 0x2a24515845b02d6))))) (q (q (q (q (w 0x16142ba8573013a 0x147c16685be8473 0x1f7c12284ab0cae 0x8e42d788eb0b56) (w 0x16142ba8573013a 0x17c030867e8473 0x1b3402d868a80c3 0xc7c1ce405b80c2)) (q (w 0x116e1db868a80c3 0x27c222fc3bb0a91 0x20dc24c4465876e 0x1a2241bc3b70fbf) (w 0x21863a986c90256 0x1b34369831f0f35 0x1e6e36786dd0db2 0x16c61a4834b0b61))) (q (q (w 0x115a44ac5371199 0x284a466c479123e 0x1fec0f8491f85da 0x27c617682e10e02) (w 0x8cc1e988e9056d 0x11d447a48e991de 0x1a544c5131427 0x195a545c2090406)) (q (w 0x1c92546c2090406 0x2a461468a8f85d6 0x1cfc00580070fed 0x1fce3f986c49527) (w 0x18be22b862f0735 0x1c0aa815303e1 0x1b5c0054a958016 0x2a6636b8006952f)))) (q (q (q (w 0x2a5e54c8a970bd1 0x3254cca2505d6 0x28941758a990dae 0x2a6621a8900944b) (w 0x740208a490bd1 0x29da54dc1f303e2 0x10ac2fe83e707c2 0x1b4c45784350d9e)) (q (w 0x149c4794a778dc2 0x1b442e085c30bfa 0x8ec53b847508f2 0x292415a86d90dba) (w 0x14f429d8531094e 0xae454d85c70a6e 0x6ac36986b30cfe 0x171c29e88f294ef))) (q (q (w 0x17f42938a4b1537 0x17042e189ab100a 0x11d423c872301ea 0x2582525c1ab056a) (w 0x25860f981f10082 0x125c407894d0c61 0x292c1db8733115e 0x1c7c395872f00ba)) (q (w 0x171c29e853b0a62 0x292417581ab12c2 0x1adc34282b90356 0x36453b82eb1522) (w 0x46c06981450282 0x289416081ab0602 0xa7c14b828d04e2 0xba43f340d98536)))))) (q (q (q (q (q (w 0x1c6a06cc0d9051a 0xba6175829785ce 0x1fca3f3c00d1525 0xa3406c88af85d2) (w 0x293c10186fc81b3 0x253614682e305ca 0x1dba525c35b1199 0x3644a686eb0406)) (q (w 0x1bae23a85c281b3 0x36614680d9102d 0x2a524a6ca4912c1 0x253415c4a77801a) (w 0x29dc548c1ab129b 0xb8416e4a938dae 0xfc23e9c7d3152b 0xe6a54ec46107f2))) (q (q (w 0x3454b4a9f8c16 0x10142ca4a978dae 0x2a8e2e18aa18b7e 0x72c0e782b50466) (w 0x2a9654b86c70386 0x5f4553c2cd06a9 0x2a5c0d58aa503e2 0x21f42ce4aa58d8e)) (q (w 0x1f641dd867e90fb 0x1b3c2f4831f00ca 0x2a740f78a630082 0x16fc2e08513039e) (w 0x21f2554c6d90d9a 0x212c5548aab8afe 0x8cc130825f0dbe 0xad452482b9044a)))) (q (q (q (w 0x1b6436e84cf059a 0x14dc29e853b0a62 0x2a5c0d58aa50b8e 0x200c13886c70dc2) (w 0xa4414a82870e02 0x1d3a552c0d90fa6 0xc7c112826f016e 0x12dc25a856502de)) (q (w 0x1c3774aa9893e 0xadc0d581b30136 0x1d7c4778233056a 0x129c3fd875b1552) (w 0x2aa63ab81d90a6e 0x1c556c00d0ddd 0x2abe3ab81ab0366 0x73c2b285091189))) (q (q (w 0x19e45548961094a 0x133c2ce86690f46 0x195c11282b90962 0x8cc3af87571492) (w 0x1952462caaf056a 0x13241dd8565099a 0x7c344874d093a 0x7e4102806b14fe)) (q (w 0x14ec4b081f7154e 0x1d8413888c50eb2 0x97c11282b9052a 0x1d7c3ab8a490cae) (w 0xa4455782b50466 0x200c39a8701050e 0x36455282e10fa6 0x14ec50889608cab))))) (q (q (q (q (w 0x1cd415c8a490e02 0xc7c3ec48c59006 0x1f54344874f0776 0x149c24f8065003e) (w 0x16fc3ad86ef0a26 0x27c42e385370082 0x133c50881f103de 0x19542bf88c50eb2)) (q (w 0x8cc12f86570ebe 0x1d5c15a8a490572 0xa4455782950ec2 0x1cd438087d3050e) (w 0x3644018aa505c2 0x1c0058aac852b 0x81c4b046558eae 0xae43ae87d98a62))) (q (q (w 0x2abc16682951492 0x195438088030e6a 0xa1c1488aa505c2 0xaca06cc0d90fa6) (w 0x7c214ac1f104be 0xee446648c58a62 0x167a073c0e706b6 0x27423949f18cd6)) (q (w 0xee41ad8944954b 0x1d6418f874e928b 0x2aa612682b4954f 0x2ab60cd819503e1) (w 0xb3428f8aa11355 0x2ac63d184b69543 0x26ca54cc3db1531 0x22b42ca4ab3859a)))) (q (q (q (w 0xe342988528915b 0x1f842e085bf0376 0x12b424485bc956b 0x2ade2578313062a) (w 0x296a55cc4791289 0x2aee2928a5b8a62 0x2af60d5889b0571 0x1324263853302d9)) (q (w 0x2b0629b85c8957f 0x7ba554c2451551 0x1da2561c19b032a 0x1522562c3b9077e) (w 0x18b453149bf937e 0x2b1e0a9826e8c5b 0x116e471845b0931 0x13aa0fdc1fb13bd))) (q (q (w 0xee441c4ac994f6 0x2b3629d85c89597 0x2b3e09d83bf11fd 0x10bc01384430065) (w 0x17562ea86308067 0xe6a568c53b14c9 0x270c27b4ad386b6 0x270e23c835b092a)) (q (w 0x9ba314c95b0c51 0xa74003495b82fa 0x14dc51e4ad58532 0x2b6629984c895af) (w 0xae256dc23b056d 0x21dc56d4add835e 0x189c330856695b7 0x14ac29684a295bf))))))) (q (q (q (q (q (q (w 0x2b8e2c285be95c3 0xc7c1dd805f1011 0x186e30d8a0480bf 0xcfa404c49f0e55) (w 0xac269839d106a 0xcec2a4433f876a 0x176c41a8659073a 0xeec01580790bae)) (q (w 0xed615f82fe8677 0x6d4269c38d0a51 0x2aa42ebc5c10b7e 0xad2572c24f0bb7) (w 0x1ba41814ae78592 0x4d455c46e985fe 0x201417585e89573 0x2b5e0da8ad695d3))) (q (q (w 0x14422f2c5370bc9 0xeec4364aeb836a 0x2a3c369486d86b6 0x1cbc17586dc951f) (w 0xb1418087d295db 0x1702578c7d315df 0x93c269c5bf09a6 0x76415586e895e7)) (q (w 0x1ba617587d3102e 0x59c40b82110bb5 0x1f4c15f86e9049e 0x176e3e982bf0602) (w 0x80c374c2091449 0x1f4c40b85db15e2 0xafc57282fe8bb7 0x10ec09d89de95e3)))) (q (q (q (w 0x10ac48a80bc95eb 0x8245788a2495ef 0x1f4c40b82030422 0x29fc0c081f495f3) (w 0x28b60ba8a2c95f7 0x6ac0d98155152e 0x194031815295fb 0x2bf657e81f303e2)) (q (w 0x2bbe3e98af915dd 0x82c0ba806503dd 0x6c01081f495f3 0xd3a580c5c715ff) (w 0x155c2d681a50716 0xa4c27181730b66 0x72454b434f8b8e 0xd3e2a8834f118a))) (q (q (w 0x9b41348b0114bd 0x8341038a969603 0x271620289c49607 0x14dc0b181671525) (w 0xad2582c1d3039e 0x24e2583c233059a 0x2c262d685af069a 0xf3a585c4b70db1)) (q (w 0x1eea1e6c3cd0616 0x9a21e7c6cf086a 0x2c0c12588fd03b6 0xb6c3e987010d8e) (w 0x11c15b4b0d85de 0x2c3e125825311fa 0x171c0e481cf03e1 0x2c4e1db84969623))))) (q (q (q (q (w 0x289a58ac4cf0a89 0xb1417e4a27859e 0x2c661c48488962f 0x27162df89c50b85) (w 0x25140a384830da1 0xbf423a811b01b2 0x1b6c02d85c30602 0x14ac36189210e02)) (q (w 0x1b3436989790a62 0x85c3804b1b8cfe 0xf0c1e48b1b040e 0x200c3634b1b8a4a) (w 0x2c6c4e282cd05ae 0x13aa4e2c5250dae 0x2c6e2ac855d0a5a 0x2c762c782c90b7d))) (q (q (w 0x16bc14c82890fa5 0x3e4228848907fe 0x2aa43398876963f 0x2c862ad85310b5a) (w 0x25d43688b1f0d65 0x1b5c59084e1101a 0x14644d6838d0b1e 0x15345054b1f963a)) (q (w 0xa643e94a0b8dae 0x153c2c785ad1352 0x26b458e8a0b163e 0xa4c3e94a0b8b1e) (w 0x2c862d98b1f853a 0x8743804b2389c6 0x16d42aa855d0a62 0x2c8c3ce8b1f0b5a)))) (q (q (q (w 0x2c5a3cec4e30dae 0x2c7c2d64b23853a 0xd3c2ad4b1f89c6 0x8340b985c90aae) (w 0x138c54a87010a62 0x87458b434f85de 0x2c7c2d3834f0d92 0x2a5621386ce869f)) (q (w 0x2a5c271834f1641 0x26e43f9434f9416 0x200a505c34f09c6 0x2a5c2c785af0532) (w 0x282e1a786c71416 0x210c40182d31061 0x138c2d48a97163f 0x16a6505834f0d8e))) (q (q (w 0xa6436489a905b9 0x2a5a16ec58f0b5a 0xb762d482dd0f3a 0x210a3cec5311085) (w 0x2c863ce855b1606 0x1b1c10e82db0d91 0x1b2414e85ac964b 0x148c18b858d05b6)) (q (w 0x1b1c36b8b250aae 0x2a5c3ce8b210692 0x1e762d48a0b069e 0x163c2e0824d0b59) (w 0xb762d482dd0f3a 0x2c7a3cec3c5028d 0x1b24505c7f3050a 0x1b1a58fc6c705b6)))))) (q (q (q (q (q (w 0x2ad43234a0b9416 0xad415b80470376 0x205a323c5bf0a32 0x2c8611482451062) (w 0x2034366835b0da1 0x21a41e483c509ea 0x124c07e8631028e 0x15443698b258602)) (q (w 0xadc32381a70766 0x10e436b8b21056a 0x11d437086990d9e 0x146436d85130b82) (w 0xb7458f82c90b7e 0xf4c2bd86de8aa3 0x1b622bdc9011532 0x11742e44b279096))) (q (q (w 0x13cc24e857b0da2 0x4f424a863110d2 0x38c36d84750872 0xad415b81a70da6) (w 0x1c043e985310452 0x144c28c85510d92 0x2c7c16485c10b7e 0x1a6416e86e10d9e)) (q (w 0x1b441ad84568aa3 0x123c22e86230d9a 0x4f424a85c90c62 0x15ee07184750d92) (w 0x191c10883b31649 0x2ad4369843b0af6 0xadc0d380470376 0xb7437086d7056a)))) (q (q (q (w 0x144c2e084750d32 0xb762df85190db6 0xb722bdc3c9062d 0x11b216ec5510592) (w 0x4c434c455181e2 0xb5c54b86b30536 0xc0c180824d0fda 0xd0c3da41318d92)) (q (w 0x72c54b4647869a 0x27164e285588f6b 0x7ca58fc3bf0da5 0x2c960be85e9110e) (w 0x9b4134806514bd 0x171c1d54b2983ea 0x14bc2ad43a98752 0x2cae14789cc8757))) (q (q (w 0x13a2596c28f04d1 0x372597c52f0a72 0x10e434f40dd81b2 0xaac4574b318e66) (w 0x2cd61a584ec9667 0x1ed259bc28f0b65 0x16bc17f830304a6 0x10e435447b5851e)) (q (w 0x10dc3c14b39886a 0x1a9a358cb390d62 0x1a623c1c76d0876 0x1b8459cc6d30876) (w 0xb9c21987b51677 0xa2c18147b59666 0x2ccc3da8b3d8412 0x27411e47b59006))))) (q (q (q (q (w 0x29ba59fc24b0ade 0x154e1a584e90aa6 0x127c1ed89590731 0x1ac43c187728733) (w 0x10ac59f826a8d63 0x211e29d88468f07 0x1b4a4acc0b90bd1 0xb9c59d4a6f8876)) (q (w 0x25c0be80be9677 0x2d0659f826b04d2 0x246621383451231 0x2d0e3318603096d) (w 0x212c134856302de 0xf4c1f38b3f0dbe 0x14dc29d86d91232 0x122c266857f0a7a))) (q (q (w 0x10dc367848b0b92 0xa3c4a88b370da6 0xaac21986991676 0x2cee4018b3305ce) (w 0x15f2541c24b1505 0xb5c17e4b458946 0x8f40068b478406 0x26fa5a4c24b0b0a)) (q (w 0x7e4107867f077e 0x26fe41882fd0dba 0x2ca4021c04303e1 0x51c54b817310aa) (w 0x2ca617c87ed05ae 0xbf41048203152d 0x2ca6147858f1652 0x2cfc1fd883307e1)))) (q (q (q (w 0x129c3c189190172 0x2ca42e3853d0a76 0x1b3c1478951166e 0x1b4c21d84370dc2) (w 0x20c23c1c6990866 0x8f22d4c5a905ae 0x2ca61368269012a 0x2cfe5948173152d)) (q (w 0x1e0a5a5c0690d99 0xaac3da88031676 0x210c59982e705b6 0x2cdc37047838556) (w 0xbc3678351086a 0x37407080b3016e 0x80c1078a9704a2 0x36417f83030412))) (q (q (w 0x2c92070c4330da6 0x1b6c54b8a8d035a 0xfc4073822d0ae2 0x122c04e86cd0da2) (w 0x9ac13685c7091e 0x10d4367842f085a 0xb41a38b370dc2 0x1b5c06c830d06a2)) (q (w 0x19fc08d84330da6 0x3440a086b3028a 0xb6c364884301c2 0x1e0c17382ab0fe6) (w 0x5cc0be802e805b 0x364068802d04da 0x1b2442180e1028a 0xaac3f9878305b6))))))))) (q (q (q (q (q (q (q (q (w 0x123c19b402d85ce 0x10d4367842d0856 0xff420489510dc2 0x5fc0be80a3061a) (w 0x10cc136826b01be 0x28e5a38a96813b 0x163c54b40d184a6 0x39e06882fd0406)) (q (w 0x5940b18585167d 0x10d4370895101ce 0xb404e80b70d9e 0x10cc36980e10282) (w 0x1b243f9878301b2 0xaac42182db05ce 0xb541688a96805b 0x3860db87dc813b))) (q (q (w 0x14a021c04303e9 0x85c54b40e78722 0xa6454b4251843a 0x27dc2b443fd853a) (w 0x7d2204c3db140a 0x1e7a2b8c19f0332 0xa523c1c30b06ea 0xa2c1428a770356)) (q (w 0xc7c47c429585fa 0x10cc2d986b08f3f 0x128c0bb8a768f6b 0x6cc52f47dd8952) (w 0xbfa3f9c2b70572 0x1b4a592c29f0586 0x4a6094867f027e 0x1c8a09fc4cf0e55)))) (q (q (q (w 0x73c3004b3b901a 0x213e20c884e8c03 0x2a72174c5db05d1 0xfc50b45db8136) (w 0x24e62558938942f 0x20b23ccc48b0f31 0xa34527482d8a6e 0x21860948860949f)) (q (w 0x2c92520c1451481 0x3432b4a9d8282 0x2c96246890e8caf 0x2aea522c53b1489) (w 0x2ec4ad4abb82d2 0x181e254860692b7 0x281a4b5c48f12d5 0x123c41f4a07891e))) (q (q (w 0x2b462e38ad0907f 0x382550c1671541 0xc544ea40e18a6e 0xc5618a895c93ab) (w 0x2c224aec16715e1 0x6c3164af190b6 0x2a6e29b8a9a8c5b 0x16a219fc31b067d)) (q (w 0xc03945a98b4a 0x14061407180e2 0x12341b440738182 0x30e221896a8183) (w 0x296a1b4c53d15a1 0x91c590496b82d2 0x25ee299897a94b7 0xf6219fc43d067d))))) (q (q (q (q (w 0x122c53543d9836a 0x29ae0e48528887b 0x9040a880370001 0x115422980890156) (w 0xf6c50285690ac6 0x5d44294001893e 0x2af40d9865715d2 0xde3e988170572)) (q (w 0xdd2044c2a71399 0x1f9a055c04908c6 0x6c4b841518e7e 0x114e16982fe8483) (w 0x17223f3c3db1451 0x29dc45d48538a62 0x156c2ac84ab03a6 0xa1416982fc92e3))) (q (q (w 0x10c0e481bc957b 0xa1417e4ad183e2 0x29da590ca771613 0x29da5a6c28b050a) (w 0x14645058ad102e6 0x1b5c29885590a4a 0x2ccc17382ab1086 0x2d4640183b3169f)) (q (w 0x9aa5a9c5190ab1 0x2d3453b82fd048e 0x2d5e256894896ab 0x268442843138626) (w 0x7cc0b481c91136 0x14c40fa817f10aa 0xa2c14288ba90ab 0x155c3d7860896b3)))) (q (q (q (w 0x182624c85250c66 0x2d6e11e8005030d 0x2d7625584ad0aad 0x212c2bf83d30af1) (w 0x190425d859f081e 0x5bc12f87af0ffa 0x146c568860f0946 0x12c418f8851073a)) (q (w 0x9c43708b51005a 0x2d3442a80590516 0x210c17386d70a62 0x103e59988030556) (w 0x1bc180807b0ab1 0x7c402181c50392 0x103c36c8b5f82fe 0x14c45a688550d9a))) (q (q (w 0xaac42182e70dae 0x132a207cb331006 0x8d42ac816d0742 0x7c413781ad0392) (w 0x2aec5b0c53102fe 0x1b3c20780690bd2 0x1b5c2988b4d10aa 0x200c155884305ce)) (q (w 0xfdc52b440f9666 0x2b441d082750862 0x2144564851b0ab6 0x1a424785e916c2) (w 0x10ba1d0c5310dae 0x2aec5a6451b866e 0x200c42186d70a62 0x2d7c15582e71666)))))) (q (q (q (q (q (w 0x2154145840f0742 0xb9c36b8531169a 0x2ccc40182ab1086 0x1fbc24c86d28743) (w 0x46c26685a10cde 0x7140e483010aae 0xe840be840f83e2 0x9c43708b51005a)) (q (w 0xb9c36b8531169a 0xaac59988031086 0xe84131840e8743 0x2ccc0168271169a) (w 0x14c436b880316a2 0xb9c37082ab1086 0x714222896a8743 0x2142207c53103a6))) (q (q (w 0x1116298817f02e6 0x7d403783a30b91 0x6c1364a578086 0x7d403d8a571593) (w 0x14c436b8559088a 0x2d7e28c8ad094af 0xe841818a570a62 0xb9c59988031086)) (q (w 0x282c53b4a578556 0xbf42078a5702e6 0x1b5c4018b330742 0xaac421853105ce) (w 0x212c3e3850a8743 0x13344a884b70892 0x155c36c84a501a2 0x5bc0bf807b028e)))) (q (q (q (w 0x215416a81d3038a 0x1b5c59f8b2902c6 0xbf415588430a62 0x1b4c24c86310f46) (w 0x46c5a8802d05ce 0x2ccc1d0828f0606 0x2e436740d19006 0x212c0db831f0bd2)) (q (w 0x12e425b81f30d9a 0x51c36c807b078a 0x35426684d902de 0x25442d682690042) (w 0x94c12382d116aa 0x1e8c068816502ce 0xb436984990c62 0x14c417386d716a2))) (q (q (w 0x46c17e82ab1086 0x2ccc1d0828f0606 0x2d3c40140d19006 0xc7c5a585e88893) (w 0x12e413586cf046a 0x5bc0be80d5088e 0x254403d81f1028e 0x1b642d48855038a)) (q (w 0x138c26c809d152e 0x18c43d18531099a 0x112406886d30932 0xb9c155884305fa) (w 0xc0c08d8b51005a 0x200c59983a1051e 0x138e2c285ac888f 0x9a40b788d7096d))))) (q (q (q (q (w 0x111c36c8253048e 0x1e8c27184cd09b2 0x34436984990c62 0xc0c17e811b0892) (w 0x2d4440183a1051e 0x346599802d05ce 0x16c4134817f1271 0xe8612982470b5a)) (q (w 0x9a456480950bd1 0x7d4021844784da 0x142e56586888893 0x15e22d4c17f15e1) (w 0x210a2bcc3d3093a 0xb5c54b45b18556 0x16a40b9825310ab 0xa3c4d085b10892))) (q (q (w 0x2ccc06882e71006 0x235e20c80be8893 0x16144a8857301aa 0x2b2404a8247047a) (w 0x129c0f6826d04d2 0x210c599828f0556 0x2b1434949398556 0x15ca22dc49908b6)) (q (w 0x6f411e800311ae 0x7bc04a8247038a 0x25442d480d504d2 0x8f614783031342) (w 0x2e41478a8304d1 0x235c0b980a291af 0x129c11e825305ce 0xc0c49c88430a6e)))) (q (q (q (w 0xaac0688449051e 0x2d02051cb331342 0x212c59b857d01aa 0x99425c84bb099a) (w 0x210c599828f02de 0x104c30e86030556 0xb417386cf014a 0x9a404a8a828973)) (q (w 0x28c367831f0972 0x1b642538939047a 0x14f436685370a76 0xc0c17382ab1086) (w 0x112459989a1051e 0x5cc5a440a381a2 0x28c136826b0b52 0xaac14787891086))) (q (q (w 0x28e599859701a2 0x200a11ec5a904d9 0x261427640a38146 0x1f443694449898a) (w 0x13342d0866f0fde 0x19fc36e86e10d32 0x55400f80651082 0x2d340d6816d046a)) (q (w 0x36414584490952 0xb9c136826f04e2 0x200c05180d1005a 0x7d402181f11666) (w 0x27c436944b98a76 0x170c18084750236 0x200c01685770afe 0x5b405182e70dc2))))))) (q (q (q (q (q (q (w 0x11240d681c50392 0x9c41458285152e 0x297c0aa8269012e 0x7c402184b90036) (w 0x2ccc173853b03ea 0x12e640180a301a2 0x235e1368a5904d1 0x12a425181ad169a)) (q (w 0x24e602181f103ea 0x235e02188d703e9 0x1b644c2cacf0da5 0x19fc36e86e10d32) (w 0x28c06882e700ca 0x282e06c827102aa 0x8d413780970af9 0x7c40fa88d71416))) (q (q (w 0x200c25c89390086 0xf5c18448d79666 0x53436785ef0822 0x17a40c7833d0172) (w 0xb94052801b0196 0x1b2c59982e3005a 0x63e00982e70daa 0x9bc184c2251119)) (q (w 0xde4180811b031e 0x19e425b84f709e6 0x177430b87a310d2 0x24442d086710cd2) (w 0x1b7c42586db099e 0x1b7437086990db2 0x344599802d05ce 0x36413888030146)))) (q (q (q (w 0x12e40d681c50392 0x7c40d381f50086 0xa2c1428a9711ae 0x111c4018b3305ce) (w 0x10c0fa8b3305ce 0xde643a8412831f 0x1e7a1ebc31f099e 0x1fb40a34447876e)) (q (w 0x21d61db86d28fdb 0x17442f982010a91 0x9ec28b863502b6 0x23fc23284990502) (w 0x19fc0a286d30d32 0x1afc16d802d05ca 0x21d408d84cf0daa 0x17dc141420185ce))) (q (q (w 0x90c063827b82b6 0x117c2d087ed03fa 0x15fc2e887af0b7e 0x18d431985130a2e) (w 0x1b4c22d84651282 0x1afc17182db005a 0xb9c36686dd0daa 0x2fa0fec0750236)) (q (w 0x7f410042818036 0x14dc36d880310ea 0x133c0c7853d0d9a 0x34436e80a30dc2) (w 0x63e17384b90db2 0xc04469828b10a9 0x2ccc173818f0606 0x4c424c418f9006))))) (q (q (q (q (w 0xb443a86d30263 0x1b7433787ef05b6 0x4c20fec2e701a2 0x1b4c17382db005a) (w 0x133c2d0866f0fde 0x5fc36c80d10dba 0x1b840168b33031e 0x202098c2e70146)) (q (w 0x19fc03381f3038e 0x4c41d986d30fa2 0x2a5c0fe86cd0a7a 0x200c06c82850d32) (w 0x168433787ef02e6 0x28c37084cf005a 0x5fc36c80d10dba 0xc0c1738b33031e))) (q (q (w 0x20640189171006 0x2d1c17e82d3152d 0x1ebc2d0813184e2 0x5cc01684990c66) (w 0x28c37084cf0236 0x2ccc0c7817f0db2 0x34436e808110ea 0x1b3436982e71006)) (q (w 0x123436841fd85ce 0x19c35983af08f2 0x12541d9867f0286 0xc643f7849911c6) (w 0xb9c2d087bf0cde 0x14f4267811b005a 0x5bc40186d30262 0x28c370808102e6)))) (q (q (q (w 0x2ccc0c7817f0db2 0x7f417380d10dba 0x17bc0a640818b62 0x34611582668147) (w 0x19fa098c4790fe9 0xb9c1df8803041e 0x1d820a6c5b10102 0xeec3b1418f8b66)) (q (w 0x1a42f441fd8d1a 0x1ac441420180d6 0x53436942838a7a 0x294431e414d85ce) (w 0x17a42748b370096 0x2e4191832d083e 0x15040fc8b3305ce 0x2044018209029a))) (q (q (w 0xb6e18c85b10a7a 0x9a2171c4cf0dc1 0x78410082e58456 0x8241018a97050a) (w 0x2ccc17380810b62 0x27c08843239006 0x11d43598699013a 0x24f408d81350276)) (q (w 0x285c16d86cf11f2 0xc8c1d783ad0632 0xb405282830da6 0x2a5c107867f029a) (w 0x20440182090406 0x4462d8853d05ce 0x5bc1258af10c79 0x15040fc826d04d6)))))) (q (q (q (q (q (w 0x2a5c1428a71029a 0xb9c04082090406 0xb6e59985b11006 0x44429e83af0632) (w 0x344100432d8b62 0xa14088832d03c2 0x16c41048203152e 0x200c59982e70102)) (q (w 0xdb41b28a8481a3 0x8ac18c85e90752 0x7840be82470496 0x1504136826b05b6) (w 0x8241018a97050a 0x200c59980810b62 0x11dc183411185ce 0x185c3f784110926))) (q (q (w 0x1b82183c6510cb2 0x1334196c4cf1352 0xc8418e83070a92 0x5340fc8b33005a) (w 0x80c54b86d50d7e 0x2042d888030412 0x123c367848d0da2 0x3443698111014a)) (q (w 0x26a2183c03505ce 0xb441e863d099a 0x2a5c0a6854103f2 0x20440182090406) (w 0x2ccc0bf86d902de 0x1b82190c2e70b62 0x152436f84cf1276 0x18d430b85d1140a)))) (q (q (q (w 0x2c434c87d10c62 0xc8418385e91432 0xb40be817f0db2 0x19fc0a681f91666) (w 0x8241018a97041e 0x1b4c04085b11006 0x123c367848d0da2 0x44405282e701a2)) (q (w 0x185c31888e2860f 0x1b7c17f8a050236 0xc1c134822d048e 0x1b443678111014a) (w 0x344246848f0da6 0xa14107867f005a 0x16c41048203152e 0x200c59982e70102))) (q (q (w 0x1acc04e82fe81a3 0x124c24c84790236 0x80c54b8285005a 0xb9c04085b10412) (w 0x1b62088c8031666 0xc1e18c831f1082 0xc1c20980a505b5 0x185c2e88549099a)) (q (w 0xb9c08886310c6a 0x2040fc8b33005a 0xbfa190c14d0b62 0xb6a1b2c7ef1262) (w 0xa1453886d9063e 0x16c41048203152e 0x200c59982e70102 0x2cc07785e885b7))))) (q (q (q (q (w 0x27404f810b0162 0x4ec23a86b30d32 0x23e449e811b026a 0x83c33f8b33005a) (w 0x200c1048203152e 0x29417380810b62 0x15241b28658813b 0xc1c36c84cd1026)) (q (w 0x1b4416d809d063e 0x5340fc802d0642 0x80c54b82850dae 0xb9c04085b10412) (w 0x1b6204ec8031666 0x15242668841065a 0x1a643e886350ba2 0x5340fc802d016e))) (q (q (w 0x80c54b820f0cfe 0xb9c04085b10412 0x1b8204fcb331006 0x42e26684cf0b5a) (w 0x110424580ef14f9 0x1a6436886b301ba 0x444425811b026a 0x1fbc25b84990fa2)) (q (w 0x152432886590f46 0x76c25285e90216 0x8ac124816f02fa 0x9b436c822d0496) (w 0x7e40168a7104d6 0x83c33f86d7029a 0x8241018a97050a 0x200c17380810b62)))) (q (q (q (w 0x8b40b640dd9666 0x5fc2628269112a 0x1b8426786d90a76 0x1642a484cd166e) (w 0x4ec31a8acb0ba2 0x1a6418c841f0fa2 0x2e405b809f0bd2 0x27436780dd0176)) (q (w 0x19fc0a681f9005a 0x80c54b8285041e 0xb9c04085b10412 0x1b3436988031666) (w 0x12da04ec2e701a2 0x185c3d184110af2 0x27c2a486cf0ca2 0x18f436c8319099e))) (q (q (w 0x9a4052816f02fe 0x7e4016822d04d6 0x2a5c142814d0a82 0x2042d882090406) (w 0x1b4c37088031666 0x15842cd40d185ce 0x1e8c3d78411096e 0x1b3c32886530c2e)) (q (w 0xc64267809f0a92 0x5bc0bf863d0db2 0x2040fc8b33005a 0x1b840a685410b62) (w 0x17a2077c0a505ce 0x2dc05983ef044e 0x44423a86990da2 0x53401684930fa2)))))))) (q (q (q (q (q (q (q (w 0xb9c3698b330cfe 0x150404e8867079a 0x16c40408803041e 0x8c44a85e8844f) (w 0x1b64224884102da 0x18d42e88549099e 0x3bc134822b044e 0xa140a681f90646)) (q (w 0x1b845998203152e 0x14f43698209166a 0x204401820f079a 0x1b7c2d8809d0a82) (w 0x1f0436840ef85ce 0x124c088884b08ea 0x19643d187ef096e 0xfbc26785490ca2))) (q (q (w 0x37436c816f0456 0x3bc538826d04d6 0xa140a681f9005a 0x2ccc1048203152e) (w 0xf3417386d30dc2 0x83c2a0809d10ce 0x3762d880811006 0x15fc0bf87cb0db1)) (q (w 0x37411680d104d2 0x5340fc802d0dc2 0x8241018a97050a 0x2ccc17380810b62) (w 0x16a4134402d9006 0x27a068c22d0b0e 0x354369844d083e 0x154c2c88b370692)))) (q (q (q (w 0x7840bf81db0b52 0xe8417f826b04d2 0xa142a0802d013a 0x16c41048203152e) (w 0x200c59982e70102 0x152431b8226813b 0x8ac11e85ad099a 0xb4068809d0496)) (q (w 0xa140a6854103f2 0x16c41048203152e 0x200c59982e70102 0x2c0068a72805b) (w 0x27610182091516 0x116204fc38f00ad 0xd6c27b40d186b6 0x224440140dd90d2))) (q (q (w 0xb9c04085b1005a 0xbdc1458a92805b 0x1b1c2988211050a 0x84458b4081805a) (w 0x4460da894c81df 0xae20a6c43b13e1 0x89e00281ab0fb2 0x11d416dc66b0b41)) (q (w 0x93c16e85c1099a 0x10ec01686c704e2 0x1eea173c0d90d32 0x3f41d985c10afe) (w 0x2bf40d181470ab6 0x14c415882e7054a 0xb436382710236 0x1a6454786e10876))))) (q (q (q (q (w 0x2514368432181b2 0x15fc2e084750906 0x156c36683b30f76 0x19fc0a3805900d6) (w 0xa9457e80370346 0x10ec1908877056e 0x89c4a683fd0dc2 0x9c408d8b5d000a)) (q (w 0x44436d80d90d32 0x2a3c108853105ee 0x43a01bc02d0d8e 0x14c0a383c312ea) (w 0x7d4291807b00de 0x65404885570ab6 0x6cc1528ae90346 0x2d7415c8877056e))) (q (q (w 0x51a029c0d90a62 0x7d4190807b01d6 0x68c0ca8aad0ab6 0x36401686c70a62) (w 0x2a4c52d82e68123 0xff437080530122 0xbdc08d85310422 0xdc01686c7151e)) (q (w 0xdc29289c4806f 0x10aa01bc5310422 0x259c5a6409187f6 0x8445ae8aef0606) (w 0x24c07b41118a62 0x444040803685cf 0x1b1c58b802d0d8e 0xa5201bc211005a)))) (q (q (q (w 0x14c41088b5d058a 0x9a40b981508103 0xb417b82d105aa 0xecc23a849a8223) (w 0x155c2ac810f099a 0x98c4628ad1038e 0x20c43a48271169a 0x8445ae81111342)) (q (w 0x23404a80930a62 0x2e439c84370236 0x44601680b10d42 0x2d3413181ad1189) (w 0x6b6298821116ba 0x4440d687e91061 0xb4049808105de 0x5fc3cf87408223))) (q (q (w 0x1ec1e281f50e6e 0x46c298802d0766 0x20c41698970835b 0x8440ec817304c6) (w 0x6b42ac8b5f0a62 0x1cf421b8111028e 0x1a8439c85310422 0x29404980b90102)) (q (w 0x2672040c02d0162 0x292a088c11906b6 0x36458b41ad81ca 0xada14ac211038f) (w 0x25404980ef05ee 0x103a040c081115e 0xc041748b4d051e 0x14c41088b5d0606)))))) (q (q (q (q (q (w 0x10c0d587f685a3 0xb45a68263118a 0x8442988aff16ba 0xb440408b4705ab) (w 0xd4401842e9806e 0x5cc16981508643 0xb43fb80430647 0x20c4108853115fe)) (q (w 0xdc168808105aa 0x84416a8b1705d2 0xb5601b82d10102 0xb5445781c70179) (w 0x14c41088aff0102 0x22ba040c03705a2 0xb144574295852a 0x29342418a2285ab))) (q (q (w 0x18c42bf88350b82 0x51c21d84990f76 0x1ccc2ad83b30e4a 0x20c41388ad50346) (w 0x194396871f05aa 0x23140fa81b500d6 0x8445ae816302ea 0x22bc168811b0a62)) (q (w 0xdc17582950d3e 0x21dc07e814682eb 0x1ee216ac24f0b82 0x19416a42e98772) (w 0x2b5415282d103ea 0x14c41088b5d044e 0x5d45238831052a 0xb5601b82eb115e)))) (q (q (q (w 0xf242e081ad1675 0x1cb45ae855b0766 0xc2c4d7432d85d6 0x51c19684eb0a9a) (w 0x2d74428811b0d6e 0x17521b2c2eb0e4a 0xee456584990966 0x1a1402e82e90876)) (q (w 0x1cb439283650286 0x7cc28981a7036a 0x7400b872b10a2 0xb4408d82d50302) (w 0x1ccc13880030d3e 0x89c56a82a5049e 0xa54298821116ba 0x22bc0ba8a471062))) (q (q (w 0x9d200bc03705d6 0x9d65ae855b13de 0x22a41d4848d06e9 0xc275854d0616) (w 0x156c13a879c85ab 0x940da885105aa 0x1ac0fa81f30302 0xa9412780170e3e)) (q (w 0x291c418822715aa 0x14c41088b5d02ea 0x22bc01b82d105d6 0xe4402a4017852a) (w 0x5d6033807e80ab 0x15641908055028e 0xa54168879d0ab6 0x5c0d985310422))))) (q (q (q (q (w 0x89e01b88af0356 0xa6411380eb00a5 0x2d74523800d1062 0xbac16885310422) (w 0x6cc57481ab006e 0x14a113c017115e 0xb0c0758831053a 0x6ac01b82d10422)) (q (w 0x5c45781b315d2 0x156c0d180ee84eb 0x84411382750f3a 0xdc14a82d10a62) (w 0x28841ee4227915e 0x19a407986230e46 0x1ccc21d85a110ee 0x9c40d1800d0532))) (q (q (w 0x1c9407784cd05d6 0x22bc298821116ba 0x5c57482950d3e 0xdc17586b70e3e) (w 0x3cc1f2847081df 0xf2439185b5062e 0x1c940a381ad065a 0x1adc396811b16ba)) (q (w 0x156c1c583b305d6 0xb141b988af0aae 0x3bc2ab855b0716 0xa5416885310422) (w 0x6cc57481ab0e5a 0x89c38f8017115e 0x14a0d6c03705d6 0x9d4418800d0532)))) (q (q (q (w 0x2ba40d682c301d6 0x8445ae81b30356 0xdc45782d10a62 0x10415c4053802e) (w 0x3ac4c341ad915e 0x22bc16181ad15d2 0x84429881f3002e 0x89e0338146835b)) (q (w 0x22bc13ac041130d 0x844298805303e6 0x290c26c808885ab 0x1bc03d855b01de) (w 0x7cc0d6822705aa 0x8443968053118a 0xdc16882eb0a62 0x14e00b8295115e))) (q (q (w 0x156c5248199148d 0xbac031807b15d2 0x231400b803705a2 0x22bc02981b503e6) (w 0x6b40a382110a62 0xb444578053036a 0x2d5200bc295006e 0x14945a640539656)) (q (w 0x5cc02984451062 0x5c4628b5d0102 0x29da029c2110a62 0x14c077c2c1057e) (w 0x8445ae88c502e6 0x99a029c0170a62 0x20c415680ef02e6 0x2d7402981ab169a))))))) (q (q (q (q (q (w 0x5c04085310422 0xb4191801680a7 0x6b64188b4700a6 0x6b45a6828f1575) (w 0x14c41088b5d02fe 0x7244b541ad802e 0x8445ae8b4d16c2 0x1ac3fb826d0a62)) (q (w 0x10c0fa88c5005a 0x2d4a113c2110a62 0x2b240de806f00f6 0x7d44628831038a) (w 0x89c10885310086 0x20400b8053035a 0x1cf20dec03705a2 0x133403d868705d2))) (q (q (w 0x1a840e485570ab2 0x6f413880d9169a 0xb43a482270e6e 0xdc168811b16ba) (w 0x231402980170102 0x84429881ad03ea 0x20400b81ad1266 0x14e10b8b2a806f)) (q (w 0x296c32b821d1645 0x205c029828f10b6 0x2c5a040c0371086 0xbb445d41ad851e) (w 0x87402981bd84a2 0xdc4218817035a 0x2fc20e85c880a7 0xafc17f80d50f5a)))) (q (q (q (w 0x8740c3852d00a6 0x844eb8b37035a 0xa3c040826b04d2 0x14e01b88171086) (w 0xf64040c2ed0bd1 0xa1442188590372 0x19cc15b41ad902e 0xafc0b38859038b)) (q (w 0x20604086e4844f 0x61c05f81ad044d 0x1eb4134802102ca 0xafc40b828504d6) (w 0x6b601b884314b6 0x6b40668b0f04ad 0x9a43d680210102 0xafc17f8a5b04d6))) (q (q (w 0xdc40b82851086 0x14c28c8aa2835b 0x146447a4251835a 0xb4610e88a6852b) (w 0x8cc15b80fd0529 0x210c40b82c304a2 0x2dc13542c3806e 0x85c10e81bc85ab)) (q (w 0x2020dec1ad006e 0xc86003800b001a 0x9442ac85891631 0x248428c85bf052a) (w 0xdc42181bd0586 0xa2c19042518a56 0x2d74128830312ce 0xdc40b88430a56))))) (q (q (q (q (w 0x2a5a128c1bd035a 0xc8e5ac82c385da 0x210c18189670516 0x6f40d68037102e) (w 0xdc1918816865b 0x14942ac4323835a 0xd941d9860886cb 0x9c408d870b0876)) (q (w 0x364176869d0e32 0x152c33b87ba86cb 0xbdc138811b0766 0x122444f4373865a) (w 0x1a0c311814311d2 0xc342d082e90cd2 0x157458d84cd0616 0xbdc138811b102e))) (q (q (w 0x10ec1b98ae102d2 0xd6c38580d90d3a 0x944389852f0e0a 0x6f4196832306ca) (w 0xbb438c87091086 0xc8c2928053006e 0x27c42bf89ca84a3 0x170a174c32d0236)) (q (w 0x10ec17484750a4a 0x1a6402986e10da6 0x36417b832304a2 0x22ea128c32d04e2) (w 0x210c12889cd0586 0x9460de81ad006e 0x944161c28b162d 0x6f401b88171086)))) (w 0x1b64176871084a3 0x5d3 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,2268352339660451890939053325606752926706107784534572679193),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(11,132504104648879),(22,59),(25,41376724596111582761792540675497115783),(27,16174817455),(33,1071953480082833547),(41,16712081601),(42,1067447680156934282),(45,113259361722383),(47,279805581965369832402776670225),(48,12322888959833724805134),(56,113261375783055),(57,117659959230615),(64,95667310641286),(68,74960522101592658407694488),(71,121508115734677),(72,9039904513996642492566),(78,71939498851661743459262606),(79,995390086119030925),(81,14462490573459618586630),(85,1053963822531436699),(96,1058466322915647686),(97,9187568539678377894089),(104,12765628834200420999194),(108,1515673),(109,702614870398582801),(110,15237492543926395592746),(112,1062978716488294539),(115,1067447679351627914),(119,589328374592853540312551121064),(127,4340945744509329376183600873127950),(133,9002839832431151603742),(136,2170443156859309796560849382588430),(148,9664208929),(152,29319808829433623911571482),(159,8486321995566612815926),(166,36574286124867378299011097),(168,837768498281513018),(169,91819019944070),(170,94018043199622),(171,98416089710726),(172,124804368777350),(173,14499591230488700059682),(174,92918531571846),(175,95117554827398),(176,99515601338502),(182,16242262243),(184,2028384577127457100133599765872650),(186,62871780364736984255660168),(194,71939609680754869359984774),(195,1035923583082487942),(196,1035927981128999046),(199,8560262133286209257536),(212,932347939015483531),(214,16174817461),(221,1053937981860438154),(222,16174817457),(226,70729097265498520043225259),(227,106115422879897),(253,34156139337730740969537553),(254,927820695659610193),(256,932341339932188702),(275,70729281732942006387622062),(284,1121529913650462902),(285,1089971177462849682),(286,75264635363083714307678358),(288,999917328870269063),(296,16175022273),(313,1116976274834137143),(314,869297543829381259),(317,2028399433919380983149711151349784),(320,963853893275631759),(321,8191291231260732743815),(330,1085496717578084539),(331,102266795638815),(337,1116998273120780440),(339,1116994424628682904),(353,869297544702066857),(360,1085473625686335657),(362,968375087236792473),(365,36573843403009611417452576),(366,4949504700514540571917090829828126),(369,1116954837042126878),(370,828762948898177171),(371,981870491076845706),(372,15436464230),(386,2332724719933924086383570313297926),(387,70124449834157238676676638),(388,13651653567423234072674),(393,8781708650907428405454),(394,999919528095219866),(400,1026919682765324456),(401,1085473625484918952),(403,8523422700980582056135),(406,16174817440),(413,279798327856874156190974746638),(415,36573806428446221117038606),(423,1121528810917167134),(426,589316285113278448538689577094),(430,1071983718934585510),(432,2028463814962558657141726528421898),(436,8818512056613516525702),(444,36573843362474464784089110),(448,4827792908710909820252891741536394),(460,287236849679589296934451019855),(467,1121530462063894697),(468,936862535504150670),(469,1085495067505451184),(474,869297544769216672),(478,13577312604388663763017),(480,851282596369686674),(486,131955422773392),(487,529874911100267618438054412318),(490,842273746773524627),(491,299615645461891783585207615510),(494,104576031414278396255133725),(495,2170475350252355925755882562535503),(497,8966135555399117086874),(510,1121502422503882782),(516,34760233285634986286137366),(525,71939646596776410830545111),(542,503655790483248870269828867021752469610546),(543,1121521666105204940),(544,1026940026482163865),(546,614091105974070521880817033383),(547,279805582297415733729370046486),(548,74962256325246109491724454),(553,106115221594272),(557,106394327491063442544721952),(559,13577312602188029493265),(562,34156139369260888915304480),(565,1067475172176052429),(574,247616118703174372530829410332),(593,15705358563),(594,16242229475),(595,16040878255),(616,1589814654229102662),(617,1099010266178748588),(625,136905507012792),(627,1117024664621465768),(628,1080992019110232232),(630,1117024664621220008),(645,3894579199952133019351631326871566),(653,569519521424225365398324953222),(660,1080994218401956012),(680,8191345281055680061597),(696,1071984816164249742),(701,8892357580805304320145),(714,1117027414004367540),(741,2028448957264014187361744988487686),(742,3481873),(743,15089887040847405711394),(744,3481969),(745,3547423),(747,73753330280427306270163115),(748,3547409),(749,133055739748507),(750,3547417),(751,1121530462130856117),(754,1058448728514674830),(755,8892389111500656754889),(756,80273610948638),(757,2028448957264014187371642338213922),(758,8781582527024694870155),(760,1035908187906162790),(762,284757342233196325944452268046),(764,3547457),(765,1080944184179867760),(766,136355885244595),(767,1116972981198831736),(768,130307833077937),(769,3481959),(770,15052993570294320398402),(771,8929296118144344219787),(773,3023183),(776,3481935),(777,2974031),(779,3383639),(781,284755528881373903497283764246),(783,3514711),(785,3383643),(786,3416411),(788,1562792506373488654),(789,3514715),(790,67103316034432798030946439),(791,27808651518889292021841934),(796,8191340772507713495179),(800,3449191),(801,824256599686439062),(803,1094503917571219657),(804,3416427),(806,3481963),(807,1089988771796639923),(810,864790096045736000),(811,1026919683100868776),(814,1860050425496748082),(815,3039591),(816,3449203),(819,8892402621749313249456),(822,1040449725382910154),(826,1035943925054292115),(828,3383667),(832,981878737481195666),(845,684627416971264024),(855,1117024659184681049),(856,136353804386393),(864,65893393987040003142942866),(884,7121262966551994556588),(885,15839232093),(887,864771402066083904),(888,927821796849270862),(889,963869287847886934),(890,80273610948704),(891,8633918497494601515146),(892,614091106047866530116069335240),(893,133605831188693),(895,12483674158),(896,1573038),(951,869297544836251801),(961,589330189051624733917454647434),(964,15369437304),(972,1094495120471548102),(973,594280739987744637580659474462),(974,8892272009660383592600),(975,255044967790932805512935505942),(976,1612398074985767010),(977,3383655),(978,1117019161626460249),(979,69518842983037269615321177),(980,16643981377),(981,783720353071489158),(982,846779546229465235),(983,3449209),(984,3088753),(985,1697919188905623600),(986,1044952773643403353),(987,13577312604388730871887),(989,36574286124865180886564896),(990,13872496542763753201752),(991,36573843430029008950460454),(993,614090803816416130059610947782),(994,8966117539901095993546),(995,1026940026280878283),(996,1103503419372044444),(998,828762948495417479),(999,1094478076094898346),(1000,12987016787981636935697),(1001,1573046),(1002,68916963040788673358667911),(1003,1094477525801844870),(1004,8892118868581959295122),(1005,36574175493949131160223792),(1006,589330189235921020824535269543),(1007,29319698112943136232964110),(1008,16375980203),(1009,8523422704279586791623),(1010,8781695141208057634991),(1011,284755528844466903997535723546),(1012,103914385440826),(1013,963850593868234838),(1015,3514721),(1016,1085473625417785504),(1017,6936818041062713122950),(1020,999917328870465671),(1021,1076465869292830766),(1022,3449175),(1023,2089306092920087586909012038434833),(1024,36574286084332233813327894),(1026,819735405792378934),(1027,16175128798),(1028,8486321992267675230262),(1029,106114617548960),(1030,125359158419656),(1031,1117010367546597430),(1032,2892119),(1034,1876156),(1035,1491118),(1036,8228094636420488282251),(1037,869289846577012881),(1038,136905506881720),(1039,869297544769192109),(1040,106115422896282),(1041,103366643826827),(1042,106115422945440),(1043,6899852479376994861102),(1044,824241204979908742),(1045,8781708627814328426662),(1046,1062978718233223343),(1047,14899863727),(1048,1085473625686343855),(1049,136905506963634),(1050,3383631),(1051,34155733468823776722681870),(1052,29319698112943135964528654),(1053,2744607),(1054,31435871735624143372337174),(1055,7933045821979957477511),(1056,1044962120432017583),(1057,1523886),(1058,529900599740840194487313678350),(1059,1040432130981970062),(1060,62568368273160669619503134),(1061,1089999759597133854),(1062,16309330130),(1063,119861331779735),(1065,16175055023),(1067,846779546565255338),(1068,869297544702107818),(1069,16711983288),(1070,842274297670213779),(1071,1085498366644265136),(1072,12886081569),(1073,1117010367009726510),(1074,1071985917487980717),(1076,3383659),(1077,8080516165936191045776),(1078,279807093823638639888784769041),(1079,70730351788228314701971594),(1080,846779546565034131),(1081,3039601),(1082,62127843434526),(1083,102816753819802),(1084,13872496542212319518776),(1085,3416435),(1086,36574286205938771480215602),(1087,589328980125787104889837568134),(1088,869297544769151147),(1090,1071985919098314891),(1091,1071985919098216587),(1092,13872496541113814548536),(1093,1666466560019808306),(1094,13651653567418938966066),(1095,1117027414004408500),(1097,14765433011),(1098,1058442130840731787),(1099,14765490293),(1100,8191345281055680061587),(1101,1071960626908471438),(1102,932341341543014542),(1104,134155184119989),(1105,13872798286687297536056),(1106,1103514963975757970),(1109,100616656593031),(1110,9150688575525389566132),(1111,1523894),(1112,134155184119995),(1113,71939646493174924548374592),(1114,9150449786876590481433),(1115,1094495120404332698),(1116,1026942225639637192),(1117,810743601982406702),(1118,7084297404314104045593),(1119,41210997066852412905024768521708699798),(1120,9150449853405299318936),(1121,13872496542762007986201),(1122,1085464278964977830),(1123,9002983991055238496320),(1124,7084382990303103352984),(1125,75264635363109006095352008),(1126,29319808793404826892607514),(1127,69519986937908557633470598),(1128,8486326530506415587462),(1130,74960522106096258303393944),(1132,1094477526070509718),(1133,1094477526070542490),(1134,869297544030929050),(1135,1117025764334338265),(1136,977398780709625990),(1137,12987016787981636993041),(1138,1099011914909311159),(1139,8966117539351138853014),(1141,136905573990569),(1142,999919527894032538),(1143,1094498968359362743),(1144,828762948898046099),(1145,70730351792736862400528588),(1146,129757137608891),(1147,109412682498185),(1148,29319698144468883111936022),(1149,106115221397657),(1150,134702725243050),(1151,299615645461932312132019552281),(1152,29319845736440270149648410),(1153,29319698112943136233275424),(1154,12987052816778924392473),(1155,1035925232752582790),(1156,133602676686894),(1157,7932924206094562181166),(1158,869297544769020057),(1159,15772401871),(1160,36574175471427834488602680),(1161,1697919189174255696),(1162,999917878962176135),(1164,70428415494743934782554318),(1165,569519823360496332880223518854),(1166,8486331036855090659496),(1167,98417968562207),(1168,1548462),(1169,13208413754460270772294),(1170,824256049930616982),(1171,869295345343209638),(1172,9187550532427432263849),(1173,8781695141208057634985),(1174,9187550532427431993513),(1175,71939646596776410226475208),(1178,136905506963666),(1179,136905507045596),(1183,6420115518126182506542),(1184,36574286156395326617550880),(1185,16175161566),(1187,240188175867049786649616834577),(1188,71939794188743398680805580),(1189,1612380482799722594),(1190,8781496958631842013354),(1191,101167352135815),(1192,1121530462130938039),(1193,828762948696940713),(1194,8966117537150907105427),(1195,15772475614),(1196,7932924193449306013726),(1197,968374537145409671),(1198,8855306452925152616608),(1199,106115489013809),(1200,8781442908838840983698),(1201,284758853980834210783664201807),(1202,72542670448848202592682128),(1204,13208337187768711700559),(1206,3039579),(1207,999917328870326343),(1209,12766097217358431739983),(1210,125359158263965),(1211,133605830910133),(1212,1085498367919333552),(1213,73450951463264434129682638),(1214,133605831139541),(1215,133605830860978),(1216,133605830877365),(1217,534854176828931903333271257224),(1218,36574175471404740851736593),(1219,106115422830746),(1220,986391685037965469),(1221,8929066404872709161106),(1222,846779545692643467),(1223,1058449279075721355),(1224,73148203431966121018425546),(1225,103367400792108542938767439),(1226,1058449279075852442),(1227,1058452027854921882),(1228,579423041886100374585972310154),(1229,1094477526137757862),(1231,1508768004824498224),(1232,1121502422705299632),(1233,8929061901822569136274),(1234,1121521666105114777),(1235,1121523865061171353),(1236,136904768413877),(1237,129207381745837),(1238,136903963140277),(1240,15973703895),(1241,8929070911221921120426),(1242,133056947904739),(1243,842273747780214938),(1244,1121523865061089449),(1245,1121523315305275561),(1246,601707171482019217629267410998),(1247,3914970574576588225931615683215390),(1248,9187573048775831920855),(1249,2170460493158237499332609477705757),(1251,1094478076094898330),(1252,75264598451599862023159995),(1253,134156593365165),(1254,869297544769175725),(1255,1080992019110232241),(1256,136904768422005),(1257,1058466323519676623),(1258,1121528264047395029),(1260,134156190711981),(1261,15503966415),(1262,12987016787981905403921),(1263,34156139337730741036646417),(1264,34156139337732942207516704),(1265,995415378108162204),(1266,106115422896298),(1267,1121502422705299616),(1268,1026942225639629000),(1269,8966117537701804040339),(1270,133604757094517),(1272,36574286124867380446691360),(1273,599230082440861471039386992786),(1274,15973671119),(1275,3039575),(1276,1666466560019677234),(1277,15973703887),(1278,1067478470241165512),(1279,1080994218402029740),(1280,1589832797848731696),(1281,34155991763778151360233489),(1282,12618090910408166268950),(1283,8966104026902922125513),(1284,136903694680245),(1286,133605428265141),(1287,1121523865061171369),(1288,134153036505261),(1289,129755325620317),(1290,8855234388183685062800),(1292,116009685147786),(1293,846779546028163211),(1294,9150404751430072582169),(1295,1058448728716075162),(1298,100067639132328),(1299,120409073991837),(1300,29319808829438021958082586),(1301,133605831155925),(1302,8781442908838773792903),(1303,1058449279075868826),(1304,8929296117594790117546),(1305,1094503917571219669),(1306,8892402596458196713614),(1307,8781695141208057569449),(1308,70424393500982588605923350),(1309,1094478076094881962),(1310,71939757254718455763255434),(1311,100059182276633),(1312,106114214731921),(1314,1040428282691272873),(1316,103366643761299),(1319,869296444452053046),(1321,1121529913046163639),(1322,1103503417291391130),(1326,68916963058809119987417238),(1327,98416425255046),(1328,8966135548799832473746),(1329,69521425950599287017750671),(1330,69521425950599287017750662),(1331,1094498968963571890),(1332,1094498968963571893),(1333,1080994218401956011),(1334,73450582456316567458594962),(1335,66526426415129),(1336,1040432681274695830),(1338,1098998170074448028),(1339,71939498793112749145948328),(1340,129754990026931),(1341,1049460773398061206),(1343,1071983720074961031),(1344,4908892835657731691631724427624587),(1347,8929296117045101379750),(1348,106115422330973),(1350,68915892971992665942253714),(1351,1491040),(1352,8781496958631842013357),(1353,589316285113255926692261986334),(1354,8191327261708562120734),(1355,98967590600734),(1356,299616249703458678613349761050),(1357,8818534579561804955823),(1358,1121502422637977753),(1359,1661872248267030542),(1360,1117025764266959021),(1361,1117025764334076084),(1362,8191340768108123209875),(1363,8486466149785069477952),(1364,102816753819818),(1365,74051171081433012991623218),(1366,1071958427885191337),(1367,58035339234529919429312576),(1368,1860043827621675046),(1369,8929066404873380405418),(1370,9003087596936681054346),(1371,15369715868),(1372,32342344752912628822712334),(1373,1117025214175502509),(1374,106115154485424),(1375,1089998668676251814),(1376,15772401839),(1377,833262149740863630),(1378,1080977166776803345),(1379,6752310054184538947718),(1380,828762947891355783),(1381,29319698108434585984573454),(1382,15503966383),(1383,36574175471427282584936465),(1385,12322906976431257542670),(1387,71032730812578761746538634),(1388,1058473471284658342),(1389,73146948904731627220058258),(1390,846779545893945483),(1391,1562812850090164274),(1392,16175194339),(1393,136905507045564),(1394,72542485994924312565768364),(1395,102816485359786),(1396,100065357152390),(1397,8781708649256550097071),(1398,16107618416),(1399,12550848672),(1400,9187577558973266985127),(1401,8855491101059899105452),(1402,36574175493945280184918033),(1403,67103352950441142543122578),(1404,788223404620783751),(1405,8781690634856295686279),(1406,589315982623528591052822945822),(1407,1071953480082710663),(1408,67404403669590202182320266),(1409,1085466478122491934),(1410,8744815139666842198046),(1411,1094477526070567082),(1412,869298094457921712),(1413,13208904641871515795486),(1414,9039990064794825138206),(1415,134702725243019),(1416,1067475718978773158),(1417,12987016787981905813536),(1418,13577348635934797389872),(1419,106115422945456),(1422,136905036882101),(1423,62127843033105),(1424,4827778044664619290737872855204008),(1425,1121502422638133417),(1426,15772377295),(1427,1089999768119959582),(1428,8929061902373466046630),(1429,9187347846252058771629),(1430,1121502422369714342),(1431,1076488417939357864),(1432,9150404799260976144438),(1435,1121523865061171383),(1436,83571004612638),(1438,869295345141883040),(1441,1670892643272114214),(1442,1094503367748239538),(1443,106115221545133),(1446,589328374592835523715018383532),(1451,71939757268233653497479372),(1452,7121276478999942758446),(1453,599232499111751435999570624679)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1872411,get4 s1872411 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1872411 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x210a1b2c4350da5 0xdc0de8373962e 0xecc4f683ce86eb 0x17242ac848b08ce) (w 0x11842e1438f8466 0x7241c78ae111de 0x9c411982b7056a 0x22b44e5438f8dc2)) (q (w 0x6b41c783918a4a 0x210c128811b037a 0xa2c191832d05ee 0xdd40298037102e) (w 0x6f60e482b4835b 0x6b617681ad0da5 0xe3e23a857f13e1 0x1c2c21d85c31396))) (q (q (w 0xcb417b82710236 0x1c6440b828b0646 0xdc0d6869d00a6 0xc8c292837501b2) (w 0xdc40b83750516 0x12a42538b4c806f 0x7bc12f82b480a7 0x562191c041035b)) (q (w 0x12a4003800b001a 0xdd61148656865b 0x27321d0c00d02a5 0x76c17e43ad8406) (w 0x15121e1c2bf10b2 0x127c267856510e6 0x1acc17586b6878b 0x1b4417587228793)))) (q (q (q (w 0xf6610482fc879f 0x12407b43e5853a 0x1b321fdca490572 0x25a2207c71f05d6) (w 0x11de36786d91096 0x22bc51281ab1365 0xbac395449b902e 0x133c2ce44b38db2)) (q (w 0x3cc55282b68973 0x14b621c83d689d7 0x1b843678277015a 0xdc57686990d8a) (w 0x14dc4a642778fa6 0xefc4f0452f836a 0x1b6c175872c8a97 0x2bb41db8a8e8a9b))) (q (q (w 0x15ca2a9c7d3006e 0xf9c48a455987ce 0xafc10d8a968abb 0x19fc17f83030582) (w 0x4dc364811b026a 0x15861b78638826b 0x15e642e87cd0bd1 0xdd22c3c8470949)) (q (w 0x162615d82b90596 0xb1e16382290565 0x143e28689b50a1d 0x164610a821b06e9) (w 0x2b642d4c02304d9 0x166c36c84cd0306 0x8413545b18f7a 0x9aa2eac2331336))))) (q (q (q (q (w 0x17be010817906ea 0x211c00d80450bd1 0x142458384a514e2 0x1b1c0da8b05105a) (w 0x9a22f9c537005a 0x1b5c54b83750512 0x132c416816c8bef 0xe741cd831906a6)) (q (w 0x7c40fb81cf00b2 0x1b72304c53b0356 0x2c0a31bc03710ea 0x13642ad85ad0512) (w 0x1c0429d88750dba 0xd5231bc3b30c6e 0x6ac42384c9003e 0x18221aac17f0a76))) (q (q (w 0x7e431b845f0c16 0x72c3e782050cfe 0x6ac0bf853b03e2 0xaca304c02d0d8e) (w 0x80411883d50126 0x133430486cd0567 0x2c0c0e586dd06aa 0x14ec0bf884703e2)) (q (w 0xa4c1448a970356 0xaca304c02d0d8e 0x14f40f881f70396 0xe6436742b38356) (w 0x169c22e842d0da2 0x16fc2e485db0afe 0x9b406c82a90b86 0x1bc36d801b003e)))) (q (q (q (w 0x1f3c36f80410a12 0xe66366867f0776 0x58c0b381f70572 0x1c0231bc1ab0566) (w 0x17a231ec0371606 0x6c049866b8082 0xb4363826f0576 0x194433c888c8ce7)) (q (w 0x1fbc24b86d28cef 0x11d42bf85650cca 0x1a6409c85c30b7e 0x127c11286c901b2) (w 0x1b4a372c3bb0dbe 0x10cc33287ef0926 0x11d42bf85b30aca 0x133c2e185bf0dc2))) (q (q (w 0x127c36e8549099a 0x1b9433b84938db6 0x1b34112849f0776 0x14f415a86db0db2) (w 0x73c0fc85370a76 0x19fc0b3863d0dba 0x1f4c3e786df040a 0x1b1c0e581ab0406)) (q (w 0x4a45894677805a 0x15fc2e284750da6 0xc2415a41298aca 0x6ac3e786df1096) (w 0xb436387d30e02 0x129428481cf0cf2 0x1f4c38081ab0f9e 0x73c258802d0d8e)))))) (q (q (q (q (q (w 0x1b3a184c7010cee 0xe742f4831f0c5a 0x17161ca80590082 0x5bc57882e3096d) (w 0xf4c2e281ef035a 0x8942b285690afe 0xad415c8a491096 0x12c42a085c70a6e)) (q (w 0xb436387cf0dbe 0x1e8c33c83091526 0xeec0b18167106a 0x1b1c38081ab0fa6) (w 0x1b9424942e3805a 0x7ac0f68673044a 0x1b7c2a385130a82 0x1f4c29b86db14a6))) (q (q (w 0x133c3708701094e 0xeec36481ff0a92 0x4a20f5c02d0d8e 0x194432c86790fde) (w 0x4a636e86c90926 0x19442e086791115 0x144c2948547071a 0x2a5c1dd819b0252)) (q (w 0x1b7c42582250452 0xad433b86d90d9a 0x14ec29e86dd0f9e 0x1b1c298853703be) (w 0x1c043e98075005a 0x212c2b2407583f2 0x24b413486d9044a 0xe342e0857f0b2a)))) (q (q (q (w 0x5940b685290622 0x1b1c4cd86df02c6 0x21045184129805a 0xe741cd831906a6) (w 0x4a40da85e500b2 0x151c32888350cf2 0x67c03a81f90776 0x1f4c0cd81731336)) (q (w 0x83436e802d0d8e 0x8020f6c5130e02 0x1b1c0da85e51492 0x2c7c2a34309805a) (w 0x4a433185d10927 0x7e40f686cd0612 0x1f4c0cd817300ea 0x144c380820d0dba))) (q (q (w 0x4a6118826880eb 0x131453f81a302ba 0x25457f85e883db 0x2002184c26d04d2) (w 0x1b8442084390632 0x128c54b82930346 0x15dc2be88770afe 0x2e404b80930d9e)) (q (w 0x23640528aff0bd2 0x6ac0da87d30466 0xb436387010366 0x171606c869904e2) (w 0x294367843906f1 0x17dc1ea80b90dc2 0x7b426685e90632 0x1b1c2628a7f0996))))) (q (q (q (q (w 0x36434c8271005a 0x17a4049887683db 0x2a5c1ba826f15fe 0x1f4c0d581b30dae) (w 0xde6380802d0d8e 0x144c26785570db9 0x193433484f30b42 0x18b6370861d0c2e)) (q (w 0xc1c36889fb0d99 0x10e43168413140a 0xf5405c80a50d9e 0x1a6413886db034e) (w 0x1b6442586df01b2 0x6cc0fa816d03da 0x1b1c0da87d30356 0x1b842e28701005a))) (q (q (w 0x1b4a209c3790346 0x1c043e983071596 0xc143ef43078d9a 0x122c36986d10772) (w 0x1b5435f83d30862 0x19a445184f2860b 0x15a433186790c9a 0x19fc19f8139060a)) (q (w 0x80400f80650d9a 0x7d411282ad00b2 0x4457f817d12b6 0x6cc0d386c90bd2) (w 0xb436381b50db6 0x36434c82710e02 0x13aa008c7d30dc2 0xd4c1ad86d10916)))) (q (q (q (w 0x1b72182c02d0d8e 0x1b1c2d084cf05ba 0x1b8406c8271005a 0x123c1d8433f849e) (w 0xc641a983050d9a 0x1e8c43484bb09ee 0x2a5c126833f0cd2 0x104c0b7817303ce)) (q (w 0x6ac0d380110462 0xb436381b50db6 0x1b62182c7d30e02 0x5b43e983050fca) (w 0xb436381b50abe 0x1e8c58543058e02 0xde4334816f02fe 0x1f4c26681a30b42))) (q (q (w 0x13ae37082710e02 0x2a5c251824f0ae9 0x8cc2e2817302fe 0x1c040d581b50fa6) (w 0xc122e2c02d0d8e 0x5cc54b828909d6 0x5fc36c884b0356 0xb436381b50fa6)) (q (w 0x1b84537855f0e02 0x6ac0b98a970512 0x1a64380802d0d8e 0x42182c7d301b2) (w 0x1a64370841314de 0x7b436c884b01b2 0x6cc182816d03ea 0x1b1c0da87d30356))))))) (q (q (q (q (q (q (w 0x462af8701005a 0x440f6c2930bed 0x1c040d587d3060a 0x1b1a008c02d0d8e) (w 0xc1a0f6c02d03da 0x80457e867f0272 0x104c21c81650346 0x1640f686e106f2)) (q (w 0x6ac3e986c903ea 0xb436380d90d32 0xc1600886cf0e02 0x133c28984450db9) (w 0x1e8c43484b709e6 0x10e4275833f0cd2 0x1b64144884b0dc2 0x5cc0bf825f152e))) (q (q (w 0x1f4c36b830502de 0x6d436d81ab034e 0x1a64380802d0d8e 0x44367855f01b2) (w 0xc160b38af28023 0x11d4369843b05b5 0x46c43e857f0b82 0x212c55181cf0602)) (q (w 0x5b422486d9099e 0x1b7406c869904e2 0x1b7c14786e1006e 0xad412f82250f9e) (w 0x1b1c1428a970582 0x1f3c1478aa1005a 0x1b1c1428a970582 0x15fc3f042db805a)))) (q (q (q (w 0x1b8459c82710b3e 0x1b4a183c0d9051e 0x23d423a8379892a 0x19bc3f783010236) (w 0x70c0e48b39060e 0xa3c37080d905b6 0x1b1c1428a970582 0x53436942db805a)) (q (w 0xc042bf811b060f 0x9c40e181af156a 0xa3c37080d90d32 0x104e01686c70582) (w 0x13ae2fe85db0b81 0x10ac21883431171 0xc5c19584c68bef 0x17a426684cf0db2))) (q (q (w 0x1ebc07a847f0b42 0x125454c86330da2 0x17dc36784390da6 0x1a6413886d70b82) (w 0x1b8401b86dd01b2 0x5b436f8a490b8e 0x149c130825f01c6 0x2a8c0e783010236)) (q (w 0x1f3c46e82b509d6 0x2a5c16082db0826 0xa3c01686c7050a 0xcac2bf83068657) (w 0x2a8c0e783010236 0x1a6413884130f9e 0xb0414786e101b2 0xb43638285152e))))) (q (q (q (q (w 0x1f3c550430785b6 0x23ca195c2c10362 0x212c36886d90a72 0x19e42b3856507b6) (w 0x1b3c21c859f0cd2 0x89413084eb0856 0x237415a86df111e 0x149c0e4857f0f9e)) (q (w 0xc1c23a88f50b82 0x36434c82710656 0x2a5c160828f0dc2 0x171c01686c7050a) (w 0x19cc0f742db85b6 0xd542d28608860f 0x1b7a195c02d0d8e 0x7a4008c5c50022))) (q (q (w 0x1c0415a826f03b6 0xd5601686c705b6 0x73c10283990db9 0x8a454981f70c7a) (w 0xdd40d582b90566 0xb436387010dae 0x104e1668a968733 0xb8c32845a5849a)) (q (w 0x17a4032867f03d6 0x19dc36e81ad0646 0x1b6425283990a62 0x6ac19586cd0572) (w 0x97c1ba82a90566 0x1b5c11982290462 0x169416d870101b2 0x16fa0f5c02d0d8e)))) (q (q (q (w 0xb436382dd0a9e 0x3ec1fa847c8567 0x2814208849506fa 0x1fbc47f82f30192) (w 0x19bc2fc85dd0c2e 0xcfc18e86710cd2 0x1b6442584e71222 0x1b2c36f816d0996)) (q (w 0x1b8421c82710daa 0x2a5c369813d0dba 0x210207dc0d90d32 0x15dc25183d31472) (w 0x7e415980fb12fe 0x2ad436781f50872 0x256c00d80230dc2 0x2a5c2f481ed049e))) (q (q (w 0x6d404980a504c6 0xadc1aa81ab0366 0x1c042d281eb056a 0xb436382db0d92) (w 0x3ee06c869904e2 0x66c0ca801103e1 0x4607d828b0e02 0x256c0f5c52d0d9d)) (q (w 0x9bc04980a50bd2 0x9c401686c7056e 0x1b840ca80d90d32 0x1b6429886dd0526) (w 0x4429e86cd0a76 0x7b607d828b0e02 0x1b7c4258aab1569 0x6cc0f682250466)))))) (q (q (q (q (q (w 0x14dc138802d0d8e 0x1b8429d86d9099e 0x4429886dd0526 0x7b607d828b0e02) (w 0x14a443e838d112d 0x2a8c36f884b044a 0x1b1c0f687cf056a 0x58c0b28271005a)) (q (w 0x14ec36c84cf0a6e 0x14c436e82930dc2 0x3ec14587010022 0xd6c531879a83db) (w 0xe1423786d107e2 0x144c29485bb0622 0x1b6426786cd0db6 0x2442159c6dd0dc2))) (q (q (w 0x1b4a16dc439063e 0x15a433287ef1626 0xb6c3678a6307a6 0x15fc15985bd08ea) (w 0x1b7c425812f10fa 0x8c413082af0d66 0x7bc16782250466 0x9c401686c7060e)) (q (w 0x6540b180d90d32 0x14dc2e386c90336 0x1b64267853d0d9a 0x1b7414986e10a76) (w 0xa2c38080110a62 0x2562159c1ed01f6 0x9bc05281eb12b6 0x7b415981b3055a)))) (q (q (q (w 0x14f436e86d90d9a 0x1b8400885310a76 0x65414582930e02 0x9c401686c701f6) (w 0x19fa008c0d90d32 0x7d45478067159e 0x9c413b840f0a7a 0x5c57680d90d32)) (q (w 0x1f4c57782fb102e 0x1b8401686c70022 0x93c53585be81f7 0x68c27682a50616) (w 0x21142a9840e83d7 0x7d418c83a500b2 0x1b6429d84c90b92 0x1b1405682fb01f6))) (q (q (w 0x1b3c34c86e10872 0x6d40d583fd03d6 0x205c00b8aef05ee 0x1b1c06c80110fa6) (w 0x2bcc15241ed805a 0x6d41fe81ed032a 0x205c00b80d90356 0x443e98aef05ee)) (q (w 0xfb20f6c02d0d8e 0x17042b986fb08c2 0xa945498585094e 0x291407d84b284ef) (w 0x8ec13b8195053a 0x2aa415c82b51492 0xbec40b80d903da 0x443e98aef05ee))))) (q (q (q (q (w 0x2a3a07dc02d0d8e 0x12cc207855311fe 0x9c40f8853b0a7a 0x46c40b801715da) (w 0x7b63e98aef05f6 0x46c23a814d151d 0x1ebc59c859e829b 0xf3c1ad84f50c96)) (q (w 0xe1445b883f081e 0x23d428985290716 0x9c456d8ae9029a 0x1b6c07d80d90d32) (w 0x2bbc17b84d30afe 0x443e98817002e 0x16520a6c02d0d8e 0x9de2698aa313fe))) (q (q (w 0xac42fe82370299 0x134c0d981a70dc2 0xbdc06c82a7036a 0x1f4c40b801715de) (w 0x53601686c70022 0x128c25383330991 0x10ec1df87ba8567 0x50c33f8a8f05bb)) (q (w 0x2bb406c869904e2 0x46c3e98817002e 0xb4363801115de 0x3dc1598a66860f) (w 0x103a18ec81715d2 0x12742478a8f1386 0xf3c2be85c91672 0x24c079809b06d2)))) (q (q (q (w 0x53415b831d000a 0x1b6c0d981a70236 0x15fc18383c903d6 0x3ec0f681b509a6) (w 0xbdc06c82a70d32 0x1f4c40b801715de 0x44370802d0d8e 0x5341278276829b)) (q (w 0xa9c0f681b509a6 0x5c06c86990dc2 0x1b1c57782f7102e 0x53600887d3005a) (w 0x156402080fd01ed 0x129c52481ef0b82 0x2a4c0d588dd0b0a 0xa7414c83fd0936))) (q (q (w 0xbdc17d8817029a 0x1b1c00887d315de 0x3da0a6c0fb005a 0x15640c480fd0006) (w 0x129c29d8a490b82 0x2a4c0d588dd0b0a 0x205c14c83fd0936 0x1f4c57782f705f6)) (q (w 0x3ec01686c70022 0xa9207dc14d032a 0x65407d82a715ca 0x2bbc00b82f7029a) (w 0x36400887d3102e 0x2ac2008c02d0d8e 0x167443e866904ba 0x2bb436284cf1096)))))))) (q (q (q (q (q (q (q (w 0x134c2c586df0afe 0x2d1c5128017058a 0xb43638b170412 0x3ee3e988170022) (w 0x1b8407d84490db1 0x162c0b681df03b6 0x2d1c51282c509a6 0x1b1c58b81b50412)) (q (w 0x205c00b8011005a 0x76c22440fb8fa6 0x162c0b681df029b 0x2d1c51282c509a6) (w 0x1b1c58b81b50412 0x205c00b8011005a 0x21cc2b241eb8fa6 0x12cc267884b0a92))) (q (q (w 0xefc07d825b03d6 0x15fc2c586df151e 0x2bb436281b509a6 0x28940fc82c5002e) (w 0x83c33f8209168e 0x4401686c7162e 0x3ee37088170fa6 0x2a3a0f5c46307f5)) (q (w 0x2bb433287ef13ba 0x7b63e98817002e 0x2a3c4ef8599137d 0x144424e81ed0aca) (w 0x14dc36f83c903d6 0x8bc289847501fa 0x16fc2e084d3044a 0x3ec47e82b9056a)))) (q (q (q (w 0x46c00b8aed0dc2 0x28940fc82c515de 0x83c33f8209168e 0x4401686c7162e) (w 0x2a3a07dc8170fa6 0x26b428984750a96 0x289433f80fb163a 0x2d1c0fc820f0412)) (q (w 0x5c576811b162e 0x1b1c3e9881715de 0x16ba00bc011005a 0x2a5207dc58d07fe) (w 0x115424a8319081a 0x180c31587ef096a 0x212c2b286630cca 0x28044ee41ed8dbe))) (q (q (w 0x7e410a867f077e 0x1c041ba86dd1342 0x1b5c42389bb09b2 0x16cc266802d0d8e) (w 0x1b3212dc0170022 0x125c22b891b072e 0x1fbc31581ed096a 0x159433186650c06)) (q (w 0x133412d86d91096 0x5c3e786df0b66 0x1b1c0088135044a 0x2c9c2b241ed805a) (w 0x1b3c36686790cda 0x12541ed835b0c62 0x7b42198a290262 0x16fc2bf850f0db6))))) (q (q (q (q (w 0xe2409a80030082 0x7ac36880f7071a 0x25d440683170d66 0xad411286df0dae) (w 0x176c23a8a4901c6 0xb436382b90f9e 0x7b6008801701f6 0x143c318884b0cb9)) (q (w 0x3e409a81eb092a 0x1f3c36f82b90022 0x1b1c15a8225002e 0x240207cc475005a) (w 0xbfc1ed86c9027a 0x1acc24180fd0da2 0x1a642bf85b501f2 0x110c22585ad0d9e))) (q (q (w 0x1b7c0088433069a 0xae407180170f9e 0x7b423a802d0d8e 0x5f433b863684b7) (w 0xbfc0eb8701040a 0x3b407e81010bd2 0x5c008802d0d8e 0x1a6405980de8203)) (q (w 0x17a421386cf086e 0x122407c80f508ba 0x1b741ba81010d66 0xd141a8857f0b6a) (w 0x16cc2d784e109ca 0x1b5c36c84a504b6 0x23c3e785db1492 0x1b1c15c82b50452)))) (q (q (q (w 0x4400b80fb005a 0x51a047c1ed0616 0x268407e80f98b22 0x112c420870105fe) (w 0x23c26e85b30686 0x5c00886d703da 0xb436382b9056a 0x1edc366408f8da6)) (q (w 0x1c042e889610a7a 0x67c2b28b170cc6 0x14741ba86dd1096 0x1b1c36b85270a46) (w 0x1b7c00b8011005a 0x4062668513044a 0x198c36685d10f6d 0x1c042b289610a7a))) (q (q (w 0x73c28f8b2b1096 0x138427286dd06ea 0x13343698101062e 0xae400886d70b66) (w 0x89400b87cf0dbe 0x16342bf8a49056a 0x23c2e185130b82 0x40636c802d0d8e)) (q (w 0x11a40e785110a51 0x2a6c2e4894d161a 0xae400886c90e02 0x26820ebc02d0d8e) (w 0x1b440eb82ff01f2 0x112c36788a50fce 0xad436b830b0886 0x5c3e786df1492)))))) (q (q (q (q (q (w 0x170c2e082b901c6 0x4409a8433011e 0x3e601686c70d66 0xedc23c847b06c1) (w 0x13cc24c84950072 0x19343f783bd09e2 0x159433186650ba2 0x147436e86db1096)) (q (w 0x3e418b83770a46 0x1b5436586d7026a 0xad411286df0022 0x144c2e0858d0afe) (w 0x129436c808f0b86 0xb436380170f9e 0x1b4c08084330d66 0x1b3418f841481f3))) (q (q (w 0x1b3c1d4861f07b6 0x6c05d80230cca 0x212c1368565014a 0x149c28e838b0bde) (w 0xb436386d7070a 0x40636f80170022 0x16ca09ac01d1591 0xea20ebc34b0692)) (q (w 0xb8c33f41ed864a 0x7543288b2b00fe 0xdd436987b7039e 0x138427283510dba) (w 0x4d428985b3099a 0x17a4080831703ae 0x289c36882b901da 0x170c2bf86d901f2)))) (q (q (q (w 0x1b5c3e782b5044a 0x23c2e0858d1492 0x4400b802d0d8e 0x264c4fb856684b7) (w 0x10cc21f86cf07b6 0x40436f86d704b6 0x292415c80ed0bd2 0x1b6407c8a270da2)) (q (w 0x23c2e185c10afe 0x1b1c3e782b5044a 0x116212dc017005a 0x1b3c1a983db15be) (w 0x96c36680c303da 0x40418b813503ae 0x289c07686d10bd2 0x4436b86d901f2))) (q (q (w 0x89400b87cf0dbe 0x292415c80e3056a 0x17042c6857f0b86 0x30e01686c7011e) (w 0xcc41d4835d13f9 0x3b42f48183026a 0x11541a984790d66 0x159c332862b08b2)) (q (w 0x1b4c36786d107b6 0x14e42e4848f091a 0x4401686c70dae 0x19fa07cc0e3002e) (w 0x1b7408d859103f6 0x1b0c01b82ff1342 0xd0c36988410e02 0xc5c26e85b30866))))) (q (q (q (q (w 0x4401686c70dae 0x107c19a4101802e 0x5ec13684c70046 0xdd40b684df1376) (w 0x40418585270a3a 0x163428980c301f2 0x23c2e085c30afe 0xae452486df044a)) (q (w 0x4436b87cf056a 0x23e01686c7002e 0x1724264841d11c1 0x137c4dd82010036) (w 0x9b404a88470a76 0x2a5c490817304d2 0x1b1c04782c9059a 0x30e0088017005a))) (q (q (w 0xec03183cd0725 0x14f400d85e9008a 0x16e418b81f103de 0x2754272819f0b6e) (w 0xd3c36b85b30b5e 0x5cc134826d012a 0xb241668a971242 0x5c01686c7011e)) (q (w 0x1b4a01dc0c30022 0x196407cc7ef11c6 0x19fc0ff813308be 0x6c36685e900c6) (w 0x67c0f881ef0a7a 0x1acc16286c9099a 0x2541a786dd059e 0x24840b9826904da)))) (q (q (q (w 0x23c16482cd152e 0x4400b802d0d8e 0x1992080c03b0866 0x212c099856501f2) (w 0x18c41680f98cfe 0x1b7c01686c7008a 0x82c07c41ed8866 0x17a40f681ef0bca)) (q (w 0xb3c35982c50d92 0x266c36f834f0dba 0x9a4112826d012a 0xb3454b892102e6) (w 0x1b6401686c70592 0x15fc01d84330186 0x4408085ad0b6e 0x1b4207cc08f002e))) (q (q (w 0x171c425840908da 0x7dc2f286cf114a 0x266c36f81350176 0x254052802d0d8e) (w 0x5c134822504da 0x16b42dc80f90022 0x1b6401d84330202 0x5cc13482af0186)) (q (w 0xb241668921152e 0x4401686c7011e 0x10444d403b802e 0x5f40fb408f8576) (w 0x3e658188c48187 0xad2080c0ed058d 0x72c021408f811e 0x5cc164841283db))))))) (q (q (q (q (q (q (w 0xaec049826703f7 0x5c11880111492 0x292212dc02d0d8e 0xb4363825b1242) (w 0x7ee0fd892084b7 0x9a212ec01b0cd5 0x4401686c703f6 0x14dc28841fb802e)) (q (w 0x7bc031867e858f 0x221a0ffc1f903fe 0x2a7a171c5e50a6e 0x18c33f845f0776) (w 0x145c0b842f780b2 0xbcc27b84f104f2 0x196c32885f910d2 0x82c33f813308be))) (q (q (w 0x1b5435f82f703de 0x62c0ec803b0dc2 0xc42486cd006a 0x5cc0ff825b005a) (w 0x120423742f7802e 0x1342e3820b00ae 0x1a6202bc1f703de 0xbcc23b827f016e)) (q (w 0x196c32885f90f46 0x18c33f813308be 0xd4c1ad86d100ae 0xb8c36d884b05ee) (w 0xc42486cd03fe 0x261c36486b304b6 0x5c0b9802d0d8e 0x1b8436c84cf094a)))) (q (q (q (w 0x212c16d40578076 0x1794367827f0d9a 0x4d405d8699113a 0x1b6402b85e90af2) (w 0x1b2412d803b0dc2 0x9b401686c7130e 0x15e00b81730022 0x20b41ce8513133d)) (q (w 0x1140b683190776 0x17a43f288410cfe 0x7e40cf820b0d9a 0x291402c82010036) (w 0x9b402b88470a76 0x96c008802d0d8e 0x3e436e801702e6 0xb3c166837502e6))) (q (q (w 0x8a411982bd0dae 0x1b1c0fd82af002e 0x4d42f44057805a 0x15e02b89208267) (w 0xb43638b031299 0xdc380853100ae 0xb442b86c683f7 0x7ec0ffc057002e)) (q (w 0x1b8426786dd03f7 0x15c15a42018076 0x2a8a15ec02d0d8e 0x2c5c16dc277039e) (w 0x15c3e7803b0022 0x7fc01686c7002e 0x2dc59c42f383f6 0x1ef41b286cf04da))))) (q (q (q (q (w 0x64c2a286530f5e 0x7e455183750a26 0x4436b8b171542 0x15c3e7803b0dc2) (w 0x7fc01686c7002e 0x8040fd86dd057a 0x19fa0ffc6c905e6 0x14244b0820b00ea)) (q (w 0x1b5c2f9853706ea 0xae412d80170022 0x1c0402b802d0d8e 0x4c0ad80a280eb) (w 0xf1425b89230a2e 0xbc413c827d0c06 0x212c2b2887d0cc6 0xbbc16f80750db6))) (q (q (w 0x1b7415e822503fe 0x12c4252820103f6 0x1b8412c86d50d7e 0x15c3e786df0076) (w 0x4e01686c7002e 0x44423825d14e1 0x4ca051c25b002e 0x4ce00b80110082)) (q (w 0x166c0fc88750f65 0x14e421c82fd0d9a 0x131c2658699099a 0x2ec01180b30d9e) (w 0x1b84008818304da 0x4c36c80570076 0x2c5c363415b802e 0x7ee3808011005a)))) (q (q (q (w 0xae411480a305b6 0x4c36c803b056a 0x1b1c00b80570f9e 0x9a20ffc541005a) (w 0x1c040bf80f90452 0x4401686c7006e 0x1242f440f9802e 0x14cc12d851102b6)) (q (w 0x7fc15c80a30e02 0xb436380f90dba 0x56e00986d900ae 0x440598b390b61) (w 0x124c33f4201802e 0x1b1c36b81f90b22 0x144c0fd8017005a 0x28c38085330c0e))) (q (q (w 0x159433185d10572 0x1f3c36f815b093a 0x7fc15a8225002e 0x4c36c80f90dba) (w 0x7ee01686c700ae 0x17a40c1820104d9 0x159433c866903f6 0xad4112815b093a)) (q (w 0x1b6407c86dd03fe 0xec37080110026 0x15c3e786df04b6 0x4e01686c7002e) (w 0x1b443698a990d9d 0x9b456c845d084a 0x4428884a50b92 0x11d408d80e30dc2)))))) (q (q (q (q (q (w 0x15fc2e080fd03d6 0x1f3c36f80130572 0x1b1c01d801700ae 0xcf42f540f9805a) (w 0xe741cd804f06f6 0x176441a807700f2 0x21d42a2865b0ca2 0x1b64366805b0216)) (q (w 0x67c07c85330a6a 0xdd4359818b0326 0x2a8408d851301fa 0x16fc2e086c30cfe) (w 0x2a342c882db05fe 0x1b2c36b8b1703f2 0x96c00886d50d7e 0x1b842c085830afe))) (q (q (w 0x4c15a82290572 0x15c01d87cf0dbe 0x150401686c7002e 0x1b441ed83de809f) (w 0x17a453280f50d9e 0x7bc23a817d04ca 0xb6c2e084eb0d9a 0x96c2e3853d0266)) (q (w 0x133c2a082290afe 0x1d442586db0dc2 0x28c36c82b5094a 0x4c15c804f0e02) (w 0xec00b87cf0dbe 0x4e02b802d0d8e 0x1d400982db12c1 0x13c38080a3094a)))) (q (q (q (w 0x8a415c825b0a82 0x15c01d87cf056a 0x4e01686c7002e 0x18f4380853112c1) (w 0x8a400986dd006e 0x96c02b82b50572 0x4e00b802d0d8e 0x9ac01080930bd1)) (q (w 0x1b1c02382b104d2 0x4c00b8011005a 0xadc0f489208077 0x4401686c704d2) (w 0x13e01d8013002e 0xbf40e185911429 0xab40f48701006e 0x1b3c21c805e80af))) (q (q (w 0x1b3445580bb0d32 0x14cc29a85e90db2 0x15c13680a50372 0xdc0e182210dba) (w 0x8c41148a8d0d86 0x4417e85910cfe 0x1b5c0278013055a 0x9dc00b802d0d8e)) (q (w 0x5c11482330dc2 0x4417e81c3006e 0xb4363804f055a 0x121c087405b8026) (w 0xf405f843f028e 0x1b3203ac0d50006 0x14d436786d900be 0x17a40dd80bb12ae))))) (q (q (q (q (w 0x100406a80a100ea 0x16c2d985ad0866 0x884361867f033e 0x1b740e18a8d0b22) (w 0x171c01b82fd05fe 0x8c415682290076 0x13c02b826d014a 0x1b5c01686c70026)) (q (w 0x1b4202dc011002e 0xf4c1ed835308e6 0x187c324841509ee 0x133425a86450c7e) (w 0x212c36781a5063e 0x1b6436680bb002a 0x14f43f983750db6 0x6ac0da81df0a76))) (q (q (w 0x9b4052805b0e02 0x8cc15686df00ae 0x1b5c2e3803b009e 0x5c008802d0d8e) (w 0xdd2027c013034e 0x5f409a82690ae2 0x15c43885e880af 0x13c00b80110dae)) (q (w 0x1b1c38081b30356 0x15e01d8013005a 0xb43638871002d 0x10cc1bc405b8076) (w 0x144c2e185b308ea 0x199432687ef09e6 0x4c0d380110cc6 0x1d44e8856480eb)))) (q (q (q (w 0x1b1c0da86db0022 0x261203ac013005a 0x4e403a86e104fe 0x18f410586dd0cfe) (w 0x7d4112822906ea 0x17a40be813504d2 0x1f9436c884b00b6 0x1b5c2bc869900ae)) (q (w 0x1b2402780170022 0x5b436f81b30356 0xb43638701036a 0xb2454b40578026) (w 0x5c008826902e6 0x1c0402b82ad0356 0x15e009802d0d8e 0x9a202dc0b904d5))) (q (q (w 0x28645a2407582fe 0x8cc4cd826b02fe 0x1c040d981b500ae 0x5c008802d0d8e) (w 0xec41040578026 0xee02b802d0d8e 0x4436b888106e9 0x5c01d801300ae)) (q (w 0xc22051c02d0d8e 0x13c00886d7151a 0x28c0bc822900ae 0x5c01d82310bd2) (w 0x2c5a07cc02d0d8e 0xb436380570022 0x1b4c2898af48217 0xdc36e85971546))))))))) (q (q (q (q (q (q (q (q (w 0x4c15682290466 0x15c2c8867f03f2 0x17a445586990dae 0x1b1c00b803b0462) (w 0x4ce051810b005a 0x18c436886171409 0x1b4c36688e3164a 0xbfc219811b00be)) (q (w 0x1b6409986e1166e 0x2ec01186cf0992 0x13c008826d014a 0x1b7c15680370dba) (w 0x8c42f481790466 0x4c07c81bb0d86 0x19fc051819f02c6 0xec02b810b0b22))) (q (q (w 0x5c01686c70dae 0x9b40bd83748077 0xab417e405f84d6 0x8cc11482768147) (w 0x6e400b8921056e 0x6cc2cb8047035e 0xb436380130076 0x2c5a07cc057006e)) (q (w 0x107405f410b8326 0x64c59b826d01aa 0x268417f8375033e 0x17241628133856e) (w 0x6bc02380f90dc2 0x15c01d80030012 0x4400b8013009e 0x4636b802d0d8e)))) (q (q (q (w 0x4e14482930659 0x72429d84fb0375 0xee16482b6802f 0x13e023804b116d) (w 0x1aac005800d0d35 0x2bea02bc6ab000e 0x5cc13640f98b8e 0x6ac52441398522)) (q (w 0x34003815482b7 0x2c00386f083f7 0x5420ffc765001a 0xd6c3ba4201805a) (w 0xb142df425b8ec6 0x2bc05386a684bb 0x1b1c0548738814f 0x2a439040af8d42))) (q (q (w 0x1c7a053c0a70d3e 0x1a3213cc72d15a6 0x3a13ec123024e 0xf9c52e427f8016) (w 0xd343cc42bd8916 0xd243cc42f1868a 0xdac48c42f38682 0x15dc25e809502ae)) (q (w 0x101437d855d0f32 0x22dc178831713d2 0x122c23688ed057a 0x6c43e742f787ce) (w 0xc260e581f0860f 0x54a18ec4df141d 0x841298b0f0f5a 0x92c127826904d6))))) (q (q (q (q (w 0xb86170801084a7 0x16aa191c2ed0021 0x1e2a192c4af0956 0xe741cd831f06b6) (w 0xcc610783008657 0xcd615a825f03e1 0xcf616081af0f9d 0x10aa19fc2330aed)) (q (w 0x59c4604345812a 0xd3e0bf8b108697 0x14421a8c1b5144d 0x15c4224435586de) (w 0x6cc047435d898a 0xd8607582b6811f 0xd9600582cd1045 0x20c21bbc3eb1131))) (q (q (w 0x1702122c247048a 0xedc47f43798b0a 0xdf605386ce86f7 0xe160e181cf0a19) (w 0x297a1c5c3c70af5 0x29c4134804315fe 0xe8c0fa439382fe 0x93c12685be872f)) (q (w 0xef60218b008733 0x2074271834d139d 0xde41a68974878b 0x16ba1e3c81d09c6) (w 0x26a42c784e9069a 0xf7e0d1892a879b 0x9a21f5c58f09a5 0x12d2123c247049a)))) (q (q (q (w 0x5cc594431b8636 0xff6052826c87eb 0x10362c684f91321 0x43a209c0450709) (w 0x6ac1ba442781ce 0x115e0d9898c8897 0x34003800b158d 0x72415c445f86ea)) (q (w 0x1ac0fa447783a6 0x11f6034889c88f7 0x27e2249c5210a19 0x10cc31385af0cc2) (w 0x3941ed890108aa 0x124e0d8849288ab 0x1a4a258c06b03ed 0x12d6562868b076e))) (q (q (w 0x13164e681c311b9 0xada264cb0f0015 0x1132082c10501fa 0x16bc2d683ff069a) (w 0x6ac10281f287ff 0x9cc50e869e89b3 0x9cc45a86a289cf 0x29c056869884e7)) (q (w 0x5cc0fa40ad8816 0x24940fa44e98416 0x2c0fd44ed82e6 0x3400580f683f7) (w 0xad4411815489eb 0x2ac431844fb929e 0x86410f86568a43 0x87e1b6850c8433)))))) (q (q (q (q (q (w 0xa46148828708bd 0x87a0dec2cd0379 0x16fa10fc5c70372 0x9aa129c2c904a6) (w 0x71415a42918522 0x14b61668994838b 0x11c402585010375 0xadc2e185fd08ee)) (q (w 0x120c16780f10b82 0x54c134404b944e 0x11de003800b08e3 0x140615c81b904ed) (w 0x14ce1db8a011625 0x14e60fd84f50575 0x2ca22a0c3750521 0xb3c15a454582f6))) (q (q (w 0x153e1668adc8a97 0x159e001800501ed 0x15e600583750075 0x2b7229cc6570a71) (w 0x3413f457b8596 0x92c32b427f800e 0x11de32b84768b1b 0xc1a238c15708e1)) (q (w 0x8cc1484599859a 0xa1c11682d48523 0xd861188360850f 0x2a8a2cdc5c71479) (w 0xc1c148459d94f2 0x1c00685fa8523 0x1fa435d459f8016 0x16b616686548b4b)))) (q (q (q (w 0xf722d8c1210d75 0xd7c22c45bb88f2 0x3b437740e981d2 0x17160e181fa86bf) (w 0x205413b821d0cad 0x4ac33e45db858a 0xb4c26945e98242 0x122c37945eb82ce)) (q (w 0x3423b45ef8a72 0x2dc4c182d488ef 0x5940b382208be7 0x17a406d867e8bf3) (w 0x3d42a7813281b7 0x13ec40a80b314be 0x17a6146885d058a 0x13140e7845d11e9))) (q (q (w 0x210c06c88248bfb 0x64c2fe88ba8c07 0xb6c38485e904da 0x13ec02e82331572) (w 0x1c4c35a86830bf2 0xc8c01b870b0e0a 0x180c0a282f90022 0x210c42e890d038e)) (q (w 0x71e38080d9102e 0xcb42e383130a71 0x1424156891c8627 0x12ac25689b1125e) (w 0x11dc1968313061e 0xc3e2e382bf0582 0xc4c0d883fb0709 0x171c24882d50452))))) (q (q (q (q (w 0x253c41180808363 0x14e640a83748627 0x14e44cb84690709 0xc3c17e81b10626) (w 0x171c421885d121a 0x1c0440b828d038e 0x2dc085826c8363 0x218c4ef410b851a)) (q (w 0x71e19186830e2a 0x71c37a80f50a01 0x269c248859d0a26 0xc4c4cd826d01aa) (w 0x7e410e819f0326 0xb1417f82fd0236 0x2904421885d0216 0x6c40b281631156))) (q (q (w 0x42e3808817051a 0x170c2df83630f91 0x51411081cf070a 0x12342e382ff05fa) (w 0x59c2c584d28363 0xb5c1698476838f 0x1c042468250861f 0x89422a42518216)) (q (w 0x1f3c4f282db0e2e 0x1bfc36186b50e12 0x70c2fc811b0646 0x73c2e184750362) (w 0x51412882fd0442 0x23ec55b830f05fe 0x205c146810b091a 0xc8c38341b18e02)))) (q (q (q (w 0x42c24781b104a3 0x1f9c22a88628363 0x39423c8225123e 0x1c24490885d09f6) (w 0xc8c37f86c30d6a 0x290406d848d091e 0x205c14688fb0362 0x123c128810b0e02)) (q (w 0xc8c38540db8216 0xffc2e040db81b6 0x4b409386a28217 0x4b409e86988363) (w 0x171c20d8928827b 0xc3e3c2859e84a3 0x170a189c43b0e91 0xa24504436381fa))) (q (q (w 0x106e0fd89e4870b 0x9fa22ac81506ea 0x133c3ac427f8d1e 0xc4e18986a088d3) (w 0x1406095813b0d31 0x140433f81270cf5 0x14e614587f08a03 0x1a2c3b48acf0ecd)) (q (w 0x2822cfc6a50ed6 0x101e084810d080e 0xc1a2f4c7890cad 0x164448e43078582) (w 0xadc18a864e8bfb 0xc5607884830aa2 0x9b4218802514c9 0x180e20f84c68aa3))))))) (q (q (q (q (q (q (w 0x113a303c1431035 0x2ec0ac46098622 0x5942a2461f8172 0x89e11482268a8b) (w 0x189e32b800711a1 0x18ae07e84610acd 0xe8600580070741 0x15ca316ca1109a5)) (q (w 0x18de2c2881d109e 0x113a31ec2d713b1 0x18fe21584310686 0x1d043a28acf0d0d) (w 0x22b431e46458e92 0x1652324c2d70a3e 0x552048c88f0122 0x7ec33a828b0baa))) (q (q (w 0xc1c281898111de 0xadc02388150a7e 0x140e16287cf0466 0x23d4180862b02a9) (w 0x2442fb85c08b2b 0x17f610d85fc8c57 0x9ac136819306e9 0x192e1628815162e)) (q (w 0x1652313c28b0c4d 0xadc0e181c90136 0x8cc19e87cf11de 0x107c470433d858a) (w 0x73c110441f8046 0x165605888f08443 0x17ca012c025030d 0x10ac13683e1032e)))) (q (q (q (w 0x2d6c5944187816e 0x3543254197923a 0xa3416282ff166e 0x17ce32286a087c3) (w 0x152055c3830155 0xc8c484405583aa 0x1576245855c8c8b 0x2b217bc4ab05ed)) (q (w 0x3b42bd40ad84b2 0x193e29d87e48af7 0x1322182c24d0609 0x14f425844c9895e) (w 0x13b62e384ec8963 0x1922128c4df04a1 0x2543d6464982ce 0xe4e29d83928cb7))) (q (q (w 0xe421dec5c70779 0x53c0b8439182ce 0x5c625387dc829f 0xc5216ec13b05b9) (w 0x7ac15c4315859e 0x6016800083d7 0x4ca1e1c2850785 0x1145404133898a)) (q (w 0xad425686568cbb 0x2662284c8590a12 0x21bc1f783f90622 0x90400f89f28cc3) (w 0x17fc57a85fa8cc7 0x7ea332c69b001e 0x195c20d466b8392 0x19b62678a028837))))) (q (q (q (q (w 0x4ee343813b0d41 0x17e616985f91611 0x114a337c1c30375 0x189c3254453850a) (w 0x17d2313c2c5102a 0x96e3b1877504b6 0x19ac0e485db0585 0x2a8c40a8987056e)) (q (w 0xa141da42c3858a 0x19ac1ba89e4876b 0x205455182db0a3e 0x17d6016873c8bb7) (w 0x1152030c3bb00c1 0xb143e783010386 0x1ec43de467188a6 0x96c3bd4673962a))) (q (q (w 0x96e3b687810efa 0x19d60b985371055 0x51a33bc23102ad 0x3d4078815f00ca) (w 0x6ac0ad81ad0572 0x5fc29d84488cf7 0x14dc0da85088cfb 0x1a1c336873c8a13)) (q (w 0x19fe01687450e82 0x1a2e39c84350e79 0x53a088c0e50221 0x1dea01cc18d0072) (w 0x50c356869115ea 0x5941fa414f8282 0xfd61458544831b 0x151614582090725)))) (q (q (q (w 0x13ca0c6c28b0319 0x21a425b84f10072 0x1f6c2c186690f46 0x89421c887d0b42) (w 0x9c414689e50d3a 0x6fc4e685130cd6 0x2a8c16d849f02c6 0xaac113871304ee)) (q (w 0x1c5c38682c5102a 0xe638c8715099e 0x1c1c43184470e15 0x243c382864b014a) (w 0x19245ac87150236 0x1c4419187070072 0x13ac31540398646 0x149c33589e504c2))) (q (q (w 0x2a8c16d8163139a 0x205411382c304ee 0x199437a42ab858a 0x2a8c2898147131e) (w 0x2ec05c85fd0bf2 0x7e417d864b016e 0xaac32482c5102a 0xa2c22a44f38072)) (q (w 0x19242798b171612 0xe616280390556 0xed417f828b0bb5 0xe616280390602) (w 0x128c279c33d0375 0x140c15b8047121e 0xe42e482330f9e 0xe0c2444039858a)))))) (q (q (q (q (q (w 0x16fc283859308c6 0xa54295851901fa 0xdd4229803b044e 0x2054252839108aa) (w 0x13ca14ac2c505a2 0x1f3c25182b7008e 0xe414a89430466 0x77c42c4039858a)) (q (w 0x1dda0efc2c505b6 0x1dc43c8876912c6 0x1a54436876a852b 0xe4633987930ef2) (w 0xa561c882950f29 0xa543c7814f0f19 0x170c28986010506 0x1ac40a3831501fa))) (q (q (w 0x15fc10781f9017e 0x53e04982c50c5a 0x17fc00784350cd9 0x1fac41385fb0be2) (w 0x46c0ec814f0166 0x6cc0d3820f03f2 0xf0c133809310b2 0xdd416d803b05f6)) (q (w 0x205401c82090406 0x133c232400f858a 0x17fc37a86f1029f 0x1de2141c5fb0be2) (w 0x1eec41a87730656 0x170424c857f0c62 0x96c07e859f096a 0xa0c032867b028e)))) (q (q (q (w 0x56c138811b0d62 0x172429e804100b2 0xb0c289866b035a 0xa341458aa308aa) (w 0x20540078b171612 0x19d2007c039058a 0xb1432485090412 0x9842758a6284b7)) (q (w 0xb0c33589e5035a 0x2c5c584828b1546 0x20542e4853d03be 0x6b6252825b058a) (w 0x3c18083b505b5 0x129412d82c5035a 0x2aec590400f8072 0x6b616882110a62))) (q (q (w 0x7a40d5892708a9 0x8cc3e784a312fe 0x6b40078ac10b92 0x3e16288150072) (w 0x254c48e40399086 0x12b432b8574835b 0x77e31e85bf065a 0x1d243a2866d0e81)) (q (w 0xa0e417873684b7 0x45c0a28acb0d0d 0x1cdc18f8447015e 0x4439c87410e7a) (w 0x1d12057c11b005a 0x2be0578145805a 0xb414ac68b0e91 0x3c2e4853d015e))))) (q (q (q (q (w 0x3c10040af8072 0x114c01c880b167a 0x83c33f40af815e 0xedc14142c383f2) (w 0x5445a3827111fe 0x1a843a487410e7a 0xc541468b46862b 0x1d241618abd02a2)) (q (w 0xe4007818d005a 0xc5600781450236 0x15cc39d847512e5 0x15fc31185590b7a) (w 0x12644a085130c62 0x1cdc26783b708ca 0x1d243a087430e7a 0x172429e84a3005a))) (q (q (w 0xe4560811b062a 0x3c0a2800f015e 0x202c59e8200862b 0x3c18a832b88a6) (w 0x2d0c2b443158072 0x9b411283d302de 0x2dc14682d50856 0x1d0c350849f099e)) (q (w 0x10ec01687470e82 0x2bc56083150866 0x3c2fa800f0072 0xed601687488723) (w 0x5421c8c00f0722 0xa340a08187168e 0x10cc21d802d0d42 0x2d1c32b41878bea)))) (q (q (q (w 0x26040c383b48787 0x2b04251800f0722 0xcac18a8039015e 0x3e01c800f028a) (w 0x3e00788530071 0x181418c83571205 0x160c2c084c70b9e 0x97c26684d709aa)) (q (w 0x27941db84650f76 0x1c2c382871704e2 0x1c0c38a871310c6 0x72438c870d0dc6) (w 0xc8c2898b17037e 0xaac55182db04ee 0x255c11382c502da 0x1c2a01cc00f13b6))) (q (q (w 0xc8c358871913e2 0x187c2b58430815f 0xa34057833d097e 0x207c2bf847504e2) (w 0x5c0dd8ab511ea 0x8cc3e782b7008e 0x255c16285c90072 0x5e421811b001e)) (q (w 0xbfc16d828b0ce1 0xe622982c50602 0x3c4ab80171086 0x3c403800f159a) (w 0x5e118805a801f 0x1fca057c12b11c5 0xad20c3c0bf0126 0x7ea0dfc26903b6)))))))) (q (q (q (q (w 0xdd40df42ab8356 0xc4c09d825a837f 0x5cc021413b8d0e 0x16e11a805a84b7) (w 0x2e42bb84010c7d 0xb6e1f489eb046a 0x4f60d8813d0d91 0x6c611988cf11b1)) (q (w 0x1c0218ac0b71051 0xc6c302432b801e 0x90c2c085cf0f46 0x250428a85170c62) (w 0xedc232849911fe 0x11f43ad874d093e 0x9941ba82e30316 0x1d2c3f982bb059a))) (q (q (w 0x133c37687550eae 0x252c0fb418b8366 0xd6c31887fb0f46 0x11e43ad8905093e) (w 0x1aec3a882c70262 0x3b407a80410092 0x7640d9818b01c6 0x19c344418b899e)) (q (w 0x9c40cd8acf03ea 0x1fec3a6817304d2 0x1d3c15d8447155e 0x297c05c80930076) (w 0x764052818b0dde 0x22f41bd874c8317 0x15e2121c17308fa 0x1e82171c2b9059a)))) (q (q (w 0x127c31884310f46 0x1d6c482874f07a6 0xb1c23c87e71452 0x3d402486bb0ea2) (w 0x90c17180e301da 0x90e26787570366 0x7a40f383af0e99 0x2aa418c83b3076e)) (q (w 0x9c415487bf11fe 0xf54135816f02e6 0x62c12186ef0462 0x3c09e86a3099e) (w 0x7a623c861a8317 0x11f443f804905c5 0x121c74d00d2 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,276898478962457506218146157910980581873304172648218649),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,136354341593271),(8,30),(9,1121521114201645228),(11,968376736571383955),(18,1035937327380496551),(22,59),(25,41376724596111582761792540675497115783),(27,1974465),(28,74962256307210817644191904),(29,102816485359770),(33,1071953480082833547),(37,1117013116661907613),(39,1094495120404078731),(41,68613661539609205741576364),(42,130302598029450),(43,810742502202212376),(45,1094492919300546707),(47,69823878640316744065187990),(48,100949475365900790123339790),(56,113261375783055),(57,117659959230615),(58,1040432681274720431),(64,95667310641286),(68,74960522101592658407694488),(71,8781492450084345192587),(72,74962440810696296556298390),(78,71939498851661743459262606),(79,995390086119030925),(81,7121285486749288890539),(83,963870386016215063),(85,128657693171867),(86,83568722632727),(87,12987016787981636984849),(96,1058466322915647686),(97,8781474434036232470663),(104,12765628834200420999194),(108,1515673),(109,14966702233),(110,15237492543926395592746),(112,1062978716488294539),(115,1067447679351627914),(116,12765628834200420605963),(119,589328374592853540312551121064),(124,8523413698176957669511),(125,136904030462136),(127,4340945744509329376183600873127950),(128,6899906541816393212043),(130,995398333932773533),(133,9187577544676797251736),(136,2170443156859309796560849583915022),(148,842274297670320275),(152,29319808829433623911571482),(153,338959124974589823007798961763692896731270),(154,101167351849095),(156,824254950418882710),(157,5030631862444568748933782104916016),(158,105563317608481),(159,8486321995566612815926),(162,16107651184),(166,5030631864864080928414193916666024),(167,299615645646426783814875996192),(168,837768498281513018),(169,91819019944070),(170,94018043199622),(171,98416089710726),(172,124804368777350),(173,846779546028318867),(174,92918531571846),(175,95117554827398),(176,99515601338502),(182,16242262243),(184,70730536080009972552138919),(186,62871780364736984255660168),(194,71939609680754869359984774),(195,64684468167423723425685638),(196,1035927981128999046),(197,1520404710096841167688064570845145170029152372027527200832),(198,8929093428670369226921),(199,8560262133286209257536),(203,599232499111769452597506064552),(212,932347939015483531),(214,8486331036855090684078),(216,73450729886136376067539078),(221,1053937981860438154),(222,130304678707373),(223,4624854911611423452702424729747624),(226,8633923006042299809964),(227,1094506666551378101),(235,136903225057464),(239,73753441172564230421250216),(244,284755528844466903997535723542),(245,8154375214670621786268),(246,8781501455634198216843),(253,1026919682631098536),(254,927820695659610193),(255,927840490828922958),(256,102266662387880),(268,8892357563211104788625),(271,8707921671312779993227),(272,8855504605810728960144),(275,8633945524040772264110),(284,1121529913650462902),(285,1089971177462849682),(286,75264635363083714307678358),(288,999917328870269063),(289,178113755147218296665137801370863266948856483649536064),(290,1085473625216540847),(291,103916131229862),(296,9187519004481060266153),(297,129754922934453),(301,8781474434586324050059),(302,134156257861819),(313,1116998270905163831),(314,869297543829381259),(315,74962330121231250302075052),(316,827014676003959742973000204302),(317,2028399433919380983149711151349784),(318,79167052046361),(319,810742502202146832),(320,963853893275631759),(321,999901383602323514),(323,1094492919233421465),(328,601709891897159250223108923542),(330,1117010367815032890),(331,102266795638815),(337,1116998273120780440),(339,1116994424628682904),(341,8412557569709665771688),(345,70730720759141332610760839),(350,8966144560948835467414),(353,4868347815632005959108420971462688),(355,1058470170803429546),(360,1085473625686335657),(362,968375087236792473),(365,74962366933644158732271763),(366,36574286196927721115951121),(368,65),(369,68915671624569631903269003),(370,828762948898177171),(371,981870491076845706),(372,15436464230),(376,1094502817254269129),(377,1094495120404390089),(379,1094502817254269082),(386,131957100322997),(387,8966176071850697089197),(388,8781501455634198249638),(391,1080962878159519856),(393,9150422813660022513722),(394,7932924194549354545286),(398,1121523315305357481),(400,1026919682765324456),(401,47),(402,16711983320),(403,8523422700980582056135),(405,136354341511342),(406,124806650757288),(408,869298093920878737),(410,589316285113278448538756702378),(413,279798327856874156190974746638),(415,1099011913835569335),(418,8191327264458147258515),(421,1116998273120706712),(423,8744797145060078903469),(424,1058466321506099357),(426,8781708649257690808459),(430,614090803816416128956676489358),(431,58035339130936131205513280),(432,846779546565058707),(433,1062952876958261403),(434,8412557569709867073675),(436,8818512056613516525702),(441,106115221553326),(442,8412557571359201657000),(443,8966117539901095764115),(444,136905506914492),(446,963870386016665623),(448,4827792908710909820252891741536394),(450,136903694672053),(453,1085492868750647441),(455,74054860457265503704383520),(457,1040432681274704047),(459,71939314456293443741540518),(460,15839207605),(464,1026919682631073959),(467,1121530462063894697),(468,936862535504150670),(469,1085495067505451184),(470,869297544769167533),(474,16644522104),(478,8228076619823022727334),(480,851282596369686674),(481,68915892990007614341767336),(482,9187573055373639614641),(483,9187573048773751275677),(484,12215091228),(486,75264487744095128357609640),(487,14631223386),(490,842273746773524627),(491,299615645461891783585207615510),(492,869298094524981417),(494,104576031414278396255133725),(495,8781690634856899731625),(496,75264192429558412059443353),(497,8966135555399117086874),(498,1121502422705234089),(501,9187559541273404022956),(506,8929264569304701395113),(509,8043694750228364476572),(510,101167352037399),(511,9187577548526832779416),(515,465519862336850895076083253388),(516,34760233285634986286137366),(518,41377191158393622280046047883471577302),(519,13825917006),(521,8781708622316568699019),(525,8412584595156056244392),(527,119310837670039),(531,4807475826508591366795195292188810),(542,503655790483248870269828867021752469610546),(543,1121521666105204940),(544,1026940026482163865),(546,614091105974070521880817033383),(547,279805582297415733729370046486),(548,74962256325246109491724454),(549,68915671624574580175495336),(553,106115154485408),(555,846779546028187787),(557,106394327491063442544721952),(559,68915671624575129729958038),(562,34156139369260888915304480),(564,8486367031562886520896),(565,1067475172176052429),(568,828762946549137542),(571,8412544060560386654376),(573,8781582520977380917383),(574,932341341543014539),(585,8781708637711678005421),(589,1089974476131958952),(593,15705358563),(594,16242229475),(595,16040878255),(600,932341341542989959),(601,15436529766),(602,1080977169931051089),(604,13872496542763753201720),(610,869297544769151130),(612,1103484724587069579),(616,1589814654229102662),(617,1099010266178748588),(620,8781492448434943303822),(625,136905507012792),(627,1116992773347090489),(628,8781474434036165386382),(629,9150675047680855924891),(630,8228072111824878878862),(634,68916815309192502525001883),(637,6936818046012461826194),(640,83572548182049),(641,4929219817148017047646771885826222),(645,3894579199952133019351631326871566),(647,1090000867967975594),(653,569519521424225365398324953222),(656,1589827849979445286),(660,1080994218401956012),(662,129205167038618),(663,1058449279075877039),(665,34155991763780352463994912),(668,1085473625350676640),(672,68915671624570731414888598),(674,1040437629077020841),(677,102816283967645),(678,15704965226),(679,102815948292235),(680,569519521387309359251695526038),(681,12214476879),(684,1099011914909573335),(686,1094495120471548039),(688,8670969634171383144587),(691,119857237680263),(696,1071984816164249742),(700,68915671624570731414896779),(701,102815948316811),(707,8929246549407895470222),(708,68915671624569631903293594),(710,1103507265045233832),(712,68915893003520062491336849),(714,828762948898070675),(716,1094503914618151085),(717,71032730835103358228185226),(718,1117025764334076083),(722,864795036599402524),(724,896317493198766215),(726,7084401007450459013184),(728,7084252339176946802719),(733,104576031436796394391986205),(738,1026919682966642856),(741,2028448957264014187361744988487686),(742,3481873),(744,3481969),(745,3547423),(746,1094477526137757831),(747,73753330280427306270163115),(748,3547409),(750,3547417),(751,1121530462130856117),(754,1058448728514674830),(755,8892389111500656754889),(756,6789212565475876470904),(757,1099010266178789557),(758,8781582527024694870155),(759,564568062428469947000065065046),(761,5030631862444568748933782104916024),(762,1523808),(763,68916963067816319242567830),(769,70126220951343373172916375),(771,106114483200145),(772,1117012018358452376),(773,3023183),(776,3481935),(777,2974031),(779,3383639),(781,284755528881373903497283764246),(783,1022435325195247754),(785,3383643),(786,3416411),(787,569510755641977873578182672534),(788,1562792506373488654),(790,1099010266178748593),(791,27808651518889292021841934),(795,9187573047676252913815),(796,8191340772507713495179),(799,74961592138866218084008086),(800,3449191),(801,824256599686439062),(802,16308920494),(803,1094503917571219657),(805,7121285486749557293206),(806,3481963),(807,1044962122311065775),(810,864790096045736000),(811,1026919683100868776),(813,103366643605651),(814,4908892835657731624059587538313355),(815,3039591),(816,4908922547125553426963671872061578),(817,599230082440861437500792627335),(819,8892402621749313249456),(821,1067478468093370536),(823,1053939631262097546),(824,8965986917367544086688),(825,36574286196933771584536624),(826,8670811988390934077609),(827,842273747645841542),(828,3383667),(830,74962256293718160435437736),(832,981878737481195666),(845,684627416971264024),(855,1117024659184681049),(856,136353804386393),(864,65893393987040003142942866),(884,7121262966551994556588),(885,15839232093),(887,864771402066083904),(891,8633918497494601515146),(892,614091106047866530116069335240),(893,133605831188693),(895,12483674158),(896,1573038),(951,869297544836251801),(961,589330189051624733917454647434),(964,15369437304),(972,1094495120471548102),(974,8892272009660383592600),(975,255044967790932805512935505942),(977,3383655),(978,1117019161626460249),(979,69518842983037269615321177),(980,16643981377),(981,783720353071489158),(983,3449209),(986,1044952773643403353),(989,36574286124865180886564896),(990,13872496542763753201752),(993,614090803816416130059610947782),(994,8966117539901095993546),(995,1026940026280878283),(998,828762948495417479),(999,1094478076094898346),(1000,12987016787981636935697),(1001,1573046),(1002,68916963040788673358667911),(1003,1094477525801844870),(1004,8892118868581959295122),(1008,16375980203),(1009,8523422704279586791623),(1011,284755528844466903997535723546),(1013,963850593868234838),(1015,3514721),(1020,999917328870465671),(1021,1076465869292830766),(1022,3449175),(1023,2089306092920087586909012038434833),(1026,819735405792378934),(1028,8486321992267675230262),(1029,106114617548960),(1030,125359158419656),(1031,1117010367546597430),(1032,2892119),(1034,1876156),(1035,1491118),(1036,8228094636420488282251),(1038,136905506881720),(1039,869297544769192109),(1040,106115422896282),(1041,103366643826827),(1046,1062978718233223343),(1047,14899863727),(1048,1085473625686343855),(1049,136905506963634),(1050,3383631),(1051,34155733468823776722681870),(1052,29319698112943135964528654),(1053,2744607),(1054,31435871735624143372337174),(1056,1044962120432017583),(1057,1523886),(1059,1040432130981970062),(1062,16309330130),(1063,119861331779735),(1065,16175055023),(1069,16711983288),(1070,842274297670213779),(1071,1085498366644265136),(1072,12886081569),(1073,1117010367009726510),(1074,1071985917487980717),(1077,8080516165936191045776),(1079,70730351788228314701971594),(1083,102816753819802),(1084,13872496542212319518776),(1085,3416435),(1086,36574286205938771480215602),(1090,1071985919098314891),(1091,1071985919098216587),(1092,13872496541113814548536),(1095,1117027414004408500),(1097,14765433011),(1098,1058442130840731787),(1101,1071960626908471438),(1104,134155184119989),(1106,1103514963975757970),(1109,100616656593031),(1111,1523894),(1112,134155184119995),(1113,71939646493174924548374592),(1115,1094495120404332698),(1119,41210997066852412905024768521708699798),(1121,13872496542762007986201),(1123,9002983991055238496320),(1124,7084382990303103352984),(1125,75264635363109006095352008),(1126,29319808793404826892607514),(1130,74960522106096258303393944),(1132,1094477526070509718),(1133,1094477526070542490),(1134,869297544030929050),(1135,1117025764334338265),(1136,977398780709625990),(1138,1099011914909311159),(1139,8966117539351138853014),(1141,136905573990569),(1142,999919527894032538),(1143,1094498968359362743),(1145,70730351792736862400528588),(1146,129757137608891),(1147,109412682498185),(1148,29319698144468883111936022),(1150,134702725243050),(1151,299615645461932312132019552281),(1153,29319698112943136233275424),(1155,1035925232752582790),(1157,7932924206094562181166),(1158,869297544769020057),(1161,1697919189174255696),(1169,13208413754460270772294),(1178,136905506963666),(1179,136905507045596),(1183,6420115518126182506542),(1185,16175161566),(1187,240188175867049786649616834577),(1188,71939794188743398680805580),(1190,8781496958631842013354),(1191,101167352135815),(1192,1121530462130938039),(1194,8966117537150907105427),(1195,15772475614),(1197,968374537145409671),(1198,8855306452925152616608),(1199,106115489013809),(1200,8781442908838840983698),(1202,72542670448848202592682128),(1206,3039579),(1207,999917328870326343),(1210,125359158263965),(1211,133605830910133),(1212,1085498367919333552),(1213,73450951463264434129682638),(1214,133605831139541),(1219,106115422830746),(1220,986391685037965469),(1221,8929066404872709161106),(1223,1058449279075721355),(1229,1094477526137757862),(1232,1121502422705299632),(1233,8929061901822569136274),(1234,1121521666105114777),(1237,129207381745837),(1238,136903963140277),(1240,15973703895),(1241,8929070911221921120426),(1243,842273747780214938),(1244,1121523865061089449),(1245,1121523315305275561),(1246,601707171482019217629267410998),(1248,9187573048775831920855),(1251,1094478076094898330),(1252,75264598451599862023159995),(1254,869297544769175725),(1257,1058466323519676623),(1261,15503966415),(1262,12987016787981905403921),(1263,34156139337730741036646417),(1264,34156139337732942207516704),(1265,995415378108162204),(1266,106115422896298),(1267,1121502422705299616),(1272,36574286124867380446691360),(1274,15973671119),(1277,15973703887),(1281,34155991763778151360233489),(1282,12618090910408166268950),(1283,8966104026902922125513),(1284,136903694680245),(1286,133605428265141),(1289,129755325620317),(1292,116009685147786),(1293,846779546028163211),(1295,1058448728716075162),(1298,100067639132328),(1299,120409073991837),(1300,29319808829438021958082586),(1301,133605831155925),(1302,8781442908838773792903),(1303,1058449279075868826),(1305,1094503917571219669),(1306,8892402596458196713614),(1307,8781695141208057569449),(1309,1094478076094881962),(1311,100059182276633),(1316,103366643761299),(1319,869296444452053046),(1321,1121529913046163639),(1322,1103503417291391130),(1327,98416425255046),(1328,8966135548799832473746),(1330,69521425950599287017750662),(1331,1094498968963571890),(1332,1094498968963571893),(1333,1080994218401956011),(1334,73450582456316567458594962),(1336,1040432681274695830),(1338,1098998170074448028),(1339,71939498793112749145948328),(1341,1049460773398061206),(1344,4908892835657731691631724427624587),(1347,8929296117045101379750),(1348,106115422330973),(1350,68915892971992665942253714),(1351,1491040),(1352,8781496958631842013357),(1356,299616249703458678613349761050),(1357,8818534579561804955823),(1358,1121502422637977753),(1360,1117025764266959021),(1361,1117025764334076084),(1363,8486466149785069477952),(1364,102816753819818),(1366,1071958427885191337),(1367,58035339234529919429312576),(1369,8929066404873380405418),(1370,9003087596936681054346),(1371,15369715868),(1372,32342344752912628822712334),(1373,1117025214175502509),(1374,106115154485424),(1375,1089998668676251814),(1376,15772401839),(1377,833262149740863630),(1381,29319698108434585984573454),(1382,15503966383),(1383,36574175471427282584936465),(1387,71032730812578761746538634),(1389,73146948904731627220058258),(1392,16175194339),(1393,136905507045564),(1395,102816485359786),(1396,100065357152390),(1397,8781708649256550097071),(1398,16107618416),(1399,12550848672),(1402,36574175493945280184918033),(1403,67103352950441142543122578),(1404,788223404620783751),(1407,1071953480082710663),(1416,1067475718978773158),(1419,106115422945456),(1422,136905036882101),(1424,4827778044664619290737872855204008),(1425,1121502422638133417),(1428,8929061902373466046630),(1429,9187347846252058771629),(1430,1121502422369714342),(1431,1076488417939357864),(1432,9150404799260976144438),(1435,1121523865061171383),(1443,106115221545133),(1451,71939757268233653497479372),(1452,7121276478999942758446)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1872411 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc6e15d803b155d 0x3ac3a887e70d75 0xcf618d80e301e6 0x62e007818b0eb1) (w 0x111c0d987fb0485 0x2dc058874f0dde 0x1d643ab81d9014a 0x125424f85208487)) (q (w 0x1d4416384790eb6 0x3b407a80490d76 0x1d5c0b7817305c6 0xcf21abc26d0366) (w 0x5c133874f02e6 0x90c1ab86ef0462 0x1bba19ec0d90eb2 0xd5e167845706c2))) (q (q (w 0x1d64267833d0315 0xb34275418b801e 0x5cc557800b05c6 0x9b442e822902ae) (w 0x2dc21580d904d6 0x10d421d874f0d46 0x4219ec7570866 0xcf40c583618242)) (q (w 0x3c3af83570d76 0x2b0c4cd418b894a 0x3d402084f502e6 0x1f3c15d82c9059a) (w 0x172219ec2330366 0x1d3c05484470ff6 0x4419e86ef05b6 0x1d643ab81d90d46)))) (q (q (q (w 0x9aa0ecc2e106ae 0xb840ec80d90486 0x36416a41d98466 0x10d421d874f0d46) (w 0x90c1b081d88487 0xd5c0c586bb0466 0x62e007832b05c2 0x62c0ecc2e10e69)) (q (w 0x1d720c5c02d001e 0x62e007818b05c2 0x6be17181af0af1 0x48435d80eb06bd) (w 0x8c40aa42e38d92 0x1b221abc2b9056e 0x6dc1aa435f8b62 0xd8629e83b086ab))) (q (q (w 0x1a6a1bdc0b907a9 0x8c415d4315862a 0xaa21d8c1b50723 0x11c40ae8161018e) (w 0x4b43594161862a 0x1d3209bc35f026e 0x3463ad875101a2 0x62c00787a90ec1)) (q (w 0xc341fb851a8317 0x214c195430d87e2 0xb40ec418b8316 0xc361868a6483b3) (w 0x96a18ac6f9062d 0x5cc0f8425b841a 0xd5a195c531041a 0xd1c06f43579436))))) (q (q (q (q (w 0x2a9c3a6435f8686 0x5860b087ea87e3 0x26604c809b0af9 0x7d40fb819b0555) (w 0x1156002866287ef 0x15f222bc1b30575 0x2a0211ac23507d2 0x255226ac00901ea)) (q (w 0x135e0b681590c3e 0xdf21b5c36b09a9 0xc9c3cc40ad815a 0x23ac4648574864f) (w 0x9cc38e437d8b5e 0x7c00d842e84e7 0x1aa413e86d2885f 0x84c344427d8a02))) (q (q (w 0x1a8c08e86c889ab 0x49434b411d8d76 0x13ce2548b5689d7 0x232a27ac3890ccd) (w 0x12f42b94325864a 0x47c27544bd8b56 0x140619487d489d7 0x1d4c35e811f0da5)) (q (w 0xc242df411f826e 0x9bc2b6834f0fc2 0x4e40bf867d065a 0x171c06d8287016e) (w 0x213421084c2826f 0xc262e384a90956 0x12a628c852b12f1 0x12841c6897d0911)))) (q (q (q (w 0xc2c4f144ab92f6 0x14562c5832c8a13 0x145225ec4bd0859 0x25242df821d042e) (w 0x9aa10bc5190952 0xa3414381390786 0x85c4ba4139816e 0x85e16c848709e6)) (q (w 0x19f210ec1430661 0x1aca143c4a10a8a 0x4742758699025e 0x8bc0d58656823b) (w 0xcc61dc8946825f 0xada1a2c34515ed 0x2582097c2b9025e 0xf0e07680eb02aa))) (q (q (w 0x2362254c7d70ded 0x552275c1830176 0x1f3c4e3804701d6 0x5ec21188d88a2b) (w 0x6042654517867e 0x9a228dc53b0666 0x1486119801302f6 0x2a293c4eb0a29)) (q (w 0x4ac198452b8af6 0x15ae07e83008663 0x15d61c683831059 0x10161fc8405067d) (w 0x15f21acc3590b95 0x10c3eb4345868a 0x1c9409686c48af3 0x6cc2b38154825b)))))) (q (q (q (q (q (w 0xfa42b789e5056e 0x18b40444581858a 0x2792044c2c509a6 0xd122c1c2c50d82) (w 0x160a044c0890b02 0x17ba1a2c3e90ade 0x253411782030412 0xb1440a81b513ca)) (q (w 0xe3428345818b8e 0x141e4be84890706 0x253411782090cad 0xb1440a81b513ca) (w 0x25dc27f83988b27 0x142422780888b3f 0x172442984a712fa 0x22640b87d3115e))) (q (q (w 0x2c5c5a389770dd1 0x16c640b80d9094e 0x16c40448ac1102d 0x22645787d30b92) (w 0x154c466835b0a99 0x4454780e50b02 0xf241e78817081e 0x46c3e9840b0112)) (q (w 0xcc2044c8af15de 0x1cb434283c986b6 0x2a3c4c382eb036a 0xf3c40b840f0022) (w 0x2bbc04480fd0286 0x22645784750fa6 0x2f22c0c19b0789 0xc941fc84bd0ace)))) (q (q (q (w 0x261c524850914ea 0x23ac14c829f0cd6 0x20541c6843f103a 0x1f4c01b82c504ba) (w 0xa7e0448585115e 0x34c0ab80ed0211 0x33e53d8501019e 0x33c2e3894d01b5)) (q (w 0x754419837d046e 0x134c3168a6b0946 0x16ac26e84e1078e 0x16141678815087e) (w 0x13fc554832c819f 0xe9c06782390a3e 0x25d42c28487078e 0x261a067c2cf102a))) (q (q (w 0x77c335862d0ad6 0x16ac27080cf0532 0x25d421f83c7074e 0x121416789c9102a) (w 0x2242c2829f090e 0x1a043e74089915e 0x8d447285b9138e 0x34e2e48ae1019f)) (q (w 0x11e4e380470f9d 0x582084cacd0e01 0x23944ad85b9008e 0x102c08484a30a7e) (w 0x76406985c90466 0x12fc53240d38112 0xfa4058823509ae 0x34c002800905b6))))) (q (q (q (q (w 0x17ba069c0890b92 0x42610380750732 0xd94154805b02bd 0x42406d82530bde) (w 0xc542aa84eb09b6 0x1014119840b09ea 0x16e1c683890b8e 0x2364212861f0f85)) (q (w 0x4262e3817f067a 0x208c1b285b90a2d 0x8cc45f41618466 0x75405c80f683ab) (w 0x42412981610952 0x142455b84eb026e 0x4262028489071a 0x16c08484a3019d))) (q (q (w 0x34c55b85090912 0x16e04481d9080a 0x6ec1a580db0a01 0x11c4ad85d5062e) (w 0xb3c28a87cf102a 0x8cc202805b090e 0x1c0202dc08903b2 0x6c2067c05b1582)) (q (w 0x17bc30f88d902f2 0x15d428682530372 0x12ac244838d0706 0x10142058ab70a0e) (w 0x34e2e380890b32 0xa440bc859f0551 0x1f3c05d85d511b2 0x121c16784f30a2a)))) (q (q (q (w 0x76406785c701a6 0x87202dc08900b6 0x188c2dd86b905b2 0xc4c09384950c62) (w 0x1bfc34381390d42 0x1cf436383230662 0x1cdc39f847506b6 0x111402983bc819f)) (q (w 0x14e28c82111576 0x9c40fc816f0779 0x133c47f8549096e 0x1d040298745076e) (w 0x1cdc28384ab093a 0x174431887a30b8e 0x49c18984950c6a 0xc8c37f81390d42))) (q (q (w 0x1cf4363873f0e92 0x1cec0678743001e 0x11d4016808900b6 0x4ec4af85f280a7) (w 0x85c16c8287043a 0xc8c37f813900a6 0x1d0c00785c70e7a 0xb439f873b019e)) (q (w 0x10b2029c08900b6 0xa3425184c1089e 0x5c05c823507aa 0x29d42848583068a) (w 0x33e16284050466 0x41401c85390ce1 0x14c119805b019e 0x255c28140cf8112))))))) (q (q (q (q (q (q (w 0x27940da85c91286 0x2ec31341098466 0x414293851508a6 0xc1c0da810901a6) (w 0x8cc16289e5019e 0x14e044805b00a6 0xb2416685210659 0x294c2758159008e)) (q (w 0x11e2c2833f07d2 0x4c40e884f04d5 0xcfc02384a30b32 0x4e2c28a530466) (w 0x18dc30f80e10945 0x54411e85450412 0xc8c16982d70dfe 0x254421f838d15c6))) (q (q (w 0x1cfc0ec828f006e 0x22402985850026 0x2e40aa4013805a 0x9aa023c26f12b6) (w 0x14e22f83751552 0x14c0b98aad04d9 0x177c00540538b8e 0x67c021400b8992)) (q (w 0x171c00581731372 0x10e080852a8017 0x9940ab801b03ed 0x6c061405b8462) (w 0x171c0f688188113 0x29c05686c48187 0x1a64175869e814f 0x7600e8188815b)))) (q (q (q (w 0x33e14e829914ed 0x2c5c16282991365 0xa6440a82aa81a7 0x2c5c1628b2301a6) (w 0x6d41fd82c681a7 0x26ec47084c681c3 0x19d40b6410189be 0xd2c1ba819b07be)) (q (w 0x5fc29d8a7104de 0x7bc149844a820b 0x5f44ad826d1346 0x522084c0050176) (w 0x51a028c07f00a2 0x3d40d7412785aa 0x4e62988a34826f 0x2fa09dc0f10b11))) (q (q (w 0x20a0b0c0030012 0x35c050405180a2 0x43c08684030492 0x2415c82b7007a) (w 0xedc41c403d81da 0xd241a180c08107 0x9a402d826c8143 0x30629b81b502e6)) (q (w 0x34206bc1eb0a1d 0xe5408981170c52 0xe7c08a80d0821b 0x187430c86110c4a) (w 0x3461ca810d082a 0x114418f835b0d92 0xfc4285410d89de 0xf4c19f875e8227))))) (q (q (q (q (w 0x129c12783f6822b 0x5e62ea88ef067e 0x14c43ac80610eb9 0x1ac43ff41898a76) (w 0x36401184cb0eb2 0x18440c483f70512 0x1b2402e81190bc6 0xb439a87010e9e)) (q (w 0x1f4c13787d30eae 0xf4c30b84108363 0x5b42d0833f0cd2 0x84c18241d5899a) (w 0x17943ab81f507ee 0x76601687350e02 0xf5c3fd81f50446 0x9c438083230eba))) (q (q (w 0x1b2406c86a30152 0xa4043835883bf 0x13dc07488790056 0x189433480cb0192) (w 0x186430b85dd0c9a 0x281420486210c3a 0xae09180a907b6 0x38c3ff89fb0e99)) (q (w 0x48c015875110ee 0x7d40d382130d12 0x127c0ef853103ee 0x93c3b088e50ebe) (w 0x1d540b281670512 0x1d6c3e9874b0dda 0x1794251875904e2 0x2a401687350e02)))) (q (q (q (w 0xae36480d90d46 0x1a2407181230ffd 0x7bc0e582050572 0x1d841498655155e) (w 0x14c43fd875d07ae 0x1cd43ab802b07ee 0x1f4c3808323005a 0x1a8c054875904e2)) (q (w 0x182015c6c901b2 0x48c02e81191076 0x81415c868901c6 0x1fec0f7875d0396) (w 0xfdc32a8aaf0a62 0x10e43b082890526 0x1cd43ab80a90056 0x1c0419186c9005a))) (q (q (w 0x1d6406c86a30fa6 0x56c037889a8057 0x1862158369091e 0x8c4030809b0635) (w 0x54c00b82890caa 0x5cc016873502fa 0xe42030c7d30e02 0x54c00b8289155e)) (q (w 0x5cc016873502fa 0x212043c7d30e02 0x52419b81d10682 0xda447b848f129a) (w 0x3ac04d842d0856 0x2abc0308205010e 0x5cc0bf82890caa 0x5f40a9801701b2)))))) (q (q (q (q (q (w 0xb439a87d30e02 0x1d84121875280c3 0x54c118843300c2 0x1cd43e9870102fa) (w 0x5cc18d4085805a 0x1c040be81530462 0x21e01687350fa6 0x1d3425d848f12dd)) (q (w 0x1e8c3ad83dd093e 0xd4c31884930c46 0x1d7c23c8131092a 0x169c21f833f0ea6) (w 0x1b243ab834b00c2 0x2140bf875902de 0x1aec079875101c6 0x5c06c80eb023a))) (q (q (w 0x26c1b4802d0e6a 0x1f4c0be8153010e 0xd6c3a640618e02 0x3260c58131091e) (w 0x1d4c06480e10eb5 0x93c126833f094a 0x47403086550512 0x26c06c87510d76)) (q (w 0x5c07180f301d6 0x1cd40a98085010e 0x5cc0bf817d005a 0x1292030c7d30e02) (w 0x14440e9834f0f9e 0x1d6c0da882d00a6 0x171c3ab835306b6 0x21e0728130810b)))) (q (q (q (w 0x1d7420380e70aad 0x16403288370296 0x195c1fb81a30336 0x5541588229055a) (w 0x1841bd826f04da 0x1cd43ab80530366 0x171c3e98701005a 0x16441b40c9827a)) (q (w 0x56c3ec81f70eba 0x15ec165858900c2 0x124406481630356 0x1cd43ab8395010a) (w 0x171c3e98701005a 0x12c2064c451027a 0xb2c0ad815f02fa 0xfda065c1ab0af6))) (q (q (w 0x9b40aa822900d6 0x6cc2e383d504de 0x19541e189b681c3 0x3840be817303b6) (w 0x1cd43ab80cb00a6 0x171c3e98701005a 0x55405c806081cf 0x5f401687350366)) (q (w 0xdd457387010fa6 0x1cd43ab81730caa 0x3a63e98701005a 0x1d7442084691405) (w 0x195421d825b033e 0x18c12387610d12 0x1a8c09e88190016 0x109405b81f90dde))))) (q (q (q (q (w 0x7dc0f8801b083a 0x171c380875700a6 0x1cd43e980e906f6 0x32435d40eb805a) (w 0x1d84344843b1572 0xa4c02c80650d46 0x195c13683f71156 0x11c3ad80bb0452)) (q (w 0x3ac0da81b302aa 0x1cd43ab80e906f6 0x171c3e98701005a 0xcc2023c48f0e9a) (w 0x2ec34480850dd6 0x7c437780650396 0xdec58880c303ee 0x1d342e387d30d92))) (q (q (w 0x1c0402381ab091e 0x1362064c02d0e6a 0xcc434480e980c6 0x1842bd86bb08f2) (w 0x1b240168735010a 0x1d342e387d30e02 0x1860648047091e 0x2e4132808f02bd)) (q (w 0x11c064817d00c2 0x1f4c380802d0e6a 0xb9c15d40478b8e 0x171c0d580cb011e) (w 0x54c049803a80c3 0x994030865502fa 0x1d4c3a880470922 0x1c040b9802d0e6a)))) (q (q (q (w 0x454514403b8fa6 0x216016873503d2 0x2142198435118d 0xaec35d811f01c6) (w 0xec0d984c90086 0x294131826500c2 0x1d3c01687350eae 0x1d4c3a880470922)) (q (w 0xee3e9870102e6 0x127c05cc6790ad1 0x1d6c1ed80c98c62 0x87c112875f13ba) (w 0x23c3ae87cf0d12 0x4e444d84d9039e 0x6cc03481a900a6 0x1c0401687350eae))) (q (q (w 0x11c3a785c70fa6 0x23e07386bb08f2 0x1954251886502b5 0xd4c1e9824f11de) (w 0x21c51480850ebe 0x1a8c054843703d2 0x54c118826b01b2 0x1aec08f80e5011e)) (q (w 0x5cc3ac803b01ce 0xb439a817d02fe 0x171c3e987010d92 0x1d4402384910e9e) (w 0x1a40ab403b8ea6 0x8a41fb80858962 0x9bc13683d501c2 0x204405740878b8e)))))))) (q (q (q (q (q (q (q (w 0x10dc3ae86890822 0x1a8c106820b07b6 0x1f341de875f155e 0x297c119822900b6) (w 0x1b24016873504c2 0x1d3c2e387d30e02 0x1d8202dc0a5008e 0x93c42084cb03aa)) (q (w 0x6d41fb802b0512 0x171c258801b0046 0x1c043e98087014a 0x9c43ab802d0e6a) (w 0x1d64567875c811f 0x21043b086890756 0x66c1d280670746 0x341fb81a30526))) (q (q (w 0x23c3778187048e 0x9c406c86a3086e 0x171c02d826900c2 0x21c3a880470e9e) (w 0xb439a87010fa6 0x124401d85ed0eae 0xb439a8751008e 0xee3a985c70e02)) (q (w 0x119c0d8817902d9 0x91c43b818701c6 0x7641fb813d0d12 0x1f4c3ab826901b2) (w 0x12343a6848b0ea6 0x1c042e385e50076 0x11e052802d0e6a 0x1ed41f8805d1595)))) (q (q (q (w 0x15c409e84cb0d12 0x1f34011816d09d2 0x297c11982290cae 0x1b243ab804704c2) (w 0x1d3424587530fa6 0x6ac2f2803b091a 0x1cd42e381f70366 0xdd2023c701005a)) (q (w 0x6ac023826f09da 0xb439a875703ee 0x11e2e387d30e02 0x5b407c80650225) (w 0x6d40d981dd02aa 0x1643a6802d0e6a 0x18ec2e9811880b7 0x81c15c845b01c6))) (q (q (w 0x14c0f881cb040a 0x4f4054843700b6 0x9b41ea80d90d46 0xb439a875711b2) (w 0x171c3e987010d92 0x122c3a7848d0ea6 0x14e02380590076 0x30c0af82cd1491)) (q (w 0x1c0401687350356 0x8c404982ba80b7 0xc644208aa680c3 0x10d40058760810f) (w 0x67c04388f90866 0x1a2443086570772 0x20640318269048e 0x18405f86ef01b2))))) (q (q (q (q (w 0xb439a875703e2 0x1d4c2e387d30e02 0x12343a6848b0e9e 0x11c00d805b014a) (w 0x22ca005c03b00a6 0x23e4041808f8766 0x10dc00681a3010e 0x24c351813d10ee)) (q (w 0x7740aa83bd0162 0x6c02d800b0366 0x11c02c8053014a 0x1c0401687350eae) (w 0x1d3c3a985c70fa6 0xec246874d0916 0x111c047879e8017 0x3a4377400d8b8e))) (q (q (w 0x36442e85410d12 0x2a408b86a31596 0xb439a8757014a 0x1d3c3a985c70d92) (w 0xfc40b9817d0e9a 0x1f4c380800b02fe 0x11e01d848d0916 0x1d741dc84d50019)) (q (w 0x20f4223879f099a 0x1d343a78753008e 0x5fc1f8875902de 0x122c3e987010016) (w 0x1322006c03b091a 0x16bc37780f50a9e 0x1a8c3b080d910ba 0x1cd42198437086a)))) (q (q (q (w 0x122c3a78753005a 0x2c0b9817d0076 0x4ea023c7d30e02 0xb8c4db8053955e) (w 0x5cc023800d023e 0x1d4c01d800b02fa 0x1c0401687350eae 0xeec344400b8fa6)) (q (w 0x19d4195820b0eba 0xe741ad875b036a 0x1c040168735073e 0xff420a400d8fa6) (w 0xf6c006860f0ffa 0x1c040b9899b0ebe 0x3601687350fa6 0x2a9c043819f0725))) (q (q (w 0x1d6c1ad80d08077 0xec00680590bca 0x1d3c1ed84510d92 0x1c040b9899b0ebe) (w 0x3601687350fa6 0x99a023c38106c1 0x11f4377823100c2 0x1f4c38081730962)) (q (w 0x1d4a02dc02d0e6a 0x4a437740838316 0x1c040d987d300d6 0x248a047c02d0e6a) (w 0x16a419c40af8cbe 0x15c43c180470c9e 0x6cc0da816d011e 0x343a687fb00b6)))))) (q (q (q (q (q (w 0x266c005832308a2 0x1cd43e9870102e6 0x297c134400d805a 0x23e00585c8808f) (w 0x1982058c7010a7a 0x21ba061c2310562 0x9a2065c0f3012e 0x2c0d980b10186)) (q (w 0x1f4c38081731336 0x343a8802d0e6a 0x10cc21c818e8163 0x1741dd819f01fe) (w 0x2cc34481ef0d46 0x5cc3648af90036 0xec195875d0e9e 0x1c043e9805b0e9a))) (q (q (w 0x248c0c740d1814a 0x183c07f86410866 0x127c02e81890776 0x67c10587590d12) (w 0x19740fb81ef108e 0x18406886ef01ea 0x1d7c00586c9014a 0x1d443a781731336)) (q (w 0x1d6c0168735001a 0x1d3401d832b0eba 0x1c043e980b100b6 0x1f4c380817304da) (w 0x20b41b780c08077 0x20d432885470a26 0x21c34483bb073a 0x67c105875d0e9a)))) (q (q (q (w 0xcac02d805903f2 0xec0da85e50cea 0xb439a800d0ea2 0x363e9870102e6) (w 0xc642a3860b0739 0x1a2442085130776 0x7e40cf84a5105a 0x221c02c804500c6)) (q (w 0x5cc29b85e50cea 0xcac3ae847d0e9a 0x1c0401687350366 0xfcc2e5403b8fa6) (w 0x151c1bf80290116 0x1dc03c85690aca 0x176443d86510232 0x185430688350ba6))) (q (q (w 0x41c04f40298246 0x3d42378357009a 0xe6c1a9835b0ea2 0xeec091833b0052) (w 0x794105868900ba 0x1d2c376875503f2 0xd40b1800b0d92 0xcac3ae847d0e9a)) (q (w 0x1f4c01687350366 0x1c0429d8759093e 0x10642d780828053 0x1d4423786390b72) (w 0xd5c022853b0016 0x6cc01481ef0082 0x1a8c01d875b011e 0x29400b86ef016e))))) (q (q (q (q (w 0x266c3af8269044a 0x9b405d802d0e6a 0x1f4c006870102e6 0xd408885a4806b) (w 0xd5c34483bb0246 0x7bc02c804100c6 0xec3ad808f0052 0x11f4195874d0eba)) (q (w 0x2dc37786a30366 0x9b411280a50176 0x1d7c006801704d2 0xb439a81731336) (w 0x363e987010d92 0x1cd43e98757035d 0xb242d64029805a 0xee0168735006b))) (q (q (w 0x1a2402e83bb0221 0x7bc3ec82050eba 0xec15a826506ea 0x10407686bb023a) (w 0x1f4c36487570052 0xb439a81b30012 0x1d4201dc0a50e02 0x1d5c05b803b026e)) (q (w 0xb439a800d0fa6 0x1044238758809b 0x1d441ed8029021a 0x1d5c026874f026e) (w 0x1cd40d9800d0fa6 0xa63af8701005a 0xb439a80350569 0x7c420981f6806b)))) (q (q (q (w 0x14dc0d9826506ea 0x1042c38884809b 0x1d6c29b804d0576 0x343e987570052) (w 0x1c0401687350366 0xf6c2a8874e8053 0x25b422c404d87a6 0x127c1ad804d0ad2)) (q (w 0x1243a882c70eb6 0xe5400580e301ea 0x89453884a50eb2 0x6cc3af8029006a) (w 0x34380802d0e6a 0x1d5c3e981af0fa6 0xa60168735001a 0x6cc01482330069))) (q (q (w 0x1f4c380802d0e6a 0xec42514029801a 0x5fc50c809311de 0x1362ea899b0dde) (w 0x1d6c02dc3db0219 0x129400b8ad70e9e 0x5f40bf86ef0eb2 0x1f4c380802d0e6a)) (q (w 0x1d7c2288029072a 0x5c05d86ee80c7 0x132a00bc02d0e6a 0x5b402d87590a76) (w 0x6c01185e50eb6 0x1d7c380802d0e6a 0x18c00b874f008e 0x1c040168735009a))))))) (q (q (q (q (q (q (w 0x1f4a023c0290fa6 0x9b202dc04704d6 0x11c02d823300c6 0x11e3e9802d0e6a) (w 0xc6a02dc26d0fa5 0x5f4377823101e6 0x1d44014800d00b6 0x1c040168735008e)) (q (w 0xec4065405b8fa6 0x20ec08c406381e6 0x38c02e818900f3 0x72c10282b90d12) (w 0x22409d81ef023a 0x1b243ab83750186 0x1794059874f014a 0x18c377817d0036))) (q (q (w 0x1c043e9800b072a 0x5f4134802d0e6a 0x13400b80630dde 0xa4023875100b6) (w 0x1c040168735072a 0x36006800b0fa6 0xc8c00687fb011d 0x2abc1448082801b)) (q (w 0x34005802d0e6a 0x1c040bf817302fa 0x9bc0b980350fa6 0x1d7200bc7d30e02) (w 0x10e41eb802990a6 0x2a4138800b0e02 0x3406c86c90d46 0x6240718078808f)))) (q (q (q (w 0x2abc2e482cd0572 0x11c3b08293000e 0x1ac032874d0d12 0x2b343ac802b00b2) (w 0x8a400587010eae 0x5c118815704be 0x2a401687350fa6 0x36408e86c90d46)) (q (w 0x2b5c3ad4047801a 0x1cd422883db021a 0x289a026c74d005a 0x1343a883510186) (w 0x1d64252802b00d6 0x3412f800b0e02 0x8cc3af823102ae 0x102c01687350fa6))) (q (q (w 0x2c00b8acd008e 0x133c01440478e02 0x9c400587010b42 0x1d5c0294029801a) (w 0x127c05c866880a7 0x19d43b0875b0052 0xf4c029819b0526 0x10bc22a82410866)) (q (w 0x2b343ac875f044a 0x8cc114823102ae 0x1f4c005800d002e 0x1d3c01687350e02) (w 0xc640574029808e 0xf4c01387610ad2 0x14c43781a10526 0x1d7429e822501e2))))) (q (q (q (q (w 0x1d6c24f83f70a62 0x2b343ac80290bca 0x8a412f823102ae 0x1d5c380800b001a) (w 0x1f4c00b82330ebe 0x2ad2029c02d0e6a 0x2441548ac3055a 0x17941fb80470e9e)) (q (w 0x3406c822904be 0x8cc3ab87010016 0xb439a87d3002e 0xeec375862e80b7) (w 0x162434480e300ba 0x2abc0e581cf040a 0x16c1498109000e 0x1d74029875106b6))) (q (q (w 0x179429887fb0eb6 0x1b243ab802907ee 0x8a411987010646 0x8c40ab800d04be) (w 0xb439a87d3002e 0x10f2014c0470e9e 0xc641ce860d10f6 0xcc2b3805d0776)) (q (w 0x72c10282b90d12 0x4243ae8007155e 0x14c43fd875b0526 0x1b241fb85e500b6) (w 0x1d643af82250646 0x97c1188157159a 0x3400b82330452 0x1cd438087d30016)))) (q (q (q (w 0x11c3a78757005a 0x3243e840298052 0x214c3a9875b0eba 0x1a8c00587011582) (w 0xf4c219800d01b2 0x10bc03282410d12 0x1d64023874f0052 0x8c40ab875f159a)) (q (w 0x1cd400b82250466 0x2c3e98701005a 0x1d5c0828082802f 0x2c3e9802d0e6a) (w 0x36400b87010006 0xa4c0d74029801a 0x1d5c02088db0052 0x5c0d9800d0fa6))) (q (q (w 0xa6380802d0e6a 0x1f4c0fb825f0069 0x6cc00680291586 0x1c040168735002e) (w 0x1f4c3ab81368067 0x5c0d980291586 0xb439a800d0e02 0xc34015874e808f)) (q (w 0x34005823304be 0xa442380090006 0x1cd400b81b30fa6 0x11c380853d005a) (w 0xa45618033006a 0x1cd400b81b3001a 0x1bba00bc701005a 0x1cd403082bb0082)))))) (q (q (q (q (q (w 0x1f4c00b8261005a 0xa040154029801a 0x5c13180d90816 0x23c29d800d0fa6) (w 0xa4561402b8e02 0x1bbc3a881b30076 0xac3a780bb14ce 0xb439a88ef012e)) (q (w 0x1f4c00b826101b2 0xc8c3fd84a7001a 0x1c0404785370eb6 0x2b0c01d87508067) (w 0x6cc15d802901ea 0x1cd41bd80bb0dde 0x98413180d9005a 0x1fec00687d3002e))) (q (q (w 0x23c29b875b0646 0x18c3a840298e02 0x1d3c0b0804d0056 0x1d64019875f0052) (w 0x23c29e853b094e 0x2c00680d9002e 0xb439a87010fa6 0x360bd81008017)) (q (w 0xebc1d485350155 0x18dc4e0881c802f 0xae12685c08053 0x26ca019c38306e1) (w 0x139c13940359552 0x4f409287528077 0x2e170800a8083 0x11e2e3809d03e9)))) (q (q (q (w 0xbf2026c28b07b1 0xafc1d6804d037e 0xa6c486405382d6 0xb04101894c80b7) (w 0xbac36740618356 0x740f840638e42 0x2a242a3401d83e6 0x1e61df849680cb)) (q (w 0x12c2041c3b70931 0x19403c40878302 0xf940fd4065877e 0x6ac269824b04ee) (w 0x22e0b383ea80f3 0x23e16488fd0b7d 0xfb2048c3991545 0x25e1fc84610136))) (q (q (w 0x26e0168aef0e35 0x1caa04ec12b0d89 0x297a04fc7331112 0x2a62f28a1f0042) (w 0xc0417f819b0b89 0x12644088a048157 0x173431a40af886e 0x134a03bc0770932)) (q (w 0x2d1c00540b18fc2 0x2e61828276816f 0x2c82060c2c50015 0x14a064c5c701de) (w 0xb0419a4053850a 0x171c1d682030356 0xdb40db82c681a3 0x396175801081c3))))) (q (q (q (q (w 0x19bc0dd8b2b0475 0x32073c2b9056e 0xc740cf817b0c06 0x70c2e2800300be) (w 0x1792006c28f0cde 0x6d429b81f30326 0x170447e89b280bf 0x1b613a806c81d3)) (q (w 0x27341d681c30b22 0x216c00d82290cae 0x1eac03640eb84c2 0x98442d8b230b22) (w 0x2c5a036c01b01d6 0x984075806d0412 0x3ae29b8aea80db 0x99411480470015))) (q (q (w 0x98442d8677026a 0x1c14246870881df 0x1c1c1df8447015e 0x1a0c34e87150e2e) (w 0xdc19182e90e16 0x3e6219827d0016 0x69407c821b0015 0x3f40a440f9869a)) (q (w 0x73415c85c300fa 0xb3402885c5039e 0x1442c88b1680a3 0xd8c0a340518452) (w 0x131458b89650442 0x2c03ec2cd006e 0x3e4003c00700a2 0x294119834d157e)))) (q (q (q (w 0x5405d813504ca 0x75c077885b0046 0x8a433b80b304c2 0x16cc272800680a3) (w 0x216c00a813500a2 0x2cc13081d701de 0x21aa003c2290cee 0x2c5c07389e70b22)) (q (w 0x8a41188233058a 0x1462c88302802b 0x4f435480410da5 0x10608d827d00a2) (w 0x1c0422380370e29 0x1c2c34e8707086e 0x216c02083230e22 0x2cc05d80ef04c2))) (q (q (w 0x2ba028c0a50cee 0x1c2438a8591127e 0x123401b80af962e 0x1c5c38387050e02) (w 0x144191870b0d3a 0x3bc05d80a50466 0x19dc059885b0082 0x25d407b405184c2)) (q (w 0xcb44d5852d101a 0x132c55f84df02da 0x171c42d800700a2 0x98411482310466) (w 0x1e33b802304ca 0x11bc45284f90b79 0x1414239405188da 0xffc2dc83ef0572))))))))) (q (q (q (q (q (q (q (q (w 0x143a028c05101f6 0x39e1ff85b508c6 0x39c2e1840d0b81 0x5402882af0562) (w 0x562e482310466 0x2a3429e80c303dd 0x8a411882330bca 0x99442d85c9002a)) (q (w 0x2ec0598261026a 0x1e00580070cee 0x5654680a303dd 0x1a7438b80af0e0d) (w 0x10400a83230e16 0x1c005803710b6 0x29411482310466 0x2cc130813504ca))) (q (q (w 0x2a003c6770176 0x269405f4051806e 0x5400540a3887e 0x216c13282290462) (w 0x1b400540af84c2 0x44435a40af815e 0x1a0c076805d0776 0x342c8811b130e)) (q (w 0x8a41628b1713ce 0x98442d8007014a 0x1b0c38280510e2a 0x1c4c119816d0e02) (w 0x1c2407a8986817f 0x8cc0b680bf001a 0x1c58b885b0452 0x3613080af0e02)))) (q (q (q (w 0x3405fc98f028d 0x2c5c2c882c513ce 0x1c04130885b000e 0xb1405f400d815e) (w 0x4cc0768146817f 0x3405f853f0b92 0xb1458b89e70b22 0xc11880af0e02)) (q (w 0x98442d8051000e 0x14cc1108a12801b 0x3542d984cd033e 0x4844f381f90b22) (w 0x1c1436182c5162e 0x5438586b50e2a 0x8a4118806d153a 0x98442d805104ca))) (q (q (w 0xf2006c00b001a 0x6e406b403d890e 0x36191800c815f 0x2fe25a81fd0efd) (w 0x14242d98b2f0b91 0x51c2e180d501b6 0x1714021822101ea 0xbfc58b885b035e)) (q (w 0xf40a34043858a 0x67c59b83e10146 0x216c001804302c6 0x164416282ff162e) (w 0x8c40368015162e 0x14400382650452 0x1e130885b001a 0x11d4000400d8016))))) (q (q (q (q (w 0x19e445887090e0e 0x123424786170c46 0x21f438286690afe 0x127c26784650b42) (w 0x1c5438987110876 0x1b8c38b87030d3a 0xc8c06d87190e16 0xe40b6811b0892)) (q (w 0xa3c0488aa10a26 0x171c12c827104be 0x3441608163044a 0x1f2000c233006e) (w 0x58c00089cd0b22 0x606880db02d2 0x1c6438a86730e21 0x8c3da8abf0646))) (q (q (w 0x36c2bf8a5f0176 0x1c1c431861a802b 0x1c2c38b890b0e12 0x5445884750646) (w 0x9dc0258513131e 0x29400381470b3a 0x7e40c9819f0b22 0x10417f82fd0c96)) (q (w 0x13414582d101b6 0x8cc16288150cae 0x11da000c0010452 0x202003c05302e6) (w 0xb1400ac8230cb6 0x207c135894f000e 0x165c1478b2d0f12 0x5413540398002)))) (q (q (q (w 0x1c1628001129e 0x1e0008269103e 0x5625784ad04b9 0xbd415a4007800e) (w 0xa1406880c903f6 0xc8c5ac403d8516 0x16fc1c785c28083 0x1c2c34e87190876)) (q (w 0x724055811b0646 0xf402082c1056a 0x9c41468285002a 0x60008039000e) (w 0xa3408d831313e1 0xb45a3880b04e2 0xc4c16a8294800f 0xb400080750586))) (q (q (w 0x46c418824b002b 0x5442298399157a 0x134000802d000e 0x170c23a85bf0afe) (w 0x26c44fa8012800f 0xa2c1de40398b8e 0x11da01ec20902e6 0x1062e38a7705ea)) (q (w 0xf416b82d30401 0x102003c001000e 0x12b416b82d3007a 0x9fc57a80568083) (w 0x844107828d061e 0x171c53b847703f2 0x13fc22482c28087 0x2cc05d80890d62)))))) (q (q (q (q (q (w 0x2af408d804d0b8e 0x92c2f5845304da 0x400380411062 0x2782025c28504d2) (w 0x22540348053896a 0x46c289804b08e2 0xb9455e820f03f2 0x20c412585eb08a6)) (q (w 0x224c23a80070082 0x20c40a2828504d2 0xa1400080070082 0x95c2da84268097) (w 0x9ac0a38093011a 0x15e238822b0b2a 0x46c1c688930029 0xa144188abd08a6))) (q (q (w 0x12b4289804d0086 0x49a00ac0070082 0x384248803f021e 0x12941aa82c7110a) (w 0x171c2e0858b04aa 0x40c066814680d3 0x9ac03485b504ae 0x11d4070805280d3)) (q (w 0x1a41168893094a 0x7e408d80150a52 0x20c40ed805702fe 0x2af4107804b02fa) (w 0x1340218453050a 0x1c02084ad0a26 0x10c1428831028a 0x1040268513095a)))) (q (q (q (w 0x1a8200ac001000e 0xb43a08687159e 0x2d1c1388525028a 0xc4c0a787368083) (w 0x19c01687410e8a 0xa3408d81f30082 0x80c292834f0392 0x144c00a8b471016)) (q (w 0x1e00085c7000e 0x1e00380010769 0x17d4003828f168d 0x42fa40158002) (w 0x92c11e80068083 0xa14020826b048a 0x12e00380408087 0x163c20e80d50215))) (q (q (w 0xa1417c804b070a 0x10e2298abd0086 0xa3c3c4803d08ed 0x10400a80070b2e) (w 0x160459440078086 0x1c42140158326 0xa3c1b9403d8002 0x65443b81fa8083)) (q (w 0x30432d84fa8087 0x3a025c26504c6 0x2c596804d807a 0x2c006804c80a7) (w 0x15c025805280af 0x210c01682828097 0x12c42180070096 0x8bc03c404b8016))))) (q (q (q (q (w 0x12c42c180a9008e 0xc2b3806b0042 0x123c03980c50282 0x1724162865b091a) (w 0x1ca438f809b0a7a 0xb402586fd0e36 0x2c01b82ed05d6 0x3f40f5404b8022)) (q (w 0xb144f289871126 0xbb441786fc80a7 0xb74399405785d6 0x9c406c80cf0d3e) (w 0x19c0ee868505fa 0x280a033c53d0e52 0x1ccc4078449027e 0x71c045868502da))) (q (q (w 0x11c0fc820f0412 0x11e392872903ea 0xbf40ca824f1449 0x15fc033804703b6) (w 0xdc57681b50162 0x18404d811b058a 0xb438d853d0016 0x1cca023c725091e)) (q (w 0x3f453a8a9901f6 0xbec47e873108ea 0x2a34117889301c6 0x27944c38a49129a) (w 0x1c943918721008e 0x46c02b848d091e 0x1c7c04d82c50a7a 0xb437e871b0e52)))) (q (q (q (w 0x4400582ed05d6 0x14f400385c8808f 0xeb40b9837480cf 0x7fa034c26d04d6) (w 0xa3c145800f01a2 0x19c3b28069050a 0x1a600580470096 0x2c0238001001d)) (q (w 0x11c000800a801f 0xe240eb83d080d7 0x9447a8135002e 0x64c2c881cf120e) (w 0x2c5c32589db098a 0xa3c135826d0e1e 0x1a4382800f00d6 0x11c025803705da))) (q (q (w 0x1cda007c0110016 0x11c007884300ce 0x2682007c02d0016 0x17aa00bc2d7042a) (w 0x255c0d640258b1e 0x8a41428001044e 0x341364047957a 0x12e0b38ab2801b)) (q (w 0x9a2033ca6b0a52 0x12b4335400d801a 0x1ae167898880d3 0x3a036c05115d9) (w 0x122c3e240738aa6 0x1e629d8a3680eb 0x32a03ec48d06d5 0xf5c00740898012))))))) (q (q (q (q (q (q (w 0x2364c780ae8117 0x164a051c2890799 0x25c2bb40a58a6e 0x2a616282b71162) (w 0x2ae16682c90659 0x9a057c0f508ad 0x2ac2e0402780e2 0x1e1c00985bc80e3)) (q (w 0x2832055c4af095a 0x205420d40b185a6 0xa3c00a40b3858a 0xfd200ac165009a) (w 0x13414784df09c6 0x17a41d082688177 0x13414785970f12 0x5605d80148187))) (q (q (w 0x3541a680290899 0x20742718a2b04da 0x2ec0c681730946 0x1e245a38ac10186) (w 0xa6026828f0b2e 0x8b420f853b150d 0xe540b28a090146 0xa3c1368b2d001e)) (q (w 0x2d1c0cb40bb809a 0xf1400a80a30186 0x132051c04d051e 0x2c5c01e80290082) (w 0x1341478303157a 0x2b0405d80c28053 0xa3c5a3817f000e 0xa40518015009a)))) (q (q (q (w 0xf2438440079086 0x1c2c34187130d86 0x5c00780f50646 0x73c47a895708ea) (w 0x11c2e289870186 0x1e2400085c903c6 0xa3c00681930b2e 0x204003804d0052)) (q (w 0x11c2e28a490306 0x1e2400085c903c6 0xa3c00681930b2e 0x1c1628029009a) (w 0x2342318032802b 0x23d400a853f0a1e 0x30c4c387cf039e 0x17240f180470b8a))) (q (q (w 0x3416280010326 0x3c1ca8029000e 0x13414785970f12 0x1e0058001806e) (w 0x2c00088b1115d 0x2b5c443805e801b 0x166c44282b8802b 0xa9405b40178b8e)) (q (w 0x15e2014c2330cae 0xce0bb8079033e 0xc2432285c70052 0x15cc2d1842c8053) (w 0x105c2b785ae806f 0x61403082a1006e 0x94432b85c70986 0x8dc11980bd0612))))) (q (q (q (q (w 0xdc2108934806f 0x73c54840298052 0xe42e382cd0b86 0xa4184865701b6) (w 0x171c01480db0066 0xa428d86448053 0xb340de85c28053 0x132c0cc83a10067)) (q (w 0xa42be84210986 0xa618480390b8e 0xa401bc007115d 0xfa411b857c8053) (w 0x14004806e807b 0x24dc0e986568013 0x23aa020c83306f2 0x161449a8041082e))) (q (q (w 0x122c2af80ab0072 0xe40064041891e 0x2c02d8582808f 0x15bc01b803d0916) (w 0x160c005404d808e 0x16e01b803d0916 0x1e943d389130971 0x394399405f8f76)) (q (w 0x1eea02fc05f00df 0x12d402f87970d5e 0x64c0ce802680bf 0x17c54740278412) (w 0xbf413880510a26 0x235408d8143004e 0x170c411815d0016 0xe4026805b059e)))) (q (q (q (w 0xdc01e848f0052 0x15fc21084230082 0x2362013c0470ade 0x11c2b780270c86) (w 0xf2a013c0370846 0x156c291838b0682 0x2ab406d40478aae 0x170c47a82ad0546)) (q (w 0x6e400b404d8b8e 0xc19b830b0a52 0x171c1fb8644802f 0x123c245855f0156) (w 0x1f5c00f857d006e 0x25f42e38047002e 0x122c2af80ab0052 0x16dc01b857d091e))) (q (q (w 0x2bfc32240178ae6 0x5c216857d0b8e 0xdc477803d15d2 0x206406d80bc803f) (w 0x5c216801f0006 0x6540d1804d0b6e 0x10401e80390336 0x23bc2b9857d02c6)) (q (w 0xbf2001c037004e 0x2ac060800b151a 0xf4247848b0abe 0x9c00180370afa) (w 0xe013857d0c8a 0xf6200bc0c1006d 0x5c00581630ede 0x83442f401f806e)))))) (q (q (q (q (q (w 0x7c227830b0a52 0x122c24785c7002a 0x58c020803712fa 0xe400b85c30006) (w 0xc20b857d0c8a 0x191401983208007 0x7ec2a585ee802b 0x73c00e40178cae)) (q (w 0xb340d582330b86 0xc00a80170066 0x102c01480ab006e 0x122c24785c70abe) (w 0x15b403840038072 0xe401980030072 0x22ba00ac003065a 0x5401b40178002))) (q (q (w 0x13c4309839a802b 0x7e016871a803b 0x22c4162856d0389 0x58c0528036804f) (w 0x205a014c00b002a 0xa400580338002 0x15341ad801c8053 0x16400783cf00e6)) (q (w 0x144c104817103ea 0x122c2e388f5004e 0x540b1849d0072 0xc014800b0002) (w 0xe44504003806e 0x2c001858b0006 0x56127802a8007 0x7da00ec0030b91)))) (q (q (q (w 0x159c4c54027810a 0x20243964005800a 0x274c05083168053 0x122c1f382408057) (w 0xf63eb8a1e8073 0xc5a020c2bf1475 0x3a023ca330c8e 0x29542ac404d872a)) (q (w 0xf9c001846d14c2 0xf042dc857680b7 0x4072873080bf 0x14c4ae40718016) (w 0x40da80eb1366 0x8400d85e480a7 0x860da88fc8037 0x19203cca6700e1))) (q (q (w 0x5d2032c6510c62 0x230c03740318062 0x9c408c85e10f5e 0x38c02c83010236) (w 0x14bc02884d30afe 0x205403080cf00c6 0x405382c505fa 0x7400080ad0022)) (q (w 0xeec3dd872480b3 0x4269872f0afe 0xc0408d82fd04e2 0x1ccc3428051058a) (w 0x205406782eb1662 0xb1417e801d00c6 0x11ec20780110002 0x208409787d7145a))))) (q (q (q (q (w 0x6cc29781e700b2 0xb1440a8061129a 0x162c05440598002 0x10c0ca82b10166) (w 0x7d2021c2c5102a 0x253400e804300b2 0x7616282fd00c2 0x2cc4399808b0e5d)) (q (w 0x29c03184b305d6 0x1a1402e871e8087 0x44000804280b3 0x134c2c2876f04e2) (w 0xb1429782c505fa 0x24d2021c53b0a62 0xa9a02ec379012e 0x6ac46e805d01b2))) (q (q (w 0xbf400084a70086 0x1dbc00e4043858a 0xb1417e804300c2 0x1042c585d6803b) (w 0x84410482030166 0x14a00ec2c5003a 0x14241e84041858a 0x784260807d0752)) (q (w 0x14dc043802702ae 0x2b02013c4a5036a 0xb1451780f50922 0x1764ef86848087) (w 0x55c002845d12ad 0x129427e80270086 0x3f415a8a490082 0x134c28e8a2f036a)))) (q (q (q (w 0xb14000825d1162 0x2cc4ae820f003a 0x9ea002c2110412 0x64403b89df0382) (w 0x1ccc342805913e2 0x2a3c29986e70e4e 0x44007806d01ca 0x203a013c00105de)) (q (w 0x31c013804181ca 0x3f408d8001028e 0x174547402788ea 0x144c020806d01ca) (w 0x405f802711ea 0x46c11f820f03f2 0xadc2c7857f12ba 0x1410882c50496))) (q (q (w 0x1602682090166 0x68c0ca83970ab5 0x1e7401840278a62 0x142402a81470ace) (w 0x2cc43b801501fa 0x1dbc180848d004e 0x2442e482c505fa 0x6d405c85310366)) (q (w 0xbf400080d3006a 0x9e162801d000a 0x21dc00a845d0921 0x240788ada802b) (w 0x7d403d8491028e 0x29dc0d181950ab6 0x14c40138853002a 0xd43b781b50172)))))))) (q (q (q (q (q (w 0x1417e830101a6 0x7416288150002 0x140d5804a800b 0x160198001003a) (w 0x37c1af8019005d 0x12bc2c640098852 0x7621f8a08802b 0x1b8400382eb0e65)) (q (w 0x1428e801c804f 0xa640b58025163a 0x961f38070803b 0x1c2017c57700e1) (w 0x157c0b640318942 0x10e11b80708083 0x1292025c8b700e1 0x157c44740558abe))) (q (q (w 0x18e1f1807080bb 0x1c2037c93700e1 0x1e6403840778df6 0x1f62af88de80f7) (w 0x1c2040ca2b00e1 0x29b40384085940e 0x22e5348070810f 0x1c2046c9bd00e1)) (q (w 0x156403840918aba 0x2862af849a812f 0x1c2051c55f04ed 0xbdc038404f809e) (w 0x29e1798070814b 0x1c2054c2bd00e1 0xde403840ab85e2 0x2ce1bb8070815b)))) (q (q (q (w 0x1c205bc55f1365 0x4c03840998132 0x1d603a80708027 0xd205dc32700e1) (w 0x24d403840358abe 0x2fe2af80e8817b 0x1c2033c55f00cd 0xc03840b18162)) (q (w 0x14e2af80528007 0x1c2023c04700e1 0xf4038405f80be 0x3064738070807b) (w 0x1c202dc05b00e1 0x157c05c40398072 0x2e6012886e80e3 0x1c2061c53b06b9))) (q (q (w 0xb1458b852f054e 0x205c0058147041e 0x1cb2062caef00a2 0x1c8c00880c787ba) (w 0x110440b84810aea 0x3c35b8729018a 0x1c9424a86310c46 0x2bbc08d843308ea)) (q (w 0x442ba80c6818b 0xb438d800f102e 0x10fc240872308ea 0x125431886230e52) (w 0x46c21984750e4a 0x1400540118136 0x1c6c35b8011000b 0x1438d4011805a))))) (q (q (w 0xf9405040c7805a 0x205c050c00b058a 0xb438d8011135a 0x19cc061872a8023) (w 0x2c5c0fc81dd03b6 0x23f4010824f0082 0x23d42bf805d0a26 0x144036800b001a)) (w 0x1ccc06380c5102e 0x10cc016871b0022 0x23 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1581239),(1,14967038066),(2,1753275),(3,183),(4,36890458415883496521294012752573137040),(5,192),(6,1999068),(7,78),(8,977381185167450166),(9,995415378846400626),(10,134702188298408),(11,1581242),(13,1058448728514551943),(14,1121528261564129461),(15,12483739702),(18,120410953375858),(19,2031736),(20,8634112154473641828406),(21,8670996655769617293516),(22,59),(23,134154512908402),(24,129208120270962),(25,1581230),(26,6936818046562150465651),(27,186),(28,986406525491798130),(29,1116998272919207993),(30,71031291772857637833588850),(32,15705333875),(33,102816350888050),(35,8671010171516301705330),(37,986406529451376754),(38,207),(39,986406527370879090),(40,241),(41,594282251587682510827037253747),(42,15436898419),(43,122059683708959),(44,7600878292668978028559),(45,559615094378535485497832259698),(47,66800900017501816283611250),(48,1071962826737049773),(49,8338928240844812271730),(50,1020120929941540996029358538769),(51,72544293987523164351414387),(52,130304208887976),(53,120409074057373),(54,1491056),(55,136905037152370),(56,74962256307208068730814579),(57,1491025),(58,990912328974811250),(59,124259646742642),(60,1017933926738837618),(61,986407080079966322),(62,1117022464725688435),(64,124259378307186),(65,12987016787981637378080),(66,8080646800015688802418),(67,68312389450507019835555954),(68,70730351788226114403623059),(69,1017933926738862194),(70,559615093345517799776568885302),(71,129754922918058),(72,986407080079450226),(75,1099002568590942322),(76,124255217016946),(77,12215124022),(78,819708462119526417),(79,931005871429744064899861381174),(80,9187320821905314144371),(81,74962256307208068395270259),(82,1049459124130234482),(83,986406529921523826),(84,8412701704137785655410),(85,1049459124130619506),(86,136903963148402),(87,986391134678147211),(88,120959232548978),(89,8191345281054136230002),(91,6936818044912748806259),(92,579423041849188872036688150642),(93,571997215002210520882378014834),(94,136904365981810),(95,8117414171978700767347),(96,8191340775807120490610),(108,1515673),(110,15237492543926395592746),(114,55),(150,100059920646177),(166,5030631864864080928414193916666024),(170,94018043199622),(172,124804368777350),(268,8892357563211104788625),(270,869298093920854161),(302,134156257861819),(316,827014676003959742973000204302),(331,102266795638815),(345,70730720759141332610760839),(424,1058466321506099357),(470,869297544769167533),(487,14631223386),(498,1121502422705234089),(543,1121521666105204940),(544,1026940026482163865),(562,34156139369260888915304480),(565,1067475172176052429),(593,15705358563),(601,15436529766),(604,13872496542763753201720),(616,1589814654229102662),(617,1099010266178748588),(663,1058449279075877039),(678,15704965226),(688,8670969634171383144587),(755,8892389111500656754889),(763,68916963067816319242567830),(771,106114483200145),(772,1117012018358452376),(799,74961592138866218084008086),(823,1053939631262097546),(828,3383667),(977,3383655),(983,3449209),(990,13872496542763753201752),(995,1026940026280878283),(1009,8523422704279586791623),(1015,3514721),(1020,999917328870465671),(1026,819735405792378934),(1030,125359158419656),(1035,1491118),(1040,106115422896282),(1050,3383631),(1142,999919527894032538),(1145,70730351792736862400528588),(1146,129757137608891),(1150,134702725243050),(1153,29319698112943136233275424),(1169,13208413754460270772294),(1219,106115422830746),(1238,136903963140277),(1266,106115422896298),(1272,36574286124867380446691360),(1298,100067639132328),(1303,1058449279075868826),(1311,100059182276633),(1319,869296444452053046),(1350,68915892971992665942253714),(1351,1491040),(1357,8818534579561804955823),(1382,15503966383),(1399,12550848672),(1419,106115422945456),(1443,106115221545133)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s1872411 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (w 0x26b41f28069016d 0x1822010c2c511ea 0x1401b405d8616 0x1a651f869e800b) (w 0x30e36281210e49 0x293a04ec09d0e49 0x1c7416c82ff0c0e 0x1adc04e8685025a)) (q (w 0x1a608d80690186 0x25a04ec0010965 0x248c3de849d0afe 0x1ec05d83190e56) (w 0x25402f40c38e52 0x144c017825d0b7e 0x133c3de84650afe 0x1cac04f871f0076))) (q (q (w 0x30c023802b0882 0x942fb85e70e5e 0x1ca4406847f0902 0x18cc3d786310f46) (w 0x1ccc0348475092a 0x26404a80a88057 0x19ba017c08700f2 0x2c5c15c8a8d009e)) (q (w 0x1c944f882710076 0x110421f87330b72 0x15fc04580690866 0xbc03c8043012e) (w 0x11d447684a30e52 0xee001802508da 0x1cbc342821900fd 0x11e39483b70772)))) (q (q (q (w 0x1a402384d1092d 0x1c7c022803f0e4a 0x2144028319068e 0x29c01d809100f6) (w 0x23b418b847506a6 0xc031846d0096 0x1e4021808b004a 0xee39484a3005e)) (q (w 0x1742e48a9b102d 0x23405a807b017a 0x1ca4017846d01ea 0xfe01280030862) (w 0x2ec40285610075 0xc476843f0122 0xbc03c8043004a 0x1ef403640458e52))) (q (q (w 0x1ccc3d784c70e56 0x2f431980ab0652 0x10cc3928495101a 0x3d404680910ff2) (w 0xbc012800300d2 0x11d404b857f0e52 0x131c015803a80bf 0x2443fc80230866)) (q (w 0x1ca405480a50006 0x9403b80450e4a 0x2014027805a8047 0xbc03c80430046) (w 0x240a011c05f0e52 0x1c7c3928387008e 0x10cc04087c7062e 0x244194832f0032))))) (q (q (q (q (w 0x3d418c808d0072 0x1d4236803f06a6 0x1e4045802f0046 0x94001872900d2) (w 0x2d4037844e8033 0xd9c25183330862 0x64185831108d6 0x94001809100ea)) (q (w 0xc402b88f28047 0xc617686fc805f 0x6401784a30036 0x8c01286c50006) (w 0x18fc200800c8037 0x8c21f84410036 0x24400180250e52 0x2cc01b401b803e))) (q (q (w 0x11b4024801b100a 0x6e012800300ea 0xc2011c729101a 0x56436287f90566) (w 0xb7c37e402f81ea 0x13c4c38acd0e3a 0x128c044802f0172 0x10cc39280190056)) (q (w 0xc2c2fb84430156 0x94001801b0046 0x8e026801f0e52 0x24c4028561003d) (w 0xc01180c10122 0xf414b401f804a 0xdbc36282ed0dfa 0x8c048801f0096)))) (q (q (q (w 0x7c3f184a2803f 0x1ec00d80190e52 0x3f405f40198046 0x16413c8a2f036a) (w 0x1b1440b800b043a 0xb3c00783950136 0x18c441a802d0e36 0x14439783b70106)) (q (w 0x1c9400880690866 0x19a00dc723001e 0x205c241807d06a2 0x440288729087e) (w 0x1400d802d0e36 0x840a0805c8037 0x26c38d800b090e 0x205c00d8011005a))) (q (q (w 0x1e003806c8023 0x2d42b183d30011 0x3cc0aa81470cf2 0x2bc035806504aa) (w 0x1a14512882113ca 0x83c104857f002a 0x2d1c58b84d303f2 0x440038aef0236)) (q (w 0xb1402a80530052 0x2b3400080e500a2 0x282004c0330916 0x6ac2698071049e) (w 0xb140288001006a 0x4400487248023 0xb14566805500a6 0x122c028800101ca)))))) (q (q (q (q (w 0x282004c0170066 0x400b8051003a 0x194200ac001102e 0x23f42a481a701ba) (w 0x2c5c05184d303f2 0x442a68029075a 0x15404e8053099e 0x1c1628051001e)) (q (w 0x41e7807301ca 0x5c01980270012 0x53447e4009802a 0x28c2698b1702ca) (w 0xb1402880410022 0x2429d8061002a 0x2a3a004c0170066 0x151c32c87ef092e))) (q (q (w 0x23c05f851308ea 0x14bc0da81f9016e 0xcc00380730012 0x5c577811b058a) (w 0x36415240098002 0x460008163168e 0x12e2004c0090009 0x2c5c32982710f5e)) (q (w 0x289426782090a86 0x15fc2898011004e 0x3447a80ad0162 0x645668013013a) (w 0x1403982c50006 0x3c1ca800701ca 0x440b80090002 0xb002e)))) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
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
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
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
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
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
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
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
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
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
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  intro h31 h55 h59 h61 h79 h95 h97 h112 h123 h125 h126 h128
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u31 Z3236 31) 63)
  have u47 := (R u63 (R u31 Z3246 31) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s1872411 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1203,(R u98 Z2157 98),Z3635⟩,⟨Z403,Z1414,(R u126 Z2363 126),Z3899⟩,⟨Z706,(R (R Z1656 u95 95) u128 128),Z2736,Z4019⟩,⟨Z962,(R u98 Z1932 98),Z2968,(R Z4138 u112 112)⟩⟩,⟨⟨(R u65 Z128 65),Z1231,Z2207,Z3724⟩,⟨(R Z509 u66 66),Z1441,Z2525,Z3924⟩,⟨Z781,Z1766,Z2789,Z4039⟩,⟨(R u82 Z1010 82),Z1991,(R (R Z3096 u59 59) u64 64),(R u82 Z1010 82)⟩⟩,⟨⟨(R u65 Z231 65),(R u18 Z1297 18),Z2253,Z3787⟩,⟨(R Z561 u79 79),Z1528,Z2636,(R Z3962 u79 79)⟩,⟨Z815,(R u98 Z1826 98),Z2859,Z4059⟩,⟨(R u18 Z1095 18),Z2040,(R (R u126 (R Z3226 u125 125) 126) u128 128),(R u18 Z1095 18)⟩⟩,⟨⟨Z320,Z1370,Z2309,Z3837⟩,⟨Z617,(R u63 (R u31 Z1563 31) 63),Z2690,(R Z3979 u79 79)⟩,⟨(R u82 Z903 82),Z1874,Z2920,Z4077⟩,⟨Z1161,Z2093,Z3463,Z1161⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1213,(R u98 Z2163 98),Z3661⟩,⟨(R u1 Z417 1),Z1424,(R Z2377 u112 112),Z3903⟩,⟨Z718,(R u34 (R Z1729 u2 2) 34),(R Z2748 u125 125),Z4024⟩,⟨Z967,(R u98 Z1942 98),(R u126 Z2997 126),Z4150⟩⟩,⟨⟨Z146,Z1262,Z2218,Z3738⟩,⟨Z519,Z1446,(R u98 (R u82 Z2577 82) 98),(R Z3931 u112 112)⟩,⟨Z785,Z1781,Z2802,Z4043⟩,⟨Z1044,Z2006,Z3117,Z1044⟩⟩,⟨⟨(R u65 Z238 65),(R u82 Z1322 82),Z2265,Z3803⟩,⟨Z588,(R u126 Z1533 126),(R Z2645 u123 123),(R Z3966 u79 79)⟩,⟨(R (R Z826 u79 79) u112 112),(R u98 Z1836 98),(R (R Z2884 u55 55) u64 64),Z4063⟩,⟨(R u82 Z1109 82),Z2056,(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),(R u82 Z1109 82)⟩⟩,⟨⟨Z342,(R (R Z1389 u95 95) u123 123),Z2317,Z3858⟩,⟨Z633,(R u63 (R u31 Z1571 31) 63),Z2696,Z3984⟩,⟨(R u82 Z912 82),Z1892,(R (R Z2938 u59 59) u61 61),Z4110⟩,⟨Z1168,Z2106,Z3489,Z1168⟩⟩⟩,⟨⟨⟨Z88,Z1217,(R (R Z2193 u47 47) u59 59),Z3684⟩,⟨(R u65 Z440 65),Z1428,(R (R Z2430 u79 79) u112 112),Z3912⟩,⟨Z723,(R u98 Z1739 98),(R Z2752 u125 125),Z4028⟩,⟨(R u18 Z985 18),(R u98 Z1950 98),Z3007,Z4158⟩⟩,⟨⟨(R Z191 u66 66),Z1273,(R Z2222 u123 123),Z3758⟩,⟨Z541,Z1490,Z2594,Z3938⟩,⟨Z790,Z1791,(R u127 Z2841 127),Z4047⟩,⟨Z1058,Z2010,(R Z3121 u123 123),Z1058⟩⟩,⟨⟨Z287,(R u82 Z1331 82),Z2276,Z3826⟩,⟨Z596,Z1538,Z2653,(R Z3971 u79 79)⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1841 98),Z2901,Z4069⟩,⟨(R u82 Z1119 82),(R Z2063 u112 112),Z3335,(R u82 Z1119 82)⟩⟩,⟨⟨(R Z350 u79 79),Z1394,(R Z2327 u125 125),Z3864⟩,⟨Z654,(R u31 Z1611 31),(R (R Z2721 u55 55) u61 61),Z3994⟩,⟨Z938,(R Z1900 u97 97),Z2958,Z4120⟩,⟨(R Z1177 u95 95),(R Z2115 u97 97),Z3517,(R Z1177 u95 95)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1224,Z2200,Z3718⟩,⟨(R u65 Z449 65),Z1433,(R (R Z2460 u47 47) u64 64),(R Z3919 u79 79)⟩,⟨(R Z746 u47 47),Z1746,(R u126 Z2781 126),Z4032⟩,⟨(R u82 Z1000 82),(R (R Z1979 u47 47) u55 55),Z3085,(R u82 Z1000 82)⟩⟩,⟨⟨(R u1 Z213 1),Z1282,Z2233,Z3763⟩,⟨Z554,(R (R Z1497 u95 95) u125 125),(R (R Z2619 u55 55) u59 59),Z3945⟩,⟨Z794,(R Z1796 u97 97),(R u127 Z2849 127),Z4054⟩,⟨Z1069,Z2020,(R u126 Z3222 126),Z1069⟩⟩,⟨⟨Z300,Z1341,(R (R Z2302 u47 47) u61 61),Z3831⟩,⟨Z610,(R u126 Z1542 126),Z2678,(R Z3975 u79 79)⟩,⟨(R u82 (R u65 Z866 65) 82),Z1860,(R Z2909 u128 128),Z4073⟩,⟨Z1129,Z2070,Z3395,Z1129⟩⟩,⟨⟨Z378,Z1407,Z2333,Z3881⟩,⟨Z671,Z1646,Z2729,Z4010⟩,⟨Z951,(R u34 Z1911 34),(R Z2962 u123 123),Z4131⟩,⟨Z1182,(R u98 Z2148 98),Z3619,Z1182⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1210,(R u98 Z2158 98),Z3639⟩,⟨Z404,Z1415,(R u126 Z2365 126),Z3900⟩,⟨Z710,(R (R Z1657 u95 95) u128 128),Z2739,Z4020⟩,⟨Z963,(R u98 Z1936 98),Z2969,(R Z4139 u112 112)⟩⟩,⟨⟨(R u65 Z129 65),Z1234,Z2209,Z3733⟩,⟨(R Z510 u66 66),Z1443,(R Z2537 u97 97),Z3925⟩,⟨Z782,Z1777,(R u126 Z2793 126),Z4040⟩,⟨(R u82 Z1011 82),Z1993,Z3111,(R u82 Z1011 82)⟩⟩,⟨⟨(R u65 Z232 65),(R u18 Z1303 18),Z2257,Z3789⟩,⟨(R Z563 u79 79),Z1529,(R Z2641 u123 123),(R Z3963 u79 79)⟩,⟨Z817,(R u98 Z1827 98),(R (R Z2880 u55 55) u64 64),Z4060⟩,⟨(R u82 Z1103 82),Z2043,(R (R u126 (R Z3227 u125 125) 126) u128 128),(R u82 Z1103 82)⟩⟩,⟨⟨Z329,Z1375,Z2311,Z3839⟩,⟨Z618,(R u63 (R u31 Z1566 31) 63),Z2691,Z3981⟩,⟨(R u82 Z906 82),Z1881,(R (R Z2933 u59 59) u61 61),(R Z4105 u112 112)⟩,⟨Z1162,Z2096,Z3464,Z1162⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1214,Z2170,Z3680⟩,⟨(R u1 Z424 1),Z1425,(R u127 Z2420 127),Z3906⟩,⟨Z720,(R u98 Z1735 98),Z2749,(R Z4025 u112 112)⟩,⟨Z970,(R u98 Z1943 98),(R u126 Z2998 126),Z4153⟩⟩,⟨⟨Z159,Z1264,(R Z2219 u123 123),Z3739⟩,⟨Z521,Z1447,(R u98 (R u82 Z2583 82) 98),Z3933⟩,⟨Z786,Z1782,(R u127 Z2834 127),Z4044⟩,⟨Z1051,Z2007,(R (R Z3118 u123 123) u128 128),Z1051⟩⟩,⟨⟨(R u65 Z239 65),(R u82 Z1323 82),Z2269,Z3805⟩,⟨Z590,Z1534,(R Z2646 u123 123),(R Z3967 u79 79)⟩,⟨(R (R Z828 u79 79) u112 112),(R u98 Z1837 98),Z2888,Z4065⟩,⟨(R u82 Z1113 82),(R Z2059 u112 112),Z3317,(R u82 Z1113 82)⟩⟩,⟨⟨Z345,(R (R Z1390 u95 95) u123 123),(R Z2323 u125 125),Z3860⟩,⟨Z650,(R u63 (R u31 Z1572 31) 63),Z2697,Z3986⟩,⟨(R u82 Z914 82),Z1893,Z2946,Z4112⟩,⟨Z1171,Z2109,Z3495,Z1171⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1218,(R (R Z2195 u47 47) u59 59),Z3686⟩,⟨(R u65 Z443 65),Z1429,(R (R Z2456 u47 47) u64 64),Z3914⟩,⟨(R u31 Z736 31),(R u98 Z1740 98),Z2753,Z4029⟩,⟨(R u82 Z997 82),Z1955,(R u126 Z3010 126),Z4160⟩⟩,⟨⟨(R Z193 u66 66),Z1274,Z2223,Z3760⟩,⟨Z546,(R Z1494 u95 95),Z2597,(R Z3940 u79 79)⟩,⟨Z791,Z1792,(R u127 Z2843 127),Z4048⟩,⟨Z1063,Z2011,(R (R Z3122 u123 123) u128 128),Z1063⟩⟩,⟨⟨(R Z296 u66 66),(R u82 Z1332 82),(R (R Z2297 u47 47) u61 61),Z3828⟩,⟨Z597,(R u126 Z1539 126),Z2655,(R (R Z3972 u79 79) u112 112)⟩,⟨(R u82 (R u65 Z859 65) 82),Z1852,Z2904,(R Z4070 u112 112)⟩,⟨(R u82 Z1120 82),Z2064,Z3339,(R u82 Z1120 82)⟩⟩,⟨⟨(R Z351 u79 79),Z1400,(R Z2328 u125 125),Z3866⟩,⟨Z663,(R Z1632 u64 64),(R (R Z2722 u55 55) u61 61),Z3996⟩,⟨Z948,(R Z1901 u97 97),(R (R Z2959 u123 123) u125 125),Z4122⟩,⟨(R Z1179 u95 95),(R u34 Z2125 34),Z3546,(R Z1179 u95 95)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1225,Z2201,Z3719⟩,⟨(R u65 Z450 65),Z1437,(R Z2461 u64 64),Z3921⟩,⟨Z777,Z1752,Z2783,Z4034⟩,⟨(R u82 Z1007 82),(R (R Z1982 u47 47) u55 55),(R (R Z3092 u59 59) u64 64),(R u82 Z1007 82)⟩⟩,⟨⟨(R u65 Z221 65),Z1285,Z2242,Z3764⟩,⟨Z558,(R (R Z1499 u95 95) u125 125),(R (R Z2620 u55 55) u59 59),Z3946⟩,⟨Z795,(R u34 Z1802 34),(R u127 Z2850 127),Z4055⟩,⟨Z1072,Z2021,(R u126 Z3223 126),Z1072⟩⟩,⟨⟨Z308,(R u31 Z1342 31),Z2303,Z3832⟩,⟨Z611,(R u63 (R u31 Z1557 31) 63),Z2680,(R Z3976 u79 79)⟩,⟨(R u18 (R Z900 u2 2) 18),Z1866,(R Z2910 u128 128),Z4074⟩,⟨Z1156,Z2076,Z3397,Z1156⟩⟩,⟨⟨Z388,Z1410,Z2342,Z3895⟩,⟨Z690,Z1649,Z2730,Z4014⟩,⟨Z952,(R u34 Z1912 34),(R Z2963 u125 125),(R Z4135 u112 112)⟩,⟨Z1192,(R u98 Z2151 98),Z3620,Z1192⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1211,(R u98 Z2160 98),Z3641⟩,⟨Z405,Z1421,(R u126 Z2374 126),Z3901⟩,⟨Z713,(R u34 (R u1 Z1666 1) 34),Z2742,Z4022⟩,⟨Z964,(R u98 Z1937 98),(R u126 Z2992 126),Z4146⟩⟩,⟨⟨(R u65 Z130 65),Z1235,Z2214,Z3735⟩,⟨Z512,Z1444,(R Z2538 u97 97),Z3928⟩,⟨Z783,Z1779,(R u126 Z2794 126),(R Z4041 u112 112)⟩,⟨Z1021,Z2002,Z3112,Z1021⟩⟩,⟨⟨(R u65 Z233 65),(R u82 Z1316 82),Z2258,Z3791⟩,⟨(R Z564 u79 79),(R u126 Z1530 126),(R Z2642 u123 123),(R Z3964 u79 79)⟩,⟨Z820,(R u98 Z1828 98),(R (R Z2881 u55 55) u64 64),Z4061⟩,⟨(R u82 Z1107 82),Z2047,(R u126 (R Z3228 u125 125) 126),(R u82 Z1107 82)⟩⟩,⟨⟨Z332,Z1381,Z2313,Z3840⟩,⟨Z622,(R u63 (R u31 Z1568 31) 63),Z2693,Z3982⟩,⟨(R u82 Z907 82),Z1882,(R (R Z2934 u59 59) u61 61),Z4107⟩,⟨Z1165,Z2097,Z3467,Z1165⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1215,Z2172,Z3682⟩,⟨(R u65 Z434 65),Z1426,(R u127 Z2422 127),(R Z3909 u112 112)⟩,⟨Z721,(R u98 Z1736 98),(R Z2750 u125 125),Z4026⟩,⟨(R u18 Z971 18),(R u98 Z1948 98),(R u126 Z3003 126),Z4154⟩⟩,⟨⟨Z187,Z1265,(R Z2220 u123 123),Z3745⟩,⟨Z522,Z1478,(R u98 (R u82 Z2586 82) 98),Z3934⟩,⟨Z787,Z1789,(R u127 Z2837 127),Z4045⟩,⟨Z1053,Z2008,(R (R Z3119 u123 123) u128 128),Z1053⟩⟩,⟨⟨Z244,(R u82 Z1325 82),(R Z2271 u112 112),Z3806⟩,⟨Z592,(R u126 Z1535 126),Z2647,(R Z3969 u79 79)⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1839 98),Z2897,Z4067⟩,⟨(R u82 Z1114 82),(R Z2061 u112 112),Z3325,(R u82 Z1114 82)⟩⟩,⟨⟨(R Z347 u79 79),(R (R Z1392 u95 95) u123 123),(R Z2325 u125 125),Z3861⟩,⟨Z652,(R u63 (R u31 Z1573 31) 63),Z2699,Z3987⟩,⟨(R u82 (R Z916 u66 66) 82),Z1894,Z2947,(R Z4115 u112 112)⟩,⟨Z1174,(R Z2112 u97 97),Z3496,Z1174⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1222,(R (R Z2196 u47 47) u59 59),Z3688⟩,⟨(R u65 Z446 65),Z1430,(R (R Z2458 u47 47) u64 64),Z3916⟩,⟨(R u31 Z738 31),(R u98 Z1742 98),Z2756,Z4030⟩,⟨(R u82 Z998 82),Z1958,Z3015,Z4162⟩⟩,⟨⟨Z194,Z1277,Z2229,Z3761⟩,⟨Z547,(R (R Z1495 u95 95) u125 125),(R (R Z2615 u55 55) u59 59),Z3943⟩,⟨Z792,(R Z1794 u97 97),(R u127 Z2846 127),Z4050⟩,⟨Z1064,Z2018,(R u126 Z3220 126),Z1064⟩⟩,⟨⟨(R Z298 u66 66),(R u82 Z1334 82),(R (R Z2299 u47 47) u61 61),Z3829⟩,⟨Z598,Z1540,Z2664,(R Z3973 u79 79)⟩,⟨(R u82 (R u65 Z862 65) 82),Z1854,(R Z2906 u128 128),Z4071⟩,⟨(R u82 Z1121 82),Z2065,Z3341,(R u82 Z1121 82)⟩⟩,⟨⟨Z353,Z1401,Z2329,Z3868⟩,⟨Z664,Z1643,(R (R Z2724 u55 55) u61 61),(R Z4000 u112 112)⟩,⟨Z949,(R Z1903 u97 97),(R (R Z2960 u123 123) u125 125),(R Z4124 u112 112)⟩,⟨(R Z1180 u95 95),(R u34 Z2126 34),Z3560,(R Z1180 u95 95)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1226,Z2203,Z3721⟩,⟨(R u65 Z452 65),Z1438,Z2488,Z3922⟩,⟨Z778,Z1754,(R u126 Z2787 126),Z4035⟩,⟨(R u82 Z1008 82),(R (R Z1983 u47 47) u55 55),(R (R Z3093 u59 59) u64 64),(R u82 Z1008 82)⟩⟩,⟨⟨(R u65 Z226 65),Z1286,Z2243,Z3784⟩,⟨(R Z559 u79 79),Z1500,Z2623,(R Z3952 u112 112)⟩,⟨Z796,(R u34 Z1803 34),(R u127 Z2852 127),(R Z4056 u112 112)⟩,⟨Z1074,Z2028,(R (R u126 (R Z3224 u125 125) 126) u128 128),Z1074⟩⟩,⟨⟨Z309,(R u31 Z1352 31),Z2306,Z3833⟩,⟨Z614,(R u63 (R u31 Z1560 31) 63),Z2681,(R Z3977 u79 79)⟩,⟨(R u82 Z901 82),Z1867,(R Z2911 u128 128),Z4075⟩,⟨Z1158,Z2077,Z3399,Z1158⟩⟩,⟨⟨Z401,Z1412,(R Z2354 u62 62),Z3896⟩,⟨Z701,(R (R Z1654 u95 95) u128 128),Z2732,Z4017⟩,⟨Z960,(R u34 Z1916 34),(R (R Z2964 u123 123) u125 125),(R Z4136 u112 112)⟩,⟨Z1201,(R u98 Z2152 98),Z3632,Z1201⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1212,(R u98 Z2161 98),Z3652⟩,⟨(R u1 Z414 1),Z1423,(R u126 Z2375 126),Z3902⟩,⟨Z717,(R u34 (R u1 Z1668 1) 34),(R Z2747 u125 125),Z4023⟩,⟨Z966,(R u98 Z1938 98),Z2995,Z4148⟩⟩,⟨⟨Z139,Z1256,(R Z2217 u123 123),Z3737⟩,⟨Z518,Z1445,(R Z2539 u97 97),Z3929⟩,⟨Z784,Z1780,(R u126 Z2799 126),Z4042⟩,⟨Z1023,Z2005,Z3113,Z1023⟩⟩,⟨⟨(R u65 Z237 65),(R u82 Z1319 82),Z2259,Z3801⟩,⟨Z565,Z1532,(R Z2644 u123 123),(R Z3965 u79 79)⟩,⟨(R (R Z825 u79 79) u112 112),(R u98 Z1829 98),(R (R Z2883 u55 55) u64 64),Z4062⟩,⟨(R u82 Z1108 82),Z2053,(R u127 Z3260 127),(R u82 Z1108 82)⟩⟩,⟨⟨Z336,(R Z1388 u95 95),Z2315,Z3854⟩,⟨Z628,(R u63 (R u31 Z1569 31) 63),Z2695,Z3983⟩,⟨(R u82 Z910 82),Z1886,(R (R Z2935 u59 59) u61 61),Z4108⟩,⟨Z1167,Z2102,Z3488,Z1167⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z1216,(R (R Z2191 u47 47) u59 59),Z3683⟩,⟨(R u65 Z437 65),Z1427,(R u127 Z2425 127),Z3911⟩,⟨Z722,(R u98 Z1737 98),(R Z2751 u125 125),Z4027⟩,⟨(R u18 Z973 18),(R u98 Z1949 98),(R u126 Z3004 126),Z4156⟩⟩,⟨⟨(R Z190 u66 66),Z1268,(R Z2221 u123 123),Z3756⟩,⟨Z531,Z1479,(R u98 (R u82 Z2587 82) 98),Z3936⟩,⟨Z789,Z1790,(R u127 Z2840 127),Z4046⟩,⟨Z1057,Z2009,(R (R Z3120 u123 123) u128 128),Z1057⟩⟩,⟨⟨Z261,(R u82 Z1329 82),(R Z2275 u112 112),Z3808⟩,⟨Z594,(R u126 Z1536 126),Z2652,(R Z3970 u79 79)⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1840 98),Z2898,Z4068⟩,⟨(R u82 Z1115 82),(R Z2062 u112 112),Z3328,(R u82 Z1115 82)⟩⟩,⟨⟨(R Z348 u79 79),(R (R Z1393 u95 95) u123 123),(R Z2326 u125 125),Z3863⟩,⟨Z653,Z1606,Z2700,Z3988⟩,⟨Z917,Z1898,Z2948,Z4117⟩,⟨(R Z1176 u95 95),(R Z2114 u97 97),Z3500,(R Z1176 u95 95)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1223,Z2197,Z3716⟩,⟨(R u65 Z447 65),Z1432,(R (R Z2459 u47 47) u64 64),Z3918⟩,⟨(R u31 Z741 31),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2757,Z4031⟩,⟨(R u82 Z999 82),Z1959,Z3071,Z4163⟩⟩,⟨⟨(R u1 Z212 1),Z1280,Z2230,Z3762⟩,⟨Z548,(R (R Z1496 u95 95) u125 125),(R (R Z2616 u55 55) u59 59),Z3944⟩,⟨Z793,(R Z1795 u97 97),(R u127 Z2847 127),Z4053⟩,⟨Z1065,Z2019,(R u126 Z3221 126),Z1065⟩⟩,⟨⟨(R Z299 u66 66),Z1337,(R (R Z2300 u47 47) u61 61),Z3830⟩,⟨Z604,(R u126 Z1541 126),Z2665,(R Z3974 u79 79)⟩,⟨(R u82 (R u65 Z864 65) 82),Z1855,(R Z2907 u128 128),Z4072⟩,⟨Z1126,Z2067,Z3392,Z1126⟩⟩,⟨⟨Z377,Z1404,Z2331,Z3875⟩,⟨(R Z666 u79 79),Z1644,(R (R Z2726 u55 55) u61 61),Z4006⟩,⟨Z950,Z1905,(R (R Z2961 u123 123) u125 125),Z4129⟩,⟨(R Z1181 u95 95),(R u98 Z2145 98),Z3582,(R Z1181 u95 95)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1227,Z2205,Z3722⟩,⟨Z497,Z1439,Z2499,Z3923⟩,⟨Z780,Z1763,(R u126 Z2788 126),Z4038⟩,⟨(R u82 Z1009 82),(R (R Z1984 u47 47) u55 55),(R (R Z3094 u59 59) u64 64),(R u82 Z1009 82)⟩⟩,⟨⟨(R u65 Z227 65),Z1288,Z2252,Z3786⟩,⟨(R Z560 u79 79),Z1527,Z2632,(R Z3961 u79 79)⟩,⟨Z797,Z1824,Z2855,Z4058⟩,⟨Z1076,Z2031,(R (R u126 (R Z3225 u125 125) 126) u128 128),Z1076⟩⟩,⟨⟨Z310,Z1369,Z2307,Z3835⟩,⟨Z615,(R u63 (R u31 Z1562 31) 63),Z2682,(R Z3978 u79 79)⟩,⟨(R u82 Z902 82),Z1872,Z2912,Z4076⟩,⟨Z1159,Z2083,Z3439,Z1159⟩⟩,⟨⟨Z402,Z1413,(R u126 Z2361 126),(R Z3897 u79 79)⟩,⟨Z704,(R (R Z1655 u95 95) u128 128),Z2733,Z4018⟩,⟨Z961,(R u34 Z1924 34),Z2965,(R Z4137 u112 112)⟩,⟨Z1202,(R u98 Z2154 98),Z3633,Z1202⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
