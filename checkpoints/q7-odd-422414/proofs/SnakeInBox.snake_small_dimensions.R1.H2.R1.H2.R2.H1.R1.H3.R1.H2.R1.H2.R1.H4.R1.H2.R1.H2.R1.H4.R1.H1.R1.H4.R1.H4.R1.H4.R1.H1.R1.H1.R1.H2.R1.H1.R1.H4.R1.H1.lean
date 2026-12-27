import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1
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
private def s2570941 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 10805829777) (lf 14564270279) (lf 3490079)) (node (lf 17043571204103) (lf 129205167022219) (lf 12470404365078758055954) (lf 3359079)) (node (lf 47830836371475) (lf 133602945179827) (lf 6241869909) (lf 1294366)) (node (lf 120407060603027) (lf 11584834534455804051482) (lf 130307900154029) (lf 120407060603027))) (node (node (lf 13355901063) (lf 56628540137479) (lf 129207314784459) (lf 3440943)) (node (lf 96217938911367) (lf 12685025453) (lf 14564368595) (lf 3482023)) (node (lf 100615985488007) (lf 12416622771) (lf 6376054815) (lf 128655343566906)) (node (lf 8043618172539877081226) (lf 4094074909) (lf 134156727894226) (lf 8043618172539877081226))) (node (node (lf 1812062219) (lf 3825541159) (lf 13758980237) (lf 3473723)) (node (lf 7674638256168252850312) (lf 97318524510351) (lf 12617996332616565440534) (lf 3375485)) (node (lf 119307280507017) (lf 11437260579666835849238) (lf 127008828350631) (lf 119307280507017)) (node (lf 8117414157133615939732) (lf 12685090977) (lf 206715971502168) (lf 8117414157133615939732))) (node (node (lf 7453250302387237781643) (lf 32438747504683) (lf 1504253957554880526) (lf 3342675)) (node (lf 1220629) (lf 11879702697) (lf 119311441666201) (lf 126453501706256)) (node (lf 50029859676187) (lf 3825541145) (lf 1630362445917470794) (lf 50029859676187)) (node (lf 87421577519247) (lf 5839069255) (lf 3293443) (lf 87421577519247)))) (node (node (node (lf 9799024774) (lf 10805780625) (lf 15638077641) (lf 3178789)) (node (lf 3154255887) (lf 1053944578930204810) (lf 118211795902611) (lf 3506535)) (node (lf 87421443301523) (lf 133603213631667) (lf 6241755165) (lf 100067235512366)) (node (lf 102815008776339) (lf 103916399648923) (lf 202317388120144) (lf 102815008776339))) (node (node (lf 13745036271623) (lf 127005338443943) (lf 128657491853515) (lf 3162419)) (node (lf 783713206245908614) (lf 15906349229) (lf 14832836821) (lf 3391859)) (node (lf 6715326495144419672198) (lf 12685090997) (lf 194620672491619) (lf 128657491050586)) (node (lf 33537051025429) (lf 12685107357) (lf 133605831098546) (lf 33537051025429))) (node (node (lf 5033385995) (lf 11879653543) (lf 15906611405) (lf 3547567)) (node (lf 5570256915) (lf 96768768688294) (lf 118761685926086) (lf 3359103)) (node (lf 119309428007061) (lf 100617327796375) (lf 1044962122311188646) (lf 119309428007061)) (node (lf 1302559) (lf 1548449) (lf 7852630077) (lf 1302559))) (node (node (lf 86321394720907) (lf 58827026554891) (lf 663569) (lf 3473751)) (node (lf 954862087250813074) (lf 11879653521) (lf 51133398278219) (lf 117657945423896)) (node (lf 32437673615379) (lf 12416639145) (lf 130307900334251) (lf 32437673615379)) (node (lf 87421510402190) (lf 5839052807) (lf 3449251) (lf 87421510402190)))) (node (node (node (lf 4764852231) (lf 1482925) (lf 15638012041) (lf 3309861)) (node (lf 2080497671) (lf 4094009387) (lf 133605092909203) (lf 3441003)) (node (lf 100615985504407) (lf 1089971177462849682) (lf 121510666338508) (lf 117659958689846)) (node (lf 120409073901723) (lf 103366643826858) (lf 1990771) (lf 120409073901723))) (node (node (lf 92919001391241) (lf 127005875364007) (lf 5436448843) (lf 3408183)) (node (lf 82209907429036952849072140) (lf 26941189349415) (lf 14832803989) (lf 3252619)) (node (lf 1253401) (lf 16443220149) (lf 15705358563) (lf 128658296356966)) (node (lf 103914386186389) (lf 12684992669) (lf 7852679253) (lf 103914386186389))) (node (node (lf 11476770955) (lf 12416589993) (lf 5436432399) (lf 3342661)) (node (lf 12013707411) (lf 96218677297294) (lf 118211594469526) (lf 3473791)) (node (lf 7969822190145161576596) (lf 100617260679318) (lf 860263) (lf 7969822190145161576596)) (node (lf 17044242358287) (lf 1450145) (lf 208914457788476) (lf 17044242358287))) (node (node (lf 95118293082253) (lf 102816082665643) (lf 14027423888) (lf 3473755)) (node (lf 47830433718291) (lf 63225878454323) (lf 12765570287955624935450) (lf 102265050841116)) (node (lf 50031738740763) (lf 12416524441) (lf 129758144315562) (lf 50031738740763)) (node (lf 18144022437905) (lf 127008023044231) (lf 3383707) (lf 18144022437905)))) (node (node (node (lf 10134610055) (lf 56628003282983) (lf 7181393995) (lf 3309867)) (node (lf 87420906365063) (lf 11879686315) (lf 1089990970819895442) (lf 3285391)) (node (lf 118209782161559) (lf 3825639475) (lf 6376087639) (lf 128655075131446)) (node (lf 8043492070650799079562) (lf 1548349) (lf 1666395641519816754) (lf 8043492070650799079562))) (node (node (lf 900812294115631238) (lf 1035923583082487942) (lf 6241787981) (lf 3211577)) (node (lf 114910844559497) (lf 11142112670088899674126) (lf 48934106587159) (lf 3449251)) (node (lf 84122774184073) (lf 31339772796951) (lf 1612345848116297798) (lf 84122774184073)) (node (lf 121506572181645) (lf 4228341791) (lf 16443654356) (lf 121506572181645))) (node (node (lf 13624270987) (lf 15637881001) (lf 6375923727) (lf 3440975)) (node (lf 14161207443) (lf 3288719377) (lf 5973401625) (lf 100065222246416)) (node (lf 1269787) (lf 31339772715033) (lf 128108608430249) (lf 1269787)) (node (lf 86441664369572064459407374) (lf 1745097) (lf 3187075) (lf 86441664369572064459407374))) (node (node (lf 918828891648401546) (lf 129205167038635) (lf 63227757764691) (lf 3514795)) (node (lf 30238247673863) (lf 11289920813158069854226) (lf 120960977617050) (lf 100066161770526)) (node (lf 87421711769739) (lf 33539064487963) (lf 7315742765) (lf 87421711769739)) (node (lf 88521357631633) (lf 5973352521) (lf 3522833) (lf 88521357631633))))) (node (node (node (node (lf 1138823) (lf 88521223381137) (lf 15638012103) (lf 3522847)) (node (lf 1140973575) (lf 837765199746654346) (lf 12470512453668838203410) (lf 3408231)) (node (lf 30238650327047) (lf 102816485367955) (lf 6241869901) (lf 126454441230366)) (node (lf 102814874558603) (lf 11584834534455803985946) (lf 15906717900) (lf 102814874558603))) (node (node (lf 13356032135) (lf 10847144907794660253702) (lf 120410282221707) (lf 3457327)) (node (lf 711647915559436422) (lf 11879686285) (lf 14832804051) (lf 3506545)) (node (lf 118208171532423) (lf 12685058227) (lf 778271) (lf 1753174)) (node (lf 1286173) (lf 4094009373) (lf 134156727894194) (lf 1286173))) (node (node (lf 2885804043) (lf 3825606697) (lf 14832771277) (lf 3506491)) (node (lf 7674638256168252833928) (lf 97318524477583) (lf 119311441748119) (lf 3391869)) (node (lf 119309428007063) (lf 11437260579116744491030) (lf 127558852821190) (lf 119309428007063)) (node (lf 8117414157133615939724) (lf 1548473) (lf 206715971502136) (lf 8117414157133615939724))) (node (node (lf 1155085) (lf 58827831877675) (lf 1712209) (lf 3359063)) (node (lf 86321931657363) (lf 97318524493969) (lf 119311374647496) (lf 128652524994576)) (node (lf 32437539397643) (lf 11511025036863824265240) (lf 1630362445917470762) (lf 32437539397643)) (node (lf 87971601793174) (lf 6912811079) (lf 3326211) (lf 87971601793174)))) (node (node (node (lf 1105927) (lf 160532187676712) (lf 14027399305) (lf 3195173)) (node (lf 25840603750411) (lf 1053944579064422538) (lf 133605361361107) (lf 3539303)) (node (lf 100615582834835) (lf 133602945163411) (lf 12839352759550854397980) (lf 102266258800686)) (node (lf 120407194820755) (lf 103916399583387) (lf 202317388120112) (lf 120407194820755))) (node (node (lf 84122371432583) (lf 100616656707719) (lf 119860459298954) (lf 3277107)) (node (lf 1187857) (lf 15906218125) (lf 16443449557) (lf 3424627)) (node (lf 7895918115861830975622) (lf 12416622741) (lf 194621209362531) (lf 1884262)) (node (lf 51131384569883) (lf 103916399665309) (lf 2007157) (lf 51131384569883))) (node (node (lf 5033517067) (lf 12416524455) (lf 14832738445) (lf 3178821)) (node (lf 5570453523) (lf 792729753094504590) (lf 972895731106496662) (lf 3383707)) (node (lf 119309428007049) (lf 101167352135846) (lf 127558852591782) (lf 119309428007049)) (node (lf 18144022454295) (lf 12416589985) (lf 208914994790492) (lf 18144022454295))) (node (node (lf 95117487743115) (lf 10994520702001000833034) (lf 5436448785) (lf 3490135)) (node (lf 954862087519248530) (lf 797232803100295312) (lf 51133398278171) (lf 119856968712216)) (node (lf 50029859659795) (lf 12416639129) (lf 129207851638955) (lf 50029859659795)) (node (lf 1318945) (lf 56630687883271) (lf 3482023) (lf 1318945)))) (node (node (node (lf 9597689991) (lf 12081004712) (lf 8560262142083443769480) (lf 3326245)) (node (lf 3154370575) (lf 4094042157) (lf 133605361344659) (lf 3457387)) (node (lf 118208171548823) (lf 1089973376486105234) (lf 121510666338460) (lf 119858981978166)) (node (lf 120409073868947) (lf 103366643826842) (lf 64329148555347) (lf 120409073868947))) (node (node (lf 110511187435657) (lf 127005338427527) (lf 6241755211) (lf 3424567)) (node (lf 82209907429036952849072136) (lf 26941189349391) (lf 16443416725) (lf 3375481)) (node (lf 48930482233367) (lf 16443154581) (lf 16242229475) (lf 133056342933606)) (node (lf 121506572230805) (lf 851282596235411612) (lf 958549) (lf 121506572230805))) (node (node (lf 13624254603) (lf 11879653513) (lf 6375956551) (lf 3490121)) (node (lf 14161191059) (lf 1450033) (lf 1777753) (lf 3506559)) (node (lf 7969822186296669536392) (lf 1515577) (lf 7047274537) (lf 7969822186296669536392)) (node (lf 86441664369572614550798358) (lf 103366442483872) (lf 778303) (lf 86441664369572614550798358))) (node (node (lf 112710479126669) (lf 96218878664843) (lf 14027391120) (lf 3490139)) (node (lf 17044108140551) (lf 32439284424723) (lf 12765570287405265141786) (lf 119857237147676)) (node (lf 50031738707987) (lf 833265998702641304) (lf 129207784521898) (lf 50031738707987)) (node (lf 18143888220177) (lf 117661167575174) (lf 3293453) (lf 18143888220177)))) (node (node (node (lf 11208351879) (lf 56628540153895) (lf 6107521035) (lf 3391789)) (node (lf 96216999387271) (lf 12684992683) (lf 5973385299) (lf 3375473)) (node (lf 100615985488019) (lf 4094107701) (lf 778331) (lf 119859250413626)) (node (lf 8043618172539944263826) (lf 4094124085) (lf 1666395641519685682) (lf 8043618172539944263826))) (node (node (lf 900812294652502150) (lf 1035927981128999046) (lf 14027432139) (lf 3359035)) (node (lf 6493974569610265067656) (lf 11142112670088899641358) (lf 12617996333166656897094) (lf 3473785)) (node (lf 101715094462613) (lf 30239992635415) (lf 1612345848116297766) (lf 101715094462613)) (node (lf 121508719730837) (lf 4228309039) (lf 16443408564) (lf 121508719730837))) (node (node (lf 11476885643) (lf 15637749897) (lf 1504253957957566534) (lf 3457359)) (node (lf 12013756563) (lf 3288702993) (lf 5973385241) (lf 102264245534736)) (node (lf 17044376608787) (lf 3825655849) (lf 15638249672) (lf 17044376608787)) (node (lf 88521357615255) (lf 1745101) (lf 3195139) (lf 88521357615255))) (node (node (lf 918828892453707914) (lf 102816082649227) (lf 63228026216531) (lf 3162467)) (node (lf 47830433718279) (lf 11289920815357093109778) (lf 120960977551514) (lf 102265185058846)) (node (lf 102815008792731) (lf 33539064422427) (lf 7315742765) (lf 102815008792731)) (node (lf 10805829789) (lf 7047094345) (lf 3473689) (lf 10805829789))))) (node (node (node (node (lf 1204359) (lf 10805813401) (lf 13490512009) (lf 3178785)) (node (lf 25840603766799) (lf 1053944579064430763) (lf 120410953392339) (lf 3424615)) (node (lf 47830836371463) (lf 133603213615283) (lf 6241869853) (lf 128653464518686)) (node (lf 120407060603019) (lf 11584834533905444192282) (lf 15906717868) (lf 120407060603019))) (node (node (lf 7305658333200028598407) (lf 100617059377319) (lf 129206375243915) (lf 3506479)) (node (lf 783705509597364358) (lf 15906250925) (lf 16443416787) (lf 3539313)) (node (lf 118209782210711) (lf 12148170901) (lf 1859683) (lf 1785946)) (node (lf 33537319477275) (lf 12685107381) (lf 134156727763122) (lf 33537319477275))) (node (node (lf 5033287691) (lf 7046897705) (lf 15906513101) (lf 3522875)) (node (lf 1204243) (lf 96218744414351) (lf 119311441649815) (lf 3416479)) (node (lf 101715094446217) (lf 101717107957927) (lf 127558852821158) (lf 101715094446217)) (node (lf 8117414155484147122316) (lf 12685025441) (lf 206715971371064) (lf 8117414155484147122316))) (node (node (lf 15944059559947) (lf 32438747488267) (lf 663629) (lf 3408215)) (node (lf 99516339658901) (lf 11879702673) (lf 119311240331416) (lf 86871619387416)) (node (lf 50029725442059) (lf 12416639157) (lf 1630362445917274154) (lf 50029725442059)) (node (lf 87971601793166) (lf 56630687899719) (lf 3350935) (lf 87971601793166)))) (node (node (node (lf 1543626759) (lf 1417385) (lf 15638143177) (lf 3227941)) (node (lf 2080497675) (lf 1417261) (lf 133605361377491) (lf 3359083)) (node (lf 118207768879251) (lf 133603213598867) (lf 121510733455517) (lf 1425454)) (node (lf 102815008776331) (lf 102816351084699) (lf 202317387923504) (lf 102815008776331))) (node (node (lf 92919001325703) (lf 127005875314855) (lf 128656552321162) (lf 3424565)) (node (lf 44532435656719) (lf 8707709976289488486540) (lf 14564368533) (lf 3473779)) (node (lf 7896026202252887867526) (lf 16443187381) (lf 194621209395299) (lf 1917034)) (node (lf 51131384569869) (lf 103916399599773) (lf 958579) (lf 51131384569869))) (node (node (lf 9597722763) (lf 11342766217) (lf 15906480269) (lf 3227973)) (node (lf 10134659219) (lf 96768768688270) (lf 118761685926038) (lf 3408255)) (node (lf 6789122479188201341064) (lf 101167352135830) (lf 127008761233574) (lf 6789122479188201341064)) (node (lf 18144022454287) (lf 1515697) (lf 208914994790460) (lf 18144022454287))) (node (node (lf 95118293049483) (lf 10994736874783114616842) (lf 5436416017) (lf 3359067)) (node (lf 1237015) (lf 1466419) (lf 12765570287955625001034) (lf 1245208)) (node (lf 32437673615371) (lf 101717107875993) (lf 129758144512202) (lf 32437673615371)) (node (lf 18144022470681) (lf 127008023060679) (lf 3514795) (lf 18144022470681)))) (node (node (node (lf 11208302727) (lf 1368103) (lf 1663051) (lf 3211559)) (node (lf 87420906365067) (lf 7315234829) (lf 981902380739747986) (lf 3506539)) (node (lf 100615582834823) (lf 1089973376620322962) (lf 121510666272924) (lf 1490998)) (node (lf 120409073868939) (lf 103366643761306) (lf 64329148424243) (lf 120409073868939))) (node (node (lf 110512261177481) (lf 127005875298439) (lf 7315497035) (lf 3473719)) (node (lf 97316511015049) (lf 25841409253391) (lf 1761367) (lf 3408249)) (node (lf 31337759301641) (lf 9002857885867424759956) (lf 16242262243) (lf 31337759301641)) (node (lf 121508719763613) (lf 4228341815) (lf 958517) (lf 121508719763613))) (node (node (lf 10403045515) (lf 15637815465) (lf 5033746447) (lf 3244363)) (node (lf 10403111059) (lf 3288719405) (lf 5973401685) (lf 3539327)) (node (lf 7969822190145161576584) (lf 31339772813337) (lf 860233) (lf 7969822190145161576584)) (node (lf 86441664369572614550798350) (lf 178126521466952) (lf 25636356158) (lf 86441664369572614550798350))) (node (node (lf 112711552868493) (lf 129204361732267) (lf 1728595) (lf 3244381)) (node (lf 30238650343447) (lf 63225878470707) (lf 120410684874907) (lf 1277980)) (node (lf 50031738707979) (lf 1531963) (lf 1941613) (lf 50031738707979)) (node (lf 1297054836503805968) (lf 126457260597382) (lf 3375377) (lf 1297054836503805968)))) (node (node (node (lf 13355835527) (lf 30239724199943) (lf 58829979607051) (lf 3359023)) (node (lf 96217938927759) (lf 11611234445) (lf 6241820755) (lf 3408241)) (node (lf 118208171532435) (lf 7852204085) (lf 6376087583) (lf 1523770)) (node (lf 8043618172539944263818) (lf 4094124077) (lf 1666395090623021106) (lf 8043618172539944263818))) (node (node (lf 900812294652559497) (lf 1035927981531652230) (lf 14832738507) (lf 3391803)) (node (lf 7674566190327676371080) (lf 11142112669538808283150) (lf 12617996333166656897046) (lf 3187075)) (node (lf 119307280507029) (lf 11437260579666835947558) (lf 1612345848116068390) (lf 119307280507029)) (node (lf 6936696433977169445004) (lf 4228309023) (lf 7852597305) (lf 6936696433977169445004))) (node (node (lf 13624369291) (lf 8560118009301034123400) (lf 1504253957957566478) (lf 3490127)) (node (lf 14161240211) (lf 3288670225) (lf 5973286937) (lf 119856431841296)) (node (lf 17044376608779) (lf 3825655833) (lf 15638003880) (lf 17044376608779)) (node (lf 88521357615247) (lf 14228750536) (lf 3227907) (lf 88521357615247))) (node (node (lf 1171471) (lf 129205167055019) (lf 50033618214931) (lf 3309923)) (node (lf 47832447000599) (lf 102816619602099) (lf 120410617757850) (lf 117658348077086)) (node (lf 120407194837147) (lf 32439015923739) (lf 893005) (lf 120407194837147)) (node (lf 88521357598865) (lf 99135754527527676485877768) (lf 3408159) (lf 88521357598865))))) (node (node (node (node (lf 1204363) (lf 10805813393) (lf 14564335817) (lf 3277089)) (node (lf 2080514063) (lf 1053937981860438154) (lf 133605092925651) (lf 3457383)) (node (lf 47832447049751) (lf 102816619585683) (lf 6241820701) (lf 133051511095326)) (node (lf 120409073885339) (lf 103916399648939) (lf 15906472108) (lf 120409073885339))) (node (node (lf 1122313) (lf 96218610196615) (lf 129207314768011) (lf 3522863)) (node (lf 783713206245908618) (lf 12684992653) (lf 14295916693) (lf 3359091)) (node (lf 118209782145159) (lf 16443154611) (lf 63229100089443) (lf 126458467762266)) (node (lf 51129505521691) (lf 12685107373) (lf 1099011914909499570) (lf 51129505521691))) (node (node (lf 2885902347) (lf 7046766601) (lf 14027432077) (lf 3350935)) (node (lf 3422773267) (lf 792729753094504590) (lf 118211661586583) (lf 3473789)) (node (lf 119307280490633) (lf 101717107957911) (lf 1044962122311188646) (lf 119307280490633)) (node (lf 8117414157133615890572) (lf 1548465) (lf 206715166064696) (lf 8117414157133615890572))) (node (node (lf 9887797112474236461066) (lf 58827831894059) (lf 663625) (lf 3424599)) (node (lf 117108525703317) (lf 11879686289) (lf 1794139) (lf 100065759117336)) (node (lf 50031738724379) (lf 101717107974297) (lf 1630361895557480490) (lf 50031738724379)) (node (lf 87971601760398) (lf 6912925767) (lf 3416479) (lf 87971601760398)))) (node (node (node (lf 2617368583) (lf 1482921) (lf 14564270217) (lf 3260709)) (node (lf 25840603750407) (lf 3288703019) (lf 120410953375891) (lf 3391851)) (node (lf 87421443301511) (lf 837769598330101906) (lf 121510733389981) (lf 102266795671606)) (node (lf 120407194820747) (lf 846779546229620890) (lf 202317119488048) (lf 120407194820747))) (node (node (lf 110511187370119) (lf 100617059360903) (lf 128657491845258) (lf 3359031)) (node (lf 82209907429028706310520840) (lf 1433647) (lf 16443482325) (lf 3539315)) (node (lf 7896026205551422750854) (lf 12685058197) (lf 133606435250403) (lf 1982578)) (node (lf 121506840682651) (lf 12685058205) (lf 7852679221) (lf 121506840682651))) (node (node (lf 10403029131) (lf 15637749927) (lf 8707854109071898132620) (lf 3293509)) (node (lf 10403094675) (lf 96768768655502) (lf 118761685827734) (lf 3441023)) (node (lf 7969714099905612644488) (lf 101167352037526) (lf 1908841) (lf 7969714099905612644488)) (node (lf 18144022421519) (lf 1515681) (lf 208914994659388) (lf 18144022421519))) (node (node (lf 112710479093899) (lf 10994736881380184383498) (lf 14027423944) (lf 3391835)) (node (lf 17044108140563) (lf 32439284441139) (lf 12765570287955625000986) (lf 86871887822876)) (node (lf 50029859659787) (lf 12416622745) (lf 129758144512170) (lf 50029859659787)) (node (lf 18144022470673) (lf 118210990497927) (lf 3547567) (lf 18144022470673)))) (node (node (node (lf 13355786375) (lf 30239724216359) (lf 6107537483) (lf 3244331)) (node (lf 96216999387275) (lf 90673421238059478307651596) (lf 1089988771796639890) (lf 3539307)) (node (lf 118207768879239) (lf 1482805) (lf 121510263619740) (lf 126456051843126)) (node (lf 6862900449933387776138) (lf 102816283967642) (lf 1666395641519816786) (lf 6862900449933387776138))) (node (node (lf 110512261243017) (lf 819750800968704134) (lf 5167996941) (lf 3522871)) (node (lf 97316510998665) (lf 11142112670088899674150) (lf 48934106587207) (lf 3424633)) (node (lf 84626873552489231146975240) (lf 1499191) (lf 1892455) (lf 84626873552489231146975240)) (node (lf 103914386137229) (lf 4228341807) (lf 134706483601589) (lf 103914386137229))) (node (node (lf 11476787339) (lf 12416524425) (lf 6375956495) (lf 3359055)) (node (lf 12013723795) (lf 3288719401) (lf 5973401673) (lf 86871082516496)) (node (lf 7969822190145161560200) (lf 3825655861) (lf 860201) (lf 7969822190145161560200)) (node (lf 86441664369572614550765582) (lf 1679561) (lf 3162371) (lf 86441664369572614550765582))) (node (node (lf 112711552966797) (lf 102815948431499) (lf 50033618231379) (lf 3318163)) (node (lf 47830836387863) (lf 63225878437907) (lf 120960977617098) (lf 95668115193886)) (node (lf 87421711769747) (lf 33539064487979) (lf 893035) (lf 87421711769747)) (node (lf 88521357631641) (lf 1646665) (lf 3490065) (lf 88521357631641)))) (node (node (node (lf 11208417415) (lf 56628540203047) (lf 12175328519691929477130) (lf 3408175)) (node (lf 96217938911371) (lf 15906218155) (lf 7852433491) (lf 3457393)) (node (lf 118209782145171) (lf 93091568025198314593337364) (lf 778327) (lf 126456320278586)) (node (lf 8043618171440365453450) (lf 4094124061) (lf 133605898215603) (lf 8043618171440365453450))) (node (node (lf 1138699) (lf 1384489) (lf 15906480331) (lf 3440955)) (node (lf 7674638256168252850316) (lf 97318524510375) (lf 12617996333166656798742) (lf 3219847)) (node (lf 101715094462601) (lf 11437260579666835947542) (lf 1612345298024710182) (lf 101715094462601)) (node (lf 8117288054694580748428) (lf 4228243487) (lf 7852466233) (lf 8117288054694580748428))) (node (node (lf 13624500363) (lf 1400875) (lf 1504253957957533710) (lf 3539279)) (node (lf 14161436819) (lf 11879702701) (lf 119311441764505) (lf 1179664)) (node (lf 32437673631771) (lf 3825639449) (lf 1925227) (lf 32437673631771)) (node (lf 88521357582479) (lf 1630279) (lf 3285391) (lf 88521357582479))) (node (node (lf 1140973579) (lf 129204361715851) (lf 63227757748243) (lf 3342691)) (node (lf 30238650327059) (lf 100617462112403) (lf 1810525) (lf 119857371365406)) (node (lf 102814874558611) (lf 11584834534455804051498) (lf 892973) (lf 102814874558611)) (node (lf 10805829785) (lf 14027399367) (lf 3473695) (lf 10805829785))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c3239ac48d0991 0xf7239bc6df05b2 0x21415c4739880e 0x1a0636586808e77) (w 0x1caa39ec6b90c41 0x1ae435b473f8aa2 0x1d060b8871c8d6f 0xf723a1c52f0a85)) (q (w 0x1b2c30e474589c2 0x1d1e2a885c08c3b 0x1d2639381710e3d 0x1d2e2f886c90ba9) (w 0x1b223a6c6cb0d65 0x1a04359474f8d96 0x18ee365863a8ea3 0x14fc3a9c5eb0d0d))) (q (q (w 0x1d3e3a786b28eab 0x1d3431747578baa 0x1d36127855c8c5f 0x1b243acc6cb0d35) (w 0x1d6e22783dc8d93 0x1d76085830b0699 0x17da3afc5ef0c05 0x9f416845f78cf2)) (q (w 0x1d8e10f82b68ec3 0xd3a3b2c3090699 0x1a6a3b3c115045e 0xc241c847698c3a) (w 0x1db636985d48ed7 0x180c2ea85ef0da9 0x188c35085fe8c07 0x79c06a81e48edf)))) (q (q (q (w 0x1dce076834c8ee3 0x7523bac117099d 0x99c15c477782e2 0x1dee37b86fb0ef3) (w 0x223bec2330a95 0x1af4314477f861a 0x82c17c86090c53 0x1e0609281e885f3)) (q (w 0x121c26684ab0b41 0x1e1619685ba8f07 0x1e1e2da839b0b99 0x1e2616b85570b15) (w 0x1e2e1ff8407099d 0xb343c6c0590ae1 0x1e46190830e8f1f 0x19323c9c3cf03cd))) (q (q (w 0x142c1ea86750d62 0x193611885448a17 0x1b0233ac11303cd 0x1a8432d45f18be2) (w 0x197633c865c8cb7 0x17a431947958c4a 0x1e661da86fa8f2f 0x18f2336c6cb0cd9)) (q (w 0x1e762fe879b8d8a 0x19423cfc66d0d81 0x1e8630983d50bca 0x1d12367c6cf0ba9) (w 0x17ac311474589be 0x1e9628f87228f47 0x1e9e0ff81e30226 0x66a3d4c61d0d81))))) (q (q (q (q (w 0x199a0cdc19d000e 0x1b2c331419d8d72 0x1a8436846678d66 0x188e2ea86230f57) (w 0x17bc31347ad8576 0x1ebe36286c28c4f 0x18aa2f6c5ed0c01 0x177e30782fb0bbe)) (q (w 0x184a300c64b07a9 0x12fa2f2c20b0bca 0x27c0f246138cc6 0x198e08481e28c57) (w 0x16c1c847b18312 0x9ec00447b38726 0x223dbc70d0f6b 0x7a23dcc18d0312))) (q (q (w 0x15c23ddc18d013e 0x17c432b47bd84fa 0x1f06297856e8f7f 0x19ba3e1c18b03c5) (w 0x14bc2d4466f8d8a 0x14f43a986688f8b 0x1cf43194669897e 0x12c40dd80ea8c67)) (q (w 0xee4385473d865e 0xedc37d470b8dee 0x14f2385c70b077e 0x149c38247c78aa2) (w 0x149c39647078e0e 0x1f2e19280ea8f93 0x1c923e6c50f037d 0xb323e7c6f502c2)))) (q (q (q (w 0x1dbc0eb47d184f6 0x13323b7c3bf0576 0x1b4a244c4df0912 0x180c0eb46d38cf2) (w 0xe9417e83908fa7 0x42c183834c8fab 0x1a7e2f5869e8faf 0x1f6637a85050e49)) (q (w 0x1f6e14d82a90ae1 0x17123eec4450b0d 0x1b2c34647df8b5a 0xe7c13383828fc3) (w 0x83410883728fc7 0x105423a84fc86e7 0x1f9e29187008fcb 0x1c92355c6b90d55))) (q (q (w 0x15c05d47e98a36 0x1d6434647eb80a2 0x1fb636586a68d1b 0x1c9a3f7c5ef0d5d) (w 0x1a6a3f8c713043e 0x1b1431847f38fda 0x17c435347f58d52 0x1acc2e345f18b9e)) (q (w 0x163434685648d4f 0x1ad63d786b48d1b 0x18243fbc6bd0bad 0x1aa23fcc20b0002) (w 0x1fb435946a98d8a 0x16643fa833e8ff7 0x99c15e47fd8ba6 0x1e9c1ae86ec8fff)))))) (q (q (q (q (q (w 0x12b625680ea8f4f 0x2400c40f0071 0x1a722ebc5d90bae 0x16b42cd45d98f5e) (w 0x20160c580089007 0x18be1a0862f0b8d 0x187a403c2990511 0x202e31e88098d8a)) (q (w 0x13e20dac1b50a2d 0x87c1a0480d8322 0x174c17a8384901f 0x204e10f82bc9023) (w 0x7a22f7c5ef0c89 0x87c29f464581da 0x18ee31d86c0902b 0x1c722f5c5eb0c69))) (q (q (w 0x205e17682f5072e 0x16c40cc05d0ae5 0x20762ba856e9037 0xd7440fc1ff0dd9) (w 0xcf43fa859a9043 0x15c02c85728feb 0x195e3ac86569047 0x1d6610a825f05a1)) (q (w 0x209602d805703c9 0x209e0c9848f09f9 0x78a409c5d31025 0x434265482981b2) (w 0x64c27c44cb8e8a 0x1a4e35086929057 0xa8416646418c82 0x92416642a18536)))) (q (q (q (w 0x17ae2f586868d43 0xe0a416c2f50701 0x1a3a320c5650c82 0x17bc1bf482f8d8a) (w 0x1da63b482b89063 0x1a3a2a3c24d0a8d 0x100c12e48099012 0x8541a04833880a)) (q (w 0x20de2bb85d0906b 0x1a142b384530a7d 0x18842f385e90d1e 0x149c13382bd0c3e) (w 0x123427e44538ba6 0x17a62bb858c8bcf 0x792342c6b90d09 0x1342347c2cd00b6))) (q (q (w 0xf7241cc01f0046 0x1fbc2ce483b8952 0x1fbe1a185270c6e 0x13e241ec4010999) (w 0x62c0f4483f887a 0x210e31982b69083 0x16b42e287fb0b35 0x211625183dc8ff7)) (q (w 0x166a423c4d90b89 0xbd41cf85f18be2 0x14f42f583409093 0x212e13f82d08bd7) (w 0x1742426c6930ac9 0x99c2bb82b90f52 0x92c11c47a98ba6 0x192a427c351069a))))) (q (q (q (q (w 0x192e1ea80010fee 0x1fde17782f30ff1 0x6f2428c3310b75 0x792429c06d0762) (w 0xc241a84855812a 0x2166184839690af 0x82a42dc3a70729 0x210c1a147a18f42)) (q (w 0xf72421c21f0ba6 0x10041f94035806a 0x144c1ed851490bb 0x145624684cc8a27) (w 0x16823bac7450ee9 0x122c27c885f895e 0x20f641e84d090c3 0x13f22efc5df0415))) (q (q (w 0xe240cb483f907e 0x3dc0e9486381b6 0xc242d448658a42 0x21a62a0853290cf) (w 0x171217fc2ff0699 0x16b43a7c5d50e9e 0x21b633786cc90d7 0x192a437c5d509da)) (q (w 0xe0a438c4170836 0x1e760af88650f3a 0x13e427b805d0859 0x21ce0c8839290cb) (w 0x64427e856b072d 0x21de2bb856090eb 0x21e600b84050075 0xee40e9425784ae)))) (q (q (q (w 0x11dc325487b82e2 0x9cc109447788fa 0x21f611982290012 0x21fe19383310721) (w 0x22061dc815f03a5 0x30c05f80130075 0x1a8635082d09107 0x2162442c3090b45)) (q (w 0x1b4c33548598502 0x180c43d46d38baa 0x222636685d4910f 0xd3a309c6cb0c25) (w 0x1b321b6c22b06da 0x1b0e2ea86c30d8a 0x19441ea46cb8b96 0x1b36015814c8ca3))) (q (q (w 0x1c22445c6c10b99 0x1eac3434709877a 0x19e433546878baa 0xe142f786d48cd7) (w 0xfd426447ab8baa 0x18de3248636911b 0x223e2ea833f0daa 0x1332448c0fd06ba)) (q (w 0xe02449c4c90042 0x18dc1a14895873e 0x2236449888c912f 0x8e244cc7570e8d) (w 0xd2c1a6889b803e 0xd34107889a913b 0xc9c2dd489b8696 0x14bc44fc5a10b52))))))) (q (q (q (q (q (q (w 0x228e1f384ba9143 0x14e2364c6c90ba9 0xda41a548a58aa2 0x151401183f2914f) (w 0x1d342a648a98a86 0x1b14444474d8a86 0x22ae1c1863d8c7a 0x13c2456c1710709)) (q (w 0x193c1ea48af82e2 0x193e21084f687ab 0x19ca458c5250b41 0x65427e46738cf2) (w 0x1b4636885d49167 0x10aa45ac107067d 0x22de2b7856d00be 0x1bda31ec63d0701))) (q (q (w 0x21b427746f78e12 0xea41c947098baa 0x22e606b81e290db 0x12ea45dc2150a75) (w 0x21c0ea46678cce 0x1f2e06887ca917b 0x122245fc4af10a1 0x147443d4489821a)) (q (w 0xdb608a836c90f7 0x1dea460c8210fcd 0xee43ce470b8e16 0x17862f080008ef7) (w 0x22f1c5e30001 0x177400045db8bb6 0x1776304820a8003 0x82a304c60b0415)))) (q (q (q (w 0x183c105460b8c1a 0x82e308820a8c1b 0xc7a14bc61b052d 0x194c1fe431f8c5a) (w 0x175636a85d487fb 0xc7a14bc6c5052d 0x19e41fe431f8d72 0x17e632485f887fb)) (q (w 0x176a307c6bd0cf5 0x1afc30445db8d7e 0x635880008c13 0x1832305c6b10c15) (w 0x19dc2f9460d8d32 0x178633b85e08be7 0x178a1eac67707a9 0xedc3f145e38c8e))) (q (q (w 0x186e0f6877a8c23 0x18b626b84d507a9 0x13cc26081d108c1 0x1b44337819d0cb6) (w 0x1d1a323c8890d9e 0x59c44a46498cce 0x199e33788888ca7 0x1e8233bc41910dd)) (q (w 0x16c14343f987f2 0x19ee14d82868cf3 0x37434cc3970726 0x1b242c646b1800e) (w 0x1af6251885e8d73 0x12962d184a50b51 0x59c2e8879f09e1 0x192a35fc39f0a0a))))) (q (q (q (q (w 0x1622362c3e907c2 0x11d445846d58d92 0x1dee11a834e8e8f 0xa1a3cec7b3050d) (w 0x17642e647e380ae 0x178c330485f8b1a 0x225623a85a490df 0x67a458c60303a5)) (q (w 0x46c1a648c3800a 0x15dc35c48c58616 0x231e24884d08d73 0x22464c3f109a1) (w 0x1e7c27748cb823a 0x1a8e33986a28f3f 0xe7c0b3879f0b9d 0x233633684ee8f3f))) (q (q (w 0x173c329859509dd 0x234614f8586919f 0x1dca469c01b0011 0x2640f3477385da) (w 0x1e7e282879e91ab 0x1e8246bc0ed03cd 0x233a46cc57f0afa 0x13ba467c50502ce)) (q (w 0x192246dc1610a0a 0x74268464987ce 0x237e08984cc91bb 0x1262470c5770b95) (w 0x238e26784c901b2 0x13ba472c5250b31 0x15b2473c15908ea 0x10cc22d48e98a5e)))) (q (q (q (w 0x342f148eb8872 0x11622f845b008a 0x614476c42709f5 0x23c617688e491df) (w 0x1342479c3af0425 0x232247ac3f1022e 0xf7c26748c9824e 0x23862d688e091ef)) (q (w 0x23b247cc1850bcd 0x16ac2d148ed832a 0x1534201854491f7 0x16ec3c2889a91fb) (w 0x23a421e88b69137 0xfc426748b78a5e 0xe54191831091ff 0xe52481c3971203))) (q (q (w 0x241e14089058306 0x21c2484c0db0699 0x37c358490b820a 0xe9c13c83948d63) (w 0x11942be8588921b 0xf641f688e2921f 0x244e21684fa9223 0x23ea48ac3090695)) (q (w 0x33407548fb8a4a 0xf72066c15502ae 0x2342287c50f0a1a 0x23462b685730892) (w 0x182e305861704d9 0x133a48bc12311fd 0x8c11b49198246 0xc4a48dc5450a86)))))) (q (q (q (q (q (w 0x24761a8834f0642 0x23fa48fc121046a 0x110c39c4921824e 0x36c18847398952) (w 0x165a491c391072a 0x228a2cbc6cf0d56 0x1dea369c6d308f6 0x110c1ee477b822a)) (q (w 0x249618483929147 0x2272493c0710175 0xe7c46749298612 0x24ae14f8282919f) (w 0x173a496c50f09f5 0x86c29d492f8b5a 0x41c0eb45538aa6 0xbe618c82f89263))) (q (q (w 0x152a499c43d1075 0x19cc27849358a9e 0x133249bc1710eda 0x133249cc491023e) (w 0xf6c271493b8922 0xc8c18744e387ae 0x24fe1868396927b 0x1262422c43d1089)) (q (w 0x10343a649418942 0x11ec25e49438a86 0x251e3bf8392928b 0xd2a4a4c11b03c5) (w 0x197434a494b85da 0x2536292853a8d2b 0x253e20682550ab9 0x25462da85b311b1)))) (q (q (q (w 0x1d32220c44100f1 0x36400449538a5e 0xabc0524955803e 0x256613e839692af) (w 0x15ca4adc05b0011 0xb94167495d8a5e 0x25861cf85d092bf 0x13c24b1c25f0599)) (q (w 0x155c46c49658832 0xa041cb49678aaa 0x5a40b685e292d3 0xe54191839692d7) (w 0x25be0c3839492db 0x25c625584a10b41 0xe524b9c09b059d 0x14bc4b8497584fa))) (q (q (w 0x25e62c8886892ef 0x201e167880705a1 0x25ee27d80dd09ed 0x10aa4bec3050721) (w 0x10ae2b9856f087e 0x21e24bfc30d0725 0x21e605e80bf04a6 0x14f24c0c3b111e5)) (q (w 0x71a3a8c5c70ea2 0x220a4c1c1c3019e 0x2616061825b0822 0x21da4c3c01d099d) (w 0x8a416447478e8e 0xe9c1d282129313 0xe5406d83909317 0xdbc1b88212931b))))) (q (q (q (q (w 0x116c21a8588931f 0x1a6c344865d08ca 0x18ec41b44358d02 0xaea22dc39f0c22) (w 0x1a1429d463b842a 0x264e313863a9323 0x26562648955099d 0x265e06b80190011)) (q (w 0x13344ccc4a909f1 0x1da24cdc0d701b6 0xf723b4c5e904ce 0x10044ccc83f1332) (w 0x62c4cec4d1099a 0x243f4811d091e 0x1f9c04f80a10f4a 0x210608e8840933f))) (q (q (w 0x64440384f51071 0x1084004812303d2 0x1fa43d288410846 0xf4416749a18fce) (w 0x48c0f388391347 0x21044d2c18f0012 0x267c3f387a50fd2 0x1e5c460833c934f)) (q (w 0xb3412f88110c7e 0x8bc38a82f507a2 0x123439789a3042a 0x2409181e7134e) (w 0x5640c8818f0e3a 0x1fa43d288410ba6 0x1bd24d3c7e7133e 0x26a63f4850f073e)))) (q (q (q (w 0x11d427f85ad1091 0x7ec37a883f09f6 0x1fa42f3872f03ca 0x269c0f481250e2a) (w 0x1f9c3d2899f1342 0x13ec22580609093 0x24424871d0f6e 0x26844d381e90246)) (q (w 0x1fa43d28841055e 0xb32424c7e7133e 0x121427e805f07a2 0x240f2884907ba) (w 0x7a43f488410246 0x26943f387a5133e 0x210442483dd090a 0x1f9c4cf87e90f4a))) (q (q (w 0x145c02f84fa9093 0xf641eb83d1059a 0x48c00481e51092 0x269c0f487e91082) (w 0x7ec3f387a5133e 0x1f9c4cf89a703ca 0x267e4a084ce9093 0x224d0c1230011)) (q (w 0x128c45149a581ae 0xc3a451c4fd09f6 0x269e2d485a1064e 0x222bdc57b0b99) (w 0x79c0f28123031e 0x1e943f487e71082 0x1f0e08e87c29083 0x13344d5c40107e9)))))))) (q (q (q (q (q (q (q (w 0x26be24789ad89a2 0x16a24d8c48d0b51 0xc9e24685a1064e 0x1234193830f0b51) (w 0x26d613d89029367 0x1f9c402c18f1009 0x23043ef49b78fd2 0x26e6118834e8fbf)) (q (w 0x150c2a6824f046d 0x26ee1e680ba8a87 0x1c524dec12303cd 0xbb417a89bf86a2) (w 0x15c422485169383 0x202e405837e9387 0x2544e2c8490e6d 0x47442081230012))) (q (q (w 0x271e3f387a503c6 0x210c4e4c5430e55 0x1c34396853504ce 0x1cbc40b80ed1092) (w 0x1c744e384fd098e 0x16402b85e71206 0x1c54091811d0012 0x21043d281e3024a)) (q (w 0x1ff2421c7e90fce 0x15cc29287a70b5a 0x1cbc40b80ed1086 0x15c02c85e70e2a) (w 0x47442081230012 0x1f9c3d281e3024a 0x2644e247a78fd2 0x1f9c42087a7136e)))) (q (q (q (w 0x204417689be8ffb 0xae430f879b070a 0x1c342e982670ffa 0x1c740ac807d1092) (w 0x1234397801b0322 0x7844db801d09a2 0x1fa43f388410f4e 0x24ac2b647fd8f4a)) (q (w 0x167429288118ae6 0xe7c1c0863f0d56 0x1cb448e871505ea 0x13d4246872f0ffa) (w 0x6c00e84d108ea 0x26dc0f0871d0dea 0x6440be818f0316 0x1e9442087a702b2))) (q (q (w 0x1f9c3f488490ba6 0x1e9e404856483c3 0xf723fec11d03c5 0xc4c1a6480987da) (w 0x247411c820f0496 0x21061008736902f 0x210e42481e10fce 0x166a495c2d90db5)) (q (w 0x189c15b49bf8d52 0x271e17a833c938b 0x133a4e5c3c90729 0xf2201c40d0806) (w 0x942a5840d04b6 0x87c39583f111fe 0x2242e982bb042a 0xf6424870d0dbe))))) (q (q (q (q (w 0xfc42b884f509a1 0x97c133872d0e7e 0x1c744db88490e1a 0x15d42c787e90322) (w 0x80436f84690b1a 0x273642181e10fce 0x91c4e687f70709 0x163c2c6829500ca)) (q (w 0x17dc34d80b10166 0x187c312861d0f36 0x1b7c0448469007a 0x174c42181ff0402) (w 0x212438681e103d6 0x1c744db800b02b2 0x7a40be86f50322 0x1a0a01ec7e70fd2))) (q (q (w 0x115c29f8567105e 0x1cbc229852708b2 0x1fa410a8839091a 0xd3a032c8490e1a) (w 0xaea059c1e1079e 0x212440842478112 0x8d441c848d0a66 0x19214ac7e90166)) (q (w 0x13d414a872d04ce 0x2cc11a88390e56 0x1c3438e803d0e2a 0x63c0c889b71092) (w 0xf63f487e703d2 0xf7426983ed0e69 0x16942d584af0b8a 0x174c460833f05da)))) (q (q (q (w 0x13e4092871501da 0xf40ed87e9107e 0x18dc35b81e10fce 0x14c42b386970d22) (w 0x105409289b30a4a 0x2124386826706ea 0x76c27e84270e5a 0x474091800903c2)) (q (w 0x1963f487e7007a 0x1cac4d483ed0a85 0x1e6c2b3837f0a4e 0xcfc31a86310d26) (w 0x1cbc29a82f51182 0x1c342e9826700ca 0x49438a80ed1092 0x109c396841509f2))) (q (q (w 0x240f081db09fa 0x1f9c01e811d0246 0x272c38e40658fd2 0x1fa427e805f00ca) (w 0x48c00481e103b6 0x1963f3803d023a 0x27242e9821f0fdd 0xe54140872d0a6a)) (q (w 0x1c3417683110646 0x7840ed80ed1092 0x48c00481250e2a 0x131c23a87e7023a) (w 0x194246872f007a 0x1ebc49740b38fd2 0x170a14ac3990c62 0x153c2d6892f0d6a)))))) (q (q (q (q (q (w 0xa541a082150a92 0xe640f085d31182 0x203c395438589fe 0x174c4608385052a) (w 0x13fc424870d03c2 0xa0402f853509f6 0x3b405983970726 0x49438a81e103b6)) (q (w 0x1f9c08e81230012 0x1234397803d098e 0x200a059c7e900ca 0x230419f86310d52) (w 0x11d407681e10ba6 0x1cbc059871d05ea 0xf40928715091a 0xf63f480650fce))) (q (q (w 0x1f9c1cf81fb0de9 0x16b42cc406583c2 0xdfc31f86ab0167 0x212438682670ba6) (w 0x6c427429580ca 0x212414a82ed1382 0x1f9c0f0803d03be 0x202a14ac72b0a4e)) (q (w 0xa5438a881305ea 0x1f42e9826700ca 0x1cac424870d007a 0x159c3f2859c852b) (w 0x204c30f882f0d52 0x20fc0da43858a4e 0xc44247882b1336 0x97c1cb83950646)))) (q (q (q (w 0x77403e8715070a 0x1c343f381e1007a 0x6d63f4872f1092 0x1344266801d1355) (w 0x13ec27f892e870b 0x1f9c0ee800900b2 0xe643f4803d03c2 0x6c1e0834e88a7)) (q (w 0xe5c1ca830708a6 0xa5438e81b503ba 0x11d42ce87ed0d82 0x7843f381df070a) (w 0x1cbc3958527007a 0x24bc2e485c48783 0x133c1a984ff09a6 0x105400e834f09f6))) (q (q (w 0x159c2b18009042a 0xf0412f8057057a 0x189c34986b30d82 0x167435786ad0fda) (w 0x77403e85d3036a 0x123c23a88490e1a 0x7843f381df070a 0x1c743958527007a)) (q (w 0x6d63f4872f052a 0xe5c1c980570cf5 0xa5438e81b505da 0xf40ee88490e5e) (w 0x6d62af87e703c2 0x1f7a14ac8d109f5 0xf0640986210d6e 0xd44267871509a6))))) (q (q (q (q (w 0x15c004801b003a 0x1f4176839704be 0x1cac424870d03ba 0xe14246872f091e) (w 0xf40f087e703be 0xf0438a44538fd2 0x1cac424870d00fa 0x77c1c2848d0e5e)) (q (w 0x1fa401e81e10fce 0xd4c3fd43c189a6 0x133c26983c1069e 0x15c004801b003a) (w 0x1cbc247847504be 0x1f9c0ef8385091a 0x114c3f4803d03c2 0x1b0440e85cc8783))) (q (q (w 0x11d42d6859b0fda 0xe6422985330e5e 0x6d439683c1072a 0x1fa40ef8385091a) (w 0x1f9c0f0803d03ba 0xf061548586836b 0x87c17a88c10fe9 0x212438681e10ba6)) (q (w 0x205c00d891c88a7 0x1c542d6845288af 0x21240da871d08ae 0x1cbc24784750e56) (w 0x1f9c0ef8385091a 0x6d63f4803d03c2 0xa2a229c4d311ed 0x742a6428b80ae)))) (q (q (q (w 0xfb44cc44578036 0x1ea222cc4d1099a 0x1cb41ca871d00ca 0x1f40fd89c30792) (w 0x25436f82d900ae 0x13ec27f88490e1a 0x78402c87e903ba 0x153c2c540658fce)) (q (w 0x14fe1f684ce89eb 0x77427e848500c9 0x78401e87e900b2 0x7fc27240658fce) (w 0x6c242854b0806 0x123c00488ff003a 0x1943f481dd08b2 0x1f9c01e81df036a))) (q (q (w 0x100c2ad403d83c2 0x6d626984ce80cb 0x7860c580d903d1 0x13ea201c0210a99) (w 0x159e45984970946 0x172600180070259 0x252a01ec03d0f49 0x17bc15b837f042a)) (q (w 0x4844d245f78c4e 0x125a30ec34f0696 0x87c395461f8946 0x18c606c85a48c43) (w 0xed4177839b06fd 0x18fe2bb85cc8c6b 0x19ee2b7843f0ae5 0x1a0e04480930dad))))))) (q (q (q (q (q (q (w 0x163a348c3e708bd 0xeec37c469788d2 0x24c3e946ad877e 0x188631087148d5f) (w 0x12f235ac4690dbd 0x1ad42c747a5820e 0x1f7e03980c28f53 0x19ec2b783c10729)) (q (w 0x1f9641885d48783 0x9ac3f3c5e10c31 0xb8416f821284d7 0x1fb60c883968fd3) (w 0x1fbe08780a103cd 0x198a3ccc7990df1 0x15405147f58316 0xb2402a88d28ff7))) (q (q (w 0xee4387480b859a 0x634004480f877a 0x1ab635686f69023 0x84a37bc7ef0e19) (w 0x1ed41ca481384e2 0x20760c68394902f 0x1bdc109800904ee 0xeec1da871d0f62)) (q (w 0x203c3cc46f78e2a 0xe544c6880a8f33 0x1e641098271101f 0xf0c1e786f70d5a) (w 0xdac1b78371079a 0x17a432b845c8def 0x195e2e984690832 0x20c62d184a50f09)))) (q (q (q (w 0x424421c18903d1 0x27c05080088213 0x213e47e83f29093 0x23061a880db1291) (w 0x1512469c52f0a99 0xca41c848f78a5e 0x94412582c88653 0x252e0fe88d4923b)) (q (w 0x10b24ccc4a30929 0x53a216c4fd107e 0x2840f4402f805e 0x9c415083949337) (w 0xca619083288543 0xe124d4c7b90e39 0x12340cf49ab9192 0x1c341db89a8936f))) (q (q (w 0x270e09287929383 0x270c1c282311381 0x2406e80db06a2 0x1543c949c1824a) (w 0x78a4e0c1251382 0x270409289c3879e 0x1c341db871c9383 0x27041e781e70142)) (q (w 0x6c3c949c1824a 0x273604f80089393 0x27044e7c3b50e29 0x179433f852a9383) (w 0x274e0bb87fc93a3 0x26b24e0c9c10e39 0x48c40849d58922 0x27040f381e5023a))))) (q (q (q (q (w 0x1ff60c487fc93af 0x27043fe884913ad 0x20e4011899e93af 0x275e1e789d693b3) (w 0x10b24cdc1231335 0x6444cd8009091e 0xd424edc27d04f6 0x7741ca49dd845e)) (q (w 0x25404c800893bf 0x278e0c8839493c3 0x279638683bb0e29 0x6340f280570729) (w 0x126442b89e493cf 0x275c26884cf0942 0x79c00d801d0ffa 0xf3c09181e30322))) (q (q (w 0xc441cb49e99382 0x241e189e693d7 0x27041e787fd13d2 0x7944cb83929383) (w 0x304223807a93d3 0x279c4f444478176 0x27b602c85e693d3 0x105e20d841708ed)) (q (w 0x1c544f7c3bd0e01 0x27ce42489e493e3 0x84c1d28303071d 0xb0616082df05c2) (w 0x11a441b87bf08b9 0x27d645c83928f7f 0x27940bd884903c9 0x10ae13e842a93ef)))) (q (q (q (w 0x79a4f9c9f303c9 0x240508761003e 0x22562d5889493f3 0x6344f289f90e59) (w 0x1a8c27849f993e6 0x1f6420c84690bd2 0x27dc39285d30dbe 0x27e44f9819102b2)) (q (w 0x1a8e4f282e505a6 0x1a3620c84690d19 0xe2c00f879307a5 0x27cc351880b059e) (w 0x63400489e50142 0x6240f246a393e6 0x20a421647938d46 0x6244fa4829800e))) (q (q (w 0x1b7c20c87be93e7 0x1f642e9807d0e5a 0xea41cc809d0e4a 0x1e4c13e882913e6) (w 0x1e4e351818913ca 0x6243c988b9072d 0x37c1c946a38d46 0x27c23c9c19309fa)) (q (w 0x8cc16746a38d46 0x89c4b947bf88ae 0x6400f82ce9173 0xc6c21c83f892e7) (w 0x172c2c482930486 0x15b2149c58b0b9a 0x11ca18dc56f00be 0xe4a1fcc47107ae)))))) (q (q (q (q (q (w 0x15c144447180b6 0x92c106891d059e 0x15442c5447384a2 0x824019814e8b13) (w 0x65e02e81968b97 0x157236ac5770da9 0x27d612c89f3881a 0x1d0a4fbc2670ac5)) (q (w 0x224fcc40d0802 0x1e5415d49fb884e 0x27f6418834c8f2b 0x16ea314c6290bb9) (w 0x26924ffc5a3094a 0xb3c1a7834b0136 0x149c3aa86d08137 0x280637b81508eab))) (q (q (w 0x1bb2501c4090ab9 0x46c4604a0589b2 0x281e1f3853c9183 0x275c504ca050e45) (w 0x27c06f800893af 0x1e044cd84cd069a 0x15c1644a0b824a 0xd2c06b8312941b)) (q (w 0xf444054a0f869e 0x2404f805b03ce 0x13341a780dd045e 0x275c50481251416) (w 0x273c1dc870109a6 0x27324ebc3b70e1a 0x7fc50081e701a2 0x4441a7834d045e)))) (q (q (q (w 0x1c3437b84d30e2a 0x1c041db83b513ae 0x9fc3c743b58772 0x1e3e50682ce8def) (w 0x273612a824f059d 0x1f424ebc7b90f01 0x6340f447d1813e 0x1f62421c8430012)) (q (w 0xe2500c4ff09f2 0x24c0ec4a0b880a 0x28460728156941b 0x752509c09303ad) (w 0x22c2f14a158126 0x14c2204a178ca2 0x22be28e88ae8883 0x25123d2c5210f49))) (q (q (w 0x43c4a545198a32 0x251609389dc821f 0x22f246dc51d11b5 0x14743bb48bd8a46) (w 0x148629089308eef 0x1b4a48fc005123d 0x644d546d38a36 0x20a60c588289263)) (q (w 0x17da323c5230c8d 0xc05445f7876e 0xee43bb40a7814e 0x14861de85208153) (w 0x19da3bbc0071369 0x6446e46778a36 0x252e293853a91bb 0x84a461c0031185))))) (q (q (q (q (w 0x14b24d5c36906ca 0x37c4d649b58cfe 0x27764e0834d0012 0xc4e18980050471) (w 0x28e3c780a3059d 0x202a50cc1771291 0xd3c06d822f12b6 0x202a50dc9c1069a)) (q (w 0x174c3344a1d80b6 0x151447e855c8cd3 0x28860508700943f 0x9d429a830b0012) (w 0xd441b48a1f1356 0xb244e783b9069e 0x158a511c2cf0f1e 0x1f8635987e10aee))) (q (q (w 0xed42d285ab0b8a 0x9d429285350e0a 0xda41b28213143e 0xd2c08d80d906a6) (w 0x288c00c89a50012 0xb3c164878f04be 0xd2a511c9cf0772 0x26ac4cbc34f132e)) (q (w 0xb24167853104ea 0xee45104a258f1e 0x3642d44a218012 0x28841858351144f) (w 0x288c512878f059e 0x1f842e34a21939e 0x1c0c38387050aa2 0x1c1e1a983b50772)))) (q (q (q (w 0x270a3f0c3e70e45 0x2408d835101b6 0x9d438380a1139e 0x97c167878f1446) (w 0x273c4d58a210592 0x1e3c16789cf132e 0x182431c83628e0f 0x18261dc870086c7)) (q (w 0x18e608d89091291 0x242604f817903c9 0x24347c09f0d1d 0x1d424cbc22f0c72) (w 0x8541da85510fc2 0x1c1c4cb89c106a6 0x8c43958609139e 0x1ad23f0c9cf0e0e))) (q (q (w 0x27724cbc7e10402 0x19424e1c11b000e 0x1cbc02284bb08f2 0x231432e866b07fa) (w 0xd4c3448435026a 0xf9c3a8853d0cd2 0x1cfc39586ed0e46 0x3144e783b50ba6)) (q (w 0x8c411782151386 0x1f840ff89cf0e0e 0x286c3c0453d932e 0xf9c3e349c3824a) (w 0x170424f860093bb 0x1acc2eb83fd0976 0x3c407d81350cd6 0x1d443448681086a))))))))) (q (q (q (q (q (q (q (q (w 0xf9c01f87c70cd2 0x1cfc39586ed0012 0x265c10a83b50ba6 0x8c43f081ff0a7a) (w 0x3c64e78707045e 0x1c8c04f89c3139d 0x8bc29e800901e2 0x14ca078c9cf0e0e)) (q (w 0x3c438040fb8b3e 0x3c61db870d0772 0xa0a09ac3b70e19 0xede2b7856d00be) (w 0x23a402f82990505 0xf7c2a543b98f82 0x1aec34f869687fb 0x3c417286b4886b))) (q (q (w 0xc041a5453d826a 0x15bc33d85868c03 0x1a062a887328cd3 0x792344c84f0a99) (w 0x146439146bb87a2 0x1cce39787078e4a 0xf441a782c303cd 0x4d407889cf079a)) (q (w 0x184c34d47518c12 0x174c3a880ed07ce 0x4d4118872b076a 0x1cfc2c743b5939e) (w 0x8c429e82d3076a 0x1c8c4e7813501e2 0x18244e78751024a 0xb4402d86ba876b)))) (q (q (q (w 0x4d40788009013e 0x18243a881210236 0xe4a078c3b5139e 0x1e743ea413581aa) (w 0x1e821dac3a50422 0x4641a6453d86c2 0x182618488308ba7 0x184e4ff822d0a61)) (q (w 0x4aa35dc309122a 0x11b446c47518042 0x24a4124891488db 0x1f8617e82128f3b) (w 0x6622c9c59310ed 0x213e4c6839500ba 0x203a4cbc5510b85 0xf4440749c384fa))) (q (q (w 0x286e1e886a2939f 0x178a510c48d0b41 0x22ca0adc15d02b6 0x17642f4415d884e) (w 0xba43f045d9906e 0x7c1a64a2385ce 0x22512c309122a 0x6d2514c0d712e6)) (q (w 0x641a741b5803a 0xa942b74a2b8036 0xb6436b4a2d8cd2 0x28c606a8008945f) (w 0x1f82519c11f0699 0x28d61a6834f045a 0x24ba51bc22d0d11 0x22542e746c38d86))))) (q (q (q (q (w 0x19cc360889589de 0x146c51cc76d0e96 0x28f6231845e9477 0x202a51fc2e11311) (w 0x9f451f4a418326 0x259c26b85c09487 0x3f43174a4591b2 0xcfa317c35d09b2)) (q (w 0x24741094a4785ea 0x1974230491d8652 0x17c2f34a498eda 0xda41094a4b80b6) (w 0x293e0af86f2949b 0x3c413387a70ef1 0x3c413386408f4f 0x294629387268c83))) (q (q (w 0x1c3a529c4190e49 0x293a52ac0f10776 0x8ec3c74a4f82e2 0x97c1644a578012) (w 0x41c07a86e894b3 0x17ae10f85ea8dd3 0x1e252dc0ed0999 0x1e60e381c1009e)) (q (w 0x1bba4e3c0f1138d 0x1c4252ec16702e2 0x1ba637486e701ee 0x22720f8c1f10dbd) (w 0x27142ea471185da 0x2676246899c938b 0xffe1ff84070e69 0xd02203c0f10da1)))) (q (q (q (w 0x3c431e4a5f820e 0x29864d284cc8c7b 0xa042b980fb072d 0x1daa07dc8b3032a) (w 0xf0c1b28a4d04f2 0x298e2558784949b 0x78a532c0930e01 0xd42533c1e50032)) (q (w 0x2726090834d1392 0x29a618586310699 0x161a318c9a50c61 0xc741054a6b889a) (w 0x4d40044a6d8482 0x29c625585b894df 0x7040de80730a21 0x29d6335873294e7))) (q (q (w 0x1cc253bc3bf0e01 0xaec3bc8719043e 0x29ee2bb89f694f3 0x29f61c883450591) (w 0x29fe1d382770ed5 0x287a540c4690d71 0x2140ea4a83842a 0xf43a54a8582e2)) (q (w 0x1d5e3ab85c2950f 0x203a4f4c9e903c5 0x15bc3348a2d0552 0x109c2b94a8984fa) (w 0x2554140887e9517 0x219c3b2891513fe 0x219e30488850612 0xe4a43fc67d0a55)))))) (q (q (q (q (q (w 0x2a360bf83038606 0x2a3e2a289cd143d 0x2a461ad83570bc9 0x26e41a5801d1349) (w 0x95412c89cd0f1e 0x1934118854d143e 0x162c2de85cc8c9b 0x5de0bb86629527)) (q (w 0x14ea331c4931055 0x9fc16646878d0e 0x26a54bc823152b 0xe641e9409b8f1e) (w 0x2a6e35488889533 0x22a254ec6930ac5 0x109c07d48a98aba 0x28ac11782ce81f7))) (q (q (w 0x2a860bc8854953f 0x27a24e7c3c9139d 0x2a8e1d4817b03f6 0x101a552c16d0bad) (w 0x7a2553c577153a 0x129424a4aa982b2 0x19bc44a4aab8b52 0x1f44b148958f5e)) (q (w 0x2ab603e82ce92c7 0x1d3a557c1030bad 0x20b2558c03d1412 0x57c45e482d81e2) (w 0x2ad62d589969567 0xcf2301c6031179 0xd0a45ec35b042e 0x173255bc2bd03a2)))) (q (q (q (w 0x2a9247dc9f711f6 0x2ae62ee8aa582d2 0x2adc1ce821d042e 0x189c3d5837f0c6a) (w 0x3c42ea85ef0c6e 0x2abe07f8aae9577 0x1fda55ec52d0a75 0x984132821d042e)) (q (w 0x3c413387e4957f 0x177430785288fcb 0x14a42d785989583 0x13d22d7c67d0416) (w 0x178227ac5450aea 0x1bf2561c08f0116 0x17842d746fd8dd2 0x2b1629786888b5f))) (q (q (w 0x2b1e14c82a50ae1 0xbe2564c26706fd 0x3c41c1837f018e 0xd2c3c78a2885f3) (w 0x16724dcc2311372 0x24c0544a298a4e 0x190e32185ed1597 0xd3a566c225141d)) (q (w 0x2b3e0eb821501da 0x2b1a568c3671421 0x9ec4824ad380b2 0x16b423d85f0920b) (w 0x17c617683090e5e 0x160613c85810ae1 0xff256ac4110071 0x3f43724ad7842a))))) (q (q (q (q (w 0x284a25ac4b50dd2 0x87c3d646e581ee 0x2b6625987ca8f5b 0xd3a56dc0550331) (w 0x1e5434849939326 0x3b44c94795843e 0x18f24c9c7d30baa 0x8b45074add85da)) (q (w 0x2b860b5864a95bf 0x662571c2770729 0x2ea0ccc003000a 0x140d04ae58062) (w 0xb4c05f4ae78006 0x2bae515800895d3 0x174a576c6230579 0x221b3c3670602))) (q (q (w 0x2bbe0c185d382fe 0x18f251bc52f146d 0xc40a64af185ea 0x2bd622580bc95e7) (w 0x281a57bc3e71149 0xc141c94a07843e 0x2bee3f5828295f3 0x178257ec4450559)) (q (w 0x7620b9c17302ea 0x99c4564175954a 0x5bc20e84f2915b 0x252e10f894a883b) (w 0x28ba57fc237143d 0x189c3af82bb03aa 0x1ad404487689603 0x8441754b038dbe)))) (q (q (q (w 0x24c37d4b05841e 0x1bd45598700960f 0x2ace0f5820503fe 0x29563518a550e19) (w 0x2ec21d803308dd 0x1cfc34b4b09817e 0x2c360f786f49617 0xaea3a8c0d70ea1)) (q (w 0xa7c4744acf959e 0x22436e4b0f92ba 0x2c4416c82ba9623 0xd1450f4b118dba) (w 0x70c25880e89627 0x8d409540e9837a 0x4ae44e834b069a 0x81c58ac2e707a5))) (q (q (w 0x163c4b3858c962f 0x2c6e29788669633 0xd3c1a587510a99 0x23423a8c22d0a5e) (w 0x2c7627d84fd0b3e 0x2c7e1078adf0a65 0x22843c183491361 0x1e0e246852f143e)) (q (w 0xd3c26880231359 0x2c864b8889e935b 0x1b415683cb038d 0x10f403043cb8762) (w 0x2c5e1d88b169647 0xd3c592c54109a1 0x2ec3ee878c964f 0x7123c6c0690186))))))) (q (q (q (q (q (q (w 0xf2c02d83b100da 0x95c20784ce838b 0x184c45342578076 0x49c00443cb841e) (w 0x83c56f4613823e 0x2ca617e83b495bf 0x1f541d284710011 0x2434109447185fa)) (q (w 0x21a44cf8b268fab 0x1f540ca805d0ae6 0x8d400482fd0502 0xbf61a68307069e) (w 0x243413c88190011 0xea410383d28fab 0x21a614085729033 0x1392353c74b0d4d))) (q (q (w 0x2c9e26684d10802 0x20c2595c5510d4d 0x3544ad4b139626 0x3561c98391069a) (w 0x217601084c510b9 0x22a24adc2a505d5 0x161c10983d706ce 0xa941e943678a5e)) (q (w 0x2418d83670552 0xd9e3bd875d0a5e 0x2a9c4e285251505 0xbb447d48a984ce) (w 0x22243f286c1105e 0xecc1e947e58e96 0xbfe08582fe91f7 0x28dc541c119069d)))) (q (q (q (w 0x28de3bd8367045a 0x1b2616c86c90d2d 0xf4c17582991459 0x1a0c15c4b2d9302) (w 0x22741808212965f 0x243f5878c9663 0x2cc41b6803105d2 0x1e3658b82090eba)) (q (w 0x83c10682e911f5 0x109c5758b0891f7 0x283a3edc2a70fb6 0x6f2189c89d0626) (w 0x19a4141805100b6 0x19a2584c3af01ca 0xc4c01882e915f6 0x14cc1048b171612))) (q (q (w 0x2bee1578b308627 0x1bca31fc5ad0c7d 0x1b2a379c88110f6 0x2144c9487b8aee) (w 0x1ecc00f8a6e9613 0x2c5c5118a350696 0x84a537c3a907a6 0xf2c1da800914fe)) (q (w 0x216a1dac3091636 0x22599c2770306 0x9542a24b35920e 0x60c0044b37845a) (w 0xf4c109829910b6 0x2cdc1578b290752 0x8141e98b350a6a 0x2cd61b587d70752))))) (q (q (q (q (w 0x2cde1d4820507a5 0x2c5259cc2810011 0x1dec59a4b15874e 0x20941414b3586d6) (w 0x79c0bc8aea904b 0x1745874b3b83c6 0x2441187810426 0xd3c1808235045a)) (q (w 0x14bc4628125069a 0x2cfe09289ac967b 0x5e41758ad303c9 0x7ec4c0800907a6) (w 0x2cec090800895a7 0x2cee1008aa1118a 0x7941a4818f1555 0x8d4004809503ce))) (q (q (w 0x23142978b3d143e 0x2540c781e49557 0x2411a861c9683 0x2d0e09088d48c3b) (w 0x79a5a2c5ad1131 0x2baa4f0c9e1024a 0x78c0f38055118a 0x2baa5a3c1ff0222)) (q (w 0x78c0f380550c72 0x2d260ff811115d7 0x1522589c52f1625 0x15405245498b3e) (w 0x1411c88c0814b 0x2d2e24688dc8473 0x2ec05f840b0075 0x78c05281e68077)))) (q (q (q (w 0xaac535440b824a 0x29ae1d58a8c8557 0x12d20bbc1f702ed 0x3c41c041f7866e) (w 0xe0e07883828703 0x194a1bfc0f106fd 0x3c43bc44b581e2 0x1a4628f86908ca7)) (q (w 0x2a8220ec51d0839 0x35c09a41f983f2 0x18c60028630826b 0x2a123b4c0f10ed1) (w 0x147c3724779877e 0x1b961dd87ac8a3f 0x29e23d5c0f10f55 0xeec2f547ad81e2))) (q (q (w 0x1abe29186ae8bd7 0x2aca455c0f11155 0x3c44674a7981e2 0x1aee10786ba919f) (w 0x292252bc20d14ad 0x148c3014a498a36 0x180e0788b028a47 0x2c02542c3bf156d)) (q (w 0x14bc2d04a8d94ee 0x2ace0ff86749543 0x291a52fc3bd14bd 0xeec45e4a4781e2) (w 0xef61de88b4917b 0x2b2228dc51b12c9 0x14743bc48b581e2 0x147e1df851e8a3b)))))) (q (q (q (q (q (w 0x1aba3bcc0f11159 0xeec3ca46af877e 0x22b602c85668f2b 0xd340ed83c90725) (w 0x244a4b2c3cf0612 0x10b424b84a307b6 0xe5414c87e2892f 0x5ec1d481e507a6)) (q (w 0x5ec1d489e88fc7 0x6445680089227 0x6440f281e31292 0x63442c83ca915b) (w 0xc241da80091252 0xe4a1dac8c5144a 0x5ec1d481e3068e 0x2402b89ca868f))) (q (q (w 0x4941a683071456 0x27644eb49298f02 0x24a409281dd0322 0x4941a7834d060e) (w 0x744cf4929879e 0xa7c109499f91ba 0x272e0928aea853f 0x23824ebc5770e59)) (q (w 0x1f6439986650f5e 0xa0402f872d0ace 0x28140fd83c9072a 0x3b4397872303fe) (w 0x46c090800903b6 0x17044b385cc8237 0xd7c35b87af0a0e 0x21ac36788890d86)))) (q (q (q (w 0x4862d680f1073e 0x76e39f84350b81 0x1ebc05881ad11c1 0x217c352869d0bf2) (w 0x1b7c35a80890b1a 0x15dc2d682af0e6e 0x18744d48ae28163 0xc1c0ed8a35046a)) (q (w 0xf3c1e4834d069e 0x80439b86df0236 0x48438e85ad055e 0x1bb43918a050e5e) (w 0x46e0fd86f503fe 0x16d42d9836108d9 0x17042e3858b0b1e 0x76e301872c835b))) (q (q (w 0x3b425f83df0e86 0x1f9221ac2af0e6e 0x11b6078839f0aee 0x2431e88231551) (w 0x27f401188c505da 0x14bc3a183cf0a8a 0x1cfc21a846d0e5a 0x1adc0ce81ad0a9e)) (q (w 0xe7c20386cf0d3e 0x46c4b2871d01e2 0x7ec37a82af0e6e 0x281437682010dbe) (w 0x2b3a08dc72303fe 0xabc36f8737010a 0x7ac1b58209086b 0x1d7c28f86ec88db))))) (q (q (q (q (w 0x1d7c236851f8baa 0x7ac36885d50f46 0x46c53b87230e02 0x23840d585cc8237) (w 0x61c43641ab8aee 0xc240af871c8b8f 0x3b42f6834d03aa 0x65a2fcc7d30eda)) (q (w 0x16a427c84f70616 0x1e8c2f68434832f 0x29dc38086d10eda 0x180e39b86028ccb) (w 0x1a7613382d90dc5 0x1c8c392847b0c91 0x28ac4d446498e5e 0x4441b581e303ce))) (q (q (w 0xdd445686491412 0x1a961b58b488c93 0x1c7407888991412 0x192639785ad0c92) (w 0x1b7c37a81f30161 0x1d0c1a387e28e87 0xe5a1a3c2af0e5a 0x279c14083990be2)) (q (w 0x18e430e45f1831a 0x1acc0ac88cc8c3b 0xd4c1e1884713d2 0x1f622f8c5f10c3a) (w 0x1bb41a385f11226 0x1c9423d85ad0236 0x63430e43478e46 0xd1c088836b03c6)))) (q (q (q (w 0x1924395872f115a 0x22a439641118236 0x1bd431c8adf15a6 0x1bb4558812106a6) (w 0x1cdc39785ad1412 0x46c324872b123e 0x44438e80f1055e 0x25400441118d4a)) (q (w 0xd1e5a181e51292 0x28640fcc1f90011 0x1c9423d879f0dea 0x2d0c1a389a9100a) (w 0x17c64678724868f 0x1cbc2d683470221 0x1db2088c11b0e46 0x282437680f714ea))) (q (q (w 0x44453b87230e02 0xd2c124889c868f 0x166c37a82ed166a 0x1b3c33986ab11b6) (w 0x1c9423d85ad0eda 0xf4c391872f0e02 0x18761b58a77055e 0x18e639787d90d85)) (q (w 0xd1c30e83990752 0x18760888a770236 0x76426b8011142d 0xd3407687330982) (w 0xbb417b84330a02 0x11ec2cd84f309de 0x1c9438e85ad02e2 0x17b4391872f0e02)))))))) (q (q (q (q (q (q (q (w 0x1db40ce86ab0cde 0x44453b86cf1112 0xbde1a3836b0c3a 0x7b439f8a6f0de9) (w 0x147c2e0835303e2 0x1c8c50486ed1562 0x25ba1a3c74b0d66 0x1bd412f84338752)) (q (w 0x199404281ef0572 0x1c0415786df0e6e 0x187653b86d10f46 0xd2c44e823508e1) (w 0x11c61748a230426 0xdb439688ed0011 0x173410984ff0aee 0xf4c1cc83a50d86))) (q (q (w 0x1b0430e8b1508e2 0xd1c3a5836b0fae 0xabc39787010b5a 0xbdc0888a770236) (w 0x11c60f68880868f 0x142c16984391631 0x29141d786cb07a6 0x2c5c56f84790426)) (q (w 0x1bd439f8555097a 0x7c41a9835f06c2 0x2ac409085c101ee 0x1a6c50486ed0a3e) (w 0x1b3c0ce874b0d66 0x48639785ad0e3a 0x11e658283af07a5 0xaec37a8215141e)))) (q (q (q (w 0x1cdc21a808503de 0x220f7c2af0dbe 0x15c444e84270ef6 0x15d412f872d05da) (w 0x17342fb86110c7a 0x10d6157839f02be 0x2dc00481150299 0x4560e081c7030a)) (q (w 0x10044a783490a95 0xcd4568814d0626 0x23842dc80330e5a 0x45427f850d0a1e) (w 0xbfc21a86f501ca 0xb4c17382e90426 0x16b438e82af07a6 0xeda08ac36b0e5e))) (q (q (w 0x22189c20d163e 0xd34213877b0216 0x97c1768571113a 0x1bd40af88ab0c7a) (w 0x15dc39683131302 0x4541cc85cd0aea 0x16b4090836b03de 0x1c8c39787010e3a)) (q (w 0x1b043cd87a30bda 0x2224368876d0baa 0x29dc08d82af0e96 0xd1c17b84e70222) (w 0x12fc1fe873e8217 0x44650486ed035a 0x1cb439289fb1639 0x764329815902e2))))) (q (q (q (q (w 0x2d1c1b68701010a 0x1acc0ce85ed0222 0x1b3c3b6869f0f46 0x3b407884070e96) (w 0x229c1a7871d0616 0x95412486df122a 0xf4c39182d305d2 0x446085811b06d2)) (q (w 0x155c2aa846b0f41 0x1e243c389d0822b 0x1a42090c57714f6 0x11a43b442f788d2) (w 0x1e7458d82868627 0x26a21a3c3cd0532 0x22241df87011392 0x1cb42bb8563105e))) (q (q (w 0xf4c3048a4d0a4a 0x1ecc1c9825f068e 0xabc1ba83090ed6 0x22a42c4872a868f) (w 0x101c34f80f10aee 0xd34513812a8693 0xc0455583670a5e 0xf3410982eb1662)) (q (w 0x1b7c1dc8b0a8257 0x1cb409582e7054a 0x46c15782d30692 0x42c38e84070d3e) (w 0x486090872c8257 0x1a9c39f85511626 0xdac4d58a09051a 0x1b0409583d306a6)))) (q (q (q (w 0x101c3a5869f0d26 0x46c1a3871d01e2 0x446088810b0b22 0x4ae504873f0d4d) (w 0xe9c1d286bb0425 0x3c43f242a58786 0x1cb42bb82a50e3a 0x149434342a58732)) (q (w 0x29dc10a872b0e7e 0xed448a8b1b10ce 0x2bdc3954347855e 0x97c33485250a5e) (w 0x83420387530bee 0xacc0ba85dc8693 0x12fc17c835f07d6 0x1d4407b872b0256))) (q (q (w 0x164419b8a090dda 0x22243cd86cf033a 0x8fc078876d0bda 0x1e3207bc70105aa) (w 0x1cdc59d80f7146e 0x83c10683b30692 0x1c8c1cc811b055e 0xd1c38e80f10baa)) (q (w 0x42c08883c3054a 0x1b7c1fb888281ef 0x6b41b0895108c6 0xa9c2c488990b1e) (w 0x2cc4395873f0256 0x1d2c35984070d3e 0x1bb4504871d01e2 0x6b6154866882eb)))))) (q (q (q (q (q (w 0x1ad2153c52f0f82 0x163c25a87250fb6 0x1cfc0ba82ed0616 0x97c153889d1662) (w 0x17541cc82af0bee 0x22243cd84070d3e 0x25320bac71d01e2 0xaa417c856f0562)) (q (w 0x1cac39f812b0536 0x164419b82af1662 0x3c4444879b0732 0xace16a82d70e3a) (w 0x2aac12f861b0e01 0xe6437682b3054e 0x1c7420387530e46 0x1c92153c2af0e6e))) (q (q (w 0xbb43ed82b3896a 0x1d7451b889d1662 0x1bd40ba8737054e 0x22243cd80f71302) (w 0xa941a3871d01e2 0x46c15783c3078e 0x287a07bc1110216 0x2d14395410b8462)) (q (w 0x21ac34041118e5e 0x2c34380411b8d4e 0x18fc39641758dbe 0x1d2c36082a78e5e) (w 0xcde4e08a7685f3 0x166a1a3c1ed0de9 0xbb423a86970fe6 0xd344d685ad0e7e)))) (q (q (q (w 0x49442086df0e5e 0x1cfc3ab43498402 0x27fa1b3c72f0b5a 0xdb618485311652) (w 0xed63ec8a390e49 0xede39785f10de9 0x2af21dcc0930bf1 0xf542f2867d0432)) (q (w 0x243c2e185b50ca2 0x136c34f87530d66 0xa34203874b09ba 0x84c376873f1656) (w 0x83c56642198e56 0x136c46c829287d7 0xd861b0835f09ba 0x1cdc36f8b090e01))) (q (q (w 0xfde0f5820703f6 0x1cba1fec0930c75 0x80439686f50162 0x1792058c1eb14ee) (w 0x19443c482a70742 0x136c284869b0d82 0xa3443d874b09ba 0x84c2bb85ad10d6)) (q (w 0x1cb437a872f0dda 0x1c741cf82f8851b 0xb6418942a78dea 0xc4e1b48ade85f3) (w 0x21040edc1db0e39 0x123427b44018402 0x13fc3ec8415086b 0x57c2bb845b0c82))))) (q (q (q (q (w 0x1c74380872d073e 0x57c1c0446b8dea 0x250447f44b5873e 0x27840c880a51262) (w 0x4943fe81e303ce 0x144db88dc814b 0x298c2d3450980aa 0x24e418584d10a82)) (q (w 0x142400484911182 0x4940f181e700aa 0x1b7c39b8a808a13 0x155c2d7450b8e5a) (w 0x170c132826106fa 0x3bc32982b903aa 0x1acc354835301e6 0x264c3e986270ebe))) (q (q (w 0x16b42ea874b1112 0x78c0bc800881df 0x143648f81251432 0x1cbc39b81f101dd) (w 0x3be386871d0dda 0xfc44fa854906a1 0x2446e88ff046a 0x28640f1817903ce)) (q (w 0x102a1a8c1251396 0xd44284440b923e 0x1af444f43519396 0xfaa0cbc48d032e) (w 0x1c2c38243eb86d2 0x1c9417687788a13 0x170c2d58a210b46 0x175436785ef0d6e)))) (q (q (q (w 0x1c7439687010e7e 0x97c1bf451f8a62 0x8543e345498732 0xdac267834f07be) (w 0x2b2c380459b8232 0x16be07b870c8b4f 0xd8437645c19252 0x1ebc34f820906c3)) (q (w 0x44444486d10cca 0x1cbc1b3873f0b5a 0x17961e781eb14ee 0x142a2e0c5c10e1a) (w 0xd3c11682fd0162 0xf3c092820103f6 0x1cb40d58a148163 0x1ebc3b685ed0b5a))) (q (q (w 0x2ce20d5c72f1112 0xbb446483911466 0x1aa42cb859908ea 0x3cc0ad42fd9112) (w 0x19fc04986af03aa 0x6ac2af82fd0a52 0x8242f686f50dda 0x1c04332876d040e)) (q (w 0x1cbc2d680b114ee 0x14dc1e783c903d6 0x2c638685af0b82 0x28941c987b31461) (w 0xf3c05883090eca 0xcdc1b340b18792 0x166c1b040f386a6 0x1ebc342869f02b7))))))) (q (q (q (q (q (q (w 0x222436786d109a6 0x272c53b83670222 0x1cbc39f85ad01e6 0x2c438681ab8e56) (w 0x5d433242fd8b5e 0x1bb40f686ae866f 0x2c5451a80ed0232 0x46638086f5066e)) (q (w 0x29bc37681f10cc9 0x4663808119166a 0x26341c888f10fa9 0xd141c9436184f2) (w 0x14d4146854515de 0x134c2a7892106c2 0xf0c2e285c30426 0xd4c1b2836b06d2))) (q (q (w 0x1b3c35486b70232 0x16b40528a771112 0xbf42d780b10e5e 0x29dc1da40a58e1a) (w 0xe641d481590e1a 0x184c1e980fb10b2 0x29344e5879d0eca 0x29418480b106da)) (q (w 0x231c00440b18b5e 0x184c42b82350a82 0x2ca44ff821314fe 0x16bc0588b1b0796) (w 0x1792052c0a50612 0x3dc07981ab0692 0x1f43c040b18e1a 0xedc10a88050576)))) (q (q (q (w 0x247c0fd8841069e 0x1c3438e80f1024a 0x11c43b984b481e7 0x11b410386ed0dea) (w 0xf3c07987010cca 0x17b420387a303d6 0x17542f7876d0ce6 0x1c7407888890f5e)) (q (w 0x1f0c1db40f38e1a 0x1c74286840b13c2 0xd4c309834c81f7 0x259c2b885c3084e) (w 0xbc4283857504be 0x1b0c2e6838305da 0xa9c1cf815f096a 0x19cc2d686f5076e))) (q (q (w 0x1ebc2ea85ef0eda 0x1cbc36786b71112 0x287a08cc71d01e2 0xae410a837d11ca) (w 0x3b404982bb03b2 0xd3a0d5c72f01e2 0xf4c16981ab07fa 0x7bc58b8213075e)) (q (w 0x17b420387a30b5a 0x1cbc44486a90eda 0x6ae189871d01e2 0x1c3436f808501dd) (w 0x3a2077c71d01e2 0x3b408f81d902b2 0xf7c51e80c283df 0x1f40f784cf04ae))))) (q (q (q (q (w 0x248407780710076 0xf0c3a7821309a6 0xd4c1b283cd06d6 0x3ec38081190356) (w 0x2c429b831301e6 0x17b433985ef0f5e 0x1db42ea88890cb6 0x3dc39785ad080e)) (q (w 0x294386871d01e2 0xbb424682b28163 0xf3c092834d167e 0x3bc1dc870081df) (w 0x7ac1e783f70dea 0x17542f780b101ee 0x294386871d01e2 0x8e40da800881df))) (q (q (w 0xd4c1b480551656 0x4944e581e703c6 0x12d447d871081e7 0x17542f786f5066e) (w 0x1c34380871d01e2 0x85454186ec81f7 0x199404282bb03e2 0x46638086df0e6e)) (q (w 0xa9457d82e907a5 0x1c944fd85e68357 0xd2a0dac15902e2 0x1f417680bb049a) (w 0x1a40da81d90702 0x3b4093811f0012 0x6d431e41ef81e2 0xd3411582ed0616)))) (q (q (q (w 0xf4c1cc81ef069e 0x2c5c0d58b3105d2 0x101c3d180fb0232 0x17542f7876d0bda) (w 0x1c34380871d01e2 0x4661ef88a481f7 0xda428f855f0431 0x3ec1a9836506d6)) (q (w 0x3dc39580ef01e6 0x294386871d01e2 0x1002077c0b10b22 0x2582079c3cf167a) (w 0x17f418d87af0aea 0x49c08f86f30012 0x190c25a40fb81da 0x3ee07d834d05da))) (q (q (w 0x14bc0cb87250fb2 0x7ac38e846b0dea 0x3bc0798701079e 0x29438680f70162) (w 0xc6c34f84f48357 0x1dbc00485ff042a 0x3b4093811f03ae 0x1c942f6851c836b)) (q (w 0x8b415d87830c4a 0x14bc0da834f042a 0x1b7c39b808503b6 0x3cc38081ab040e) (w 0x3c407b81eb079e 0x2c4052870d0e3a 0x7b407d40f381de 0x65c37687250fb2)))))) (q (q (q (q (q (w 0x11ac37a852f146e 0x3cc1a887010e3a 0x1c3407b80ef0162 0x1cdc0ed40fb814a) (w 0x6ae0788a12832f 0x19f421b85f300cd 0x14ac1ce82d5052e 0x1a7c53d85650242)) (q (w 0x17f42ff882f0f5e 0x19e39682670aee 0x2ba2090c0f11419 0x16428787a707fe) (w 0x12342f384f9082a 0x5640e681710e4a 0x1a403381ab0242 0x2401f81970156))) (q (q (w 0x1c340768127023e 0x68c29b85910e3a 0x180a033c72d0aee 0x8b41808213162e) (w 0x1cb4033834f069a 0x6d2033c71d0e1a 0x1b7c39b81f1010a 0xf5c43c89528243)) (q (w 0x48458b85870fba 0x24411831b0556 0x1bb42978127023e 0x84c58b8b2c8243) (w 0xd3c1a6822d0602 0x19c2978a370242 0x1c0438e80f101f6 0x3bc05880f306a2)))) (q (q (q (w 0x19e052870d01ee 0x2401d805501d1 0xdac1b28127023e 0x11142c140fb86d2) (w 0xec061828b055a 0x27d42a5403b84ae 0xec490823507e2 0x11ac0cb807101f6)) (q (w 0xda44d58b130786 0xd4403383cd06d6 0x3dc05880ef01e6 0x273a01dc0a50e1a) (w 0xf441e78a9f0f6a 0xd2c15f839080cf 0xf0c4098a7c814b 0x2c61b283cd06d2))) (q (q (w 0xb7c17087e10149 0x19c18380d4814b 0x19e05283d3153e 0x1e3c1a589a5069d) (w 0xf1c4c58a9f044a 0x19e01d80b100ce 0x27b2052c30b1465 0x2c652582cd1016)) (q (w 0x2206ac0971529 0x9d410982ff0ece 0x15dc396831b0ade 0x282426a82930aea) (w 0x1cbc08883670b5a 0x1a6c39f83eb0a66 0x1c74078874b0d82 0x8544ee40ef8e46))))) (q (w 0x1ea4169878f01e7 0x226207bc72b0012 0x29a43ae85ab1412 0xb94079809a81f7) (w 0x26e391872b01ee 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,218254266155014),(23,65289410570967669760229511),(26,954875282531164297),(29,12282347614),(30,95),(34,123624987904019421229932562),(50,128108541436054),(51,12550856798),(60,544755279439118145865691332752),(77,61151749478261339843437281077290385512),(81,6494042135150621491334),(82,1094492919300546707),(83,95668115996815),(84,10551947470165694996494),(88,73450324183863695800156299),(89,203417369460786),(102,534854176828936409132123234440),(106,1058442681200550027),(116,465519862336850895076083253388),(119,599232500144796128474452844638),(120,516155),(125,601703543413270254939762573374),(132,842260551761551502),(133,1040455771018879144),(135,87421443252359),(136,1089997559969808446),(138,3874194602381415907345),(140,196825936879714),(141,8929260011272670789688),(149,8486466127795843481656),(154,103366643605651),(173,517290349469270063785267109564967088234553),(174,1058466323049701515),(185,1824007880823758854),(186,86871888756769),(187,87421711753363),(203,1053944579064201263),(204,981871590655615111),(205,981886983952629915),(206,3449175),(214,1067482319471222954),(226,71334740757916602867024011),(240,986404327542382734),(248,79167052046361),(251,711652309847171095),(252,716158662213771398),(261,222104838832168),(291,11142112670088899641361),(309,17531121683048928624328710),(329,940945655312424625848357388345),(330,1058470171944501402),(335,130304208887976),(336,842269349196808334),(341,1941645),(352,6899879516919020281999),(379,1504258906229186574),(380,481917598875918350),(385,846779546430816403),(399,127243722429311588778786836),(403,1094498968963571893),(404,102816753819818),(419,85764121813017),(433,2103172047373022330904),(435,1089997559969595448),(441,101717040799896),(447,1414163272303001642),(448,1414163272303001626),(450,1035946125889290383),(478,11437373169657520209951),(480,1058470169796755610),(490,222656742391880),(508,1712272),(513,1040455769877831815),(515,28454928443),(523,3357699280217485934598),(526,12765628834200420605963),(533,8670987648018593210506),(534,1053962723422060682),(537,120409073991837),(538,1094495670428688586),(544,111611974123661),(547,435806883542358030672054009992),(553,118207567044679),(555,127008760782983),(556,8523382168583801094294),(557,3948017595378309505050),(569,1053944579802652841),(571,27506272503542194532073478),(572,6789217066325919375504),(580,118211795427475),(587,73148646149317537614151818),(594,133605831123122),(598,977380085656101010),(602,1414162721943052317),(613,7933045819780329840787),(625,14564376781),(644,747786512751789650465547075598),(647,121510733349021),(649,14832844956),(650,1094495120471548054),(652,12618090910408166268950),(653,1558304301117038618),(656,10551929453568162258958),(657,279240771163602961),(670,25390246441296929262764057),(671,1040450275608436886),(673,8523413684433464967302),(675,8560329705973257412745),(676,1414234198319259698),(681,1612345298024587305),(691,599229175598864247485581377675),(701,1711431637256339501),(704,1058458625931436205),(708,202317388111920),(713,13355969693751217643594),(715,4280162592940142247998),(723,10552249228934726934560),(739,120409074057373),(740,963870386017198219),(741,7969898747490334834833),(745,842259452384067718),(746,28991799358),(747,213856219643910),(748,481935743032721456),(749,216055242899462),(750,213308745809960),(751,34456525915544702910005266),(752,222652312666118),(753,224851335921670),(755,1094495120404332698),(756,202317320814640),(757,31435871654542306642878486),(758,3514655),(759,3547451),(768,1094475876803190950),(772,1094498966815842487),(773,32038452888361113923944458),(774,220455571390504),(775,3187043),(776,11585037195888474431514),(783,1089992620221554834),(784,126456051392551),(785,20334755902),(787,3547439),(788,168778524885032),(789,788217906391629963),(790,222657078026316),(791,3837314614587719729177),(792,1099011909875818634),(793,2548015),(794,1414162722278776874),(795,3547447),(796,8929206002162405457980),(798,423371354281492506),(800,32644945066126123295170586),(802,87421510336535),(803,27506272499037495259283487),(805,3099395317538511470598),(806,127008761110703),(807,1058466873409683661),(808,224306009833544),(809,11142315338119512449038),(811,3948013093977772400654),(813,3481935),(814,3514703),(817,1094495670428459155),(819,23287545918),(820,129207784276138),(821,3514711),(822,3383643),(823,3416411),(825,3514715),(826,968361891486441614),(827,481935743771099198),(828,1053937981860438171),(829,129207784546474),(833,86871082655759),(834,3449191),(836,1040455773099180166),(838,3984978655112392425489),(839,792729752423358603),(840,1504258906229702670),(841,3481963),(842,2974031),(844,8633918497494601515146),(846,8633724777281293246507),(847,3481969),(848,96218677321870),(849,102816552321087),(851,468426044199125048),(853,3449203),(854,100067236364351),(855,25840670990358),(856,1053958323832209555),(858,1179729),(859,3449209),(860,481936842544365616),(862,133605831188693),(863,3984920108318981578781),(865,517965640368635964),(866,3210111812980367835146),(868,468426042454171665),(869,522476936711864382),(870,55616491349509745386070151),(871,28186492990),(872,28454928446),(873,4243215057748501389374),(874,481942341042176062),(882,3800452647788931833870),(884,963870386016215063),(891,1062978716488294539),(894,7896026205551489368087),(899,12618554848791562485782),(900,3468402267056396288026),(922,1094495120471548102),(923,11678122033),(924,14832836817),(925,91276186993368266130579473),(926,121508719665298),(927,1884265),(928,102260688543771),(930,119311441690777),(931,13356541721272637874250),(932,8486484160886587252763),(933,27716730942),(934,127008761249990),(935,522469239727571000),(937,3481959),(938,34760565381074805980643366),(940,96216797241383),(941,71334740879533037279838348),(943,3547423),(944,1058448728514674830),(945,91277699689437103546294314),(949,1094478076094898346),(950,28723363902),(952,87971601735822),(954,968386083359498375),(955,8929066404873044705419),(958,1044962120431952007),(959,1094477525801844870),(960,968374535870169230),(962,16443408569),(963,208914457518133),(965,118211527385238),(967,96768768655499),(968,837771247731761298),(969,986399381686542483),(970,255044061059643067450268180494),(971,3449143),(972,102266796490815),(973,3416379),(977,3481903),(978,12617969311018801094687),(980,202319804039216),(981,423370803921633306),(982,747786514375139103323181146126),(983,3416445),(984,842261101920067731),(985,103366643826827),(986,842269349062525062),(987,842267148361449518),(988,102815008776326),(989,842269348257251467),(990,1062978718233223343),(991,1040455770549117063),(992,1094504467595583658),(993,986406526632845459),(994,1094503917571162290),(995,196819494158374),(996,128650578813027),(997,116560246309013),(998,66196252509633430609363084),(999,119857236664347),(1000,842269899086880907),(1001,3468267126628559273998),(1004,14631010397),(1006,15906513068),(1007,62871706577752443885592712),(1011,164378196393990),(1012,12081045679),(1013,6494024117452704669832),(1014,986391134678106271),(1015,788217906391621767),(1016,8486484158686758821927),(1018,986376289995923603),(1019,17833685210871661313736710),(1020,1918659564040838266886),(1021,711653962940539014),(1022,968376734960574611),(1023,91277847263391892178780174),(1024,977373487780929670),(1025,203417369329714),(1027,8633913992245169733770),(1028,1040449725651321031),(1029,792729753094414482),(1030,990912328639144095),(1031,846779546095444138),(1032,842260551895761030),(1033,842272098110234792),(1034,13208332681418425950255),(1035,6936818041062713081990),(1036,842274297200484497),(1037,129207784136843),(1038,846779545692659851),(1039,10805829656),(1040,88521356812343),(1041,129207784038539),(1042,6862972516324592582815),(1043,986406529451647123),(1044,1053962720066658451),(1045,990912328639144083),(1046,11585073225236054728730),(1047,3416427),(1048,133605830893746),(1049,7416487435123968778406),(1050,11437733460926311882774),(1051,208914390679612),(1052,118211594215559),(1053,121510599164104),(1054,118211594494102),(1055,120410617782426),(1057,842260551560183942),(1058,121510196502728),(1060,96217938935951),(1061,1058442130840731787),(1062,1914089222441615402),(1063,65893947393870761792094364),(1064,16443408573),(1065,6383294111765882896523),(1066,720663361889640587),(1067,1094477526070509718),(1069,102815948423322),(1070,14564253847),(1072,1094498968963555482),(1073,6973675491067398676618),(1074,1053963273782313164),(1076,1058470170803527819),(1077,517965640100200504),(1078,102816283861146),(1079,186368428949510),(1080,3357685765020355543046),(1081,986391685037965471),(1082,71032767710572707816292511),(1083,199018786078794),(1085,522476386956050494),(1086,8523206506205483950226),(1087,222109000056931),(1088,86441664356061815668711446),(1090,1099011914909311159),(1091,28413114347620815381717014),(1092,27918057534),(1093,226507180834876),(1094,1035946675981140168),(1095,3468267139824309649430),(1096,3468379733113528795161),(1097,118761685926023),(1098,1032515441575013017177448480794),(1099,15975159621249294188566),(1100,522474187932762174),(1101,9039940540592490430638),(1103,133605831114962),(1104,1094503917571178706),(1105,986403230916870298),(1106,196819494387782),(1109,423371354281426970),(1111,12765561280205473407007),(1112,3468267126628559306774),(1113,986403780672577675),(1114,11585037196439035723823),(1115,8966180598543021744346),(1116,792729753027223687),(1117,1612380482799722594),(1118,1396146124410445865),(1119,16443482301),(1121,981886983818403975),(1125,968361341193633926),(1127,940939013525358918276846411805),(1128,129207784677578),(1129,1094503917571063974),(1130,720663361621205127),(1131,87971601694743),(1133,1558295504352436253),(1134,118211594018951),(1135,972895731106177177),(1136,208914927673436),(1137,8929206035155875692742),(1139,12766097243746845032539),(1140,1094504467595583690),(1141,1504253958830006342),(1142,1058466873409495179),(1143,1058466873409249419),(1145,103915392925853),(1146,1040449725516685447),(1147,1094503917638443174),(1148,8966104026352293486731),(1150,127008761258150),(1151,1040450275608019079),(1152,73146911988722182323912850),(1153,8929066404872709161106),(1154,846779546028187787),(1155,1058449279075721355),(1156,788217906391654539),(1157,225331384385906642155947089938),(1158,129205167038618),(1159,24696913997),(1160,8929264583050610270409),(1163,1040450275608092807),(1164,972895730300870791),(1165,8560329705972183711912),(1166,842274846889312426),(1169,8929070911221921120426),(1170,1094478076094898330),(1171,53199119357155448965939336),(1173,837748699420827695),(1174,986399382491603098),(1175,208914927550524),(1177,121510599155912),(1178,127006881923177),(1179,28413151371721600345268255),(1180,1094493471136735379),(1181,1094493471136465043),(1182,851282596369686674),(1183,1094477525197996179),(1184,1089990971155439762),(1185,127008761389254),(1186,968374537145409671),(1187,8965964399367460831366),(1189,108203104088588605979025455),(1190,1612413468148555814),(1192,64328745680936),(1193,1094503917571080390),(1194,116009685147786),(1195,648596970684858415),(1196,1058448728716075162),(1197,1067450430144184464),(1198,1094503917571096746),(1199,96218408689806),(1201,96768767647759),(1204,1058448728715903115),(1205,1842004685268148230),(1206,102816485294234),(1208,133605831155925),(1209,96768768532615),(1210,1058449279075868826),(1211,1094503917571219669),(1212,124807925784691),(1213,120960977551507),(1214,1094478076094881962),(1215,1094478076094660755),(1216,12684951709),(1217,8117414157133615882380),(1218,70427603630808318149271692),(1219,972895727079514247),(1220,1040428282691272873),(1221,12685107368),(1222,103366643761299),(1223,12416549017),(1224,1896072624640639014),(1226,972895730300936330),(1227,206715971493944),(1228,995415378779332754),(1229,968370137823658119),(1230,1094495120403939478),(1231,73148055835457595490033799),(1232,968361341193699466),(1233,96218408820878),(1234,98416425255046),(1235,8966135548799832473746),(1236,87421577379898),(1239,8486488680432355401862),(1240,1094498968963571890),(1241,73450582456316567458594962),(1242,224308023345251),(1244,1040432681274704047),(1245,6826015962937036996744),(1246,968361891486351495),(1247,1878064824006098994),(1249,1058449279075877039),(1250,3468267135425726201894),(1251,11437499272096421175334),(1254,128104850071694),(1255,102816082641057),(1256,4206317070397085155368),(1257,968361891486474387),(1258,8966153565944704819334),(1259,1917037),(1261,8080642281020750913695),(1263,6936818038314403881103),(1265,986391685037899935),(1266,12215238719),(1268,846779545021571226),(1269,73146911988722732079726738),(1271,10603716663),(1272,12215107647),(1273,15638143144),(1274,15638143161),(1275,13355929156955920621615),(1276,1094503917571219657),(1277,1058466322579603590),(1279,133605830852786),(1280,115459191160925),(1281,15638077608),(1283,13208337187767973240879),(1284,14362542169),(1285,896308694488260742),(1288,65288783476248604570755208),(1289,86441664369580860955156502),(1293,102816552460351),(1294,792729752087707787),(1295,127008760987814),(1296,1099011914909573335),(1298,1094477526137757831),(1300,13651108587333000773682),(1302,129207784317098),(1303,711647909250457630),(1308,601692659760069931654302892058),(1309,73448810996860160622166042),(1311,127005338452137),(1312,8080516174183870578843),(1313,1058472918575866025),(1314,113643307179340436815118376),(1315,11437499272096421175318),(1316,409868252719071246),(1317,1094495120404078731),(1319,981870484633411611),(1320,8486484121854260568154),(1321,14630608971),(1322,100067236380735),(1323,69519950035413761118060678),(1324,96768768655403),(1325,118761685925911),(1326,711654509138894875),(1327,11437373169657520111647),(1328,7969961829223145488518),(1330,10603585551),(1331,87971601793159),(1333,102816485187731),(1334,1819518574713471015),(1336,16443654361),(1337,539805937133561809179447034001),(1339,10603716655),(1340,1288118014382137361),(1341,1630361895557357615),(1344,481936841336291345),(1346,6288294709540321106910483858055195),(1347,3383358),(1348,129207784399023),(1349,1058470171944239243),(1350,8782674590958385179438610970263566),(1351,1040455770481934478),(1352,224853953536044),(1353,14021182880059786469424),(1355,1058470169058599051),(1356,101166882226237),(1357,24898158654),(1358,1914089222441812010),(1359,828762948562706567),(1360,1099011915513651410),(1361,12550660253),(1362,1751932692720738310),(1363,481939042507120682),(1366,96768768655375),(1367,1751930493697449994),(1369,118208171548814),(1370,206724628537400),(1372,17833574498879822037737478),(1373,28411933724469953783218207),(1375,2176963526717933445159),(1376,3911169165217732329512),(1377,1823983689688825871),(1378,8966176092743229816966),(1379,129206173704365),(1381,10551947470166701637663),(1386,1049431081818857606),(1387,127558851551271),(1388,134702188167317),(1389,8043492070650799079567),(1390,806196014372839450),(1392,225330477396380492665574211590),(1394,53198971783200660266270860),(1395,981886983952621703),(1398,3468267134875634810894),(1399,102814874558598),(1400,4243174508307478405146),(1401,55616823422429918951276689),(1402,66800826302568819349110920),(1404,1094478076094881946),(1406,63173938086708093874684044),(1407,8523413675636835025030),(1410,99517682008208),(1411,837756396002205711),(1415,1094503917571096749),(1416,91281942809888468580556838),(1418,842274296999182481),(1419,101166680875153),(1422,8966176086145354850458),(1424,133605831155922),(1425,66800715464475091397607563),(1426,8523418197380820164758),(1427,968390482211307670),(1429,463922444571754552),(1431,91279729200584229332049962),(1433,102815948316811),(1435,842274297200484505),(1440,986376289995858059),(1445,1094495120403849351)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2570941,get4 s2570941 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2570941 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2a7c11786010fd1 0xec07780fb0136 0x1a143a5869b0e7e 0x1c7439580f10d9e) (w 0x134c0ad409b80ce 0x1cbc08883670b5a 0x1d2c360869b0e7e 0x1cac07886cf0d0a)) (q (w 0x1b52077c0670e3a 0x149454b872d0d6a 0xb4c3c782150a76 0x294c2b240f38f52) (w 0x1cb4166857704be 0xb9406a80970162 0x1d2c34d800901e6 0x1b3c3428889105e))) (q (q (w 0x2a7c18087e881e7 0x3bc05280f3128a 0x1cac39f80f10136 0x26e033803b0e3a) (w 0x3c42d68a9b0b31 0x1fa4180871d0e5e 0x19344dc82ed0a4a 0xec04d82310696)) (q (w 0x12ac593409b80ce 0x24e4185811f0b4a 0x261c16740a58922 0x294079822f12e6) (w 0x2cac1b3812b09a6 0xd4c01d872b0e7e 0x3c404d836b079a 0x1cb2052c0670e3a)))) (q (q (q (w 0x149412f8275154e 0x294118810b0592 0xf341b4871d0426 0xec033809b06ca) (w 0x26e0fe87b080cf 0x29607182030299 0x6f2077c27f1515 0x20040a640f38406)) (q (w 0x134c52d40f782a2 0x42e51682cc81f7 0x11ec51441119046 0x44613f8110823f) (w 0x48606d80dd0b51 0x1c12095c4a91119 0x26bc391415b8a36 0x6d635e85108357))) (q (q (w 0x267a0edc6091449 0x6542b341ed800a 0x131c27e41ef800e 0x89621184f68433) (w 0x20aa115c4a7029d 0x894432422f891e 0x8c623a8802844b 0x1bf211cc39f1059)) (q (w 0x211446841f783ee 0xbe212bc6bd113e 0x48c46a428b8112 0xa5e4048734851b) (w 0x3aa152c82303c9 0xa9e0a781550656 0x133a159c43d0851 0x1c12178c01d0032))))) (q (q (q (q (w 0x13ba17cc6ff0cee 0xfd217ec03d02e2 0x4943c084cf05e2 0x1bb40f88700824b) (w 0x146c01e866683e3 0x146c1bd883685ff 0x1a4c33986c10aca 0x3c4203876d0e96)) (q (w 0xc1e20c803d0aee 0xf40788add1471 0xf5c1ec85108617 0xc6e0b8830a8627) (w 0xcde01e821f15d9 0x22dc29784490369 0xe7c0b3830a836b 0x13fc183872c82cf))) (q (q (w 0x8843e343078e4a 0xf8c0b987150617 0x49439589510416 0x1c042bf85b502b2) (w 0x86c1a0412582e2 0x1cac38a817386b6 0x18dc2e885cf024a 0x1a1444487af0baa)) (q (w 0xf407680f10d9e 0x21244128570824b 0x4941cc80e90422 0x7ec0f281e30226) (w 0x13bc0ac806706ea 0x223423a84ed082a 0xf407888890cde 0x1444224844b0e02)))) (q (q (q (w 0x11d424884a305fa 0xc4c28984ff111a 0xc1c0da88890cde 0x3a6392803d01e2) (w 0x146a092c31b0e01 0x78c44481590cde 0x7ec01e84e50226 0x1c02183c72d01e2)) (q (w 0x3c427f8307126e 0xf439684190952 0x3a418985130e4a 0xe1447381e2860f) (w 0xc6e01e8ab30226 0x221c0ec808703e9 0x18342ee8607155e 0x11d444f85250aa6))) (q (q (w 0xbf41cd839d0836 0x1c040928171115e 0x19bc2f686850636 0x1c54444876d0d9e) (w 0x4c407887250e56 0x1394102803d00ce 0xc4c18381b50346 0x3a425484ff0a26)) (q (w 0x4962d3872481d3 0x1cb217ec3ef0ee9 0x4340a743078cee 0x1e44508431b81c6) (w 0xc2444d4345861e 0x16ac3a34309910a 0x222443d8677105e 0x56438443498832)))))) (q (q (q (q (q (w 0xd2601e83488697 0x251a1a6c3051025 0xf4311434f920a 0xd8607a86ae86a3) (w 0xd361ca834d0725 0x49e11a812710ad 0x1dac492805b0ba5 0xd261a4872c846b)) (q (w 0x15321b2c3f10ef9 0xd3a1b3c3f10466 0x23721a7c9050ba6 0xf4c0d783930b3e) (w 0x157417089cd04b2 0xfc411983670a96 0xd9e38e83a9069e 0x2a8c35684ff0691))) (q (q (w 0xd9c38e83a9046a 0x8d628980e90626 0x1344254811709c9 0x13fc1a543499126) (w 0xc4c1f8834908ea 0x167c3a6434b807a 0x1ab41d4834b0726 0xd24074871d024e)) (q (w 0x1c74551831307e2 0x3a4289831306ce 0x266a093c725046a 0xdc459b423582f6) (w 0x76c4f883068697 0x76e1d48531069e 0x24c39883370e31 0x5641ca825f0cee)))) (q (q (q (w 0x1c34444866f09de 0x76c18489f105f2 0x13fc38e83a91546 0x227c23a851301d2) (w 0xf409385310d7a 0x3a438e41278e4a 0x4ae251812a81d3 0x76e224843d0f79)) (q (w 0x6d40ed812b0a21 0x76e07481270626 0x1e1400b84c50299 0x22342d2834909ca) (w 0x6cc57784ef08ea 0x13fc1c98159035e 0x6be01e812b0752 0xd2c05e82d3165d))) (q (q (w 0xd242728017040a 0x167c109888d11ba 0x95c2c0857104be 0x1124221812b1546) (w 0x1dfc182843d0896 0x1e8c0d783a9120e 0x1c3444486d10cde 0x144401e8aa30d5a)) (q (w 0x49c0da83130256 0xec0ed851301d2 0xee392803d03b6 0x74a074c03d0e11) (w 0xf40eb4127807a 0x6be01e84ba8257 0x7620dac03d03a9 0xf427841d3807a))))) (q (q (q (q (w 0x75e01e84ee83ab 0x12fa0ecc03d09d9 0xf426041db807a 0xbe601e84bc84af) (w 0x1172183c03d09e5 0xf422f4309807a 0xd3e01e84608693 0x21aa1b3c03d0fa5)) (q (w 0xf44404369807a 0xdb601e888e86d7 0x1d3a1c1c03d1121 0xf42ea4385807a) (w 0xede01e86ce876b 0x1db21dcc03d1111 0xf436843cb807a 0x11601e804487c7))) (q (q (w 0x22c21f5c03d0f55 0xf446743ef807a 0xfde01e86be87eb 0x1b521fec03d11d5) (w 0xf43aa43ff807a 0x102e01e85968803 0x1b2a214c03d1131 0xf43614437807a)) (q (w 0x112e01e863c888b 0x101a22ec03d1501 0xf45534407807a 0x118601e86b888bf) (w 0x2aea235c03d1129 0xf44e2446d807a 0x12a601e86e488e3 0x22aa25dc03d0f29)))) (q (q (q (w 0xf454644bd807a 0x130601e8af0897f 0x2caa08dc03d0235 0xf443d44c5807a) (w 0x13b601e86c889cb 0x1a9a277c03d0c71 0xf403344f1807a 0x13ce01e888680cf)) (q (w 0x76a01ec03d1425 0x7dc37c44f58cd6 0x6c11d41f78dd2 0x141e043812a89ef) (w 0xd220f6c01903d9 0x13fc41b450b8126 0x144604981d28a1b 0x144e0df873902ad))) (q (q (w 0x74c28ec5ed0795 0x53c39c80c28a3f 0x159e0c689688aa7 0x28722c1c7af0771) (w 0x51c0614597800e 0x9f4350459b837e 0x16be107855c8b4f 0x78a2e0c26707d5)) (q (w 0xb6439d45c583fe 0x10b22e7c1c914ee 0x14322e9c19301b2 0x1a84109450d8732) (w 0x158a2eac27b0542 0x3a22f2c2f70d2a 0x1d7c0da45f188f6 0xca449145f38cbe))))))) (q (q (q (q (q (q (w 0xa1c02f81ee8bef 0x1c02f89ea83df 0x17ce2f983088bf3 0x1c3a0f7c1ef0509) (w 0x17f63d6871f0952 0xf8a2ffc47b04ad 0xf9429c46018d3e 0x59e282816687cb)) (q (w 0xee2235c50508d5 0x10745704539937e 0x19bc2818501060e 0xee433b83e907c2) (w 0xf8623d84190c8e 0xc1c0e9845504ad 0x10762c1883687d3 0xe5222ac84d07c5))) (q (q (w 0xb7c40745838752 0x6d2301c271074e 0x2a1c44546078126 0xb22306c5770c13) (w 0x8f227bc2cd09ee 0x19741e546138036 0x115230ec3090c37 0x19e41c844558832)) (q (w 0x1a7449546238726 0x1942312c2bb057a 0x8ea232c46708ca 0xf2a31cc2d10d42) (w 0x26f227ac3e709ea 0x16b421b463b8142 0xe841d185dc8c7b 0xe8e27c87248743)))) (q (q (q (w 0x159e2b382811201 0xfaa31fc8970769 0x126c24143eb85ea 0x1ea321c1db04ae) (w 0x191e06080c3009a 0x1c0c986b10859 0x19364c485328c93 0x2b6a2acc5590825)) (q (w 0x103c41d465181b6 0x6f2207c14d02a2 0xa0440e417f82fe 0x4d609a81e88cbf) (w 0x30a332c093069d 0x26441db46678412 0x1a063e4872a8cf3 0x15c22ffc3e70bfd))) (q (q (w 0x14740544687884a 0x1a5623483488153 0x147e0e489ef0a3d 0xeda0edc0fd03b5) (w 0xe2c5204697833a 0x192615786488717 0x14c2256c4ad02a9 0x1a764d8848d164a)) (q (w 0x1a86174837107a5 0x1a82318c0070c61 0xefc01e46a18412 0xefe1dd8762807b) (w 0x174a17ec3d705f9 0x3c427945d3800e 0x17e602e85f889e7 0x159a2eac18d0ba9))))) (q (q (q (q (w 0x9f41664567800e 0xcde1dd83368d4b 0x1752058c0070161 0x9f41e045d5813e) (w 0x1aa645f85a48d4f 0x92356c17d14cd 0xfc44a146b1814e 0xe742bd46b9922e)) (q (w 0x1b7c39b82468af7 0x1c940b386f4848f 0x186c17b46bb8e3a 0x1cbc34086788d7f) (w 0xd1c37646798e56 0x1b0e03389f0868f 0x1b2637580f50e25 0x1bb41ae80f506d9))) (q (q (w 0x1b3e38a86cb8e02 0x6840cd804f038d 0x1b461ae83848337 0x16a213ac27509ed) (w 0x1d6a36ac491061a 0x1540d046e58826 0x10be02c842e8dd3 0x1c9439689d708a9)) (q (w 0xf2c2f686068de7 0x12ae25585ba8c0f 0xc2237cc0670f31 0x43405246fd8d6a) (w 0xc6e3a2831a814b 0x702283c5070dbd 0xf9c0d7419b8336 0x13ec30f84fc835f)))) (q (q (q (w 0x15b414f857289fb 0x13741af853c853f 0x41c381435f89b6 0x109c47c44db8e2e) (w 0x14f611982d089bb 0x13c20bfc0e302fd 0x41c2f5461f89a6 0xb6425d45eb87ce)) (q (w 0x106418444bb8112 0x554195814e8e13 0xe5432883908e17 0x58452e86f08ca3) (w 0x191a378ca4f0e36 0xea01ac2e9006a 0x144ea46478bce 0x914120853a8e1f))) (q (q (w 0x1c462978120848b 0x1c6624384df0999 0xfb44fc899511f9 0x25c4530471b8a5e) (w 0xd3a399c487094a 0x1864137473b8cba 0x186634b825684df 0x2be23a1c77f12b1)) (q (w 0xe944be4747874a 0x112c55f84bc8e97 0x1d4612d8ad48e9f 0x1d564bb89f907b9) (w 0x53a300c6010b1d 0x1a0443b44a18942 0xaac2b647578e5a 0x19ac17c42ab8882)))))) (q (q (q (q (q (w 0xab422481c28adb 0x129c25042ad80ee 0x129e32e850a8943 0x227a285c6311275) (w 0x18c6090849310c2 0x100a3adcb211125 0x8cc5474403803e 0x96450f475d88ae)) (q (w 0x96c2ae45458a8a 0x186c1a444118822 0x13fc4bd87d88c37 0x6b60d6856e8ec7) (w 0x194c1df8ac310fd 0xcdc295456f84ce 0x1774105860f1586 0x29ec2b782d505ae))) (q (q (w 0x24f4354420b84ce 0x171608985c48adf 0x26cc0c5811d08b1 0x14a42054459891a) (w 0x1784438867d0b62 0x1a22205c41b0832 0xb44010827b1196 0x19c4f240218a9a)) (q (w 0x7a40fd88c28b63 0x14ca307c12303ce 0x1a943f4810b0e96 0x19344c5410b84fa) (w 0x244ba893f0582 0x27c05081dd0856 0x263400442c184fa 0x42c1e282330cbe)))) (q (q (q (w 0x9f416086a50ec2 0x1c7403386c30d46 0xb062d880f109ce 0x752326c0f10e39) (w 0x19b413581d90192 0xa4434d808300fe 0x17642f486570d1a 0x1cb44eb86df0832)) (q (w 0xb042d882af01e2 0x1ad427381fb0fb2 0x19c32686a30402 0x286c326407f8d86) (w 0x258c2b2408380ce 0x16c432d86930e12 0x106404182010d6a 0x193435186c30aee))) (q (q (w 0xa409b408380ce 0x6a41d085d701f2 0x7642e880c902ca 0x17ec33886c70a36) (w 0x1c5403f82dd0106 0x10642bb86df0dea 0x8040f582c10e5a 0x193435181fb0fb2)) (q (w 0xa627386c300ce 0xa403fc8210e29 0x1b0c033864d0d46 0x193440f86a28053) (w 0xa601486c300ce 0x20e38a862f0dd9 0x2a9207cc2ff0e59 0x3c409581270102))))) (q (q (q (q (w 0x4de101859a824f 0x7e00f80190ec1 0xd020b2c55713a1 0x13640ed41a986ba) (w 0x11f408083e883b7 0x80e33086428203 0xe52135c17103a5 0x105412f84fb0a1a)) (q (w 0xb062bb88770ac6 0x69e0d381a5125d 0x183216ec39f0889 0x98c2b142ff8b5a) (w 0xe7c22543a18af2 0x1304275853887d3 0x13662d682f5088a 0x11b2275c8d30e5d))) (q (q (w 0xbcc105446d84ce 0x189c34982f505de 0x82e1da83e308da 0x12ea286c9b10e5d) (w 0x1c5436f872b0d6a 0x1cac2a880828977 0x16a439740838c42 0x166e3fb837e8af3)) (q (w 0x9aa2d4c4750ad9 0x21c17b45d18126 0x10b406f87ec8baf 0x17ee49f872e8bb3) (w 0x25fa317c70f0e5d 0x4842d184a510a2 0x15f421b44a5861a 0x106c18344378a06)))) (q (q (q (w 0x5ac080465782de 0x22842db8aa08203 0xbd415a863e82d7 0x1cba15ac3bb07d6) (w 0x123439745b78f82 0xc06180872e891b 0x1cba182c3050e5d 0x168439745a38b46)) (q (w 0x16962d2872e8b43 0x16e2297c52f0e5d 0x1dfc39745b98b22 0x14d62c885348cbf) (w 0xc422cfc59f0e5d 0x164424c43118b22 0x121e243872e8933 0x1cba245c48b0e5d))) (q (q (w 0x124439744938926 0xc562c883148923 0x1cba186c30d0e5d 0x164429945e78bce) (w 0x19b6430872e8a67 0x1cba338c89f0e5d 0x1644471468d9142 0x1af635e872e8d53)) (q (w 0x2442363c8e90e5d 0x1cd4397470f8b22 0x1d964a9872e8e6b 0x1cba3b3c9b30e5d) (w 0x16444814327864e 0x1dae2c887768ed3 0x1cba3b6c97f0e5d 0x27fc397476f9062)))))))) (q (q (q (q (q (q (q (w 0x1dd6510872e8ee7 0x1cba3bbc9a70e5d 0x28ec39747799496 0x145628a872e8ef7) (w 0x1cba3bec99d0e5d 0x198c397477f92ba 0x1e06587872e8cc7 0x13ba08dc5910235)) (q (w 0x2c7439744ef8b22 0x7b62c881ec8f07 0x1cba058c0b10e5d 0xec39741218242) (w 0x10d621a872e8077 0x1cba1a6c34d0e5d 0x59c3974297852e 0x7be2c881ee82cf))) (q (q (w 0x17da24bc591092d 0x164449145f78b22 0x17e62c885f88f0b 0x1cba3c4c7c50e5d) (w 0x16442b3478d91ee 0x1e462c88a708acf 0x2502235c46b0e5d 0x164433c47958b22)) (q (w 0x1a7634e872e8cf3 0x13f235dc6bb0e5d 0x191c39744fd8b22 0x137626e872e8b23) (w 0x1cba323c6d50e5d 0x1d1c39746d58e36 0x1d1e3a5872e8e37 0x1cba22cc4590e5d)))) (q (q (q (w 0x1d5439747118e22 0x15be2b7872e8e97 0x1cba285c50b0e5d 0x1ccc39747438e86) (w 0x1c6638c872e8e67 0x1cba3aac75b0e5d 0x2d2c39746318c62 0x1e66562872e8eb7)) (q (w 0x1cba252c4a50e5d 0x1a0c312416b82d6 0x196c01483e28c4b 0x1cbe3928a530dfa) (w 0x97c34985930bf5 0x11541f1871d1352 0x294c1fb84e50cee 0xa4002872d13ae))) (q (q (w 0xfd435d43f78e4a 0x19bc3cd871d0346 0x1c9401483b90f5e 0x1396050860e87eb) (w 0x1bd22c9c1fb1211 0x242c983f587ea 0xbb431f459389ca 0x3b41e28215071e)) (q (w 0x1eec3e882d103ca 0x243db89a9013e 0xdd40338715055e 0x17ee3ec80f8871f) (w 0x28411a81590ec2 0x164c1c782331336 0xee211ac7250052 0x294c183866f0052))))) (q (q (q (q (w 0x6440ac87250e5a 0x164e0148724871f 0x1448c87951071 0xe3a337c0230322) (w 0xe34337857908ea 0x1411985311016 0x48c0f383d11336 0x48c0f389a30142)) (q (w 0x9f44e7438d8142 0x28409181e7071a 0x290c2998742871b 0x25b430182130baa) (w 0x2a241c7c27d0f72 0x164c27745d5871a 0x19be3b6881689df 0x19ba014c0290e25))) (q (q (w 0x1d5a337c38d0792 0xf8c349872d14a6 0x1da43b585d88cef 0x1c4e2ea806713b6) (w 0x175438985930ced 0xfdc11a46778cde 0x19dc38987d90dea 0x8d62ea81fb0cde)) (q (w 0x8d431587fd0011 0xe344084235871a 0x10b211ac2350312 0x9fc31c438d891a) (w 0xdb21fbc003013e 0x149c54e45d585ea 0x29442b1463987c6 0x11561f1869308aa)))) (q (q (q (w 0x19be39084010e3d 0x19de4c181a10385 0x17020fcc28d03f1 0x2440e945c185ea) (w 0x146634b85188e27 0x103e1ed84b1081d 0x169234bc0db0b49 0x14bc544471f85da)) (q (w 0x1e6e04284a88eaf 0x150a3cec1170011 0x147a2a1c0031012 0x183c00442b5856a) (w 0x1e7e08e89a08c1f 0xa345a087c30011 0x14a453685988f43 0x3ac06985788f4f))) (q (q (w 0xcce259833315b2 0x143409080d70ef9 0x16ac38f41218ece 0xf961fd83e48967) (w 0xc421fdc3df0d29 0xe4c0e0832501a2 0x15e62c986f281a3 0xda2014c3bb0051)) (q (w 0xce429c43bb86ba 0x11ec28c85ad06d2 0x53228cc6e70dd6 0x28429e402d805a) (w 0x17240ff862a8a7b 0x82315c7bb031a 0x79c29a87b90466 0x7c3dc402183ca)))))) (q (q (q (q (q (w 0xf440f281e70042 0x7fc3dc81e48043 0x4b42e985788dcf 0xb3c11988430dce) (w 0xb3412f86a500ce 0x14d434440218042 0x84c0508a430452 0x174e010812d874a)) (q (w 0xf4a352c38f0a69 0x277c373c0670bee 0x1a9434482c50586 0x8601085d30142) (w 0x1da2161c47b0a71 0x15dc31c453980ce 0x18e616c879a8ba7 0x1b64370894b0dc5))) (q (q (w 0x28bc135892a8d13 0x1a9610281be84d7 0x75e3ec86f103ad 0x1b6636d820b0dc5) (w 0x19c352856f0379 0xbd438e456f840a 0x1cac38a821f0686 0x169236dc3b70f2e)) (q (w 0x4e407285bb068a 0xd160e181bd0962 0xebc2dd80e70add 0x12c6033893d0b4a) (w 0x66c49e88510b49 0x66a370c0670076 0x2ec22182e911e6 0x1540378b17017a)))) (q (q (q (w 0x1612371c183030a 0x1bae0cd844f0762 0x1bac27f89d70c79 0xfe437c85330ae6) (w 0x1a1c29a89428ae7 0x1bea378c05b0892 0x1bce34184c10a3e 0x1bcc38682291095)) (q (w 0xe641d783b10426 0x15cc378819b0dd6 0x1bc03386e10e2a 0x61402e805502b2) (w 0x1b8c1fc818300b6 0x1b863a284df040a 0x189c15c826b0e49 0xf2c1da825f0bda))) (q (q (w 0x1c34053868300c2 0x97c2bc46e38df2 0x1bdc29a89430ae6 0x24cc01d86e305c2) (w 0x1f34352844909c2 0xebc1d882130752 0x1d140378205037a 0x15cc17486668ae7)) (q (w 0x144c1d783b10426 0x1d1403786e1037a 0x130c09e81430282 0x81409780ed10ba) (w 0x4f603380030252 0x50637c86830c35 0xf7c0a0878f0e19 0x94c35a81438992))))) (q (q (q (q (w 0x12640ab8031049a 0xec401d898f0426 0x6f435283af0752 0x8141ed806f0f9a) (w 0x1b6c163870c8987 0x152c3528051009a 0x3b403384c70946 0x1c320a1c1430df2)) (q (w 0x1341ef82cb0282 0x121c2b784c900a2 0x4bc26183dd0286 0x19c0018129027a) (w 0x9341298b370d6a 0x4fc01b803104b6 0xde03380030252 0x1cd418a85b90669))) (q (q (w 0x50e24c803a809b 0xc4c03387690099 0xf6420284410b22 0x8140e081bd0072) (w 0x1b4028821300d2 0x4fc01b8981037a 0xc0948205025e 0x263a01bc13d00ce)) (q (w 0x81401b815710a6 0x4f403380030252 0x13638786da806f 0x19c01d82b3121a) (w 0x150c1a885fc80a3 0x14c212dc70d0a6a 0x160c12d8767052e 0x10f41ee8051084e)))) (q (q (q (w 0x29c0e1868300c2 0xa6458b8a550e1a 0xb4c03382df00da 0xd12028c20507a6) (w 0x179c3bc858300a6 0x1b61028067091a 0xc21189fb04b5 0x96e033820514aa)) (q (w 0x104a0dcc1b909f5 0x70c28783f90432 0xc442e3825b0372 0xb4c073813900da) (w 0x84c17082550d42 0x81409d83d301ca 0x2c8c0e1406d80ce 0x1341ee41b980de))) (q (q (w 0xae412f83950372 0x3b403383b50c4e 0xf7c30d404d840a 0xf7410cc4130373) (w 0x70c03783f90d6a 0x1a0c036804d0076 0xb8452a870d014e 0x14410986a104aa)) (q (w 0x4bc07683d305a6 0x4e409d813d040a 0x4a401b80e701ca 0x862026c0670006) (w 0xac42e7405184aa 0x18942fe87010d12 0x1a1434188ef0e6a 0x1be41da8627076e))))))) (q (q (q (q (q (q (w 0x87c1358b1080db 0x1b438a872b0952 0xf2c1da85ed0c4e 0x144419825d0a9e) (w 0xc0768067047a 0x1be438686831302 0x14635a83f90752 0x260402883ed0ab1)) (q (w 0xa14030405187f2 0x1872036c8ef0846 0x29c1428061082a 0x1ad437c870d0d06) (w 0x1d341ef81408433 0x1094030844f0ad2 0xfe4053870d0432 0x174458840618d6a))) (q (q (w 0x28bc49585ed0c4e 0x12a410f83cb076a 0x1b438a80610e56 0x29c341805107ba) (w 0xec407680670e1a 0x19ba028c3a90df2 0x1dcc37282f507be 0x9fc02f85310b0a)) (q (w 0x15d42de860880c3 0x131c29286e50a76 0x1c7417a84b10ee6 0xd0c03082cd00b2) (w 0x3b438a872b0682 0x8541fc83b10732 0xedc3428797049e 0x144170878f0452)))) (q (q (q (w 0x4e407280e7036e 0x4ec4c0812f027a 0xdc0dd80030252 0xea437c8067127a) (w 0xdf42ef4051809a 0xaec1ab80c7051e 0x1861a08343057a 0xac416a859b0e41)) (q (w 0x9742a7858f07fe 0x147c0308215043a 0x1a6c31385ef0e02 0xedc54383b50f2e) (w 0x1c541cc823f0df2 0x1aa2030c0670752 0x1be42b880610372 0x81405d807d0752))) (q (q (w 0xba433387dd08c6 0x25c27d870d0762 0xba43f580bb00b2 0x26040dd81b700a2) (w 0x4ec09c80e7009a 0x4bc01f80ed006e 0x19c0018129040a 0x28bc2844037827a)) (q (w 0x189c38686830a3e 0x13638a86f9076a 0x1c34341851f0e01 0x9341298715058e) (w 0x6c44c781570062 0x81403383b11302 0x14602d805502b2 0x1c0a026c0670099))))) (q (q (q (q (w 0x152a030c51f0952 0x19c38a80610372 0x1be438686830d6a 0x924036c3d305a6) (w 0x1a841e9825505c2 0x29e0ac820506e2 0x147c1b682f50df5 0x4ec0e281418076)) (q (w 0x6140ac80ed06a6 0x256c03681830df2 0x8dc0ac820505d6 0x3b40c180a70006) (w 0x5040cd406d80ce 0x1be407683530276 0xe4189819a8283 0x6e61098a1101ca))) (q (q (w 0x5041e9806d05be 0x1440538159040a 0x4f401b81850306 0x19c001812f0252) (w 0x1b6033871501da 0xb3416f898f0371 0x1320dcc2050006 0x113c1ee870f0f02)) (q (w 0x39c109806107f2 0x1d440ab8a110366 0x256c169804f00da 0x1a0c38a814107a6) (w 0x6e410281590e1a 0x144097805d014e 0x6140c1805b01da 0x4a409e803700aa)))) (q (q (q (w 0x16e2026c0670006 0xec18a8335095e 0xf3409c82130336 0x81405f80bd05ce) (w 0x144053804f00aa 0x4f401b81850306 0x19c001812f0252 0x2844109405b81da)) (q (w 0x8141e98b170172 0x18409f89ba80c3 0x13c02a820500b6 0xdc0c18051014e) (w 0x19c0018129027a 0x1c5201bc04d01da 0xa601485190776 0x20d2026c0fd0351))) (q (q (w 0x165c3c780570c8a 0x124c21640518512 0x7744e380090e5e 0x854119807d013e) (w 0x80416482cd09ee 0x19c38a83b70f2e 0x16e10680f10e5a 0xd04322818b07e9)) (q (w 0x3c410a82c510fa 0x19c38a871d03f6 0x1534292845e80c3 0xb3c03e869507be) (w 0x197410086df00c2 0x3c41db87970796 0x1c8a030c25f0e3a 0x3f4176819f0d3a)))))) (q (q (q (q (q (w 0xcf400289730c8a 0xb1411d8341138e 0x22036c0f1042a 0x77c39782f70356) (w 0x1b4167807d0142 0x16c13980610e56 0x1b7c0ff86ed03f6 0x1e5c1e5865d0402)) (q (w 0x1cb40338715076e 0x834108871d01e2 0x294c2f3872280b7 0x271c37e80fd082a) (w 0x85403e81dd0682 0x16c02882c9059a 0xf2c1db865d0f2e 0x3c40ff82010dda))) (q (q (w 0x1cb403387150e3a 0x16e4148a5280a3 0x28404e86fd0012 0xf2c32e807d013e) (w 0x18638e80f10e5a 0xb3c10a88d70681 0xedc3cb80670e2a 0x1b7a036c71d01e2)) (q (w 0x29e16982e508ba 0x1cb438e80f100da 0x6442fd872480db 0x56403386a302f6) (w 0x2e4030806c8173 0x197402d86fc80db 0x2403086a30796 0x1f404f80a1013a)))) (q (q (q (w 0x1b40f280670e5a 0x10b44aa81e880b7 0xb343e8825f0af2 0x11844f1859280c3) (w 0x1b616983c5057e 0x18412f81910af1 0x1ad4396806d059a 0x125a030c05b0402)) (q (w 0x15e40c8834d026a 0xb841e2825f04f6 0x8d403082cf05a2 0xb4c22e406180b6) (w 0x14638e805101e2 0x80436f872d00c2 0x144396406180b6 0x14602d82010dbe))) (q (q (w 0x1cac34a8ad70681 0x1afc32e87970a9e 0x1cb41e583b707fe 0x1a042f2406d8dbe) (w 0x97c13880210e56 0x164c21685d90926 0x8d439180fd00da 0x1cb435a89d700a2)) (q (w 0x7fc37680670e2a 0x77403e82010dbe 0x27c050800900b6 0x19c03f405180c2) (w 0x10bc3b1405b80a2 0x243b8882902ee 0xe641e3841d0d1e 0x18602d87ef0e5a))))) (q (q (q (q (w 0x1cb403080a707a5 0xd74376805b06a6 0x14602880670e2a 0x14407886a30e39) (w 0x1caa028c06700b6 0x14d42d68997143e 0x1f40f8836680b7 0x18616482d105ca)) (q (w 0x97c2b185250b45 0x8544eb805b00c2 0x1adc3cb882f0682 0x1bb407a83b70772) (w 0x27bc1b7832d0642 0x1cb402887010e2a 0x168202dc35300ce 0xc3c06f89970b56))) (q (q (w 0x14942a2876f0e56 0xb2412f82710ac6 0x1b616f835300ce 0x1dcc2928a5310ed) (w 0x1c8c17680ed0d3a 0x85452f833d0682 0x275c1a9870100da 0x20bc1db87970d6e)) (q (w 0x27bc02d82130772 0x1cb4033871500a2 0x8544e3871c80db 0x265c3958a1f0c06) (w 0x1e5c03685350b5a 0x16c10983b70d6e 0x19c38a805113de 0x564436405b86a6)))) (q (q (q (w 0x27bc1b3851f068e 0x1b3c1768aad00db 0x1c0437680f513de 0x94402880670e2a) (w 0x11cc02d824b06e2 0x5942c5405b80b6 0xddc169845f0b12 0xcc42bd860d07a6)) (q (w 0x1a6c2d187730b56 0x1fe54386c10f0e 0x1fdc26785570c3d 0x41c08183390e46) (w 0x150403e851f01da 0x1b7a04fc2c9059a 0xb942c585e9022a 0x18342d9809f05a6))) (q (q (w 0x97c1bb826306fa 0x14c443b85630096 0x1a6c380807f0a4a 0x1b043c383b9105e) (w 0x275c38a89ef150e 0x144033805b0e3a 0x1ad42f4404b8e5a 0x29a03fc2d305ca)) (q (w 0x27e033871513de 0x84c12f89890a61 0xebc1d8837f0ee6 0x1bd404f83d30732) (w 0x17bc380804b096a 0x1c7438a89ef076a 0x1cb4028806700b6 0x13fc0b883a28097))))))))) (q (q (q (q (q (q (q (q (w 0x107422580df01b6 0xbb438e8399127a 0x1fe03f83d2813f 0x1a6c380804b013e) (w 0x27bc396805b150e 0x12e033871500a2 0x89c27d80590cbd 0xb2416684ff0fb2)) (q (w 0xe241c3898b083a 0x1fa459b83d30732 0x27bc17683050d96 0x287a04fc0670e2a) (w 0x97c15f85630a4a 0x1624109872b0e8e 0x29e16982e105be 0x1f64292838b0581))) (q (q (w 0xe941d4841d0ee6 0x27c05383d30732 0x1b0434d89d70096 0x16c1dc882f150e) (w 0x19c38a805113de 0xe6403f404b8e5a 0x2a1c34d804b05fe 0x1c544f7872d00b6)) (q (w 0xd32025c05100ce 0x114445c81b502b2 0x159425280090d6a 0xffc2f6882f0ba6) (w 0xf2c1dc825f04f6 0xf444e7873f13ae 0x27bc298872b0792 0x14438080670e2a)))) (q (q (q (w 0x16e396804b03d6 0x1efc3da87930af1 0x158c2b28525082a 0x275c12f83b9105e) (w 0x27bc1e483d1139e 0x12c02880670e2a 0x1bf202dc05b0e5a 0x141a03fc6df010e)) (q (w 0x17b40af86f5040e 0x1c8c08383cb07de 0x1c04033871513de 0x12c02d871d03d6) (w 0x275c2b0408780a2 0x179c09084150a4a 0xe8204fc72d00ce 0xd5411185dd0a4e))) (q (q (w 0xbd4523834306b2 0x2042ed8615013e 0x81c37686df024e 0x5a439286f5040a) (w 0xd9c1b5815902da 0x19c38a83ef09e6 0xf2c2f6871d03d6 0xee441783b70f2e)) (q (w 0x29e436f40818e5a 0x17b407a86ed0412 0x19c38a83cb0102 0xabc02d80870e3a) (w 0x1c04033871513de 0x120a025c04b00a2 0x186424d80c910de 0x10404883e709ea))))) (q (q (q (q (w 0x169202dc36707de 0x6040e04081917e 0xc0448d40878a1e 0xc3a04fc52f041e) (w 0x1e3404f829f045a 0x5bc0da409f8a5e 0xeac18140a7811a 0x48c04c81e88173)) (q (w 0x2fe4138008817b 0x169c150896d0425 0x83413a40c984fa 0xf743a5853e822b) (w 0xfc436a8764824f 0x1ccc34641298006 0x4d629780070922 0x27e18785af013d))) (q (q (w 0x27c3b9820f15fd 0xf5c33d843f04fe 0x14bc3bb8487024e 0x27e09481350012) (w 0x1d2c09384870999 0x10fc434809e824f 0x4d4093852f0012 0x17c36380670252)) (q (w 0x19ec09481350012 0x1b0a02fc52f024e 0x3c438e85b1046a 0x37c1e48872813f) (w 0x644351842d092e 0x1b0c033864d0c56 0x4b429940df813e 0x2a244ba890d0192)))) (q (q (q (w 0x27c361819101be 0x27e2c985b10c9a 0x27e04f875700a1 0x2a2408580a1071d) (w 0x19c4f8809f00a2 0x22028c06713ca 0x14bc07786310eba 0x146028864c813f)) (q (w 0xc1c02083fd0c95 0x13544388a4903b2 0x106028847b09ae 0xed206fc0510795) (w 0x14428e40ef80a2 0xeb413c878481e3 0x23b42248686824f 0x2fe21080bf0502))) (q (q (w 0x1dfc297805d0781 0xcec12b405d8502 0xdfa096c0510802 0x15241e941398732) (w 0x144543413d8592 0x55e02885f08283 0x1320b2c11d00bd 0xe120c5c051043e)) (q (w 0x14415d419f80a2 0x6ae02882b88353 0xaf20d9c051056d 0x14409541b980a2) (w 0x6d602881b48257 0xcfa0ddc05103a5 0x1441a041c580a2 0x766028833c83a7)))))) (q (q (q (q (q (w 0xd9a0eec0510685 0x1441b441df80a2 0x8b6028836c8433 0xeda11dc0510705) (w 0x1441dc424f80a2 0x96e02883e284a3 0x1b4a131c05107dd 0x144214426b80a2)) (q (w 0x9ee028844484eb 0x148a13fc0510ef5 0x144238428580a2 0x46e028811a8513) (w 0x13b214bc0510989 0x144278429980a2 0x3a602880e88543 0x18f20b9c05102e5))) (q (q (w 0x14427a42b380a2 0xae602883e0856f 0x17ca15dc0510c19 0x14412342bd80a2) (w 0xafe0288678848f 0x1b3a160c0510da1 0x14405442c580a2 0x3e602880f88153)) (q (w 0x102a163c0510c01 0x14430342cb80a2 0x82e028820a85d7 0x10da17bc05109b1) (w 0x144041430180a2 0x40602881008107 0x186a17fc05105fd 0x1442e9430380a2)))) (q (q (q (w 0xb7602882dc867b 0x175219fc0510c31 0x144288434180a2 0xd1602887128687) (w 0x11521a6c0510839 0x1443ff435180a2 0xd66028863e86ab 0x1321b3c0510db1)) (q (w 0x144030404d80a2 0x16e028805a80c3 0xb0a053c051014d 0x18dc0e9405180a2) (w 0x110c57a42c381de 0x67c259822c86d3 0xde0038036833f 0x26621a3c3470e01))) (q (q (w 0x8d427241438286 0x49e108812686d7 0x8201ac20d0069 0xdec0d54021846a) (w 0xd9e1b386d686db 0x13e21bbc6af0e19 0x191c090437b891a 0xa5c22987c68707)) (q (w 0xe1e0ac82ea870b 0x8b406f85950ad9 0xb061ae80fd0582 0xe02078c0f10685) (w 0x1dba1c4c37f008e 0x14bc3bb438b8a5e 0xe8631b80ee871f 0xe8e1f3873b01bd))))) (q (q (q (q (w 0x1e721d5c2eb0e19 0x87c0ec43ad821a 0x19c1b98b16876b 0xede23a80e886e7) (w 0xcb619683210b49 0x1cb20fcc9d303f1 0x4a2145c71d0516 0x1cdc25443b983da)) (q (w 0xa2c1dc83bb8e56 0x183c050807d0e1a 0x5ec0be81790012 0x1b7c4e980670e2a) (w 0x1c520bcc1eb03f2 0xeee38680670776 0x1dfc1e2c35d0681 0x1c5438e828b0776))) (q (q (w 0x7e436f86ed00ce 0x16402b807d01da 0x1e7c484870d03ca 0x160c0f5817903c6) (w 0x78c0f2879f00ae 0x220bcc1eb02f2 0xdd43fe89a910aa 0x35402543bb851a)) (q (w 0x1e841fa40d585ca 0x7cc36f81eb0776 0x5e637681790dea 0x7ce13082650ff1) (w 0x12f413082650fed 0xe0607785ef0702 0xf2613d85050de9 0x4ce10c81330681)))) (q (q (q (w 0x134c3598ab50a15 0x4d439582970282 0xf2e1d489c2826b 0x241ae83410269) (w 0x1c7406a86ed1172 0xf4602582e50796 0x124424681a114e5 0xf4c195832d090e)) (q (w 0x3541b98213075e 0xf1402582e50796 0x3d41e5871d07a2 0xd1c380804b05ca) (w 0x19c38a81eb03e2 0x74a0d0c1790dda 0xe2c31b832b8c42 0xd7438e813301de))) (q (q (w 0x299428f41338e2a 0x4cc1c98159065b 0x1c340bc870101ea 0x19c38a86ed0342) (w 0xdcc1098321075e 0xe2e105871c8267 0xc84099872d0c46 0xdcc10983af07a6)) (q (w 0x1c34033871503d6 0x4ce0bc87010342 0x1c72190c52f0655 0xb1410582ed0c46) (w 0x1cb4380870d00ce 0x1c02195c20d0786 0x206438e872d0416 0x5e403387150656))))))) (q (q (q (q (q (q (w 0xcae09981a10e1a 0xbd431b83210ee5 0xb14077835d05da 0xc8638080f500ce) (w 0x1c321acc62106b1 0x1bb40bc81a10642 0x1c7410780670e2a 0xc8619581331032)) (q (w 0x1e34161c6210585 0x1b21b9c0670682 0x1c7416282ed14ca 0xd4c12c824b06e6) (w 0x3d4099832b0642 0x1bb403387150e02 0x1b60d0870d02f2 0x1a40de83250f65))) (q (q (w 0x2e40044133875e 0xba41098aef0266 0x1c3c2ae40b985ce 0x18841f8854b13e6) (w 0x3bc31b81d3042a 0x171c17682c48497 0x1c0407a80670496 0x74a125c6ed06ba)) (q (w 0x1cac31083bf0c66 0x1d1c12f82870252 0xd7405c80030496 0x1c0407a82d300ce) (w 0xba4376870d0426 0x19c16140b985ce 0x82c396424b8e1a 0xd04125812904b3)))) (q (q (q (w 0xd74380870d0e3a 0x1b405c870101ea 0x1c5437681790342 0x1c52161c1eb00ce) (w 0xc86376806706ba 0x1c72195ca650355 0x131c275437384b2 0x92c1b9816b00be)) (q (w 0xb0c11b83210682 0x84c07a80b90e3a 0x1b417482e70e02 0x1bb4033871503d6) (w 0x1b60d0870d02f2 0xd1a05cc52f1235 0x5e40f8817900da 0xad4583851e80db))) (q (q (w 0x68601b800882f3 0x129c380424b822e 0xf7c04b870d01be 0x1e540f684d10012) (w 0x30c231843b1146 0x13843a280730176 0x2abc28f40978062 0x181432b81710587)) (q (w 0x19cc0fa871d0e4a 0x169423a870101be 0x228c03e80970956 0x13843a280bb0876) (w 0x55439e81b7026e 0xc3c125814d0362 0xc41b8834b014a 0x4c410782e90d42))))) (q (q (q (q (w 0x1c5403681a30156 0xf7204bc1eb00ce 0x2ec06080730f16 0x66c07381450276) (w 0x524178407387a6 0x2ae0388009038e 0x4c60e180710425 0x84a09bc0971301)) (q (w 0x4dc1e9836f012e 0x2aa09dc06d03d6 0xac17e89270a1e 0x1e2c06141a38012) (w 0x70c0de850f028a 0x1c40d18037030a 0x4dc1e9806d0276 0x13842e5413b83d6))) (q (q (w 0x4ec08680e3010e 0x4de0f5806d026e 0x154c06e814b0999 0x84c038867701e6) (w 0x3ce003810d01c6 0x66c26684a30285 0x52c39c87de8277 0x4ee0cd813b0e8a)) (q (w 0x50c03986e90261 0x4ec0738149099a 0x92c1e9836f01e6 0x1b41e9836f01e6) (w 0x260409b809703d6 0x7b44934073812e 0x1b9c13b80090056 0xec05540f38752)))) (q (q (q (w 0x3cc004802b124e 0x68c1d48b33166e 0x84c0388b3302fe 0x1cc59b83a906de) (w 0x1c604b81eb00da 0x1b32039c2e70425 0x60c09940ab822e 0xdbc07280ab0012)) (q (w 0x1c404b81eb00e6 0x29ac109407380da 0x1c4173809700e6 0xcd43c8803a80e7) (w 0x21c4c181bd01b6 0x2940a88033016e 0xcd2019c0e5021a 0x61401d83150f22))) (q (q (w 0x1a40a881bd038e 0x2ac0198009006e 0x84c033836f01ca 0x25c0f5806d00e6) (w 0x25c4c0807105ce 0xa9c11584cc8067 0x1f642c080f880d3 0x10ec39283f50f9e)) (q (w 0x1d405d80c30eb6 0x1a426987450432 0x7ac00483ad0056 0x1fac57e80c280d3) (w 0x1c603587450296 0x16442d85e707e9 0xb9c3f580bb00aa 0x1f641db406b80d6)))))) (q (q (q (q (q (w 0x145426687250f9e 0x1b40f5806b027e 0x1c740d3823880d7 0x3bc3d986c10bde) (w 0x1c403583110282 0xd4c033871500d2 0x7ac173806d07a6 0x123c46d872480d3)) (q (w 0x134c33984cd08ea 0x1c32035c21901be 0x12c396830d0716 0x1ac24881350b4a) (w 0x14244810d0b76 0xd4c033871500d2 0x1a8410982e707a6 0x1a603681eb0066))) (q (q (w 0x1ae10c80fb148d 0x1c624681d70e49 0x1c0403480330de9 0xe1407681d280d3) (w 0x12443384073843e 0x1d63b9893d0912 0x161c14085f90ae1 0x3340aa83db075a)) (q (w 0x2fc07580aa810f 0x9ec27784ff045e 0x1cb404384df0e8a 0xe6403383b305fe) (w 0x1b41b881eb0062 0x21e01980690426 0x1bd438e815f0981 0x19c38a8087074e)))) (q (q (q (w 0x1c0403483990066 0xecc02f8114810f 0x354172804b075a 0x2534395409780ce) (w 0x16dc03a80a58e7e 0x1d3c127872d0d0a 0x1c5414d82a90416 0x1c740af839900ce)) (q (w 0x25c38687010dea 0x1b40198069010e 0x1d603480330766 0x184c11e8003088d) (w 0x10d204bc55b04ba 0x190427f87d9082a 0x1bd439689d708b6 0x89443185a4816f))) (q (q (w 0x1f642d5837b091a 0x157c1a682bb09fe 0x64c07540bf8732 0xeb438c814d0efa) (w 0x9fa066c48d02ba 0xeb438c814d0f96 0xf64204803481e7 0x8f404b825d07ae)) (q (w 0x3cc00180d500ba 0x33439287d90f9e 0xdc401882e900ce 0x1cb201ac1eb00da) (w 0xe9c1098035017e 0x1a41cc803300ea 0x1c9201ac0870e02 0x130423585a5091a))))) (q (q (q (q (w 0x1bd438e815f04a2 0xe6403387150e02 0x1c623a807080d3 0x1c4334816b0149) (w 0x12f4339868504be 0x2dc06f824f0e9e 0x1a2038c71d0422 0xb941e983310646)) (q (w 0x1c540f580710e1a 0x1b401a836f00ce 0x1c0438e839f02be 0xe7c26080330dea) (w 0x1bd4380871d02be 0xce01980670e2a 0x1a645e8ac10b31 0x1c61c8825f0655))) (q (q (w 0x1664055852515fd 0x83c03882ed064a 0x1aac07786270e1a 0x97c5164071849e) (w 0x1cfc31083bf057e 0x189c03885330e56 0x1c3416985ad01de 0x17c310828880e3)) (q (w 0x1ecc311825f075a 0x1c3403883050e8e 0xe941e982d305ca 0xd4108836f0066) (w 0x1b4033871503d6 0x177455282c28067 0x9941308217043a 0x3bc31381ab0352)))) (q (q (q (w 0xcc23c8174806b 0x1c60f5806d06de 0x83c07b810d0011 0x50c00b84d080eb) (w 0xbf40a6840f0a1e 0x1d2043c005022e 0xdbc10780f7006e 0x1ef4025403781ca)) (q (w 0x1e40e3844d0882 0xdbc0388037010e 0x7ac108806d01ca 0x1e60198175075e) (w 0x201c21a85330555 0xd94220807915ce 0x7040e380150026 0xbf4043814d0aba))) (q (q (w 0x1c401b8003022e 0x8441b780e5075e 0x5d403681eb041e 0xa7440540378066) (w 0x6043f483d3131e 0x5d40f581c1038e 0x263c016821280e3 0x934051402d822e)) (q (w 0x7ac07b814d05c2 0x1b408681a080f3 0x1e2043c03302ea 0xec401680870786) (w 0x5d403681eb00e2 0x12f2038c0370066 0x25e38e872502e2 0x21c019807900d9)))))))) (q (q (q (q (q (q (q (w 0x1dc3a284cc80f3 0x13c004821301ba 0xdc41e181c1038e 0x1b40f5808700f2) (w 0x1e601b803302ea 0x71c0cd829d101d 0x143f4802d0762 0x1b40f5807100f2)) (q (w 0x1c601b803302ea 0x53c00bc017099d 0x45c01680770e8a 0x53412983d280f3) (w 0x282c26540a386e2 0x28c10980770636 0x1e4043800901ba 0x7ac0e081c7009e))) (q (q (w 0xdc019817500da 0x17d416c80ae809f 0xd9c34186b50282 0x18c220844d0ae2) (w 0x1694260871c80c7 0x6fc0ac80dd01b6 0x5443a284ab00c6 0x1c4c0828306e2)) (q (w 0x1c438680670e2a 0x9c04383a90732 0x5d402783b1005a 0x7ac03680370066) (w 0x214081851e804f 0x1c0438e86df0702 0x1bc0df815900c7 0x263c11f81510e8a)))) (q (q (q (w 0x1c5401380091302 0xe64038870d00ce 0xec401680870752 0xdc0198175009e) (w 0x532013c1eb00da 0xb404380270786 0x1b40f5804f0762 0x9e01b803302ea)) (q (w 0xbe2708117005d 0x21c0a78405099d 0x7ac28784e1005e 0x9c019817500da) (w 0x13fc497803a805f 0x28c1cc81410d82 0x1b40f583130072 0x21c01780270066))) (q (q (w 0xbc10c803a809f 0x9c0a784d306a6 0x7ac043804f029a 0x49c4eb404f80da) (w 0x6f4573803b0566 0xbc27f80670546 0x7ac01b802d0762 0x13c0198175004e)) (q (w 0x265c395406f80da 0x50426986b311fe 0xd4c01d85ad0432 0xf4c08b8027005e) (w 0x13c01683b100de 0x1b40f58175006e 0x45c04340278066 0x108c496402f80da))))) (q (q (q (q (w 0x12f452c870c8077 0x1c940b8871d00c6 0x6c401d87010e3a 0xd2c12683d30732) (w 0xf7401c823f04a6 0x1c5407384cf080a 0x7ac017815500ce 0x1b401380e30012)) (q (w 0x55400b803302ea 0x5e017806d03d6 0xbbc2da839b063d 0x1c7401a824f06ae) (w 0x85435840358e02 0x1a0c07786270352 0x1ad434183028073 0x1c3401dc03307be))) (q (q (w 0x5c0a3802f0072 0xf4c16f870d05a6 0x9c10983b103d6 0x1b40198175006e) (w 0x13e2128ac68073 0x1c0401ac0850069 0x5d4599804f06ce 0x1c3416980670e2a)) (q (w 0xf4c01c800905be 0xdc0f582130762 0x5d401380e301c2 0xcc03680170e8a) (w 0x1c0401a86de8073 0x38439b80670e2a 0xd615780270066 0x197439583fb0a95)))) (q (q (q (w 0x1a0c36f80df0952 0x2cdc16982550492 0x19c38a8175006a 0xd601c803300da) (w 0x15d434f86c11525 0x1bdc2038141052e 0x89c11480090e56 0xee42b5892c809f)) (q (w 0xb3c032800908ae 0x5d412e878f0592 0x25c1ab860a80c7 0xb6c01f88ef0542) (w 0x8a402780090e7e 0x12c2af8063044e 0x1c5438086df0e3a 0x1384269802f00ce))) (q (q (w 0xe6411f8017028e 0xf4c0d880e30e7a 0xb8459b802703d6 0x1b401c80350e1a) (w 0x2200bc03302ea 0xd63c782cf05e2 0x5c0a4803b099d 0x1c34017806d004e)) (q (w 0x9c0718149006a 0xf34019817500da 0xab41ee4035802e 0x295c2cb827307da) (w 0xd40118009046e 0x19c0f583cd099e 0x5241e1802f01ce 0x38c00b83710426)))))) (q (q (q (q (q (w 0xdc0ba806d004e 0x124434b40178066 0xa342dd80090047 0x1c642e2867500aa) (w 0x152c39540278226 0xf4c16982550952 0x263c10980eb0362 0x7400d807d005a)) (q (w 0x8c00480a10e1a 0x15408987190b76 0x91a016c6750b8a 0x1c3407786270c42) (w 0x8342ae854b00ce 0x6c00e82fd005a 0x16ec01180090142 0x1c642e2867500aa))) (q (q (w 0x19c38a8113004e 0x9e036801703d6 0x1d419880b507a5 0x240678023029a) (w 0xf4a011c36f00aa 0xb6582814d065e 0x8c14680a10026 0x7ac33a802706de)) (q (w 0x1b400b81130b8a 0x9e1b7802c8047 0xd4c4fa854b0235 0x5f401380eb029a) (w 0xbc40f684d309be 0x284009801b003a 0x19d40898005051a 0x5dc1fa401b8b8a)))) (q (q (q (w 0x15400487fd0f86 0x8c00d85c50cea 0x5e0f5806d002e 0x6e267879509a1) (w 0x1252011c10d0c5d 0x9e00b81eb0942 0x107a016c1590685 0x25aa017c0010caa)) (q (w 0xbd40ee40338122 0x90c12081b2806b 0xe6301870c806f 0x1c3201dc2710e19) (w 0x16a40cf403f8b4e 0x324386404f81be 0x178c4da83e480ab 0x1d5c3864063882e))) (q (q (w 0x19c16f811480cb 0x1be3a0872480db 0x176c046816d0a3d 0x7741ad82230c2a) (w 0x3bc31b82f5148e 0xd6083803480e3 0x1d629685e30cfd 0x1c8a03bc5e308c9)) (q (w 0x17e076810700be 0xe3a03cc7e704d9 0x14bc336848b0e22 0x21e236870c810b) (w 0x1c8a04bc1030255 0xcc13140a38efa 0x3fc2f1403383be 0x772019c0330206))))) (q (q (q (q (w 0x3e439240a586fa 0xde411884f88157 0x16b415985cd09fe 0x41c02d40af82b2) (w 0x3b408380a280b7 0x10c4024802e8147 0x102017c691069e 0xf9c08085ff020a)) (q (w 0x19ac32e85ed04d6 0x11da020c0df0ce6 0x24404682b709ae 0x1c8c18383a3039e) (w 0x135c4854049802e 0x12427481af067e 0x19ac08085030a02 0xf9c06f86730bda))) (q (q (w 0x12205ac0170e46 0xf9c28d841907fa 0x6ea024c0170e46 0x3c3e340b780fa) (w 0x135c25b81bb08ee 0x18c34840bf8972 0xadc20d81cf020a 0x37c339865d0092)) (q (w 0x1c8c23e824f0d0a 0x243c20d80bf002e 0x50434d80170e46 0x93c34285510bda) (w 0x37c33981d501d2 0x32c2f182028093 0x6ec1a28257011a 0x190a031c66b0bda)))) (q (q (q (w 0xbc3308659033a 0x72c0e6816912d6 0xbe00b872307ce 0x1c92046c091012d) (w 0x1c32048c71d09e6 0x72409280978096 0x24406f85ed00be 0x24603387150e3a)) (q (w 0x7740b4800f00e1 0x17b40ef8263007a 0xbd4127879701be 0x9b42af804a801f) (w 0x37c2f68acb0e1a 0x430b84c10522 0x3fc08180a90086 0x3c392817107d6))) (q (q (w 0x638e80910a6e 0x4007c0670e29 0x12c043872c8003 0x20f428787450c9e) (w 0x12d423a86f5099a 0x41c39182f51006 0x1c2043c71d01da 0x21c131803d02d2)) (q (w 0x17b435585ef011a 0x37c12780ef058a 0x724033871d05ea 0x202201ec0010a6e) (w 0x1c626684cf090a 0x56402f804b0755 0x1c8c01e80010efa 0x12a02fc0ed020e))))))) (q (q (q (w 0xf41bb8001013e 0x275c4fb400180be 0x438a403d8e3a 0x24d4150400180ce) (w 0x1d14038405f842a 0x21e271874a80e3 0x3bc31381f30355 0xac409c83d28123)) (q (w 0xc742cc409f85a6 0x27c32980910a52 0x87410b896b0cfe 0x189c2f78353006a) (w 0x7340b487970d56 0x5e412780ef045a 0x7ac29b81c905ea 0x1c8c0338715020e))) (w 0x24638e8001002e 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,127006075519007),(7,54),(11,1761313),(13,8043748798918967836787),(15,1058448728514551943),(16,8523238031402942586995),(17,1035946122064060530),(19,65894242384129611611045921),(20,65893172468450491483480111),(22,1288114708733485078),(23,2312457169237779463688756266229766),(25,15089702394911145582602),(26,93695994163116321102151711),(27,1360118426701742121),(28,12550774830),(29,102815948431406),(30,13356496653940282900527),(31,1058448728111824942),(32,517970588104056863),(34,15090940898555117887506),(36,34458186302677311358754842),(37,1917103),(38,1396163716931960857),(39,4206254013405500727318),(40,522480784801194034),(42,1058448727105191982),(45,34458186293667914557161503),(46,1058472918575571058),(47,1040440371479773223),(48,52896777248809497403842582),(49,8701435997499564668654043237924886),(50,1058472918575366190),(51,183),(52,503669412980869863688796451468990805827628),(53,93699684065904603773206583),(54,129208052736173),(55,119859249930267),(56,8523382168583398432918),(57,108210298805165559550238767),(58,4206335084793312657414),(59,378346900128088070),(60,32038231518424478720802822),(63,183628106121247),(64,995410979054829682),(65,1035927980054601775),(66,71032915284526946693070962),(67,1058472920589451378),(70,1288059732145463303),(72,1040433776221872159),(75,1916974),(77,842260551761551505),(79,777481961162144929034837286951),(81,8080367521303252688919),(82,93693927983656080322551830),(83,1288079523354763275),(85,128657490935834),(87,114861604440355864226258971),(88,8080642274973436698738),(89,203417369460786),(90,3800448163979506999322),(91,1288108110589935638),(92,71032952232041246404968562),(94,968361341395017863),(104,544750443698991235197847158899),(111,428),(119,432),(120,25840603840534),(123,455612715245090992391564951686),(128,104584702257691367991140371),(132,842260551761551502),(133,1058472368820052110),(135,87421443252359),(136,129207784300683),(140,196825936879714),(143,111829881547431942942285874),(144,8338914727845095194738),(148,1058472920454586482),(150,6936868843000473018281953585455155),(158,777481961752963220729441509426),(160,413),(171,517964540790104090),(173,104580717184511244448808986),(174,1058466323049701515),(178,8671010164365583343730),(179,62678270173213),(185,1396172513025007638),(186,86871888756769),(197,11437445244293988343833),(203,1053944579064201263),(204,981871590655615111),(206,3449175),(211,1711431082534215707),(213,1360113478899417102),(214,129207784415402),(218,1288047087694594062),(220,1360112928808026126),(226,1396146674501828630),(233,1396146674501730326),(236,1396146674501828646),(237,1540278906014588953),(238,1396146124410372118),(239,17594266599438),(240,986404327542382734),(247,70730241085226080816947315),(248,86871620321313),(251,963870386419859479),(252,968361891486474385),(268,7718240312),(274,1053963273782313099),(278,30790016974870),(282,118210050777247),(285,47832447205401),(290,1612345298024603689),(291,1360182754641567782),(295,420),(296,416),(300,1053874752089088031),(301,424),(305,17594266632214),(311,14905446625006609326090),(314,7785472088),(317,7718273084),(322,17594266632209),(324,26391433527334),(325,128655343083537),(326,968361891486376071),(329,940945655312424625848357388345),(330,1058470171944501402),(331,6912933944),(332,6979706897),(335,1058470170803470504),(338,8670987616130876784779),(345,7718404188),(346,34758794277445106609111062),(347,56630755123222),(348,517972787127312415),(350,2951812335760220307470),(352,517962341498150937),(355,6979977264),(357,284757040001714394091854381062),(366,63228093095965),(373,25840670990362),(379,517963988953686071),(380,1540279456911474710),(383,7718395964),(384,7785373773),(388,183623811153934),(389,1612345296145539079),(390,102816350888050),(403,1017933926738862194),(404,102816753819818),(405,1360173952106094634),(406,5829418851112327528470),(409,1103506163989913714),(411,463901001343385614),(414,63229100089386),(415,47834259308566),(417,1288055334031802390),(420,183623811121166),(424,8486484121854327742506),(426,11142315338119445266446),(428,8486321959278500765718),(431,400862152103395353),(432,247723820176367641),(433,2103172047373022330904),(436,8154384206473894936712),(437,981902928012107911),(438,91276150149420264703877134),(447,1414163272303001642),(449,8338914727844826472562),(451,85215305531423),(452,1414163272303001611),(454,8634062633022300176498),(464,311),(470,118207768879242),(474,11437445227251558137903),(476,8671010166018608849031),(477,968376734960574609),(478,11437373169657520209951),(479,11142297321521979711530),(480,1058470169796755610),(484,85769625231420),(490,222656742391880),(500,32438948700186),(501,517946396431958042),(507,8671005642625087955083),(513,127008760848519),(520,1908873),(533,8670987648018593210506),(534,1053962723422060682),(537,120409073991837),(547,435806883542358030672054009992),(555,127008760782983),(556,571996610539296194023231053938),(581,120410819158130),(582,120410953375858),(585,120410684416114),(587,70730241085215083955568755),(588,981901281160478835),(594,124257364500594),(596,463901001410535438),(598,3732409073848838952774638649884808),(605,1035927979517730863),(606,32989308600346),(607,1072103831903888079218748375054),(608,517946946456313882),(621,8486322015906839584791),(622,8670956121169920614514),(638,8080637785666051260531),(646,1017933926738837618),(647,121510733349021),(650,986407080079573106),(655,247715023680618510),(656,10551929453568162258958),(663,129208120270962),(665,15436898419),(668,842266599142604915),(670,1040427732599824519),(675,8560329705973257412745),(691,71031291804385585078034547),(700,15705260074),(705,102815746990234),(719,124808731189362),(720,134155586912370),(721,134155586650226),(736,4243233054552609906714),(739,120409074057373),(740,963870386017198219),(747,1504258906229301265),(750,213308745809960),(752,222652312666118),(755,986406529451376754),(756,202317320814640),(757,31435871731103500308176927),(758,3514655),(759,3547451),(763,6936818046562150465651),(767,12618090917005437362198),(776,11585037195888474431514),(777,1035927981531652239),(784,126456051392551),(787,3547439),(788,168778524885032),(790,222657078026316),(792,124259511984242),(794,1414162722278776874),(795,3547447),(796,463901001343295505),(797,968370137890807943),(803,1017931725836279922),(804,1053962721878499375),(807,1058466873409683661),(808,65893393987035604224016527),(813,3481935),(814,3514703),(815,842271545871089778),(817,990912327095312498),(818,1504242962169978911),(820,129207784276138),(821,3514711),(825,3514715),(833,86871082655759),(834,3449191),(838,1058472920253874290),(841,3481963),(844,8633918497494601515146),(848,103365435662481),(851,1058470169796796570),(853,3449203),(854,986376289995956359),(855,25840670990358),(858,1179729),(860,1040455773166231687),(861,119859250954354),(862,124259646742642),(866,3210111812980367835146),(868,8043600154838469697559),(899,12618554848791562485782),(900,1504261105521393678),(901,7969808679346279465096),(904,1058472916428152946),(909,102816485163122),(923,11678122033),(927,1884265),(929,71031291772857637833588850),(930,119311441690777),(931,102816485294194),(932,8486484160886587252763),(937,3481959),(938,1017931727379685490),(940,96216797241383),(941,986406525491798130),(942,127008761045127),(943,3547423),(944,1058448728514674830),(948,6899902032168378056819),(949,6899902034917157068915),(950,846779544618819698),(953,124256894992498),(954,1099002568590942322),(956,986406527370879090),(958,986406526230118514),(961,8670956114024571551858),(962,6936818044912748806259),(964,1058472920119394418),(966,1058473471284396146),(969,986399381686542483),(971,3449143),(972,8671010163816297185394),(975,118208171532426),(976,986406526632845457),(977,3481903),(978,12617969311018801094687),(979,67133519155187911042231414372339908647),(983,3416445),(984,842261101920067731),(988,102815008776326),(990,1062978718233223343),(993,986406526632845459),(995,196819494158374),(997,116560246309013),(999,119857236664347),(1004,14631010397),(1015,788217906391621767),(1016,8486484158686758821927),(1018,986376289995923603),(1019,17833685210871661313736710),(1020,1918659564040838266886),(1021,711653962940539014),(1022,968376734960574611),(1025,203417369329714),(1030,990912328639144095),(1034,13208332681418425950255),(1036,842274297200484497),(1037,129207784136843),(1040,88521356812343),(1044,1053962720066658451),(1047,3416427),(1051,208914390679612),(1055,120410617782426),(1063,65893947393870761792094364),(1069,102815948423322),(1082,71032767710572707816292511),(1106,196819494387782),(1113,986403780672577675),(1114,11585037196439035723823),(1117,1612380482799722594),(1135,972895731106177177),(1136,208914927673436),(1146,1040449725516685447),(1150,127008761258150),(1151,1040450275608019079),(1158,129205167038618),(1159,24696913997),(1165,8560329705972183711912),(1166,842274846889312426),(1194,116009685147786),(1195,648596970684858415),(1196,1058448728716075162),(1199,96218408689806),(1205,1842004685268148230),(1206,102816485294234),(1212,124807925784691),(1218,70427603630808318149271692),(1220,1040428282691272873),(1222,103366643761299),(1223,12416549017),(1227,206715971493944),(1234,98416425255046),(1249,1058449279075877039),(1251,11437499272096421175334),(1255,102816082641057),(1257,968361891486474387),(1259,1917037),(1265,986391685037899935),(1268,846779545021571226),(1280,115459191160925),(1281,15638077608),(1283,13208337187767973240879),(1284,14362542169),(1295,127008760987814),(1311,127005338452137),(1312,8080516174183870578843),(1314,113643307179340436815118376),(1321,14630608971),(1330,10603585551),(1346,6288294709540321106910483858055195),(1348,129207784399023),(1352,224853953536044),(1356,101166882226237),(1361,12550660253),(1362,1751932692720738310),(1372,17833574498879822037737478),(1394,53198971783200660266270860),(1399,102814874558598),(1401,55616823422429918951276689),(1418,842274296999182481),(1440,986376289995858059)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2570941 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0xb8450f85250165 0xd4c01a8215027a 0x8b43cb86ab0bde 0x7ac17a824f01de) (w 0x1c8c0338715020e 0x1c34000871d002e 0x19fc3d340918122 0x5a44b582610bc2)) (q (w 0x130445a838906fe 0x17bc12786ab05ea 0xdb2054c21d01de 0x27c05482b5039a) (w 0x3bc2f7862703d6 0xbd4083822d06a6 0x1c8c1278797006a 0x27e0338715002e))) (q (q (w 0xf2054c3530779 0x8744b5867f0a56 0x189c39681cd06aa 0xd0c128882f01de) (w 0x1c8c06f85ed020e 0x1c340488537002e 0xf603380010e2a 0x8540ee837d0371)) (q (w 0xa5421083dd11fa 0x1e5c0838159039a 0x1c8c0778627049e 0x1c340838343002e) (w 0x1c8c06f85ed0a5e 0x40428715002e 0xf60338091007a 0x37c2f6806f0685)))) (q (q (q (w 0x1c8c0338715020e 0xf43868001002e 0xd4c10a813c807b 0x93c3cb822d03ba) (w 0x2a62059c0ef0bde 0x12c01e40bf86a6 0x1e940a88a088193 0x1e2423a80d901a6)) (q (w 0x7740e982ed06a6 0x37c127866b0f2e 0x1d743cc8009042a 0x3242978111010e) (w 0x1c5408381eb007a 0x400b872300ce 0xd2000c71d0122 0x1c8c38a809f043e))) (q (q (w 0x1c3201ec067002e 0xb543fb409184b2 0x244007409f85ae 0x127c24040918096) (w 0xd2064c59d0b32 0x93c3cb83eb0eb2 0xd6083851f00fa 0x1f1a065c0010e55)) (q (w 0x40c11081df0022 0x271a008c24f0d0a 0x2a942ee83530436 0x2341cc839d07a6) (w 0x18d41bf82e5040e 0x19a420a825f00fe 0x57c37a8159052a 0x14cc033871505ea))))) (q (q (q (q (w 0x37c32e85ed00da 0x3bc2f7824f0f2e 0xeb42b5806080db 0x1df42f384dd01da) (w 0x18603381c90242 0x854030805b0e45 0x25ac33f852d0a76 0x1a14036873f0022)) (q (w 0x1c5403786f5049e 0x2442af800100ce 0x32c0b8815f02b2 0x10c14880788023) (w 0x3426083eb01fe 0x149408c84d0801b 0x6d40068121091a 0x17b434280ed0e46))) (q (q (w 0x37c1278263020e 0x403387150e56 0x4404882af0abe 0x6d4006800e8087) (w 0xabc13180df0bda 0x3600880910abe 0x19fc4af852d1175 0x29c14280330dbe)) (q (w 0x6d403e824f0d0a 0x19c38a80df0bda 0x3439587250e7e 0x2442af80010086) (w 0xd5c3fc400d8022 0x12a44e382610486 0x324294821f066e 0x7444b5867f0cc2)))) (q (q (q (w 0x1aac2af816d02d2 0x1abc083810309ce 0x93c3cb82f50122 0x1c34175800d0e1a) (w 0x6b41e94011801a 0xd4c10484a905a6 0x1b740e886c904be 0x18e40ee8a85138e)) (q (w 0x19c0b887490fe2 0x189c12787970e1a 0xbd4000853301de 0x1c34048801105d6) (w 0x27c1df4011801a 0x28c357403386fa 0x2ae2021c2eb02b2 0x98416b81d906ae))) (q (q (w 0x40c19b84a906fa 0x1d24127879703a2 0x5c403380010fe2 0x774047803280b7) (w 0x1d243f8805b03be 0x1e5c033817102da 0x40778627049e 0x1c34008804305d6)) (q (w 0x360338715001a 0x4610f80a5066d 0x1fa019c10701e1 0x5641728295082a) (w 0xf438680350166 0x41c0f5853305ea 0x37c32e87150e46 0x19c00b824f0f2e)))))) (q (q (q (q (q (w 0xbc1f3830a8087 0x139c2af80170e46 0x1b7c17280b2805f 0x41c1f385d700c6) (w 0x7ac01780df0cba 0x1cac27387150e46 0x19c00b824f0d0a 0x41c0e68010805f)) (q (w 0x1c3419680170e46 0x93c3cb8043005e 0x404881c90e56 0x1c5400b8723020e) (w 0xd2008c067001a 0x1c8c01e870d00de 0x93c3cb80110e2a 0xbe033800d002e))) (q (q (w 0x85425e80bf03a5 0x1e5c16682cf04be 0x2b42c74035849e 0xb4c172873f0dbe) (w 0x1a6c38a81eb006a 0xd603e80670282 0x1d413082450fed 0x27c17981d30512)) (q (w 0xd64310808f0116 0x1e5c34280350e1a 0x1bc127802f0a3e 0x2442af80110e56) (w 0x5c39181070002 0x1c74033800d0e2a 0xa3c16b86288003 0x31c19b84a905f6)))) (q (q (q (w 0x1784137400d839a 0xcdc2548047051e 0x4607f810303a2 0x22017c0010e01) (w 0x1c8a01ac7c30c76 0xa4c3768a4511be 0x134c1ab835b06ba 0x9d42e184750936)) (q (w 0xbd439f85ad1006 0x1b04355871d0e56 0x504127869b0d66 0x63c152403d805e) (w 0x11e40d82a48087 0x2202dc09d12bd 0x18603383f706d6 0x18e3e186b90011))) (q (q (w 0x178437a816307d1 0x1fd4004800b0d5a 0x1c8c11d847f0dda 0x14a4021867d00c6) (w 0x16b440185990a4a 0x1c7417a824f0d56 0x14dc2af80010e02 0x2a44035400b807a)) (q (w 0x11d439185290cfe 0x200c0288599073a 0xbd429b85ad05ee 0x93c35580ef0c6e) (w 0xf42af871d0e4a 0x275c057400b8016 0x1c3413385c10af2 0x1b04355871d0096))))) (q (q (q (q (w 0x2c3968141049e 0x1fbc3fa80088017 0x76c38686ed07ee 0xf639183e7140e) (w 0xb4c39b80b10069 0xf43d086b5058e 0xa6438640358e56 0x7e44e986df00c2)) (q (w 0x11415b403d8d76 0x2435a862d018a 0x1fbc02d867d0cfe 0x1bb410a852d07ee) (w 0x76c3e388a50e1a 0xf439183e7140e 0x1cac39f890f006a 0x1974335869b0d0a))) (q (q (w 0x19c06f8141049e 0xd6017800b0abe 0xf6201845703cd 0x78c4d289550f11) (w 0x240b287110f32 0xf62978047007a 0x2e017800b006a 0x184201ac1970e19)) (q (w 0x1bd40f285ef02b2 0x24356809901de 0x15e438e88291682 0x1c3414582670dbe) (w 0x4380871d0096 0x19c38a800b0e5a 0x200c23a8a008017 0x1aac1f4815905ba)))) (q (q (q (w 0x1c7437a82f5049e 0xbe005802f03f6 0x1c941fb879f0a29 0x282403981670e1a) (w 0xa5c31b868509a6 0x19c39580ef049e 0x7ec37a81ff0e3a 0x10e00087011042)) (q (w 0x282423a80fd05f1 0x21422c868d0e46 0x37c0b3866b0e4a 0x1c7403380430a5e) (w 0x7ec37a81ff0dda 0xbc00580010e02 0x1c041008034805f 0xbc025800b0002))) (q (q (w 0x2e172870c8003 0x1c32017c27d0e19 0x89c38640358466 0x116050870c8087) (w 0xa1a023c2c90e19 0xb44386404b855e 0x186170870c80b7 0x1cda031c2e30e19)) (q (w 0xabc48d406b855e 0x1be3de870c80db 0x1c32039c76b0e19 0x10ac38640759312) (w 0x1fe3b0870c80f3 0x1c32042c91d0e19 0x273c386408b9482 0x23e1578698811b))))))) (q (q (q (q (q (q (w 0x1c32048c2af03dd 0x1a9c386409d92b2 0x2864e1870c813f 0x91a051c2af0c25) (w 0x1d0c38640a5855e 0x2b6544870c814f 0x1c32057c10b0e19 0xfdc386401f803e)) (q (w 0x2ce29e870c8163 0x1c3205fc2350e19 0x28fc38640218042 0x2e615780b8818b) (w 0x3a063c0170e45 0xf7c02f40018002 0x11a4044870880bf 0x3260fe85c88113))) (q (q (w 0x10443c6824d00d9 0x17c0ed40cb8a5e 0x3bc31b835d009a 0x2026c0df0cd6) (w 0x14cc056405f86ea 0x109c3c140ad8002 0x22c02180a7013a 0x1d1c1098061008e)) (q (w 0x2b4000802f0072 0x11e21980008087 0x2021c043012d 0x9e40004061874a) (w 0x27614080008117 0x2017c02f0001 0x65400040ad8cbe 0x33e0c98000819b)))) (q (q (q (w 0x2069c1870001 0x63400040d58322 0x3760bd800081b7 0x2070c1890001) (w 0xe4400040e38752 0x3a61ca800081cb 0x2075c3930001 0xec00040f3872e)) (q (w 0x3e61d380008077 0x207dc30d0001 0x1ec4000410584ee 0x4363dc80008217) (w 0x2088c8750001 0x1bc0004113921a 0x4564c6800080df 0x208cc3c10001))) (q (q (w 0x14e4000411b9166 0x1ce03980008243 0x2092c9e30001 0x424000412793d2) (w 0x4ae3b680008213 0x2098c85b0001 0x1fc000407980f2 0x4ce3fe800080ff)) (q (w 0x209ac3290001 0x213c000413782ba 0x4ee3c980008273 0x2042c0850001) (w 0x198c000408d811a 0x4fe40c8000827b 0x20a1cb150001 0x2bbc000409b8136))))) (q (q (q (q (w 0x51e5518000828b 0x2047c08f0001 0x1e1400041498bee 0x54640680008297) (w 0x204fc09f0001 0x284000415d8b06 0xfe01f80008143 0x20afc6490001)) (q (w 0x159c00040398072 0x59e3b4800082c7 0x20b4c6510001 0x1c6c000416b8c8e) (w 0x5c63a3800082db 0x2053c0a70001 0x171c00040af815e 0x7e00f800082ef))) (q (q (w 0x20bcc4a50001 0x344000417b92da 0x2fe05f800081a3 0x2010c0210001) (w 0x154000406580ca 0x17602e800080ab 0x42000c3bb0001 0x17c006401180be)) (q (w 0xe0c3aa8008801b 0x1af4112405f891a 0x1dd4246805f0b76 0xbc2bc417d864e) (w 0x1f3c0da417f84be 0x25c02a807d02ba 0x135452285cc8303 0x5cc15b83570b7e)))) (q (q (q (w 0x6040638107077a 0x3a4079839905da 0x18dc35986c102fe 0x1cac07781410ebe) (w 0x3ce02187150e02 0x5320b9c81b00f1 0x7e017801f026a 0x14ec03e821500fd)) (q (w 0x96c3af8753036a 0x25c0b9852501de 0x4d639f872b02b2 0x31c05a80410091) (w 0x1c043958725026a 0x10602180f302b2 0x14cc0b9807300f1 0x10603380408087))) (q (q (w 0x14cc04b80d5013d 0x11ec09640498082 0x1c9439683e7023e 0x67435587150e56) (w 0x1240218723049e 0x152021c041017e 0x12605880a7008a 0x3840048045015d)) (q (w 0x10c02080b10092 0x1c12020c067012e 0x1ca2021c703067a 0x1fa022c727067a) (w 0x1cc2009c013002a 0x5602285ff0572 0xcfa022c1310425 0x1c9438a847b020e)))))) (q (q (q (q (q (w 0xbc04b40498e46 0x15601c8212805f 0xbc02080c502f6 0x124c040813c80e7) (w 0x6d403e802480f3 0x37c13185ed01da 0x3340678008804b 0x94380408180e6)) (q (w 0xd4009805b003a 0x1cc0ac80410102 0x1fec01f4081805e 0x84a01fc07500c6) (w 0xfc031c03900c2 0x1d60208073005e 0x3b426880f703ed 0x2c046870104c6))) (q (q (w 0x25e42c383db0932 0x844192807f00de 0x4540a481690272 0x1d4050814b01ca) (w 0x5640208145007e 0x1cc0408173005e 0x1bfc2d68050807f 0x38c07282ed004a)) (q (w 0x16c00e83b90e46 0xfc01a81990026 0x1cc0ac80410102 0x7a00ec097005e) (w 0x7c40ba81450026 0xf4c072800b064a 0xe4109808500c6 0x1cc0f58041018a)))) (q (q (q (w 0x2e04b801d005e 0x104062817100a9 0x2e033802f0016 0x56a009c7cf0155) (w 0x7637f86ef0a0a 0x10401d80b30011 0x7e00580e101b6 0x7c0108065012d)) (q (w 0x2e005804100e6 0x1cac38a8a65066d 0x46200fc25f0016 0x2bca010c01f0a66) (w 0x1ca2012c3710412 0xe640af82ff0792 0x840ae814b02ce 0x6d200fc01f0016))) (q (q (w 0x37c2f681df0022 0xf52017c0930023 0x19f42aa849d0872 0x14a42c6858b0566) (w 0x1a42cc82d50afe 0x50434d85ad1006 0xd612786ab0f2e 0xbb43808317005e)) (q (w 0x2c00f806101d6 0xd7c1b1402f8abe 0x126c149857d0afe 0x200c4cb8275006e) (w 0x97c17685ad0aa2 0xc5c030817b01d6 0x50436086b30d36 0x93c355825b0f46))))) (q (q (q (q (w 0x2c00f802f0e2e 0xde19e872c805f 0xdc01cc25f02f5 0x105427d8350806f) (w 0x15dc12d86930aca 0x1b0439888e109fe 0xbc01b80390282 0x1e8c0d5402f803e)) (q (w 0x41c00a403784b6 0x5ec12f80910086 0x31c00b801f0422 0x37c335802f0e2a) (w 0xe1c00ac00b0042 0x77a00fc7010016 0xbe3918021820e 0x123c090809d0011))) (q (q (w 0xd201cc8ff099a 0x134c10c83570672 0x6d40ac8039006b 0x3bc0ef875f01da) (w 0xbc005855f0a6e 0xb2c392402f803e 0x19741a4866508ce 0x13341ef847501be)) (q (w 0x3b42af8035099e 0x1c8c0ef810301fe 0x14dc01781df020e 0x24c380801f0016) (w 0x200a017c7010016 0x97c23a81b90676 0x57c0388121107e 0x93c35580ef0c4e)))) (q (q (q (w 0x3d437680ed0016 0xc242808076806b 0x294c39288e104d2 0x197401a872d0af2) (w 0x40c07f81410d82 0x17b40da815903be 0x1484391800b01be 0x7c04980df0bda)) (q (w 0x1c54380802f0016 0x4ec27e401f80ce 0x143c10a88fd0ad6 0x38c17680d103ba) (w 0x7ac0698177008e 0xd0a017c715002e 0xbc01ac6f5034e 0x37c2f68715020e))) (q (q (w 0x50436080ef0c6e 0xbe005801f018e 0x5bc26a83010d89 0x1c1c2d680f10202) (w 0x1c5408380490e4a 0x37c339866b0bda 0xbc01cc017018e 0x242017c00b003e)) (q (w 0x34c0238497020a 0x41c00b803502be 0x1b0406f85ed0e2a 0x7c063802f0282) (w 0x2c00f80390016 0x1c5401980c6805f 0xbc00a81590016 0x563808067003e)))))))) (q (q (q (q (q (q (w 0x7940f1801912ad 0x6e1f8801a803f 0x2c4ab89a503d1 0x7a406481e4805f) (w 0x4740f44033812a 0x58c00589570012 0x255c0844035802a 0x22003c0070136)) (q (w 0xa201cc01502c6 0x6a014c7231412 0x6e09180e101aa 0x5401a82010265) (w 0x30a01ac0670072 0xfcc23789850a8e 0x1ec28b82e907b2 0x20fc0a881110426))) (q (q (w 0x49c06c80d700c2 0x51c089820103c6 0x9ea01dc00b000e 0x3ac0f083991402) (w 0x58c01d802f12ae 0x1c01a8029028e 0x2c00a80670072 0x2c0338082805f)) (q (w 0x1c01a802f0e46 0x19c00a800b0072 0x1a6c03585e8805f 0xe635a80358282) (w 0x2402b81e50402 0xbc39680150242 0x804000403b8016 0x1cb400580390003)))) (q (q (q (w 0x29201fc015005e 0x10607786270c42 0xec003815f0051 0x54005802f007e) (w 0x1ac01b400780ce 0x1f40b3825f017a 0x2c002812303d2 0x160338015000e)) (q (w 0xa6100809903c9 0x282438a82c10dd9 0x7fc00280670e46 0x1c0018029003e) (w 0x434002c0150016 0x8041464007802a 0x6c020800a803f 0x1c00f8067000a))) (q (q (w 0x55c3924007802a 0x37400387230fb2 0x54002815901aa 0x4943bc838c800b) (w 0xe840c5400781aa 0x2c1b086ec802b 0x6e38080670e2a 0x1740b281290011)) (q (w 0x4020401f800a 0x6c005801f00ce 0xa602686ec803f 0xbe00f8a090e46) (w 0x5637680150e55 0x2c00f8723005e 0xbe0828130803f 0x12341cc8a01106d))))) (q (q (q (q (w 0x1e39680d5000e 0x1c9400080890dbd 0x1b0400d8147000e 0x1cb412d865b0282) (w 0x1e00f80050016 0x1bb407e835d009d 0x1c5048723000a 0x1401e4007801e)) (q (w 0x5c5048028801f 0x19c0038715018e 0x1c54063800b002a 0x2b2003c067000e) (w 0x12342868129026e 0x145200ac0050a5e 0x123409b8007075a 0x5ac004401b800a))) (q (q (w 0x7e002852f0252 0x2e4014ca030181 0x8240aa8371079a 0x2c00280cb000e) (w 0x56415e403780ce 0x263c14f8113082a 0x1c0aa870b06e2 0x1a0c03380cb0e02)) (q (w 0x14bc2018457006e 0x1f2a01dc00b000a 0xccc2d185a10916 0x1410283cf02a6) (w 0x22c023403d800e 0x55401d898f02ea 0x115c01b86b5007a 0x2404380cb0806)))) (q (q (q (w 0x14bc02e80150c62 0x1403380070016 0x84c1e38ae4802b 0x3a4098805900a6) (w 0x3343bc811b02da 0x1424688f50012 0x1c104800b02be 0x3340b682128077)) (q (w 0x38c256403d800a 0x263c3508031004a 0x3340b6802f007a 0x19c002812f0012) (w 0x2ea012c0070412 0x4c42cf829d08ae 0x2c002808f085a 0x1c01580030412))) (q (q (w 0x11c223402f85ce 0x84c025845705d2 0x23c216802f0b3e 0x824002800b02da) (w 0xbe003802b0006 0xc617683bd0e01 0x14942b1825f01ca 0x93c3cb85770e2a)) (q (w 0x1c8c3968251105e 0x3e400a803b00ce 0x1c104814306a6 0x115c014806c807b) (w 0x82410682e7007a 0xec03380250056 0x1c005801502be 0x111c08380b68053)))))) (q (q (q (q (q (w 0x5c410982e90e02 0x37c2f680290096 0xbc0ac80d30e2a 0x1c8c01280030056) (w 0x19c00382090076 0x2c00a815f000a 0x1cb401a800a8053 0x54014802f8d6a)) (q (w 0x1d141b4864e802b 0x2400d875b0056 0x142468023026e 0xa60038209002a) (w 0x1407d80790255 0x554206855a806b 0x2c051801904ba 0x111a00cc067000e))) (q (q (w 0x84c1748019027e 0x824001802b131e 0xd40124003800e 0x44c0b680198006) (w 0xed426d402b800a 0x3bc1168637006b 0x22c1a980e505da 0x82400580f90286)) (q (w 0xee0338715000e 0xf4c12f82d30655 0xc313806102e2 0xec01280ef131e) (w 0x2c002802b019e 0x1c8c00a80070412 0xd4c01840298052 0x18dc07c814301d6)))) (q (q (q (w 0x5f4391871501de 0x82401480050a62 0x640338015000e 0x54298817d02da) (w 0x660338029000a 0xd4c17680350389 0x2c10881430ee6 0x19c0038209000a)) (q (w 0xc02581708057 0x6406680250056 0x57c38a80ef0c6e 0x14c40be87230016) (w 0x19c0148005002a 0x12fc34588148007 0x20fc268815907be 0x87c3a28525022e))) (q (q (w 0x1cac00d805f0012 0x1c542468023026e 0x1a0c0038005002e 0x19c00a800b0006) (w 0x5c25d8722802f 0x19c00a800b0006 0x54001802e802b 0x100c22b80368007)) (q (w 0x5e400f8009010e 0x56002852f00ba 0x2c008c0110e55 0x1c042af800b0126) (w 0x5e03380150e2a 0x1c9408381610659 0xc640064019818e 0x1cfc1ac851f0bd6))))) (q (q (q (q (w 0x2c08380930e56 0x19c38a80c7000a 0x3600a80170e02 0x2c34180210e29) (w 0x7c3918701001a 0x56033800500ba 0x9c0a780e70d19 0x100c00a81eb02ea)) (q (w 0x5e400f8009010e 0x2c297805d0196 0xc0338007000a 0x19c0204015801a) (w 0x157c00840178016 0x3438a87010d06 0x46033800b002a 0x5400884bb018d))) (q (q (w 0x36005800d00ce 0x3438087d90025 0x5c402240118006 0x15e4175825f02b2) (w 0x2c00880e30d42 0x343808007000a 0x6400e40118006 0x1f6441b86f5034a)) (q (w 0x37c33987150e5a 0x19c00882510f5e 0xe001800d0016 0x84c17680a90285) (w 0x824002816d01d6 0x41c01680070d42 0x37c2f68715018e 0x19c00880ef0c6e)))) (q (q (w 0x1c0400180e30016 0x3401c872c8007 0xca001c0030016 0x43c000800901b6) (w 0x1c0ff810b00ce 0x1601780018006 0x4002800f002d 0x3800303fe)) (w 0x0 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1.H1 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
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
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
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
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  intro h39 h48 h55 h56 h59 h61 h95 h96 h128
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u120 := (R u56 Z2859 56)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u126 := (R u128 (R u127 (R u96 Z3294 96) 127) 128)
  have u124 := (R u128 (R u127 (R u96 Z3297 96) 127) 128)
  have u112 := (R u128 (R u127 (R u96 Z3300 96) 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3999 u48 48) u112 112)
  have u81 := (R (R Z4000 u48 48) u112 112)
  have u33 := (R (R Z4085 u48 48) u112 112)
  have u97 := (R (R Z4086 u48 48) u112 112)
  have u50 := (R (R Z4133 u48 48) u112 112)
  have u114 := (R (R Z4134 u48 48) u112 112)
  have u60 := (R (R (R Z4139 u48 48) u112 112) u124 124)
  have u62 := (R (R (R Z4140 u48 48) u112 112) u126 126)
  have good : Claims4 f s2570941 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u96 Z811 96),(R u98 Z1827 98),Z3465⟩,⟨Z305,Z1069,(R Z2086 u33 33),Z3784⟩,⟨Z525,Z1265,(R u62 Z2335 62),(R (R Z3972 u48 48) u112 112)⟩,⟨Z651,(R Z1470 u61 61),Z2789,Z651⟩⟩,⟨⟨(R u65 Z129 65),Z937,Z1886,Z3539⟩,⟨Z343,(R u82 Z1113 82),(R u98 Z2145 98),Z3830⟩,⟨Z555,(R u82 Z1316 82),(R u63 Z2401 63),Z4060⟩,⟨Z670,(R u62 Z1519 62),(R (R Z2959 u123 123) u125 125),Z670⟩⟩,⟨⟨(R u1 Z205 1),(R u18 Z972 18),(R u98 Z1938 98),Z3594⟩,⟨Z404,Z1158,(R Z2196 u59 59),Z3873⟩,⟨Z600,(R Z1366 u59 59),Z2636,Z600⟩,⟨Z720,(R u96 Z1644 96),(R (R u60 (R Z3092 u59 59) 60) u64 64),Z720⟩⟩,⟨⟨Z244,Z1025,(R (R u39 Z1984 39) u55 55),Z3706⟩,⟨Z459,(R u96 Z1213 96),Z2258,Z3912⟩,⟨Z622,(R u60 Z1414 60),(R (R Z2721 u55 55) u61 61),Z622⟩,⟨Z761,(R u39 Z1751 39),Z3325,Z761⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u96 Z820 96),(R u98 Z1837 98),Z3488⟩,⟨(R u39 Z310 39),(R Z1074 u81 81),Z2094,Z3791⟩,⟨Z539,Z1274,(R u62 Z2349 62),Z4017⟩,⟨Z656,Z1479,(R (R u56 (R Z2880 u55 55) 56) u64 64),Z656⟩⟩,⟨⟨Z146,Z950,(R (R Z1899 u97 97) u103 103),Z3553⟩,⟨(R Z351 u103 103),(R u82 Z1120 82),(R u98 Z2154 98),Z3835⟩,⟨Z559,(R u82 Z1325 82),(R (R (R Z2511 u17 17) u33 33) u50 50),Z4128⟩,⟨Z677,(R u96 Z1529 96),(R (R Z2964 u123 123) u125 125),Z677⟩⟩,⟨⟨(R u1 Z212 1),(R u82 Z997 82),(R u98 Z1948 98),Z3620⟩,⟨(R u1 Z424 1),(R (R Z1177 u95 95) u119 119),(R (R Z2217 u111 111) u123 123),Z3880⟩,⟨Z607,Z1381,(R Z2644 u123 123),Z607⟩,⟨Z724,(R u128 (R u96 Z1648 96) 128),(R u62 Z3195 62),Z724⟩⟩,⟨⟨Z275,Z1039,(R u56 (R u39 Z2021 39) 56),Z3721⟩,⟨(R Z509 u66 66),(R u96 Z1225 96),Z2281,Z3929⟩,⟨Z630,(R u96 Z1425 96),Z2733,Z630⟩,⟨(R (R Z776 u95 95) u111 111),(R u39 Z1764 39),Z3333,(R (R Z776 u95 95) u111 111)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u82 Z910 82),(R u98 Z1841 98),Z3495⟩,⟨(R u39 Z318 39),(R u18 Z1081 18),Z2106,Z3805⟩,⟨Z544,(R Z1285 u81 81),(R (R Z2376 u112 112) u126 126),Z4039⟩,⟨Z660,(R (R Z1495 u95 95) u125 125),Z2912,Z660⟩⟩,⟨⟨Z184,Z961,(R u34 Z1906 34),Z3574⟩,⟨Z377,Z1130,(R u98 Z2161 98),Z3854⟩,⟨Z565,(R u82 Z1332 82),(R (R (R Z2537 u81 81) u97 97) u114 114),Z4153⟩,⟨Z703,(R u96 Z1540 96),(R u62 Z2971 62),Z703⟩⟩,⟨⟨(R u65 Z226 65),(R u82 Z1007 82),(R u39 Z1962 39),Z3641⟩,⟨(R u65 Z440 65),(R (R Z1181 u95 95) u119 119),(R (R Z2222 u111 111) u123 123),Z3884⟩,⟨Z614,(R (R Z1393 u95 95) u123 123),(R u60 (R u56 Z2652 56) 60),Z614⟩,⟨Z735,(R u128 (R u96 Z1652 96) 128),(R (R u62 (R Z3201 u61 61) 62) u64 64),Z735⟩⟩,⟨⟨Z287,Z1051,(R (R (R Z2061 u103 103) u112 112) u120 120),Z3738⟩,⟨Z516,Z1242,(R Z2300 u61 61),Z3945⟩,⟨Z634,(R u96 Z1437 96),(R (R Z2750 u119 119) u125 125),Z634⟩,⟨Z782,Z1792,Z3341,Z782⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z924,(R u39 Z1866 39),Z3524⟩,⟨Z331,(R u82 Z1103 82),(R Z2115 u97 97),Z3823⟩,⟨Z548,(R u18 Z1290 18),(R u63 Z2394 63),Z4045⟩,⟨Z666,Z1500,(R (R Z2934 u59 59) u61 61),Z666⟩⟩,⟨⟨(R Z190 u66 66),(R Z966 u81 81),(R u34 Z1916 34),Z3582⟩,⟨Z398,(R Z1153 u55 55),Z2174,Z3861⟩,⟨Z593,Z1344,(R (R Z2615 u55 55) u59 59),Z593⟩,⟨Z715,(R u63 Z1569 63),(R (R (R Z3012 u114 114) u124 124) u126 126),Z715⟩⟩,⟨⟨(R u65 Z233 65),(R u82 Z1011 82),(R u39 Z1976 39),Z3683⟩,⟨(R u65 Z447 65),(R u56 Z1192 56),(R u60 Z2233 60),Z3901⟩,⟨Z618,Z1402,Z2683,Z618⟩,⟨Z750,(R u98 Z1736 98),Z3318,Z750⟩⟩,⟨⟨(R Z296 u66 66),Z1058,Z2067,Z3763⟩,⟨Z520,(R Z1259 u17 17),(R (R Z2325 u111 111) u125 125),Z3964⟩,⟨Z646,Z1453,(R u56 Z2757 56),Z646⟩,⟨Z805,(R u34 Z1810 34),Z3399,Z805⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z814,(R u98 Z1828 98),Z3467⟩,⟨(R u39 Z307 39),(R Z1070 u81 81),(R Z2089 u33 33),Z3786⟩,⟨Z529,Z1267,(R u62 Z2337 62),Z3975⟩,⟨Z652,(R Z1471 u61 61),(R (R (R Z2800 u114 114) u120 120) u126 126),Z652⟩⟩,⟨⟨(R u65 Z130 65),(R Z940 u17 17),Z1887,Z3540⟩,⟨(R Z348 u103 103),(R u82 Z1114 82),(R u98 Z2148 98),Z3831⟩,⟨Z556,(R u82 Z1319 82),(R u63 (R u39 Z2402 39) 63),(R (R Z4115 u48 48) u112 112)⟩,⟨Z671,(R u62 Z1520 62),(R (R Z2960 u123 123) u125 125),Z671⟩⟩,⟨⟨(R u1 Z206 1),(R u18 Z981 18),(R u98 Z1942 98),Z3595⟩,⟨Z405,Z1161,Z2200,Z3874⟩,⟨Z601,(R Z1367 u59 59),(R (R Z2641 u119 119) u123 123),Z601⟩,⟨Z721,(R u128 (R u96 Z1645 96) 128),(R (R u60 (R Z3093 u59 59) 60) u64 64),Z721⟩⟩,⟨⟨Z247,Z1032,Z2011,Z3716⟩,⟨Z486,Z1214,(R (R Z2270 u112 112) u124 124),Z3913⟩,⟨Z626,(R Z1415 u32 32),(R (R Z2722 u55 55) u61 61),Z626⟩,⟨(R (R Z773 u95 95) u111 111),(R u39 Z1752 39),Z3327,(R (R Z773 u95 95) u111 111)⟩⟩⟩,⟨⟨⟨Z88,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u98 Z1838 98),Z3489⟩,⟨Z314,(R Z1075 u81 81),Z2096,Z3792⟩,⟨Z541,Z1277,(R Z2351 u48 48),Z4018⟩,⟨Z657,Z1481,(R (R u56 (R Z2881 u55 55) 56) u64 64),Z657⟩⟩,⟨⟨Z172,Z951,(R (R Z1900 u97 97) u103 103),Z3559⟩,⟨Z353,(R u82 Z1121 82),(R u98 Z2157 98),Z3837⟩,⟨Z560,(R u82 Z1328 82),(R (R (R Z2512 u17 17) u33 33) u50 50),(R (R Z4135 u48 48) u112 112)⟩,⟨Z681,Z1532,Z2965,Z681⟩⟩,⟨⟨(R u1 Z213 1),(R u82 Z998 82),(R u98 Z1949 98),Z3632⟩,⟨(R u1 Z426 1),(R Z1178 u119 119),(R Z2218 u111 111),Z3881⟩,⟨Z611,(R (R Z1389 u95 95) u123 123),(R (R Z2645 u119 119) u123 123),Z611⟩,⟨Z725,(R u96 Z1649 96),(R (R u62 (R Z3198 u61 61) 62) u64 64),Z725⟩⟩,⟨⟨Z276,(R Z1044 u17 17),(R u56 Z2027 56),Z3722⟩,⟨(R Z510 u66 66),(R Z1231 u120 120),Z2283,Z3930⟩,⟨Z631,(R u96 Z1426 96),Z2745,Z631⟩,⟨Z777,Z1766,Z3335,Z777⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z1850,Z3496⟩,⟨(R u39 Z320 39),(R u18 Z1087 18),Z2109,Z3806⟩,⟨Z545,(R Z1286 u81 81),(R (R Z2378 u112 112) u126 126),Z4040⟩,⟨Z663,(R (R Z1496 u95 95) u125 125),Z2920,Z663⟩⟩,⟨⟨Z185,Z962,(R u34 Z1910 34),Z3575⟩,⟨Z378,Z1132,(R u98 Z2163 98),Z3858⟩,⟨Z572,(R u82 Z1334 82),(R (R (R Z2538 u81 81) u97 97) u114 114),Z4155⟩,⟨Z704,(R Z1551 u126 126),(R u62 (R u60 Z2977 60) 62),Z704⟩⟩,⟨⟨(R u65 Z227 65),(R u82 Z1008 82),(R u39 Z1969 39),Z3658⟩,⟨(R u65 Z441 65),Z1182,Z2223,Z3885⟩,⟨Z615,Z1394,(R u60 Z2656 60),Z615⟩,⟨Z747,(R u96 (R Z1653 u95 95) 96),(R u63 Z3246 63),Z747⟩⟩,⟨⟨Z288,Z1052,(R (R (R Z2062 u103 103) u112 112) u120 120),Z3739⟩,⟨Z517,Z1247,(R Z2302 u61 61),Z3951⟩,⟨Z637,(R Z1444 u124 124),(R (R Z2752 u119 119) u125 125),Z637⟩,⟨Z788,(R (R Z1794 u97 97) u103 103),Z3378,Z788⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z926,(R u39 Z1867 39),Z3528⟩,⟨Z332,(R u82 Z1107 82),(R u34 Z2119 34),Z3826⟩,⟨Z550,(R u18 Z1299 18),(R u63 (R u39 Z2396 39) 63),Z4055⟩,⟨Z667,(R u62 Z1507 62),(R (R Z2935 u59 59) u61 61),Z667⟩⟩,⟨⟨(R Z191 u66 66),(R Z967 u81 81),(R u98 Z1932 98),Z3589⟩,⟨Z400,(R Z1154 u55 55),(R Z2191 u59 59),Z3862⟩,⟨Z594,Z1355,(R (R Z2616 u55 55) u59 59),Z594⟩,⟨Z716,(R u63 Z1571 63),(R (R (R Z3017 u114 114) u124 124) u126 126),Z716⟩⟩,⟨⟨(R u65 Z237 65),(R u82 Z1012 82),(R (R u39 Z1979 39) u55 55),Z3684⟩,⟨(R u65 Z449 65),(R u56 Z1198 56),(R u60 Z2239 60),Z3902⟩,⟨Z619,(R u60 Z1403 60),(R (R (R Z2694 u114 114) u120 120) u124 124),Z619⟩,⟨Z751,(R u98 Z1739 98),Z3319,Z751⟩⟩,⟨⟨(R Z298 u66 66),Z1063,Z2076,Z3765⟩,⟨Z521,(R Z1260 u17 17),(R (R Z2326 u111 111) u125 125),Z3965⟩,⟨Z647,Z1455,(R u62 Z2762 62),Z647⟩,⟨(R u96 Z806 96),(R u34 Z1811 34),Z3436,(R u96 Z806 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u96 Z815 96),(R u98 Z1829 98),Z3469⟩,⟨Z308,(R Z1071 u81 81),Z2091,Z3787⟩,⟨Z530,Z1268,(R u62 Z2339 62),Z3976⟩,⟨Z653,(R Z1473 u61 61),(R (R (R Z2801 u114 114) u120 120) u126 126),Z653⟩⟩,⟨⟨Z139,Z948,Z1888,Z3542⟩,⟨(R Z349 u103 103),(R u82 Z1115 82),(R u98 Z2151 98),Z3832⟩,⟨Z557,(R u82 Z1322 82),Z2488,(R (R Z4124 u48 48) u112 112)⟩,⟨Z674,(R u96 Z1527 96),(R (R Z2961 u123 123) u125 125),Z674⟩⟩,⟨⟨(R u1 Z207 1),(R u18 Z985 18),(R u98 Z1943 98),Z3596⟩,⟨Z406,Z1167,Z2205,Z3875⟩,⟨Z605,Z1369,(R (R Z2642 u119 119) u123 123),Z605⟩,⟨Z722,(R u96 Z1646 96),(R (R u60 (R Z3094 u59 59) 60) u64 64),Z722⟩⟩,⟨⟨Z249,Z1037,(R u56 (R u39 Z2014 39) 56),Z3718⟩,⟨Z497,(R u96 Z1216 96),(R (R Z2275 u112 112) u124 124),Z3919⟩,⟨Z627,(R u96 Z1421 96),(R (R Z2724 u55 55) u61 61),Z627⟩,⟨(R (R Z774 u95 95) u111 111),Z1754,Z3328,(R (R Z774 u95 95) u111 111)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u82 Z906 82),(R u98 Z1839 98),Z3491⟩,⟨(R u39 Z315 39),Z1076,Z2102,Z3801⟩,⟨Z542,Z1280,Z2362,(R (R Z4025 u48 48) u112 112)⟩,⟨Z658,Z1490,(R (R u56 (R Z2883 u55 55) 56) u64 64),Z658⟩⟩,⟨⟨Z175,Z952,(R (R Z1901 u97 97) u103 103),Z3566⟩,⟨Z362,Z1126,(R u98 Z2158 98),Z3839⟩,⟨Z562,(R u82 Z1329 82),(R (R (R Z2513 u17 17) u33 33) u50 50),(R (R Z4136 u48 48) u112 112)⟩,⟨Z691,Z1534,(R u62 (R u60 Z2966 60) 62),Z691⟩⟩,⟨⟨(R u65 Z221 65),(R u82 Z999 82),(R u98 Z1950 98),Z3635⟩,⟨(R u65 Z434 65),(R (R Z1179 u95 95) u119 119),(R (R Z2219 u111 111) u123 123),Z3882⟩,⟨Z612,(R (R Z1390 u95 95) u123 123),(R (R Z2646 u119 119) u123 123),Z612⟩,⟨Z726,(R u128 (R u96 Z1650 96) 128),(R (R u62 (R Z3199 u61 61) 62) u64 64),Z726⟩⟩,⟨⟨Z281,(R Z1046 u17 17),(R u56 Z2030 56),Z3733⟩,⟨Z512,Z1235,(R Z2297 u61 61),(R (R Z3931 u48 48) u112 112)⟩,⟨Z632,Z1428,(R (R Z2747 u119 119) u125 125),Z632⟩,⟨Z778,Z1780,Z3337,Z778⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z917,Z1852,Z3500⟩,⟨Z328,(R u18 Z1095 18),(R Z2112 u97 97),Z3808⟩,⟨Z546,(R Z1287 u81 81),(R (R Z2379 u112 112) u126 126),(R (R Z4041 u48 48) u112 112)⟩,⟨Z664,(R (R Z1497 u95 95) u125 125),Z2922,Z664⟩⟩,⟨⟨Z186,Z963,(R u34 Z1911 34),Z3577⟩,⟨Z385,Z1141,Z2170,Z3859⟩,⟨Z573,Z1337,(R (R (R Z2539 u81 81) u97 97) u114 114),Z573⟩,⟨Z713,(R u63 Z1566 63),(R u62 (R u60 Z2978 60) 62),Z713⟩⟩,⟨⟨(R u65 Z231 65),(R u82 Z1009 82),(R u39 Z1971 39),Z3665⟩,⟨(R u65 Z443 65),(R u56 Z1186 56),(R u60 Z2226 60),Z3886⟩,⟨Z616,Z1397,(R u60 (R u56 Z2664 56) 60),Z616⟩,⟨Z748,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63) u64 64),Z748⟩⟩,⟨⟨Z289,Z1053,Z2064,Z3745⟩,⟨Z518,Z1248,Z2320,(R (R Z3952 u48 48) u112 112)⟩,⟨Z638,Z1447,Z2753,Z638⟩,⟨(R (R Z803 u32 32) u48 48),(R (R Z1795 u97 97) u103 103),Z3392,(R (R Z803 u32 32) u48 48)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z934,Z1872,Z3536⟩,⟨Z334,(R u82 Z1108 82),(R u34 Z2122 34),Z3827⟩,⟨Z551,(R u18 Z1303 18),(R u63 Z2398 63),(R (R Z4056 u48 48) u112 112)⟩,⟨Z668,(R u62 Z1509 62),(R (R Z2938 u59 59) u61 61),Z668⟩⟩,⟨⟨(R Z193 u66 66),(R Z969 u81 81),(R u98 Z1936 98),Z3591⟩,⟨Z401,(R Z1155 u55 55),(R Z2193 u59 59),Z3866⟩,⟨Z595,(R Z1363 u59 59),(R (R Z2619 u55 55) u59 59),Z595⟩,⟨Z718,(R u63 Z1572 63),(R u60 Z3086 60),Z718⟩⟩,⟨⟨(R u65 Z238 65),Z1021,(R (R u39 Z1982 39) u55 55),Z3686⟩,⟨(R u65 Z450 65),(R u56 Z1201 56),(R u60 Z2243 60),Z3908⟩,⟨Z620,(R u60 Z1404 60),(R (R (R Z2699 u114 114) u120 120) u124 124),Z620⟩,⟨Z752,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3321,Z752⟩⟩,⟨⟨Z300,Z1064,Z2077,Z3773⟩,⟨Z522,Z1262,(R (R Z2328 u111 111) u125 125),Z3970⟩,⟨Z648,Z1464,(R u62 (R u56 Z2767 56) 62),Z648⟩,⟨Z808,Z1824,Z3462,Z808⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u96 Z817 96),(R u98 Z1836 98),Z3472⟩,⟨(R u39 Z309 39),(R Z1072 u81 81),Z2093,Z3789⟩,⟨Z531,Z1273,(R u62 Z2348 62),Z3978⟩,⟨Z654,Z1478,(R (R (R Z2805 u114 114) u120 120) u126 126),Z654⟩⟩,⟨⟨Z141,Z949,Z1898,Z3543⟩,⟨(R Z350 u103 103),(R u82 Z1119 82),(R u98 Z2152 98),Z3833⟩,⟨Z558,(R u82 Z1323 82),Z2499,Z4127⟩,⟨Z675,(R u96 Z1528 96),(R Z2962 u123 123),Z675⟩⟩,⟨⟨(R u1 Z211 1),(R u18 Z986 18),(R u98 Z1944 98),Z3613⟩,⟨(R u1 Z423 1),(R Z1176 u95 95),Z2211,Z3877⟩,⟨Z606,Z1370,(R Z2643 u119 119),Z606⟩,⟨Z723,(R u128 (R u96 Z1647 96) 128),(R (R u60 (R Z3096 u59 59) 60) u64 64),Z723⟩⟩,⟨⟨(R Z269 u2 2),Z1038,(R u56 (R u39 Z2017 39) 56),Z3719⟩,⟨Z498,(R u96 Z1222 96),Z2276,Z3923⟩,⟨Z628,Z1423,(R (R Z2726 u55 55) u61 61),Z628⟩,⟨(R (R Z775 u95 95) u111 111),(R u39 Z1763 39),Z3331,(R (R Z775 u95 95) u111 111)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u82 Z907 82),(R u98 Z1840 98),Z3493⟩,⟨Z317,(R u18 Z1077 18),Z2103,Z3803⟩,⟨Z543,(R Z1282 u81 81),Z2364,Z4034⟩,⟨Z659,(R Z1494 u95 95),(R (R u56 (R Z2884 u55 55) 56) u64 64),Z659⟩⟩,⟨⟨Z176,Z960,(R (R Z1904 u97 97) u103 103),Z3572⟩,⟨Z376,Z1129,(R u98 Z2160 98),Z3841⟩,⟨Z564,(R u82 Z1331 82),Z2525,(R (R Z4138 u48 48) u112 112)⟩,⟨Z701,(R u96 Z1538 96),(R u60 Z2969 60),Z701⟩⟩,⟨⟨(R u65 Z225 65),(R u82 Z1000 82),Z1955,Z3639⟩,⟨(R u65 Z437 65),(R (R Z1180 u95 95) u119 119),(R (R Z2221 u111 111) u123 123),Z3883⟩,⟨Z613,(R (R Z1392 u95 95) u123 123),Z2647,Z613⟩,⟨Z729,(R u128 (R u96 Z1651 96) 128),(R (R u62 (R Z3200 u61 61) 62) u64 64),Z729⟩⟩,⟨⟨Z282,(R Z1048 u17 17),(R (R (R Z2058 u103 103) u112 112) u120 120),Z3735⟩,⟨Z513,Z1236,(R Z2299 u61 61),Z3940⟩,⟨Z633,(R u96 Z1432 96),(R (R Z2748 u119 119) u125 125),Z633⟩,⟨Z779,Z1781,Z3339,Z779⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z922,(R u39 Z1854 39),Z3521⟩,⟨Z329,Z1100,(R Z2114 u97 97),Z3809⟩,⟨Z547,Z1288,(R (R Z2381 u112 112) u126 126),Z4044⟩,⟨Z665,(R (R Z1499 u95 95) u125 125),(R (R Z2933 u59 59) u61 61),Z665⟩⟩,⟨⟨Z187,(R Z964 u81 81),(R u34 Z1912 34),Z3579⟩,⟨Z391,(R Z1151 u55 55),Z2172,Z3860⟩,⟨Z586,Z1341,Z2594,Z586⟩,⟨Z714,(R u63 Z1568 63),Z3001,Z714⟩⟩,⟨⟨(R u65 Z232 65),(R u82 Z1010 82),(R u39 Z1973 39),Z3680⟩,⟨(R u65 Z446 65),(R u56 Z1189 56),(R u60 Z2231 60),Z3897⟩,⟨Z617,(R u60 Z1398 60),(R u60 (R u56 Z2665 56) 60),Z617⟩,⟨Z749,(R u98 Z1735 98),Z3317,Z749⟩⟩,⟨⟨Z293,Z1057,Z2065,Z3756⟩,⟨Z519,Z1254,(R (R Z2323 u111 111) u125 125),Z3963⟩,⟨Z645,Z1452,(R u62 (R u56 Z2755 56) 62),Z645⟩,⟨Z804,Z1799,Z3397,Z804⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z935,(R Z1877 u33 33),Z3538⟩,⟨Z340,(R u82 Z1109 82),(R u34 Z2125 34),Z3829⟩,⟨Z554,Z1311,(R u63 (R u39 Z2399 39) 63),Z4059⟩,⟨Z669,(R u62 Z1510 62),Z2958,Z669⟩⟩,⟨⟨Z194,Z970,(R u98 Z1937 98),Z3593⟩,⟨Z403,Z1156,(R Z2195 u59 59),Z3868⟩,⟨Z599,(R Z1364 u59 59),(R (R Z2620 u55 55) u59 59),Z599⟩,⟨Z719,(R u63 Z1573 63),(R u60 Z3087 60),Z719⟩⟩,⟨⟨(R u65 Z239 65),Z1023,(R (R u39 Z1983 39) u55 55),Z3688⟩,⟨(R u65 Z452 65),(R u96 Z1210 96),Z2253,(R (R Z3909 u48 48) u112 112)⟩,⟨Z621,(R u60 Z1410 60),Z2700,Z621⟩,⟨Z755,Z1746,Z3324,Z755⟩⟩,⟨⟨(R u39 Z304 39),Z1065,Z2080,Z3774⟩,⟨Z524,Z1264,Z2329,Z3971⟩,⟨Z650,(R Z1469 u61 61),(R u62 (R u56 Z2768 56) 62),Z650⟩,⟨(R u96 Z809 96),(R u98 Z1826 98),Z3464,(R u96 Z809 96)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
