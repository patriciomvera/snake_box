import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2387277 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 97318524493969) (lf 119311441764505) (lf 3449251)) (node (lf 97316511015053) (lf 66524816023605) (lf 127558852591782) (lf 126458870415456)) (node (lf 221203) (lf 106115490054304) (lf 13872496542763149099064) (lf 221203)) (node (lf 3825541159) (lf 6510207053) (lf 3359035) (lf 3825541159))) (node (node (lf 11208417415) (lf 1466419) (lf 9150562459341049888920) (lf 117657408552976)) (node (lf 14161191059) (lf 136901614280857) (lf 1117020816129196200) (lf 14161191059)) (node (lf 53328528777241) (lf 127007486189767) (lf 16443613405) (lf 53328528777241)) (node (lf 3154485291) (lf 712787) (lf 3162439) (lf 3154485291))) (node (node (lf 5033385995) (lf 12685058227) (lf 123709890928797) (lf 123155772080156)) (node (lf 47830433718279) (lf 4362575917) (lf 1974385) (lf 47830433718279)) (node (lf 123708011454617) (lf 13490512009) (lf 3260675) (lf 123708011454617)) (node (lf 15906250925) (lf 16443449557) (lf 3490145) (lf 15906250925))) (node (node (lf 1171471) (lf 11437260579116744491030) (lf 123709890961569) (lf 113261912113206)) (node (lf 48932092911641) (lf 4228309039) (lf 203417436438578) (lf 48932092911641)) (node (lf 56628003266567) (lf 761933) (lf 3309861) (lf 56628003266567)) (node (lf 26941189365777) (lf 118761685827734) (lf 3244397) (lf 26941189365777)))) (node (node (node (lf 9799024774) (lf 132503030849681) (lf 136903762043081) (lf 3416479)) (node (lf 97317584773261) (lf 66524279021593) (lf 66527500755017) (lf 136354877866086)) (node (lf 10403070090) (lf 1679561) (lf 136905641107641) (lf 10403070090)) (node (lf 89464347826477860678582280) (lf 7584096335) (lf 3522875) (lf 89464347826477860678582280))) (node (node (lf 84122371432583) (lf 417811) (lf 1558297154291384394) (lf 85772107743256)) (node (lf 12013756563) (lf 136901614182553) (lf 199018853187626) (lf 12013756563)) (node (lf 35736342700049) (lf 127008023109831) (lf 1056831) (lf 35736342700049)) (node (lf 352267) (lf 117661972979858) (lf 3408215) (lf 352267))) (node (node (lf 11476787339) (lf 12416622741) (lf 14832803997) (lf 1425454)) (node (lf 10256632912558071889926) (lf 106115557138589) (lf 7584161841) (lf 10256632912558071889926)) (node (lf 1008911880453030032) (lf 1044953874296258696) (lf 3449251) (lf 1008911880453030032)) (node (lf 11142112670088899674150) (lf 1761367) (lf 3424615) (lf 11142112670088899674150))) (node (node (lf 9961593089371192508422) (lf 101167352135846) (lf 15101264032) (lf 136351656640566)) (node (lf 101715631349911) (lf 35737953509409) (lf 8121131061) (lf 101715631349911)) (node (lf 10847144912192706764806) (lf 13758980237) (lf 3522857) (lf 10847144912192706764806)) (node (lf 35737416622097) (lf 53332287348809) (lf 3457393) (lf 35737416622097)))) (node (node (node (lf 4764852231) (lf 106114751733905) (lf 123709622493337) (lf 3441023)) (node (lf 792721505079361672) (lf 106115288719529) (lf 136905372803303) (lf 792721505079361672)) (node (lf 8117288054694580748428) (lf 1630279) (lf 136905573990584) (lf 8117288054694580748428)) (node (lf 15637749927) (lf 7583932433) (lf 3506497) (lf 15637749927))) (node (node (lf 110511187435657) (lf 3825639475) (lf 1810525) (lf 117657945423896)) (node (lf 86321931657363) (lf 4228210715) (lf 7584194637) (lf 86321931657363)) (node (lf 88521223381137) (lf 1035941177416278150) (lf 8658034785) (lf 88521223381137)) (node (lf 4094042157) (lf 6241820755) (lf 3539287) (lf 4094042157))) (node (node (lf 13624500363) (lf 16443154581) (lf 778319) (lf 1753174)) (node (lf 100615582834823) (lf 12953559197) (lf 132506990739632) (lf 100615582834823)) (node (lf 1482925) (lf 5302214667) (lf 3383707) (lf 1482925)) (node (lf 97318524510351) (lf 12617996333166656798742) (lf 3342697) (lf 97318524510351))) (node (node (lf 113809185431687) (lf 100617260679318) (lf 57731273252903) (lf 126456722931776)) (node (lf 6789122479188201341064) (lf 96718788228421268288176160) (lf 136355885252788) (lf 6789122479188201341064)) (node (lf 100617059360903) (lf 1695823) (lf 3522863) (lf 100617059360903)) (node (lf 62126769446957) (lf 66526963769429) (lf 3424627) (lf 62126769446957)))) (node (node (node (lf 9597689991) (lf 7084346957107568115856) (lf 136904298930329) (lf 83572547584016)) (node (lf 5570256915) (lf 136901614297257) (lf 136904835915945) (lf 5570256915)) (node (lf 8117414157133615890572) (lf 56630151012359) (lf 2007261) (lf 8117414157133615890572)) (node (lf 12416524425) (lf 1728595) (lf 3195205) (lf 12416524425))) (node (node (lf 1138699) (lf 7852204085) (lf 6241820701) (lf 136349643374616)) (node (lf 954862087250813074) (lf 1414164371881672730) (lf 16175177901) (lf 954862087250813074)) (node (lf 123705863938193) (lf 4899528713) (lf 8657838145) (lf 123705863938193)) (node (lf 12684992683) (lf 14832804051) (lf 3490139) (lf 12684992683))) (node (node (lf 95118293082253) (lf 30239992635415) (lf 8657838173) (lf 2031736)) (node (lf 118209782145159) (lf 4362592311) (lf 7852417075) (lf 118209782145159)) (node (lf 56628003282983) (lf 13826089098) (lf 3522841) (lf 56628003282983)) (node (lf 96768768655502) (lf 118211661586583) (lf 3457387) (lf 96768768655502))) (node (node (lf 783705509597364358) (lf 35737953558553) (lf 1612345298024710182) (lf 126457662455886)) (node (lf 7969822190145161576584) (lf 106115557105825) (lf 66527500640313) (lf 7969822190145161576584)) (node (lf 819750800968704134) (lf 113813011087502) (lf 3424567) (lf 819750800968704134)) (node (lf 106114751783085) (lf 66526963769369) (lf 3342709) (lf 106114751783085))))) (node (node (node (node (lf 1138823) (lf 132503030849705) (lf 123709622509769) (lf 3539321)) (node (lf 88520417992841) (lf 66524279119897) (lf 15503769766) (lf 131956428636256)) (node (lf 221195) (lf 106115489988768) (lf 13872528070709319761976) (lf 221195)) (node (lf 2751782921) (lf 5302231057) (lf 3391803) (lf 2751782921))) (node (node (lf 13355901063) (lf 434227) (lf 6241804363) (lf 123154966773776)) (node (lf 10403111059) (lf 106115288604825) (lf 1117024664621220008) (lf 10403111059)) (node (lf 35736342732817) (lf 113812943986823) (lf 16443613373) (lf 35736342732817)) (node (lf 368683) (lf 679955) (lf 3211591) (lf 368683))) (node (node (lf 10403029131) (lf 12148170901) (lf 15101305037) (lf 126454307012636)) (node (lf 47832447000599) (lf 4362575901) (lf 70926084186217) (lf 47832447000599)) (node (lf 123708011454609) (lf 15638143177) (lf 3293443) (lf 123708011454609)) (node (lf 15906349229) (lf 14564368533) (lf 3514795) (lf 15906349229))) (node (node (lf 25839664226315) (lf 101717107859607) (lf 15101296856) (lf 123157516910646)) (node (lf 84628054252200188107210760) (lf 1581121) (lf 203416228479026) (lf 84628054252200188107210760)) (node (lf 56628540137479) (lf 893005) (lf 3326245) (lf 56628540137479)) (node (lf 62125695688749) (lf 118211594469526) (lf 3342701) (lf 62125695688749)))) (node (node (node (lf 1105927) (lf 106114751766673) (lf 119311441666201) (lf 3359103)) (node (lf 720655664502898824) (lf 106115288719541) (lf 66527500754985) (lf 136355548954736)) (node (lf 33537319477275) (lf 1745097) (lf 136904835801273) (lf 33537319477275)) (node (lf 11879653543) (lf 6510206993) (lf 3350935) (lf 11879653543))) (node (node (lf 92919001325703) (lf 100617462112403) (lf 1558297154291384346) (lf 1245208)) (node (lf 14161240211) (lf 7084382990303170461848) (lf 199018852991018) (lf 14161240211)) (node (lf 53328528744465) (lf 118211393151111) (lf 778303) (lf 53328528744465)) (node (lf 96218878664843) (lf 14228807826) (lf 3424599) (lf 96218878664843))) (node (node (lf 13624270987) (lf 16443187381) (lf 14832738461) (lf 1490998)) (node (lf 10256777027746147745798) (lf 12953559221) (lf 13577380161132188991536) (lf 10256777027746147745798)) (node (lf 160532187676712) (lf 1663051) (lf 3482023) (lf 160532187676712)) (node (lf 11142112670088899674126) (lf 48934106587159) (lf 3457383) (lf 11142112670088899674126))) (node (node (lf 96216999387275) (lf 101167352135830) (lf 123709823844512) (lf 113262583201856)) (node (lf 119307817394327) (lf 96716463925156082222497824) (lf 1675405039931916340) (lf 119307817394327)) (node (lf 100617059377319) (lf 15906611405) (lf 3408175) (lf 100617059377319)) (node (lf 62126769446959) (lf 66526963769431) (lf 3482023) (lf 62126769446959)))) (node (node (node (lf 2617434119) (lf 132504104607913) (lf 136903762026649) (lf 3473791)) (node (lf 1204243) (lf 106115288719513) (lf 132506789404873) (lf 1204243)) (node (lf 8117414157133615939732) (lf 56630151028807) (lf 136904768684216) (lf 8117414157133615939732)) (node (lf 12416589993) (lf 7584096329) (lf 3522881) (lf 12416589993))) (node (node (lf 756688309946753158) (lf 4094074931) (lf 6510321749) (lf 123155503644696)) (node (lf 99516339658901) (lf 3422904347) (lf 7584194605) (lf 99516339658901)) (node (lf 106113677893785) (lf 1035945575462789254) (lf 8658034753) (lf 106113677893785)) (node (lf 7315267629) (lf 7852433491) (lf 3391835) (lf 7315267629))) (node (node (lf 7453250302387237781643) (lf 9002857885867424759956) (lf 6376054863) (lf 1835104)) (node (lf 118207768879239) (lf 12685058205) (lf 16175169712) (lf 118207768879239)) (node (lf 12081004712) (lf 614411) (lf 3211535) (lf 12081004712)) (node (lf 97318524477583) (lf 12617996332616565440534) (lf 3359083) (lf 97318524477583))) (node (node (lf 113811198713999) (lf 1515577) (lf 1612345848116297798) (lf 131954281152576)) (node (lf 7969714099905612644488) (lf 96718788228421268019740704) (lf 2039929) (lf 7969714099905612644488)) (node (lf 127005875364007) (lf 12322848423038629232654) (lf 3391797) (lf 127005875364007)) (node (lf 35737416572945) (lf 53332287332377) (lf 3506547) (lf 35737416572945)))) (node (node (node (lf 10134610055) (lf 8855301943827497320616) (lf 136903761928345) (lf 85771570872336)) (node (lf 10134659219) (lf 136901614297241) (lf 136905372803273) (lf 10134659219)) (node (lf 1318945) (lf 12027664488512367419398) (lf 2007229) (lf 1318945)) (node (lf 15637881001) (lf 5839167571) (lf 3227973) (lf 15637881001))) (node (node (lf 1812062219) (lf 7852236853) (lf 53332555767837) (lf 1277980)) (node (lf 954862087519248530) (lf 1414164371210584090) (lf 132507057627309) (lf 954862087519248530)) (node (lf 123708011454621) (lf 860233) (lf 3162371) (lf 123708011454621)) (node (lf 15906218155) (lf 16443416787) (lf 3539291) (lf 15906218155))) (node (node (lf 112710479126669) (lf 11437260579666835947558) (lf 6510321697) (lf 100067235512366)) (node (lf 819738705199775878) (lf 4362592303) (lf 6644457523) (lf 819738705199775878)) (node (lf 56628540153895) (lf 1679437) (lf 3178789) (lf 56628540153895)) (node (lf 96218677297294) (lf 118761685926086) (lf 3506539) (lf 96218677297294))) (node (node (lf 927820697673220230) (lf 66524816023607) (lf 128108608413863) (lf 123159664394326)) (node (lf 7969822190145161560200) (lf 106115288670369) (lf 13872528070710125199448) (lf 7969822190145161560200)) (node (lf 1035923583082487942) (lf 13893189774) (lf 3473719) (lf 1035923583082487942)) (node (lf 97318524526737) (lf 66526426767385) (lf 3252619) (lf 97318524526737))))) (node (node (node (node (lf 1204359) (lf 106114751783057) (lf 136904298930391) (lf 3187075)) (node (lf 97316511015049) (lf 66524816023593) (lf 1908841) (lf 136354475212896)) (node (lf 10470252690) (lf 106115221553312) (lf 136905641238745) (lf 10470252690)) (node (lf 7046832169) (lf 6510207049) (lf 3440955) (lf 7046832169))) (node (node (lf 13356032135) (lf 3557187603) (lf 6241804315) (lf 126453501706256)) (node (lf 12013723795) (lf 136902151184553) (lf 6644391979) (lf 12013723795)) (node (lf 53328528777233) (lf 127008023060679) (lf 134156258083004) (lf 53328528777233)) (node (lf 3154468875) (lf 118211795902611) (lf 3490127) (lf 3154468875))) (node (node (lf 13624254603) (lf 16443154611) (lf 123709890863261) (lf 131951865233436)) (node (lf 47832446984211) (lf 4094074909) (lf 7584194665) (lf 47832446984211)) (node (lf 864779649611399312) (lf 14564270217) (lf 3326211) (lf 864779649611399312)) (node (lf 1433647) (lf 16443416725) (lf 3359079) (lf 1433647))) (node (node (lf 43433863553039) (lf 100617327796375) (lf 123709823844512) (lf 126456051843126)) (node (lf 84122774184073) (lf 35738222010401) (lf 2007157) (lf 84122774184073)) (node (lf 10846928735012546469894) (lf 14832738507) (lf 3162407) (lf 10846928735012546469894)) (node (lf 35737416622121) (lf 1777753) (lf 3285391) (lf 35737416622121)))) (node (node (node (lf 1543626759) (lf 132504104607917) (lf 136903762043033) (lf 3383707)) (node (lf 792713258540826760) (lf 101717107974297) (lf 66528037642281) (lf 792713258540826760)) (node (lf 121506572181645) (lf 1745101) (lf 136905574121688) (lf 121506572181645)) (node (lf 12416524455) (lf 7583948817) (lf 3375425) (lf 12416524455))) (node (node (lf 110511187370119) (lf 12081062034) (lf 1558297154291318810) (lf 105563317338136)) (node (lf 14161436819) (lf 9150418326558640242840) (lf 199018181902378) (lf 14161436819)) (node (lf 53330676293657) (lf 127007486173319) (lf 210015311609918) (lf 53330676293657)) (node (lf 11544125578) (lf 1744981) (lf 3473751) (lf 11544125578))) (node (node (lf 11476885643) (lf 12685058197) (lf 794719) (lf 1572928)) (node (lf 100615582834835) (lf 106115557073053) (lf 132507057856689) (lf 100615582834835)) (node (lf 1417385) (lf 630859) (lf 3514795) (lf 1417385)) (node (lf 11142112670088899641358) (lf 12617996333166656897094) (lf 3506535) (lf 11142112670088899641358))) (node (node (lf 113809185431691) (lf 828762948696850582) (lf 843875) (lf 117660629778496)) (node (lf 119307280490633) (lf 96718788228421268288241712) (lf 16712114389) (lf 119307280490633)) (node (lf 100616656707719) (lf 15906480269) (lf 3440943) (lf 100616656707719)) (node (lf 62125695688721) (lf 53332287348761) (lf 3359091) (lf 62125695688721)))) (node (node (node (lf 4764917767) (lf 132503030800529) (lf 136904298930377) (lf 3506559)) (node (lf 1812127763) (lf 136902151184567) (lf 132506789404841) (lf 1812127763)) (node (lf 8117414157133615939724) (lf 56630687899719) (lf 1121530463204868280) (lf 8117414157133615939724)) (node (lf 11879653513) (lf 7583899665) (lf 3547567) (lf 11879653513))) (node (node (lf 900812294115631238) (lf 7852171315) (lf 6510321741) (lf 126454038577176)) (node (lf 117108525703317) (lf 1414164371881738282) (lf 1639371844329504812) (lf 117108525703317)) (node (lf 123705863938201) (lf 598087) (lf 8657969249) (lf 123705863938201)) (node (lf 7315365933) (lf 7852499029) (lf 3440987) (lf 7315365933))) (node (node (lf 86321394720907) (lf 1499191) (lf 1843297) (lf 1884262)) (node (lf 118209782161559) (lf 12684992669) (lf 16175136944) (lf 118209782161559)) (node (lf 1368103) (lf 113813212455051) (lf 3162391) (lf 1368103)) (node (lf 96768768688294) (lf 119311441748119) (lf 3391851) (lf 96768768688294))) (node (node (lf 113811198697611) (lf 35737953558581) (lf 1612345848116297766) (lf 136352327729216)) (node (lf 7969822190145161576596) (lf 106115557171377) (lf 66528306077753) (lf 7969822190145161576596)) (node (lf 127005338427527) (lf 113813078204559) (lf 3359031) (lf 127005338427527)) (node (lf 62126769446953) (lf 66526426865689) (lf 3228021) (lf 62126769446953)))) (node (node (node (lf 11208351879) (lf 8855234388183685070992) (lf 9150593986187843240136) (lf 1179664)) (node (lf 10403094675) (lf 106115288703129) (lf 136905372803241) (lf 10403094675)) (node (lf 18143888220177) (lf 12027736546106405347334) (lf 1941725) (lf 18143888220177)) (node (lf 8560118009301034123400) (lf 696403) (lf 3293509) (lf 8560118009301034123400))) (node (node (lf 5033287691) (lf 93091568025198314593337364) (lf 53332555702301) (lf 105563585773596)) (node (lf 1237015) (lf 1548349) (lf 15906480301) (lf 1237015)) (node (lf 106113677861009) (lf 14564270279) (lf 3187075) (lf 106113677861009)) (node (lf 12685025453) (lf 14295916693) (lf 3318163) (lf 12685025453))) (node (node (lf 112711552966797) (lf 11437260579666835947542) (lf 6510288929) (lf 105564793733166)) (node (lf 963853893275631750) (lf 516151) (lf 203417436569682) (lf 963853893275631750)) (node (lf 30239724199943) (lf 630859) (lf 3195173) (lf 30239724199943)) (node (lf 1450033) (lf 118761685926038) (lf 3539307) (lf 1450033))) (node (node (lf 927837190347636870) (lf 66524279136281) (lf 15571148998) (lf 131955757547606)) (node (lf 1269787) (lf 869298094524989600) (lf 13872528070710125199416) (lf 1269787)) (node (lf 1035927981128999046) (lf 13893157006) (lf 3506487) (lf 1035927981128999046)) (node (lf 132503030849709) (lf 123709622509781) (lf 3375481) (lf 132503030849709))))) (node (node (node (node (lf 1204363) (lf 132504104607919) (lf 123709622509721) (lf 3219847)) (node (lf 97317584773263) (lf 66524816023577) (lf 66528037642343) (lf 131956831289446)) (node (lf 10470252682) (lf 178126521466952) (lf 136905641238713) (lf 10470252682)) (node (lf 7046897705) (lf 5302198289) (lf 3473723) (lf 7046897705))) (node (node (lf 7305658333200028598407) (lf 450611) (lf 6241738779) (lf 136349106503696)) (node (lf 14161207443) (lf 136902151184537) (lf 199018853187658) (lf 14161207443)) (node (lf 53330676293661) (lf 118210990497927) (lf 1056863) (lf 53330676293661)) (node (lf 385067) (lf 14363033811) (lf 3359063) (lf 385067))) (node (node (lf 10403045515) (lf 12685090997) (lf 15101304989) (lf 136349911810076)) (node (lf 47832446984199) (lf 4094009373) (lf 62129722695729) (lf 47832446984199)) (node (lf 1008894837687255184) (lf 15638012041) (lf 3350935) (lf 1008894837687255184)) (node (lf 26941189349415) (lf 9003002018649834406036) (lf 3408231) (lf 26941189349415))) (node (node (lf 43433863536651) (lf 828762948696850582) (lf 15101296800) (lf 131953610063926)) (node (lf 88520954929289) (lf 35738221944865) (lf 8121131093) (lf 88520954929289)) (node (lf 10847144907794660253702) (lf 15906480331) (lf 3211559) (lf 10847144907794660253702)) (node (lf 26941189333009) (lf 53332287348821) (lf 3375473) (lf 26941189333009)))) (node (node (node (lf 2617368583) (lf 132503030833297) (lf 136904298930389) (lf 3408255)) (node (lf 792721505079378060) (lf 136901614297269) (lf 13282196226605859799080) (lf 792721505079378060)) (node (lf 6936696433977169445004) (lf 14228750536) (lf 136905574121656) (lf 6936696433977169445004)) (node (lf 11342766217) (lf 7584096333) (lf 3440961) (lf 11342766217))) (node (node (lf 92919001391241) (lf 1482805) (lf 1558297153620230170) (lf 113259898847256)) (node (lf 29139004497941) (lf 4094058539) (lf 1941613) (lf 29139004497941)) (node (lf 53330676293649) (lf 963883583378350214) (lf 8658034801) (lf 53330676293649)) (node (lf 1417261) (lf 5973385299) (lf 3490135) (lf 1417261))) (node (node (lf 13624369291) (lf 16443220149) (lf 778327) (lf 1687630)) (node (lf 118207768879251) (lf 12953559213) (lf 16175169768) (lf 118207768879251)) (node (lf 1482921) (lf 647243) (lf 3547567) (lf 1482921)) (node (lf 11142112669538808283150) (lf 12617996333166656897046) (lf 3309929) (lf 11142112669538808283150))) (node (node (lf 96216999387271) (lf 101167352037526) (lf 1892455) (lf 123158187999296)) (node (lf 101715631349897) (lf 96718788228421268288241696) (lf 16712114357) (lf 101715631349897)) (node (lf 127005875314855) (lf 1062970472097464460) (lf 3457327) (lf 127005875314855)) (node (lf 35737416605713) (lf 66526426882073) (lf 3391859) (lf 35737416605713)))) (node (node (node (lf 4765048839) (lf 132504104607889) (lf 123709622395033) (lf 3539327)) (node (lf 5570224147) (lf 101717107875993) (lf 136904835915977) (lf 5570224147)) (node (lf 8117414155484147122316) (lf 56630687948871) (lf 2007277) (lf 8117414155484147122316)) (node (lf 15637815465) (lf 7584096273) (lf 3178821) (lf 15637815465))) (node (node (lf 900812294652502150) (lf 4094107701) (lf 6510321693) (lf 131951596797976)) (node (lf 954848893111279762) (lf 1414164371881738266) (lf 16175177933) (lf 954848893111279762)) (node (lf 106113677893777) (lf 7047028807) (lf 8657969217) (lf 106113677893777)) (node (lf 11879686315) (lf 14564368595) (lf 3473755) (lf 11879686315))) (node (node (lf 112709673787531) (lf 31339772796967) (lf 53332555800609) (lf 1966192)) (node (lf 118209782145171) (lf 532543) (lf 132506990739632) (lf 118209782145171)) (node (lf 30239724216359) (lf 13691871370) (lf 3277079) (lf 30239724216359)) (node (lf 96768768688270) (lf 119311441649815) (lf 3441003) (lf 96768768688270))) (node (node (lf 113811198697607) (lf 35737953558569) (lf 1612345848116068390) (lf 123159127523406)) (node (lf 7969822186296669536392) (lf 106115557171361) (lf 70926621024313) (lf 7969822186296669536392)) (node (lf 127005875298439) (lf 13893189830) (lf 3408183) (lf 127005875298439)) (node (lf 62126769446929) (lf 53332287234073) (lf 3277173) (lf 62126769446929)))) (node (node (node (lf 13355835527) (lf 8855301943827363070096) (lf 8265118743802991411352) (lf 105562780467216)) (node (lf 12013707411) (lf 136902151184565) (lf 1080992019110232232) (lf 12013707411)) (node (lf 35736342732825) (lf 118211393167559) (lf 1941693) (lf 35736342732825)) (node (lf 1400875) (lf 5704933395) (lf 3342661) (lf 1400875))) (node (node (lf 2885902347) (lf 12416622771) (lf 15101305045) (lf 113260167282716)) (node (lf 47830433718291) (lf 4362575925) (lf 131957301805228) (lf 47830433718291)) (node (lf 123705863905425) (lf 15638012103) (lf 3195139) (lf 123705863905425)) (node (lf 11879686285) (lf 14832836821) (lf 3375457) (lf 11879686285))) (node (node (lf 918828891648401546) (lf 11437260579666835849238) (lf 106390194929471084095537184) (lf 105565330604086)) (node (lf 1253401) (lf 516143) (lf 203417436569650) (lf 1253401)) (node (lf 56628540203047) (lf 7315497035) (lf 3260709) (lf 56628540203047)) (node (lf 35737416622125) (lf 972895731106496662) (lf 3178861) (lf 35737416622125))) (node (node (lf 1187857) (lf 35737953542169) (lf 15571148966) (lf 136353804124246)) (node (lf 237595) (lf 106115490054320) (lf 13872528070710125068344) (lf 237595)) (node (lf 3288670247) (lf 113813011087502) (lf 3522871) (lf 3288670247)) (node (lf 106114751783081) (lf 136903762043093) (lf 3424633) (lf 106114751783081))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15b22e2c60d0b89 0x1a3e2e4868d8c02 0x1a4634084870d09 0x1632349c3f90c69) (w 0xfe431b46958c1a 0xdea34bc68b0d06 0x153c2c9469980e6 0x1a2434986808b27)) (q (w 0x17fe30085fe8d27 0x6c1be458f8b1e 0x1a76205830e8d37 0x196e16d82d90cb5) (w 0x14b234fc48709f5 0x17f22a8c5510c16 0x183430546a18c1a 0x1a9629685bf0d47))) (q (q (w 0x11cc353c5c50bf9 0x1602354c4870d3e 0xe5c31245818c1a 0xe5c30e46ab8d0e) (w 0x1582357c6570d5b 0xc1c0a5859d0b7a 0x172e2a585ca8d63 0x1a8c2fe46b388f2)) (q (w 0x1a7c35ac52d0d47 0x15d635085748d6f 0x9aa350c3d906ed 0xca41bb46b984e6) (w 0x1af60c884a28d77 0xdea35fc04b06f9 0x57c0e446c1808e 0x1b1600e837c8d87)))) (q (q (q (w 0x1912363c1eb05e5 0x18542964645886e 0x1b2e188837c8d93 0x18436546cd80e6) (w 0x1b4605e826a8d9f 0x194a369c0d307c1 0x69c0e546d5889a 0x96a36cc6490daf)) (q (w 0x11ec25046db84f6 0xd541bb46dd867e 0x1b860b9847e8dbf 0x54a371c40d0a25) (w 0xa5c07846e5853a 0x1ba616b82f08dcf 0x1702375c2d10c99 0x16462c885c18b86))) (q (q (w 0x1932376c2130609 0x1692377c6530a72 0x15242bc45a58b86 0x1bc630485828a93) (w 0x119a308c6110a59 0x105c208830f0886 0x10fc187441188d2 0xa8c37246f38886)) (q (w 0x1a76200869c8deb 0x15ba37bc2270c95 0x1c08246f98a96 0x15342be4105820e) (w 0x153630085aa820f 0x19322d3c60d0b4d 0x17ac30945ab85ae 0x15c22b7c52d0ade))))) (q (q (q (q (w 0x6ac0eb45718a9e 0xb3c0fc83028df7 0x1bfe0b982708dfb 0x1a12380c40d0a21) (w 0x1c0e331866f04f6 0x54a382c1ff02a5 0x165c183470783f2 0x52c2a385628b2f)) (q (w 0x158e16c864a8a8f 0xbc2383c1ff0e0d 0xb8432e45918b22 0x1c2610382fe8cbb) (w 0x16a4385c6090b65 0x193429986588e1b 0x1c4637984628e1f 0xdf2389c5130936))) (q (q (w 0x14dc33a47158652 0x14c432c47178a5e 0x14d434247198ca6 0x12dc269471b8a5e) (w 0x19bc29886748e3b 0x14e429986848ceb 0x14c433446758cea 0x172c2d646698cc6)) (q (w 0x1c8603a837c8e3f 0x54a2bcc68d0af1 0x1444289824f032e 0x834181468d837a) (w 0x10643464723859e 0xa4c0a08301060a 0xddc02580788d1b 0x904134472586fa)))) (q (q (q (w 0x1ca616f86488e4f 0x1c9e0b987270e0d 0x76a395c44f0ca1 0xccc028872d82e6) (w 0x1cbe03a837d06f6 0x14b417886950c15 0x193416d86488c17 0x1cc624384768d2b)) (q (w 0x1a2205dc2430175 0x45a399c6810a62 0xf7239ac44b05aa 0x8b239bc401074a) (w 0x170c30a4739848a 0x1a0c298868a8c2b 0xd0c26a471b8e36 0x152e2a585e88e77))) (q (q (w 0xdf22e9c60d0ba5 0x121426a45e9865a 0x1cfe0f482f28e7b 0x16143a0c6010be1) (w 0x17b630685ec8b0b 0xdf2306c4af09a1 0x64c10c47438656 0x1d1e19580268e8b)) (q (w 0xd223a4c6090aed 0x17f4281474b8336 0x19f61cb867c8e9b 0x14ea3a7c02306f9) (w 0x52c000855b0c0a 0x1d4e27384fe8ea3 0x73a3aac6090bdd 0x14ec0004757834e)))))) (q (q (q (q (q (w 0x6dc0d6453b8a7a 0x1d66304856a8a7b 0x153c2c445838b06 0x16260af84788a9f) (w 0x1d323adc27b05e5 0x121c281474d890e 0x1d7e1cb86568ebb 0x18823b0c27b0c99)) (q (w 0xf04278467d8cfa 0x1d9610386568ec7 0x17622f7c7590bdd 0x1da62c387678bd6) (w 0x1dae0dc81bd03ad 0xae23b6c1a70955 0x18242ea47698ed2 0x175a3b8c5770edf))) (q (q (w 0x129c2f8c5f10c02 0x17c4256477389ba 0x1dde2a782b48eeb 0x17523bcc493099d) (w 0x77426a45d58eb2 0x1dee24284728eb3 0xc3a3aec5270eb9 0xf8c1ee831f07fa)) (q (w 0x100c18f83e08efb 0xedc1dc84628eff 0x1df63bf877d061e 0x17223c0c24b0a49) (w 0xefc18745c98c02 0x87e0a8821e8c03 0x133c26981970941 0xff4201830e8f07)))) (q (q (q (w 0x1e1e19583e28f0b 0x16ca3c4c415061d 0x88413845b38e92 0x1d7435384748e93) (w 0x1e361dc830e8f17 0x1434288819b093d 0x9ac0c6817a8f1f 0x1014234479184e2)) (q (w 0xc1412383028f27 0xc3421084688f2b 0x121428747978612 0xc140de83008f33) (w 0x1e7619e832e8f37 0x1b4a2c8c59108bd 0x66c28846d38d3a 0xa2c383479f8a1a))) (q (q (w 0x1e8e115826a8f43 0x119a3d0c7070f42 0x1a8c27f47a58286 0x1a9422f44ff8a5a) (w 0x1a96385860e8d47 0x89c21585b304b9 0x138a2d9c2dd0742 0x13423d3c4ad0566)) (q (w 0x124426a47a98426 0x1eb609983008f57 0x140c3d7c1dd0e79 0x1e223d8c28705e6) (w 0x17ac2db4789881e 0xd3c25684290bb2 0x176619483e28b6f 0x17ae1be801d0e49))))) (q (q (q (q (w 0x16ba360c04f0d81 0x1ece12e8107820e 0xc1a3dac4370d45 0xc123dbc59f070a) (w 0x62c0bd47b98422 0x1ef616883008f77 0x185629686150b5d 0x9ba307c60f0a59)) (q (w 0xc1a3dfc16d052e 0xb443d6459f8b3e 0x11cc35385028f83 0x50420846a7890e) (w 0x1f162e185ae8f87 0x185a3e3c13f08d1 0x14b415d87c98a9e 0x15fe2ca857e8f97))) (q (q (w 0x1f36296825d0c2e 0x1f3e1ed802307b9 0xdda3e8c12d0d45 0xc123e9c37b003e) (w 0x50418047d584e6 0x1f3c19883da8faf 0xddc3e983328fb3 0x1f76202878e8fb7)) (q (w 0x5ea3efc40508c5 0x1f86134826b0042 0x9aa3f1c48708e5 0x63428947e5814e) (w 0x11fa3f3c49908fe 0x1fae24c87e982de 0xcba2cdc59b060d 0x1fb623e847f004a)))) (q (q (q (w 0x120a196c32d0905 0x143235ec47d0d7a 0x64424f47ef8922 0x16762ce83068fe3) (w 0x16e2309c6130a59 0x1f2429645b98b86 0x133c2e6877a8f93 0xada2d7c5af0b86)) (q (w 0xf9423445c38f92 0x14b4352842a8f93 0x119c1df84688d4b 0x1fd619483da8fe7) (w 0xbca3fbc491099d 0xa5428847f984f2 0x2ee04f80ba8ff7 0x1cda34fc52f0d3d))) (q (q (w 0x17439a4737819e 0x1efe06887be8e6b 0x1b6a354c52f0d51 0xbd439346db85b2) (w 0x1b6639486d88e4f 0x22c8c5390b21 0x151400045438a86 0x14fe29f80008a8b)) (q (w 0x52a000c5410001 0x15740a545418ab6 0x15762af814a8ab7 0x6220a5c5610295) (w 0x15cc11e41898ad2 0xc1e2cc8306847b 0x8f2296c6170a59 0x16542ac423d8c12))))))) (q (q (q (q (q (q (w 0x6262ca81888ab3 0x15522afc6050b41 0x18142b245558c0a 0x14fe303853e8ac3) (w 0xc1a2adc6070ab5 0x17ec2fa43078c0e 0x15a62fd859a8acb 0x1572000c5e50001)) (q (w 0x16f42a1455d8bca 0x15ce2de859c8a87 0x1b722a2c58b0a89 0xc397458b8322) (w 0x166622785b28b2b 0x13522cdc25302a5 0x12bc3c1459d8942 0x16ce16182ee8b43))) (q (q (w 0x1ac22dec70b0c1d 0x1e42244c4890916 0x16322f2c005014e 0x12dc3c145f58aa2) (w 0x1816386842e8bf7 0xddc303c04b06ad 0x1d9c309460986fa 0x1b7616683028c2f)) (q (w 0x119a1d4c0a70751 0x1ff6222872f8272 0x140a3ffc5f505e5 0x12142c7c2f30b1e) (w 0x200626984cf03ba 0x10b2401c20d02a5 0x62c13445bd8b7a 0x201e2c982ee900b)))) (q (q (q (w 0x11cc21485b90b99 0x54a404c34f062e 0xdf2405c29f054a 0x203602580030666) (w 0x20463ed880f86ae 0x173a409c0c3079d 0x1d9c2d645cf8ae6 0xc5c23683cd094e)) (q (w 0x2240ac3a1069e 0xb240a948178096 0xc040de821c9033 0x2b42f2481b860a) (w 0x20763a085b48bcb 0x2e23d6c2930f59 0x2e608c8115013a 0x164240fc01f07c5))) (q (q (w 0x6f40a94591824e 0x208e0aa847e9043 0x2096224844b061d 0x10ba413c5470bc5) (w 0x4b417748298f4e 0xc441cc83da9057 0xf6c05383aa905b 0x85c181482f87c2)) (q (w 0x20ce19f84ce9063 0x22a41ac21709a9 0xc441f0483786d2 0x676017819c9073) (w 0x20ee241833f08fd 0xbca2c8c2c30b21 0x33c004483d8b1a 0x210618b83cc907f))))) (q (q (q (q (w 0xc961858325105d 0xbfa306c1dd0c19 0x940bc4843852a 0x8b2422c47f08fa) (w 0x211e138826f047e 0x9cc424c3e50a21 0x213624d830e9097 0x213e20483ff061d)) (q (w 0x1fb2428c49708f9 0xc3a3f6c47d067a 0x9ba209c41b0826 0x143a429c3e108f6) (w 0x137242ac4ef051e 0x135242bc6110e82 0xa6428948598326 0x217601780f890b7))) (q (q (w 0x54a42fc3650fbd 0x2102430c2d305aa 0x218e30a88418742 0x127a432c7410c21) (w 0xca423e4867832e 0xddc19e87da90d3 0x21b6236847290d7 0x1a6c1f0486f8622)) (q (w 0x13b43c7469b8656 0x8d427548718616 0x204a11ac4dd09c6 0x205c1be481387da) (w 0x205e19486bb0d36 0xf3c1e680150639 0x205c05383e0863b 0x20ba40bc7f50652)))) (q (q (q (w 0xc6a439c30b063e 0x11d418380170b46 0x21de18385a290eb 0xb3c43cc2cb02a5) (w 0x7c40fa854690f7 0x122c0ad847483e3 0x21f600e81788917 0xc0243fc1370601)) (q (w 0x1841be4881852a 0x22161b286009107 0xf72443c33f06ed 0x181c1be488981ae) (w 0x1072303c3290d76 0x1822445c309061a 0x2082446c309063e 0xd943c6488f8482))) (q (q (w 0x1ad635a85028f1b 0xeaa196c1770659 0x29c3fa4891876e 0x1762053c32907c2) (w 0x1af2449c0ab0146 0x17ca44ac47d0686 0xaa428945f38f8a 0xc8442842a98932)) (q (w 0x225e0c5817890a3 0xbca44cc30d097d 0x17fc2c685030992 0xdf2264c6110aa2) (w 0xe841e7489b8646 0x227e1d083cc913b 0x18223a6c5510e99 0x88413448a1867a)))))) (q (q (q (q (q (w 0x229618488a09147 0x202c28784cd05fd 0x229e28b84b90a3e 0xbfa454c4ef0a21) (w 0x105437948ab8a46 0x1432456c46908ce 0x1bcc24d84cf0a42 0x153c15c48af88c6)) (q (w 0xc3c1b584ce9163 0x166606185989167 0x17ae19485eb0905 0x54a45ac505099d) (w 0x143a45bc2110416 0xda402f48b9849e 0x22ee1c7859e86d3 0xf8245ec0ff0855))) (q (q (w 0x110418748bf880e 0x23062318441888a 0xbba461c3630969 0x225a13fc2bf04fe) (w 0x76244bc01d03a6 0x14f40ed48c580de 0xedc1d448c783b2 0xe8430288408753)) (q (w 0x10bc38683cc8c0b 0x232e14e83009193 0x82c36e42c98592 0x206616688188dbb) (w 0x163e0f584870b1d 0x233608a809d0231 0x1c4467c06d0011 0x234e0de84d291a3)))) (q (q (q (w 0x9e4381840d0c65 0x23560aa81da8e07 0xde246bc1250c75 0x194a1bcc32b00e2) (w 0x12b246cc61d0ebe 0x7f426947698ed2 0x23762b881ca91b7 0x2246fc89107c1)) (q (w 0xcf419848e1814a 0x9ba471c3e307ba 0x6440bc48e582e6 0xae20bcc47d0906) (w 0x1c0c33145838b06 0x1e1c1db83e08e07 0x175425548e78656 0x23a619484828bab))) (q (q (w 0x5e2475c34101e5 0xe6427141798652 0x634116826a91db 0x23be423817b029e) (w 0x5860b081590ea1 0xc6a478c22709c1 0x1d54270487790ee 0x23d62b881c891e7)) (q (w 0x1fe247bc22704b5 0xca424047f983d6 0xd0c19f83e091f3 0x12b43b785c691f7) (w 0xbdc15548fd88f2 0x23fe288879f048e 0x120a41cc3e51071 0x228a480c01d003e))))) (q (q (q (q (w 0x153c0e482b502aa 0x124423f48a38ae2 0x241623684a89207 0xc843794907834e) (w 0x1d260aa87489213 0x1432485c36506ad 0xcfc199477b8ef6 0x243e19e8332921b)) (q (w 0x133a488c46d09bd 0x120c24f49138936 0x19bc1c4866a922b 0x2466032861c922f) (w 0x15bc0e7491b8c9e 0x196c32e865e923b 0x197648b86728cb7 0x245e32783890ca5))) (q (q (w 0x143a409c7b31025 0x245c32b491f8326 0x248e1c4864e9243 0x192a3bbc7770a59) (w 0x249e149892585ba 0x193a2b1c5630c99 0xe3430e4929871a 0x249e49385aa9257)) (q (w 0x752197c83b065d 0x120a496c193031a 0xb4079492f8622 0x236e25c88da805b) (w 0x11a247dc8fb0941 0x5c413849318f0a 0x24d623686649267 0xc1249bc3970c31)))) (q (q (q (w 0x1f3c06d4939854a 0x1ac00440db87ba 0x106423247cf80de 0x6c01081d89277) (w 0x80c0fe8152927b 0x14441a187f0927f 0x46c23449418a1e 0x76402481ac9287)) (q (w 0x64c0c6814d125a 0x251624384ca925b 0x8540a9494783d6 0xc40794949841e) (w 0x25360a184689297 0x19424a7c49109a1 0x1d0427149518742 0x1f424a9c5390c22))) (q (q (w 0x115436a853905b2 0x14840c9851492ab 0x105424e84cf09aa 0x127442c45158de6) (w 0x255e1c5861c90b3 0x21642878521099d 0x127426a4521893a 0x11b443284de92b3)) (q (w 0x11fc3258655044e 0x1274289818d0532 0xa94455486589ca 0x14e432687a90426) (w 0x127442d892510ca 0x1ea63cf84550daa 0x1ea4329851508c5 0x1ea6277850c8a2b)))))))) (q (q (q (q (q (q (q (w 0x1d0411388ed078d 0x12dc308846d061e 0x89c15b485b8a4a 0x3fc177858d0b02) (w 0x216c412863b0586 0x1b543298539025a 0x16ac315864b0e22 0xa7c150828f0c9a)) (q (w 0x195413982470492 0x144424d84ef0fde 0x14540a984ef0f52 0x69c1a587688a2b) (w 0x824044864906de 0x18ec0a285ab01fe 0xb4c165846709a6 0x12dc292846d057a))) (q (q (w 0x2263c484190de6 0x160629c81270d45 0xb2c31d864d086e 0x254a3b4c52505a6) (w 0x94c32682210742 0xf0c28f846d05fe 0x1334427830f0ca2 0x142c1f28769096e)) (q (w 0x126c04486530daa 0x1da624886550a0a 0x1ca42d582cb0e11 0xe84404864e8f53) (w 0x51c206865110d6 0x164432682170602 0xf94269846d03ba 0x18ec32986d50caa)))) (q (q (q (w 0xb2c2c0864c8b23 0xc3c25b83650b22 0x10c441283bf0c76 0x1b5432987a90ed2) (w 0x142c0a986550112 0x127424d84910a0a 0x22628a83e5090a 0x12dc3c489550ca5)) (q (w 0x2154325843107ca 0xa84315829f0c9a 0x160626784ef0a1e 0x14542c0852102a5) (w 0x145c48f45218112 0x2240a984cf09aa 0x1494123850e8b03 0x89c409459189de))) (q (q (w 0x249413983a10186 0x13bc42a850f0c96 0x194431586530daa 0x12dc42784130f12) (w 0x22429085810b22 0xa2c3d445158a2a 0xd3c2164521924a 0x20bc00283308b03)) (q (w 0xd0c25147698756 0x12a2409c50b0336 0x13c084485b834e 0x151c1ca859e90cb) (w 0xfac28986589157 0x70c46948ed87ca 0x11a248fc15311a7 0xd9430449538282))))) (q (q (q (q (w 0x14924aac7db0666 0x9a24adc82505aa 0x9e43ff495d852a 0x184a4afc12d0a72) (w 0x16f2359c46d0d66 0x3d22dec2df01fe 0xfbc32c4961924e 0xe8445e49638c56)) (q (w 0x259e14a851292cb 0xc04182824f1041 0x18ca4b4c2950a22 0x1a124b5c3eb07de) (w 0x18e64b5863907da 0x25b633d83f90c61 0x194c4b7c3f90c55 0xf943e489690cb2))) (q (q (w 0xa4418247c9924a 0x1f244b8c1ff12d3 0x8b23e4c5ab124a 0x118a4b9c245015a) (w 0x25b433f49758a32 0x81430e46398c72 0x25de12282688cff 0x224bcc9290cad)) (q (w 0xcfc3ec497b81ae 0xb3c17f497d87b6 0x1ab24c0c1f912ff 0x1c2417f8657040a) (w 0x1240ea49838a36 0xa544c18652930b 0x261e1c486569307 0xfe432c89830ff5)))) (q (q (q (w 0x260e31583e50ca6 0x22604482cf0e11 0x9bc13480a50459 0x26264c081528e13) (w 0x13bc4c5c70902d6 0x16ac49283e50ff6 0x263e0b58152931b 0xc3421f84bf0a49)) (q (w 0x1bcc18f89289323 0x195c4c8882f08c6 0x25d44c587a90596 0x19641f786511302) (w 0x187431583e5131a 0x1f2449289830286 0x21cc49447a98b56 0x263632b84630de6))) (q (q (w 0x2632416c82d085d 0x54c1f7865111b6 0xa5414582910cb2 0x260c0a1861d0f52) (w 0xf943e485ab0c56 0x19623d4c729124a 0x19441a383eb12ce 0x3ec06880d5006a)) (q (w 0x8140a9824d12c2 0xc0418281ff03f2 0xf944a98653124e 0x9361c5864e81f7) (w 0x19641f583e10ca1 0x194c1a3834112ce 0x3ec07383e512a6 0x249416b864d0e52)))))) (q (q (q (q (q (w 0xfac32843478f52 0x5ac0b880348f93 0x249c073834704de 0x193439480fb027a) (w 0x39e49287a905ae 0xd1e1f583dd0ca1 0xef41e287fb0cb2 0xf9413580f70176)) (q (w 0x1964044875e8177 0x35432883eb11da 0x4cc30e80e70176 0x254c32980fb027a) (w 0x24943d4892707ca 0x22639482d70c9a 0x76205dc0d50ca1 0x84c40140e7930a))) (q (q (w 0x134c0de852481ef 0x22742f984e281f7 0xd5c1bd41bd8742 0xa9c3eb43bd8612) (w 0xd61a08034878b 0x4be30e812f0ca5 0xda21d4c3d50751 0x4bc3264369808a)) (q (w 0xb2609982c887ab 0x22722f9c96b12d9 0x36449947a9889e 0x210622888409007) (w 0x1c0a13fc2d704fd 0x14bc4a342d785c6 0x20ae29c882a8e07 0x1fe2431c45110c5)))) (q (q (q (w 0x14bc35b47f985b2 0x16de22885b68d6f 0x2322302c4510c09 0xb644af48c9889e) (w 0x163e16d858e91db 0x20223e8c5390fa1 0x14cc400480988a6 0x228e16f88a29003)) (q (w 0x227a3d8c5330f61 0x1024439489f889e 0x1fe629b87f89267 0x163a229c4531029) (w 0xb0c305458f8a6e 0x207e00d881e902b 0x1ac24a3c171108d 0x11b423a495f836a))) (q (q (w 0xa2c16582fe92c3 0x25b60dd81ac92d7 0x39c4b6498380a2 0xa2c17f496d83aa) (w 0x26361458152930b 0x12e4290898f12d9 0x16ac492872909a6 0x8b4002817a8a43)) (q (w 0x264e120898f8e12 0x134a4cac33107c1 0x6c137499792da 0x9bc13488e11333) (w 0x26760ec80e71337 0xdea4cfc1731281 0xb3c0a949a180a2 0x26744cf816b049e))))) (q (q (q (q (w 0x16ac14a88430e52 0x24aa4cec9250a42 0x9ba4d1c6530286 0x48431e49a5933e) (w 0x11fc41d84a2934f 0x25e64bc861c8947 0x9bc4d4c2910945 0x24942d5899d0a42)) (q (w 0x23844d482689357 0x76407389ab0036 0x16ac4ce8521124a 0xf3c1cd83069353) (w 0x35c0b286510ace 0x38c00481830672 0xb7c29580bd0036 0x5c49282dd0112))) (q (q (w 0x138c1f1895081c7 0x9c44238221015a 0xd7c181811b01c6 0x17b423a84ad0952) (w 0x15642d385c50ba6 0x140c18886030bfa 0x195423684870d4e 0x14a432b86590c56)) (q (w 0x267429089250112 0x38e49382730b56 0x38a0c1c38d0c4d 0x76407389a90372) (w 0xa2c0a981d5033e 0x266c2d589250522 0x38e07381d9124a 0xb7632981430c39)))) (q (q (q (w 0xbfa16fc3891345 0x193a183c98110f2 0x11b432a439b85be 0xc1a2d3c1730ab3) (w 0x38c0b585ab04e6 0x169c23a4307924a 0xc1c28185fd0b8a 0x195c32c8655090e)) (q (w 0x14a4071815502e6 0x267429089250112 0xc1e273859e81c7 0x1c22071c0e30e51) (w 0x19fc2d545218316 0x169e39480e3072e 0x222f6c3a11191 0x17a433fc07700ea))) (q (q (w 0xc04115814101ba 0x5cc393826904de 0x7fc0fc81530516 0x1a9e03b874e8bd3) (w 0x8ac04d851904a5 0x11a423180dd05f2 0xa2c199833d12a6 0x1ca40ff81f902a6)) (q (w 0x1c9e2d5892501c6 0x74c03a88e104d1 0xa2c353872706fa 0x17a40ff81f902a6) (w 0x249407187290b56 0x11b415888fc8e4f 0xdec188834b0bda 0x9bc0aa81d306fa))))))) (q (q (q (q (q (q (w 0xf242f486550e4e 0x7e40a9828b0112 0xe34327892503fe 0x38c2d582050c3a) (w 0x2262d386530e52 0x241bd83550ef9 0x9bc3d081d302e2 0x7fc0fc81530516)) (q (w 0xc3c21f84628563 0xdec1aa831f07ae 0x1a9c33f800906fa 0x22432882b101ae) (w 0x81430e838d0c9e 0x24942d385ab0ca6 0x120a044c72901c6 0xd3c21742b1865e))) (q (q (w 0x169e1a784ac865f 0x1ca404487650b55 0x12e4269408981c6 0x39c00d807a81c7) (w 0x1cc04645ab83b2 0x187412686528bd3 0x17b606a826a849b 0x118a05dc0bb0c55)) (q (w 0x11143c246a78e76 0x1d9601180dc8e4f 0x128a3bec3950ae5 0x7fc17f44a382e6) (w 0x221c24f47a1854a 0x221e0a1865290f3 0x54a47ec20903ad 0x7c42cf49258522)))) (q (q (q (w 0xe2e1c58652924f 0xf741f1833d0c01 0x254623186528c03 0x2662401c80312f5) (w 0x5c40ed4953803a 0x266e06a862a9333 0x20220f6c1ed0c39 0x35c13548098742)) (q (w 0x12602489a0933b 0x2686236848708e9 0x1ea24d1c21309a5 0x125426a46158c2a) (w 0x26ae18b864e9353 0x19824d6c22704b9 0x5824d7c67902be 0x8ac13449b1858e))) (q (q (w 0x202623688089367 0x26d617f820d0a29 0x2240d385d50dad 0x216c2f884de8bab) (w 0x21122f8c22708da 0x17bc0e449b78922 0x21ec4da45ef89be 0x143c29184d69373)) (q (w 0x26e410989b5093a 0x148e25c815289af 0x57c42d877104b5 0x1dc611382e108da) (w 0x123c1af83b30b9d 0x138c26f8337030a 0x72423a8479095a 0x1be423681a70ee2))))) (q (q (q (q (w 0x1d542bd87670b96 0x57c113825b0aee 0x202c26b457785c2 0x15ec10684d28af7) (w 0x19a430b457b914e 0x11b436a877110b6 0x1a4c39986a28b9f 0x2242e786d50d02)) (q (w 0x192413988450dca 0x173c3214617931a 0x1cce04484370cd3 0x1ccc33187710d01) (w 0x9cc0a9828b108a 0x1b9431947338c92 0x1b963118641023a 0x19a409281210c31))) (q (q (w 0xa7414588450112 0x1ccc30b86e502a6 0x17a092c64904e6 0x17e08c81130086) (w 0x49402f824902a5 0xbec10b820708ce 0x1a0202fc4af0326 0x22447b41258b9e)) (q (w 0x740d681d68b9f 0x3fc31d46178006 0x19a6228864e8c33 0x12e425b805f09a9) (w 0x134202fc57b099e 0xbd617a84d18a3e 0x57c0e485790b9d 0x2243318681034e)))) (q (q (q (w 0x1b9628e84ce8af3 0x15e202fc2f500be 0x49604481250c1a 0xbd602f84d105fd) (w 0x172430984f708e9 0x4940e4856d0df2 0x1b54340846d02be 0x69c04486850cc6)) (q (w 0x49632481c5108a 0x133c13e84af0ee1 0x196432587c30c56 0x1924422857b0caa) (w 0x134617a8213040e 0xc0427bc51f099d 0x183616583008af3 0x7742bd84d10249))) (q (q (w 0x49617a82070426 0xdec257834b0955 0x1b5c030891b099e 0xaec2c386f90ece) (w 0x85c0ee81a70c32 0x4ec17a82070c92 0x1f8411089930602 0x17c17a8213040e)) (q (w 0x1bc40d382ba89a3 0x69c0e445878ad6 0x4ec30c85870e67 0x81c324847f02aa) (w 0x17c2bc82f503ba 0x10841e1859a8af3 0x145c231833d07ae 0xc040a084cf0a3a)))))) (q (q (q (q (q (w 0x15e4110826b09ee 0x8342bd84d108fa 0x22402f82f50426 0x14b2092c1250ca6) (w 0x26427144d191ea 0x6d411081610f96 0x192c42d88a304d2 0x8bc32a815f08da)) (q (w 0x18c0aa80f708fe 0x7740d386d70392 0x183c3b786110e82 0x1b54044852d0ae2) (w 0x14c410b861d08aa 0x81c09286490cb2 0x2662bd805f05ea 0x19d2092c0890b85))) (q (q (w 0xe8447842f589de 0x15e6272884889ef 0x161e29b85330d15 0x23c04581950435) (w 0x86e13d87fe832b 0xc0a2cdc2050605 0xa1c41545c38416 0x7ec10081528d17)) (q (w 0x72c00781688403 0x4c0b341698392 0x1ffe02a810e8ee3 0x5a62a0856102d1) (w 0x12a2415c1f11175 0x1d40eb48498ece 0x22ee48082b0914f 0x143a478c0890aa1)))) (q (q (q (w 0x106428848f58922 0x22c6458852c91ef 0x1882480c13508cd 0xa7c288498d871a) (w 0x124e24984d49327 0x24024dac63909fd 0x10dc45e4901888e 0x26ee044860a9373)) (q (w 0x15021d9c3b309d5 0x4d449d44eb8ac2 0x26d636a89b49277 0x4924ddc2c31375) (w 0xa743eb49bd844e 0x264e27789928faf 0x11d423c8337091d 0x1cec1b5830e891f))) (q (q (w 0x1e24234436b89a6 0x54c14f83008e77 0x2240d38776937f 0x119c222873a8eef) (w 0x137c1d984e2888b 0x1cee1df836a8767 0x119a49dc4471275 0x270e09c89c1888e)) (q (w 0x5a24e2c1431159 0x12ec42649c7834e 0xad225dc4d309aa 0x164047484d834e) (w 0x39c49e88e09393 0x24f60b988e504d2 0x12a24e5c46d09c5 0x752461c2af1186))))) (q (q (q (q (w 0xbca4e6c0e7035a 0xaf429247598eb2 0xd0c28849cf8862 0x274642a84ef093e) (w 0x12d23f4c19b0fd1 0x17e41d94827904e 0x5842a3822913a7 0x125c20d851293ab)) (q (w 0x1dbc256441b8536 0x9a24ebc46d0c1e 0x11a24ecc241048e 0xdae23387f306d6) (w 0x21ba4edc1390889 0xd3c3b6486f890a 0x27760b587088edb 0x1b5a09fc13f08cd))) (q (q (w 0x21ea2c1c1a70b06 0x277e18083050422 0x19223adc1e90eb5 0x8544ac49e183b2) (w 0x15442c6873e92b3 0xefc1a1841e8e7f 0x18aa4f1c5110a1e 0x7ac30549e58186)) (q (w 0x1ed63da863a93cf 0x177a4f4c18b1089 0x10ec2cf49eb8a76 0x14e4336443b887a) (w 0x3fc31f443d8cf6 0x19b60b787088c7f 0x272233dc4910a25 0xd7421649c9841e)))) (q (q (q (w 0xd7621a860f0e16 0x22a4f6c4b70329 0x16408a49ef80b2 0x154036808a93e3) (w 0x27d602d811093e7 0x27c24fbc4ed0a21 0x2cc07849f185aa 0x27ee0c8870893f3)) (q (w 0x27f605982d30225 0x86a42ec29710b9 0x26a24ffc53303d6 0xd144124a01842a) (w 0x279a1a2c0f501e2 0xfac28149e78a6e 0x54a501c53904f6 0xb4c0a942a18542))) (q (q (w 0x20560938814940b 0x281e11383a109c5 0x23a40ac5391029 0x150a504c1dd00c2) (w 0x12dc3fb4a0b8206 0x282e0808a0a941b 0xaea497c155125d 0x161629484e30b0a)) (q (w 0x54a31ec4370c79 0x57c4b041b7836e 0x7b60f68656941f 0x14b2465c2cb1195) (w 0x872508c1a71146 0x1872509c14f02a2 0x206418048d791ae 0x83610682fe942b))))))))) (q (q (q (q (q (q (q (q (w 0x18ea50bc12d0c55 0x195a090c62b0242 0xa3c4544a1985be 0x84409b89389437) (w 0x4ae095862a9273 0xa443764a1d8c3a 0x28864ec8708943f 0x120a43fc2d110fd)) (q (w 0x1352131c26307b2 0xd9c2694a2388f6 0x1c92512c6070d76 0x4dc36e4a27838a) (w 0x28a602a808e8dbb 0xca444a83250d79 0x211c01288ee912b 0x53c3364a2b8bca))) (q (q (w 0x20ba516c2910cdb 0xca41f04a2f88f6 0x836167820c9463 0x1494519c4cd0131) (w 0x28d61658985048a 0x9a43f0818b05fd 0x1f84002822c84d3 0x13bc384819102f6)) (q (w 0x44a51bc9670a22 0x24e440c4a39826e 0x4ac30e81371102 0x246c36c48198242) (w 0x28f60e281ed1477 0x224357887f0f69 0xa5406f84d71032 0x13b451787088f6b)))) (q (q (q (w 0x259c288865109de 0xa543da83e507da 0x21fc21b863a87db 0x1a8c1cb861d0f6b) (w 0x195c1f68a3707ca 0x71414a84d71032 0x4821f6c0df0112 0x187226bc11b0f7a)) (q (w 0x4ae090812b0dba 0x13ec26684e50a49 0x54c24282cb130a 0x1aba3dec20d0132) (w 0x10c43de87b58f6a 0x15442fe83f90d46 0x19b404483ed0cb2 0x195a3dec0df09ae))) (q (q (w 0x14940a584b9091a 0xcec21883610ae6 0xb3c09581af0d46 0x13fc0a984e509d2) (w 0xa2c14887530d6a 0x15442fe87bd04e6 0x19641fc80df0112 0x28d43f0412b87da)) (q (w 0x12bc4d1820d02a6 0x19540e2846d10b6 0x78c16388a28677 0x21fc0a5863b0342) (w 0x13a430e82890ae6 0xe5c1c986b509ce 0xcec32b84870d6e 0xfe4351843106c2))))) (q (q (q (q (w 0x224307876f0a5a 0xfb432c812b0caa 0x195a0d0c0df09ae 0x1ad4242848700be) (w 0x4ac32a81a104e6 0x2241f6865907f2 0x8c1eb879c80bf 0x6860e0821c8257)) (q (w 0x1e8a0f1c7c50f51 0x93c421433b819a 0x940bd43ed9426 0x135e2908304804b) (w 0x1b8a3a9c98f0fc1 0x18aa3cec0d510a6 0xb443d6805f80be 0x193c35d86508f47))) (q (q (w 0x10ac2c0834b0742 0x18ec21b86190b7a 0x22436485b90f46 0x11d416289b08b7b) (w 0xd4c24282b90746 0x26421b86190856 0x12b40d3863b0112 0x1b242dc846d034e)) (q (w 0x183c3b7852d0a9e 0x16f432a86110b92 0x277a2dec0890f46 0x16f43af47a3827a) (w 0x17c14987a30c3a 0xade04482b680bf 0xaea15cc0890571 0x22415a42bb8112)))) (q (q (q (w 0x16f604486d6856b 0x1b1a226c44d1371 0x14bc4a246c78a6e 0x160e04485828ebf) (w 0x27fa3adc2db0eb5 0x2243e547ad85c2 0x86e16c821a8f7b 0x26b23e5c0891161)) (q (w 0xb6c36348198112 0x114622885808d8f 0x1d6a2c0c0891099 0x113c0de475b8a66) (w 0x86e299821a837b 0x14ce40f801f11bd 0x19141cb84370c35 0x6ec0a9461b8d46))) (q (q (w 0xb2c50989848377 0x207e10889688c8b 0x27ea306c28b0c19 0x26447d814f0522) (w 0x15cc259814a909b 0xe54141828909ce 0x132c35a84fb0722 0x184c2a586110bfe)) (q (w 0x13ee02f8652872b 0x15ce32883ef0c55 0x1852429c9ab0ca9 0x134c0f648a38112) (w 0xc5418348b183ba 0x15141d0889f10ae 0xd7c45881cb00c6 0x11b44eb885b095e)))))) (q (q (q (q (q (w 0x194431583ef0c3a 0x14b42b886c90f8a 0x69c04486130ece 0x79c144818880c7) (w 0x52c24281550672 0x120c2a185450b3e 0x10e416382c508fa 0xc4432a8353069a)) (q (w 0x18c21788bd0f96 0xe8430c889f034e 0x16e445180bf0182 0x224364852d0f8a) (w 0x50c30e813b0c76 0x194c0a0862b07de 0x18e328865900be 0x1c240aa81a709a1))) (q (q (w 0x50c322808903da 0x18c2bd8295038a 0x7b4508406389f6 0x1fcc21040bf8112) (w 0x246c36b40c188d2 0x183426b41898112 0xc04167815300c6 0x271a183c0630c1a)) (q (w 0x13a437c848d090e 0x6bc4da86130d6a 0x1a0c0a986390112 0x71439443158d0a) (w 0x1bcc45084688673 0x1be43cb81890873 0x54c10583390c26 0xa4c0ee831508ce)))) (q (q (q (w 0xc0c12a805f04e6 0x18c30683070522 0x626183829110f6 0x287c183c72302a5) (w 0x62219cc60d062b 0x626031860d062a 0xb3c384818b02a5 0x62414a8881060a)) (q (w 0x302031c0630c1a 0x3063cb84691142 0x6262f986910d69 0x19f218ac0ff0c85) (w 0x24f432444d787d6 0x17ce46b86528a87 0x18920c8c1911399 0x268432a4625871a))) (q (q (w 0x1b5e0aa867d8cae 0x1e5e384818b0ea5 0x1fce25881590d61 0x1a4e355813d0d25) (w 0xe460a583910ef9 0x2772355ca130f2d 0x13ec324477d829e 0x18438a891a89f7)) (q (w 0x119c10b873a9143 0xa443be48a388d2 0xbec44386aa9163 0x10e2355c64900be) (w 0x54c1058a3b0886 0x14b42b8865308ce 0x18343cb87290522 0x192402f81dd0d56))))) (q (q (q (q (w 0x11d427487f28873 0x13f41fa83fb10b6 0x6bc348874d08da 0x1a0c34086850c66) (w 0x17fc307876f02a6 0x21da27ec6110b92 0x3c1fa83fb0962 0x1d3436c885b0fc6)) (q (w 0x18ac236867d03da 0x15c432486570cb2 0x1724307876f0a5a 0xf241b886550c22) (w 0x15c427e8143147a 0xa4c14887290a5a 0x17c17f898504e6 0x3e21c864900c6))) (q (q (w 0x1a0c340869112c1 0xfd40a180be87eb 0x288430881550b92 0x3c15e82f70e52) (w 0x2492007c64900be 0xc0c3068305059e 0x1f82007c439001e 0x47430e40bf900a)) (q (w 0xe4208ec62b0c76 0xa2427383918966 0x62431186b70ebe 0x1ab434086850c66) (w 0x195c31c86130a96 0x51c16882ff03ba 0x26043be8153045e 0xbfa0a3c00f0112)))) (q (q (q (w 0x54c0a382cb040a 0x51e00789810efa 0x1d7c27381810721 0x184c2a586b70e9a) (w 0x188c34186850d02 0xbfc0ee861b07ea 0x17240a9822f0596 0x3c4c0877d0c22)) (q (w 0x194c26b86588313 0x51c09e81330312 0x22720a3c0890236 0x1b5c13741898f8a) (w 0x22aa0c4c189017a 0x62431084e70966 0xd8c11c86570512 0x18c44b286288313))) (q (q (w 0x12bc29284310312 0x16e40ee82f90ebe 0x4ec32b86550286 0x1a7c3a684e50282) (w 0xbfc30885c90bfe 0x152c32b877d10f6 0x15cc36486550c26 0x3c0a381410cb2)) (q (w 0x1d3432a41478112 0x19642b986570cb2 0x2240a382730526 0x6264588152828f) (w 0x54a11cc1ff0609 0x3c37e836392e2 0xd8a0a3c1470c1a 0x26021b1c6fd0c1a))))))) (q (q (q (q (q (q (w 0x1a040a9874d04e6 0x13a427386b08723 0x9cc35a84ff091a 0xe4c0a981af1302) (w 0xe461c886a306c2 0x189c09b84370c8d 0x46c34286a3072e 0xfd60aa83f487f7)) (q (w 0x18cc31186910729 0x25ac10281dd0d5a 0x22c404483fb0722 0xfd21cac00f0236) (w 0xe5406a826f0d5a 0xe44145896b040a 0xfec30885c91162 0x3c0a3811b0112))) (q (q (w 0xe4600783630cae 0xe5618881550e61 0x35414983e104de 0x17241fc83e50c56) (w 0xe4434980890c22 0x11e21fac653028e 0xe6418884e30e92 0x19621fdc3dd07c2)) (q (w 0x55435943f587ea 0xa4c1f0826f0622 0x1a1c34b808901aa 0xfd41b1429387ca) (w 0x3c0a383910526 0xe4625e85248527 0x20ba1fac48710d9 0xfd4292831108c2)))) (q (q (q (w 0x26440ee875f095e 0x26040a982cb12d6 0x17242a5827309ca 0x1844309874d0d6e) (w 0xa4c32a88b10112 0xfd632c800f028e 0x19fc1bf805103b5 0x36406b83110012)) (q (w 0x11b41fd81550fc6 0x172430787550cfa 0x1f8a21cc0890c22 0x193c30c834f105a) (w 0x16e42e4843908da 0x4ec04486c90c22 0x51c1fa83e50526 0xd8c32a8659001e))) (q (q (w 0xc1a007c657001e 0x21bc39241478c1a 0x8f2149c1430132 0x88c1628283015e) (w 0x12b41af882709d2 0x7840f381a710b6 0x18ec315861d08da 0x1304149891b0db2)) (q (w 0x50c0a0813b0c92 0x172432a86590ede 0x183c30880d90ae2 0x1924031884d0a5a) (w 0xce427d800f0112 0x25ac0c440af801e 0x2bc0c4c20711b6 0x15bc51e400f801e))))) (q (q (q (q (w 0x2254057c6490e52 0x18c27d8143001e 0xb3c2e1423d8c92 0x22540a980af0507) (w 0x1924031860d145a 0x128a057c00f047a 0x2be00780af1162 0x88c3b788270ed9)) (q (w 0x183c1c181e703c2 0x3fc29688dd0f7a 0x69c31d864f0c3a 0x22842f580890982) (w 0x18c27d813b0286 0x51c00780af0c92 0x18e00780af145a 0x25ac0a3c0e302a5))) (q (q (w 0x2bc5168063040e 0x11b41fd400f801e 0xdec02881d680c7 0x24602c809080a3) (w 0x5ea057ca170c99 0x354031418f831e 0x9c4056884680c7 0x79e0358a2883c3)) (q (w 0x18aa11ec6150ca1 0x19544b7858f050e 0xa4e324800f0c9a 0x1944162c3eb0479) (w 0x22405e829301aa 0xa14140895e8527 0x179c3638703071e 0xc1e2a889e70b1a)))) (q (q (q (w 0xc419cc82513e1 0x23ba0cac08b032a 0x652149c0070526 0x18ec491805500da) (w 0x193409380af07aa 0x3c149811b08aa 0xa4e007864c832b 0x20944f88a050225)) (q (w 0x1ada1b1c02f0062 0xe4c18383f109ce 0x2c409880f0860f 0x1954183864881e3) (w 0xd8a183c0890526 0x18ec06680f10162 0x9cc00480af07aa 0x121c08d84550d6a))) (q (q (w 0xc1c093865508ba 0x22400781950526 0xd1e1f28346832b 0x2363dd818f0119) (w 0x1d3417281a70f95 0x192407e845d0caa 0x2240ca864d060e 0x1d7a0c7c657001e)) (q (w 0x7c42a3860b036a 0xa1414083b50b3e 0x15442f3874d0d6e 0xe3c1c98655032b) (w 0x55442341b58d46 0xf8418886550e62 0xfac1fc86511336 0x172400381b507ca)))))) (q (q (q (q (q (w 0x224007864d0c22 0xe3c1c98194836b 0x55446341958d46 0x1cc1be83110e62) (w 0xe241cb866b0c3e 0x782183c6110b92 0x35c1a383e1072a 0xf941f586510012)) (q (w 0x18442e48307032a 0x63c044800f0caa 0x49c31d4195836a 0x46c3ff81b58c9a) (w 0xc1e11682410486 0x9cc18386d10589 0xf5432883eb0e9a 0x20e43a6438388aa))) (q (q (w 0x9ac0aa827308ee 0x17242438307108e 0xce40a9438f8c22 0xc441f083398816) (w 0x46c0aa816b08ee 0x3540da845507aa 0x11743a64395815e 0xe0c06a838e872f)) (q (w 0x195422a83d5015e 0xd8c07843838012 0x19441f5874d04e6 0xe54137438f8162) (w 0xfd605780cd0676 0x1d341ca81e1068d 0xe3c1fa8273051a 0xf5424386110b92)))) (q (q (q (w 0x2bc06681b508aa 0xe0c32a800f0236 0x6540c78089001e 0x194405e82c4831f) (w 0x90c1a281188707 0x46c135822d0482 0xe0c0da80af000e 0x19441f5874d04e6)) (q (w 0xcbe197866a868b 0xe6419782e50249 0x11dc18883e306fe 0x17b4137822102aa) (w 0xe5c05780d504e6 0x18442dc85c9068a 0x11c32a84870d92 0xcbe07e804f0086))) (q (q (w 0xd1c32a86b90e99 0x2405480a30156 0x224007818f065e 0xb04244418f832a) (w 0xa1c345827f0d6a 0x195a0cac5510b1a 0x249a0c7c659031e 0x4941c983af0462)) (q (w 0x113417786a306ba 0xb0c21b881501fe 0x1b242dc85510b1a 0x2a43c841258112) (w 0xcbe16d873e8463 0xeac18583b71329 0x19c4031862c868b 0xd761d089ca80c7))))) (q (q (q (q (w 0x1d621bfc6b30ce1 0x193a1c1c37f0bea 0x2f4477438f9082 0x1b243e280070f52) (w 0xe56044865107d6 0x17fc32687b10175 0xf242a8858d0c22 0x1c0c7800f11de)) (q (w 0xfe44cd88ee872f 0x2240038395072e 0xe5e00388ee872b 0x1c821a2c34511c5) (w 0xebe359838f0622 0x55403a804903b5 0x1b243e283af071e 0xebe32883eb0caa))) (q (q (w 0x195432681950c55 0x1a8c21a843301aa 0x45c3598642832b 0x9cc135822d0486) (w 0xdfc30582f3057a 0x75c022831103ba 0x1240aa837b06fa 0x6541a2884700ea)) (q (w 0x1c3518431086e 0x1162a8858d075e 0x13e417981dd00a1 0x163430885c908ee) (w 0x55432a80750aa2 0x18c1a288470622 0xf941fc899b07c2 0x18442e48741008a)))) (q (q (q (w 0x3c04483af000e 0x17ec1874045872a 0x275a031c88d00a3 0x165c29d81a706a6) (w 0x1ea444f8015066a 0x8f405e88ef0126 0x16fc22f84350866 0x1b243e286510aa2)) (q (w 0x227a11ec6950c92 0x8f2121c6090622 0xd44217423d801e 0x157c29d831d0206) (w 0x227c00a83350b2e 0x241d080930f52 0x16e43e28651047a 0x10d421980450d92))) (q (q (w 0x1a542a885bf08be 0x1cdc028423d801e 0x1ec432643518c56 0xf7447188a506a2) (w 0x8f400480d70bca 0x63c02285fd0b1a 0x8f600786950aa2 0x266c1f08a2b068d)) (q (w 0xf941f583f90ca2 0xd9c3c1423d847a 0xe5630483770612 0xe3c33887b10191) (w 0xcd42cb8555072a 0x1ea444f8311002a 0x10d4004809304aa 0x16342fe87c50866)))))))) (q (q (q (q (q (q (q (w 0x63c2a886c90d46 0x11432883eb0112 0x22341a84015801e 0x9cc47d87588127) (w 0x2b40f0899d02d6 0x35c3d8809311c6 0x16342fe82930112 0x63c00480890aa2)) (q (w 0x24e022823d002a 0x162c13980890705 0x784188899d02aa 0xf941a383e1015a) (w 0x5400480d70126 0x560c78045001e 0x116101816b03a9 0xd12049c0ad0fc9))) (q (q (w 0xd3c33c423d8d82 0xa4e1d0838f085e 0x219407e865106f6 0x1f1400a8109008e) (w 0xd4604486c90b72 0x21941bd81950689 0x22400a8109008e 0x14920cac351001e)) (q (w 0x2ec11e435185a6 0x4241f5865107f2 0x90a05dc015032a 0xa4c1ca83330612) (w 0x3f436485b90f8a 0x28c04480ab068e 0x19440c780150176 0x162c3ac837e832b)))) (q (q (q (w 0x2674138827302aa 0x63c2a8858d0622 0xf8c00780890152 0x2ec05581950146) (w 0x11443274015802a 0x22c1a083328177 0x193a0cac06d072a 0x654121c65510c6)) (q (w 0x11541ea81b500aa 0xfac00a818f0236 0x2400786950ca2 0xccc19e88ea832b) (w 0x2c41f58243072a 0x6d434a8651019a 0x63c0078195015e 0xf520cac0150236))) (q (q (w 0x9b2149c4551292 0x234149828d060e 0xd1402a806d011e 0x11541ea811b0012) (w 0x23605780d5036a 0x3cc14682970671 0x2c406a836301e2 0xf540da8195011a)) (q (w 0x63c22a800f015e 0x3ca046c0150236 0xccc19e8341013a 0x2f436083950012) (w 0x194416283eb0486 0x27634a80af0236 0x2bc06a823d0011 0x2bc04e80d50462))))) (q (q (q (q (w 0x540c7800f011a 0x27623685a6811b 0x8240da811b03cd 0x3c622a800f07aa) (w 0x1f2412186cd113d 0x22422a83d50ca2 0xd3c1cc8828832b 0x18c236864f11c6)) (q (w 0x1c2c3b781950e6e 0x1844307854d0e82 0x2240578009019a 0x54046865501e2) (w 0x270200ac00f031e 0x1dc46340638276 0xeac3c3407782e2 0x36433488e7000a))) (q (q (w 0x14299408d8e56 0xf6435f86a0819b 0x1c1c37d815281e3 0x79e38886d4832b) (w 0x79a118c40310e5 0x9cc3c5423d880a 0x2b40f0826b02aa 0xf9424383a90756)) (q (w 0xf8a121c6d507fa 0x1cac04686df12f6 0x69c32442938cd2 0x14940cf82f903ae) (w 0xd2c1b38375095a 0x262c03c42c58cd2 0xc1e13580090456 0xdec1838075072d)))) (q (q (q (w 0xa1c32687a5058a 0x1dbc2fe875d04e6 0x1f8c27285c70b8a 0xa4c18883d70d52) (w 0x19a4046878508ce 0x1b54203862b07ca 0x1cac32a846d0486 0x1bcc32b86d508c6)) (q (w 0x1cac33486d50462 0x90c11e86588487 0x1b5439586690462 0xff42018050847b) (w 0x3c40044243880a 0x1dfc18f80d707b6 0x8f436a824303ce 0x35e334808d0e56))) (q (q (w 0x22078c33f0661 0x21c2f540a7814e 0x119c4748173144a 0x101420188850d7a) (w 0xca41be804b014e 0x35c04686d50d76 0x1442046c6690e56 0x29e3fa889504c6)) (q (w 0x192a06bc7e90cd9 0x50432641e7811a 0x1b5413e827b0c56 0x225c269423d83ce) (w 0x23a438a860706ce 0x1b52131c8950d76 0x8bc2ad42938486 0x7e40ff85a302a6)))))) (q (q (q (q (q (w 0xbcc19a864d0636 0x12cc0cf81d503ba 0xddc1a584a7095a 0x57c0b183110c92) (w 0x11d43f1848b02aa 0x17f42c985c50ba6 0x195c3ae84870c06 0x98c32a846d0526)) (q (w 0x119c1f2811b047a 0x234295852708c6 0x19a41b8872b089e 0x1f7c32c86d503ce) (w 0x1942046c72b0daa 0x1bcc046416393ca 0x19a4395888d0daa 0x79e0018356811b))) (q (q (w 0x154211ec4910fd9 0x6c1f04263811a 0x24ac32b401f803e 0xb1650e86528527) (w 0x2472183c9870ca5 0x17b218dc08d02be 0x23447843318536 0x8e615182388673)) (q (w 0xd0638b85870ce5 0x7620dac1b50ca5 0x33c07943478412 0xa042a043638162) (w 0x14d429c867286eb 0xe0e0d382ba86ff 0xe3e32c852f0cad 0xb120c1c52f0305)))) (q (q (q (w 0xada1cbc11b0b36 0x100c37943a98c32 0xede046860a875f 0x1934315811f0c75) (w 0xf8e203846887b7 0x23121fac08d0add 0x1c9c234417582ea 0x10e609982ac87f7)) (q (w 0x11361dc83bf0fb1 0x86a227c08d0c21 0x48c30e421b811a 0x23435241238c76) (w 0x1f64226876888ef 0x122e401827088f3 0x117a1e6c08d0799 0x234216445f811a))) (q (q (w 0x10ae046842a885b 0xf42214c08d0851 0x2341e943d1811a 0xf3e04683ce87a7) (w 0xdca217c08d085d 0x2343514373811a 0x139e04687cc89af 0x14b227dc08d09fd)) (q (w 0x23430744fd811a 0x149e04686c889ff 0x1ef2295c08d0c25 0x23418e452d811a) (w 0x14ce04688bc863b 0x215a2a5c08d0d65 0x2343e84551811a 0x15ce04688ec8adf))))) (q (q (q (q (w 0x1dda2c3c08d1375 0x2344eb458b811a 0x134604684d08b1f 0x20522d1c08d0f95) (w 0x2343d645bf811a 0x171604689e68b87 0x17a2e9c08d1379 0x2343a6405f811a)) (q (w 0x17b604686b48bd7 0x52007c08d001d 0x2341974015811a 0x63e046818e865f) (w 0x492264c08d0991 0x6c4cc408d811a 0x1f6c1b3880e824b 0x1f141e845f589a6))) (q (q (w 0x58e0b1864a8c0f 0x182e29487b3079d 0x25543ed80031215 0x7600e817c8c1f) (w 0x5f4073807b03b1 0x33600d80cc8c23 0xfce1f983f70b3d 0xfde13981dd0a85)) (q (w 0x184e14789770a21 0x5d60fd81750561 0x372115c22b1339 0x72230ac003000e) (w 0x70c08a461b8302 0x125414b819c8c3f 0x13b43f7419d82de 0x1fdc0e087aa852f)))) (q (q (q (w 0x5a630d81688383 0x270230dc967001d 0xb6c2e246218236 0x14b60d3852c8b8b) (w 0x10ba092c12501b9 0x11da313c4e3103a 0xe8421744778742 0x190e28a86588c63)) (q (w 0xdba323c9eb0969 0x1bca334c3550a32 0x19d4118c4630462 0x143417a81528cdb) (w 0x244c24d86738972 0x1a1611886ee8cfb 0xdfc34185370cdd 0x23fc0a8899086ff))) (q (q (w 0x3a43cf80a70556 0xdfc23484ed0a22 0x29e1a088711462 0x3a633885770cbd) (w 0x198a345c247123d 0x3a2348c6810aee 0x1924074c6910a72 0xa3c004817d01ce)) (q (w 0x12e426681530d36 0x13041d283b90a4a 0x1e7c286823109e6 0xa5c276851104e6) (w 0x194a053c0a70cda 0x1a1432684050a72 0xa5e469821882fb 0x14921d2c1d30905))))))) (q (q (q (q (q (q (w 0x8640a888d30ec6 0x134c2678495074a 0xc3c1948715096e 0xff420180510de6) (w 0x1a140be86750682 0x20cc3bc839482fb 0x19d41a084630de6 0x86633a84630a3a)) (q (w 0xe9634085390ce1 0x20421dcc9090c11 0x1eac26a84b70936 0x183c292466d89a6) (w 0x126c24884cd0a0e 0x19cc267460f8cda 0x21640be868b0c1e 0x19ce10c88af0432))) (q (q (w 0x1a160d389050749 0x17c2348c4cd0a25 0x198c13b8275104e 0x1dd450345f18a72) (w 0x69c2f8865f08da 0x7f4324875301d2 0x13942778153035e 0x118c21e83a50a22)) (q (w 0x20341ab835b06ca 0x133c3ed849d0696 0x19cc34889130fee 0x13cc0be84c10cda) (w 0xcfc30443658432 0x110c18782190a1a 0xd941bf8463087e 0xd941bf84630a32)))) (q (q (q (w 0x19d442c868a8433 0x17c6452821886cb 0x23d43a281d308fd 0x70425b830f0782) (w 0xdec33684910fee 0x8642f8870f0fb6 0x14dc326467382fa 0x19ce339868b8cae)) (q (w 0x141424e82970a49 0x5f425b866d099e 0x17ec40742978432 0x51428283508d23) (w 0x7f410184cf02a6 0x5f4348834086a3 0xa5a1a0c6730be2 0x5f420c866d06a2))) (q (q (w 0xd9c45685f1110a 0x19cc1a082190f12 0x1bbc32685370cae 0xe8430c88c8852f) (w 0xc4447a8365022e 0x182402783c10786 0x12dc1b48357061e 0x10f43fb81c1110a)) (q (w 0xf940be867506fe 0x19cc1a585f10432 0x3fc464404f852e 0x283434541178742) (w 0xa5c10c817d8f12 0x118a027c04f0e1e 0x21c1be417d82fa 0x11a437984d31066))))) (q (q (q (q (w 0xa3c13980e88433 0x54c27987f70a22 0x82432482190cea 0x134c2678197041e) (w 0x1304027851d0a32 0xd9429240e98d16 0x83c0a982f50a22 0x118c33a895909a6)) (q (w 0x866345804f01d2 0x183c12480a7078d 0x54c187850d0a22 0x12e425b851f0a2e) (w 0x19d44ac867d0432 0x1a2c02780e908c6 0x21143b38684814f 0x13342d6864910aa))) (q (q (w 0x10f4336889f0412 0x54c304884f0622 0xf9425784b9096e 0x13c33a8959014e) (w 0x79c43540e98d16 0x79e304884f121e 0x17242de86cf08e5 0x8662ee85d70ae2)) (q (w 0xd2c1b7808106f5 0x69c0f38219095a 0x12141d2864908da 0x133c3fb81dd0412) (w 0x13c33a80e909a6 0x17ea040c0a70d16 0x83c40683570a2a 0x229412185f510d6)))) (q (q (q (w 0x13c040868b014e 0x3a40be870e81d3 0x145433a40818102 0x20439d86f3041e) (w 0x13c34580a7114a 0x19ac29c8676809f 0x12bc2d74081809e 0x11b418b84531082)) (q (w 0x15a41c38622814f 0x114421783b108b2 0x54c11783b30566 0x178410481fd0aca) (w 0x68c0d384b50c92 0x16e43b787550b4e 0x13cc23985cd0b8e 0xd3c1bf84c10cea))) (q (q (w 0x189a074c46d0102 0x191a0bec3a30452 0x11420d1c1a90346 0x16e410cc2b9139e) (w 0x169c2ee85db0a9e 0xa5e1a7817d0346 0x16dc3a083b509b9 0x165c2d3839d0bae)) (q (w 0x40c080853b0346 0x3a41898319052e 0x11b4040837f0982 0x8d41da877281d3) (w 0x129c2eb8741084a 0x40c0d482188347 0x5f6080817c8353 0xe7421781a30851)))))) (q (q (q (q (q (w 0x5f42a285f90b3e 0x11cc00b83130352 0x153c2e485b908ea 0x129c2ee85d70bb6) (w 0x1214282849d01d2 0xd6c25b84d3099e 0x11b4053843d109e 0x19d4279837f07ca)) (q (w 0x5e1d28081069e 0x1fdc25b884f0fd9 0x19d402780170922 0x89c2f7401786fe) (w 0x1c3a040c52902be 0xbaa074c0170f12 0x19c431a866504f2 0x5f436887a882fb))) (q (q (w 0x16ec2da85930a9a 0xb4c1208315085e 0x19e40a983a1069e 0x5f615e804f0a52) (w 0x2f423a871f0f51 0x9044ec826b02aa 0x6a6113860a8347 0x68c33080c304f2)) (q (w 0x19ac31783a108da 0x5f40a9804f014e 0x1414285852511a6 0x46c0ee8485032e) (w 0x12dc45684d3099e 0x1944074823d0886 0x13c38784050832 0x5e345801707ca)))) (q (q (q (w 0x13e223813908c9 0x1432053c5190a19 0x1da41d340e992fa 0x68e28e84d282fb) (w 0x190c37984b91225 0x118c38784f30d16 0x54a00bc6ef002e 0x13bc3f382198382)) (q (w 0x98c41e42358fde 0x133c28b850c847b 0x90424e85228483 0x90424e815284c7) (w 0x1bcc1ea823c852f 0x5c13985070a4a 0x19a418742b38936 0xacc28842b989da))) (q (q (w 0x6fc10781dd0572 0x234c00484d30112 0x90424d8263052e 0x11cc18887248567) (w 0x19c4236844f0b92 0x121400b80890566 0xa5c0fe820f0482 0x183a159c26309a6)) (q (w 0x1eec38485e51112 0x1842de42b989a6 0x33c1ee878d06f6 0x141c155860f0a4a) (w 0x134c0ee849d0936 0xaae00b852b0df2 0xb4e23682270cc9 0xf741cc84dd09c2))))) (q (q (q (w 0x194c2df864c85d7 0x28c04d87350c76 0xc3c1be890d05d6 0x144438984e509da) (w 0x113c3a0849b0556 0x14ac37c85bd00c2 0xacc15c865b0c92 0xa5c469824103fa)) (q (w 0x5c13184d303ba 0xc4443686548147 0x1be42de806106fa 0x1924227852b0b92) (w 0x90424280170cb6 0xa5c26981fd03ba 0x183c05f42ab84c6 0x134c34d81fd11a6))) (q (q (w 0x28c00282ab045a 0x28e1208263052e 0x28e05181510a29 0x28a120c3a107a5) (w 0x16cc32040a3846a 0x193a11ac0170cde 0x7ac11e42638146 0xaae47984fe852f)) (q (w 0x1b9a159c80709f9 0x22e2015c02b01a2 0x1d9c29542b9848e 0x75c00e81d485d7) (w 0xbd620b87c6803b 0xa5a189c13f0de6 0x2978a6e 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,220453289410566),(7,136352395354240),(10,74961887142613322904313953),(11,1572993),(14,8486322025807343861928),(15,118761685377159),(18,1035937327380496551),(21,6752269527285920596103),(22,65289410570967669760229511),(26,896308694488260742),(34,1085468127255675049),(36,13892935819),(39,123709554925713),(40,1117025214175805640),(47,869295341987176495),(49,15101075613),(59,932345739924816007),(64,319423592784867597357481844778),(68,63),(70,4722875442958214365213),(72,6494033124652764766344),(73,116010826260627),(76,16175136961),(78,199018517487658),(81,1121528812863611072),(83,136904768725208),(87,105563317608481),(92,544757697290793403921059741836),(93,190229336784922),(95,8486331036855090684078),(96,9150598488137732980888),(102,14429577351),(107,15503646889),(109,7969961829223346929810),(113,16174678189),(115,96768768655499),(116,75264635318065312367788238),(120,1049465170840576134),(123,132504104632497),(125,1099010816069042349),(130,1278107),(131,2810167),(139,396364600931041309),(142,85772108693537),(144,85772108308513),(145,85771571175457),(146,64684283645937042022654098),(149,119310837670039),(151,123154966519841),(159,123709823328401),(163,132503232184488),(165,222104838832168),(176,31131758528153741401669642),(177,117659959230487),(180,50180425800181940729301195231133532202),(186,69823362217046124644319377),(188,8523364149785366216838),(190,8486475167988299972808),(193,1116971881083052111),(196,132504104657071),(199,74962256289190918019350625),(200,1049435481946030249),(202,7121253956603356496011),(206,72846303851798961763590289),(208,8855504605810728960144),(209,16175046832),(212,38991104701387015081877526),(218,123158188490785),(219,98967926169768),(221,130304208887976),(222,441401147832811542),(224,136905372786861),(240,116010759012502),(241,235851150450710),(243,1121522765616767180),(246,131951059410991),(248,1842034374364004401),(256,98967926202513),(262,132504104665261),(268,1121528813870022824),(269,544971292731113504),(271,8855301946026721869968),(277,968375087236817043),(280,123709555400911),(282,792349332072794133796280008736),(284,869290946692645017),(286,4722659250934043246624),(288,188022327394326),(289,1085493969134756055),(294,15034073232),(305,1121528812863488078),(308,69520355917831526730317998),(319,11806492703664101392409),(321,106114483224721),(329,16107307087),(331,4169256928722756689952),(336,1121498023584923801),(340,1121523315305160857),(341,576524529481269298),(344,1040449175492542598),(345,4722659250934311747616),(346,172627352502314),(347,172627352502298),(348,136904768463029),(349,172626681348122),(354,123155504037921),(356,106115020071065),(361,126456051818547),(363,67707852753721205614714937),(366,106113677393936),(367,106113677533263),(373,24361566270),(378,123708548259985),(387,16107962447),(393,15100747921),(397,38689426536200734379425806),(398,846849518089030855946956030024),(402,127008090284233),(406,127007486042247),(407,4722659247634904252433),(408,1121514516997619865),(412,3383424),(413,828762948898070675),(418,8486470661086043586694),(419,1085463728604979342),(430,203416564064306),(433,65289927079803932852248712),(437,132506252083360),(441,1504245711217672206),(442,14315218372491477352488),(444,968387732895309959),(449,172626681389082),(453,15033032721),(455,16644964481),(456,1098999269116313773),(458,1117025214175764678),(459,8265010643115799937057),(461,113262650990705),(468,172633795035186),(471,123709890961623),(473,13726043988679308247090),(475,4722659250934311682080),(476,1040455223813464268),(478,113812943519882),(482,1121520015226929305),(486,1540279456911474758),(487,1540279456911474710),(488,1540279456911376406),(490,123158188392481),(493,105563586494497),(497,123709487841433),(502,616568195125877223662843969680),(505,1837521980254421017),(506,20335034430),(507,1040432123062132782),(509,1013431426622947485),(520,15100805273),(521,136903761952921),(525,1121523314298642585),(532,190221686292554),(533,190221686292506),(534,190221686226970),(535,190221015138330),(540,614076596982460083579682824349),(541,1837521980522823709),(544,123709890822301),(546,136904298463389),(550,8486497687635838484680),(551,28186771518),(559,12987084341976316444704),(571,576511335677280282),(572,8486497688185728516296),(580,36573880323514957748928556),(581,7932924208295196278922),(583,891425031574052344718489354278),(585,132506654941360),(593,9150666051476381884584),(605,1121528812594921645),(612,316949224232461206070567043104),(616,4722645732437975711782),(619,4722803382616941117472),(627,4722645736836559159318),(629,162181455118376),(635,203417436479543),(637,4722911482202137542712),(638,28992077886),(639,27918336062),(650,16712081580),(656,828762948831158441),(659,28723642430),(661,28455206974),(662,70372100005914),(665,190221686292509),(669,213856219643910),(670,11879669898),(671,216055242899462),(672,213308745809960),(673,1040432681274703918),(674,224851335921670),(675,224853617901608),(676,3449143),(677,576517381850382374),(678,3449175),(679,3547451),(680,576524530555174974),(682,3186967),(684,1884259),(685,216057524879400),(686,220455571390504),(687,3187015),(688,3186983),(689,12886392895),(692,218258695880776),(695,3579082729848245305369),(696,3547439),(697,436884901674221593),(698,3088695),(699,4427723037477165260847),(700,136901546647641),(701,16712081601),(703,3547447),(704,172627352502319),(705,270242369075625998),(706,4759701368863879151642),(707,576496489652813853),(708,13208332681418425950255),(709,70372771119151),(711,576517382118817834),(712,1121526065158389941),(713,3547457),(714,7896138818633998917771),(715,213310893555784),(716,3394592753520155508761),(717,869298093920878737),(718,9150670554527394300072),(719,224306009833544),(720,1117025214175707245),(721,70372771053594),(722,3514703),(725,7600851288121161212048),(729,96718788228421268019609629),(732,3514715),(734,166029477404686),(736,3514721),(737,4464621008333423632416),(738,508942496047685664),(740,3449191),(741,3481959),(743,170428060852262),(745,70372771160090),(746,486429444907851790),(748,1040449725517127830),(756,7637744776267170939016),(757,38690090848697359949873208),(758,4722911475605067776056),(761,123155772473377),(767,3449209),(768,995413729243398294),(770,3800425643785434251290),(771,1932092624492609558),(772,13893206214),(774,106115154485408),(776,569514684466392652439331405958),(777,1121515066753458342),(778,117657945956491),(779,792729753228730503),(780,1277979),(781,1044953873759264896),(783,71636972158769917806723212),(784,15100780577),(786,1035907086716551247),(792,190221350682650),(796,1117015867252736089),(798,864776896872423488),(799,113260167282715),(801,16174645368),(802,8855306450726129352848),(814,1080987069697228864),(822,1121528812729393328),(829,1121528813870317752),(831,113811198722191),(838,1121520015226888345),(839,2941231),(844,113813010899089),(846,119311441690777),(851,1085491220020011184),(855,16107307105),(861,127008023109834),(864,13892804747),(865,91277699689437103546294314),(866,113812742398087),(867,11806425149669892284448),(869,13892698183),(873,968386083359498375),(876,166037933129742),(877,11437526296992653131814),(878,106114483200145),(880,127558852468911),(881,1121523864993988761),(882,16175136989),(884,11806492703664571285536),(885,12684861504),(886,1085473625417785504),(888,3416379),(889,15101305032),(890,106115288629401),(891,1490995),(894,106114617548960),(895,1040432131183337622),(896,1121530462063755417),(898,869293696008708268),(899,106114953126063),(900,101167352152230),(901,3416411),(902,2842967),(904,15101264072),(905,1121528813467664568),(906,127008023109774),(908,16644833409),(909,136355549806721),(910,16174915760),(913,132504104575136),(914,932353986194964614),(916,1425471),(918,1040432130981970062),(919,123709823361169),(920,13208413754460270542886),(921,1360121175547961382),(923,118211795427475),(924,16443138194),(926,16174678121),(928,3449203),(929,118211392684167),(931,64987400504012844940984455),(933,7969898772231695442056),(935,113809588076679),(936,1918659564040838266886),(937,8486331036855224877224),(938,3416435),(939,1360121175480778766),(941,96718529974000387191210001),(944,105561236906039),(945,136355885293748),(946,963879731866034322),(947,3481963),(949,103915594293390),(950,199018853031983),(951,3416427),(952,10847144907794660253719),(956,132506990731465),(957,108208048433055081740124230),(958,101167352111273),(960,1062970470956474549),(961,1117025214578606280),(962,123709622509772),(964,136904298930380),(967,9187577558973267247304),(968,8486326530506415587462),(969,136904298913952),(970,106115020226720),(972,136905573728361),(973,106115221528736),(974,75264155639668449299849369),(976,1121502422705234089),(977,106115221364881),(978,123709823656081),(979,13652220971491749609499),(980,188022394642454),(981,136905372786864),(983,16174096433),(984,7626978365440415862979852908101657),(986,1080970025789825117),(987,1837521979918901324),(988,869295894494970001),(989,1035925232752582790),(991,100616656593031),(992,106115221397657),(993,15101075609),(994,3514711),(999,96217066512527),(1001,13893189767),(1002,106114684551225),(1003,1013416031648391321),(1004,8486475169637500305608),(1005,1035945575932575944),(1006,75264635363109005894017224),(1007,136904298954967),(1009,13208413754460270772294),(1013,136904701305001),(1016,1080992019110232231),(1020,96718234826095207838384153),(1021,1121530462130938039),(1022,123708816728209),(1024,596758430023418973965894746144),(1025,7932924208295196156042),(1028,468430992270090319),(1029,136902151184556),(1033,131957033476281),(1035,127008090284239),(1036,170428060852246),(1037,72542670448848202592682128),(1038,3039579),(1039,869295344739156113),(1040,103915929870504),(1041,15571148839),(1042,14832697501),(1043,4132561606655254822952),(1045,34155733450805529318686769),(1047,118761685942470),(1048,1085473625686147217),(1049,132506990485703),(1050,132506721984657),(1051,7564079388915934544008),(1052,118207567044679),(1053,15503794342),(1055,968358042658750598),(1057,1121502422705299632),(1058,1044962119358202024),(1059,100616455241874),(1060,233653469462570),(1061,136905572950073),(1063,136903762043084),(1064,136904701501641),(1065,126457662332999),(1066,136904768413877),(1069,199018853187631),(1070,65288746528717261354746001),(1071,1121520016703463627),(1072,12684951709),(1073,4722830402015615115326),(1075,1080992019110232241),(1076,127558852731087),(1078,196819561537606),(1080,1121528264047395029),(1082,59485062437019035034756677438475403335),(1084,8855486620551492485288),(1085,12953559208),(1086,819750800968704143),(1087,106115221397649),(1088,1121502422705299616),(1089,13893156879),(1090,121510599155912),(1091,106113677795424),(1093,1117015867454570701),(1095,103915862761640),(1096,14564352146),(1097,1040449725315375251),(1098,1117024664487125199),(1099,100067437764751),(1100,131957301878956),(1101,113812943519879),(1103,188022394642502),(1105,1085491218207735953),(1106,14564319433),(1107,932341891634380939),(1108,136903694680245),(1110,16711950496),(1113,1085495068377907400),(1114,1121531013564825817),(1115,106114953126033),(1117,1040449175492542607),(1119,1013428126947156118),(1120,123709555277981),(1121,110025605532097659042947116),(1123,96218408665226),(1125,106115020095641),(1126,8117414157133615882380),(1127,932325396946477190),(1128,113809252556943),(1130,96218677100583),(1132,16107962512),(1133,16174669997),(1134,15975159617400802197518),(1136,98416425255046),(1137,8486470663288824971398),(1138,1040432681274695830),(1140,127008023109798),(1146,1121530463808970936),(1147,1121530462734844057),(1148,1044962121573064870),(1150,1085463728873414798),(1152,15100780697),(1153,136905372786854),(1155,199018853228591),(1159,1035947225669755014),(1160,203417436610610),(1161,136905372827849),(1162,8855486604058213810342),(1163,15034073201),(1164,79170139185167),(1165,113259361722383),(1168,16107962574),(1169,13825351777),(1172,13825351697),(1173,9664602191),(1174,12416573609),(1175,15502729255),(1176,123709488201888),(1177,136903627759817),(1178,126456051818550),(1179,684626315781611544),(1180,1121502421430018193),(1181,136904298438809),(1182,1040432681274704047),(1183,132503232192687),(1184,9187577558973266985127),(1185,15101263905),(1187,824254949143756935),(1189,65289410570967669760229521),(1190,123709555220625),(1191,1121528814205984944),(1192,14765719648),(1193,101167351849095),(1195,9664471119),(1196,136905372278929),(1197,1099008064873668765),(1198,1121502422369714342),(1200,196819561537574),(1201,136349643120727),(1203,1121523865061171383),(1205,106115154485424),(1206,130303940485286),(1207,83571004678233),(1209,16443400371),(1210,16443515096),(1212,16107815056),(1214,8597218685024632193230),(1215,106115221553325),(1216,106115221545133),(1217,15906463915),(1220,869295895233290408),(1222,963849492678492239),(1225,136903694753973),(1227,132502963740838),(1229,118209782145048),(1231,75264635363083714307678375),(1232,1612355194636263462),(1234,75264635363083714307678358),(1235,7084252339176946802713),(1236,132506654736553),(1239,8486430115490425069607),(1241,828762948898177171),(1243,9187564043223361241256),(1247,9187347846801076322464),(1249,15100780689),(1250,136904298733713),(1252,8892109854235006476430),(1254,96768768704678),(1256,75264487744095128357609640),(1257,15054209561986395963442),(1258,61479228949250066016293922292340416522),(1260,103916131229862),(1261,136904298438801),(1264,96768164479022),(1265,75264635291046463315312792),(1266,83568722632727),(1268,8560329681782592356519),(1270,4807438689516412479535165075472524),(1271,6383294111765278867592),(1273,7637672708777528352904),(1274,66498483964537087903039633),(1275,136903694917816),(1276,55617266144289887205113992),(1278,8117382631936224346265),(1280,132506654679185),(1281,113643491624268673533354039),(1282,103915392925853),(1283,203416228519991),(1284,720655664367935503),(1285,27179311110),(1287,1612345848115945519),(1290,869295894427861149),(1292,131954348662863),(1293,136903694672053),(1295,1085473625350676640),(1296,103916198355110),(1297,1085494517145403559),(1299,932353984181616687),(1302,127006546518185),(1305,132507057529009),(1308,66498041368780108440174737)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2387277,get4 s2387277 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2387277 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x123a18ac4370859 0x9f427d425784ae 0xd0644b837c8633 0x193c1d0834f085d) (w 0xf9c1f4859e86a3 0x16342fe87b086cb 0x64e0c981b686cf 0x168a0dbc0ff0629)) (q (w 0x149a18ac0ff0586 0xdfe18b83698c0e 0xbbc0f781f306e9 0xcf444241ef85e2) (w 0x5a0f9c37b06fa 0x3bc01942f18f36 0xdf40c680830032 0x11a428983490902))) (q (q (w 0x6620a84970642 0xce00b808909fd 0x12b2041c1f308d1 0x8f432640ef85d6) (w 0x7320c6c089002e 0x1d5401941cd87ea 0x7ac0e442eb89be 0xf4408388188393)) (q (w 0x252a083c3ef0186 0x23dc06e433d8262 0x17c3294349880a 0xe1e29a865286eb) (w 0x2bc329439d8cae 0xe8e2368680815f 0x19321d2c44306ad 0xe9e00b852705b6)))) (q (q (q (w 0x14441d8c3bb0755 0x103c4fb43c79122 0xd261a4851087a7 0xbae32a846d05d5) (w 0xc121f3c20b0609 0x30c1e843e9840a 0x103e487837c87a3 0x26940b582451311)) (q (w 0x3c14a826f04d6 0x54c0b589cc882b 0x288428d899e82d7 0x10be007829505fe) (w 0xdf401180490011 0x23a43b2402383b6 0x3ac1a1849f0906 0x294440861310aa))) (q (q (w 0xa544ae8a210e12 0x13bc383443d801e 0x3c14a843d133e 0x1054327842f03fe) (w 0x10be23d837c882b 0x10f600782950a1e 0x1c5418883690ca1 0xda605e83e506fa)) (q (w 0x2fc1b4842f0c35 0x2fe132800f052a 0x2fc0b7897f02a5 0x25021b4c00f052a) (w 0xbfc1b484518a36 0x2fe0078295017e 0xda600783ed0879 0x3c440842f0571))))) (q (q (q (q (w 0x5ec1b4805f110e 0x8432480bf029e 0xa542288268817f 0x1aec30a426584ca) (w 0x1e402586530d1a 0x192402f82650042 0x210c043888084cb 0x1fc02f82dc84d3)) (q (w 0x2214233865286d3 0xd0c23d836906ee 0x5ec12782b90ff6 0x84324805f029e) (w 0x3c05f826504d2 0x93e41083048043 0x9a40108369103e 0x3c14a80bf04ca))) (q (q (w 0x93c44040218c92 0x254c3a740bf903e 0xa541ba87390692 0x84007895d014a) (w 0x1bc42c040218c92 0x93e0f687330ad6 0x99609d82d11101 0x210c0ee83f50e65)) (q (w 0x554324824f057a 0x84137826b0442 0x54a010c00f052a 0x207c141824f8c1a) (w 0x8601082698286 0x2204182881f111d 0x843294349852a 0x1054327864900be)))) (q (q (q (w 0x183405f40218112 0x26c05b405f852a 0xb2c45482530786 0x5bc228409b89de) (w 0x22dc17f82cf02a6 0x21fc02f813d0136 0x26e14a895d04d6 0xb7205bc2690e35)) (q (w 0x26c1a486570a6a 0x26e010807f016e 0x62c0b7845105fd 0xa440a787090522) (w 0x30205fc021071e 0x11a42088467075e 0x5be1c780208183 0x8c47481d10249))) (q (q (w 0xd0c07589b3093e 0x25ac45489a5133e 0x191430684ef10aa 0x22141bb4023852a) (w 0x2542075c5050a4a 0x11ec07587fb0a32 0x214414a86450e12 0x194426d83cc81d7)) (q (w 0x69c25686190576 0xd2c378876f0a9a 0x1ccc1b7856b0ada 0xc3c32983e504ca) (w 0x11f428c84ed0622 0x3ac287896710d2 0x210c0ee81a1037e 0x5544288153059e)))))) (q (q (q (q (q (w 0x191432487090ea6 0x26c044864f052a 0x195c29a816f017e 0x4ac48a40218042) (w 0x22a44d2899f0686 0x26040a984ef10aa 0x8c38440eb852a 0x54a011c29502e6)) (q (w 0x2604075802313a2 0xa5405f809b0042 0xf5c392402182de 0x94362402381ba) (w 0x1c64007402582f6 0x2fe010857b0137 0x3ae148828b028d 0x15ec07582fb0181))) (q (q (w 0x119c45286f28183 0x36401140eb88d2 0x914210826b0456 0x133429283c10ec6) (w 0x8e2bd82f90132 0xbfc092c51f09a5 0x1f0c37984630046 0x8e07581430182)) (q (w 0x10aa0a3c5710db1 0xe840a386190b76 0x5be03081478ca2 0x10b42dd854f0705) (w 0x5bc1bd834b0c32 0x192406e82670442 0x1c03c83bc81bb 0x13543dd81dd01ba)))) (q (q (q (w 0xcfc1908323063e 0x229423184310c12 0x3ac0a180230612 0x2fc03187c30182) (w 0x840c4864f0042 0x8e23d87f08043 0xc3a031c2031351 0xfac22f40798d4e)) (q (w 0x30642780a2817f 0x193206ec16d0049 0x15ec131416f8246 0x2de05b801682f7) (w 0x6720c4c28d0675 0xb84361418b842a 0x562988014833b 0x7220e8c0890b65))) (q (q (w 0xc2c22641c985b6 0x2b605683dc8407 0x2372083c27d020d 0x14e426442158112) (w 0x236093808c848b 0x17aa00ac4f30029 0xb8418d42538a5e 0x29605280ac84c7)) (q (w 0x1922056c28f13a1 0x14e40464265840e 0x99e3b0864a811b 0x14020c1c1830cad) (w 0xb1c30188270512 0x69c2c182150baa 0x192411784e500ca 0xbe410380f70a4a))))) (q (q (q (q (w 0xd6c25b84d303ba 0x18ac22a82dd061e 0x121432c84c10282 0x18ec07f8021069e) (w 0x2641a183e50276 0x1943ab42158136 0x120c0aa81730c92 0x16ec32a83110ae2)) (q (w 0x19441a88605022e 0xdc41f2821507fa 0xd3c044845505ba 0x4ec31d80ff0042) (w 0x45e04d84630136 0x1474419882f028d 0x774103864900ca 0x115416e813b0042))) (q (q (w 0x10fc37984610862 0x45c0d1809b022e 0xc0a04dc0211432 0x1c8a08bc1f90ed6) (w 0x287c12741478136 0x60a04dc09b028e 0x8404d800f016e 0x26e4c08752801f)) (q (w 0x3c14a8151029a 0xb7c01040b788de 0x3c14a8520828f 0x18340a98183829e) (w 0x51c117c305042b 0x2de05b800f052a 0x54c0108a2d0c49 0x50c5168680849f)))) (q (q (q (w 0x93e29a8153049e 0x278c20f88990a49 0x3c14a8143027a 0x4ae095848284d7) (w 0x9ac32289a5133e 0x22a416580ad092e 0x93c0a784ef10aa 0x3c14a802106e2)) (q (w 0x3c14a822f0792 0x51c17840b7816e 0x2de0078295016e 0x1c24417833f0045) (w 0xf4c20285131436 0x844c6800f052a 0x8e1c38143016e 0x3c4b582950e11))) (q (q (w 0xc141788214816f 0x195c00782950046 0xa540a887088047 0x4ac0564147801e) (w 0x841b8814f1152 0x856007829504de 0x24f4383812b0c25 0xdc4394817311ca)) (q (w 0x4ae00782950042 0xa544218451016d 0x26c0a940b7801e 0x3c14a8183015a) (w 0x246c0e6409b816e 0x8c1b881430256 0x8432481dd0136 0x2dc02f881a816f))))))) (q (q (q (q (q (q (w 0x60c007829502aa 0x51c134821c80bf 0x54a02fc18300be 0x17c4c08173042a) (w 0x26c00782950306 0xb3c516815280bf 0x26c02f884312d6 0xc1c010405f801e)) (q (w 0x3e007857b00be 0x192a010c3a10555 0x10c08c405f801e 0x422021c109020a) (w 0x12c1ac4047808e 0x14003807a8137 0x46c08a81b480f7 0x4161338658816f))) (q (q (w 0x4ae32b81f70c39 0x44a0a3c69d06c5 0xc5c1e640438086 0x60e16485f28227) (w 0xefc45941cd858a 0x18ac143865883ef 0x18ec16183a8842b 0x58c1f7837e845f)) (q (w 0xbd4442424f8ca2 0x9a634c8469027e 0x93e3158089049d 0x1492135c7fd1261) (w 0x4ac1db4289916a 0xa4624b87108517 0x22423b86090c7d 0x69c37b8584852b)))) (q (q (q (w 0x8c0fc86490c32 0x8e1d08295002e 0x8c23686090cf1 0x118c22184470862) (w 0x8c40486548047 0x1bcc19f849b090a 0x8e23184310522 0xcfc011882f0ca1)) (q (w 0x29c231843f0de6 0x924079402388c6 0xfbc1b340a781f2 0xd4440e835c852b) (w 0x9064298240858f 0x22400b828b0c99 0xb2643a84728517 0xe843d4870d0a65))) (q (q (w 0x61c0c0847485b7 0x61e2b789a68303 0x18a431981270c59 0x61c096863c824f) (w 0x19bc08f8640830f 0x672093c127030e 0x16941b94187834e 0xb7e146815285bb)) (q (w 0x2ba170c00f0c99 0x3c1ea42f1801e 0xbe608d844485eb 0x194417dc35d0ca9) (w 0x6e00d874e860f 0xf3a001c00300ed 0x144a340778f8a 0xa6401288468637))))) (q (q (q (q (w 0x6c0018005065a 0x9406e826e804b 0x6e001832d0036 0xcac369883706f1) (w 0x9608d802900e2 0x107206ec28d13f1 0x9c05a826f8646 0x54c0b6802b10ba)) (q (w 0x940da80dd13de 0x46c17a80710052 0xbc4068801b001e 0xf6c2038942804b) (w 0x250c0da402b836a 0x15c024805282db 0x14e03686c106aa 0x119a02bc14f043d))) (q (q (w 0x6a2036c469075e 0xd0447441a98742 0x21f43a1421f8652 0x9aa0bcc8e902f2) (w 0x754324426b8272 0x135c21987b683ab 0x97a178c38107e6 0xfbc1e842f584fa)) (q (w 0x6460a68190863f 0x5211fc23f0dfd 0x138a0b8c17102e6 0x14ec2b48225073e) (w 0x12d441385df0bc2 0x440d98185098e 0x73c2688337007a 0x172c27e857112c2)))) (q (q (q (w 0xd7c27f87550a56 0x1352008c46d01de 0x111c232403d8322 0x36e1d580da8367) (w 0x73e22b83cb0855 0x165a112c45b0859 0x61a190c433086a 0xd0c372432383d6)) (q (w 0x6743478a0e8657 0x1c6219bc799065b 0x12dc292433b8af6 0x17c00b43418886) (w 0xd664b983dc8693 0x1bcc304851d1065 0x5a1adc64f0886 0x12540bc435f8132))) (q (q (w 0x118c00b800f0486 0x1964083862a82f3 0x3c30483110c96 0x108418680170af6) (w 0x118c1a181790ca2 0xd6c1af864f0f86 0x41e00b857b038a 0x53410684390e45)) (q (w 0x5e62bd800f02a2 0x83600b851f05fd 0x41c121c33b002d 0x128419f8394820f) (w 0xcfe24280988677 0xc0c17f81410559 0x15ec156c017001e 0x192a1adc243002e)))))) (q (q (q (q (q (w 0x3c32881630352 0x118c1f28785002e 0x147410687d704e6 0x12dc121801706b6) (w 0x20c20d4c0171466 0x2ea106c0170286 0x15ac38580bb8c32 0x69c294891b0396)) (q (w 0x111c218810706e2 0x134c0ee820d0486 0x14021adc1a90486 0x17fc1a4865904fa) (w 0x18ac48d81cb0ada 0x118c272814107ca 0x7741ad852508ce 0x83404c84d3090a))) (q (q (w 0x15ec0d385290352 0x90c0838371002e 0x492083c01710f6 0x49600b81070426) (w 0x84c17f819b0131 0x2660928107002e 0x20413984e5066d 0x1dbc25484c30aee)) (q (w 0x674236832d0ad6 0x27a423f408189e6 0x49604c839c820f 0x141418084610a49) (w 0x68410e80230a16 0x5c00781070932 0x69c0408654820f 0x264092810703ba)))) (q (q (q (w 0x8444df4107838a 0x49408381430416 0x142c3884107802e 0x7140078845092e) (w 0x2020cdc017054a 0x2640d3865503da 0x50c17f819b0103 0x49400b81070606)) (q (w 0x41e00b800f0c96 0x12640cdc51b0a1d 0xb3c17b81530102 0xd2400b81070596) (w 0x5a040c125115a 0xe3c0928081138a 0x24b415640818132 0x5c040864905fe))) (q (q (w 0x58c0f140998e32 0x173c3c2857d0ca2 0xd0423183e50c96 0x14944b68155071e) (w 0x9cc00780990496 0x1924181814105fe 0x68c38c80170102 0x81c1c74099871e)) (q (w 0x5c04086490132 0xe9443c850c8133 0x149422184610772 0x15ec3d081ab0376) (w 0x20432480170132 0x2642bd839c820f 0x36c3284125802e 0x195430882c7000a))))) (q (q (q (q (w 0x5c0408649001e 0x6764ba812481b7 0x67428682910249 0x41c06d41a18132) (w 0x6740d0801d10e2 0x2641e2857b0f42 0x89c0a181f902a2 0x4ec30c800f0c96)) (q (w 0x5c04086490dfa 0x11841c8401d824a 0x260400e87890a12 0x20432480170dfa) (w 0x18c200ec1250132 0x153c38582bb094a 0x1ea40de85b10b52 0x18643288163044e))) (q (q (w 0x264c09d83e5080a 0x202c32581530602 0x4941e287a1001e 0x5c04086490132) (w 0x1c14324401d803a 0x7416582cf0102 0x21ec00e4099802e 0x6440cd40db802e)) (q (w 0x26406d82a5003a 0x5e00b80810c92 0x36c040803d0c91 0x5e00b838f0132) (w 0x76326812b0319 0x110c1dc403d820a 0x26623481b48103 0x105c0b786f3027d)))) (q (q (q (w 0x36e1ed81b502da 0x41e30e81290c55 0xbca092c96f0cb1 0x5c1764129802e) (w 0x4fe00b85028257 0xbba0a1c0170995 0x5c374416d802e 0x67600b84d6831b)) (q (w 0x13ea0d0c01709cd 0x5c27e41a3802e 0x6ee00b844e8353 0x149a0dec01709fd) (w 0x5c29541e3802e 0x82e00b886283db 0x9fa106c0170671 0x5c2a54211802e))) (q (q (w 0x87600b85508427 0x162a121c0170b0d 0x5c1db424b802e 0xa4600b858e84ff) (w 0x168a156c01709a1 0x5c2e942bb802e 0xb2e00b85ec858f 0x63a167c017065d)) (q (w 0x5c131418f802e 0x8f600b823c84c7 0x7ba0e8c01703a1 0x5c1bf41ef802e) (w 0x3be00b80ee85db 0xaaa05fc017017d 0x5c18a42ab802e 0xace00b82b285df)))))))) (q (q (q (q (q (q (q (w 0x14b2127c017049d 0x5c18c42f3802e 0x8600b802085ef 0x42178c01705e1) (w 0x10341ac4011802e 0xa6c380833101aa 0xb6616c864c802f 0x212217fc2270341)) (q (w 0x1f6218ac1ed08da 0x133423f431982fa 0x241c32a432d92da 0x23340848114865f) (w 0x6460cb81908213 0x4a410881f113a5 0x53c05641978112 0xcc604481e283e3))) (q (q (w 0x120c188889f0f8a 0x127a19bc65107ca 0x820c8c3430322 0x1c24044821d05a6) (w 0xb4e1d084e509de 0xbea19cc8830b79 0x1d0449a8341844e 0x5821a4c6510376)) (q (w 0x216c14884b306a6 0x69c114822312c2 0x281c27186670cca 0x1d9c2e483a10692) (w 0x19440dd874103da 0x19240a787090112 0x12141a18191093e 0x194419b82d30a1e)))) (q (q (q (w 0x6ec3a0834082c3 0xbea111c64b0ca2 0xf3c05e82710442 0x1f143a082230742) (w 0x19441f281e30376 0x2240b0881308fe 0x10cc1c9882a82c3 0x15bc2b982110443)) (q (w 0x4b60d48593025a 0x6a42c981270469 0x88e25e895a824f 0xa6432483230cc5) (w 0x46c0cb4229925a 0x198c1b682270232 0x2b412382490b22 0x2094111822902a6))) (q (q (w 0xe8c319830f024e 0x1d0413984f30d06 0x6a42b885930376 0x241c32440ad85c6) (w 0x10c429284af12da 0x6743b381dd057a 0x2b40f6823d0566 0x9cc1ff840907ca)) (q (w 0x2bc04485091026 0x584206840505c6 0x67415f8220815b 0x1a62093c23d0566) (w 0x49c34041978696 0xb8c05780ad0d0e 0x9cc202840d07ca 0x18ea056c1610112))))) (q (q (q (q (w 0x10dc0a986af0dba 0xa9414f8653033a 0x2b41f2864d0112 0x202a056c161080a) (w 0x46c05782c50506 0x584202840d015a 0xc14433819a815b 0x283c32f419b8602)) (q (w 0x46c0cd80ae8443 0x66e202840d0812 0x874211819d0ca5 0x199210ec08909ca) (w 0x4b631a8687025a 0xbaa111c1f10e11 0x13141644229844e 0x87425383890726))) (q (q (w 0x4b411489350cce 0x6741b084330c9a 0xf241f284e50ca6 0x5840cd8405081a) (w 0x7b43b381bb0b92 0x87605682230ac6 0x283a110c2210ce1 0x1a02114c1bb0b92)) (q (w 0xce44d7412d825a 0x25841c481eb0622 0x8a4333866310da 0x6443248221025a) (w 0x15c410e850f090a 0x158c0dd81a90b92 0x584202840d07ca 0x672096c0ad0446)))) (q (q (q (w 0x2241f286530f6a 0x1014056819b025a 0x23a449040ad82c2 0x2b60b08405015a) (w 0x222a096c22705e5 0x15340dd41618886 0x3b404541918f52 0x66e0ee85bc81db)) (q (w 0xf5210ec36d097d 0x1c8c25c84d3041e 0xaaa114c11b0443 0x11a41144235844e) (w 0x1b9429242498236 0x12e44ad82d50686 0xc3a138c1510ec6 0x3ec1df81610656))) (q (q (w 0x12e40a882490ec6 0x58608d806c81f7 0x20cc41740fb81f6 0x46c07d82208493) (w 0x8a408d88ac81f7 0x12e414440fb81f6 0x253c0fe89b68443 0x13dc328414d829a)) (q (w 0x6ec48987410632 0x8840bd8371029a 0x95429284e509da 0xb5425c857b05b2) (w 0x12e44898824829b 0x5ee138814d829a 0x88625c87791049 0xb6412a82670341)))))) (q (q (q (q (q (w 0x8a61ee80bd044e 0x5e416c83a10469 0xb54110852509ca 0x8a432842358972) (w 0xeec0bd8179046a 0x14940a6815109e2 0x196425c82d50442 0x61c3444151829a)) (q (w 0x86c0c3867082f7 0x7740d4857102f6 0x54446d80e30c92 0x53407d817905b2) (w 0x192430c812c81f7 0x6ac453414d83fa 0x3ec0a680e282a3 0x174412b83b281f7))) (q (q (w 0x9dc2ae85470bee 0x1dc412d414d84ea 0x27643c0417984ba 0xcb4269893f1366) (w 0x25420bdc67f02e6 0x99c40083e507d6 0x87c10386510c9a 0x192c07d864309a6)) (q (w 0x225c51186088357 0xf5210fc4b7065a 0x46c07581cd839a 0x3ec0a9821f0356) (w 0x18c039817b0c96 0x83c04840638112 0x138c1cc86008123 0x195417d846d0ca2)))) (q (q (q (w 0x6840aa80bd1076 0x89c2bf874104b6 0x9cc0d481bb061e 0x192c044811b0602) (w 0xb442258449001e 0x6ae22380af02f7 0x38416d421f87b6 0x194407f80c30b32)) (q (w 0x110c315863b1262 0x192c0d584310236 0x194a070c21f001e 0x6ac07080ff8242) (w 0x157c1d0831c81c3 0x9ec0b641ab8642 0x87e001801482db 0xc6a110c2730e11))) (q (q (w 0x233c1ea40d981b2 0x8d6480863a8453 0x2ba12bc46907a9 0x41414b425b88d2) (w 0x1bb212ec6570c9a 0x2cc08742718546 0x9de06182f484eb 0x1e54182892d02a5)) (q (w 0x75c08b81ac8513 0x12142408654822f 0xb2c0aa831108e2 0x18ac13e8277063e) (w 0x78c3e281a90afe 0x13cc32889630112 0x78e419878283af 0x118a13bc405102d))))) (q (q (q (q (w 0x139442540818102 0x64615581a10322 0x138c188839907bd 0x3840ce429f88e6) (w 0x1932152c431024a 0x47c0e842c9820e 0x8cc11d8020823f 0x6a604481a88467)) (q (w 0x1e7211dc9b30e11 0x103444a42d38536 0x66407a42d9902e 0x2c4203813506c6) (w 0x66604481a0826b 0xad20d0c0890379 0x2240ce41bd857a 0x20e0418466833b))) (q (q (w 0x4a20e5c0890395 0x22409541298112 0x97e044825e8257 0x68a130c08904c1) (w 0x2240dd41a38112 0x7b604481ec8377 0x82a16dc0891001 0x224109420b8112)) (q (w 0x9fe044827e8427 0xab2148c0890521 0x22412942ad8112 0xb2e04482ca84a7) (w 0x5a2122c0890489 0x22411e41698112 0x7be04481ee847b 0x3ba176c08905d9)))) (q (q (q (w 0x22415540ef8112 0xace04482b28557 0xa5a179c08905ed 0x22417842978112) (w 0x46044801085e3 0x97214ac0890529 0x2240b6425d8112 0xbd604482fe82db)) (q (w 0x1d5a17bc0890629 0x2240bc42ff8112 0x49e044812682f3 0xa920c8c0890321) (w 0x22401042a58112 0x22604482328043 0x302119c20d0b19 0x185c4e640c18af6))) (q (q (w 0x18740f486d88603 0xf6a18ac6490c9a 0x46c0da816f04d2 0xb3616686f484d3) (w 0xc6612988390e61 0x72a18dc8c70c91 0x7b2032c1e900ca 0x1da18ec9610b96)) (q (w 0xbcc0cc833109b2 0x194203bc27d0186 0x1bc1a340c38482 0xad401f82b680df) (w 0x16416a8118807f 0x206417282b48483 0x6ec0d485490a9e 0xb7419842b5844e))))))) (q (q (q (q (q (q (w 0x8fc47242b7862e 0x7ec0fc83d4847f 0x34c01480a685bb 0xc7e257876c814f) (w 0xbcc3b384e50a4a 0x3841cb864903da 0x48422a82e30dd6 0x1964092800f0c96)) (q (w 0x9f416540e18c9e 0xa943758a3885e7 0x19542ec88930142 0x121441a865704a6) (w 0x115416282e30596 0x48432c827d024a 0x286007864b01c2 0x94c24288350cad))) (q (q (w 0x1c5432a82a58596 0x115416280a111a2 0x38432c827d024a 0x23e2050c00f0c96) (w 0x121432a825f02aa 0x6a416582a50afe 0x115416280a1017a 0x38432c827d024a)) (q (w 0x202a050c00f0c96 0x1922070c2c50dba 0x24e450a42a587d2 0x284162812101c2) (w 0x194c31584550236 0x1bcc3d240a184d6 0x28407f894d0806 0x47408d83fa8143)))) (q (q (q (w 0xb1423380a1058a 0xf8c050c11b0142 0x9040a940e18236 0x2f412f40ff8162) (w 0x54a08ec15f0632 0x28408d82a30506 0x48408d83e68243 0x46c3dc81528483)) (q (w 0x1e8a090c1210482 0x4860508121053a 0x60e05080e10306 0xb2120c2cd0be5) (w 0xc0a016c40b01a6 0x28408d83050482 0x60c07b812101c2 0x38409088d88143))) (q (q (w 0x1cf416540a18142 0x42ab80ca81c3 0x54c193874a8243 0x60e02d8059061e) (w 0x46c014801f0115 0x96c050811b04ae 0x96a00fc0a10236 0xb2120c0a10236)) (q (w 0xb62358441021a 0x3e407980b50305 0xb41ea8029014e 0x46c00f824101a6) (w 0x28408d80990142 0xa4066808a803f 0x6d434e805b0236 0x7c20380a107aa))))) (q (q (q (q (w 0xf6c13582c8803f 0x28400f802d815e 0x7640c981da803f 0x29e1f288168133) (w 0x33616382e505e9 0x46c16483e307a9 0x1cc32440d38142 0x1e0c4c188fc81e7)) (q (w 0x12429e410d80e6 0x34c03981d903b6 0x43432b873102aa 0x1cc1bd837d0622) (w 0x196406981bb0b92 0x2943c8410d8caa 0x29408e864a814b 0x9cc25084d50cae))) (q (q (w 0xd8c07a802f010a 0x46c11480cf0162 0x6a42bf81b5003e 0x196406981bb0b92) (w 0x21632480a10caa 0x192c139815f0b9d 0x33c05880a501ea 0x296324801f0236)) (q (w 0x192c07ac0150ca5 0x15404781dd030e 0x192404280a50012 0x6a42b8857f021a) (w 0x6d4069801f0236 0x2844a186550cb2 0x27cc0a38008810b 0x6d404283090062)))) (q (q (q (w 0x7c050811b1286 0x7c07a408581a6 0x29604284070cb2 0x57c0c38a0905fd) (w 0x6a42b880a50c96 0x16c32a811b0c92 0x34c2058401061e 0x21420380a1036a)) (q (w 0xb745028108814b 0x22c04781f3005e 0x46c02980a500e6 0x102c200830f00b6) (w 0x21420381b501a6 0x9ac1ed40538142 0x2840698053015e 0x216050802c80a7))) (q (q (w 0x23e3c1830b0491 0xdbc4d0809b11a9 0x144412805b0cae 0x146200840b0d3a) (w 0x76c1f0806b107d 0x26843f181550622 0x1924028808f0cae 0x129c0cf81a7095e)) (q (w 0x7c236834f013a 0x1dbc32c83d5036a 0x19540dd85c90066 0x14c0b080a10c9e) (w 0x24cc4124051810a 0x28408d8793036a 0x9cc17a864a80a7 0xd1428980bd01aa)))))) (q (q (q (q (q (w 0xc4417814701e2 0x14c23c82030612 0x10341ea81b5003e 0x28408d8793015e) (w 0xf1c4be86e28063 0x35432582f504e6 0x103400f8345017a 0x238c19e817c80a7)) (q (w 0x14c06780b10e6e 0x10341ea81b5003e 0x27d2029c0a1015e 0x1cdc1ee830f0156) (w 0x1dea042c0cf0162 0xf741f083b10622 0x26e4308042811f 0x6ec2e4808f01ca))) (q (q (w 0x244f9802f08da 0x7c0298933010a 0x103432a83d5036a 0x46c3c98031015e) (w 0xcf2018c0510142 0x1f44f640518816 0x70c163864b0dfe 0x28415e801f0236)) (q (w 0x16e4112865280a7 0x14c1b7834b0662 0x101c07e80a91126 0x16c04281110232) (w 0x46c028830f104a 0xc439b80cf000e 0xd41b140078162 0xf542038135117e)))) (q (q (q (w 0x7c050811b000e 0x1e050802b019e 0x6d401883251049 0x1972015c0a11286) (w 0xc440b89430142 0xf7405a83aa806b 0x33415e80bd0232 0x452028c11b058e)) (q (w 0xd402880fd10c2 0x46c15482d30c96 0x7c003800900aa 0x250c01583d5036a) (w 0x482029c0310142 0x1b6c40c81010026 0xd4113827b00a2 0xe406f83c90c96))) (q (q (w 0x7c003800900aa 0x15fc01583d5036a 0xd605089430352 0xf741d580b50135) (w 0x6d408d80d510ba 0x284003894307aa 0xd432c40398056 0x187a01ac03900a6)) (q (w 0x83c4e484d3008e 0x3f415e82c680a3 0x54a029c1110086 0x14402980b31402) (w 0x2402a811b006a 0xf540da801f000e 0xc401580a11286 0x1922015c0390c96))))) (q (q (q (q (w 0x11c07640318412 0x6d408d80b70232 0x154205882507aa 0x6d400f80070012) (w 0x284015840707aa 0xe641281b4806b 0x1dbc01c831f06dd 0xf540da80550066)) (q (w 0x12c035864f0c92 0x1004205830f0452 0xf5400f80070012 0xe6050802b080e) (w 0xe4045802f10c1 0xf540048055006a 0x1c0158407036a 0xb400f80a10236))) (q (q (w 0x4b432440078142 0xae13e80e0803f 0x5a2016c1fd0c91 0xcd40d5402f8582) (w 0xcc40ce87c5113e 0x1954105864e806b 0xd3421440398ca2 0x128a023c45706ca)) (q (w 0x15d42e7404b81ae 0x382028c485027e 0x91432b405383ba 0x1f63268659020a) (w 0x5e2042c09911c9 0x8fc042408b89d6 0xa1c08f408582e6 0x26e1f8859e811f)))) (q (q (q (w 0x211a04ec26b0ca1 0x5d416f407b80f6 0x8240b9818b127a 0x29605386508143) (w 0xdf40aa806105fd 0x55402840a78906 0x205c474886907ca 0xfac40b865080a3)) (q (w 0x276413a40ab87ca 0x80402680550c2a 0x764463872d010a 0x212026c07302e6) (w 0x192202ac17300f6 0x7d4045404b8096 0x78203dc2c1057e 0x1ec0b6408587b2))) (q (q (w 0x2c611d800880f7 0x9cc18c40b782e6 0xd140f0809302aa 0x1ea049c0d911c6) (w 0x89c10d827b0b86 0x8342c686870cca 0x192203dc1bb0a92 0x230c1d940cd843e)) (q (w 0xb042a385e30bf2 0x33e0dd8741057e 0x33c0c2817f0639 0x33e23682b3047a) (w 0x59427c801305d9 0x11b418b821308e6 0x1e4185859c81a7 0x1e625b814f088e))))))))) (q (q (q (q (q (q (q (q (w 0x26da001c0030c91 0x28040a9820910aa 0x35e24881c10f56 0x5cc45d80990e11) (w 0xa3c11540e59436 0x216042848281db 0x54a078c2990ef9 0x7fc10281f9039a)) (q (w 0xbf2084c11b060a 0x4360ee81c7037a 0x166a088c7d504bd 0x14fc2a9411d85a2) (w 0x36006806980d2 0x45e0398205022d 0x3601d80950019 0x61c13181dd0222))) (q (q (w 0x47432481a702be 0x15fc2b886550c32 0x4461b8807f0352 0x153c0cc82730219) (w 0x23a4328410d8352 0x16040d8814b0112 0x5540ae82591416 0x3436c82ff02fe)) (q (w 0x6a42a7857106e2 0x89c086400d8c92 0x6a42b886d905fe 0x89c13040898c92) (w 0x34044806902ba 0x404081811d0c92 0x6a42bf81110c32 0x652006c37100fe)))) (q (q (q (w 0x45c2cd892d048e 0x4b432482a500e6 0x2fc052400d801a 0x1a619885c1033a) (w 0xaf418182070d5d 0x1ce09682c70c92 0x236203fc4af0a49 0x19241688303040e)) (q (w 0x57c00885888113 0x172432a832f08da 0x69c0d0876f0376 0x12ac272807e8023) (w 0x10c421284270556 0x196203fc1a10ede 0x1fc03486af0af6 0x160415e81a70022))) (q (q (w 0x2240d4854f044e 0x3432980730c32 0x2484006c00f0c96 0x1fe103828880e7) (w 0x246c0cd40898c92 0x160415e88310606 0x15c42a7807f0c92 0x3411381a901f6)) (q (w 0x232c0a9400d80e6 0x1954127827100e7 0x15ec007864f0cb2 0x36006805e80ff) (w 0x18640db8197003d 0xcc42dc81370c76 0x19542728910803f 0x1d0449988170f1e))))) (q (q (q (q (w 0x7c357405f8376 0x7e490800d0ca6 0x5544b084f50b9d 0x192426f8207139a) (w 0x1954008846d044e 0x1d042e481a90afe 0x29607d86430376 0xcfc16540bf803e)) (q (w 0x18ac13e857b024a 0x3407d86430266 0x10dc0344101803e 0x49401540698c86) (w 0x255c10b813d0c56 0x2fc00680690c9e 0x7c07d86430af6 0x3632981010c76))) (q (q (w 0x11a431583e505e5 0xc4c495401f8f86 0x1954243801e8057 0x206405e829e803f) (w 0x6a42bf846d044e 0x1a60dd87410b92 0x94c1f289630ca2 0x7c0a0862b04fa)) (q (w 0x195c32a8659090e 0x8c205fc00d003f 0x11b45034101880a 0x1d0432a81010ca2) (w 0x271430e89290376 0x29400680bf0cae 0x1f0c03681d6814b 0x22540eb406d8cb2)))) (q (q (q (w 0x1b40a0839b0cb2 0x2fe052800d0cae 0x1922086c1730c91 0x1d4324411183a6) (w 0x1ae035864880eb 0x192208bc1fb0c91 0x236c324411d8b2a 0x48649f8648823f)) (q (w 0x1922073c0e70c91 0x17a432441338cfe 0x4de3968648826b 0x192209ec99f0c91) (w 0xc04324413f8dc2 0x52e4018648828f 0x1922022c0450c91 0x7143dd414f8dfa))) (q (q (w 0x5864cb864882bf 0x19220b2c48b0c91 0x5ac32441698472 0x5ce3e7864882d7) (w 0x19220b8c1710c91 0x544324406380c6 0x5d6196864882a3 0x19220bcc9cd0c91)) (q (w 0x71418a417d84d2 0x26604c86488307 0x1922037c06f0c91 0x3c4324405580aa) (w 0x396072864881e3 0x1922049c0930c91 0x2dc32441858b56 0x2860508648816f)))))) (q (q (q (q (q (w 0x192206cc0d90c91 0x13432441098212 0x61e0038650809b 0x1ca0c8c3a10321) (w 0x6644f2814f02d2 0x9cc0c3811b044e 0x872039c00d0212 0x149418180f7037e)) (q (w 0x5ec27289fd022a 0xaf4085863b0042 0x1dc12580fd0c56 0xfac08d8227025a) (w 0x1cc0c386530cb2 0xa9c3e04021801a 0x4b40c8861913ca 0x340398187044e))) (q (q (w 0x36007864b0042 0x9dc32881630321 0x9f402881d68043 0x18ac11380210cb2) (w 0x34052800f0f86 0x34456806c8043 0x32010c0210236 0x3ec03f401f803e)) (q (w 0x1c08d8021003e 0x46c036401f814a 0xdca028c00d017e 0xd3c48c82ff125e) (w 0xcc42d288a30112 0x7c00681a90ae2 0x84327805101f6 0x5541328178803f)))) (q (q (q (w 0x9f430c85cf025a 0x7c09d81410c56 0x340d4857f0cb2 0x25e200fc05101f6) (w 0x7c00689c50042 0x3c325801f0af6 0xf94027863a801b 0xacc129801d0586)) (q (w 0x36a007c64d0cae 0x193200fc11b0366 0x21c41874021801a 0x18aa027c933109e) (w 0xf6a028c63b1276 0x10643c482c90ffa 0xfac03e406d803e 0x194a039c6590ca6))) (q (q (w 0x270c31d407780fa 0xafc0bf808a80fb 0xacc11e85cf0582 0x1fe11381a90afe) (w 0x14fc2ad82c1007d 0x13a42e781670ace 0x15fc06380c5091a 0x66416581a30de2)) (q (w 0x89c00680330352 0x7a044c3eb007f 0x99c0c3803f07ca 0x7e006864d04aa) (w 0xfe063815d04c1 0xa82045c1eb0285 0x296209867b0552 0x1a205fc2f902f9))))) (q (q (q (q (w 0x195c32883e5090e 0x1954082807300ee 0x1a612a800d0cb2 0x103409382790c55) (w 0xbec328805f07ca 0x34329864d0cae 0x6ec3a0822700d2 0xd040c3405f9242)) (q (w 0x6ec3a0805f00d3 0x1ce03d868880bf 0x139432889330fb9 0x8ba03bc4df06ba) (w 0x954006803d1386 0x8432a846d00ee 0x6ec3a081a90a9e 0x3a201ec22700be))) (q (q (w 0x4140074077880a 0x3e12a800d0cb2 0x6ec3a08227060d 0x954007807280f7) (w 0x3c03b807a801f 0x138c26f839909ca 0x6ec3a082270ab2 0x3402f803d0c9a)) (q (w 0x16340b68658801f 0x1d04034403d841a 0x412007c00f0376 0x11bc03f8255001a) (w 0x18dc079893680bf 0x205c16c871505ae 0x1fc13c82551242 0x1a6007802108de)))) (q (q (q (w 0xdc427b85790069 0x1ce32881bb0e82 0x1a432986571246 0x17c237807f04e6) (w 0x18aa034c00f0042 0x193a03bc0810832 0x1dc32b862b0056 0x1fc02f806904f2)) (q (w 0xae007846f0042 0x41432980890cad 0x11bc12a800d0cb2 0xac0c38021001e) (w 0x73c081854480d3 0x227a023c187008e 0x31432980470d96 0x1a41d08191018e))) (q (q (w 0x61c010812f01e6 0x89c19885b90f8a 0x7c32c40478056 0x11c05f801f8cae) (w 0xac007846f001a 0x1b400f40479242 0x3c237800d008e 0x3412e401f8056)) (q (w 0x18ac16c80728057 0x3c015846f0ca6 0x1b1c13987f904aa 0x8400f820d0b1a) (w 0x142007c657122e 0x16342e287f90586 0x9540158657041a 0x3e00f8021001e))))))) (q (q (q (q (q (q (w 0xb0406281570ea1 0xec15a81c9057e 0x16f40d3812d0496 0x15fc113803f0ae2) (w 0x195c0f581870352 0x3e007801f0042 0x32a00fc3b50911 0x1504070855507d6)) (q (w 0xf410d82c103ba 0x6a42bf86db0026 0x4e00782270332 0x25c00982fb030d) (w 0x13a4236815b09c6 0x66432982eb0caa 0x6ec3a08255020a 0x19640d4857f0db6))) (q (q (w 0xae1138021001a 0x17c1ea803102f1 0x6a42bf86db02aa 0x89c0068659001e) (w 0x15cc1fc80528077 0x8407d803b0056 0x9540828653001e 0x5e2015c00d0cb2)) (q (w 0x1b6c10d815503ba 0x11b40a680ce8077 0xf4160803b0d12 0x15fc01080fb0982) (w 0x6843b785c90352 0x3c11381bb0e82 0x8ba01dc02100be 0x6a40eb854f1202)))) (q (q (q (w 0x8432c803b000e 0x4a015c02b044e 0x206404a80e107f2 0x6a42bf8659025a) (w 0x7940ee82b3057e 0x3c12a8105047a 0x4e010802b001a 0x15fc00888230b9d)) (q (w 0x61c50184850352 0x41401086530026 0x8342fe865904aa 0x1872008c00d0056) (w 0x1d6c0e8801380fa 0xbbc03280128077 0xec08d80eb0c9e 0x6a42c685710022))) (q (q (w 0x41432c81a7041a 0xac010800d04aa 0x4407d85148023 0x1014389400f801e) (w 0x4e01684ba8023 0x5ba015c03106d5 0x334329402d9202 0xee007864b0cb2)) (q (w 0xf6007804b0c95 0x12418d403f8076 0x3c3254047826e 0x52408b81348093) (w 0xc34412805d0172 0x24cc0278017006e 0x7c4078801b001a 0x1e9c318403785aa))))) (q (q (q (q (w 0x6ec3a083310b72 0x12e1d081a10ede 0x3cc28782730039 0x12c1a5837b10f2) (w 0x19441d084dd09ca 0x11b4046863b006e 0x195c32a865302a6 0x340dd87410042)) (q (w 0x12401f81f101e2 0xfe0a8816a806f 0x11a027c0f311b1 0x1240278047821a) (w 0xd2c0254037806e 0x1954079846d06f6 0x34027c18707aa 0x1340da4051806e))) (q (q (w 0x192c003811b07aa 0x144026c00d001e 0x8d410a4037806e 0x3cc145801d0586) (w 0x1724239831106fa 0x195c0dd848708da 0x3432c864d0caa 0x8c01f4051806e)) (q (w 0xcca011c78906ae 0xdec011830910be 0xdc0f8815306fa 0x4f2011c0f10006) (w 0x9cc26e823b09ca 0x195400e813308da 0x19441d081bb0e82 0x3cc01b800d0202)))) (q (q (q (w 0x8e02480510046 0x20a01fc62102dd 0x8c08d803f01e6 0xf4011c037001a) (w 0x23040a28468807f 0x1d405b829b0a16 0x34023813f01e6 0xfc00c80490006)) (q (w 0x78a00cc023006e 0xdf41a584a7095e 0x13d4175402386f6 0x63409482f7055e) (w 0x133c23981dd095e 0xe5419d831109aa 0x196408f81ad008a 0x1724106858d0c9a))) (q (q (w 0x1dbc01180750376 0x12432a846d0342 0x103a011c00d0032 0x3b400440378006) (w 0x4c1bd815306aa 0x6401b80c107fe 0x79c05140138006 0xde0118019001a)) (q (w 0x133c088850b0161 0x1d401b84b70e3a 0x12407880030026 0x8c00c800d0146) (w 0x1bcc0c486388027 0x5d4031812105b6 0x23a4170801902c2 0x12432c810d1076)))))) (q (q (q (q (q (w 0x2dc00482730026 0x12408680030636 0x23a441d811d0026 0x240c0248013021a) (w 0x124009810d0032 0x2601280f48007 0x119c08384170de5 0xec326802b08d2)) (q (w 0x34001811b0032 0x13437984668027 0x46c009810d1076 0x4e00780030c96) (w 0x4c00680bf009d 0x43448140038006 0x192c00c80130006 0xeb41374003801e))) (q (q (w 0x4c42cf802701f2 0xe4c01480d10e8e 0x184329818f0d5e 0x5542de84b11202) (w 0x15c4045863b0a8e 0x85414282ad0bce 0x90c15f82c104e6 0x69c10681a9090e)) (q (w 0x19540f585c5052e 0x3432b86590c9a 0xf6a009c0490006 0x196400486210822) (w 0x3402480130236 0xa5404e861c8027 0x240410a862b059e 0x834006864d0cb2)))) (q (q (q (w 0x8e189861c8033 0x23c0c6862b03d2 0xc00c863b0586 0x8342c6864d0cb2) (w 0x16842554019801a 0x1dbc44d87d30696 0x6432980150066 0x3c32586590026)) (q (w 0x960068003034e 0x9403080710305 0x15c400c8653002a 0x3c32586590352) (w 0x96009800d0006 0x20c1b580610335 0x46c00986590012 0x192c00181a90ae2))) (q (q (w 0xba004c00f004a 0x171414b8571057e 0x195c009c1eb0352 0x29a012c1a708de) (w 0xdc401a40278652 0x15c4013865108de 0x2405580030352 0x6432940278cb2)) (q (w 0x240018025004e 0x66006864d001e 0x9644f8311014d 0x15c419887c5030e) (w 0x2432980ab0352 0x3ac00c80030cb2 0x4a004c0190236 0xd4c4ea401988de))))) (q (q (q (q (w 0x8dc16081590eaa 0x9fc156803301de 0x11b40f581a7047a 0x3401086570caa) (w 0x64001800909e6 0x195c006864d001e 0x1c2200cc003034e 0xa6c111402782aa)) (q (w 0xab40aa8049015e 0x7ac0048019034e 0xc006864d0cae 0xbc22e8024805f) (w 0xcc40d487c50ae2 0x194c0018019030e 0x24006801900da 0x141451085248033))) (q (q (w 0x12dc0af84cf0a16 0x67421881e70e3a 0xf9400180490036 0x2400c800d0146) (w 0x21543f58218804b 0x94329402f8922 0x640248009005e 0xdf40438a26804b)) (q (w 0x3ac080866d121e 0x34001801b0146 0x2402480250032 0x960e085148037) (w 0x6e00c80090036 0x12bc1a589130fb5 0x19540d382f70522 0xae408c402f800e)))) (q (q (q (w 0x2940a9825100b6 0x106c33d88f503ee 0x256401784910382 0x2bc0da83d50536) (w 0x640018049001a 0x1b400d811b0012 0xe004800d0036 0x2482004c1550559)) (q (w 0x23840a540198006 0x43406c808507ba 0xe418989628037 0x172c00c80930ca2) (w 0xe3430e804903da 0xc32a864f0cb2 0x9ac31d402f8cae 0x2f4061899b011e))) (q (q (w 0x1f141c6861d005e 0x195c10683310b1a 0x6432c864d0c9e 0xbe024800d0006) (w 0x1f7c21884470175 0xbc00183310b72 0x9cc01340358032 0x74429821303e2)) (q (w 0xd4200ec003001a 0x194400c89db0c32 0xc01a83310b72 0x1944024801d005e) (w 0x7632a802f006a 0xa5c1c680230429 0x34326864f0cae 0x8e00e80190006)))))))) (q (q (q (q (q (q (w 0xb0c31d89db0525 0x8432786570b8a 0x7400180190046 0x262010c03d003b) (w 0x394384801b00d6 0x43400180ad0c26 0x88411e401b803a 0x1540c281dd00ae)) (q (w 0xb840868003001a 0x12400d801d0092 0x69c009401b8042 0x34007864d08de) (w 0x4e32b801d0036 0x4c00dc9c307b5 0x24ac00c8313001a 0x4e32b80030c9e))) (q (q (w 0x341ea844502dd 0x37411640198236 0x5dc068802904da 0x3c325811b000a) (w 0x760b8806e800b 0x37404887bf02a5 0x194c00a802901a2 0x192c32c80131202)) (q (w 0x27c0874021801e 0x5940b980590152 0x39c14681530372 0x150c0ea80a113c2) (w 0x196400181710062 0x4c007864b0316 0x2cc05a84f08047 0x9e43080430a4a)))) (q (q (q (w 0x2094013818901fd 0x193c3b684af0ef2 0x3c325818b0006 0x4c48086530046) (w 0x3401080330ede 0xafc1c0801e8043 0x6740d182cb03be 0x194c32c823d0566)) (q (w 0x49400fc015003a 0x4c32a89c30ca6 0x193c007864b0cb2 0x193401082150006) (w 0x4940704023801a 0x124c412872f0ca6 0x85432c823d03ba 0x4c0108023004f))) (q (q (w 0x1952010c00d0c9a 0x192c32c8013003e 0x854001864f001e 0x4e432981250c9a) (w 0x9c0108131001a 0x193400980210262 0x24041c5401f801a 0x7c30e80030c9e)) (q (w 0x134c03c86528043 0x38c0a3816b002a 0x8410a823d03ba 0x3c32586590026) (w 0x932011c00d0c9a 0x85416740278006 0x8c01389010053 0x3400f861d0c9a))))) (q (q (q (q (w 0x7740c280548047 0x3432680030252 0x8cc007864b021a 0x7c3268021042a) (w 0xa2011c00d0046 0x7c30e80230042 0x5200fc00d0c9a 0xc4c329401d803a)) (q (w 0x192c013801d803a 0x860098659001e 0x84c06a8311117d 0x5e406981550ca2) (w 0x172c32a864f023e 0x9fc0ee828503da 0x7430e81ef0ac2 0x1964009800f0c96))) (q (q (w 0x854010820d0b1a 0x3432680030566 0x86006864d0586 0xb0c15983f704fd) (w 0x7c31d80210c9a 0x86007800d0c96 0x10ec0ce83810135 0x151c1898653070a)) (q (w 0xa140f481df0c3a 0x1964159827f0502 0x34327864d0586 0xb0c15982150006) (w 0x84326801f0c76 0xb41ea401f801a 0x1964009801d0043 0x7c007800d0c96)))) (q (q (q (w 0x2bc01582c8803b 0x8e08d8013001a 0x8400980030141 0x343258023003a) (w 0x7600f8007001e 0xadc17380410575 0x40d280670396 0x44c04b80c90aae)) (q (w 0x6a417687c50ae2 0x61c007800d074e 0x194c00a83eb0016 0x1934007864b0cb2) (w 0x7c0c380030c9e 0x37c0068655003a 0x240418981228003 0x3432680010017))) (q (q (w 0x6c1644001803e 0x7c0008015815e 0x1ebc0954001801a 0x1634009864d0596) (w 0x3432c83eb041a 0x69c00482b08037 0x14003c0070006 0x193400d827305d2)) (q (w 0xf5432981b5030e 0x5dc23f4005801a 0xb941658485000e 0x192c326800505ce) (w 0x61c32983eb001e 0x1934005800d0cb2 0x400e801f001a 0x6006801f002a)))))) (q (q (q (w 0x6bc06781810a8d 0x1304178851508da 0x8440f685cb09e6 0xcc3b7820d0b1a) (w 0xc327800d0c9a 0x4c00b862b0caa 0x16000800f0c96 0x13040088273019d)) (q (w 0x1954326801309e6 0xcc3b780050ca6 0x12a002c001001a 0x1e327846d069e) (w 0x1432886550006 0x1e0038654800b 0x400280250025 0x140038186800b))) (q (w 0x35c00040038006 0x1400c80130006 0x2 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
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
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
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
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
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
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  intro h15 h40 h55 h59 h61 h79 h95 h125 h126 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u123 := (R u127 (R u125 Z3253 125) 127)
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
  have u121 := (R u127 (R u126 (R u125 Z3151 125) 126) 127)
  have u117 := (R u127 (R u126 (R u125 Z3152 125) 126) 127)
  have u109 := (R u127 (R u126 (R u125 Z3153 125) 126) 127)
  have u93 := (R u127 (R u126 (R u125 Z3154 125) 126) 127)
  have u29 := (R (R (R Z3965 u15 15) u79 79) u93 93)
  have u45 := (R (R (R Z3971 u15 15) u79 79) u109 109)
  have u53 := (R (R (R Z3976 u15 15) u79 79) u117 117)
  have u57 := (R (R (R Z3978 u15 15) u79 79) u121 121)
  have u113 := (R (R (R (R (R Z2539 u81 81) u97 97) u114 114) u117 117) u121 121)
  have good : Claims4 f s2387277 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1214,Z2253,Z3861⟩,⟨Z382,Z1407,(R (R Z2645 u119 119) u123 123),Z4135⟩,⟨(R u45 (R u29 Z637 29) 45),(R (R Z1655 u95 95) u128 128),(R Z3095 u59 59),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u18 Z972 18),(R u40 Z2013 40),Z3589,(R u18 Z972 18)⟩⟩,⟨⟨(R u65 Z128 65),Z1235,Z2273,Z3907⟩,⟨(R u65 Z441 65),Z1436,(R Z2697 u114 114),(R u65 Z441 65)⟩,⟨Z790,Z1778,(R u126 Z3220 126),Z790⟩,⟨(R u29 Z1025 29),(R u57 (R u45 Z2076 45) 57),Z3642,(R u29 Z1025 29)⟩⟩,⟨⟨(R u1 Z212 1),(R u82 Z1319 82),Z2368,Z3952⟩,⟨Z521,(R u29 Z1502 29),Z2859,Z521⟩,⟨Z822,(R u98 Z1829 98),Z3323,Z822⟩,⟨(R u82 Z1115 82),(R u98 Z2157 98),Z3762,(R u82 Z1115 82)⟩⟩,⟨⟨Z300,(R Z1367 u59 59),Z2474,Z4038⟩,⟨Z584,(R u63 Z1571 63),(R (R (R u57 Z2935 57) u59 59) u61 61),Z584⟩,⟨Z936,(R u40 (R u34 Z1916 34) 40),Z3495,Z936⟩,⟨Z1185,(R (R Z2221 u111 111) u123 123),Z3813,Z1185⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1218,Z2257,Z3875⟩,⟨Z393,Z1414,Z2655,Z4156⟩,⟨(R (R (R Z670 u79 79) u93 93) u109 109),(R u98 Z1735 98),Z3113,(R (R (R Z670 u79 79) u93 93) u109 109)⟩,⟨Z995,(R u40 Z2019 40),Z3596,Z995⟩⟩,⟨⟨Z172,(R u57 (R u29 Z1254 29) 57),(R (R u45 Z2297 45) u61 61),Z3918⟩,⟨(R u65 Z449 65),Z1440,(R (R (R u53 Z2722 53) u55 55) u61 61),(R u65 Z449 65)⟩,⟨Z794,Z1789,(R u63 Z3236 63),Z794⟩,⟨(R u53 (R u29 Z1043 29) 53),(R (R Z2112 u97 97) u109 109),Z3718,(R u53 (R u29 Z1043 29) 53)⟩⟩,⟨⟨(R u65 Z232 65),(R u82 Z1328 82),(R u126 Z2374 126),(R (R Z3963 u15 15) u79 79)⟩,⟨(R Z533 u15 15),Z1538,(R u40 Z2878 40),(R Z533 u15 15)⟩,⟨(R Z828 u79 79),(R Z1850 u104 104),Z3333,(R Z828 u79 79)⟩,⟨(R Z1151 u55 55),Z2170,Z3787,(R Z1151 u55 55)⟩⟩,⟨⟨(R Z322 u15 15),(R (R Z1389 u95 95) u123 123),(R (R (R Z2486 u104 104) u111 111) u128 128),Z4048⟩,⟨Z597,Z1623,(R u57 Z2969 57),Z597⟩,⟨(R Z941 u17 17),(R u98 Z1938 98),Z3515,(R Z941 u17 17)⟩,⟨Z1190,Z2228,Z3829,Z1190⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1225,Z2262,Z3883⟩,⟨(R Z405 u104 104),Z1425,Z2678,(R Z405 u104 104)⟩,⟨Z719,Z1746,(R (R Z3120 u123 123) u128 128),Z719⟩,⟨(R u82 Z1000 82),(R u40 Z2027 40),Z3618,(R u82 Z1000 82)⟩⟩,⟨⟨Z185,(R u18 Z1290 18),Z2329,Z3929⟩,⟨Z486,(R u29 Z1461 29),(R u53 Z2756 53),Z486⟩,⟨Z814,(R Z1795 u97 97),(R u63 Z3270 63),Z814⟩,⟨(R u18 Z1087 18),(R u34 Z2122 34),Z3724,(R u18 Z1087 18)⟩⟩,⟨⟨(R u65 Z239 65),(R u82 Z1334 82),(R u63 (R u45 Z2396 45) 63),(R (R Z3970 u15 15) u79 79)⟩,⟨Z546,(R u126 Z1542 126),(R (R Z2907 u119 119) u128 128),Z546⟩,⟨(R u82 Z910 82),(R u53 Z1868 53),Z3341,(R u82 Z910 82)⟩,⟨Z1158,(R Z2195 u59 59),Z3800,Z1158⟩⟩,⟨⟨Z333,(R (R Z1393 u95 95) u123 123),Z2604,Z4073⟩,⟨Z612,Z1630,(R (R Z3015 u114 114) u121 121),Z612⟩,⟨Z960,Z1958,Z3543,Z960⟩,⟨Z1197,Z2235,Z3837,Z1197⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1229,Z2268,Z3895⟩,⟨(R u1 Z424 1),Z1429,Z2682,(R u1 Z424 1)⟩,⟨Z723,Z1765,(R u126 (R u125 Z3209 125) 126),Z723⟩,⟨(R u82 Z1010 82),Z2064,Z3633,(R u82 Z1010 82)⟩⟩,⟨⟨Z194,(R u18 Z1303 18),(R u45 Z2336 45),Z3938⟩,⟨(R Z509 u66 66),(R (R u29 Z1471 29) u61 61),(R u126 Z2794 126),(R Z509 u66 66)⟩,⟨Z818,(R u34 Z1803 34),(R u63 Z3274 63),Z818⟩,⟨(R u82 Z1107 82),(R u98 Z2148 98),Z3739,(R u82 Z1107 82)⟩⟩,⟨⟨Z287,Z1355,(R u40 Z2449 40),(R (R Z3979 u15 15) u79 79)⟩,⟨Z558,(R u63 Z1560 63),(R u57 Z2922 57),Z558⟩,⟨Z924,(R (R (R Z1904 u97 97) u109 109) u117 117),Z3439,Z924⟩,⟨(R (R Z1180 u95 95) u119 119),Z2211,Z3806,(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨(R Z347 u79 79),Z1400,(R (R Z2620 u55 55) u59 59),Z4108⟩,⟨Z616,Z1646,Z3091,Z616⟩,⟨(R Z964 u81 81),(R (R Z2006 u104 104) u111 111),Z3575,(R Z964 u81 81)⟩,⟨Z1210,Z2242,Z3849,Z1210⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1215,Z2254,Z3864⟩,⟨Z384,Z1410,(R (R (R Z2646 u113 113) u119 119) u123 123),Z4137⟩,⟨(R u45 (R u29 Z638 29) 45),(R (R Z1656 u95 95) u128 128),(R Z3096 u59 59),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u18 Z973 18),(R u40 Z2015 40),Z3591,(R u18 Z973 18)⟩⟩,⟨⟨(R u65 Z129 65),(R u57 (R u29 Z1242 29) 57),(R u45 Z2281 45),Z3909⟩,⟨(R u65 Z443 65),Z1437,(R Z2699 u114 114),(R u65 Z443 65)⟩,⟨Z791,Z1779,(R u126 Z3221 126),Z791⟩,⟨(R u53 (R u29 Z1032 29) 53),(R u57 (R u45 Z2083 45) 57),Z3644,(R u53 (R u29 Z1032 29) 53)⟩⟩,⟨⟨(R u65 Z225 65),(R u82 Z1322 82),(R u126 Z2369 126),Z3955⟩,⟨Z522,(R u29 Z1503 29),Z2870,Z522⟩,⟨Z823,(R u98 Z1839 98),Z3325,Z823⟩,⟨(R u82 Z1120 82),(R u98 Z2158 98),Z3763,(R u82 Z1120 82)⟩⟩,⟨⟨Z303,Z1375,(R (R (R Z2482 u104 104) u111 111) u128 128),Z4041⟩,⟨Z590,Z1606,(R (R (R u57 Z2938 57) u59 59) u61 61),Z590⟩,⟨Z937,(R u40 (R u34 Z1917 34) 40),Z3496,Z937⟩,⟨Z1186,(R (R Z2222 u111 111) u123 123),Z3817,Z1186⟩⟩⟩,⟨⟨⟨Z88,Z1222,Z2258,Z3880⟩,⟨(R Z401 u104 104),Z1421,Z2656,Z4163⟩,⟨Z674,(R u98 Z1736 98),Z3117,Z674⟩,⟨(R u82 Z997 82),(R u40 Z2020 40),Z3613,(R u82 Z997 82)⟩⟩,⟨⟨Z175,Z1264,(R (R u45 Z2299 45) u61 61),(R (R Z3919 u15 15) u79 79)⟩,⟨(R u65 Z450 65),Z1441,(R (R (R u53 Z2724 53) u55 55) u61 61),(R u65 Z450 65)⟩,⟨Z795,Z1790,(R u63 Z3246 63),Z795⟩,⟨Z1052,(R (R (R Z2115 u97 97) u109 109) u121 121),Z3719,Z1052⟩⟩,⟨⟨(R u65 Z233 65),(R u82 Z1329 82),(R u126 Z2375 126),(R (R Z3964 u15 15) u79 79)⟩,⟨(R Z534 u15 15),(R u126 Z1539 126),(R Z2881 u55 55),(R Z534 u15 15)⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z1852,Z3335,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R Z1153 u55 55),Z2174,Z3789,(R Z1153 u55 55)⟩⟩,⟨⟨Z329,(R (R Z1390 u95 95) u123 123),(R (R Z2487 u104 104) u128 128),Z4067⟩,⟨Z598,Z1627,(R (R Z2991 u50 50) u62 62),Z598⟩,⟨Z948,(R u98 Z1948 98),Z3538,Z948⟩,⟨Z1191,Z2229,Z3830,Z1191⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1226,Z2265,Z3884⟩,⟨Z406,Z1426,Z2679,Z406⟩,⟨Z720,Z1752,(R (R Z3122 u123 123) u128 128),Z720⟩,⟨(R u82 Z1007 82),(R u40 Z2028 40),Z3619,(R u82 Z1007 82)⟩⟩,⟨⟨(R Z188 u66 66),(R u18 Z1293 18),(R u45 Z2330 45),Z3931⟩,⟨Z497,(R u29 Z1464 29),(R u53 Z2757 53),Z497⟩,⟨Z815,(R Z1796 u97 97),(R u63 Z3271 63),Z815⟩,⟨(R u18 Z1089 18),(R u34 Z2125 34),Z3735,(R u18 Z1089 18)⟩⟩,⟨⟨Z244,Z1337,(R u63 Z2399 63),(R (R Z3972 u15 15) u79 79)⟩,⟨Z547,(R u126 Z1545 126),(R (R (R Z2909 u104 104) u119 119) u128 128),Z547⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u53 (R u45 Z1872 45) 53),Z3384,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨Z1161,(R Z2196 u59 59),Z3801,Z1161⟩⟩,⟨⟨Z336,Z1394,(R (R Z2615 u55 55) u59 59),Z4075⟩,⟨Z613,Z1631,Z3071,Z613⟩,⟨Z961,(R Z1984 u55 55),Z3564,Z961⟩,⟨Z1199,Z2236,Z3840,Z1199⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1230,Z2269,Z3896⟩,⟨(R u65 Z434 65),Z1430,Z2690,(R u65 Z434 65)⟩,⟨Z777,(R Z1768 u33 33),(R u126 (R u125 Z3210 125) 126),Z777⟩,⟨(R u82 Z1011 82),(R u57 Z2067 57),Z3635,(R u82 Z1011 82)⟩⟩,⟨⟨(R u1 Z205 1),(R u18 Z1306 18),Z2342,(R (R Z3940 u15 15) u79 79)⟩,⟨(R Z510 u66 66),(R (R u29 Z1473 29) u61 61),Z2795,(R Z510 u66 66)⟩,⟨Z819,(R u40 (R u34 Z1811 34) 40),Z3317,Z819⟩,⟨(R u82 Z1109 82),(R u98 Z2151 98),Z3741,(R u82 Z1109 82)⟩⟩,⟨⟨Z288,(R Z1363 u59 59),(R u40 Z2450 40),Z4017⟩,⟨(R Z559 u79 79),(R u63 Z1562 63),(R u57 Z2932 57),(R Z559 u79 79)⟩,⟨Z926,Z1905,Z3488,Z926⟩,⟨(R (R Z1181 u95 95) u119 119),(R (R Z2217 u111 111) u123 123),Z3808,(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨(R Z348 u79 79),Z1401,Z2630,Z4115⟩,⟨Z617,Z1649,(R Z3092 u59 59),Z617⟩,⟨(R Z966 u81 81),(R (R (R Z2008 u104 104) u111 111) u119 119),Z3577,(R Z966 u81 81)⟩,⟨Z1211,Z2243,Z3854,Z1211⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1216,Z2255,Z3866⟩,⟨Z385,Z1412,Z2647,Z4139⟩,⟨(R (R (R Z667 u79 79) u93 93) u109 109),(R (R Z1657 u95 95) u128 128),Z3111,(R (R (R Z667 u79 79) u93 93) u109 109)⟩,⟨(R u18 Z983 18),(R u40 Z2016 40),Z3593,(R u18 Z983 18)⟩⟩,⟨⟨(R u65 Z130 65),(R u57 Z1245 57),(R u45 Z2283 45),Z3912⟩,⟨(R u65 Z446 65),Z1438,(R u53 Z2719 53),(R u65 Z446 65)⟩,⟨Z792,Z1780,(R (R u126 Z3229 126) u128 128),Z792⟩,⟨(R u29 Z1037 29),Z2094,Z3686,(R u29 Z1037 29)⟩⟩,⟨⟨(R u65 Z227 65),(R u82 Z1323 82),Z2370,Z3957⟩,⟨Z528,(R u29 Z1506 29),(R u40 Z2871 40),Z528⟩,⟨(R Z824 u79 79),(R u98 Z1840 98),Z3327,(R Z824 u79 79)⟩,⟨Z1129,(R u98 Z2163 98),Z3784,Z1129⟩⟩,⟨⟨Z310,Z1381,(R (R Z2484 u111 111) u128 128),Z4044⟩,⟨Z593,Z1618,Z2965,Z593⟩,⟨(R Z938 u17 17),(R u98 Z1936 98),Z3498,(R Z938 u17 17)⟩,⟨Z1187,Z2223,Z3823,Z1187⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1223,Z2259,Z3881⟩,⟨(R Z402 u104 104),Z1423,Z2665,(R Z402 u104 104)⟩,⟨Z715,(R u98 Z1739 98),(R (R Z3118 u123 123) u128 128),Z715⟩,⟨(R u82 Z998 82),(R u40 Z2021 40),Z3614,(R u82 Z998 82)⟩⟩,⟨⟨Z176,(R (R (R Z1286 u81 81) u93 93) u121 121),(R (R u45 Z2300 45) u61 61),Z3925⟩,⟨(R u65 Z452 65),Z1444,(R (R (R u53 Z2726 53) u55 55) u61 61),(R u65 Z452 65)⟩,⟨Z796,Z1791,(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63),Z796⟩,⟨(R (R (R Z1074 u81 81) u93 93) u117 117),Z2117,Z3721,(R (R (R Z1074 u81 81) u93 93) u117 117)⟩⟩,⟨⟨(R u65 Z237 65),(R u82 Z1331 82),(R u63 (R u45 Z2385 45) 63),(R (R Z3966 u15 15) u79 79)⟩,⟨Z541,Z1540,Z2898,Z541⟩,⟨(R u82 Z906 82),(R u53 (R u45 Z1860 45) 53),Z3337,(R u82 Z906 82)⟩,⟨(R Z1154 u55 55),(R Z2191 u59 59),Z3791,(R Z1154 u55 55)⟩⟩,⟨⟨Z330,(R Z1391 u123 123),(R u57 (R u53 Z2499 53) 57),Z4068⟩,⟨Z606,Z1628,(R u126 Z3003 126),Z606⟩,⟨Z951,(R u98 Z1950 98),Z3539,Z951⟩,⟨Z1192,Z2230,Z3833,Z1192⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1227,Z2266,Z3885⟩,⟨(R u1 Z417 1),Z1427,Z2680,(R u1 Z417 1)⟩,⟨Z721,Z1754,(R Z3123 u128 128),Z721⟩,⟨(R u82 Z1008 82),(R u40 Z2030 40),Z3620,(R u82 Z1008 82)⟩⟩,⟨⟨(R Z190 u66 66),(R u18 Z1297 18),(R u45 Z2331 45),Z3934⟩,⟨Z498,(R (R u29 Z1469 29) u61 61),(R (R Z2779 u50 50) u62 62),Z498⟩,⟨Z816,(R u40 (R u34 Z1800 34) 40),(R u63 Z3272 63),Z816⟩,⟨(R u18 Z1094 18),(R u34 Z2134 34),Z3737,(R u18 Z1094 18)⟩⟩,⟨⟨Z275,Z1341,Z2435,(R (R Z3975 u15 15) u79 79)⟩,⟨Z548,(R u126 Z1546 126),(R (R (R Z2910 u104 104) u119 119) u128 128),Z548⟩,⟨Z917,Z1882,Z3422,Z917⟩,⟨(R (R Z1177 u95 95) u119 119),Z2200,Z3803,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨Z342,Z1395,(R (R Z2616 u55 55) u59 59),Z4077⟩,⟨Z614,Z1643,Z3086,Z614⟩,⟨Z962,Z1997,Z3572,Z962⟩,⟨Z1200,Z2239,Z3845,Z1200⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1231,Z2270,(R (R Z3897 u15 15) u79 79)⟩,⟨(R u65 Z437 65),Z1432,Z2691,(R u65 Z437 65)⟩,⟨Z788,(R Z1769 u33 33),(R u126 (R u125 Z3211 125) 126),Z788⟩,⟨Z1021,(R u57 (R u45 Z2070 45) 57),Z3639,Z1021⟩⟩,⟨⟨(R u1 Z207 1),Z1311,Z2344,Z3946⟩,⟨Z512,Z1500,(R u126 Z2799 126),Z512⟩,⟨Z820,(R u98 Z1827 98),Z3318,Z820⟩,⟨(R u82 Z1113 82),(R u98 Z2152 98),Z3756,(R u82 Z1113 82)⟩⟩,⟨⟨Z293,(R Z1364 u59 59),(R u40 Z2453 40),Z4019⟩,⟨(R Z560 u79 79),(R u63 (R u29 Z1566 29) 63),(R (R (R u57 Z2933 57) u59 59) u61 61),(R Z560 u79 79)⟩,⟨Z934,(R u40 (R u34 Z1906 34) 40),Z3489,Z934⟩,⟨Z1182,(R (R Z2219 u111 111) u123 123),Z3809,Z1182⟩⟩,⟨⟨(R Z352 u79 79),Z1404,(R (R (R Z2641 u113 113) u119 119) u123 123),Z4120⟩,⟨Z618,(R Z1653 u95 95),(R Z3093 u59 59),Z618⟩,⟨(R Z967 u81 81),(R (R (R Z2009 u104 104) u111 111) u119 119),Z3578,(R Z967 u81 81)⟩,⟨Z1212,Z2250,Z3858,Z1212⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z1217,Z2256,Z3868⟩,⟨Z387,Z1413,Z2652,Z4154⟩,⟨(R (R (R Z668 u79 79) u93 93) u109 109),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3112,(R (R (R Z668 u79 79) u93 93) u109 109)⟩,⟨(R u18 Z985 18),(R u40 Z2018 40),Z3594,(R u18 Z985 18)⟩⟩,⟨⟨Z139,(R u57 (R u29 Z1248 29) 57),(R u45 Z2285 45),Z3916⟩,⟨(R u65 Z447 65),Z1439,(R (R (R u53 Z2721 53) u55 55) u61 61),(R u65 Z447 65)⟩,⟨Z793,Z1781,(R u63 Z3235 63),Z793⟩,⟨(R u53 (R u29 Z1038 29) 53),(R (R (R Z2111 u97 97) u109 109) u121 121),Z3716,(R u53 (R u29 Z1038 29) 53)⟩⟩,⟨⟨(R u65 Z231 65),(R u82 Z1325 82),(R u126 Z2371 126),Z3959⟩,⟨Z532,(R u29 Z1508 29),Z2872,Z532⟩,⟨(R Z825 u79 79),(R u98 Z1841 98),Z3328,(R Z825 u79 79)⟩,⟨Z1130,Z2166,Z3786,Z1130⟩⟩,⟨⟨Z316,(R Z1388 u95 95),(R (R (R Z2485 u104 104) u111 111) u128 128),Z4046⟩,⟨Z596,Z1620,(R u57 Z2968 57),Z596⟩,⟨(R Z940 u17 17),(R u98 Z1937 98),Z3500,(R Z940 u17 17)⟩,⟨Z1188,Z2224,Z3826,Z1188⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1224,Z2261,Z3882⟩,⟨(R Z403 u104 104),Z1424,(R Z2673 u50 50),(R Z403 u104 104)⟩,⟨Z718,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z3119 u123 123) u128 128),Z718⟩,⟨(R u82 Z999 82),(R u40 Z2025 40),Z3616,(R u82 Z999 82)⟩⟩,⟨⟨Z184,Z1288,(R (R u45 Z2302 45) u61 61),Z3928⟩,⟨Z471,(R u29 Z1452 29),Z2753,Z471⟩,⟨Z797,(R Z1794 u97 97),(R u63 Z3269 63),Z797⟩,⟨Z1076,(R u34 Z2119 34),Z3722,Z1076⟩⟩,⟨⟨(R u65 Z238 65),(R u82 Z1332 82),(R u63 (R u45 Z2394 45) 63),(R (R Z3969 u15 15) u79 79)⟩,⟨Z542,(R u126 Z1541 126),(R (R (R Z2906 u104 104) u119 119) u128 128),Z542⟩,⟨(R u82 Z907 82),(R u53 (R u45 Z1866 45) 53),Z3339,(R u82 Z907 82)⟩,⟨(R Z1155 u55 55),(R Z2193 u59 59),Z3799,(R Z1155 u55 55)⟩⟩,⟨⟨Z332,(R (R Z1392 u95 95) u123 123),Z2594,Z4070⟩,⟨Z608,Z1629,(R u126 Z3004 126),Z608⟩,⟨Z952,(R Z1955 u104 104),Z3540,Z952⟩,⟨Z1196,Z2233,Z3835,Z1196⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1228,Z2267,Z3886⟩,⟨(R u1 Z421 1),Z1428,Z2681,(R u1 Z421 1)⟩,⟨Z722,Z1763,(R u126 (R u125 Z3208 125) 126),Z722⟩,⟨(R u82 Z1009 82),(R u40 Z2031 40),Z3632,(R u82 Z1009 82)⟩⟩,⟨⟨(R Z191 u66 66),(R u18 Z1299 18),(R u45 Z2333 45),Z3936⟩,⟨(R Z507 u66 66),(R (R u29 Z1470 29) u61 61),(R u126 Z2793 126),(R Z507 u66 66)⟩,⟨Z817,(R u34 Z1802 34),(R u63 Z3273 63),Z817⟩,⟨(R u82 Z1103 82),(R u98 Z2145 98),Z3738,(R u82 Z1103 82)⟩⟩,⟨⟨Z277,Z1343,Z2448,(R (R Z3977 u15 15) u79 79)⟩,⟨Z554,(R u63 (R u29 Z1557 29) 63),(R (R Z2911 u104 104) u128 128),Z554⟩,⟨Z922,(R (R (R Z1903 u97 97) u109 109) u117 117),Z3427,Z922⟩,⟨(R (R Z1179 u95 95) u119 119),Z2205,Z3805,(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨Z345,Z1399,(R (R Z2619 u55 55) u59 59),Z4105⟩,⟨Z615,Z1644,Z3089,Z615⟩,⟨Z963,(R (R (R Z2005 u104 104) u111 111) u119 119),Z3574,Z963⟩,⟨Z1202,Z2241,Z3847,Z1202⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1234,Z2271,Z3903⟩,⟨(R u65 Z440 65),Z1433,(R Z2696 u114 114),(R u65 Z440 65)⟩,⟨Z789,Z1777,(R u126 (R u125 Z3212 125) 126),Z789⟩,⟨Z1023,(R u57 Z2074 57),Z3641,Z1023⟩⟩,⟨⟨(R u1 Z211 1),(R u82 Z1316 82),(R u126 Z2367 126),Z3949⟩,⟨Z516,(R u29 Z1501 29),(R (R Z2802 u114 114) u117 117),Z516⟩,⟨Z821,(R u98 Z1828 98),Z3319,Z821⟩,⟨(R u82 Z1114 82),(R u98 Z2154 98),Z3758,(R u82 Z1114 82)⟩⟩,⟨⟨(R Z296 u66 66),(R Z1366 u59 59),Z2458,Z4035⟩,⟨Z565,(R u63 (R u29 Z1568 29) 63),(R (R (R u57 Z2934 57) u59 59) u61 61),Z565⟩,⟨Z935,(R u34 Z1911 34),Z3493,Z935⟩,⟨Z1184,(R Z2220 u123 123),Z3810,Z1184⟩⟩,⟨⟨Z353,Z1406,(R (R (R Z2642 u113 113) u119 119) u123 123),Z4122⟩,⟨(R u45 (R u29 Z628 29) 45),(R (R Z1654 u95 95) u128 128),(R Z3094 u59 59),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u18 Z971 18),(R (R Z2010 u111 111) u119 119),Z3579,(R u18 Z971 18)⟩,⟨Z1213,Z2252,Z3860,Z1213⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
