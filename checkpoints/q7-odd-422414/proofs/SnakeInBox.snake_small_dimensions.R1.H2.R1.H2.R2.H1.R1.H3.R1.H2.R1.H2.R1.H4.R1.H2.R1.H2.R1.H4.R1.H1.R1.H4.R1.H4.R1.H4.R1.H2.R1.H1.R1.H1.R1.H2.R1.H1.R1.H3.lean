import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2577049 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3424567) (lf 155655) (lf 155655)) (node (lf 18144022437905) (lf 15705071722) (lf 18144022437905) (lf 18144022437905)) (lf 106115557187757) (lf 123709890977949)) (node (node (lf 9887797121270329483274) (lf 3539315) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 127005875314855) (lf 127008023060679) (lf 135805324288199)) (node (node (lf 1237015) (lf 102265050841116) (lf 1237015) (lf 1237015)) (lf 35737416622121) (lf 50033618214931) (lf 1666395090623021106)) (node (node (lf 87421711769747) (lf 548910) (lf 87421711769747) (lf 87421711769747)) (lf 1107986675685277846) (lf 66526426882121) (lf 68727329235005))) (node (node (node (lf 1543626759) (lf 3195205) (lf 1543626759) (lf 1543626759)) (node (lf 88521357631641) (lf 16912449614) (lf 88521357631641) (lf 88521357631641)) (lf 9298023808194401697964) (lf 9298167940976811278492)) (node (node (lf 43433863667727) (lf 3506557) (lf 43433863667727) (lf 43433863667727)) (lf 12416589993) (lf 15638143177) (lf 16712016073)) (node (node (lf 87421443301511) (lf 10603577374) (lf 87421443301511) (lf 87421443301511)) (lf 92484965266054652776169490) (lf 8929188018558074372242) (lf 68727597867093)) (node (node (lf 6862900449933387776138) (lf 13087719478) (lf 6862900449933387776138) (lf 6862900449933387776138)) (lf 106115288719541) (lf 136903762026649) (lf 3187075))) (node (node (node (lf 13745036271623) (lf 3490135) (lf 13745036271623) (lf 13745036271623)) (node (lf 106113677861009) (lf 15033213024) (lf 106113677861009) (lf 106113677861009)) (lf 869298094524989600) (lf 123710025212065)) (node (node (lf 792721505079361672) (lf 119856431841296) (lf 792721505079361672) (lf 792721505079361672)) (lf 1053944578930204834) (lf 630859) (lf 1062978719843958954)) (node (node (lf 7896026205551422750854) (lf 138549069316126) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 3825639475) (lf 14832836821) (lf 9150688575524852891828)) (node (node (lf 121508719763613) (lf 119859250413626) (lf 121508719763613) (lf 121508719763613)) (lf 7084382990303170461848) (lf 122610379350227) (lf 3424537))) (node (node (node (lf 1812062219) (lf 3309923) (lf 1812062219) (lf 1812062219)) (node (lf 1384611) (lf 133056342933606) (lf 1384611) (lf 1384611)) (lf 1646787) (lf 860261)) (node (node (lf 10403111059) (lf 13087473688) (lf 10403111059) (lf 10403111059)) (lf 15906250925) (lf 5302181903) (lf 876591)) (node (node (lf 7969822186296669536392) (lf 14631067738) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 16443220149) (lf 122610110881943) (lf 1693419988130267224)) (node (node (lf 88521357615247) (lf 15369502784) (lf 88521357615247) (lf 88521357615247)) (lf 103366643761306) (lf 53332555817037) (lf 3309861)))) (node (node (node (node (lf 1204359) (lf 3391803) (lf 1204359) (lf 1204359)) (node (lf 53328528793617) (lf 16644595832) (lf 53328528793617) (lf 53328528793617)) (lf 139100906021045) (lf 121510733389981)) (node (node (lf 918828891648401546) (lf 3375481) (lf 918828891648401546) (lf 918828891648401546)) (lf 1035927981128999074) (lf 1035937878814244998) (lf 1108013067185963206)) (node (node (lf 30238650343447) (lf 10469621788) (lf 30238650343447) (lf 30238650343447)) (lf 11215841098488869093392) (lf 102158438002440724053245970) (lf 134706483716275)) (node (node (lf 102814874558611) (lf 14630469678) (lf 102814874558611) (lf 102814874558611)) (lf 1515577) (lf 66526963769369) (lf 1711436585126035516))) (node (node (node (lf 4764917767) (lf 3342661) (lf 4764917767) (lf 4764917767)) (node (lf 88521357598865) (lf 15369683030) (lf 88521357598865) (lf 88521357598865)) (lf 9298023808193998979228) (lf 15101321431)) (node (node (lf 86871083442314) (lf 85771570872336) (lf 86871083442314) (lf 86871083442314)) (lf 15637881001) (lf 1663051) (lf 9150634525732254580904)) (node (node (lf 118207768879239) (lf 10603749406) (lf 118207768879239) (lf 118207768879239)) (lf 100617462112403) (lf 6241820755) (lf 139104933028083)) (node (node (lf 8043618171440365453450) (lf 123157516910646) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 106115288719513) (lf 136903761928345) (lf 3326211))) (node (node (node (lf 84122371432583) (lf 3440987) (lf 84122371432583) (lf 84122371432583)) (node (lf 8264866511433774596240) (lf 133055940280416) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 106115221553312) (lf 1013431976714764448)) (node (node (lf 3422724115) (lf 126453501706256) (lf 3422724115) (lf 3422724115)) (lf 4094009387) (lf 630797) (lf 16980484331)) (node (node (lf 84628054252200188107210772) (lf 12215148598) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 4094107701) (lf 14832803989) (lf 16712130791)) (node (node (lf 8117288054694580748428) (lf 126456320278586) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 1531963) (lf 121510733439131) (lf 3326235))) (node (node (node (lf 5033385995) (lf 3228009) (lf 5033385995) (lf 5033385995)) (node (lf 1482921) (lf 136355146301546) (lf 1482921) (lf 1482921)) (lf 1745097) (lf 1908965)) (node (node (lf 14161240211) (lf 123155503644696) (lf 14161240211) (lf 14161240211)) (lf 26941189349415) (lf 5302214671) (lf 1648375744579616814)) (node (node (lf 17044376608787) (lf 15435874339) (lf 17044376608787) (lf 17044376608787)) (lf 31339772796951) (lf 9076798002144061571270) (lf 136905775554745)) (node (node (lf 122606218076311) (lf 136352327729216) (lf 122606218076311) (lf 122606218076311)) (lf 68723839311931) (lf 68725718605853) (lf 3309867)))) (node (node (node (node (lf 1335435) (lf 3350935) (lf 1335435) (lf 1335435)) (node (lf 53328528777241) (lf 14630469710) (lf 53328528777241) (lf 53328528777241)) (lf 106115557138589) (lf 139103322218701)) (node (node (lf 17043571204103) (lf 3506553) (lf 17043571204103) (lf 17043571204103)) (lf 3825606697) (lf 729161) (lf 1108012517094375590)) (node (node (lf 30238650327059) (lf 10469810204) (lf 30238650327059) (lf 30238650327059)) (lf 106114751733905) (lf 118211795902611) (lf 1108019665061036210)) (node (node (lf 120409073885339) (lf 15435874350) (lf 120409073885339) (lf 120409073885339)) (lf 35737953558553) (lf 123709622509769) (lf 139104127525053))) (node (node (node (lf 13355786375) (lf 3162443) (lf 13355786375) (lf 13355786375)) (node (lf 123705863954577) (lf 123159932829786) (lf 123705863954577) (lf 123705863954577)) (lf 35737953509409) (lf 14967038111)) (node (node (lf 3288473615) (lf 9664053264) (lf 3288473615) (lf 3288473615)) (lf 32438747504683) (lf 99740291179273090748661770) (lf 7181459499)) (node (node (lf 100615985488007) (lf 119857371365406) (lf 100615985488007) (lf 100615985488007)) (lf 102816619585683) (lf 7852466261) (lf 139104664576181)) (node (node (lf 51129237069845) (lf 128655075131446) (lf 51129237069845) (lf 51129237069845)) (lf 136901614297241) (lf 9150562459341049888920) (lf 3547567))) (node (node (node (lf 110512261243017) (lf 3318163) (lf 110512261243017) (lf 110512261243017)) (node (lf 417827) (lf 15705350250) (lf 417827) (lf 417827)) (lf 680003) (lf 1859683)) (node (node (lf 5570224147) (lf 138548129792016) (lf 5570224147) (lf 5570224147)) (lf 7315365933) (lf 15906480331) (lf 139104127639725)) (node (node (lf 119307817394327) (lf 12886237248) (lf 119307817394327) (lf 119307817394327)) (lf 12416622771) (lf 1540279456911474758) (lf 16577880279)) (node (node (lf 8117414157133615890572) (lf 138550948364346) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 1414163272303001626) (lf 122610245001371) (lf 3359007))) (node (node (node (lf 13624254603) (lf 3244397) (lf 13624254603) (lf 13624254603)) (node (lf 1876149) (lf 138555109113976) (lf 1876149) (lf 1876149)) (lf 1876181) (lf 7047274595)) (node (node (lf 46731190542357) (lf 133051108442136) (lf 46731190542357) (lf 46731190542357)) (lf 3288719399) (lf 6510206993) (lf 1933488)) (node (node (lf 50029725442067) (lf 16241680498) (lf 50029725442067) (lf 50029725442067)) (lf 1396146124410372118) (lf 9076798002144061472918) (lf 136905641107641)) (node (node (lf 999887088878043278) (lf 14362001475) (lf 999887088878043278) (lf 999887088878043278)) (lf 35738221977629) (lf 53332555702301) (lf 3506479)))) (node (node (node (node (lf 873787397950750854) (lf 3506497) (lf 873787397950750854) (lf 873787397950750854)) (node (lf 35736342700049) (lf 15435874382) (lf 35736342700049) (lf 35736342700049)) (lf 139101174472861) (lf 139103053652125)) (node (node (lf 25840603750411) (lf 3375485) (lf 25840603750411) (lf 25840603750411)) (lf 11879653543) (lf 7047028745) (lf 15638257865)) (node (node (lf 47832447049751) (lf 133051376877596) (lf 47832447049751) (lf 47832447049751)) (lf 864788446778294416) (lf 120410953375891) (lf 2007157)) (node (node (lf 120407194820747) (lf 16912449582) (lf 120407194820747) (lf 120407194820747)) (lf 66524816023605) (lf 119311441666201) (lf 139104060407996))) (node (node (node (lf 11208417415) (lf 3342675) (lf 11208417415) (lf 11208417415)) (node (lf 123705863938201) (lf 128657491050586) (lf 123705863938201) (lf 123705863938201)) (lf 1441187618644951072) (lf 6510321697)) (node (node (lf 6493974569610265067656) (lf 9664225296) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 129205167038635) (lf 129207314768011) (lf 130307900137643)) (node (node (lf 7895918115861830975622) (lf 126454441230366) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 6863008549520194945170) (lf 14564368595) (lf 136905641074869)) (node (node (lf 88521223397525) (lf 105565599039546) (lf 88521223397525) (lf 88521223397525)) (lf 106115288604825) (lf 1558296054712647754) (lf 3178773))) (node (node (node (lf 900812294652559497) (lf 3490145) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 1466531) (lf 16644874360) (lf 1466531) (lf 1466531)) (lf 1728707) (lf 8634112179769926238370)) (node (node (lf 10134659219) (lf 10200924184) (lf 10134659219) (lf 10134659219)) (lf 11611234445) (lf 15906480269) (lf 139104127393965)) (node (node (lf 119309428072601) (lf 1335374) (lf 119309428072601) (lf 119309428072601)) (lf 12685090997) (lf 122610110882003) (lf 16577650871)) (node (node (lf 1288047087694594070) (lf 117660629778496) (lf 1288047087694594070) (lf 1288047087694594070)) (lf 103916399583387) (lf 990912328639266970) (lf 3522847))) (node (node (node (lf 11476885643) (lf 3359091) (lf 11476885643) (lf 11476885643)) (lf 30239724199943) (lf 47833655336967) (lf 6913024071)) (node (node (lf 99516071190675) (lf 10469269532) (lf 99516071190675) (lf 99516071190675)) (lf 3154436111) (lf 50033618231379) (lf 64329148424243)) (node (node (lf 32437673615371) (lf 16912769148) (lf 32437673615371) (lf 32437673615371)) (lf 100617327796375) (lf 66526426882133) (lf 1121531562716496056)) (node (node (lf 18144022470681) (lf 15033983072) (lf 18144022470681) (lf 18144022470681)) (lf 68723839311901) (lf 105181121517887267174711324) (lf 3277107))))) (node (node (node (node (node (lf 155659) (lf 3506487) (lf 155659) (lf 155659)) (node (lf 35736342749209) (lf 16241279043) (lf 35736342749209) (lf 35736342749209)) (lf 106115557187741) (lf 139103053766869)) (node (node (lf 112710479093899) (lf 3309941) (lf 112710479093899) (lf 112710479093899)) (lf 127004935774343) (lf 127007083520135) (lf 135805324288167)) (node (node (lf 17044108140563) (lf 105563585773596) (lf 17044108140563) (lf 17044108140563)) (lf 35737416622097) (lf 63227757748243) (lf 135806129692899)) (node (node (lf 87421711769739) (lf 1597486) (lf 87421711769739) (lf 87421711769739)) (lf 9076626847213796245654) (lf 66526426882073) (lf 1711436585663037532))) (node (node (node (lf 2617368583) (lf 3227973) (lf 2617368583) (lf 2617368583)) (node (lf 88521357631633) (lf 119861129461846) (lf 88521357631633) (lf 88521357631633)) (lf 9298023808194401697948) (lf 9298154428528259072156)) (node (node (lf 87420906365067) (lf 3539325) (lf 87420906365067) (lf 87420906365067)) (lf 11879653513) (lf 14564270217) (lf 16712016041)) (node (node (lf 100615985504407) (lf 100066161770526) (lf 100615985504407) (lf 100615985504407)) (lf 92487031301390908245950482) (lf 8929206032956583854226) (lf 68727597867061)) (node (node (lf 8043492070650799079562) (lf 12214452278) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 101717107974297) (lf 136904298930377) (lf 3227907))) (node (node (node (lf 22541666230281) (lf 3539287) (lf 22541666230281) (lf 22541666230281)) (node (lf 123705863905425) (lf 15369764960) (lf 123705863905425) (lf 123705863905425)) (lf 106115490054320) (lf 123710025179297)) (node (node (lf 1204243) (lf 123154966773776) (lf 1204243) (lf 1204243)) (lf 1053936882281627786) (lf 7315497035) (lf 129207784521898)) (node (node (lf 1253401) (lf 376867) (lf 1253401) (lf 1253401)) (lf 4094074931) (lf 16443449557) (lf 9298262528114529304756)) (node (node (lf 121506572181645) (lf 123157785346106) (lf 121506572181645) (lf 121506572181645)) (lf 9150449853405433594024) (lf 122610379350219) (lf 3490073))) (node (node (node (lf 2885804043) (lf 3342691) (lf 2885804043) (lf 2885804043)) (node (lf 1417379) (lf 136354877866086) (lf 1417379) (lf 1417379)) (lf 1679555) (lf 893029)) (node (node (lf 12013723795) (lf 10201186328) (lf 12013723795) (lf 12013723795)) (lf 15906349229) (lf 647183) (lf 843855)) (node (node (lf 7969822190145161576584) (lf 15033172003) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 16443154581) (lf 122609976631495) (lf 1693419988130267192)) (node (node (lf 122606352326811) (lf 126456722931776) (lf 122606352326811) (lf 122606352326811)) (lf 102816283967642) (lf 68725987057755) (lf 3326245)))) (node (node (node (node (lf 1335431) (lf 3440955) (lf 1335431) (lf 1335431)) (node (lf 53330676293663) (lf 16912449603) (lf 53330676293663) (lf 53330676293663)) (lf 103916399599773) (lf 139103053766813)) (node (node (lf 918828892453707914) (lf 3408249) (lf 918828892453707914) (lf 918828892453707914)) (lf 1035920284480454790) (lf 1646665) (lf 1108013067185963174)) (node (node (lf 47830836387863) (lf 117658213859356) (lf 47830836387863) (lf 47830836387863)) (lf 106114751766673) (lf 102158438020455122562727954) (lf 134706483585203)) (node (node (lf 120407060603027) (lf 15033172014) (lf 120407060603027) (lf 120407060603027)) (lf 35737953558581) (lf 123709622509781) (lf 139104664527069))) (node (node (node (lf 4765048839) (lf 3162439) (lf 4765048839) (lf 4765048839)) (node (lf 106113677910169) (lf 126458199326806) (lf 106113677910169) (lf 106113677910169)) (lf 1581121) (lf 15101321375)) (node (node (lf 86871083442310) (lf 86871082516496) (lf 86871083442310) (lf 86871083442310)) (lf 15637749897) (lf 50033081294923) (lf 1925227)) (node (node (lf 118209782161559) (lf 13087522846) (lf 118209782161559) (lf 118209782161559)) (lf 133602945179827) (lf 7852433491) (lf 136905641320661)) (node (node (lf 8043618172539877081226) (lf 12214640694) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 136902151184567) (lf 9150593986187843240136) (lf 3350935))) (node (node (node (lf 110511187370119) (lf 3490139) (lf 110511187370119) (lf 110511187370119)) (node (lf 8265006124671624773776) (lf 136354475212896) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 1597507) (lf 123709958095008)) (node (node (lf 5570207763) (lf 128652524994576) (lf 5570207763) (lf 5570207763)) (lf 7315234859) (lf 7315628109) (lf 15906726093)) (node (node (lf 84628054252200188107210760) (lf 12482723875) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 7852204085) (lf 16443416725) (lf 16712130775)) (node (node (lf 8117414157133615939732) (lf 128655343566906) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 33539064487963) (lf 121510733373595) (lf 3391773))) (node (node (node (lf 9597722763) (lf 3309929) (lf 9597722763) (lf 9597722763)) (node (lf 1876137) (lf 138554169589866) (lf 1876137) (lf 1876137)) (lf 1876169) (lf 1941733)) (node (node (lf 14161436819) (lf 15369175064) (lf 14161436819) (lf 14161436819)) (lf 26941189349391) (lf 5302181903) (lf 15906709681)) (node (node (lf 17044376608779) (lf 15436374118) (lf 17044376608779) (lf 17044376608779)) (lf 1396146674501828646) (lf 8191327264458147414166) (lf 136905775456441)) (node (node (lf 122606218076303) (lf 138551351017536) (lf 122606218076303) (lf 122606218076303)) (lf 33539064438813) (lf 68725987057749) (lf 3326251)))) (node (node (node (node (lf 1597579) (lf 3375425) (lf 1597579) (lf 1597579)) (node (lf 35736342732817) (lf 15033172046) (lf 35736342732817) (lf 35736342732817)) (lf 139101174472885) (lf 123709890863261)) (node (node (lf 25840603766799) (lf 3539321) (lf 25840603766799) (lf 25840603766799)) (lf 3288670217) (lf 860233) (lf 1908841)) (node (node (lf 47830836371475) (lf 15369207836) (lf 47830836371475) (lf 47830836371475)) (lf 12953460905) (lf 133605361361107) (lf 1108019665060905138)) (node (node (lf 102815008776339) (lf 15704342574) (lf 102815008776339) (lf 102815008776339)) (lf 66524816023607) (lf 136904298930391) (lf 139104597410012))) (node (node (node (lf 10134610055) (lf 3342667) (lf 10134610055) (lf 10134610055)) (node (lf 123708011454623) (lf 14630559834) (lf 123708011454623) (lf 123708011454623)) (lf 1441187618913452080) (lf 1008928926708973726)) (node (node (lf 3288473609) (lf 100065222246416) (lf 3288473609) (lf 3288473609)) (lf 58827831894059) (lf 129207314784459) (lf 13355929156955920744490)) (node (node (lf 118208171532423) (lf 123155906297886) (lf 118208171532423) (lf 118208171532423)) (lf 133603213631667) (lf 5973385237) (lf 134706483601589)) (node (node (lf 51131384569883) (lf 133053121708086) (lf 51131384569883) (lf 51131384569883)) (lf 106115288703129) (lf 9150593986187843141784) (lf 3383707))) (node (node (node (lf 756688309946753158) (lf 3375457) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 811043) (lf 16241279077) (lf 811043) (lf 811043)) (lf 811075) (lf 63229100089443)) (node (node (lf 3422773267) (lf 85772107743256) (lf 3422773267) (lf 3422773267)) (lf 7315234829) (lf 13758980237) (lf 16980484301)) (node (node (lf 101715631349909) (lf 1335363) (lf 101715631349909) (lf 101715631349909)) (lf 12685058227) (lf 1540279456911474710) (lf 16577880247)) (node (node (lf 1302559) (lf 12885450816) (lf 1302559) (lf 1302559)) (lf 1414163272302936090) (lf 999920078253867210) (lf 3408159))) (node (node (node (lf 10403045515) (lf 3309933) (lf 10403045515) (lf 10403045515)) (lf 1026919682631073954) (lf 1026937276964864194) (lf 7047274567)) (node (node (lf 10182981059645284720658) (lf 136349643374616) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 3288719375) (lf 6510190609) (lf 1900720)) (node (node (lf 50031738724379) (lf 16643981347) (lf 50031738724379) (lf 50031738724379)) (lf 101717107957927) (lf 9076798001593970114710) (lf 1121531563521933528)) (node (node (lf 999887088878010510) (lf 14362894422) (lf 999887088878010510) (lf 999887088878010510)) (lf 68723839311925) (lf 68725987057693) (lf 3522863)))) (node (node (node (node (lf 1006706695) (lf 3522881) (lf 1006706695) (lf 1006706695)) (node (lf 53328528744465) (lf 15704342606) (lf 53328528744465) (lf 53328528744465)) (lf 139100905971869) (lf 9298167940976811344076)) (node (node (lf 43432789794827) (lf 3391869) (lf 43432789794827) (lf 43432789794827)) (lf 12416524455) (lf 14564270279) (lf 15638257833)) (node (node (lf 87421443301523) (lf 136349911810076) (lf 87421443301523) (lf 87421443301523)) (lf 1466419) (lf 133605092909203) (lf 68727597867123)) (node (node (lf 120409073901723) (lf 102266795671606) (lf 120409073901723) (lf 120409073901723)) (lf 66524816023593) (lf 136903762043033) (lf 2023647))) (node (node (node (lf 13355901063) (lf 3359063) (lf 13355901063) (lf 13355901063)) (node (lf 106113677893777) (lf 133055537627226) (lf 106113677893777) (lf 106113677893777)) (lf 106115557171377) (lf 6510288929)) (node (node (lf 720655664502898824) (lf 13087408144) (lf 720655664502898824) (lf 720655664502898824)) (lf 129204227498123) (lf 981896882577490058) (lf 129758144512202)) (node (node (lf 7896026205551489900690) (lf 128653464518686) (lf 7896026205551489900690) (lf 7896026205551489900690)) (lf 8929043885775664726162) (lf 14832804051) (lf 139104664330421)) (node (node (lf 103914654638235) (lf 13087752250) (lf 103914654638235) (lf 103914654638235)) (lf 136902151184553) (lf 1558296054712647706) (lf 3277077))) (node (node (node (lf 1138699) (lf 3514795) (lf 1138699) (lf 1138699)) (node (lf 1859747) (lf 16912449637) (lf 1859747) (lf 1859747)) (lf 1859779) (lf 8929260084949279064226)) (node (node (lf 10403094675) (lf 100065759117336) (lf 10403094675) (lf 10403094675)) (lf 15906218155) (lf 1062970472097464460) (lf 9298226494919463764140)) (node (node (lf 6789122479188201341064) (lf 14362001443) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 12416622741) (lf 119311441748167) (lf 9150697582724241866934)) (node (node (lf 1288047087694594062) (lf 119859653066816) (lf 1288047087694594062) (lf 1288047087694594062)) (lf 102816351084699) (lf 999919527894007962) (lf 3178789))) (node (node (node (lf 13624369291) (lf 3391859) (lf 13624369291) (lf 13624369291)) (lf 56628540203047) (lf 56630687948871) (lf 6912794663)) (node (node (lf 99516339658901) (lf 10940022812) (lf 99516339658901) (lf 99516339658901)) (lf 11142049619144025096206) (lf 63227757764691) (lf 1666395641519816786)) (node (node (lf 50029859659787) (lf 12214255662) (lf 50029859659787) (lf 50029859659787)) (lf 135801968418967) (lf 53332287348809) (lf 1121530463204868280)) (node (node (lf 18144022470673) (lf 1597541) (lf 18144022470673) (lf 18144022470673)) (lf 68723570810909) (lf 123709890978005) (lf 3309875))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 3522871) (lf 9518817198302440800262) (lf 9518817198302440800262)) (node (lf 53328528793625) (lf 16241942642) (lf 53328528793625) (lf 53328528793625)) (lf 139101174472891) (lf 121510733455517)) (node (node (lf 95118293082253) (lf 3342709) (lf 95118293082253) (lf 95118293082253)) (lf 127005875298439) (lf 127008023044231) (lf 128108608413863)) (node (node (lf 47830433718291) (lf 10469531676) (lf 47830433718291) (lf 47830433718291)) (lf 35737416605713) (lf 63228026183699) (lf 135806129692851)) (node (node (lf 102815008792731) (lf 639022) (lf 102815008792731) (lf 102815008792731)) (lf 1107986675685179542) (lf 66526963769429) (lf 1711436585663037500))) (node (node (node (lf 4764852231) (lf 3260741) (lf 4764852231) (lf 4764852231)) (node (lf 106113677910173) (lf 123159664394326) (lf 106113677910173) (lf 106113677910173)) (lf 9298023808194401632412) (lf 9298167940976408625308)) (node (node (lf 87420906365063) (lf 3383707) (lf 87420906365063) (lf 87420906365063)) (lf 15637815465) (lf 15638012041) (lf 15638012073)) (node (node (lf 118208171548823) (lf 102265185058846) (lf 118208171548823) (lf 118208171548823)) (lf 92487031319405306755432466) (lf 1744981) (lf 112434528969722038816768052)) (node (node (lf 8043618172539944263826) (lf 117659958689846) (lf 8043618172539944263826) (lf 8043618172539944263826)) (lf 136901614297269) (lf 123709622395033) (lf 3260675))) (node (node (node (lf 40133852274697) (lf 3359067) (lf 40133852274697) (lf 40133852274697)) (node (lf 123708011454617) (lf 126458870415456) (lf 123708011454617) (lf 123708011454617)) (lf 106115490054304) (lf 123709890961569)) (node (node (lf 1543675923) (lf 9664503824) (lf 1543675923) (lf 1543675923)) (lf 1417261) (lf 761933) (lf 1941613)) (node (node (lf 48932092911641) (lf 1335342) (lf 48932092911641) (lf 48932092911641)) (lf 3557187605) (lf 14564368533) (lf 9298276040562678857908)) (node (node (lf 121508719730837) (lf 12483076154) (lf 121508719730837) (lf 121508719730837)) (lf 9150418326558640242840) (lf 122610379350171) (lf 3522841))) (node (node (node (lf 5033287691) (lf 3178857) (lf 5033287691) (lf 5033287691)) (node (lf 1482915) (lf 138553901154406) (lf 1482915) (lf 1482915)) (lf 1745091) (lf 958565)) (node (node (lf 14161207443) (lf 117657945423896) (lf 14161207443) (lf 14161207443)) (lf 15906218125) (lf 5302214727) (lf 843823)) (node (node (lf 7969822190145161560200) (lf 15033720928) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 9002857885867424759956) (lf 122609976631447) (lf 1693419988130136120)) (node (node (lf 122606352326807) (lf 128655746220096) (lf 122606352326807) (lf 122606352326807)) (lf 1548349) (lf 53332555816989) (lf 3309863)))) (node (node (node (node (lf 1597575) (lf 3506491) (lf 1597575) (lf 1597575)) (node (lf 18143888220177) (lf 16913031292) (lf 18143888220177) (lf 18143888220177)) (lf 139100906021037) (lf 139103322218709)) (node (node (lf 1171471) (lf 3424633) (lf 1171471) (lf 1171471)) (lf 1384489) (lf 598087) (lf 1044962122311188646)) (node (node (lf 47830433718279) (lf 119857237147676) (lf 47830433718279) (lf 47830433718279)) (lf 12953460909) (lf 120410953392339) (lf 135805995344051)) (node (node (lf 102814874558603) (lf 827438) (lf 102814874558603) (lf 102814874558603)) (lf 66524279136309) (lf 136903762043093) (lf 139104664527037))) (node (node (node (lf 9597689991) (lf 3211591) (lf 9597689991) (lf 9597689991)) (node (lf 123705863954585) (lf 136353804124246) (lf 123705863954585) (lf 123705863954585)) (lf 35738222010417) (lf 14967070935)) (node (node (lf 86871016292486) (lf 9663963152) (lf 86871016292486) (lf 86871016292486)) (lf 8560118009301034123400) (lf 58829979639883) (lf 7315742819)) (node (node (lf 100615985488019) (lf 10603839518) (lf 100615985488019) (lf 100615985488019)) (lf 102816485367955) (lf 5704933397) (lf 136905641320629)) (node (node (lf 1286173) (lf 15369420854) (lf 1286173) (lf 1286173)) (lf 101717107875993) (lf 8265118743802991411352) (lf 3449251))) (node (node (node (lf 92919001391241) (lf 3539291) (lf 92919001391241) (lf 92919001391241)) (node (lf 319523) (lf 138553498501216) (lf 319523) (lf 319523)) (lf 581699) (lf 123709958062240)) (node (node (lf 1812127763) (lf 133050571571216) (lf 1812127763) (lf 1812127763)) (lf 4094042157) (lf 7315496973) (lf 15906726061)) (node (node (lf 88520954929289) (lf 12483584058) (lf 88520954929289) (lf 88520954929289)) (lf 4094074901) (lf 1761367) (lf 16712130743)) (node (node (lf 8117414157133615939724) (lf 133053390143546) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 32439015923739) (lf 122610245066955) (lf 3490077))) (node (node (node (lf 10403029131) (lf 3342697) (lf 10403029131) (lf 10403029131)) (node (lf 1482925) (lf 136355683172466) (lf 1482925) (lf 1482925)) (lf 1745101) (lf 2007269)) (node (node (lf 1220629) (lf 126454038577176) (lf 1220629) (lf 1220629)) (lf 3288719403) (lf 6510207053) (lf 1933544)) (node (node (lf 32437673631771) (lf 15704809578) (lf 32437673631771) (lf 32437673631771)) (lf 1396146674501828630) (lf 9076798002144061571222) (lf 136905641238745)) (node (node (lf 720663361889681550) (lf 639043) (lf 720663361889681550) (lf 720663361889681550)) (lf 68723570860077) (lf 53332555767837) (lf 3359023)))) (node (node (node (node (lf 1335443) (lf 3408193) (lf 1335443) (lf 1335443)) (node (lf 53328528777233) (lf 827470) (lf 53328528777233) (lf 53328528777233)) (lf 106115557073053) (lf 139103322218653)) (node (node (lf 43432789811215) (lf 3187075) (lf 43432789811215) (lf 43432789811215)) (lf 7046832169) (lf 598025) (lf 13282128667113555558440)) (node (node (lf 30238650327047) (lf 126454307012636) (lf 30238650327047) (lf 30238650327047)) (lf 11879653521) (lf 120410819158163) (lf 1099011914909499570)) (node (node (lf 120407194820755) (lf 16241279022) (lf 120407194820755) (lf 120407194820755)) (lf 66524279136297) (lf 123709622509721) (lf 139104597409980))) (node (node (node (lf 11208351879) (lf 3162451) (lf 11208351879) (lf 11208351879)) (node (lf 88521223381137) (lf 15369715802) (lf 88521223381137) (lf 88521223381137)) (lf 1441187618913452064) (lf 1843297)) (node (node (lf 97316511015053) (lf 102264245534736) (lf 97316511015053) (lf 97316511015053)) (lf 90068884478223274941366282) (lf 120410282221707) (lf 130307900334283)) (node (node (lf 118209782210711) (lf 10604027934) (lf 118209782210711) (lf 118209782210711)) (lf 133602945163411) (lf 6241820693) (lf 139104933028053)) (node (node (lf 85837127663781805736280084) (lf 136351656640566) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 136902151184565) (lf 9150593986187708924056) (lf 3260681))) (node (node (node (lf 900812294115631238) (lf 3408225) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 1368227) (lf 16242221170) (lf 1368227) (lf 1368227)) (lf 1630403) (lf 106993846205060452603936802)) (node (node (lf 5570256915) (lf 86871619387416) (lf 5570256915) (lf 5570256915)) (lf 11879686315) (lf 15906611405) (lf 16980484269)) (node (node (lf 119307817394325) (lf 1597603) (lf 119307817394325) (lf 119307817394325)) (lf 12148170901) (lf 1540279456911376406) (lf 16577781975)) (node (node (lf 17044242358287) (lf 13087801408) (lf 17044242358287) (lf 17044242358287)) (lf 1414162721943142426) (lf 999920078253867162) (lf 3440927))) (node (node (node (lf 11476787339) (lf 3285391) (lf 11476787339) (lf 11476787339)) (lf 1368103) (lf 1630279) (lf 7047274535)) (node (node (lf 10182981059645553156114) (lf 138548666662936) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 3154468903) (lf 6510157841) (lf 15839592624)) (node (node (lf 32437673615379) (lf 16644333688) (lf 32437673615379) (lf 32437673615379)) (lf 101717107957911) (lf 1777753) (lf 1121531563521933496)) (node (node (lf 999886538786652302) (lf 14630469699) (lf 999886538786652302) (lf 999886538786652302)) (lf 35738221912093) (lf 68725718491165) (lf 3211569)))) (node (node (node (node (lf 2617319431) (lf 3547567) (lf 2617319431) (lf 2617319431)) (node (lf 53330676293657) (lf 16241279054) (lf 53330676293657) (lf 53330676293657)) (lf 139100905906333) (lf 8265136760400524181660)) (node (node (lf 25840603750407) (lf 3416479) (lf 25840603750407) (lf 25840603750407)) (lf 11342766217) (lf 15638012103) (lf 136904835915977)) (node (node (lf 100615582834835) (lf 138548935098396) (lf 100615582834835) (lf 100615582834835)) (lf 63225878470707) (lf 133605361344659) (lf 66528306159701)) (node (node (lf 120409073868947) (lf 105565330604086) (lf 120409073868947) (lf 120409073868947)) (lf 66524816023577) (lf 136904298930389) (lf 2015454))) (node (node (node (lf 13356032135) (lf 3408215) (lf 13356032135) (lf 13356032135)) (node (lf 123705863938193) (lf 136354072559706) (lf 123705863938193) (lf 123705863938193)) (lf 106115557105825) (lf 1585320401323098144)) (node (node (lf 792713258540826760) (lf 9664315408) (lf 792713258540826760) (lf 792713258540826760)) (lf 129205167022219) (lf 1053954476615417994) (lf 129758144512170)) (node (node (lf 7896026202252887867526) (lf 133051511095326) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 8929061900174174208146) (lf 16443416787) (lf 9298276040563618513108)) (node (node (lf 121506840682651) (lf 12482887738) (lf 121506840682651) (lf 121506840682651)) (lf 136902151184537) (lf 1558296054712582170) (lf 3326229))) (node (node (node (lf 1006739467) (lf 3539297) (lf 1006739467) (lf 1006739467)) (node (lf 368675) (lf 16913309820) (lf 368675) (lf 368675)) (lf 630857) (lf 8929278099347788546210)) (node (node (lf 12013707411) (lf 102264782405656) (lf 12013707411) (lf 12013707411)) (lf 12685025453) (lf 647243) (lf 876647)) (node (node (lf 7969714099905612644488) (lf 14362632278) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 16443187381) (lf 119311441748119) (lf 2039929)) (node (node (lf 1288047087694561294) (lf 123158187999296) (lf 1288047087694561294) (lf 1288047087694561294)) (lf 103366643826858) (lf 1810525) (lf 3195173))) (node (node (node (lf 13624500363) (lf 3424627) (lf 13624500363) (lf 13624500363)) (lf 88859811084653856798556166) (lf 47834057990151) (lf 135805324288227)) (node (node (lf 117108525703317) (lf 10469359644) (lf 117108525703317) (lf 117108525703317)) (lf 1450033) (lf 63228026200147) (lf 1666395641519816754)) (node (node (lf 50031738740763) (lf 12482723886) (lf 50031738740763) (lf 50031738740763)) (lf 828762948696850582) (lf 66526963769431) (lf 2072701)) (node (node (lf 35736342749213) (lf 1876163) (lf 35736342749213) (lf 35736342749213)) (lf 68723570745373) (lf 123709890977997) (lf 3359031))))) (node (node (node (node (node (lf 1138823) (lf 3359035) (lf 1138823) (lf 1138823)) (node (lf 35736342749201) (lf 16643981379) (lf 35736342749201) (lf 35736342749201)) (lf 103916399665309) (lf 139103053766861)) (node (node (lf 112710479126669) (lf 3252619) (lf 112710479126669) (lf 112710479126669)) (lf 819747502366670982) (lf 963880284776317062) (lf 135805190037671)) (node (node (lf 17044108140551) (lf 13087506460) (lf 17044108140551) (lf 17044108140551)) (lf 35737416572945) (lf 102157552558725185994768402) (lf 134706483716307)) (node (node (lf 120407194837147) (lf 14362001454) (lf 120407194837147) (lf 120407194837147)) (lf 1107986125593821334) (lf 66526963769417) (lf 1711436585662906428))) (node (node (node (lf 2617434119) (lf 3293509) (lf 2617434119) (lf 2617434119)) (node (lf 123705863954589) (lf 14362124374) (lf 123705863954589) (lf 123705863954589)) (lf 9298010295745849426076) (lf 15101321435)) (node (node (lf 79174434898054) (lf 83572547584016) (lf 79174434898054) (lf 79174434898054)) (lf 12416524425) (lf 1044953874296258696) (lf 136904835670185)) (node (node (lf 100615582834823) (lf 105563719991326) (lf 100615582834823) (lf 100615582834823)) (lf 102816619602099) (lf 5973385299) (lf 112434676543674628493180980)) (node (node (lf 8043618172539944263818) (lf 119858981978166) (lf 8043618172539944263818) (lf 8043618172539944263818)) (lf 106115288719529) (lf 136904298930329) (lf 3293443))) (node (node (node (lf 9740205152083120300038) (lf 3391835) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 123708011454609) (lf 128657893703776) (lf 123708011454609) (lf 123708011454609)) (lf 106115489988768) (lf 123709958095064)) (node (node (lf 1812111379) (lf 15369109520) (lf 1812111379) (lf 1812111379)) (lf 3288703019) (lf 893005) (lf 13429720636300764741676)) (node (node (lf 84628054144109948558278664) (lf 12214255651) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 7852171315) (lf 16443482325) (lf 16712130803)) (node (node (lf 6936696433977169445004) (lf 15369453626) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 9150449853405299277976) (lf 121510733439179) (lf 3244315))) (node (node (node (lf 2885902347) (lf 3211625) (lf 2885902347) (lf 2885902347)) (node (lf 1417385) (lf 133056611369066) (lf 1417385) (lf 1417385)) (lf 1679561) (lf 1876195)) (node (node (lf 12013756563) (lf 119856968712216) (lf 12013756563) (lf 12013756563)) (lf 8707709976289488486540) (lf 43435743043599) (lf 647215)) (node (node (lf 1269787) (lf 1335397) (lf 1269787) (lf 1269787)) (lf 1499191) (lf 122609976533143) (lf 1693419987324829752)) (node (node (lf 122606352326799) (lf 133053792796736) (lf 122606352326799) (lf 122606352326799)) (lf 35738222026781) (lf 68725718605909) (lf 3244331)))) (node (node (node (node (lf 1204363) (lf 3522875) (lf 1204363) (lf 1204363)) (node (lf 35736342732825) (lf 14362001486) (lf 35736342732825) (lf 35736342732825)) (lf 139100906021021) (lf 123709890928797)) (node (node (lf 17043571204107) (lf 3449251) (lf 17043571204107) (lf 17043571204107)) (lf 3825541159) (lf 7047028807) (lf 1108013067185733798)) (node (node (lf 47832447000599) (lf 123155772080156) (lf 47832447000599) (lf 47832447000599)) (lf 11879686289) (lf 133605092925651) (lf 1108019665061036242)) (node (node (lf 120407060603019) (lf 1876014) (lf 120407060603019) (lf 120407060603019)) (lf 35737953558569) (lf 119311441764505) (lf 139104664395965))) (node (node (node (lf 11208302727) (lf 3342663) (lf 11208302727) (lf 11208302727)) (node (lf 106113677910161) (lf 138552827412566) (lf 106113677910161) (lf 106113677910161)) (lf 35738221944865) (lf 14967070879)) (node (node (lf 1187857) (lf 10939924496) (lf 1187857) (lf 1187857)) (lf 1400875) (lf 50033081278475) (lf 7315742795)) (node (node (lf 118208171532435) (lf 117658348077086) (lf 118208171532435) (lf 118208171532435)) (lf 133603213615283) (lf 6241853525) (lf 139104664576213)) (node (node (lf 33537319477275) (lf 126456051843126) (lf 33537319477275) (lf 33537319477275)) (lf 136901614297257) (lf 9150593986187843240088) (lf 3514795))) (node (node (node (lf 110511187435657) (lf 3244381) (lf 110511187435657) (lf 110511187435657)) (node (lf 352291) (lf 15436914790) (lf 352291) (lf 352291)) (lf 614467) (lf 123709823844512)) (node (node (lf 3422740499) (lf 136349106503696) (lf 3422740499) (lf 3422740499)) (lf 7315267629) (lf 14832738507) (lf 139104127639757)) (node (node (lf 101715631349911) (lf 12885426211) (lf 101715631349911) (lf 101715631349911)) (lf 7852171285) (lf 48934106587159) (lf 16577880295)) (node (node (lf 8117414155484147122316) (lf 136351925076026) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 1414163272303001642) (lf 122610245066907) (lf 3522845))) (node (node (node (lf 11476770955) (lf 3359083) (lf 11476770955) (lf 11476770955)) (node (lf 1876141) (lf 138554706460786) (lf 1876141) (lf 1876141)) (lf 1876173) (lf 1892455)) (node (node (lf 15944596496403) (lf 128653061865496) (lf 15944596496403) (lf 15944596496403)) (lf 26941189316623) (lf 6510207049) (lf 15839592624)) (node (node (lf 50029859676187) (lf 16241279011) (lf 50029859676187) (lf 50029859676187)) (lf 1396146674501730326) (lf 9076770979996205891734) (lf 136905641238713)) (node (node (lf 999887088878043286) (lf 1597518) (lf 999887088878043286) (lf 999887088878043286)) (lf 68723570860061) (lf 68725987057741) (lf 3408175)))) (node (node (node (node (lf 1597587) (lf 3440961) (lf 1597587) (lf 1597587)) (node (lf 53330676293661) (lf 1876046) (lf 53330676293661) (lf 53330676293661)) (lf 139101174472877) (lf 139103053717661)) (node (node (lf 43433863553039) (lf 3219847) (lf 43433863553039) (lf 43433863553039)) (lf 7046897705) (lf 7047159881) (lf 16712016103)) (node (node (lf 47830836371463) (lf 128653330300956) (lf 47830836371463) (lf 47830836371463)) (lf 12953460881) (lf 133605361377491) (lf 1108019114164240562)) (node (node (lf 102815008776331) (lf 16643981358) (lf 102815008776331) (lf 102815008776331)) (lf 66524279136281) (lf 136903762043081) (lf 139104597278908))) (node (node (node (lf 13355835527) (lf 3277139) (lf 13355835527) (lf 13355835527)) (node (lf 106113677893785) (lf 126458467762266) (lf 106113677893785) (lf 106113677893785)) (lf 1441187618913386528) (lf 6510321753)) (node (node (lf 97317584773257) (lf 105562780467216) (lf 97317584773257) (lf 97317584773257)) (lf 102815948431499) (lf 129206375243915) (lf 130307900334251)) (node (node (lf 118209782145159) (lf 15369224222) (lf 118209782145159) (lf 118209782145159)) (lf 133603213598867) (lf 7852433429) (lf 139104933028021)) (node (node (lf 85837127663781805736280076) (lf 138550679928886) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 136901614280857) (lf 1794139) (lf 3244301))) (node (node (node (lf 900812294652502150) (lf 3440993) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 1400995) (lf 16643981413) (lf 1400995) (lf 1400995)) (lf 1663171) (lf 133606435250403)) (node (node (lf 5570453523) (lf 10939990040) (lf 5570453523) (lf 5570453523)) (lf 12684992683) (lf 14832738445) (lf 15906480301)) (node (node (lf 119307817394313) (lf 639011) (lf 119307817394313) (lf 119307817394313)) (lf 16443154611) (lf 1540278906820018198) (lf 16577781943)) (node (node (lf 10551681742394114621454) (lf 12885540928) (lf 10551681742394114621454) (lf 10551681742394114621454)) (lf 103916399648939) (lf 999920078253801626) (lf 3490079))) (node (node (node (lf 13624270987) (lf 3309935) (lf 13624270987) (lf 13624270987)) (lf 30239724216359) (lf 47834058006599) (lf 57731273252903)) (node (node (lf 86321931657363) (lf 86871887822876) (lf 86321931657363) (lf 86321931657363)) (lf 3154468879) (lf 1728595) (lf 1990771)) (node (node (lf 50029859659795) (lf 16912449571) (lf 50029859659795) (lf 50029859659795)) (lf 101717107859607) (lf 53332287348821) (lf 1121531563521802424)) (node (node (lf 1318945) (lf 14631329882) (lf 1318945) (lf 1318945)) (lf 68723839311917) (lf 105180088500219139439820828) (lf 3162419)))) (node (node (node (node (lf 4764803079) (lf 3178821) (lf 4764803079) (lf 4764803079)) (node (lf 53330676293649) (lf 16643981390) (lf 53330676293649) (lf 53330676293649)) (lf 7084401006900703232156) (lf 9298167940976811344028)) (node (node (lf 43432789794823) (lf 3441021) (lf 43432789794823) (lf 43432789794823)) (lf 15637749927) (lf 13490512009) (lf 136904835915945)) (node (node (lf 118207768879251) (lf 10940039198) (lf 118207768879251) (lf 118207768879251)) (lf 63225610002451) (lf 8043744303020015894674) (lf 66528306159669)) (node (node (lf 120409073868939) (lf 12214362166) (lf 120409073868939) (lf 120409073868939)) (lf 66524279021593) (lf 123709622493337) (lf 3162371))) (node (node (node (lf 7305658333200028598407) (lf 3424599) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 123708011454621) (lf 138553095848026) (lf 123708011454621) (lf 123708011454621)) (lf 106115288670369) (lf 123710025212121)) (node (node (lf 792721505079378056) (lf 117657408552976) (lf 792721505079378056) (lf 792721505079378056)) (lf 837764100167843978) (lf 1679437) (lf 129758144315562)) (node (node (lf 7896026205551489900678) (lf 136350046027806) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 1482805) (lf 14295916693) (lf 9298276040563618513076)) (node (node (lf 121506572230805) (lf 117660227125306) (lf 121506572230805) (lf 121506572230805)) (lf 136901614182553) (lf 1558295504352788506) (lf 3375385))) (node (node (node (lf 2885787659) (lf 3162467) (lf 2885787659) (lf 2885787659)) (node (lf 10773348927599370633250) (lf 128658296356966) (lf 10773348927599370633250) (lf 10773348927599370633250)) (lf 11953940565911115726914) (lf 827491)) (node (node (lf 14161191059) (lf 105563317338136) (lf 14161191059) (lf 14161191059)) (lf 11879686285) (lf 647239) (lf 876623)) (node (node (lf 7969822190145161576596) (lf 14630469667) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 12685058197) (lf 122610110881991) (lf 66528305946681)) (node (node (lf 1288046537603203086) (lf 12885729344) (lf 1288046537603203086) (lf 1288046537603203086)) (lf 103366643826842) (lf 53332555817045) (lf 3227941))) (node (node (node (lf 7453250302387237781643) (lf 3506547) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 100616656707719) (lf 98531217785703672605851654) (lf 128108608643239)) (node (node (lf 954862087519248530) (lf 100066027552796) (lf 954862087519248530) (lf 954862087519248530)) (lf 35737416622125) (lf 63228026216531) (lf 1666395641519685682)) (node (node (lf 85232590957988797898440714) (lf 12885426222) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (lf 1107986675685277862) (lf 53332287348761) (lf 68727329366077)) (node (node (lf 53328528793629) (lf 15436636262) (lf 53328528793629) (lf 53328528793629)) (lf 106115557187765) (lf 139103322218715) (lf 3408183))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x204c3e8c8a50fa1 0x23b253ac1d914e7 0x5f40ec4a778b12 0x206e3d8881a94f3) (w 0x29dc5224a7b8872 0x1ebc40c4a7794c6 0xf7a53ec7d70872 0x223c4464a7f82ce)) (q (w 0x1d8c541c8171503 0x5f44e14a858872 0x2a2632b8688950f 0x1fb2545c59908e5) (w 0x1f4444447ed914a 0x2a3e4478856951b 0x1f444294a91911a 0x2a5645288889527))) (q (q (w 0x201a54bc8a510a5 0xf4c4298807914a 0x209c42887e09533 0x10e254dc45f04be) (w 0x1ff254ec7651506 0x116c35d4a95952a 0xe241c04a9f88ae 0x2a8e54887649543)) (q (w 0x29e23ecc7b10fb1 0xf9c4864aa58232 0x4a42b84aa7886a 0x2aae0be81da9553) (w 0x81c4614aad8416 0xcdc00c4aaf8416 0x22543fb433784b2 0x97c19187db0fef)))) (q (q (q (w 0x2ac609a81f48647 0x10ca559c39306d5 0xd743a24ab587d2 0x29fe1f28a7e956f) (w 0x2ae6102810903b9 0x1e5255dc3510671 0x204a55ec2d705b6 0x2b061e78abf900e)) (q (w 0x2b0e10583e9086a 0x2b16315823303e5 0x27aa563c7d503b9 0x2b264ed89dd0bfe) (w 0x192a565c6c90dd9 0x221c4114acd8c4e 0x17de2fb845f109e 0x1c4a567c59b0ef1))) (q (q (w 0x1b2435d4ad18e52 0x10dc53981dc95a7 0x2b5e1d9827295ab 0x215256cc5a50c99) (w 0x193256dc89b113a 0x1a843b94add8b4e 0x2b8620783de95bf 0x62571c7550f39)) (q (w 0x2262572c9f312ba 0x216c42c4ae78f66 0x1122574c81910b3 0x1eb44004aeb8626) (w 0x2052577c36f15db 0x10dc578c89b113a 0x62c0c7801895e7 0x2bde452884495eb))))) (q (q (q (q (w 0x1ebc4064af990a6 0x202644e880895f7 0x2bec4254afd8fa6 0x253457a89c095f7) (w 0x258400c4af59376 0x6240c6896193ee 0x226257acaf50322 0x283400c4aff95ee)) (q (w 0x254400c4b0192f2 0x27e400c495193aa 0x253400c496592ca 0x1834239494d9376) (w 0xb842234b038c22 0x2b5a582c4170f32 0x163c5454ad78772 0x145c3a885689517))) (q (q (w 0x2c262ff8acc960f 0x6960d3800f0349 0x68600980170341 0x69e22b84590ba5) (w 0x1d92585c8a50ff9 0x2c2c4094b0d9506 0x2c463ac8380961f 0x1e4a589c7af1005)) (q (w 0x20fa58ac66b0cda 0x2c663ea8b17911e 0x229441d4b1b8aaa 0x1f5258fc889163b) (w 0x3840a04b2195da 0x26844a480189647 0x1fce3d887f2964b 0x27644d283931459)))) (q (q (q (w 0x2ca63038472964f 0x26a44d2857d1369 0x2cb658e88529657 0x1f5a597c89d1135) (w 0x166c3bb47af8f5e 0x2cc614f82728faf 0x26a44ee83931495 0x29744bc8ad69667)) (q (w 0x2b5a59ac401080a 0x266c4d689490802 0x75e58d81d69293 0x2576514895d04e5) (w 0xf7259bc81f08bd 0x1e5259cc25704b2 0x2b5c59dc66b0cda 0x25e41394b399672))) (q (q (w 0xee459c897994ba 0x1b9434a4b3d8766 0x97c3d587e2967f 0x1f8e3a9879c8f57) (w 0x64c5a0c11b03dd 0x2d1639487769687 0xf725a3c6290f39 0x2d26200844305aa)) (q (w 0x1de4336872d1661 0x1c42598c2550eee 0x10141ef4b4b8cda 0xf7c03c83dc969b) (w 0x2d465748436969f 0x66c0cb819312c1 0x115422c857296a7 0x2d5e40487fe96ab)))))) (q (q (q (q (q (w 0x1af25acc7290e21 0x22744234b5b8cae 0x16ec5afc83d16bb 0x2d8e27f85ba96c3) (w 0x2d963a387290ee5 0x2b1a5b3c6d30de1 0x111a400c801111e 0x2dae20b8b69861a)) (q (w 0xd7c2a481c501fd 0x2db658d81dc838b 0x7125b7c921130e 0x1b8c49641c581b2) (w 0x1b7c49d4b719272 0xf9c48e4b73925a 0xf9c4e64b7587d2 0xfe44cc4b779232))) (q (q (w 0x1b9c4eb4b7991fa 0x1a425bec97f16f7 0x7725bfc45508b6 0x260c00c4b8194fa) (w 0x6fc07f4b83928a 0x28aa0dfc0db0a92 0x62515ca0f0dc6 0x24ea4acc9ef12b2)) (q (w 0x3fa5c2c93d0ca6 0x5bc5184b8786aa 0x19b43874b89921e 0x14442b64b8b8cce) (w 0x95414545118b1e 0x2e3614f86f28517 0x2e3e1ff832707b9 0x2e46334866d0ee9)))) (q (q (q (w 0x2e4e08e83310701 0x265a5cac4a10de5 0x291a5cbc9870afa 0x28c25ccc98b0dc2) (w 0x2e6e4878a4d0bd2 0x2e7616b82e30d7d 0x21ba5cfc71b0ec9 0x1a4c379486f914a)) (q (w 0xf125d1c7671743 0x10e25d2c26704da 0x223c43e4ba78606 0x21e25d4c80b10fb) (w 0x2eb64098bab914a 0x1bca5d7c6c50de1 0x9b41e14bb18552 0xa8418c4bb384ce))) (q (q (w 0x1e1c5788434976b 0x2ee644e87fe976f 0x2b9c43c4bbb90f6 0x2ef60c081ee95cf) (w 0x22343c387ad113d 0x223633586da8f5b 0x2efe1a8835907bd 0x1f6c5e0c8950f3d)) (q (w 0x1d8a5e1c25f000a 0x1c743b24bc58d26 0x2f1e2c487648e3b 0xf7a5e4c71b127d) (w 0x227443d4bcb87ca 0x2f365d5888890f7 0x1bf25e7c2fd0de1 0xc6c43cc7b310f2))))) (q (q (q (q (w 0x2f4e36286ec97a3 0x2f56534839313c9 0x1bca5e4cbc91281 0x1e7c0024bd78d46) (w 0x1ff41b6479f8f42 0x1c643c247a18f66 0x2f6638d86fe8f67 0x2f6e1b78a950ecd)) (q (w 0x2f761c8839311e5 0xa225efcabf07a5 0x109c221428984aa 0x273c159899697c3) (w 0x25ec1c9897e97c7 0x1ec63d8880e97cb 0x2f1a407c71b0f0d 0x199c32d4bc7872e))) (q (q (w 0x201c44c4be784b6 0x2fae2f9878297d3 0x2fb603c807b0d85 0x2ccc1cb822b11d1) (w 0x10e25f7ca4b06ce 0x1b2435e4bf18726 0x1e5438c86fc97e7 0x1c641f2879697eb)) (q (w 0x2fe6364879297ef 0x28225fdc393124d 0x196a5fec9d50726 0x196a5ffc7490e8e) (w 0x2ca2600c7530eae 0x150c3a04b298c06 0x10d4587836c9807 0x2a2c08f856a980b)))) (q (q (q (w 0x1c643cb4c07802e 0x2d5c1e74c098bba 0x1e641b0879296af 0x303618e83d09817) (w 0x110a607c53d0a41 0x1a643764c11874e 0x305617e86f29827 0x176a60bc5470f31)) (q (w 0x20d260cc45708b2 0x306e40f8835912a 0x7ba418c8951061 0x1c6c5104c1d8466) (w 0x30862ff8646983f 0x27a2611c4050f2d 0x145c2ed4c25872e 0x30a62fe8472984f))) (q (q (w 0x11ca615c3ef1205 0xa943544c2d8a82 0x11ca617c6ed0de2 0x11ca618c58b0b22) (w 0x2ee44234c338b46 0x1d945e686fe9773 0x14ec2394c358e36 0x1de41ae8742986f)) (q (w 0x17ec6144c398ee6 0x30ee2c187649853 0xd441e04c3d8e36 0x31061528778987f) (w 0x235e47088d70031 0x310e2248359088d 0x117c0028bc1103d 0x10142018622903f))))))) (q (q (q (q (q (q (w 0x98613080189783 0x31163c38be9079d 0x111c22282a10789 0x1dcc3368c38988f) (w 0x312e05181f09893 0x119c23685b10c99 0x313e19983e2989b 0x1e62628c40107c1)) (q (w 0x150c3c94c5387ca 0x28c11881f098ab 0x1e3c1b0842898af 0x1966333865898b3) (w 0x18f262dc49b090d 0x11b43104b5196a2 0x1d4c1c3461f8c3e 0xa6c13946218666))) (q (q (w 0xe041c383590572 0xccc3a983df07c6 0x2aa65458aa898bb 0x175462fc5470e1d) (w 0x1d1c5a24c618a26 0x18ac1168b42968b 0x1a9c2cb877298c7 0x1dcc154877698cb)) (q (w 0x31a626b80bc98cf 0x764635ca930c79 0x176c26785d498db 0x31c608581d898df) (w 0xe02639c3330e2d 0x22743e943298652 0xf4457e81da98eb 0x52a63bc3e9040e)))) (q (q (q (w 0x196a021c043073e 0xdb21cfc7510eaa 0x13fc18e85bb1772 0x12ac257881e8cb7) (w 0x31c457e83d29773 0xb8c3c94c7982da 0x174c03d84bc98f7 0x20041b64c7d8baa)) (q (w 0x31fe1fc84349003 0x32061ab870b0e81 0x1b6a641cb0d0869 0x66c1ef46db89aa) (w 0x269c27f89a4990b 0x1bba643c62f0c62 0x1a5c3794c898626 0x323611b84449917))) (q (q (w 0x29e463acc75108d 0x207a647c17d0b7a 0x1dd2280c50109f2 0x167c2394c918e92) (w 0xbf45d04c938b4a 0xe7464ac4390ece 0x30ce2ce8c32992f 0x3266256816f0b79)) (q (w 0x1bcc37682e10db5 0xd5c1b083dc8db7 0x32760b681d89937 0x31c4085857f1635) (w 0x11cc28684ba993f 0x7ec4694ca188ae 0x178c2de4ca3914e 0x329e57c863c994b))))) (q (q (q (q (w 0x216c43f4ca98b76 0x152655c84b0df6 0x20444194cad854e 0x20ce00284b10f52) (w 0x7c2657c3330e21 0xa643794cb1830e 0x1d1265ac2871967 0xdcc13987790da2)) (q (w 0x1c5c1ab8cb50502 0x127428f868b0e1e 0x1e6c2438c5b08d2 0x9ca65ac6570d7a) (w 0x32e63998cb78d9a 0x32e4388832b196d 0x1a6414f879b08e6 0x1a24348829f050e))) (q (q (w 0x1e6c4c1898f128a 0x7dc21a4cb78cae 0x7241f2897f17ca 0x23f462e83e10806) (w 0x32940be816f12fa 0x22744528815108a 0x178c3c1889b1132 0x152c2a389971332)) (q (w 0x11cc38c872b0e5e 0x159c490870f1316 0x18c42b186290902 0x1b144c48cb7196a) (w 0x12e425b807100f6 0x251436186bd0952 0x195c3cd8983131e 0x1ccc19c489b801e)))) (q (q (q (w 0x226c3878717057a 0x3c3cd89450cae 0x28c11481ec98bb 0x2c4e5898840996b) (w 0x264265bc3df12f9 0x261462e8cbb8dc6 0x2c86590836c98bb 0x1b8c4c24cbd83b2)) (q (w 0x2a3c31e4cbf9322 0x19ec1b84a8f907e 0x330e58c81dc9983 0x1b244cc4cc58aa6) (w 0x46458d81d8998f 0x332615e8c4e9637 0xa04665c69b0d15 0x1c3c15d873304e6))) (q (q (w 0x263c4a286571136 0x226e62e8cbf0f36 0x331a62ec3110891 0x10642224cc78bc6) (w 0x333e2ba864e999b 0xafa668c657197d 0x1c5c361833705b6 0x260c44d8cd10f36)) (q (w 0xa7c65c4cd1928a 0x18b424386890d22 0x1ad438784bb197e 0x263c4a2889b19a2) (w 0x226e3cd846d1306 0x2664668c40f11f9 0xe12669c5e30bca 0x323266ac27f075a)))))) (q (q (q (q (q (w 0x20a422f4cd78806 0x33660af88d89053 0x3232663ccc70c79 0xa0c6654cdb8832) (w 0xf4345428384e6 0xa0c1338cb89997 0x32fc32b870f0e66 0x263c4a2879b1136)) (q (w 0x32e63a8879c9137 0x236266ec6471315 0x19d41b74cdf8256 0x2a5c3fe46758ec6) (w 0x1e223fec36d0c7a 0x2b6c3c14a9795e2 0x338e351877499c3 0xcda420c85b1081))) (q (q (w 0x2b5c2244ce5857a 0x217440d8c7e95af 0x201640e880499cf 0x33a62b4803b0ad9) (w 0x25fa44dc89b0f39 0xfbc1e84ceb87d2 0x33be122844499db 0x4840f9802d02b9)) (q (w 0x33ce2ba864699e3 0x226a67ac3130885 0xdc244dccbf0e9e 0x12242b44cf7900a) (w 0x164c3234cf999d2 0xe0401c828a99f7 0x1b2c2394cfd86fe 0x226e4c789831136)))) (q (q (q (w 0x59c0d781cb11f9 0x1e242dd81f707ca 0x214c44c8849198e 0x20ec41f88a5111e) (w 0x6be4c2847b0aa2 0x220a41dc11903b1 0x117c393882710a2 0x236418b8ad68e4f)) (q (w 0x824102897f1162 0x263c4a281f70416 0x2b5e58b8552907f 0xe9c1bf4cc790ae) (w 0x1a2c14d877899ff 0xafc3614d018d3e 0x1a7c140868a9a07 0x1cb419587109a0b))) (q (q (w 0x208e411845e9a0f 0x1a24345803d090d 0xf7a685c6931a13 0x1a5c3b94d0d86c2) (w 0x340e25d8d029a1f 0x1c24382870d21 0x9cc195832f1a06 0x1c4432b8d090d36)) (q (w 0x11cc289850f0a7a 0x263c4a286cd0d96 0x32fc32b889b1306 0x344612288d89a07) (w 0x344e4bd8be5072e 0x1b145cb85e3035d 0x262466e89871322 0x144c29f85390a76))))) (q (q (q (q (w 0x1b24365899908e6 0x1e6c3a787510e8e 0x263c44d84f71a06 0x1ca43c941af9306) (w 0x12cc2fe85d29137 0x1cb4195871299bb 0x345638c87829a07 0x117a68bc17d0b79)) (q (w 0xd5c3a24827904e 0x236268cc70f0e2e 0x15d42c4856d023e 0x5bc668897c9a37) (w 0xb543784cd182fa 0x306e60d845e9a3b 0x8244bf83171161 0x1a4c3764d1f8416))) (q (q (w 0x212e42d884a9a43 0xdb2691c19f0bb5 0x180c3c94d258232 0x339e673863c8c07) (w 0x1af435d807d0975 0x2f941ce8cde9a4f 0x2a0c21a4cdf92fe 0x2662695c7671a53)) (q (w 0x34b62ee85e30f26 0x16ea697c3e50885 0x15043264d3182ce 0x34d63cd8d338c96) (w 0x25fc5f282171a55 0x34ae20183de97cb 0x1a4c3774d37830a 0xf5c16b82be9a73)))) (q (q (q (w 0x34f631386469a77 0x151c03e89830976 0x1d3c387846d0a86 0x191c3b68d089a7f) (w 0x1a5c6844d4199f6 0x1e6468c8d410c52 0x263c69f8473099e 0x1f469d870f1306)) (q (w 0x1d3c32b87170d76 0x25140d78cbf16b6 0x35063a7879c9a7f 0x342434d8d1d04e5) (w 0x263c25d8d410c5a 0x251403e83571306 0x1d3c38b870f08da 0x6bc32b86bb16b6))) (q (q (w 0xfa46224d43997e 0xae4221897d12fe 0x1a7c3b7827305aa 0x1c64157898f128a) (w 0xa1a622c3570636 0x157c00c8d01066a 0x1a243458d09007a 0x266468c85e3188a)) (q (w 0x1f469d870f0f32 0x25145ad874f0e2e 0x26242678d3f1316 0x260c6a184730966) (w 0x6bc32b86bb131e 0x32fc3a7879d197e 0x311634b86ec928b 0x34ee0f7807303e5)))))))) (q (q (q (q (q (q (q (w 0x10d269fc39d1905 0x91c4584d439a26 0x76c5bc809512fe 0x227444c87d30f0e) (w 0x16ec4228847114a 0x7dc4cc88fd02de 0xe0401c837e908b 0x22961d58776908f)) (q (w 0x2e1a5f3c45b17cd 0x96c32c40dd81ba 0xcf612c833c8cb3 0x1cf2143c255050d) (w 0x116428f473d8cda 0x1d0633687408a3f 0x19723a1c66d0e85 0x1154243465d84b6))) (q (q (w 0xcee12c833a890f 0xafa291c4590a45 0x95c16042bf84ae 0xb0e12b82c28583) (w 0x148225dc4570975 0x1154244452188b2 0x1cfe336873e8913 0x2ada19cc2590671)) (q (w 0x19b43a24ab78cda 0x12f622b84bc8e8b 0x2aea354c6690d51 0x18b46134abb84b2) (w 0x303e22c8c0e970f 0x2ffa601c66d1805 0x96c6004bff84b6 0x309e22a8c5a9803)))) (q (q (q (w 0x320262dc75318e5 0x96c1cf4c738cda 0x32063a48d0e873f 0xad267dc62919f5) (w 0x198434a42b5849e 0x12c622784b08d2b 0xc92392c6650e49 0x944190432584a2)) (q (w 0x1b1e33186c68643 0x141a285c4510a15 0x1144284450788a2 0x9f6126827c8a13) (w 0x195223fc44d08fd 0xea44a4425384a6 0x25263308b3e8cab 0x3192288c11f0a21))) (q (q (w 0x18ac62b4b3f8e96 0x31960938cd498af 0x2cf266ac74d1a09 0x1d1c5984b35966a) (w 0x2cf63a48d009663 0x20ca191c2510645 0x113c5dc4833889e 0x140622885009773)) (q (w 0x12141c00b0505 0x1ea400247a78f4e 0x1e8e3d180048f53 0x97a002c7a50009) (w 0x1f7412f47a58fb6 0x1f763ef825e8fb7 0x117a12fc7e104bd 0x209422f47df9042))))) (q (q (q (q (w 0x1ba643b86e888bf 0x1f023e5c89d0f95 0x216c3e147c1911e 0x1f3642d87cc8f87) (w 0x1f3a3e2c81d0f89 0x225442f47cf903a 0x207644a882a8fc3 0x1f7a3edc8970fb5)) (q (w 0x221c43447df912e 0x1e8e44387a29043 0x208a3eec8870fb9 0x21d43da4823910e) (w 0x1643a80048f6b 0x1e9a22fc87508bd 0x214441347a790a2 0x1ef640887bc904b))) (q (q (w 0x1faa3e4c8110f91 0x20443d447eb9022 0x95612a80188f53 0x62132c2650031) (w 0x95c00c425b84b6 0x96612c801884af 0x62131c2630031 0x259c00c481192a6)) (q (w 0x20ae48f8018904f 0x62428c96b0031 0x23ec00c485b92e2 0x21a64ba801890bf) (w 0x6243ac96d0031 0x2c1394019915e 0x4600882728017 0x9ca00ac01504e5)))) (q (q (q (w 0x114c129427392aa 0x116c32c42538cbe 0x1966333865c88a7 0x300232ec45b17fd) (w 0x14f4639487788b6 0xe7e22d839e910f 0x204212dc45b04b5 0x27ec413444b8896)) (q (w 0x9ce4fe82729023 0x2142413c92b1055 0x281442d482b93fe 0x216e483885e90a3) (w 0x21d242fca0910d1 0x22ec00c48699402 0x21d62028b388033 0x327a447c1f918f1))) (q (q (w 0x19ac1414895840a 0x225e3cd86468507 0x3ac12c84850a3d 0x22be6a08cbe913b) (w 0xd743cc82d70029 0xa1c1c0876f156e 0x121c3888691053e 0x147c00480e501d6)) (q (w 0x342425d846d099e 0x1f445786290c4e 0x195c5ad874f0d76 0x260c0d78945197e) (w 0x20241e848af931e 0x99c35486f29177 0x33b247dc88d05c2 0xdd455d491f82e6)))))) (q (q (q (q (q (w 0x44005825892a7 0x259e309864a92ab 0x1bc24b5c3e70869 0x1844323496d89aa) (w 0x25d6019813c92e3 0xb0a4fdc0790585 0x28161f183df05ae 0x1fea59ccc7503b5)) (q (w 0x2c7c2a94bff8f4e 0x344c08c8c018eca 0x22ec3e94c7392f6 0x1f5454087669177) (w 0x327e0b7883a98f3 0x1c5a62fc53b18bd 0x2482676c7110a7a 0x1b7c4c94d0183b6))) (q (q (w 0x1bcc170888c9a0b 0x44c3d44d458dda 0x1eaa6a3c1dd022e 0x45c2804d4987ee) (w 0x35363958c809a97 0x353e4c986df1309 0x2a5c21b48af915e 0x342e3288d0a9aa3)) (q (w 0x2ed26a9c0e50a3d 0x1bb43bc8d5585c2 0x147a6abc6971916 0xbf421b4d5981d6) (w 0x10e454187669ab7 0x1bc437682fd0d26 0x540058b829abb 0xecc1868d5f8022)))) (q (q (q (w 0x263c22284470772 0x358e27b87129ac3 0x9d43474d658636 0x6a600481a89acf) (w 0x23f46b4c16f18e1 0x7dc122823f11b2 0xcd409683809ad7 0x1dd433f837e9adb)) (q (w 0x1b6e34b86da9adf 0x3542550c31b1541 0x1bb437986c505fa 0x160c56b4d518d2e) (w 0x10143cc4ad78faa 0x34be1c48d2e9ae3 0x23f41f4819112f9 0x24826b9cc7f086a))) (q (q (w 0x83c10188fd030e 0x35326bac39d1ae6 0x14145dc4d4d8b3a 0x16ea6bbc5bb0b7a) (w 0x5bc3c18d7995fe 0x261c49086c509fe 0x263c314862b185e 0x22bc4ca89970e36)) (q (w 0x35f65af85529af7 0x13fc2c1810b0b76 0x23f46bd879c9aff 0x262430689990c1e) (w 0x263c23985dd0bf6 0x42433a4d819306 0x261c3ac897b1a26 0x248446c816f1afe))))) (q (q (q (q (w 0x154233ac233048a 0x261446c847b0b06 0x16ec0b78921045a 0x22bc4ca898709fe) (w 0x1d646a14d839322 0x19d44bf8b791b06 0x201458e8af71502 0x228c44c889f1036)) (q (w 0x360461786c50f06 0x17746bd864d03ee 0x262430788fd0a82 0x22bc4ca871b0bf6) (w 0x263c239860d1332 0x19d64cb89911306 0x248446c858318e5 0x1e1a639c233048a))) (q (q (w 0x25fc5bc8c7f15e2 0x344c0fb84ff18e6 0x1d543ab8d35130e 0x262430788fd0bba) (w 0x18344cc871b0bf6 0x19443628d2698e7 0x21f444c86fb0f06 0x350e2dd884915ee)) (q (w 0x3412600c10f1801 0x248427f816f1a86 0x18a43158987130a 0x1c6c33a8c730f3a) (w 0x18344cc85dd132e 0x17ec4c4860f11fa 0x26544c1898f08e6 0x1d243ce4675915e)))) (q (q (q (w 0x15046408cbe98e7 0x260c4c784730a8e 0xeec6af46758cea 0x16ea65fc98f076a) (w 0x5bc6388d4398ea 0x8cc122892111b2 0x2ebc3c44d7b83ee 0x5cc6bc87869b03)) (q (w 0x1b343784d7987de 0x361633a86469b07 0x17a41fc8af30f0d 0x361e1098af38e36) (w 0xe2466f839d19b1 0x19d43274cd992fe 0x2b5e0858ad699bf 0x8cc49084ff1ad6))) (q (q (w 0x154a6b5c24511b2 0xe5c6004d89821e 0x1eb63d687649803 0x160c08582011989) (w 0x1bec68587609b17 0x1c6c5fc89989a17 0x1b7c4c889931a16 0x2c7443d88890dc6)) (q (w 0x24840858553107a 0x260c325862b130a 0x26544c384ff0aea 0x3412685cd35115e) (w 0x26643c98d8d8d92 0x25ec3ab89909b1f 0x364638d8c010dc6 0x167c2a18d0b11b1))))))) (q (q (q (q (q (q (w 0x263c2398cdf0b16 0x342e4cb86751306 0x2ee26c9c6c91a4d 0x13942ab81170226) (w 0x1f545ae8b170b7e 0x2540b781db0fa6 0x8e4458892111fa 0x160446c8243045a)) (q (w 0x7dc4a1898d0b06 0x16fc27285509b2b 0x1f4c3ea8b5d162e 0x23f404a816f03b6) (w 0x8b411c88b11242 0x365e6ca81f70486 0x24846ccc10b0aa5 0x1e74444862b163a))) (q (q (w 0xe7438d8d910eca 0x10d45fb87649b23 0x210c58e881b1112 0x36763ab879c9b37) (w 0x24844bd89910c56 0x1544085810f08f6 0x36444cc8d9b0aa6 0x36546cb88d9073a)) (q (w 0x7dc27f8d6b12fe 0x20944394d95930a 0x1d544c84d978d8e 0x36863718d9f8f3a) (w 0x191a6d1c8670d29 0x14946ca89870c52 0x19d44c1898f08e6 0x363a6cac8af132a)))) (q (q (q (w 0x25fc4c28d8f9b22 0x261c46c84ff1ad6 0x15d42c5859f0a86 0x263c2398d0b1b2a) (w 0x26544cb86751306 0x189c6c24d0b915e 0x369605281f29b2b 0x75e23d809503ad)) (q (w 0x1754070807b1705 0x369e2b68ce90ba6 0x36544c44da98a1a 0x1be43b24d959a16) (w 0x25ec6898dab86da 0x26445768a811b3a 0x31c40eb8d8b0faa 0x24842c1810b012a))) (q (q (w 0x7dc122823311b2 0x36b604a8d8a83af 0x91411988d91242 0x36c66ce897a9b5f) (w 0x22c26d9c20118e1 0x189c325824703ae 0x2c346ba41d782ce 0x1c6c0eb897f073a)) (q (w 0x261463e8bf91332 0x75e31385d51306 0x1f445408813192d 0x75c46c4b0d8faa) (w 0x167c2a1898703af 0x36542ba858b0a72 0x263c2398d0b1312 0x26544cb86751306))))) (q (q (q (q (w 0x4a45c1458b915e 0x130c4194c07980e 0x31f62f48d788987 0x342e1868401088d) (w 0x11cc2c5859d19bd 0x361266fc983131e 0x260c4c784730b3a 0xd646af4d758b16)) (q (w 0x1ddc3c987970da2 0x35e64c7873518ce 0x8fc47e85e91af5 0x17a46a88cba9af7) (w 0x36164cc88fd16f2 0x26426aacd550dd9 0x361411e86e31aae 0x261c27f8d7b12fe))) (q (q (w 0x35e44cc8d750c52 0x11cc2c5859d0cea 0x337c0fb8983131e 0x261445789951312) (w 0x19d444b89851a0a 0x263c239858b0b3a 0x59c0ec48979306 0x355e0b385d499bf)) (q (w 0x225a6bac7350f25 0x162c2ce86751a7a 0x162e4c1898f08e6 0x25fa2cec6cd0ddd) (w 0x1e1c1f28b791ac2 0x16ec46c8af71132 0x26640b7871b1afe 0x17743098b0311fa)))) (q (q (q (w 0x13fc2c5898f1306 0x16ea33ac8af132a 0x193a44bc16f0bd2 0x18ac4c389210cea) (w 0x19d64cb864d0c52 0x1e626b0c6410f39 0x36b446c4d7986c2 0x35ee11e82391162)) (q (w 0x1df438d85e91089 0xd843a0484591fa 0x1b4c3cc8bf91b0b 0x266436f89931b2b) (w 0x248427f8d7b108a 0x191c314862b130e 0x26142c5846d1ac2 0x19d44578995132e))) (q (q (w 0x25c44cc46759312 0x261c6b5897e92e3 0x23f417e875515e6 0x135430986f1185e) (w 0x19340fb898f0c8e 0x26542c589970f36 0x19d43cd8971115e 0xf7a33ac9890b16)) (q (w 0x21f442449718636 0x32ae65585b89ac3 0x1d826d6c0370ae5 0x21245408d219a42) (w 0x192c31f879c9b6b 0x21842f388249b6f 0x139423b82530b72 0x2c745d585510df6)))))) (q (q (q (q (q (w 0x1a4c33787611112 0x1b2c6da86ed185e 0x13fc38d84bf0d56 0x18a44c38d05097f) (w 0x26044c6898f1b6e 0x26542ba89850b16 0x16e22f3c997115e 0x13542568db79b6a)) (q (w 0x12fc32589930bba 0x26044c6898f09fe 0x22bc4ca871b0b16 0x32ea6dcc79b132e) (w 0x15d46dc89870eaa 0x162a2f3c9850bce 0x36143cc4db98da6 0x11b46dc8d858f26))) (q (q (w 0x26642c58611115e 0x179e33a89890bce 0x1af26dcc4cf0d75 0x1c1c669841d057e) (w 0x1794696879911fa 0x12a46db4cd38bba 0x263c32b8c2e9b6f 0x334c6db4dbb835e)) (q (w 0x36ec69386bb096e 0x353c0d7894509ee 0x26544c489971306 0x2fe46dc8d2699a7) (w 0x1b7c4c981af1b76 0x26144c18cd30e32 0x357a669c9951332 0x1a6c3764d4f931e)))) (q (q (q (w 0x36de20e8d4f1abf 0x1b4c69687990e62 0x36ee2f288fd0bba 0x14226dec21716a1) (w 0x1cc46a74dbf9836 0x30bc3768bf90d36 0x1aec35e84cf0572 0x6bc4c789831a4e)) (q (w 0x1b8c6af89909b83 0x23f439d841d1a9e 0x17946968d850f32 0x26146c686f70bba) (w 0x137c2a84d2d9316 0x16e26afc849162e 0x357e6af8dc389ba 0x26144c384ff1a5a))) (q (q (w 0x2484318879c9b8b 0x1e6439d8db69b8f 0x264c3648bf91b0a 0x23f437186df1322) (w 0x372614b86949b6f 0x353c3b3835f19b1 0xc5c18786930f2a 0x1bb44588719062a)) (q (w 0x2a042788db50de2 0x34844cb4dcb9092 0x33446e34dcd8d92 0x2a046e687190f2a) (w 0x23626e7c6c910ae 0x18c410e856d024a 0x347c18b892112fe 0x18f427886f11162))))) (q (q (q (q (w 0x18c410b8d009ba3 0x10143ce88fd12fe 0xabc1ea897d081e 0x1c6437c86bf0f2a) (w 0x16f46e684a909d2 0x373c3ec87b11502 0x13dc6e8885d10ae 0x264c3648dcb1b86)) (q (w 0x262c6e28d2d0dbe 0x34064cb8999130a 0x261c6e2c4ff1abd 0x34b437189910eaa) (w 0x26144c58cd31a02 0x15b2669c9991312 0x11ca680c631024a 0x1e64696c6170c32))) (q (q (w 0x23f44bf84191b97 0x263c4c181ff0416 0x33641b187949b9b 0x25fc21b843907ca) (w 0xc5418b830f1a9e 0x13c437888b105fa 0x1d546e68dc699b3 0x372c47e4dcf8d92)) (q (w 0x263c4c1816f19a2 0x16f427481da99a3 0x1b7c4c986c919a2 0x214c57b885d0fb2) (w 0x1d546e3cdc71ba3 0x24826e9c6e31322 0x16f427b8cd11a02 0x204c26e8af70b72)))) (q (q (q (w 0x1d543648dcf19b2 0x1b8c36f89911326 0x2e5c4c489850c6e 0x33464cb858911b2) (w 0x13dc35d84a90b71 0x1e6266cc9450cae 0x37563788dcf85ba 0x1aec25b84cf057e)) (q (w 0x6bc6938dc10d7a 0x1b7c4c889930cae 0x37064c289830dc6 0x33446694dd7932a) (w 0x2662668c9991316 0x150462a4cd39b1a 0x2f94095838298ab 0xf941ac83530826))) (q (q (w 0x59c0b98cb68707 0xd5c26e8db50b7a 0xe0a5f2c7950e32 0x353c5f285ab073e) (w 0x19fc16a86930d36 0x1aec35f86f10dda 0x16d430c84cf11fa 0x264c62a84731b0a)) (q (w 0x334c37186df1322 0x262c4c789830dee 0xe0e2ba8999132e 0x375a5f2c30f1a9d) (w 0x33444cc89850706 0x31546c243839312 0x17746eb86f71b1a 0x26644c28cd10706))))))))) (q (q (q (q (q (q (q (q (w 0x334610e84348707 0x15c42b480e50a45 0x1e1c16886c699a7 0x846bb46c78f06) (w 0x1a643444d7783b6 0x375e24087551b1b 0x2f4a6ecc755185d 0xd5c1ef4bd38d26)) (q (w 0x5bc59c85bc9bb7 0x8d411488fd1242 0x1bb445886990706 0x18ec26e84e309e2) (w 0x16dc31a89990d92 0x1b7c4c986e31322 0x37764cb858911b2 0x29e26efc83f1241))) (q (q (w 0x353a6bbc17d1aee 0x2c4419f840b075a 0x4544bd832107be 0x25f418d88fd0f52) (w 0x59c0b7817b0202 0x76c0ee8d770dfa 0x22643ec8af71756 0x340449086c71146)) (q (w 0x94c65584f70a0a 0x20a443887f910c2 0x13b4411845f104a 0x263431d84dd09c6) (w 0x15d436f89431302 0x1c6c37189910eaa 0x2e5c2c285871bba 0x14164cb858911b2)))) (q (q (q (w 0x264a31dc12b050d 0x374a655c6df1596 0x248465586991b9a 0x1b7c4c986c91a02) (w 0x32ae37189910eaa 0xb54114822b0631 0x1bb435f8921054a 0x7dc2678dd10de2)) (q (w 0x2a2c2c783831b0a 0x263c4c18cab0b32 0x13dc37b85b70c6a 0x1b244298af71b86) (w 0x163e4cc86df1326 0x10642ccc317088d 0x8444bf88b111fa 0x32ae0fb821d0436))) (q (q (w 0x371c3718c131321 0x1b7c4c989990d92 0x32ac37189910eaa 0x163e4cc858f11b2) (w 0x7dc37686990705 0x163c36486350c7a 0x1b8c4c885b71332 0x37144c386df1326)) (q (w 0x1f7c6d143838a0a 0x1d843b284fd052e 0x227c57b8a810b72 0x13f42dc458f9132) (w 0x1b144388db51046 0x13b42c787830d8e 0x1b7c37184dd09de 0x26044c683830e36))))) (q (q (q (q (w 0x26621c1c505132e 0x17742f185e51b6e 0x375a1c1c6f70706 0x163e65d85058cae) (w 0x1b7c4c98995035e 0x340624e86ec9957 0x1b8c6e085051321 0x1b7c4c985b71332)) (q (w 0x35de1c18995172e 0x5826d1c3f704bd 0xcbc3888ab706c6 0x1a4415f8d4f005e) (w 0x121409482d50d36 0x146c5c186f10dda 0x349c4a284b708da 0x2d6c32b85050d76))) (q (q (w 0x35dc3be86e31322 0x260c36f89931956 0x2e5c3a885750b6e 0x162446c8383132a) (w 0xc5c3794d77932e 0xd401780ba9b6b 0x13c40fb86911162 0x21545c1863d090a)) (q (w 0x1aec5ae84b709a6 0x1b8c4c8865719b2 0x2514287851b08e6 0x32ac3a8898f1306) (w 0x163c1c189951aee 0x163e6828383132a 0x32ae3a786571a31 0x1b240d784691976)))) (q (q (q (w 0x13dc1c18995131e 0x35dc2c789871abe 0x195c4c84cd99a0a 0x25142338d270dc6) (w 0x13dc4ca85b71306 0x261c66c8d051abe 0x163e6bb83830b1e 0x1c3a66cc6570d75)) (q (w 0x357e3a8872f0a1e 0x1b7c4c986571b25 0x16dc4c189911b76 0x178c4cc8383132a) (w 0x1a3a1c1c6e30b1e 0x1cc4388458f8902 0x364e14083849aef 0x89446c810b1241))) (q (q (w 0x34826dbc445191a 0x34864cb87930e32 0xcfc1fa839b04bd 0x25fc6a784370872) (w 0x263417e8317062a 0x3442854dbb9286 0x2a22068c5510aaa 0x37063a781af0d32)) (q (w 0x2a226e1c4d10979 0x353c239869b1a02 0xb5c1b0872f0966 0x1e643c98b5b19b2) (w 0x1d3c4c789830d92 0x20fc2718d469b8f 0x1f642eb862f1242 0x210c02d818f0972)))))) (q (q (q (q (q (w 0x13dc28e85511706 0x11d42418d191052 0x1b346e084690916 0x26044c6898f035e) (w 0x1d3c5cb89871286 0x1b7c4c98dc70cae 0x13bc60d80d0907f 0x144c4a24c1b89be)) (q (w 0x37364c7898308e6 0x2a2428e84831705 0x373423486991a32 0x2d6c66c807d0966) (w 0x17cc2f788fd107e 0x1d3c32b8dc71332 0x1b7c4c985dd131e 0x22c41878dba907f))) (q (q (w 0x17e427886390de2 0x26344118825109e 0x206c27784c51302 0x26643648d211126) (w 0x17e65cb85dd132e 0x213e3b08dc90ec9 0xfa421c83690641 0xd0c17e831712fe)) (q (w 0x36dc67583209a43 0xd0c1f2838906d2 0xfa46b98cb68687 0x8ec223436987ca) (w 0xc6c1a1836912fe 0x15542818d2107ca 0x13c431c88b10aa2 0xd0e2f988fd09be)))) (q (q (q (w 0x1e121b4c62f1bbd 0x2eac59786fd0686 0x2224445881b163a 0x1fec129884f1126) (w 0x1f7c412886710c2 0x1c6c2f78981131a 0x17621a1c6df0d8a 0x13bc1a14cb78d6a)) (q (w 0x265c4ca8b97130e 0x264c4c4883f0bf2 0xe0c37189910dbe 0x10dc69086fc8687) (w 0x224c444881b1756 0xc5c3b0825312fe 0xbf428188610ff6 0x155441288b10d26))) (q (q (w 0x18e437686f10aa2 0x263426f84ef09e2 0x1c6c2f786df1302 0x265c4ca8b97130e) (w 0x264c4c4883f0bf2 0xe0c37189910dbe 0x219c42743438686 0x222427786398fbe)) (q (w 0x17bc38d8343163a 0x263441f89950bf2 0x26445cb89971302 0x262436f89930dc6) (w 0x371c6c243438706 0x14942f589990d92 0x264436f89930686 0x17741c189890dc6))))) (q (q (q (q (w 0x17e63ab83808687 0x1bf437d80d70a0d 0x18e44448bab0a0f 0x1fee59b88350e36) (w 0x20fe28b85051289 0x20943fd886104a5 0x1b2c25986ba8ff7 0x17bc27787fa99d7)) (q (w 0x26542a68981131a 0x264436f8993107e 0x36a23fdc9890dc6 0x1b245fc8d850a86) (w 0x17ac3fd4d218c5a 0x1d5441f8d211332 0x1b8c36f89911326 0x17741c18989132e))) (q (q (w 0x104400843438686 0x1e1416784368ff7 0xc5c2244d7387ee 0xd0a6dbc23b1b53) (w 0x1d446d343438c6e 0x1b1a31bc62d0a2e 0x18e4438888b165e 0x21c2445c71b1046)) (q (w 0x2224363884f1042 0x154441e8b1d165e 0x13bc276888b09f6 0x1c6c36f86e309be) (w 0x22c434d8be49043 0x1cec2788acb0de2 0x26643648bf91b0a 0x1b7c4c889931042)))) (q (q (q (w 0x265c4c0898d0dc6 0x21c61a189870dee 0x2ca4445c6991595 0x20844c889931332) (w 0x263c4c186e30dbe 0x26244cb8981131a 0x21c41a189870706 0x18e458f8c1a9043)) (q (w 0x18e627684ef0dc6 0xd2414b87ab10d9 0x1d843b2884f05a2 0x2cbc44487830f0e) (w 0x13dc2a8883d163a 0x1b8c31c85251956 0x336231cc4ef09be 0x1e742e683690d9a))) (q (q (w 0x1b7c4c983831312 0x18f437189910e9e 0x1c3c60d8b1710ae 0x13b431c87190e42) (w 0x250c4c0898d131e 0x195c3a78987132e 0x1b7c4c98dc71332 0x264441089950686)) (q (w 0xda61c189890dc6 0x1a6466c84b31b99 0x18e63a78a891b82 0x1bc03a80bb1161) (w 0x18f45c184f103ee 0x6bc42b849f0906 0x154466c86c3162e 0x195c27b851d0b8e))))))) (q (q (q (q (q (q (w 0x1b2468041af88ea 0x317c0d78cab128a 0x1d3c32b863906d2 0x1b8c36f89911326) (w 0x26541a18987131e 0x6be1c189891042 0x2624371862d1b3d 0x2e1c0c7862486d3)) (q (w 0xe0c1b481ae8c73 0x1e1c56d863c835f 0x10d4574863c86d3 0x32ac23489449043) (w 0x2b9c2834871931e 0x21cc41a82530d8e 0x13b44128b3710c2 0x161c4c0898d0d56))) (q (q (w 0x19bc38d85850afa 0x2e1e316879c95cf 0x2b9e4ca8ae71a09 0x1b1e41288730d8d) (w 0x18e2439cae71975 0x251425c846708d2 0x33a45c18d050a2e 0x145c3a886371a36)) (q (w 0xd0c31a877d10e6 0x26245cb862d0aea 0xd0e4cb81af0706 0x15c434782990c75) (w 0x120434c86f11552 0x1d546908b290c0e 0x1b24316898f1306 0xf6416b82be8c73)))) (q (q (q (w 0x15aa31dc5d50f32 0x18ec5948d01180e 0x18ee316898f1306 0x18ec28685c71b09) (w 0x1aec35e84b30972 0x3414364863917ce 0x162446c8b970aea 0xe0c4c48997035e)) (q (w 0x32ea31cc3431332 0x18dc2b48b290902 0x266431c85170ea2 0x15d44c789830686) (w 0xe0c4c48b970c5a 0x13415641af835e 0xe0e3f2827c8687 0x1a2a31bc5cb07bd))) (q (q (w 0xf8231cc691093a 0x13842aa463b880a 0xe0e3d3838289c3 0x36f2439ccc70c79) (w 0x133c6934aa987ce 0x15c2573c65719b2 0xcea5f2c755090a 0xf8c603c3e106a6)) (q (w 0x331e68085689837 0x331c68dc4a11595 0x1c1c3ca4cc78d92 0xaf40c683e08e0f) (w 0x1c1e3838d269a43 0x367e2eb80e90a41 0x11b42fe84b319ba 0x16940eb4cdd8c4e))))) (q (q (q (q (w 0x75e31386470aea 0x25fc1238daf1161 0x15d42d288d91b22 0x261c4cb8acd0c8e) (w 0x13dc0d7898b0c4e 0x19d42ba84be9b23 0x265c4c0898d131e 0x6bc4c5858b1312)) (q (w 0x89c6bd8920897f 0x369e34489909af7 0xe026d7cd411975 0x54143871106ba) (w 0xf436680e501d6 0x349c28f86f30532 0x21c434c86391512 0x119c4c789830cae))) (q (q (w 0x337425f487188d2 0x262c2c58995130e 0x75a25fcd05035e 0x6bc4c589971b22) (w 0x75e2338995130e 0x1d9446c83971b61 0x34426c8c5750b4a 0x31fc3b2897f0b06)) (q (w 0x19340fb8d9d1a26 0x227c40d8a811b22 0x1bb436287831146 0x180447e8cbb0d32) (w 0x262c4c381d70bba 0x265c4ca871b035e 0x266425f84690e7a 0x25fc6c788d883af)))) (q (q (q (w 0x191c6b585750b4a 0x6bc4c589970c96 0x367465d489f89fe 0x169446c8c0112f6) (w 0x188c6bd864d0aea 0x75c4c484ff113e 0x265c4ca871b130e 0x1cf40d7898b08ce)) (q (w 0x75e4cc84bf08d2 0x189c2f386430ce9 0x1b8c3288da6897f 0x154c41e887b0df6) (w 0x126c25088d90216 0x21122f3c5750b4a 0x6bc4c589971af6 0x2ee233ac98709fe))) (q (q (w 0x155c2bc80cf022e 0x16e437f84e50aa2 0x226458e8af71756 0x1a6437686c50f06) (w 0x193c2ee86e31322 0x12fc24585e70cea 0x189c490898909fe 0x1c6c0eb879b0c56)) (q (w 0x265c4a1898d132a 0x6bc4c589871332 0x35120ebcdaf019f 0x189c65d869910e2) (w 0x22bc23381d70f36 0x33e0d7898b019e 0x5920ebc74f1511 0x7162228163038a)))))) (q (q (q (q (q (w 0x10042bcc2b907c1 0x19d6314864a8bcf 0x11a43aa848119a5 0x119c34c8d448e7b) (w 0x33c3148da0908b 0x1932067c1af1316 0x1b4c6c248719a36 0x162c23680cf113f)) (q (w 0x175a4a1c1af1316 0x346c682498d897a 0x6bc4c580cf0c8e 0x1a645f349439286) (w 0x265e3648acb1a4e 0x17fc5dcc6df1326 0x260c4a18b030c22 0x6bc4c580cf131e))) (q (q (w 0x119c4c18bb89287 0x250c31380cf097e 0xdfa25fc1af1316 0x264a4a1c7530666) (w 0x1b8c36f89911116 0x262c25f88af1117 0x3fa067c0cf035e 0x6be0b1816501b2)) (q (w 0x31ca25fc6c91ab9 0x1b8c4c889210c5e 0x1d2465d4bb9819e 0x34461c4843499a7) (w 0x344e304860508e5 0x1f763ee87e70569 0x31123f3c13317c9 0x35ae0678d278d92)))) (q (q (q (w 0x2ee44c44d7b9976 0x36161d584429773 0x1a2c344803d050d 0xe141a8833c9b1f) (w 0x15d43bb4d91870e 0x369e36586ec9b43 0x11ca6d7c6a108e5 0x33a6d8c5970b1a)) (q (w 0x11d444a4dbb98e6 0xa6c0b388d90d1e 0x1ad46a785d9077e 0x14f468486ed0d9a) (w 0x30e43bc873908d2 0x263c4c186971902 0x2ee44c387491316 0x26246dd862d019e))) (q (q (w 0x1a2424d8d08912b 0x16a42d084729b7b 0x2dbc08588d91b83 0x322c3768d1f0d96) (w 0x263c4c184df09c6 0x1a5c2ba898703a6 0x37261ab87429b8f 0x18b40678dc71315)) (q (w 0x2ee44c48dbb112a 0x13dc6ab883a912b 0x225644a8cba9aaf 0x42c26f84e316dd) (w 0x15d46d888d9130e 0x18146898c390b52 0xc5c4bf8d5116f2 0x1bcc45884d51a3e))))) (q (q (q (q (w 0x263c4c184f10dda 0x1d242ee899903a6 0x30e25b7c0cf0d2e 0x1a5c3a48c810a8e) (w 0x11a43508c3896f3 0x36ee61b8cf89a3f 0x30e25b7cb6f1975 0x2dbc4c54dc78d3a)) (q (w 0x22564c48bb9112a 0x353a5b7cd9f0ba5 0x2e743cc4bb986b2 0x1de26e6c6d11b3f) (w 0x35ec44a4dd1877a 0x35ee1f48434912b 0x1dd26e9c3e9086d 0x34126ebc737074a))) (q (q (w 0x10343cc4895912a 0x10243cb4ddd8da2 0x39c19d4ddf8e6e 0x378e1ee8de187c2) (w 0x34f64c48d3d1129 0x162c65d87491b8d 0x262469e85fb0bfa 0x30844c780cf112a)) (q (w 0x162e4c488950c4e 0x30cc2c98cdd1a09 0x260c4c488950b16 0x1bca2c5c0cf131e) (w 0x1b346a785fb8542 0xa8464548958dda 0x1ce437686cd1a9e 0x1a5c6408c390ef2)))) (q (q (q (w 0x30864c786e31322 0xe1429e86850add 0xec409587790eee 0x33761d287769873) (w 0xf7a69ec40b0af1 0x1d0a6e3c407064e 0x10743cc4de586c2 0xa843bc4de78da2)) (q (w 0x37a636486a30dde 0xc626f5c6931595 0x1a5c65d4ded85aa 0x334c61080ce9bdf) (w 0x308665d8d6b019e 0x3412669c697019d 0x3d40a34c219842 0x1b7c6d38992828f))) (q (q (w 0x260c4c78db10d2e 0x178c2ba8dc5130e 0x308406789950b16 0x37c61f48b508b17) (w 0x35ae2c58d6b1331 0x33546a786d90dd9 0x260c6d887491bae 0x266461080cf131e)) (q (w 0x30822c5ccd30b16 0x334c06787491b7a 0x33566b589830cb2 0x162c3458cb31b1d) (w 0x260c6b5865919aa 0x162e66980cf0e92 0x262a613c03b184d 0x33a2c5ccbb0b16)))))))) (q (q (q (q (q (q (q (w 0x369c6194cb39bde 0x162c4c1898f19a7 0x34146598c21019e 0x36f42ad89448b17) (w 0x260c54486570936 0x1d1c3968cdc928b 0x1bc418788b0931f 0xae41ee4c2189e2)) (q (w 0xfa44be8cd58666 0x236410e8bb707ca 0xebc1d8897f1a9e 0x363a4bec3890756) (w 0xaec3614cdd967a 0x1c5c28e85cd1706 0x1e744c783731a9e 0x354215dc7470ef2))) (q (q (w 0x4240ec437387d2 0x37ce19983de9ad7 0x32ea6fac5590f39 0x33c2c58747128a) (w 0x1c4a4a2ccb31a0a 0x25f265dc72d065e 0x1de466e87190e5a 0x26444c986571902)) (q (w 0x178c65986e30dbe 0x262c067858b0e8e 0xaea4bec999128a 0x2cf43458d8f0906) (w 0x2a2432b883f1a12 0x1b7c6f789911326 0x26243a389830dc6 0x33c2c5894512fa)))) (q (q (q (w 0x1e54207861c8577 0x1e5241fc7291136 0x30845dc497d8daa 0x262c68286c90f2a) (w 0xaec394877718ce 0x33c2c58747128a 0x1c3c6ac87108577 0x26462008442928b)) (q (w 0x1de439688951a89 0x119c3a386a10ee6 0xaec2c588af0b46 0x37bc3b94895819e) (w 0x22bc2d187470e52 0x225415d80cf0b16 0x20bc22e847e819f 0x1a406687a91066))) (q (q (w 0x15442dc85bb0052 0xb6c15f40cd8aa6 0xc243ed87f48577 0x2cdc41884b08613) (w 0x12c618786f088bb 0x15fc6c4458b8d9a 0x1de41d88cdc8feb 0x2ca46ba8472905f)) (q (w 0x76c0b58d469063 0x22561ab8d0c9067 0x11ca457cd130bad 0x13fc06649939b2a) (w 0x1e0c26386c6819b 0x2a26548863c8d8f 0xdb2548c4690c39 0x4640ee4bb98df2))))) (q (q (q (q (w 0x32ce33e8aca9843 0x1112191c3410645 0x220c39243418756 0x11b46a24883904a) (w 0x346c62a847299bb 0x29ec42e4c558d92 0x23ee26888fa94f7 0x1bc2682c3530671)) (q (w 0xb8c2234d0d861a 0x30ba6acc30d0de2 0x89422348fb91f6 0x362634d8c889aeb) (w 0x30da6cac6c90de1 0x2bdc0664c37899e 0x33631e8853163a 0xc8259ccb390b75))) (q (q (w 0x1a5c4174def8ff2 0x3012417c79b0cae 0x148a602c3e9063a 0xa643474df78a72) (w 0x37ee420887e9bf3 0x154a44fc46d113d 0x13fc2a84dfd89fe 0x37fe38d8c828aa3)) (q (w 0x380608584ff1989 0xf4a701c12d03dd 0x42c0ee4e0595f6 0x264e58189929c0f) (w 0x2612704c39d1ab9 0x1cdc3bb40cf819e 0x383639b87969c17 0x193432585a31605)))) (q (q (q (w 0x384608488009c1f 0x1bb2709c7310f2d 0x196a70ac47309aa 0xd742224e17821e) (w 0x386e18686f29c33 0x1dd470ec5430e85 0x38863a6879c9c3f 0x388e2f9821506d1)) (q (w 0x16ea712c4d30111 0x1d343bc4e2782e6 0xe407282549c53 0x38b627889a29c57) (w 0x268a717c2bd07c1 0x37c2718c9b10dbe 0x17cc6734df18bc6 0xfe42f98b509c67))) (q (q (w 0x38de1ce89b49c6b 0x95a71cce2d1165 0x195c3614e3b80f2 0x38fe1f787889c7b) (w 0x3ce3cf87b901e5 0xf8a720ca971ba5 0xe744104e43857a 0x5e43d44e458b12)) (q (w 0xfcc21a4e4782ea 0xd2c3c34e498732 0x1e92725c3f3086a 0x374a726c2ff0602) (w 0x1e9a727c3e917be 0x11ca0bbc17702f6 0x2aa2728c6130c1e 0xc0412f4aa98bca)))))) (q (q (q (q (q (w 0x66c2ed4e5385fe 0x540088b249cab 0x6441f04b25935a 0x268c373897a9caf) (w 0x2c960058b249cb3 0x396e2f18dc51345 0x268a72ec0951345 0x1c3a72fc9af0dc6)) (q (w 0x195c730c5430a72 0x39961a987969cc7 0x2db2731c74f1cc5 0x1b2c3784b6d8216) (w 0x61411381f09ccf 0x177431e4e698c56 0x354e29c8d529cd7 0x2be631e8af90b71))) (q (q (w 0x1b0c35e84d10975 0x16bc23485b29cdb 0x16ce4d68b248b5f 0xc444d6c3b90891) (w 0x39be1d98444964b 0x10442224e718822 0x39d625084729ce7 0x39de197872d0e21)) (q (w 0x16ca73cc22f0891 0xf7273dc40107fe 0x1bc273ec3e101ce 0x214c31e4e7f85ba) (w 0x3a0e0b781da9d03 0x1bf2742c21511ed 0x9d45ed4e87863a 0x3a2634486910d26)))) (q (q (q (w 0x3a2e071803304b1 0x10a25efcbdf086d 0x37dc2b84e8d86a6 0x3a4607182589d1f) (w 0x1c5c38783570671 0x15b424d84889d27 0x4bc4b04e958ae6 0xa7c1434e978266)) (q (w 0x10da74cc6890d22 0x1aea74dc3e70426 0x7ba15dc6c30576 0x182c4844e9d825e) (w 0x1e5426a861c9d3f 0xc7437f4ea18f2e 0x3a965c88a589d47 0x2642753c31d06d5))) (q (q (w 0x12742b84ea9861a 0x2c2c1b54eab8942 0x1edc0404ead9026 0x1e3c6f240818f46) (w 0xd401b86908f6f 0x3abe1818dd29bcb 0x3ac60ca80e503e9 0x3ace098812d15c9)) (q (w 0x348c290853b0bad 0x1c007813c9a47 0x3ad629d8520827b 0x2f8275bc6970d15) (w 0xa2c13482670532 0x2f861c0837f0262 0x1e6275cc3f71535 0x1a1414546d98db2))))) (q (q (q (q (w 0x35566aa86f29d77 0x3be0b880ef0369 0x1bb20b8c729195d 0x39d43ba4ebd8d42) (w 0x39d619c8abb04e2 0xd4c36083d70671 0x1b3c3c98795099e 0x171c1eb86c08d9f)) (q (w 0x1e722e3c7930f2a 0x17043cb46c18b9a 0x1b0436183d70f3a 0x12844a287751576) (w 0x1b3c22c84731b62 0x1ca4388870f01d6 0xf0275fc7471cc2 0x10144a2883f0b2a))) (q (q (w 0x3a9419c87950b8e 0x3afc138826b0cd6 0x3ac367875d1cc2 0x1ca43a387110e1e) (w 0x1b4420687948b8f 0x2aec1a8866912aa 0x171c3bb8c670ee6 0x1c44387845901d6)) (q (w 0x1b0a2e3c7470e52 0x22aa367c6bd09a2 0x22f204bc0970142 0x25e04b892d0126) (w 0x22da41fc1190aa5 0x3afe4ee89270412 0x2422760c18503dd 0x3b0e4de892d02da)))) (q (q (q (w 0x1dd2762c5f30c79 0x11cc3538b950542 0x39dc15c866b12aa 0x173473a86bb0d86) (w 0x1e742ac894519d6 0x1c3c07584591cc2 0x1af22e6c7470e22 0x1ec25d4e758d9a)) (q (w 0xb8c3618e7787c2 0x1b3c23985130d7a 0x319c1a889550572 0x1c4407587771576) (w 0x17343b9866908b2 0x2002763c7470e1e 0x1b044a24ec98232 0x145c73b46c18e1e))) (q (q (w 0xb8c76384690d82 0xae436786c30d7a 0x1ddc1a889551576 0x17343b9866918ce) (w 0x1c44387845901d6 0x28449345cd8e8e 0x2c42846c193ae 0x253255dca550022)) (q (w 0x25364e380110016 0x2d0273bc19b07c5 0x216443f4b41832a 0x3b2e27f8ca89d8f) (w 0x3b364de84f11169 0x95a4a6c0151299 0x65c1f04ecf84e6 0x172429d85229da3))))))) (q (q (q (q (q (q (w 0x2c00888269da7 0x3b5649b8015126e 0x3b5e3ca85470e81 0x2c008801512a1) (w 0x33b455b4ed993c2 0x64c0fa4ab78e22 0xb6c3784edb8236 0x3b7e27889d69dbb)) (q (w 0x1d92770c8b713ba 0x13c445b4ee39512 0x3b9e07585da9dcb 0x1a42774c639090d) (w 0x195c3454eeb8cae 0x3bbe77289d69ddb 0xf7263ec4ff18f9 0x3b5c6ee4ef186b2))) (q (q (w 0x36926eec40d0da2 0x11d43484ed78452 0x3bd62068de29de7 0x1d0277bc53b0a3d) (w 0x13c44de4c17982e 0x1af277cc8b51386 0xd447784efb8da2 0x1cfe60b873e9de3)) (q (w 0x305e2f185e51239 0x3bf600c84f112b1 0x3bfe48d858911a5 0x3c0651e858911cd) (w 0x3a72781c6c90ddd 0x64c74e4f058302 0x31bc25e4e9d8c62 0x66c1f044bd8bb6)))) (q (q (q (w 0x3c1e05381f498df 0x2844784c4f11181 0x3c3627888ce9e17 0x17cc51f4f0f943e) (w 0x2842788cc17121a 0x307c50e4f1389e2 0x234438d88cc9e2b 0x7c403a83e09e2f)) (q (w 0x3a2c1ef4f19832e 0x1ca43ca4e8b83e2 0x2a3e5478dfc9e37 0x1112745cf191d15) (w 0x12ac2804f1d87fe 0x46c0f64501895e 0x1c646b14f1f8326 0x3c8627888be9ac7))) (q (q (w 0x1c4c4f34f23941e 0x119c23486229e4b 0x2e6e7888b9a9e4f 0x1122794cf270c95) (w 0x172477b4f2b8776 0x3bde38887150ea2 0x3cb631386290a3d 0x2dc2756cead0865)) (q (w 0x63c2eb4f2f850a 0xa843774f318972 0x326c03c83de9e67 0x3b5279ac35706c2) (w 0x395a79bc30f062a 0x10142214f39881e 0x3cf667684729e77 0x35e63648d7917f1))))) (q (q (q (q (w 0x1bba79fc6a10de9 0x10243ca4f418d2e 0x1b7449c4f438e6e 0x18742a08c811e8b) (w 0x6b431a893b0b6e 0x3d1c58189329e8f 0x2ca4696893111ee 0x24dc49586f30d42)) (q (w 0x1b246ef84d50e6e 0x1d247a24f479e86 0x87453d863c9e93 0xe241da88d5124e) (w 0x1dcc3ba85751b82 0x1cdc49b892b1e92 0x27ec7784a7b8bba 0x2c0c2d1877b177e))) (q (q (w 0xbf43758a7b1266 0x1354364893b1e8e 0x24ac39b8ddf1e86 0x1a8c2fd4f43926e) (w 0x3d2e27888aa9e8f 0x1e2c3764f4d925a 0x3d1e3518f470eea 0x2b2c7a7c6dd1275)) (q (w 0x3d1c3a489390d46 0x1a8c2fd87749e8f 0x1bb43648b729ea3 0x17ec3bc4f538d46) (w 0x3d4e7a98ed49eab 0x1a2c7a24f439e86 0x1de449d86590536 0x1ca4351892b1bd2)))) (q (q (q (w 0x1aec03e82be9eaf 0x3d6e3648f598d7a 0x19743a489391e9e 0x3d5e7a189371eae) (w 0x24e41508f031e9d 0x1a8c7ab8c810ef6 0x1b247a4893a9eaf 0x1dcc3bd83590f2a)) (q (w 0x2c0c3cb4f498e6e 0x3d3e5fc8f4e9ebb 0x3c4248857f1b7d 0x6d431e831d0992) (w 0xf4471380ef036e 0x201c57b87cb10b2 0x10d440988151032 0x24c447b83e702e6))) (q (q (w 0x3d3c2ee8b291a5a 0x248c7ae8933043a 0xedc1d2892711aa 0x24ac1c48359076a) (w 0x24e449a8929126e 0x3be35087371902 0x2e14078c6c90f29 0x21f41e8870107ca)) (q (w 0x389c42688490f62 0x24c447b84ff02e6 0x24ac2ee8b291a5a 0xc747a7893d126e) (w 0x1d1c491892f127a 0x3bc3bb874d0e96 0x320449c8f490d42 0x24947ab8ed50e6e)))))) (q (q (q (q (q (w 0x2c0c7a740ef9e86 0x3d3a494c9371256 0x24d634b89390eda 0x104c4938bcf1551) (w 0x23dc23986d30f2a 0x2ca469685411262 0x24e44948933126a 0x1a8434b876d1daa)) (q (w 0x249449b892b0d46 0x24a607785751e86 0x24cc37982fd14f5 0x2b2c49d86d31866) (w 0x24d6376892b126e 0x3bc49a8f471da9 0x32447a240ef9252 0x2fe449d879706b2))) (q (q (w 0x24a40778f530e6e 0x24a625685bc81df 0x24b249ac41b0f2d 0x126c0eb4a7b8dce) (w 0x1b9c4904b858942 0x1a6c6844921925a 0x121c004851e9b7f 0x30062c18c009e87)) (q (w 0x11ca7a2c3850671 0x10927a3c6cb0d32 0x39fa211c42304da 0xeac4c8442585c6) (w 0x3d3e1d5837e9e93 0x23725cbcb971315 0x236a7a9c9cf0b06 0x19327abc9b50b06)))) (q (q (q (w 0xb8c3784f5d8c56 0x3d861d58e289ebf 0x3d8e2be858311d1 0x3d8c479857f1495) (w 0x28942c488e49ecb 0x1c2c075833c9ecf 0x3d9c51640eb86ae 0x3c3c5254f659eca)) (q (w 0x238c2bf8a0e9e1f 0x3dae1ab837e9ed3 0xe141bf80e30679 0x3db6278892c867b) (w 0x3dbe20a84111da9 0x1e6403684d90111 0x19327b8c1cb03a2 0xc3476a4f739926))) (q (q (w 0x37ec3804f758626 0x35aa6fdc4ff1bfa 0x1b8c52f4d6b83f2 0xcb41ef4f778e92) (w 0x15d43bc8f649ef3 0x22ac10f89329ef7 0xc342d94aaf955e 0x1ce42394f7d8626)) (q (w 0xc2c18885b29eff 0x3e0e3098f729f03 0xd927c2c0fb02c9 0x1e1c076831b0e32) (w 0x202459781b507a2 0x11ca076c3ef0f96 0xedc7c24f878e76 0x8c43254f899b82))))) (q (q (q (q (w 0x119c23685ac9f17 0x196622d86589f1b 0x21da32ec6670cb9 0x199c1cf48778cce) (w 0x38ae22c8e2a873f 0x1eda2aec55d1aa5 0x3a476947b78a8e 0x1c60388e249aa7)) (q (w 0x375a583c62d160d 0x4d47594dd78e9a 0x2ac63188ab09c4b 0x39c2557caaf1d7d) (w 0x9045924e71846e 0x3afe7b18f669d67 0x30da5acc74716b1 0x1d346814c3788b2))) (q (q (w 0x180e39786029a07 0x32c2445c6e71115 0x1d4c0b84cb18c5e 0x255600a895482e3) (w 0x2292758c62f1d61 0x48476b48a58e9a 0x2d063178b409da7 0x347a44ec4591139)) (q (w 0x7e46b44d1f88d6 0x37761368ddc9ad3 0x346276bc66b1e8d 0x1d2c6ec4d199716) (w 0x220e33288829bb3 0x31ca22ec44f08b9 0x85c71a482f905e 0x3d1e1388f889c6b)))) (q (q (w 0x265a2c6c58d1871 0x1c055499788c2 0x2409f40a98152 0x1f425d40ab8276) (w 0x35b209dc6bb0d7a 0x9cc4aa413f8ea6 0x16363ac858c92ab 0x39124cbc467132d)) (q (w 0x11643834c39843a 0x25364e3894c8e0f 0x1d1667687450e21 0x121a6b6c0331b59) (w 0x75c3a786571996 0x1997 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14794586003383372562438),(5,1026919682631073927),(8,1026919682631073931),(10,1026919682631073939),(12,657604719695413264),(33,693282995252667918627511648273),(56,111611974123661),(64,1541626551262151097847801211600902),(75,86871082655759),(84,10604380303),(85,963870386419859607),(102,1282437145588709876344517400990511179273355296),(103,46),(104,846853145309220565352855535686),(110,116560246309013),(117,134704335896755),(118,69289822828910869351608530264234631194),(119,1139547606466412574),(120,139104597401788),(121,1703885830509216127492984450138118),(157,1062978719844090060),(158,963870386017198219),(159,1094475876803010707),(163,381162111102365693441758055586132855504904),(184,9335174031210079281335),(187,122407096840658888262115334),(208,878304192523108507),(210,981886983952629915),(211,122060556427459),(212,8043618171440365387911),(215,534854176828936409132123234440),(223,121508115734677),(226,66801121396443998319747208),(235,1094503917638443206),(297,194620672491619),(298,873790146729820294),(299,873792345753075846),(300,873796743799586950),(301,124804368777350),(303,14905419600110310195234),(304,873791246241448070),(305,873793445264703622),(306,873797843311214726),(313,107214464712872),(318,10847144907794660253702),(321,74357682703446403389423751),(323,100066833784966),(324,126456052383911),(325,126455112851590),(346,10994736874783114616842),(349,1058470170803519626),(351,102266125508746),(352,128655344107691),(353,128654404575370),(388,247603725700719154157431570448),(400,11289668611578937106450),(401,282280554205729115229634494482),(402,11289920815357093109778),(404,9076626847213997441171),(411,8965991420966902775942),(412,837769598330101906),(413,1089971177462849682),(414,74357866968202067710476454),(416,1121502422705299616),(417,70124486732194071539032209),(436,37783211944482009621430304),(441,75264155229773255257055264),(449,2068969201561778894192116961984518),(463,16577749207),(529,1135012671898730652),(530,1548461),(549,80273610948675),(553,15705358563),(558,262473514573395310948597170186),(559,14794739153262386675778),(575,12027736546106405347334),(579,117661167575174),(580,126457260597382),(600,15839109265),(605,119860459298954),(606,8634076146023963771018),(607,76473228605323876575412256),(609,269902967976462551764787347462),(624,12617969311018599497743),(640,2028466291749516073564784185065478),(642,1094503917571203273),(643,916177787583101432530488442964),(644,12470512451469814947858),(645,12470512453668838203410),(648,9076798001594171072659),(655,981902380739747986),(656,1089988771796639890),(657,1089990970819895442),(680,12618090910408166268998),(686,119861331779735),(700,1058449279075852442),(709,15772000401),(710,9187518998433074962585),(711,9076843046386672410790),(716,106115489857681),(718,129208186962093),(727,1117015867454570648),(729,819754099772031030),(739,9335174031210683580598),(742,9187577560622870315190),(755,1058452027854921882),(763,2028478672963555933725056765018140),(764,1040432681274720406),(765,15570772137),(769,1139544312226996437),(783,1135030266232520860),(784,1094477526070509718),(795,8154447280511064170674),(796,1108012517094400166),(797,1139516821147566234),(810,7121294494496553648182),(812,16242262243),(813,2332704912893443004169322554933270),(814,16712130787),(826,123709823836320),(842,1621353597059530792),(852,1117020816129196200),(864,864777994169081871),(867,7707625169460216035147098670825538),(871,129207784546474),(876,1139531665762648237),(877,9298280538115193733341),(884,1819512530419695662),(899,626471110829865676385589756092),(910,13872496542212319518776),(914,13724918087124272185396),(915,2515308503280075497729613917339700),(926,73148535482366097423524041),(927,9150688575525389566132),(928,1117027414004367540),(929,1135041812513849524),(930,76171477328801312108085426),(975,14351864145614343323654),(976,1860017436120989718),(977,14647012050793696149510),(978,14315123789751604543522),(979,14942159955973048975366),(980,15089733908562725388294),(981,15089887040847405711394),(982,37783396497491139636985912),(983,3514655),(984,3547451),(985,1711502556964683836),(986,3285257),(987,134706416558269),(990,3350805),(992,3449113),(993,3514649),(994,3547417),(996,3350811),(997,3416349),(998,3514653),(999,3547421),(1000,3383583),(1003,9187586568370538348697),(1004,3547423),(1005,14499591230488700059682),(1006,2150183021712667094620374800023562),(1007,14499591248083033849922),(1008,3187043),(1009,16309272759),(1011,8523395679932774604935),(1013,3350827),(1014,3383599),(1017,3547439),(1018,12618009843415447429145),(1019,3186995),(1021,68915893012521213693763723),(1022,240188176162094098593387642902),(1024,16926990841650492131688462),(1026,3547447),(1027,3383611),(1028,3416379),(1031,14020088512500852293692),(1032,80273610948709),(1037,3547457),(1038,3187015),(1039,2028448957264014187361744988487686),(1040,29319845722916825407619104),(1041,14647165200672710262850),(1042,14942313105852063088706),(1043,711649014735487006),(1044,15052993570294320398402),(1045,1035908187906162790),(1047,9187573052624927916185),(1048,626472924218563573681246240962),(1049,8296213655892576140887563882962958),(1050,3187027),(1053,10551929453568162258970),(1055,12617969311018801094687),(1056,3514711),(1058,138554170466505),(1059,1107986675685277831),(1061,3514715),(1063,113652309244507546731610184),(1064,1089951383434608754),(1068,3514721),(1069,702641815480746012),(1071,1116972981198831736),(1076,1053922586415644778),(1079,3383659),(1080,9335110970919423123616),(1081,29319845722928921511723030),(1082,9334921798841869369497),(1083,16577749175),(1084,1860050425496748082),(1085,3416435),(1086,3449203),(1089,297140974714950986839901093940),(1091,136355885244595),(1093,16980189263),(1094,1135037413930401964),(1095,26296350451642499535708185),(1098,134702725243034),(1099,12765709898993713274909),(1101,1139547611231781084),(1102,69823509818040105039192202),(1103,1139547061408727245),(1106,1121530462130938039),(1111,564567761377705758646892470426),(1117,1292566082363998234),(1131,684627416971264024),(1149,76171477274750969888465096),(1167,11585118278274758623261),(1168,1294366),(1172,12765628834750780792858),(1178,1139544860908757149),(1185,1094477526137757862),(1186,74357941011906633402073300),(1188,1621353595046060072),(1190,837768498281513018),(1192,864771402066083904),(1193,837771247530205330),(1194,1026919683100868776),(1196,80273610948686),(1198,963869287847886934),(1200,981864992377716826),(1202,1008886590141939808),(1203,1013431975707672733),(1205,11806208973589243494429),(1206,14832738480),(1208,103366643630131),(1210,7896026202252887867535),(1212,1135006073687965820),(1214,139104597016749),(1222,70730351792736861997449354),(1223,1121529912375042229),(1224,869297544769175725),(1225,5132063721132041249219137427275970),(1227,1139543762404065481),(1238,869291496448458905),(1277,128654404575387),(1282,1053945129088532618),(1301,15436791894),(1337,2629919),(1338,1445673074652561430),(1339,9150621011629736509529),(1340,10551947470165694996502),(1341,10603585566),(1342,1292568830941724704),(1343,102816283074587),(1344,3449209),(1345,3088705),(1346,36574286156377732283760672),(1347,8264979067335235330075),(1348,1697910392007360544),(1349,8412692696941886718105),(1350,3088671),(1351,284755528881373903497283764246),(1352,8265136760399987286172),(1353,2892063),(1354,3088695),(1355,1445724207111176252),(1356,1589803657770385434),(1357,2028448957264014187371642338213922),(1358,36574286084320138245832736),(1359,15839617219),(1360,1107986123713880115),(1361,1589837196700614712),(1362,86441553801713007995387935),(1363,792347517355601883927392223264),(1364,29319808829428677921341469),(1365,10551947470165694996494),(1366,86441775180659589822799886),(1367,1008911880251637793),(1368,968374535870169230),(1369,11437526296992653131814),(1370,11806479192865622130736),(1371,76171477328801312108126386),(1372,10551974489564368805902),(1373,8929034874177625145458),(1374,139104596893867),(1375,2629947),(1376,1445688469694595114),(1377,309514328670813196232205615135),(1378,1013416029701980302),(1379,1891529437762207758),(1380,8154325639884241059904),(1381,16980467944),(1382,123709823869088),(1383,9187586561773468582041),(1384,9335174032860487762098),(1385,139103993348298),(1386,19647258394216945615552526),(1387,10588976081698453446681),(1388,1013431975439237273),(1389,3121505),(1390,1121520017172856985),(1391,1121531563521802441),(1392,1139513522008596634),(1393,15503966423),(1394,963850593868234838),(1395,73450951463264434129682626),(1396,2892097),(1397,106115221495968),(1398,3449143),(1399,1896046233139855382),(1400,3121473),(1401,309521584070549411513952895005),(1402,707150362641645626),(1403,3383643),(1404,29319845736440270149992480),(1405,2842939),(1406,2580767),(1407,3121499),(1408,1134987379708313724),(1409,9335079445721964413122),(1410,1139531664957218976),(1411,1094495120471548102),(1412,139103322202272),(1413,3383607),(1414,10588976082247068418073),(1415,2629943),(1416,968375087236792470),(1417,2810167),(1418,16980418780),(1419,3449175),(1420,2810143),(1421,26599578080272879938953242),(1422,3383639),(1423,3088727),(1424,1292563883072307222),(1425,7896026205551691227270),(1426,869287647553724561),(1427,9150548936445525671993),(1428,9335079443522806939842),(1429,9150593984536427307062),(1430,2892119),(1431,3416445),(1432,9187573042176412975271),(1433,9150593972441799458873),(1434,7121285487298574753916),(1435,14315123807345938333762),(1436,27808651527870649867649038),(1437,16980418748),(1438,1121523315976634537),(1439,1121530462063894697),(1440,986376289995923603),(1441,8191196629828960985235),(1442,1139547611231617208),(1443,16510623959),(1444,869297544769192109),(1445,1108019114365698226),(1446,1139516821147631770),(1447,103366643826827),(1448,29319845722916825407553568),(1449,842260551895662682),(1450,1108007568553828502),(1451,1400652473420890154),(1452,1139547611231699122),(1453,1094504467595583658),(1454,3416411),(1455,2842967),(1456,1544785255830536218),(1457,12765664863547799822362),(1458,1139547611231748312),(1459,16980222128),(1460,106115489964192),(1461,139101174341792),(1462,26599578080260235488075790),(1463,73148203431966121018425546),(1464,15436333086),(1465,15704768542),(1466,1134992872366907451),(1467,8929061886975671803965),(1468,76171514204268464082493656),(1469,12885426223),(1470,1572928),(1471,135255433961638),(1472,19647110820264355939139598),(1473,80273610948654),(1474,1094503917571219657),(1475,16510574807),(1476,8265123215508995563547),(1477,135256239546578),(1478,11812544679),(1479,869297544702107818),(1480,136905708314808),(1481,9076640358562769608851),(1482,14564270256),(1483,1117015867252219950),(1484,15705309280),(1485,1135030266030686301),(1486,129206173802669),(1487,13872514559911175847992),(1488,1441897),(1489,1693450225035444280),(1490,1116994424628682904),(1491,11806208971939372072977),(1492,3039547),(1493,3383667),(1494,3039553),(1495,1441901),(1496,12416581801),(1497,1116998273120780461),(1498,864792845160382608),(1499,37783211921949166198521888),(1500,93696068076206599713513494),(1501,3039543),(1502,8191075032089131925651),(1503,102816753819802),(1504,66801195268999683409158331),(1505,2028404384168011861222355525255174),(1506,1693481561117065272),(1507,13872496542762679066649),(1508,9298275992726473170974),(1509,102816283836477),(1510,3088755),(1511,1933361),(1512,1860085060180271202),(1513,893033),(1514,9150639008432972570679),(1515,16711549097),(1516,13651153631026661179442),(1517,36573843362457421347078166),(1518,1116976274834137143),(1519,19647258443765338347929626),(1520,41875671909498103912483104102573924508),(1521,1116994970223206443),(1522,8523395679932774531207),(1523,16242229475),(1524,3121467),(1525,14020088509751603503133),(1526,129207784136843),(1527,74961665682618988334882871),(1528,11806461178466844147744),(1529,139103993348266),(1530,111834973429807369564209202),(1531,139102985822269),(1532,139104597401820),(1533,7084261359569871495198),(1534,1116999922856960055),(1535,11326598117525976858630),(1536,4464634531228745654297),(1537,1117027414004408500),(1538,309519768837001462063827255318),(1539,73146911988722182323912850),(1540,139100838338653),(1541,139104060407989),(1542,11585073225236054728730),(1543,1103514963975757970),(1544,869298094457880745),(1545,15839584457),(1546,1900593),(1547,1134992874514653275),(1548,122060489121946),(1549,8929066404872709161106),(1550,8302034738400118128790),(1551,1134973634403524686),(1552,10551929453568162258958),(1553,1139544860908855483),(1554,9150449786876590481433),(1555,119311374540951),(1556,8412728729038447247554),(1557,7084252354570109820987),(1558,8412710712439907877058),(1559,1117022465396867272),(1560,8412728726839155589314),(1561,9187505493132019597506),(1562,37783396492985340583673906),(1563,1026942225236975816),(1564,4464548965583463874585),(1565,13872496542762007986201),(1566,113643639274792352479641625),(1567,7084382990303103352984),(1568,9187586552975295127721),(1569,106115020226720),(1570,16712040679),(1571,74960522106096258303393944),(1572,76171514222288910174322900),(1573,8191075032088930558091),(1574,74961702850856956909060248),(1575,1094477526070542490),(1576,869297544030929050),(1577,139104060407869),(1578,9335110972568355045570),(1579,1013397337668722827),(1580,9039899997201130422428),(1581,1094498968359362743),(1582,869295894494970001),(1583,1108019114164330709),(1584,74357904041855093361516698),(1585,1013412731167121555),(1586,1107986124989735047),(1587,1121531563521802409),(1588,8154384215269987958920),(1589,1292586425544015904),(1590,29319845722898681519357974),(1591,986391685037899935),(1592,10551929440923711389721),(1593,16711999710),(1594,2842911),(1595,309504657042854804172140847118),(1596,1292599620488855608),(1597,1139544860908822701),(1598,37783212025546253091168285),(1599,11806479192865420607517),(1600,136905574113496),(1601,36574286084320138514333728),(1602,986391685037965471),(1603,8228067599425534058550),(1604,129757942915241),(1605,16711999664),(1606,869298094524833945),(1607,27808651491856696322809878),(1608,1121530463204991160),(1609,8412728726838417309849),(1610,113650833504966254321401888),(1611,113650833504966254321205273),(1612,104576031414278396255133725),(1613,134702725243050),(1614,10551803340134145040406),(1615,86441553801710807428620317),(1616,68916704768357243251392650),(1617,5756068777307792465944),(1618,12765709902292852490266),(1619,1562802403186245664),(1620,29319845736440270149648410),(1621,623996742166823858302160109778),(1622,900821639964467334),(1623,9076897096180008706231),(1624,986376289995956366),(1625,1139546511183241443),(1626,5866758253904959512715),(1627,71637525804319498481320090),(1628,16309272791),(1629,9187586567820447015093),(1630,16926990841650492131721238),(1631,1121502422503882798),(1632,11437445235497895346198),(1633,1544752266454679566),(1634,26599578134303431016497166),(1635,76473634947177533052436681),(1636,8966176068551893532811),(1637,8966176093294126874824),(1638,1139516820946157725),(1639,123709823385689),(1640,11806353092076122865689),(1641,75264303285685782591512770),(1642,8966176069101918019757),(1643,869297544769020057),(1644,1094504467595583690),(1645,1139516820946133145),(1646,138554170474709),(1647,1288114707726852118),(1648,1589839395724034140),(1649,1121531563521540265),(1650,73450914385104509913620614),(1651,309514329667067985549920043037),(1652,9076798002144061571207),(1653,129207784661197),(1654,1108019114164265138),(1655,1013416031648415897),(1656,67103352702715123545047175),(1657,123709958094937),(1658,106115490054313),(1659,1950088878576943126),(1660,609136020754362200886062153922),(1661,136904298954967),(1662,9076834013346746745000),(1663,9076667379610442604710),(1664,15839338695),(1665,1121529911972389045),(1666,851282596369686674),(1667,9187586567821520724149),(1668,74357498236005668575838402),(1669,106115422855328),(1670,15839273133),(1671,1121531563521925336),(1672,1441253589946695712),(1673,8412710713539151020189),(1674,1711502556964683868),(1675,12765561280205473407007),(1676,76171477328801312108347602),(1677,139103993274569),(1678,15839109291),(1679,9298280544713001599177),(1680,1058449279075721355),(1681,4908892835657731691631724427624587),(1682,11437373169657520209951),(1683,139104932946151),(1684,1697892797673570336),(1685,869297544366366874),(1686,9335079443521531822237),(1687,106114683740217),(1688,1558330689396105298),(1689,123709958037664),(1690,135804787269792),(1691,869297544366383261),(1692,15839133801),(1693,999887088878010507),(1694,1058448728380383386),(1695,36574286084320138514137113),(1696,16309346526),(1697,1292583676697788442),(1698,138554170474700),(1699,8296213655892576140887563882840074),(1700,1012672734756945604285477224482),(1701,16617195862012035563948715911994859530),(1702,1121529913382019285),(1703,98967590600750),(1704,75264155229773255257063456),(1705,133055739748507),(1706,127556235239568),(1707,5801318858520820594658659476439071),(1708,12953428128),(1709,1441249191900184608),(1710,8707408186728694349856),(1711,1139544311555875029),(1712,3039579),(1713,1108019110942253139),(1714,1108019665059864627),(1715,1108013067185733671),(1716,10551947485558790660121),(1717,10551785325185745502233),(1718,9076798001593969664135),(1719,616568497505077240885111349426),(1720,1139540462862344379),(1721,114859759342610675168288800),(1722,869298093987979421),(1723,9335160520411197120690),(1724,139103993299125),(1725,11806479192865622130720),(1726,1562797455048327190),(1727,299616249518986732073845473305),(1728,1711464623813394492),(1729,15772025005),(1730,1121502422705299632),(1731,309521584070549411513952870417),(1732,129757875806377),(1733,36573216146123571549315086),(1734,1108012517094400198),(1735,9076843046387410452648),(1736,74357866968201516813566098),(1737,9076838516946374041750),(1738,16980467888),(1739,269902968788159846498022473772),(1740,12617969311018800898073),(1741,849303339624973870246088081440),(1742,15503966391),(1743,9335115480016474423469),(1744,1121531563521540185),(1745,1000293334364091801536485982242),(1746,8191075032088662122631),(1747,15772483789),(1748,106115221422225),(1749,7626953570371634206016490371997718),(1751,9187528012779088347330),(1752,9187505488733838868674),(1753,10551929440373620023313),(1754,15570837649),(1755,106115221397649),(1756,1062978719844114637),(1757,40878426389162764427545368554938892482),(1758,74357498236005668777279682),(1759,74357461319992925010542761),(1760,9187505488733100589209),(1761,130307833028746),(1762,4243165518152600313935),(1763,842273747780214938),(1764,1135041812513849523),(1765,76473265980758765432438941),(1766,1139539913106604205),(1767,1139540462862213293),(1768,9187586561773535764633),(1769,11806479192865622065184),(1770,139104060407981),(1771,1139547610493149365),(1772,1112518865635172552),(1773,1103485275349622938),(1774,9335169527061300076717),(1775,1139547609687875765),(1776,73146948904729977818603690),(1777,8929070911221921120426),(1778,1108012517093924999),(1779,1139539913106366621),(1780,9335174032859950940329),(1781,16980467817),(1782,864788446711185552),(1783,14757656497436332810258),(1784,309514329630174497402702397472),(1785,1094478076094898330),(1786,135254494601427),(1787,1089990971155439762),(1788,9076843046385531363497),(1789,34760233285634986286137366),(1790,12618090910408166268950),(1791,309521584070535900715876286496),(1792,284753715345052483775252078606),(1793,8191178615430451511443),(1794,1562782060006162458),(1795,10551929440923711381518),(1796,8707408186728694153241),(1797,9335174032858675609781),(1798,1139547609687883957),(1799,76473745596118427655225504),(1800,16926990841650492131713038),(1801,1139544311153000629),(1802,8560316192426536009922),(1803,2332704912893443004169322554933273),(1804,1103488024195801248),(1805,15570837677),(1806,1135041812513890484),(1807,623997044508990752148120076468),(1808,16711925943),(1809,37783211944479808718872593),(1810,824246153117778006),(1811,12765561280206010277917),(1812,1121523865061097655),(1813,116009685147786),(1814,100062068129809),(1815,1058449279075696779),(1816,15704965174),(1817,37782510927659966457446429),(1818,4612122915974116933661),(1819,9150404751430072582169),(1820,100065222598710),(1821,873792346357121158),(1822,1094503917571096746),(1823,14020088505352482938909),(1824,309517654212968340240143351840),(1825,1058448728715903115),(1827,123615100291544634567647238),(1828,11806479223652350337056),(1829,114859759342597481028821024),(1830,117269494144196338226946082),(1831,37781330205425513064038426),(1832,8412728729037172129949),(1833,122105197422654854925770786),(1834,8191340772507713495199),(1835,986391685037899933),(1836,1490998),(1837,450647957474929413375727951926),(1838,819684821075894287),(1839,15436529718),(1840,1108019114164297941),(1841,1094503917571219669),(1842,1139544860908757171),(1843,15772262576),(1844,1013412731167154318),(1845,1585388571379564576),(1846,1058470171877130378),(1847,869298094323531929),(1848,106115020071065),(1849,869295895300276381),(1850,129207784284330),(1851,986391134678106271),(1852,869295894964723857),(1853,7121294495598012334134),(1854,103366643761299),(1855,15839240365),(1856,1855536378965327904),(1857,10551947455322220896270),(1858,5829873742162616893457),(1859,13651113095330338922551),(1860,4990044759108075033841701747089430),(1861,549704017281778184386895888535),(1862,9298023808193931870364),(1863,4990071992580751785762063203352722),(1864,873796744135131270),(1865,74357904041848494076903570),(1866,74357424408490929508499590),(1867,8043748777478558138458),(1868,9076838540037124964486),(1869,11806208973588706598929),(1870,968376734960574611),(1871,1139532216457084956),(1872,76473561110659443088392348),(1873,13651113095329265180727),(1874,135255299653752),(1875,11437499272096421175334),(1876,106115422945453),(1877,9076847545038497456278),(1878,19647258430258388293517350),(1879,96718677547955175890878481),(1880,986404327542382734),(1881,106114214731921),(1882,1089992620221554834),(1883,1121531562649469094),(1884,170157800514327138535910310766060564185122),(1885,1049448125859946630),(1886,16712040649),(1887,1008923974476701785),(1888,8191196629828961018006),(1889,837756402579128347),(1890,12987070831177165439005),(1891,3039585),(1892,26296202859679909463449614),(1893,284755528881373903497283764250),(1894,102264245854266),(1895,54408008332827574003646598),(1896,846779545692659851),(1897,999886538719502471),(1898,810742502202261534),(1899,8744815164959368052930),(1900,864790096045736000),(1901,8191196629278802469006),(1902,11812577451),(1903,105559626350609),(1904,123158188392512),(1905,36574286124867380446691360),(1906,864770299802542144),(1907,8191340768108123209875),(1908,74357461319992924943204486),(1909,9076892588182670459046),(1910,9076892588182737838246),(1911,105562780737600),(1912,102816753819818),(1913,1108012517094113351),(1914,76473487157030168680571050),(1915,73753441132047226266411154),(1916,123157785739322),(1917,1139539913509019818),(1918,657604719695413345),(1919,9150287705671201398812),(1920,9150566928848098377817),(1921,139103993397424),(1922,8191322730618527391891),(1923,67101249746864174485553286),(1924,981863890114265167),(1925,119856431898714),(1926,1116971880478941263),(1927,136354475409528),(1928,1135026963334570077),(1929,119853277724689),(1930,1135040155125456974),(1931,9298248963432396005392),(1932,8191201148272062488715),(1933,1139547611231781052),(1934,869297544769216672),(1935,6899802946929194852494),(1936,963849491604750415),(1937,117657408643158),(1938,74357940863269151316000832),(1939,1135028616763613340),(1940,76170628670473784838586524),(1941,1121502421899878560),(1942,1013432525933666450),(1943,824250551634026526),(1944,8670969634721742692491),(1945,129757942849705),(1946,134702725243019),(1947,810745250310135838),(1948,1139531114798727325),(1949,1139516821147680944),(1950,609139949984681907263683182770),(1951,136905036996784),(1952,136905037242544),(1953,8043744303020015943879),(1954,609122721168231740982466625682),(1955,616555801939071663091001532552),(1956,9187347846252058771629),(1957,711647912471945246),(1958,86871083065374),(1959,9187586540330844307622),(1960,136905708437673),(1961,9150422813659485626426),(1962,1121531562716496041),(1963,9150404799260976144438),(1964,1062978719843827884),(1965,1139539913509126316),(1966,123709554950303),(1967,12685017261),(1968,1121523865061171383),(1970,1117015867252736089),(1972,963853889651286094),(1973,9076901567341157327014),(1974,86867928399889),(1975,7121294485151041167390),(1976,626464157735231702525732356240),(1977,68917073752778312739192985),(1978,869293696008568862),(1979,1121532112605626447),(1980,846779546430816403),(1981,74357498204473872100819033),(1982,869294795721678902),(1983,75264672202539662455619765),(1984,7121262966551994310710),(1985,564568668182836499153134264473),(1986,65288783476248604570755208),(1987,76473598022154291630325941),(1989,1013431976714297489),(1990,1008925627905581208)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577049,get4 s2577049 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577049 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x110a0d4c0070351 0x104c2214dad974a 0x13c44684e458742 0x24227b3ca211ec7) (w 0x110a7c4c8a909e2 0x119c4464f8f8742 0x3e4e09683289f23 0x11bc7cac66b0275)) (q (w 0x1bba7ccc6671f2f 0xa2a7cdc6690cd6 0x17e613483530bf2 0x1aa27cec4890ae1) (w 0x60470146a99f22 0x3e7e10889029f23 0x287a60ec62b1839 0x3e4c00a4fa189e2))) (q (q (w 0x3e8e09181ee9f27 0x336403e82d5057d 0x8946664fa596b6 0x3e9e21d8794999b) (w 0x1dd27d4c2251ce5 0xd5c1c04fab86c2 0x3ebe3a687751f5b 0x217a7d8c3ef101d)) (q (w 0x29640058011002a 0x1a4677486909f67 0x2b94712863116a9 0x37f45124ae5801a) (w 0x16fa524ca491462 0x2a243b34e25895a 0x3ba636a86f09513 0x2bfe44b8aff0f0d)))) (q (q (q (w 0x22a7dac4a500ad 0xc347a44fb789b2 0x3ee607083de9e93 0x2e3c7ddc9fb07bd) (w 0x35c27dec3ff04da 0xc4c6084fbf8d92 0x2c460958b109823 0x114a7e0c6d50f31)) (q (w 0x1d4c4a187450502 0x13fc37d4fc38666 0x3f1e3ac8b869f8b 0x3f2636a873f12f9) (w 0x30c27e5c2db07b9 0x17a46bf4fcd8c26 0x1c6c52e4fcf82de 0x2aea7e8ca5914aa))) (q (q (w 0x5442f8b010e36 0x3f467e8800b0022 0x2c008801504b5 0xc9c4aa4fd38cce) (w 0x3f5e00a82549fab 0x39f41f0807b0345 0x3f6e0858dfc9fb3 0x3b9e0ce8ee707bd)) (q (w 0x3f763a885170e1d 0x2f9a7efcbe70d79 0x1d4c3894fe18502 0xf842058fd49fc7) (w 0xccc1ee4fe587c6 0x250c01c83809fcf 0x3f541c04fe98666 0x1e527f5c03904fe))))) (q (q (q (q (w 0x19142d74fed8e7e 0x3fbe2c18dfc8b5f 0x3fc61ac840d1da9 0xe127f9c5cb1fb1) (w 0x1d0a7fac0350066 0xe027fbc333064e 0x1aa43794ff981c2 0xe141408fd48d53)) (q (w 0x4e27fdc7570702 0x3d841c281510ac2 0x11147ea82a50532 0x3ff63a683df1b0a) (w 0x358e2dd8d630f0d 0x2b6e31e8adb101d 0x1a8c7ffce1f1ec1 0x400e34d86f2a003))) (q (q (w 0x1a6c5b850058626 0xffc76a83130de6 0x1d445c350078802 0x324470e8778970f) (w 0x40261dd87490d3e 0x402e1dc82450891 0xe5c2c1810f17b5 0x403618e836c97b7)) (q (w 0xddc7e98e1b0781 0x1a24347835d0536 0x15842b387791902 0x3f4a1bbc6970e96) (w 0xf7a2b0c3a5075e 0xf043bb45678812 0x10dc578880e9c37 0x4400a88d695e3)))) (q (q (q (w 0x235e475800b11d6 0x21a263dcc7b0f2d 0x294400a80110016 0x540058256a01f) (w 0x404e7e98744a023 0x256280ac62d1421 0x285c00a80110016 0x1dd43c686eea02f)) (q (w 0x1b943708a5ea033 0x243280ec0cf2037 0x76c555901f82da 0x408e370900ea043) (w 0x33c3708f771435 0x1e5436486eb0eea 0x1a5c6c74f778886 0x95c5f99022a04b))) (q (q (w 0x4400590279a9e 0x1cdc7e98273002a 0xc3467a8f770cda 0x1b846a74f778886) (w 0x3f4c8135029a01e 0x3a9400a80110016 0x104c20b82730eba 0x1b7480750279eee)) (q (w 0x3f4c12b882b17e6 0x40ae209841704e6 0x40b6334866b0dd9 0x105c209902f8016) (w 0x40b400850319eee 0x104c81387492056 0x409e8188f77082e 0x409c815d02d0029)))))) (q (q (q (q (q (w 0x3dde7bb8413082e 0x3ddc813c31317ad 0x1d1c39487749eef 0x407e0be901ea063) (w 0x1b5480786e1197d 0x3ddc1dd83b50d92 0x32fc7d386ee997f 0x1da67bb876b0ed2)) (q (w 0xf723b5c4ad191d 0x1b944154fa7880a 0x40d62028794a067 0x2c81bc6e5149d) (w 0x3ddc1dd83b52066 0x40cc81b8010a067 0x40ce7bb83b50776 0xed481990370029))) (q (q (w 0xeac8128f770776 0xed41dd8fd30ed2 0xeec1da8d4f1eee 0x42447247699eee) (w 0x34343b448e58232 0x1b945314769997e 0x3dde3708a38997f 0x4400a800b12c9)) (q (w 0x216c10a8018a067 0x40de00880150016 0x40e610a8211114d 0x7440e5806d0111) (w 0x5cc0be88f6a077 0x40fe0b78900a07b 0x2374492810b137d 0x236c08589a4a083)))) (q (q (q (w 0x814461504391ca 0x4400c50458402 0x40ce5219032a08f 0x4400a800b1055) (w 0x104c2225049949e 0x413600a8abaa097 0x1b9c827c6e11435 0x26d413d8a62a0a3)) (q (w 0x41563708a68a0a7 0x2c1a82bd051019d 0x6aa583c49d0942 0xdba82cc013002e) (w 0x1d4c67f505b8232 0x4176117844699ff 0x7ba77dc2b91df5 0x80c21a505f8066))) (q (q (w 0xd2c12f50618722 0x95a1a5c665051e 0x284a831c11f0252 0x419e4c590658dce) (w 0xd8479a8fb904a9 0xd741bf83810072 0x186a01cc3570f36 0x41a60e581c7010e)) (q (w 0x2e02835c6e51489 0x3a8a836c3030126 0x1b944c54ea389fe 0x8b42d38f5ca0df) (w 0x18f438c8da09ebb 0x19a43b94da18f0e 0x2a5c55a50718cda 0x11642328d18952f))))) (q (q (q (q (w 0x17a457f507388b6 0xefc80b4aff87f2 0xccc7f15075876e 0x41de18584469fc7) (w 0x76a702ce050b79 0x7c283cc17d0126 0x334283dc62b0466 0x17ac4124cd19036)) (q (w 0x35261f98d48a0fb 0x2a0e3b38a830865 0x20a2745ce8b03dd 0x41f283fc5ef0bd6) (w 0x131c3c1507d8bde 0xa140938384a103 0x9f6013827ca107 0x42161ca838d0f55))) (q (q (w 0x421e0c282271d15 0x41fa763cec70df9 0x17cc48550898f52 0x423605081daa117) (w 0x365a79ec31b1e79 0x60c625508f89ea 0x312e0bc879e8307 0x242a848c6971921)) (q (w 0x1304414509382da 0x1bc4366895ca12b 0x42662d3864ea12f 0x2b7284dc6c51889) (w 0x33b428f4add83ee 0x13c4512509d8e2e 0x2cbc5ae8d62a13f 0x180411f8acc9ac7)))) (q (q (q (w 0x1fae3f582b4a143 0xf4c851cafd03bd 0x429e7918a24a14b 0x1bca854c39106d9) (w 0x4543cf50ab8d32 0x1246248881ea15b 0x17429b80c50042 0x76431e87870992)) (q (w 0x22640db81b503b6 0x201c3e687af10b2 0x5b42f983d1101a 0x427c45f402187de) (w 0x42be34d8f02a13f 0x1bca5e2c7191789 0x324c32750b1894a 0x42d663a8c98a167))) (q (q (w 0x389a679ccf31905 0x37043bc50b78bca 0x42e61df86d30d46 0x175285dc2390c9d) (w 0x1a8437950bd8c4e 0x430638c8bf8a17f 0x3032861c7290f2d 0x33ba862c813100e)) (q (w 0x8ac4d650c78766 0x43263738a0e935b 0x1b2c6224987930e 0x2e5426a8472a197) (w 0x1c6474350cd8de2 0x2d5e5ab836aa19f 0x195c7d286eb1b1d 0xe5413b836aa1a3))))))) (q (q (q (q (q (q (w 0xe560ba8c4a84ef 0x360a625c1112159 0x2a5480650ad861a 0x4356619864ca1a7) (w 0x435286bcacd0bfa 0x94a309c64b0c26 0x252286ac7a50fc2 0x22243b28763092e)) (q (w 0x3e9437849499756 0x3ab41768b569f4b 0xbd456084329d5b 0x195c2e34ac185e2) (w 0x94c38f86fca1b3 0x1e9a38fc86104be 0x1e5a86dc09d0132 0x410c49750dd8e5e))) (q (q (w 0x43362a090cca1bf 0x3bde38a80e91ded 0x43863a98ab70701 0x1afa683c74d1a0d) (w 0x36ba871c2d505c2 0x1b5e37886f30dae 0x25726d7cb2f1b01 0xc8a872c315061e)) (q (w 0xc8e1e983cf01a6 0x439e1ae83590f29 0x2b2a329c6530e01 0xcac6bb50e9854a) (w 0x2b2a6bbc7570cae 0xb746ca50eb8d36 0x43be17e8d94a1db 0x372a878c6d51889)))) (q (q (q (w 0x16a47144dcb9826 0xdfa879c3b10d3a 0x2aaa87ac35306b2 0x265c58150f78142) (w 0x43ee121864aa1f3 0x20287ec0fb0841 0x41c266805f05a6 0x6dc1e987890206)) (q (w 0x1f3c3d88b2f193a 0xfbc42e88550fb2 0x1a5c67e405f82da 0x2472040c74d0756) (w 0xb4e48c81078e36 0xc0c4848e351441 0x13360678b7d0dce 0x1f3e53486df143d))) (q (q (w 0x287287fc3930869 0x2792880ca670dbe 0x23fa881c9d70dbe 0x15f47d051058726) (w 0x2882884c4cd220f 0x1b9c50f510b8dce 0x2ffe5ff8324a21b 0x443e53885e31479)) (q (w 0x18ca888c02f02c1 0xe4c5d151138a9a 0x44562f18c6a9747 0x3db25f8c30317e1) (w 0x445e40987d11842 0x25c88b8bf11dbd 0x3ae2716cfa11c5a 0x2b54279838b071e))))) (q (q (q (q (w 0x33a75cc1191702 0x8840fb8e2d9c5a 0x13fc37f5119a212 0x447604a8a1ea237) (w 0xe14157827505f5 0xf940b3810107c2 0x1f6421b81db03ba 0x1fce3cd881b0fe6)) (q (w 0x2b5401486e508fd 0x1d8438d878101a2 0x1f7c3498837105a 0x1b74434402988be) (w 0xa288fc82b01a3 0x13d43798a1513da 0x18f42f785eb09e2 0x1fcc421885d1126))) (q (q (w 0x3db42db80cf0606 0x448604b80ce8053 0xa676f91130052 0x3e82891c3030fe5) (w 0x406a014cf670052 0xa1416a82e11fbe 0x49c63283850632 0x3e86067879b1fd2)) (q (w 0x10dc724839b1b45 0x351c3e888130872 0x41f47d0896100b6 0x27d44af8a3d20fe) (w 0xbf43cd8b931466 0xb547f2405b8bc6 0x19e437e49f58632 0x40438d8555109e)))) (q (q (q (w 0xdfc1c28a1d0636 0x21ac4fa82991286 0x285c50a89ed20fa 0x13d402d8191143e) (w 0x2204449863d09e2 0x24c3f9884310ba 0x3db406782fd0f36 0xa676f8f670052)) (q (w 0xa202dc06908b9 0x44241109119220e 0x1e0431e4da383ee 0x214c3c0c765086a) (w 0x1f543e88a811026 0x204c44487809dbf 0x1e064018b0b10b2 0x18bc4548b9b19cd))) (q (q (w 0x339e46881f70442 0x37fc64187230649 0xf7c00283e50ff2 0x184011831b01a6) (w 0x20ec82d836d02ce 0x339c45581191842 0x22cc1c98edf0f02 0x22b445c81f70792)) (q (w 0x1fe62be88b711a2 0x22c645e86e71161 0x1fe44674da39b46 0x405a7b6d1190ff3) (w 0x1a4c6aa4fa189e2 0x10e440b8a810ece 0xe240fb80cf0606 0x4412a83869aab)))))) (q (q (q (q (q (w 0x3f5413980150016 0x27d43794fdf8f36 0x15f46aa49f58d26 0x442616c81ce9aab) (w 0x76c0b391199fca 0x24c21c88130fa2 0x3ecc20580cf0606 0x7dc6aa8a59127e)) (q (w 0x446252cc24b0712 0x44544ed51198816 0x44640b3819103b6 0x3b642be80cf0126) (w 0x278449389eb13d2 0x29660fb824b14b2 0x133288ad1070c79 0x206c5d389e90afa))) (q (q (w 0x2e6c067911510ba 0x7dc52c82210c5e 0xe8c1d681530712 0x444a266cda31eda) (w 0x339c12591190322 0x233c45b8fdf0afa 0xeb41d184cd118e 0xe240a781531eda)) (q (w 0x6cc21a44cd9b46 0x2164409883b0c7a 0x6ce4018b0b0f5e 0xf7c1f182d70851) (w 0x2a044098c9494b3 0x32560ec87d50fa2 0x339e58e84e11841 0x30842aa84eb13ad)))) (q (q (q (w 0x217442987d9163a 0x15f42f981190c7a 0x27ac4f48903133a 0x36bc42a4da3924e) (w 0xfe471a863d05fa 0x36be2be88ff0be6 0x3db63d187c702fd 0x1e0482d82f903b9)) (q (w 0x1e061c981191dbe 0x38ca6d7c57d1b5e 0x36bc49188f70726 0x2845c051258afa) (w 0x296419f8a211ca6 0x5a413c831b0f4e 0x416c1b6816702d6 0xe4c08c81b3192a))) (q (q (w 0x26dc4bb891d1282 0x15f48928a0b14b6 0x20ec0b490daa24f 0x217472987d91842) (w 0x38d4719863d0716 0x28450f51298be6 0x131c3c4512b9842 0x31fc1c58e53104a)) (q (w 0x1f445978813086e 0x15ec2bb912b0fa6 0x24fc2f983f92252 0x25cc538891b136a) (w 0x33c8938a0714ae 0x8a411a81f71b46 0x40466f4a07899a 0x44b6373890899bf))))) (q (q (q (q (w 0x294c5e1512f819e 0x13dc228871312de 0x154c04c809d02d2 0x4041b081dd03b2) (w 0x1e6c1c08a5907be 0x10a47178850a263 0x21463cd826718ca 0x299c4288d831fa9)) (q (w 0x2e4c199832714aa 0xaf449d48518f36 0xf8c8988127104e 0x1e6c5c988510702) (w 0x280c3d38e5290a3 0xe04199896f14a6 0x26404e81010226 0x280e3cd81db03b2))) (q (q (w 0x24f40cf8fe9104d 0x21440b38a032226 0x2c74597880f0dc2 0x217442988550fb2) (w 0xbf418082ff0732 0xfe471a8e330c7a 0x1e6c5c9912f0be6 0xf82428c57d019e)) (q (w 0x38be1718a0385b6 0x12e431951138de2 0xaf41f08429173a 0x44ce88580cea263) (w 0xaf482a485190a2 0xe041f1812704aa 0x28243cd8b9306fe 0xe141428cbea26b)))) (q (q (q (w 0x415289bc79b024e 0xc9c89b885f2262 0x1e6c5c9854d226a 0x8d41148851019e) (w 0x358c3e9505583ee 0x4040cf81d9147a 0x250c7f4838104aa 0x59c504879b0666)) (q (w 0x204c6ad80bca263 0x217c3e8807300da 0x4040a6812703b2 0x59c114893f03ee) (w 0x1b0c36e8a689ab7 0xa142e88a6317ce 0x76a89ac85f0346 0x206c3ec843705e6))) (q (q (w 0x28f427f8897109a 0xe141ed9135033e 0x44c45368d5b0702 0x17cc1fc905502ce) (w 0x2144538891b127e 0x8a411a81f7019e 0x3c926adc79b1726 0xf942a9880f09ee)) (q (w 0x29641ef810106c2 0x3c964f5879b0702 0x1ab414b867121a9 0x1bf43b083fd07f6) (w 0x1c6c4078beb0eca 0x277c18d833313ce 0x2cbc4298bab129e 0x18f442b8a8110aa)))))))) (q (q (q (q (q (q (q (w 0x337c79242978be6 0x1f643cd82970702 0x2cbc4298b1d10ba 0x17cc2be863d10aa) (w 0xfee4f489eb1206 0x7dc5038d5b124e 0xff62668229046a 0x15f4719912511f9)) (q (w 0xb6c6ae46718712 0x24646ff83e507c2 0x23f67198a590666 0x194415780650d65) (w 0x2adc7f389170f4e 0xb4c66a825f0666 0x1d941f2877f052a 0x10d421c8e490ece))) (q (q (w 0x215c40d886f1502 0xe243cd885d10a6 0xb1447c8911120a 0x26c27790888d67) (w 0x44c359863d1212 0x59c0ec81db022e 0xeb41d18fdf11fa 0x23e448988f70ce2)) (q (w 0x38cc76f89051222 0x276a338c57d0712 0x3f8c27b85cf112e 0x1d9438c871b13ce) (w 0x214c42b8af71502 0xa5c1d1863d14b2 0x249c4818da30be6 0xa5e2be83890ce2)))) (q (q (q (w 0xc6c338cbbf14b1 0x6cc64a836d02ce 0x27ac2be83890232 0xc3c88941b3923a) (w 0x97c86d89988d67 0x76c3b383f1052a 0x1f6454084350872 0x282c42e88571036)) (q (w 0x1dfe162897714b6 0x26c3498c7903b5 0x20a43d4830f0de6 0x17b42f88a2109de) (w 0x45c089877f0c7a 0x3f7c3598167192a 0x6cc4db83ad0746 0x29744bb891d1282))) (q (q (w 0xa5c5058a5b13d6 0x2e5a089c3890afa 0x6ce2a689b52256 0xa5e3c486c50961) (w 0x6cc1d683a31f66 0x204c40a87d1165e 0x31fc2f983f91c66 0x27a4538891b127e)) (q (w 0xff41c4814f0226 0x7dc26682350452 0xff637380ce8367 0x76a258c093019d) (w 0x6cc83344cd94e6 0x1c8402e80f28367 0x2edc0db81b50e46 0x31fc40a87cb07f2))))) (q (q (q (q (w 0x3ce17980ce80bb 0x39645a887219842 0x1dfe3cd87770aea 0x1c8639086a30b65) (w 0x10dc31e85750ef2 0x228c450881b10b2 0x1e6c3bf87190f0e 0x5fc3e488388eff)) (q (w 0x33023e5c0d50a16 0x20740bf847f01a6 0x198c4148b370f92 0x10dc40a8b2f0f0a) (w 0x13ac012888301e6 0x20fc2ab857b089a 0x308441d80610f96 0x178c72c81190716))) (q (q (w 0x2c743bf85ef0bd6 0x22f23e4c75d1616 0x38e461080b109c6 0x1f243e5c813086e) (w 0x2cbc3cd8da08f93 0x21be3e888530fa6 0x220c450cbaf0f09 0x20fc2aa8451091a)) (q (w 0x4642f585ef05fa 0x1134228855691fb 0x97c34b8968889b 0x11346cb907d0dba) (w 0x1c643c28663059e 0x15d42bd87770ef2 0x396408c838b11fa 0xa4443785ef0bd6)))) (q (q (q (w 0x2cbc58b8813086e 0x1f243e987d50fa2 0xdc23e4c75d0f36 0x1f1c3d18251049a) (w 0x184012850302fe 0x20ec41f844d0aaa 0x2c7472c81191842 0x1bfa3d1c7cb1616)) (q (w 0x1f1c0bf850301a6 0x2cbc3c286631046 0x1840798437102a 0x464610883b089a) (w 0x5fe58e8bab1cb2 0x5fc4098721086d 0x15ec3bb87790e32 0x17ac2f187a30aea))) (q (q (w 0x1f243cd877f0bde 0xac33d847e82ff 0x1be459b8371103a 0x137c24688a10cca) (w 0x17ac2f7883f0aaa 0x1c8608c844d05fa 0x1eac35682510df9 0x198c167907f1b2e)) (q (w 0x15ec3bb87190f0a 0xe2c22687210aea 0x10dc72c82910232 0x2c5c40985ef0bd6) (w 0x21bc43d8b2f15da 0x5fc3e987d50fa2 0x3db20bfc79b0f92 0x184126802301a6)))))) (q (q (q (q (q (w 0x20ec82d836d089a 0x178c72c81191842 0x1f445858b1d0efe 0x5fe0bf84351026) (w 0x2ffa177c2ef019d 0x33a356c25101a6 0x102c0bf47218606 0xf241ef83e5080e)) (q (w 0x409480d47a3835a 0x1d0c3e4c7090f8f 0x73c0aa80fd0eee 0xf8415c82d9019e) (w 0xf240bf82670816 0x8d43d181ad0f36 0x1764319417f83ee 0x1ddc03885a10a42))) (q (q (w 0xcbc1ab832d039e 0x9b420387cb81f6 0x1e8c3cd854d02fe 0x7dc0d98221046a) (w 0x208e351877882ff 0x28cc3ed48a18f36 0x1c423f85d9105a 0x1234015867b09ee)) (q (w 0x15542a981cf09be 0x934450857502aa 0x1f545768b1706e2 0x46411a81f71842) (w 0x88411a9121051a 0x1e6c5c889550636 0x1c62ba8e808057 0x23f661088a10fa2)))) (q (q (q (w 0xac4b4c5b70c65 0xae0d982210a9a 0x178c4608a331d71 0x18f4126848d0bd6) (w 0x214c1b8844d0aaa 0x1f543e88aed162e 0xaa4bbc1191842 0x6cc3cd854d0f96)) (q (w 0xfcc1fb8221046a 0x1f2419d402b87ca 0x73c0aa80f70eee 0x99c15c82d9019e) (w 0x1e8c3cd802b04da 0xf840fb81b3046a 0x38c2015c17f07ca 0xac72c40f78572))) (q (q (w 0x178c39088c08057 0x1f44409886f086e 0x18f427a907e82ff 0x22843d585750f47) (w 0x28cc4af800b051a 0x2e441e48af51182 0x4272146c1910f36 0x13fc4508abb1fa6)) (q (w 0x178c31e85bb0aea 0x59c3cd854d051a 0x406a146c1910312 0xb5415c80cf1e82) (w 0xfdc1f9828d05b6 0x2d740c883dd02fe 0x11343e888530fa6 0x59c41d87d5162e))))) (q (q (q (q (w 0xbc4067417f8232 0x41fc8408828851b 0x1c943e4c57b0aee 0x1eac44287a30aee) (w 0x2a6a392c8c11466 0x15dc44187830cc6 0x329431e84c10af6 0x10dc1fb87250bc6)) (q (w 0x934147838b051a 0xcec1b8836d0dee 0x6243ae817f0636 0x1f4c5978b5d0322) (w 0x1f44429881315da 0x20ec3ea8b17089a 0x2bd20bfc11902ce 0x178c23a808d007e))) (q (q (w 0x55c31e855512ee 0x9d4146857502a2 0xc6c1ab83710eee 0x64411a879b0792) (w 0x1f5458b8aed0232 0x59c41d87d110a6 0xc1c21c472583ee 0x1f243d147cb871e)) (q (w 0x28cc4af87cb0f56 0x1abc6cb48859182 0x15ec2bb86630d5f 0x329431e87830982) (w 0x1c646b988850bc6 0x64411a872506ca 0x2cbc5ae81bb0372 0x1f4442988130fa6)))) (q (q (q (w 0x20ec3ea8b17089a 0xcfc08c81f702ce 0x6ec11a81f702fe 0x1e0c27c86ae82ff) (w 0x2d745978ca50b76 0x7643e984f309ea 0x1b9406743658bc6 0xd941fb886e8d5f)) (q (w 0x39621b2c5e303b2 0xae0d9802b02fe 0x2dca0bfc6e11275 0x1b8406747258572) (w 0x8840158920910b 0x464590883a8057 0x16ec2a7863c9143 0x2bdc42c81d912bf))) (q (q (w 0x10e440988190fa2 0x22cc4d385e30e42 0x25de0b3831b1142 0x10e207bc0f70b65) (w 0x2bb4409905b051a 0x3dc41d87d50fa2 0x6ec0b3897707ba 0x1e82146c1f70322)) (q (w 0x10d42d988130232 0x2223d0c3e50816 0xb64037895508de 0xc6c3d083e1039e) (w 0x34c4b48f6c85b3 0x1134011883b00c2 0x2c2c58e8c2120b6 0x94440981190fa2))))))) (q (q (q (q (q (q (w 0x102c3d084350b66 0xa3416c83df07ca 0x6b40fb83c90a9a 0x21644af836c81a7) (w 0x204c40c8b0b15ee 0xf74390831b0872 0x64449885e30e4a 0xf82128c40b02ce)) (q (w 0x3b5420582512212 0x54c06988ab1246 0xac1c483b7077e 0x8d411081b303ee) (w 0xac11a8f668057 0xa143728a368057 0x25840938385019e 0xd92069c79b1726))) (q (q (w 0x15ec2798a531106 0x113c27c84ff0a9e 0xfcc65285bb0c7a 0x1f444378b5d10a6) (w 0x54e2f1875d0fa6 0x9460b384b103b5 0x59c1d8815301a5 0x7dc45882510666)) (q (w 0x204438c836481a7 0x1ddc00c8af50896 0xe040808151024e 0x59c0c6819101a6) (w 0x2e4c11a81f70792 0x406a069c79b0762 0x3f9406782b9050a 0x49c632800b070a)))) (q (q (q (w 0x44647ea41538f36 0x5440aa8385053e 0xec45c887770eea 0x446400541558f36) (w 0x73a128c79b18ca 0x3f52037c3e100de 0x1bc205828d8d46 0x38a4128825905b3)) (q (w 0x3fdc70e846501fa 0x2e44199832702aa 0xd963cd83b11726 0x38a414f80111d9d) (w 0x101c2058151024e 0xf8c1ef838106fe 0x2e4c5c880d306ca 0xac3cd81b30762))) (q (q (w 0x49c797838481a7 0x1e6c5c9818d104e 0x102c3518ed486cb 0x38a4128882700de) (w 0x5547fb8e1d01fa 0x2e441108333064e 0x1be3cd83b11726 0x3b54225c29f1c51)) (q (w 0xdfc203840b02a2 0xd9403783df0702 0xec4110879b01a6 0x2992037c1b30056) (w 0xe1406782850dca 0x2e4c0c68b01024e 0x2b52069c79b0762 0xb6458043658126))))) (q (q (q (q (w 0x387407e8e2904a2 0xccc19381551fee 0x1e6c1d88b931722 0x544225897882ab) (w 0xe041bf84070816 0x1bc069815507be 0x6cc3cd802b0762 0x1be16a86d68057)) (q (w 0x1dfa069c3f91211 0xb6c68e415590de 0xb6618a8bd684a3 0x13b43bb8d971a29) (w 0x15d42bd85770dbe 0x113431e89111212 0x2c5c42983f907ee 0x1f543e8886f165e))) (q (q (w 0x1e6c08c883b0fa6 0x113e16e86d68897 0xfdc33187ab0f91 0x1f4c597886f0f06) (w 0x18f42ba87770e32 0xfde3cd87d110a6 0xfdc576838f06d9 0x221448b43f78faa)) (q (w 0x1e922a7c2b909f3 0x1c645db838f0716 0x2742ba879f0eee 0x1e6c16280cf2252) (w 0xb161fc886f1842 0x2d4442e82ef19ed 0xd5c3bb85750c7a 0x33a177c79b0636)))) (q (q (q (w 0x1dfe61087218142 0xc6c08c83f307ee 0x1dfa3d0c8f9120a 0x24243d0877f90de) (w 0x255c50a82c48f43 0x308406780a113da 0x5a44378155058b 0x112c3d083f902d6)) (q (w 0x26c04f8f6c8f43 0x20041c583f68137 0xc6c061809b03ba 0x4641e48a590676) (w 0x20fa061c8f9120a 0x18f406a8853163a 0x1ddc61085750136 0x1e6c18d835707ee))) (q (q (w 0x1dfa04dc33f0232 0x30c04d83df07ca 0xf2448288f91212 0x21bc162409b8896) (w 0x3cc5a840c387f2 0xf7c1b087770aea 0x3084061815505de 0xfe40b5816910de)) (q (w 0x4643cd844b0136 0x1b8c6a889ae8137 0x23fc1fc85f31346 0x25542a783e08187) (w 0x31fc21a891307ca 0x4641b68b0b1026 0xb746c040f38636 0x2cbc2d980f707c2)))))) (q (q (q (q (q (w 0x5561fc8c7f102a 0x1de438c85751c45 0x2862162c79b0eea 0x33c177c6e51aa2) (w 0x44bc0fb83fd07f2 0xbbe37382ee87ef 0x33a225c6971431 0x18bc486454f85de)) (q (w 0x1dfe60b85f311ee 0x1f2617182dd1e81 0x204676487211441 0x153a441cc6b1841) (w 0x7dc89783f90be6 0xd840a887768a9f 0x1e6c52c83df0702 0x153c89949058762))) (q (q (w 0xae5be81b30056 0x419a0d9c30306c9 0x1c46e8402b8056 0x17cc61086970fa2) (w 0x1b9448489a31432 0x25c885879b0dce 0x90411b81f7019e 0x8ac1208f4d0456)) (q (w 0xd962be863c80e3 0x22f442985f32229 0x1b9c3e889091442 0x25c71c895f9842) (w 0x18f42be88ce92ef 0x17cc7b34999a22a 0x33a503c9991f12 0x90411b81f712ee)))) (q (q (q (w 0x8ac49080710456 0x25de2f98f8880e3 0x3744146cf490519 0x264416a8c509417) (w 0x296e79a80109323 0x282e31e85751415 0x1dd40a8829f0709 0xf943c38719114a)) (q (w 0x26447ea8c651ffa 0xea45c88b930456 0x44840ed4a5d8f36 0x1f645978a5d02ce) (w 0x7dc505885d10aa 0xea45c8822b0482 0x90411b89770f36 0x25624bbc2411ece))) (q (q (w 0xa7c52d8a0b87fa 0x5440938dd1114a 0x25dc1c0837f1692 0x1c41d48b911726) (w 0x28624bbc02b0f36 0x33c52ec6e70dca 0x59c4c88ffb1537 0x12c40ee81db0202)) (q (w 0x34243718a4e8963 0x11ac33489fd142e 0x12c445849fd8cce 0x281c42e87d913fa) (w 0x3f4a258c79b0a9a 0x427412a8cc91f86 0x293e3cd837f20e6 0x21743ec912103b9))))) (q (q (q (q (w 0x1e6c1c08101140e 0x2aee0b78c6c956f 0x8dc0fb89770961 0xac03883a90482) (w 0x2bd61938f7492ef 0xf7c1ee81271c75 0x24ac2218af50702 0x2e4c1158977200e)) (q (w 0xac038879b0752 0x1c24848402ba0ce 0x19643cd87c72036 0xae4067879b0f8e) (w 0x23f472c47c784ce 0x255406788fd8126 0x1f1c3cd8b91065e 0x15d44418e5892ef))) (q (q (w 0x23f44aa83570eee 0x220e3cd8b910126 0x354126867b0705 0x11342aa8091011e) (w 0x308441d8371107e 0x1f644028b1d0f96 0x46442e88531036 0x23e2ba8e590c7a)) (q (w 0x23c3bb85471b91 0xc6c3cd89771106 0x3bbc45885dd0f8e 0x7040de83e103ee) (w 0x287a047c02b0496 0x23c71643838afa 0x13cc40f444d83ee 0x15f41c987fc8f8f)))) (q (q (q (w 0x27ac4db8a710232 0x23c22687f88f97 0x26c19787a0811f 0x26e11a81f716fa) (w 0x26c061c0c31339 0x16dc2ee823503ee 0x23c11a861f0b8a 0x443204dd1330056)) (q (w 0x8d46d180cf224a 0xc6c04d87cb011e 0x23e0fb802b0bba 0x26e6d18daf019d) (w 0x187a047c08f1241 0xf7a226c2210c5e 0x2df23d0c1c1037a 0x23463482fd16a2))) (q (q (w 0x18f442e87d91842 0x7dc06185dd03ee 0x15040ab86252266 0x92c3cd87770aea) (w 0x9b41ef8c5907ca 0x1e8430f85c514b2 0x30e015844d011e 0x26c0abc3fd143d)) (q (w 0x29c489380ce8137 0x7dc0618da30136 0xac226808f0f42 0x2f241c98bb68137) (w 0x249c49183f7127e 0x1c4c04d893d1282 0xf7c13683e518b2 0x187c2e085c514b2))))))))) (q (q (q (q (q (q (q (q (w 0x1e6c0fb808f0f42 0x23e015844d0bba 0x2c44638edd12a9 0x2c2c409843905fa) (w 0xc6c08c8ec906da 0x7040de83e101ee 0x11340fb824b1dde 0xefc1db83890056)) (q (w 0x1c844eb409b811e 0x2c618d80f31d92 0x2c44ce815511fd 0x2c440889b68163) (w 0x26c11a861f0b8a 0xac2ee81f70636 0x23c1df83b70712 0x29642e2861e8137))) (q (q (w 0xac1db809b0f42 0xaa42fd409b811e 0x23c04d83510786 0x187c2e286708137) (w 0x2a045d140b18f42 0x24fc2be863d10ae 0x1c9476a83bf0542 0x7dc0e081bd07c2)) (q (w 0x24fa061c9270bba 0x23dc719857d07ee 0x250449389230186 0xe2405883510136) (w 0x11342ee81f7011e 0x151c7fb408f8056 0x24c89189e48137 0x18f442e88b10dc2)))) (q (q (q (w 0xa7c7ea82b9019e 0x1dd42ba8151070a 0x1d741d88ea50eee 0x26c2ee879b03ee) (w 0x7041f08235011e 0x233a061c02b037a 0x22c2079c57d220e 0xac22681f70052)) (q (w 0x8d40798235011e 0x3ecc15c87ce81e7 0x3c5c55140f7864e 0x3dc2be8d550c7a) (w 0xf8411a85dd03ee 0xe2401581bd0382 0x30c19980f3075a 0xae488140f7811e))) (q (q (w 0xf8419380f71db2 0xeb401581bd0382 0x30e04780c301e6 0x30c899854f16f9) (w 0x3de6ad83fa81e7 0x30c125808f03ee 0x556079802b089a 0x31fc40a8b2f052d)) (q (w 0x27a4538891b07f2 0x53c1d681131f66 0x17740fb81550712 0x30c125808f064e) (w 0x30e079802b089a 0x92c2e2890501ed 0x30c3d080b10c3e 0x23c015844d03ee))))) (q (q (q (q (w 0xac2268920811f 0x2e44146408f811e 0x2c61d4879b0eea 0x12c48038af50885) (w 0x11340fb809b0162 0xea401582370482 0x1dda04dc08f00e2 0x2adc3cd8b310f6e)) (q (w 0xdfc1ef8151200e 0x17144c8809b0702 0x904038861f0752 0x1e6c0fb808f046e) (w 0x4242015c02b089a 0xac833407186ae 0x18f42f18f128057 0x150425085ac811f))) (q (q (w 0x236a04dc7770eea 0x237a058cbdd1c6e 0x23ba061cbdd184a 0x2a22079c8e30dbe) (w 0x43c46a40f78bc6 0x238a0aac54d2086 0x150c7fb41c18dce 0xa3634b90911c52)) (q (w 0xebc80b82b91fc9 0x41443728a19051a 0x33214bc191064e 0x28742f186e10dca) (w 0xfde4f689571422 0x2840ee43fb8dce 0x2882258c10b089b 0x153e06786e707ee)))) (q (q (q (w 0x40422fdc79b108d 0x1dda30fc2730022 0x18963cd8737076e 0x31aa338c79b20e1) (w 0x68a392cc9f0bca 0x279a3d0c0150022 0xc3c77447b796c6 0x1f3e36987988f97)) (q (w 0x1a843fccd2d08e6 0x1e6c3bb8e290e6a 0x20460498ec88ffb 0x21643b28c090c79) (w 0x211e40b88191502 0x206c3f98389174d 0x1b2446547f38606 0x1b84364893a9107))) (q (q (w 0x15f41c98d5c91fb 0xeb41d18fde920b 0x26462068fca92ef 0x2a2620480390f29) (w 0x25de3cd89770701 0x3b8a551c5e51575 0x1e543cc87190bba 0x24ec79b8d94956f)) (q (w 0x161c3e34abb8dc2 0x76c31e817b0b0a 0x45408887d110b2 0x2fc483688131032) (w 0x349c50c47c78126 0x2bd637390510dca 0x3782580cb191841 0x39f2590c26d05b6)))))) (q (q (q (q (q (w 0x2e5e19d800f0586 0xf7a5d1cfbb07b9 0x1bba5d7c7990b8a 0x2f763518bc9862a) (w 0x1af25f5ca552099 0x33a5ffcfd30c3e 0x30960158c0995ea 0x280a2bcc40d0af1)) (q (w 0x1b248284a03881a 0x31a668e83e098b3 0x25f416a87350dad 0x3f02635c40d07c2) (w 0x42e45ee4c6d881a 0x17146364c798f36 0x16a45944c6b98d6 0x31a264acddf0c4a))) (q (q (w 0x3e22634c40d1406 0x33a4ccc9990bca 0xe4c4594cc198b2 0x2ba45f84cc9919e) (w 0x287c50888bd1332 0x36fc6174ae99346 0x2554384846708c6 0x151c1ab87410c3a)) (q (w 0x2cec1ef87990f2a 0xc0c6644cdf8f36 0x337c1f28437086a 0x3c244cc885d1036) (w 0x33c2a68cc115d2 0x8a48328c691dde 0x7dc319822103c6 0x3094067802b0a9a)))) (q (q (q (w 0x1f435c82c298d3 0x1e644438a030bb2 0x103c0c8879707be 0x3082443cf390c16) (w 0xc545d04cdf8142 0x1bcc66f8f369743 0x1f4454087670d26 0xe4c21a8813102e)) (q (w 0x15f46ae4cdf8afa 0x268c4828a1e9a2b 0x33c66081f70dce 0xb0a482c0cf16f6) (w 0xf745a786c91322 0x204c21a83e5175e 0x2004610831b0fa2 0x26a459980a10232))) (q (q (w 0x241449989dd1426 0x7dc6128c690c5e 0x370a482c0cf0056 0x303c2ec807d0d72) (w 0x6443cb90c30f32 0x303e79c860b081e 0x44634c25506fd 0x31647f64d278016)) (q (w 0xc9c19980cf1aab 0x28626adc79b0702 0x27f437386e51ff6 0x356c2068d738f36) (w 0x3fb26adc0cf0a9a 0xf7c4aa83331406 0x187458a4a039676 0x280a6d0c46f08e2))))) (q (q (q (q (w 0xe8c7ef8da3881a 0x7946d08d5b075a 0x1534319822103c6 0x356e61289050056) (w 0x17146d7cc590f31 0xccc1938d549b7f 0x35560678dbf07be 0x42ba6e1c6e712b1)) (q (w 0x405c50c8dc9862a 0x374637390510dca 0x388e2068de18812 0x92c01580cf1aaa) (w 0x18bc0158c25110e 0x280a482c9051ab6 0x99c6d14a039b7e 0x1c2c03783dc984b))) (q (q (w 0xc42b7853d0e86 0x5842528055001a 0x2b3c137826704da 0x1e6c319859b0eee) (w 0x4a477e89648063 0x6240dc86330062 0x92c0c8840b031a 0x152c07f403183c6)) (q (w 0xfe4177406f81b6 0x36e51089d71212 0x3f6419d87090d85 0x1bc20dcc3dd1cfa) (w 0x68c08f8161016e 0x6e45ce82e300f6 0x8d403781e30572 0x166c3bb905704da)))) (q (q (q (w 0xc40f1879b0c66 0x28443781da80df 0x24bc48583f90be6 0x28944ec8a0f145e) (w 0xc411a806f0c5a 0x24140fb816703c6 0x1b942254031819e 0x23442f188c080df)) (q (w 0x6e612883e080f7 0x429a128c0310816 0x1c2e125844b8c62 0x372128c90504a2) (w 0x4394378454b8a96 0xc4359825090df 0x1c6484d87828063 0x205450c8c81165e))) (q (q (w 0x22f42f18ba70dca 0x94680a8a2113ae 0x3441485250dad 0x6427784ed1a92) (w 0x22e445688c511a2 0x2e9c21a82fd0602 0x149613788130872 0x14943e881db1e95)) (q (w 0x59c0c681891dca 0x102c0dc80cf012e 0x33c31982510a4b 0x18b42928a0e8d67) (w 0x7dc11090650d66 0x5641c480cf120a 0x566482870b0062 0x76c0b38e2f10dd))))))) (q (q (q (q (q (q (w 0x28463f88130fa2 0x283c517892f1216 0x68a292c26d13b2 0x1ace05e807380e6) (w 0x7dc06786e701b5 0x7dc292862d1736 0x56411a8229019e 0xc648280310712)) (q (w 0xf8a06dc4071bb5 0x1ba0acc9550c3e 0x2b3c067806f87fa 0x6ec1f145258f36) (w 0xefc4aa861f07ba 0x166c3388525076e 0x149611080310c66 0x1494437c62d1e45))) (q (q (w 0x1c2c0679065120a 0x12242b74525920a 0x2408f80e90e17 0x255452c48ad8346) (w 0x296c45688951173 0x1ddc35186a10d2e 0x166c338879b159e 0xefc3d088b8912b)) (q (w 0x166c3388895076e 0x18b486446718c66 0x149411a82290ce2 0xc606789050062) (w 0x178c292c3930f8d 0x27b44ab8a15117a 0x24b44d189d7143e 0x1b9c31890151442)))) (q (q (q (w 0x19c60fb90a720ca 0x207a3e3c62d214d 0x5a40b5811509da 0x161c3e881db03ba) (w 0x31fc71988130b0a 0x28b4593890b0142 0x283c4d28a2f125e 0x27c4513895b13b2)) (q (w 0x274088805c82d3 0x204c3e881db03b2 0x24241c9816f18fe 0x275c50f89ed12ae) (w 0x4054510892d1346 0x5a43168b9b0dce 0x19c411a822920ce 0x24140fb81430062))) (q (q (w 0x24147914031819e 0x6f42bc831880bb 0x28643cc8f411bd2 0x1e6c82886e518b2) (w 0x92c1fe80cf081e 0xc402e859b0c62 0x14942ee8dae80bb 0x27b44ab8a15117a)) (q (w 0x24b44d189d7143e 0x2f143ca4169a02a 0xff40b445259596 0x33c20788870c66) (w 0x3c8a0b4c1f70496 0x241402e81690c62 0x17606790650062 0x325463c8c6b12b9))))) (q (q (q (q (w 0x5a63198a2913e6 0x374450c830f1e81 0x1894338c6e518b2 0x42d474146258b36) (w 0x187c3d083e2912b 0x5a437386248f43 0x17b441441698452 0x418c0b045ed8be2)) (q (w 0x3cd464d8363016e 0x2b9c7f686f121ce 0x2adc3cc87950aea 0x41443728c591432) (w 0x27bc50f862d03ee 0x287c1c98e231426 0x261c37389a313ae 0x33c018805d02d2))) (q (q (w 0x44441454031920a 0xa7c2cd858d01fa 0x1e6c567812b070a 0x1ff47fb405d8762) (w 0xa7c7ea840b00ba 0x2b3c1258777070a 0x18c4588859b0256 0x2e444828a0f13de)) (q (w 0x2de3cd80310762 0x92c3bb805d1fed 0x427c3188b110b36 0xc41d889050f36) (w 0x11543fe4169816e 0x17420785230ade 0x166c095824b0666 0x427c318862d1622)))) (q (q (q (w 0x2e4c48280b702d2 0x1e6c01883b11722 0x2de482898680bb 0x163434285230add) (w 0x152c0b080490516 0xccc3bb8385053e 0x2c442cd812b159e 0x17411a80b70c5a)) (q (w 0xc43cd83b11726 0xccc32b90e080bb 0xfcc06b832082d3 0x1c6c57886fd0df6) (w 0x28641298169143a 0xf2482886e50dc2 0x1fdc5108a1f06ce 0x161c2798b370fc2))) (q (q (w 0x2174440808f0b0a 0x288418185e30fe6 0x285445e9015125a 0x25c3168a1f13da) (w 0x33c09583fd0c62 0x3fb2047c0cf20ca 0x2864544879915ce 0x27bc82886e518b2)) (q (w 0x1b9c067862d0a97 0x7dc04780cf081e 0x18c4125805d0062 0x3a0a047cee1016e) (w 0x17c6451858d8fb2 0x2874579880f05e6 0x41443728a1902d2 0x24b44848a2107f2)))))) (q (q (q (q (q (w 0x2e6c3188a1f202a 0x4ac37386258c5a 0x2a242068dd08d0b 0x1ff64f78c590a96) (w 0x25da451c62d019e 0xff445148b99faa 0x17406781f70d0a 0x23c11a8031016e)) (q (w 0x4640d9403196fa 0xefc411405d87d2 0xbd41ea408f8f36 0x311449c40b786e2) (w 0x10da342c6e511fa 0x202440983d305da 0x2882411c7d30fa2 0x268c4de88bd00ba))) (q (q (w 0x228e4c386e700bb 0xdca462c6e71379 0x288450c82210efe 0x7dc37386e5125a) (w 0x228c4629065120b 0xf940d9495b83ee 0x268c45e87990232 0x182c4b2c6e718b2)) (q (w 0x27c6319824b134b 0xc40678af512b5 0x24242f982ee92b7 0x2dd44f9c6e71442) (w 0x3ba40774a5b918a 0x2bd452d4ab785fa 0x419411a80cf03ee 0x256e018895b019e)))) (q (q (q (w 0x7dc0e989f11145 0x445c5f848a3930e 0x25c49f88ab1266 0x41943738ae893e3) (w 0x7dc4f882210c5e 0x23fc55489a694b7 0x2cac110862f0606 0x26a44cd89231166)) (q (w 0x261c06788a314b6 0x3272451c95b0062 0xf9c4848ec31046 0x46446286e71212) (w 0xbfc3d585ec94b7 0x10dc31e839b0732 0x1f444098853086a 0xf9c0b684ef03b6))) (q (q (w 0x26d459588ff0142 0x267c4d489a31336 0x261c52d89ab128e 0x8d41148a7b128f) (w 0x33c0fb895b1146 0x26f2451cb7d0062 0x267e018895b87fa 0x25524d5c82303b5)) (q (w 0x1b4c25982811b3e 0xe047d787430c0e 0x5442d08dc1070a 0x1a5c8488e291996) (w 0x1b944f78a1921e6 0xec45c886e720a2 0x74c31981518f36 0x24122d0c8a3019e))))) (q (q (q (q (w 0x10747e0474395ea 0x28440b98908920b 0x267c2d0874294b7 0xc622d0d067019e) (w 0x19fc7814743854a 0xd5c7ac831906fe 0x1e5439f826904da 0xa0419e499f8f36)) (q (w 0x267c20e841b17fe 0xbdc1e9499f8f36 0xbdc7274ae9900e 0x5f44118aab05e6) (w 0x391c3d14af187d2 0x45c3e8885903b6 0x3abc0d988131032 0x195c4cf4af387d2))) (q (q (w 0x379c80b8f59075a 0x288462c860b1af2 0x92c04b88bd15e6 0x23140e9863303ee) (w 0x41443cd89fd1146 0x286450a895713da 0x1b9c50f857d0dca 0xc44c385a1019e)) (q (w 0xbcc17b8bde9147 0x3b0c1f3882303b6 0x1b9c45182351212 0x33c46281d303ee) (w 0x365450d48a38062 0x19943308760964f 0x33c45190649657 0x22f41818aa89147)))) (q (q (q (w 0x18bc11489091422 0x24b44de857d0442 0x261c06786e7143e 0x419445185a10062) (w 0xa643774221819e 0x8861108b7c8b43 0x3d645ff8fe10679 0x1b246f38d791136)) (q (w 0x21ec74348a38f36 0x19443e98719143a 0x40945568c81105e 0x23c4d190151432) (w 0x1e6c37390510dca 0x20be31880970b36 0xa7c2b7803d1d75 0x2b3c3bb838501d6))) (q (q (w 0x20bc09583b11622 0x3ae067879b0b36 0x22f45f88a731559 0x25c4d18a1f202a) (w 0x267a417c6e70c62 0x1e645d38ae70712 0x1f441f28c591026 0x2bc455688231442)) (q (w 0x405445e8a1902fa 0x41443728a1713de 0x18c404b862d0dce 0x7dc76680eb105e) (w 0x18c41258031019e 0x3ae06790650442 0x203421b82eb07a5 0x1324248424b9032)))))))) (q (q (q (q (q (q (w 0x29e431e8533018a 0x1ebc42c81b5036e 0xf9c2f2824b0f9a 0x285480a8a5b1212) (w 0x28404c89ed12ae 0x4052062c62d013a 0xf9c41141b58dce 0x3148108909036f)) (q (w 0x5f437380c58c5a 0x33c0fb88c5036a 0x3ac11a82210062 0x33c53d80cf20ca) (w 0xc65be82210c62 0xdc421b831b1795 0x1f543e88aed1026 0x88634b877881d7))) (q (q (w 0x3fa484e8b4f04b5 0x20aa11ac79b0666 0xa340a98a5f1a42 0x1b8437283df064e) (w 0xec45c88b93019e 0x4644d341538f36 0x1adc345424b9446 0x2864622869720a2)) (q (w 0x9d413d83e1143e 0x41b407583e50726 0x268c08c8c210366 0x74c04b820b0f36) (w 0x405a075c8bd0606 0x101c205837f0502 0x1b940a982971432 0x64450b80cf0f36)))) (q (q (q (w 0xec45c98c0f0762 0x27d43b341538f36 0x15f40148389075a 0x224c0a98a1f110e) (w 0x22f40c880eb0fe6 0x18cc5078a17012e 0xa610580cf03a6 0x17b441285770c79)) (q (w 0x1eac12f84f309ea 0x214c1f883f5071e 0x4643e881b320da 0x22f448489a31842) (w 0x27b44ab8a15012e 0x33c10581d3141e 0x2b2c70e40eb8052 0x42443bc8ccb0072))) (q (q (w 0x1b9450c90f30d2e 0xec44f7879b20a2 0x31646294153819e 0x20cc3e88813086e) (w 0x281c2ee84f50bda 0x1fcc42e8153222a 0x25c45e89090606 0x283c4f68957142a)) (q (w 0x33c0e9802901d6 0x264430f40298416 0x2c844aa40eb87ba 0x1a22075cb3b01d6) (w 0x416a0a9c45b08aa 0x2e043ea82f115da 0x6ce10581191842 0x2ffa14bcb0f20b5))))) (q (q (q (q (w 0xbae3648d95061e 0x3ac5ff82b91bc5 0x33dc42140eba1b2 0xfc61978ba2871f) (w 0x71c3bb84d71b81 0x101c3cd80db0396 0x10e206dc0fb076e 0xa5e10581c7852e)) (q (w 0x2e043ea82f115dd 0x38721fac20b03ba 0x42443bc85a91996 0x41d2248c6970f36) (w 0x36c33884911a7a 0x41444f78a170322 0x288206dc6e51432 0x132648489f307f2))) (q (q (w 0x36c2648c950ce1 0xa5a06dc9ef142e 0xe4c0d982f305f2 0x283c10580db143e) (w 0x74c01886331346 0x42720d9c029019e 0x1e6c1998fe904b6 0x135e3cd9082852f)) (q (w 0x14ce20682b707c1 0x16a600380090345 0x58c0ad854501b9 0x12409385fb0a8b) (w 0x1e864aa87a08f57 0x3f9404282d50171 0x3f9415b90168173 0x2a3e6cdc7142e)))) (q (q (q (w 0x1246328ff50172 0xab205ccdc70f36 0x286418a869b0502 0x1f3402687f38dca) (w 0x1e6c5c980b912b2 0x413a05cc191142e 0xeb47f290170572 0x6446e38a170172)) (q (w 0x103450140b9819e 0xec41d18a1f0226 0x49c63287ab1172 0x2562089ca170f36) (w 0x18ca0cec19f033a 0x33c105802901b6 0x378206dc03103a6 0x287c4288d550a66))) (q (q (w 0x1e6c5c9895901b6 0x283c05c8113033a 0x33c10580290366 0x36e0e986330062) (w 0x15f46128e331441 0xeb41d18a1f202e 0x67406d83890762 0x283c05c89090226)) (q (w 0xc401481b30c66 0xa610580cf03a6 0x2e61cc87231905 0x411a014c3fd0051) (w 0x2b4206dc00b002a 0x10340ac41138f36 0xd5c4aa41598812 0xe1401785448367)))))) (q (q (q (q (w 0x14ce3cd81270bf6 0x176105805d019d 0x28841f488231075 0x33c10589bd1346) (w 0x1c8e0b38029130e 0x3f4c00890251055 0x1eae3cd800b002a 0x37040278f7f0eed)) (q (w 0x16723e6c79b1e8e 0xd840e5459d861e 0x41d4248909101f6 0xbbc34b85dd0b3a) (w 0x28848288a1907d2 0xc4372805d137a 0xa44c3820b019e 0x35e4338405d8e46))) (q (q (w 0x18cc828860b134a 0x261c10580cf03a6 0x136c6e0405d80ba 0x30401982e102c6) (w 0x172177c0490176 0x1a843bc405d87fa 0x1c8e3cd8dc108e6 0x208e0e690fd0391)) (q (w 0x1d0e37887430dd9 0x43cc353895519f9 0x20be3cd83b11722 0x11cc07e85470395) (w 0x10847148777105e 0xec45c887cd1b82 0x1bc71444218f36 0x25c45e8af30aea)))) (q (q (q (w 0x27b410580cf03a6 0x28844de8a1512ae 0x1744177895880df 0x2e440c7818b0b8a) (w 0x2144f7879b0762 0x181407e81c885df 0xec45c887228393 0x732302c9ef0f36)) (q (w 0x7243028609089e 0xec45c8808505de 0x9820e4c9ef0f36 0x405c0c7818b18ca) (w 0xec45c887cd0842 0x56a177c9ef0f36 0x3194024800b01f6 0x63c0c58959024e))) (q (q (w 0xbbc30480871046 0xc4319806f0392 0x2e44014898703a6 0x1be3cd805d0762) (w 0x63e20e86190db1 0x7263cd89551a4d 0xbbe07d841b0395 0x1e6c5c888a320a1)) (w 0x74c03786330c16 0x1741d88029019e 0xbb 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,14794586003383372562438),(5,1026919682631073927),(8,1026919682631073931),(10,1026919682631073939),(12,657604719695413264),(16,20771215915279992755492794126762762269),(20,4543811937160111195931004079972383),(21,76170591781472191932211287),(24,1008928924963709081),(28,9039909005499762663605),(33,693282995252667918627511648273),(45,262473514573395310948597170203),(46,338958460360643925239331371143042571968543),(47,480499473145944359174848778923432426545168),(56,1121523313157775539),(57,8043492070650799079567),(61,9298140877039728304144),(64,9187527993535688491176),(71,1121518917258649753),(75,86871082655759),(77,616568497505045712391198146712),(84,10604380303),(85,963870386419859607),(88,1116992773347090489),(91,777520038599202472565867233302),(92,37783396371375504784531488),(97,1116998270905163831),(98,303567597460159911137148214506053743927322),(102,1282437145588709876344517400990511179273355296),(103,46),(104,1053922586415644775),(105,702630266581557309),(109,8412526040113757683728),(110,116560246309013),(117,42041886268590916089292012342417457320),(118,69289822828910869351608530264234631194),(119,1139547606466412574),(120,139104597401788),(121,15704719384),(123,309521583664748077786442694688),(131,9297861641219789971484),(137,9335174031209878143154),(157,1062978719844090060),(158,963870386017198219),(159,1094475876803010707),(163,381162111102365693441758055586132855504904),(168,616561545259200667697414348847),(169,135255501365443),(170,6715326495140123959319),(171,2031736),(172,9335079425928473149594),(180,623996742166823858299408408726),(184,9335174031210079281335),(187,122407096840658888262115334),(191,128653464035358),(193,8191075032089131884683),(199,139101979648157),(206,986391133134307406),(208,878304192523108507),(210,981886983952629915),(211,122060556427459),(212,981886983818403975),(215,534854176828936409132123234440),(217,1103507265045233832),(218,122609975640111),(219,86742825899817444212711450),(220,103366643785882),(223,121508115734677),(224,10200932376),(226,66801121396443998319747208),(227,215421213946507966182341214239),(228,4624941569529793613648917790261394),(235,1094503917638443206),(272,1121531562649387192),(282,4929177720839230414862171413864594),(293,8043744286519219970071),(296,2810232853308923685894279386622095686411608096),(297,194620672491619),(298,873790146729820294),(299,873792345753075846),(300,873796743799586950),(301,124804368777350),(303,14905419600110310195234),(304,873791246241448070),(305,873793445264703622),(306,873797843311214726),(313,107214464712872),(315,11437526291494759424041),(318,10847144907794660253719),(321,74357682703446403389423751),(323,100066833784966),(324,126456052383911),(325,126455112851590),(326,76171514154704675972505779),(331,4929177720839230410356922451640458),(346,10994736874783114616842),(349,1058470170803519626),(351,102266125508746),(352,128655344107691),(353,128654404575370),(354,5050894462891897760348404130750481),(361,9298248970029465772060),(364,16711491729),(373,9335110972565871722641),(375,76472675473257231524511897),(388,247603725700719154157431570448),(400,11289668611578937106450),(401,52174511276858908223245567086349860904),(402,11289920815357093109778),(404,9076626847213997441171),(411,8965991420966902775942),(412,837769598330101906),(413,1089971177462849682),(414,74357866968202067710476454),(416,1121502422705299616),(417,70124486732194071539032209),(421,14905496164052754554914),(434,12987052816778924843040),(436,37783211944482009621430304),(441,75264155229773255257055264),(443,9187519002831255437463),(449,1116946039875231822),(455,1544764912113598486),(458,117570471193471488694116358),(463,16577749207),(504,8966171565502290632876),(506,240180014732215571130098040846),(507,4908882903723343596067153391247392),(509,599228870083415966316790931488),(510,79),(529,1135012671898730652),(530,1548461),(549,1008928922748977238),(550,10551893420373096783894),(553,15705358563),(558,262473514573395310948597170186),(559,14794739153262386675778),(575,12027736546106405347334),(579,117661167575174),(580,126457260597382),(584,5111783785292700368753501912072345),(600,86441406191725022686732313),(605,119860459298954),(606,8634076146023963771018),(607,76473228605323876575412256),(609,269902967976462551764787347462),(612,623997041187923712261835055136),(614,1445673074652561422),(619,8523400165938068398215),(624,12617969311018599497743),(636,15704752156),(640,2028466291749516073564784185065478),(642,1094503917571203273),(643,916177787583101432530488442964),(644,12470512451469814947858),(645,12470512453668838203410),(648,9076798001594171072659),(655,981902380739747986),(656,1089988771796639890),(657,1089990970819895442),(658,113648362159255156748656696),(665,67404403669581404814123143),(674,55617192357313042611093640),(677,5132063715389016236586264959762479),(679,76171255841691364416479264),(680,12618090910408166268998),(686,119861331779735),(688,1121521114201645228),(691,1139513522210095258),(700,1139539910891774106),(709,15772000401),(710,15975290212992829071374),(711,9076843046386672410790),(716,106115489857681),(718,129208186937489),(720,129757942718631),(724,981871590655615111),(727,9150580475388960710808),(729,819754099772031030),(739,9335174031210683580598),(742,9187577560622870315190),(755,1058452027854921882),(758,123314123386407213708361757),(760,14056828829327035703310),(763,2028478672963555933725056765018140),(764,57128534202868602439385222),(765,1004403884255756423),(769,1139544312226996437),(777,75264044999740252650471581),(783,1026919682631098536),(784,1094477526070509718),(786,23021416385296396111702064011402288311660154576928),(795,8154447280511064170674),(796,1108012517094400166),(797,1139516821147566234),(809,13651108587333000773682),(810,7121294494496553648182),(812,16242262243),(813,2332704912893443004169322554933270),(814,16712130787),(824,9335173996570026295343),(826,123709823836320),(834,1139547605525979166),(840,9076838540038198575238),(842,1621353597059530792),(852,623996741945458425264772317352),(854,282270278373146871828672757766),(855,103),(857,4422001096248218563344331376263304),(864,864777994169081871),(867,7707625169460216035147098670825538),(871,129207784546474),(875,9187505485983650283693),(876,1139531665762648237),(877,9298280538115193733341),(884,1819512530419695662),(899,626471110829865676385589756092),(901,609136020532996765652469596294),(910,13872496542212319518776),(911,549957784193497929607120731413282958934050),(912,5301854223),(914,240187873930778806523334483997),(915,2515308503280075497729613917339700),(926,73148535482366097423524041),(927,9150688575525389566132),(928,1117027414004367540),(929,129755258388624),(930,76171477328801312108085426),(948,16980582593),(949,264946977058585753522872246294),(959,76170554586208780323364894),(960,20771641845888319565664811147524833311),(975,14351864145614343323654),(976,564566551271195428713596698780),(977,8276094665860160089353457924046865),(978,14315123789751604543522),(979,14942159955973048975366),(980,15089733908562725388294),(981,616563056563905021736954167398),(982,37783396497491139636985912),(983,3514655),(984,3547451),(985,1711502556964683836),(986,3285257),(987,856727654281533940799067652122),(990,3350805),(992,3449113),(993,3514649),(994,3547417),(995,1008928926775509078),(996,136904701354157),(997,16979959953),(998,338959124974617059501941275563799117766801),(999,139102986543292),(1000,3383583),(1003,9187586568370538348697),(1004,3547423),(1005,14499591230488700059682),(1006,2150183021712667094620374800023562),(1007,14499591248083033849922),(1008,3187043),(1009,16309272759),(1011,8523395679932774604935),(1013,15089914059146635075594),(1014,3383599),(1017,55617339971791980478447663),(1018,12618009843415447429145),(1019,3186995),(1020,76472970760795992041685149),(1021,68915893012521213693763723),(1022,5132063715389016232080463758999599),(1024,16926990841650492131688462),(1026,3547447),(1027,3383611),(1028,3416379),(1031,14020088512500852293692),(1032,215418493826497826570983694353),(1037,3547457),(1038,3187015),(1039,2028448957264014187361744988487686),(1040,29319845722916825407619104),(1042,14942313105852063088706),(1043,711649014735487006),(1044,15052993570294320398402),(1045,1035908187906162790),(1048,626472924218563573681246240962),(1050,3187027),(1053,10551929453568162258970),(1055,12617969311018801094687),(1056,3514711),(1058,138554170466505),(1059,794833976715825522382461141024),(1061,3514715),(1063,113652309244507546731610184),(1068,3514721),(1069,702641815480746012),(1071,1116972981198831736),(1076,1053922586415644778),(1079,1004423123091333206),(1080,9335110970919423123616),(1081,29319845722928921511723030),(1082,9334921798841869369497),(1083,16577749175),(1084,1860050425496748082),(1085,3416435),(1086,3449203),(1089,1139541007517171728),(1090,107),(1091,1139547059864952989),(1093,16980189263),(1094,1135037413930401964),(1095,26296350451642499535708185),(1098,264946977058585738679398146062),(1099,12765709898993713274909),(1101,1139547611231781084),(1102,69823509818040105039192202),(1103,1139547061408727245),(1104,26296202859679909463449626),(1106,1121530462130938039),(1110,334876068777182413059484248435415577731210),(1111,564567761377705758646892470426),(1112,1179664),(1116,564568062428483457798947152022),(1117,1292566082363998234),(1122,12482723887),(1131,810742502202212376),(1138,963853886832238615),(1149,76171477274750969888465096),(1150,1139541008456212510),(1154,139102986281117),(1167,11585118278274758623261),(1168,1294366),(1172,12765628834750780792858),(1178,1139544860908757149),(1185,1094477526137757862),(1186,74357941011906633402073300),(1187,337597330710349157288135215547174984351775),(1188,112141151969989257175883816),(1190,837768498281513018),(1192,864771402066083904),(1193,837771247530205330),(1194,1026919683100868776),(1196,80273610948686),(1197,1523770),(1198,963869287847886934),(1199,343045835088587757783777504812436321198094),(1200,981864992377716826),(1202,5131994378352596031187370853531679),(1203,1013431975707672733),(1204,1008928926440079451),(1205,11806208973589243494429),(1206,14832738480),(1208,103366643630131),(1210,7896026202252887867535),(1211,564568062428483461097750470806),(1212,1135006073687965820),(1214,139104597016749),(1219,1753174),(1222,70730351792736861997449354),(1223,1121529912375042229),(1225,5132063721132041249219137427275970),(1227,1139543762404065481),(1228,871584746813756543213958258720),(1237,160950341171321142648986877966),(1238,869291496448450713),(1272,41210611520316186987905509612356632606),(1273,623997041187923705114673930272),(1277,128654404575387),(1278,16510656726),(1282,1053945129088532618),(1283,871585959133831136440144814112),(1285,9799024774),(1301,15436791894),(1316,846824135148410040490903928854),(1319,1544941103023760644768664466363375041286442229969477320838),(1324,76169411027718040785748122),(1325,981870485908709403),(1326,1884207),(1337,2629919),(1338,1445673074652561430),(1339,9150621011629736509529),(1340,10551947470165694996502),(1341,10603585566),(1342,1292568830941724704),(1343,102816283074587),(1344,3449209),(1345,36573843362462369485094960),(1346,36574286156377732283760672),(1347,8264979067335235330075),(1348,76473265958237468290900149),(1349,8412692696941886718105),(1350,3088671),(1351,284755528881373903497283764246),(1352,8265136760399987286172),(1353,2892063),(1354,3088695),(1355,309517654212968340240143417392),(1356,1589803657770385434),(1357,230),(1358,36574286084320138245832736),(1359,15839617219),(1360,1107986123713880115),(1361,29319808829410534100279318),(1362,86441553801713007995387935),(1363,792347517355601883927392223264),(1364,29319808829428677921341469),(1365,10551947470165694996494),(1367,1008911880251637793),(1368,968374535870169230),(1369,11437526296992653131814),(1370,11806479192865622130736),(1371,1139547605525995550),(1372,10551974489564368805902),(1373,9334863236101109571614),(1374,139104596893867),(1375,2629947),(1376,19647258443769736931434535),(1377,309514328670813196232205615135),(1378,1013416029701980302),(1379,1891529437762207758),(1380,8154325639884241059904),(1381,16980467944),(1382,123709823869088),(1383,9187586561773468582041),(1385,139103993348298),(1386,19647258394216945615552526),(1387,10588976081698453446681),(1388,1013431975439237273),(1389,309521584070576447957808676896),(1390,1121520017172799521),(1391,1121531563521802441),(1392,1139513522008596634),(1393,15503966423),(1394,74356132960734593751793750),(1395,73450951463264434129682626),(1396,15237280853300479213583),(1397,106115221495968),(1398,3449143),(1400,37782289463144991374442527),(1402,16980582447),(1403,3383643),(1404,29319845736440270149992480),(1405,2842939),(1406,2580767),(1407,37783211917454912755327005),(1408,12654858277971051143182),(1409,9335079445721964413122),(1410,1139531664957218976),(1411,1094502817254269129),(1412,139103322202272),(1413,3383607),(1414,10588976082247068418073),(1416,968375087236792473),(1417,2810167),(1418,16980418780),(1419,3449175),(1420,2810143),(1421,26599578080272879938953242),(1422,3383639),(1423,3088727),(1425,7896026205551691227270),(1426,869287647553724561),(1427,139100032942158),(1428,9335079443522806939842),(1429,206716307021912),(1430,2892119),(1431,3416445),(1432,9187573042176412975271),(1433,9150593972441799458873),(1434,7121285487298574753916),(1435,14315123807345938333762),(1436,27808651527870649867649038),(1437,16980418748),(1438,1121523315976634537),(1439,1121530462063894697),(1440,986376289995923603),(1441,8191196629828960985235),(1442,1139547611231617208),(1443,16510623959),(1444,869297544769192109),(1445,1108019114365698226),(1446,1139516821147631770),(1447,103366643826827),(1448,29319845722916825407553568),(1449,842260551895662682),(1450,1108007568553828502),(1451,18136064262251954405982246),(1452,1139547611231699122),(1453,1094504467595583658),(1454,3416411),(1455,2842967),(1456,1544785255830536218),(1457,12765664863547799822362),(1458,1139547611231748312),(1459,16980222128),(1460,106115489964192),(1461,139101174341792),(1462,26599578080260235488075790),(1463,73148203431966121018425546),(1464,15436333086),(1465,15704768542),(1466,1134992872366907451),(1467,8929061886975671803965),(1468,76171514204268464082493656),(1469,12885426223),(1470,1572928),(1471,135255433961638),(1472,19647110820264355939139598),(1473,80273610948654),(1474,1094503917571219657),(1475,16309248215),(1476,8265123215508995563547),(1477,135256239546578),(1478,11812544679),(1479,869297544702107818),(1480,136905708314808),(1481,9076640358562769608851),(1482,14564270256),(1483,599233708111389553770645315756),(1484,15705309280),(1485,1135030266030686301),(1486,129206173802669),(1487,13872514559911175847992),(1488,11342585961),(1489,1053945679448522924),(1490,1116994424628682904),(1491,11806208971939372072977),(1492,3039547),(1493,3383667),(1494,3039553),(1495,76473265958251212253388978),(1496,12416581801),(1497,1116998273120780461),(1498,864792845160382608),(1499,37783211921949166198521888),(1500,93696068076206599713513494),(1501,3039543),(1502,8191075032089131925651),(1503,102816753819802),(1504,66801195268999683409158331),(1505,2028404384168011861222355525255174),(1507,13872496542762679066649),(1508,129757942718609),(1510,3088755),(1511,1933361),(1512,1860085060180271202),(1513,893033),(1514,9150639008432972570679),(1515,16711549097),(1516,13651153631026661179442),(1517,4464580488031405129753),(1518,136905036734609),(1519,19647258443765338347929626),(1520,41875671909498103912483104102573924508),(1521,1116994970223206443),(1522,8523395679932774531207),(1523,16242229475),(1524,3121467),(1525,1089970077414260850),(1526,129207784136843),(1527,74961665682618988334882871),(1529,139103993348266),(1530,111834973429807369564209202),(1531,139102985822269),(1532,139104597401820),(1533,7084261359569871495198),(1534,1116999922856960055),(1535,8707921674059747000488),(1536,4464634531228745654297),(1537,1117027414004408500),(1538,309519768837001462063827255318),(1539,73146911988722182323912850),(1540,2072825),(1541,139104060407989),(1542,11585073225236054728730),(1544,106115490046121),(1545,15839584457),(1546,1900593),(1547,1134992874514653275),(1548,122060489121946),(1549,8929066404872709161106),(1550,1013416029702013078),(1551,1134973634403524686),(1552,10551929453568162258958),(1553,1139544860908855483),(1555,119311374540951),(1556,8412728729038447247554),(1557,7084252354570109820987),(1558,8412710712439907877058),(1559,1117022465396867272),(1560,8412728726839155589314),(1561,9187505493132019597506),(1562,37783396492985340583673906),(1563,1026942225236975816),(1564,4464548965583463874585),(1565,13872496542762007986201),(1566,113643639274792352479641625),(1567,7084382990303103352984),(1568,9187586552975295127721),(1569,106115020226720),(1570,16712040679),(1571,74960522106096258303393944),(1572,76171514222288910174322900),(1573,117570471175457090184601610),(1574,74961702850856956909060248),(1575,1094477526070542490),(1576,869297544030929050),(1577,139104060407869),(1578,9335110972568355045570),(1579,1013397337668722827),(1580,16980484143),(1581,1094498968359362743),(1582,869295894494970001),(1583,1108019114164330709),(1584,74357904041855093361516698),(1585,1013412731167121555),(1586,1107986124989735047),(1587,1121531563521802409),(1588,609125139019884480488600060038),(1590,139102986395821),(1591,986391685037899935),(1592,10551929440923711389721),(1593,16711999710),(1594,2842911),(1595,309504657042854804172140847118),(1596,626472923923393136757512020113),(1597,139104597278893),(1598,37783212025546253091168285),(1600,136905574113496),(1601,36574286084320138514333728),(1602,986391685037965471),(1603,8228067599425534058550),(1604,129757942915241),(1605,16711999664),(1606,869298094524833945),(1607,27808651491856696322809878),(1608,1121530463204991160),(1609,8412728726838417309849),(1611,113650833504966254321205273),(1612,104576031414278396255133725),(1613,134702725243050),(1614,10551803340134145040406),(1615,86441553801710807428620317),(1616,68916704768357243251392650),(1617,5756068777307792465944),(1618,12765709902292852490266),(1619,1562802403186245664),(1620,29319845736440270149648410),(1621,623996742166823858302160109778),(1622,900821639964467334),(1623,9076897096180008706231),(1624,986376289995956366),(1625,1139546511183241443),(1626,5866758253904959512715),(1627,71637525804319498481320090),(1628,16309272791),(1629,9187586567820447015093),(1630,16926990841650492131721238),(1631,136354877866031),(1632,2072813),(1633,1544752266454679566),(1634,26599578134303431016497166),(1635,76473634947177533052436681),(1636,9150404794861318774800),(1637,8966176093294126874824),(1638,1139516820946149533),(1639,123709823385689),(1640,15975317252734481530905),(1641,75264303285685782591512770),(1642,8966176069101918019757),(1643,869297544769020057),(1644,1094504467595583690),(1645,1139516820946133145),(1646,138554170474709),(1647,2007282150418361951197430218611772123943133216),(1648,1589839395724034140),(1649,1121531563521540265),(1650,73450914385104509913620614),(1651,8377343294610189243412733665468438),(1652,9076798002144061571207),(1653,129207784661197),(1654,1108019114164265138),(1655,1013416031648415897),(1656,67103352702715123545047175),(1657,4564091872694453267553924000710688),(1658,106115490054313),(1660,609136020754362200886062153922),(1661,136904298954967),(1662,9076834013346746745000),(1663,8965986915168185295014),(1664,15839338695),(1665,1121529911972389045),(1666,851282596369686674),(1667,1121529913046130869),(1668,74357498236005668575838402),(1669,106115422855328),(1670,15839273133),(1671,1121531563521925336),(1672,1441253589946695712),(1673,8412710713539151020189),(1674,71331087906225955992436768),(1675,12765561280205473407007),(1676,76171477328801312108347602),(1677,139103993274569),(1678,15839109291),(1679,9298280544713001599177),(1680,1058449279075721355),(1681,4908892835657731691631724427624587),(1682,11437373169657520209951),(1684,1697892797673570336),(1685,869297544366366874),(1686,9335079443521531822237),(1687,106114683740217),(1688,1558330689396105298),(1689,123709958037664),(1690,135804787269792),(1691,869297544366383261),(1692,15839133801),(1693,999887088878010507),(1695,36574286084320138514137113),(1696,16309346526),(1697,1292583676697788442),(1698,138554170474700),(1699,8296213655892576140887563882840074),(1700,123617277192009961460531234),(1701,16617195862012035563948715911994859530),(1702,1121529913382019285),(1703,98967590600750),(1704,75264155229773255257063456),(1705,133055739748507),(1707,5801318858520820594658659476439071),(1708,12953428128),(1710,8707408186728694349856),(1711,1139544311555875029),(1712,3039579),(1713,8458373944670886119360754182750234),(1714,1108019665059864627),(1715,1108013067185733671),(1716,10551947485558790660121),(1717,10551785325185745502233),(1718,9076798001593969664135),(1719,616568497505077240885111349426),(1720,1139540462862344379),(1721,552185941952540031781522554927),(1722,869298093987979421),(1723,9335147005214604058805),(1724,139103993299125),(1725,11806479192865622130720),(1726,1562797455048327190),(1727,299616249518986732073845473305),(1728,1711464623813394492),(1729,15772025005),(1730,1121502422705299632),(1731,309521584070549411513952870417),(1732,129757875806377),(1733,36573216146123571549315086),(1734,1108012517094400198),(1735,9076843046387410452648),(1736,74357866968201516813566098),(1737,9076838516946374041750),(1738,16980467888),(1739,269902968788159846498022473772),(1740,12617969311018800898073),(1741,849303339624973870246088081440),(1742,15503966391),(1744,1139536614840287388),(1746,8191075032088662122631),(1747,15772483789),(1748,106115221422225),(1749,7626953570371634206016490371997718),(1750,74960522106096258035064984),(1752,9187505488733838868674),(1753,10551929440373620023313),(1754,15570837649),(1755,106115221397649),(1756,1062978719844114637),(1757,40878426389162764427545368554938892482),(1758,74357498236005668777279682),(1760,9187505488733100589209),(1761,80273610948655),(1762,4243165518152600313935),(1763,842273747780214938),(1764,1139539913844531345),(1765,76473265994284957477339293),(1766,1139539913106604205),(1767,1139540462862213293),(1768,1139509673315147823),(1769,11806479192865622065184),(1770,139104060407981),(1771,1139547610493149365),(1772,1112518865635172552),(1774,9335169527061300076717),(1775,1139547609687875765),(1777,8929070911221921120426),(1778,1108012517093924999),(1779,1139539913106366621),(1780,9335174032859950940329),(1781,16980467817),(1782,864788446711185552),(1783,14757656497436332810258),(1784,309514329630174497402702397472),(1785,1094478076094898330),(1786,135254494601427),(1787,1089990971155439762),(1788,9076843046385531363497),(1789,34760233285634986286137366),(1790,12618090910408166268950),(1791,309521584070535900715876286496),(1792,284753715345052483775252078606),(1793,8191178615430451511443),(1794,27808651491857247890653210),(1795,10551929440923711381518),(1796,8707408186728694153241),(1797,9335174032858675609781),(1798,1139547609687883957),(1799,76473745596118427655225504),(1800,16926990841650492131713038),(1801,1139544311153000629),(1802,8560316192426536009922),(1803,2332704912893443004169322554933273),(1804,1103488024195801248),(1805,5050929131561039197381534216945816),(1806,1135041812513890484),(1807,623997044508990752148120076468),(1808,16711925943),(1810,12765628834200420999194),(1811,12765561280206010277917),(1812,1121523865061097655),(1813,116009685147786),(1815,130304678666394),(1816,15704965174),(1817,37782510927659966457446429),(1818,4612122915974116933661),(1820,100065222598710),(1822,1094503917571096746),(1823,14020088505352482938909),(1824,309517654212968340240143351840),(1825,1058448728715903115),(1826,1139516820879220912),(1827,123615100291544634567647238),(1828,11806479223652350337056),(1829,114859759342597481028821024),(1830,117269494144196338226946082),(1832,8412728729037172129949),(1833,122105197422654854925770786),(1834,8191340772507713495199),(1835,986391685037899933),(1836,1490998),(1837,450647957474929413375727951926),(1838,819684821075894287),(1839,15436529718),(1840,1108019114164297941),(1841,1094503917571219669),(1842,1139544860908757171),(1843,15772262576),(1844,1013412731167154318),(1845,1585388571379564576),(1846,1058470171877130378),(1847,869298094323531929),(1848,106115020071065),(1849,869295895300276381),(1850,129207784284330),(1851,986391134678106271),(1852,869295894964723857),(1853,7121294495598012334134),(1854,103366643761299),(1855,15839240365),(1857,10551947455322220896270),(1858,5829873742162616893457),(1860,4990044759108075033841701747089430),(1861,67102541172092063523791002),(1862,9298023808193931870364),(1863,4990071992580751785762063203352722),(1864,873796744135131270),(1865,74357904041848494076903570),(1866,74357424408490929508499590),(1867,8043748777478558138458),(1868,9076838540037124964486),(1869,11806208973588706598929),(1870,968376734960574611),(1871,1139532216457084956),(1872,76473561110659443088392348),(1873,111829918476942290041921591),(1874,135255299653752),(1875,11437499272096421175334),(1876,106115422945453),(1877,9076847545038497456278),(1878,160950341171361687691292172326),(1880,986404327542382734),(1881,106114214731921),(1882,1089992620221554834),(1883,1121531562649469094),(1886,16712040649),(1887,1008923974476701785),(1888,8191196629828961018006),(1889,837756402579128347),(1890,12987070831177165439005),(1891,1589834447854518322),(1892,26296202859679909463449614),(1893,284755528881373903497283764250),(1896,846779545692659851),(1897,999886538719502471),(1898,810742502202261534),(1899,8744815164959368052930),(1900,864790096045736000),(1901,8191196629278802469006),(1902,11812577451),(1903,710615365946220198338247458848),(1905,36574286124867380446691360),(1907,8191340768108727459987),(1908,16979984557),(1909,9076892588182670459046),(1910,9076892588182737838246),(1912,102816753819818),(1913,1108012517094113351),(1914,76473487157030168680571050),(1915,9003105606939358675099),(1916,123157785739322),(1917,1139539913509134509),(1919,9150287705671201398812),(1920,9150566928848098377817),(1922,8191322730618527391891),(1923,67101249746864174485553286),(1924,981863890114265167),(1925,119856431898714),(1926,1116971880478941263),(1927,136354475409528),(1928,1135026963334570077),(1930,1135040155125456974),(1932,8191201148272062488715),(1933,1139547611231781052),(1934,869297544769216672),(1935,6899802946929194852494),(1936,963849491604750415),(1939,1135028616763613340),(1940,76170628670473784838586524),(1941,1121502421899878560),(1942,1013432525933666450),(1944,8670969634721742692491),(1945,129757942849705),(1946,134702725243019),(1949,1139516821147680944),(1950,609139949984681907263683182643),(1951,136905036996784),(1952,136905037242544),(1953,8043744303020015943879),(1954,609122721168231740982466625682),(1956,1121502422638190765),(1958,86871083065374),(1959,9187586540330844307622),(1960,136905708437673),(1961,9150422813659485626426),(1962,1121531562716496041),(1963,9150404799260976144438),(1964,1062978719843827884),(1965,1139539913509126316),(1966,136904298455193),(1967,12685017261),(1968,1121523865061171383),(1969,1134986279256858703),(1970,1117015867252736089),(1971,138548129792097),(1972,963853889651286094),(1973,9076901567341157327014),(1974,1825580289944514897476308764278790),(1975,7121294485151041167390),(1976,626464157735231702525732356240),(1977,68917073752778312739192985),(1978,869293696008568862),(1979,128657490919471),(1980,846779546430816403),(1981,74357498204473872100819033),(1982,869294795721678902),(1984,7121262966551994310710),(1985,564568668182836499153134264473),(1986,65288783476248604570755208),(1987,76473598022154291630325941),(1988,85771571437596),(1989,1013431976714297489),(1990,1008925627905581208),(1991,869298094457921712),(1992,8191178615430451536019),(1993,609135414889351201539526746259),(1994,1058471821681836236),(1995,129207986045146),(1996,15772459226),(1997,1876144),(1998,609136020754362200885390655622),(1999,7084252339176946802713),(2000,810742502201761809),(2001,8191178615430451511449),(2002,1094504467595583674),(2003,1139516821147631786),(2004,869295895300268189),(2005,9187586561771723751605),(2006,9076901567341157326998),(2007,9187523484988258820246),(2008,114852565094406981989916701),(2009,1116991675178483832),(2010,1049431082355728518),(2011,1067447680156934282),(2012,846779546229465235),(2014,8633945524040772264114),(2015,1139539913106530491),(2018,13651113095330339184727),(2019,14698602679),(2020,9335169527058145902765),(2022,68917073748281861346967709),(2023,309521584070549423607439925273),(2024,76171477310752275358351477),(2025,124806650757288),(2026,8412557571359201657000),(2027,564559297457987292910505246854),(2028,65893947393870761792094364),(2029,103367400738063698075312153),(2030,1099011914909573335),(2031,564568062428483462197262221462),(2033,1099011913835569335),(2034,68915671624569631903293594),(2035,1094478076094898346),(2036,9076892561791237152903),(2037,609135415000036175628993880199),(2038,9335169527061367193780),(2039,103367622207080622914215958),(2040,76471531802160003930112030),(2041,547230857286301562250231775387),(2044,9076626847213796155539),(2045,69823878640316744065187990),(2047,5111783788617652241584205526917300),(2048,5111783788617652065938872190009513),(2049,15503589545),(2050,15503728809),(2051,869298644481982494),(2052,76171514204268461733347497),(2053,1013416030842986649),(2054,11437499272096421175318),(2055,1053941280395296874),(2057,623996742277540323500534104232),(2058,122609975640142),(2059,98967590600782),(2060,76473745677187067023917232),(2061,15705358383),(2062,1917158),(2063,981870484633411611),(2064,86446239585456102966550542),(2065,1053941280395296815),(2066,9187586561224450949288),(2067,16711688361),(2068,128654941454504),(2069,98967590600851),(2070,229),(2071,98967590600839),(2072,1139547611231748280),(2073,1008905284121591904),(2074,1139544861982597307),(2075,564555065922452715531917860897),(2076,684626314707345437),(2077,544755279439118145865691332752),(2078,711654509138894875),(2079,6862891406993494630427),(2080,7896044219949998620695),(2081,963870386016215063),(2082,1008885483583037465),(2084,1035926881885814886),(2085,1139516820946329760),(2087,15704113199),(2088,1916975),(2089,9150620988537844391975),(2091,234),(2092,981891933634019483),(2093,11437373169657520111647),(2094,869298093987979409),(2095,8191075032088930541703),(2096,11806208974138932191257),(2098,15033172015),(2099,1835104),(2100,41875225666782005104206695762565955729),(2101,126458870366255),(2102,19647110815760756311769105),(2103,15033229408),(2104,136905708314840),(2105,1135043462049980611),(2106,1121498023584800846),(2107,869298093786661009),(2108,86441553675605619815735313),(2109,1013416029702013070),(2110,122408351372412926619615298),(2111,123315045737123898500644930),(2113,9076838516946373910663),(2114,123617129618052973334986786),(2115,68010268581493312471687325),(2117,7895909093815544946774),(2118,10551893420373096783898),(2119,2211045120313085113888712595701777),(2120,136905574113464),(2121,7895909072372517560347),(2122,15052993570294253289538),(2123,8670933583931605581910),(2124,1121520017038639257),(2126,74357904041852894002430098),(2128,123709756547229),(2129,1418650926796947470),(2130,18136064199188363872485390),(2131,123159664787542),(2132,11437274089915626496022),(2133,15503794352),(2134,15772164269),(2135,1139539913844588713),(2136,13490323593),(2137,68917073743771113484451993),(2139,12765583798204147130397),(2141,1013430876934217881),(2142,1013430877135978650),(2143,16711753904),(2144,139103993299061),(2145,1139547611231649980),(2146,11843327642267988451354),(2147,1013416031648391321),(2148,14362001455),(2149,136904970133709),(2150,1026942225639555248),(2151,13651694059682269716535),(2152,609139950242958832396941009064),(2153,13909362977973501091862),(2154,262474119626695491017844785186),(2155,75264044999740254328471712),(2158,1139544311153205436),(2159,7896026205551489368087),(2160,76171477315281164491440278),(2161,129206173704365),(2163,139104060121269),(2164,139103992946857),(2165,139103993389225),(2166,139103993045165),(2167,16980467761),(2168,139104932913325),(2170,1107989424464371878),(2171,86441553765684210439553055),(2172,626470808561485763232447283394),(2173,1013431976714248337),(2175,11806461178467179749408),(2176,16242262130),(2177,15705047104),(2178,6715317470896962609180),(2181,16912449583),(2183,9298276025712023183453),(2189,13651113095329869389874),(2190,1116958680366063631),(2191,1053968766440915078),(2192,10604380175),(2198,10469367836),(2201,2064508)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577049 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe12037c25918d1 0x1b9c02e4421853a 0x6dc41d405d819e 0x26f476189a31212) (w 0x33c373820b03a6 0x113e02e8029130e 0x33c373820b0991 0x24240db81da8c0b)) (q (w 0x74c37389bd1d86 0x33c0e980970416 0x286439b9090836f 0x6dc37386e50ce2) (w 0x17422783b10c0a 0x1e0202ec029019e 0x268c5108a1f0afa 0x261c067820b0dce))) (q (q (w 0x113e2ee8d78836f 0x41446f38d791ba1 0x18cc305820b12ca 0x6dc4c380cf03a6) (w 0x82c06781d3128e 0xc8c37c83ce836f 0x1d9c3b08553085a 0x20245408b171656)) (q (w 0x82c0ee87d30faa 0x82c4d543238afa 0x1c8e42384388c0b 0x10dc3028ae91025) (w 0x2f8c53447618416 0x1234723907e8f03 0x2d4456a8555013a 0x82c21b8813163a)))) (q (q (q (w 0xac41e7482387d2 0xe6c1c0831b04be 0x97e3cd83890732 0x41fc12f84931505) (w 0x40408b87a71c8e 0x5e40ba88071046 0x10dc5a887611026 0x97e1f4857d0416)) (q (w 0x1a5458b84790aa9 0x45c0ee83230faa 0x394c3ed87a710ce 0xbfc2be86e50416) (w 0x2e417682f30602 0xbcc302817902ea 0xd9c10583e904be 0x3a7c3cc40b98afa))) (q (q (w 0x1d0a12fc3e507ce 0x3b0c6f38d791ba2 0x74c5a887610bba 0x1b9c4de90510416) (w 0x97c5e780cf18b2 0x15f405c8a2118b2 0x27b44ab8a15143e 0x261c06786e7137a)) (q (w 0xa402e81b70c66 0xb74075402983a6 0x1b342ce86ef04a2 0xe241d883b720ea) (w 0x166c34b808f159e 0x286450b90510f36 0x17606786e70dca 0x16e42dd84c100b5))))) (q (q (q (q (w 0x287432b870f09ee 0x161436387190e36 0x1e6c2f1863d0b0e 0x204c57b8a1513da) (w 0x206442c8815165e 0x2e62928a1e80b7 0x24246e880971d05 0x2e42078409081a)) (q (w 0x2a0402d8a2118b2 0x74c40988170fa2 0x286480a90510dc2 0x2e63738a1f0dca) (w 0x161c2c290950b79 0x76c3e98edf16ba 0xfcc6a48e5302ee 0x3ae180820b0bc6))) (q (q (w 0x4540758b271441 0x10e417e82f307ea 0x268c1c980b9086a 0x27b480a86e10416) (w 0x1b9c50f8a1512ae 0x2e4c26b89588173 0x348402d84390712 0x1e6c2a586251442)) (q (w 0x405482886e10c5a 0x1b9c50f86e51432 0x24220dbc12b019e 0x1ff420780971d06) (w 0x204c02d87d11442 0x74c0db83e5086e 0x4144370862d0416 0x287c3728a19202a)))) (q (q (q (w 0x1bf20dbc0cf0dce 0x3ac4a480010642 0x39343fb871b085a 0xbfc18087db10ce) (w 0x22645e88b1081d7 0x3ac21a87870712 0x393438d87e104a6 0x178c02d8e49143a)) (q (w 0x22f43fe8a2102d2 0x4ac0db830305e6 0x17450f80b906ce 0x27b44ab8a151432) (w 0x1b943709051202a 0x18b410580cf0dce 0x122202dc3c90052 0x17625d856f000e))) (q (q (w 0x2e63788e2f1fa9 0x3ae45c83ad1ff5 0x25da0b4c40d19a9 0x107478d41b78666) (w 0x31646e542518da2 0x31451086e51432 0x27bc50b817d07d2 0xf940da820b137a)) (q (w 0xbcc3b040c58dce 0x1b9c4de817d0c0a 0x31606781b5018a 0x3120dac4ef20fd) (w 0x400a014c02900b6 0xeb46c9405b862a 0x2d3c2fd8256818b 0xa4832425f87ba)))))) (q (q (q (q (q (w 0x1b341734029819e 0x1e62042c0850572 0x18bc50842b195ce 0xbfe37382e7925a) (w 0xc8e0148321819e 0x34840f6812112b1 0x13220f6cf1f030a 0x26f40f68909042e)) (q (w 0x24221ccc6e720a2 0x287c0f6857d1c6a 0x1b9c8288a0f1442 0x41d403884908737) (w 0x1b9c8288a190572 0xe640f583df07c2 0x1b9c4d140718dca 0x195c6f28ce4876f))) (q (q (w 0x13fc61a43f58f36 0x15f41c983f5143a 0x27bc4d18a19143e 0x1b9c3729051141e) (w 0x7ac1ef83e10636 0x33c4b480710736 0x33c88583230062 0x1c8a038c0cf118a)) (q (w 0x18bc4d343f5842e 0x1b9449c44799246 0x23f46e589388913 0x85c47b892b0dca) (w 0x24fc2be83930e46 0x132659d892f0d0a 0x149610b821f1151 0x31644f782b11431)))) (q (q (q (w 0x2422158c6e70dca 0x7b42be839307ea 0x41420f6ca0f143e 0xc8c2db83f58562) (w 0x1b9c0f64323819e 0xd5c3ca41eda0a2 0x7ac1ef8c591fda 0x1324604832303da)) (q (w 0xedc0188029019e 0x33c03888c5019e 0x18cc2db82fe80e3 0x1b941468a1883db) (w 0x96c736428d8dce 0xa341c043238a66 0x1e6c1d881ed0246 0x95c6328fd4851b))) (q (q (w 0xf7c1f083310572 0x5fc69086330322 0x24fc2be8e3511ee 0x24bc49589371282) (w 0xe6a264c28d0f36 0xeb480b439b83d6 0x14ce09186e71ae6 0xf7c1f083270572)) (q (w 0x1324828839b0a97 0x474413428d851a 0xccc15e8977024e 0x3fb21cdcfe719aa) (w 0x1a141cd88fd1512 0xa3459d892b02fe 0x65c1ed832282ff 0xe045c9862f030a))))) (q (q (q (q (w 0xec42a5879b0246 0xc401480cf02fe 0x33540db4323a0ae 0x22e41348532836f) (w 0x415c19181b71bba 0xa3459d817f0246 0x23140188029019e 0x29ea038c0cf00e2)) (q (w 0x33c038817f8c62 0xa449040718052 0xe4c2be8766851b 0xf8435b8d088647) (w 0x7ac34b8f412156 0x1b941cc89ef1432 0x20aa0f5c79b0dce 0x7aa1ccc013002e))) (q (q (w 0xcbc4aa439b85fa 0x1a6c09d8ced0d9a 0x13263cd8ccb0cae 0xfdc38d842f0f59) (w 0x42ac23984c9143a 0x178c1c9857d1cce 0x268c5108a1f1432 0x1b9c3728a0f13de)) (q (w 0x11ca2a5c2fd1f36 0x152c17f44c98992 0x3e6c85584c88c0b 0xe6c30244c99cce) (w 0xc401480cf00e2 0x365482b828d0c5e 0x231482b807105fa 0x10c43d6439b819e)))) (q (q (q (w 0x1c6c2be80cd085e 0x288450e8a1f0bc6 0x283c50889ed12ae 0x1aac217c6e70dca) (w 0xbf47cd8123036e 0x231417e81eb0c5e 0x33c0388a7b20ae 0x6de1cd80310052)) (q (w 0x6dc0f5cd9520ad 0x33c0bf807105fa 0x3f4c73640718052 0x101c83a8490836f) (w 0x354410b89090816 0x41445088a190bc6 0x18bc1f286e70dca 0x440db439ba216))) (q (q (w 0x33a0dbc62f0c3e 0x441448d439b8736 0x268c1c98a1e8863 0x287c2be8e348c0b) (w 0x18963738a0f1212 0x203c18a84c91439 0x205410f8b2f117a 0x178c2be843316a2)) (q (w 0x405c50f86051432 0x41445078a1113de 0x101c31786e70dca 0x442c1f286250816) (w 0xbfc2a590508993 0xa4067839b0992 0x2314146862f00e2 0x2c5a9439b819e))))))) (q (q (q (q (q (q (w 0x1326206840902b2 0x27dc2648c791e11 0x1034077862f05ce 0x2c00a80d08a97) (w 0x3463d581b70022 0x342312c40f2259 0x17945a88575011e 0x10241f28625042e)) (q (w 0x18bc6d0854b081a 0x23e207840d01de 0x24fc10b8cdf13e1 0x24bc49188f7125a) (w 0x3c245d083228a97 0xb9c23c8a3d0992 0x37444cc43238c5e 0x206454088590646))) (q (q (w 0x44b410b8437102e 0x1034207840907ca 0x152c3178da12192 0xf9401480cf011e) (w 0x2082047c40f0812 0xefc80c43238afa 0x2adc068879b0d46 0x22aa068c2fd1f36)) (q (w 0x85c19144c99576 0x242450f86050bca 0x5442d43239422 0x3eda2a5c0110016) (w 0x1bc406080bf00d6 0x1b9c1914625809a 0x103c18184c90c5e 0x22fa191c3e50812)))) (q (q (q (w 0x344191895d0c4a 0x103404782fd0606 0xa40678409081e 0x1c406788c50062) (w 0x5fc067408f8736 0x23e047802901a3 0xc8e20584070a65 0x109445c82710851)) (q (w 0x14ca191c1230646 0x7b4191826904ce 0x23c0388029019e 0x22ac18a862483db) (w 0x2d442f282e709e2 0x22aa191c8f7042e 0xc8c17e83030c4a 0x3b54077893f0afa))) (q (q (w 0x103c20483e5125e 0xa742a24323881a 0x3f7c4bb83ad070a 0xc8c31781231b42) (w 0x7b4204840f081a 0xc401480cf0f36 0x2532038c08f00e2 0x2312047c41d0836)) (q (w 0x33c0bf80cf00e2 0x2f4c54b40718052 0x432c3e641ed9506 0x22f42ce90750922) (w 0x178c34b8373043e 0x28444f78a211432 0x1b9c37289fd20a2 0x33c14ec62f0f36))))) (q (q (q (q (w 0xc8e038828d0062 0x27cc1cdc2171211 0x33c1918b750dce 0x178c0f6432380e2) (w 0x42ac79e41ed87d2 0xbc432b8b571cce 0x7b417e842f05da 0x181450c83e90afa)) (q (w 0x27bc4d18a21143e 0x1b844fe90511422 0x13263cd86e70dca 0x1c44c380cf0646) (w 0x3024191c28d0c5e 0x1d945e68ea28a67 0xac42be8719143a 0x268c50f86050f2a))) (q (q (w 0x1b9c62c90511422 0xa3431783230a66 0xc8e0388987019e 0x48c24886971f5d) (w 0x1b9449690511432 0xa406783b10dce 0x3e9450e44918646 0x22643c4880f0d8a)) (q (w 0x3e4a299c5e3100e 0x39b412c867f0b3a 0xf3c0b382af196a 0x135c140831b07a2) (w 0xe2445e83850702 0x1e6c6f881ed043e 0xfa44f781230c5e 0xf3c18d90e083db)))) (q (q (q (w 0x7b421782ed0cae 0x28642be83e90a66 0x41441738a1f1442 0x1b9c37286e113fa) (w 0x18bc09183c90f36 0x33c248892103db 0xc8c03889870052 0x1cfc1d18fac885f)) (q (w 0x28643ca82b1188a 0x1b9c3728c5920a2 0xa3431781230f36 0xac60678323085e) (w 0x18bc14e81ed0991 0xa40678423051a 0x1c41e489870062 0x2b0475640318562))) (q (q (w 0x3ba20f6c393063a 0x3164622429d85ba 0xcf40f689a28647 0x42bc14c8a1d176a) (w 0x3d646e890170cae 0xf243cd841d0836 0x28648288c5907ca 0x18f20f6c6e70dca)) (q (w 0x2aa42f282ed1532 0x7b44848a5b042e 0xb9c57a8a1f0afa 0x7b61f289870dce) (w 0xbb635e82d71eb1 0xc4146862f03d9 0x1c401480cf0562 0x1c63cd87d68063)))))) (q (q (q (q (q (w 0xa4067817f0061 0x4c22b82ba8053 0x133c3cc403188b6 0x5fe176813b0d76) (w 0x7b61d6842102c5 0xa65be802920cd 0x1dd2146c6e513c5 0x9d477942b18e5a)) (q (w 0xbb42e187988843 0x179464c44238d76 0x124617186ee885f 0x3120bfc42302fd) (w 0xb5430f40c58f36 0x3f22264c2a50847 0x100430f44d7882e 0x76a299c3df07c6))) (q (q (w 0x76c7a6454582da 0x18b478445c382ce 0x163442646259e42 0x22f2217c42f03fe) (w 0x40822c6c92d20f2 0x24c448680a103fe 0x3f4a342c9c11422 0xc4c377c4170826)) (q (w 0x3f4a391c4450892 0xee41d986ef16d2 0x82445447238e46 0x255484e473f83fe) (w 0xd4c1b087108e87 0x1eae81187618f36 0x1eaa3d6ce830d09 0x25023d5c4151fa6)))) (q (q (q (w 0x35123e6c9d11556 0x404a3ebc46f0cd2 0x18b44ae47db92aa 0x1e6c3ed47e18f42) (w 0x1ff61ff8e6e8fb7 0x722410c4131cdd 0xab2411c273002a 0xa04062869b029a)) (q (w 0x5361208da8818b 0xab639f8e851155 0x20be4de80a11249 0x6da419c2990709) (w 0xb7466d84131b42 0x211e3178449088a 0x3f4c428c66b05d9 0xe0c1fb4867836e))) (q (q (w 0x286410a909121a2 0x1b945108909117a 0x261c067879b0dce 0x219c738836120ca) (w 0x415c318862f108e 0x53422282dd019e 0xe0e01484490626 0xfde364872302fd)) (q (w 0x540088d8f1055 0x19ac37586e50016 0x1e6c7388fd305da 0x1c8e18982dd019e) (w 0x1b9450e90d11431 0x24b44848021063a 0x255c50a89a31442 0x1b9c06789bd13da))))) (q (q (q (q (w 0x11143cd8723055a 0x5341c184490626 0xa482b83f7019e 0x32721c1c0cf20ca) (w 0x304c5f343f783fe 0x1c8e7e98b290e62 0x1e52423c7ad1201 0x195c3778a1d219e)) (q (w 0x1b240bf8d890ca2 0xb2c84748a3937a 0xf4c31e8531098e 0xfbc2f987870f12) (w 0x2cbc42988a31442 0x1f4c3e8880910f6 0x3b0c45e8a1903b6 0x28544d1892d1212))) (q (q (w 0x1b9c37289bd13da 0x8dc0fb90570d56 0xe0c1158241012e 0x33c8328029019e) (w 0x3e6c6c181b68707 0x228e3358f58898f 0x405a45fcfd3036e 0xee406786e7215a)) (q (w 0xa482b83830766 0x1b0c2e885328707 0x6dc30f89550f42 0x111c7cd8fd30806) (w 0xc5c59287fd1a16 0x1ff426345338482 0x111a263c22b135a 0x1e2247ec403046e)))) (q (q (q (w 0x288448490150be2 0x2e6c37886c50dce 0x14cc43780970c66 0x110c80383e503ee) (w 0x112401584c711fa 0x1e822f8d0651b2a 0x425a437cf9b1b06 0x251e31684470056)) (q (w 0x40cc3f0903712bd 0x251c2008655200e 0xef41dc83b310de 0x25c47e8d950be2) (w 0x14cc1e48f9b098e 0x6dc7e98f96898f 0x17c6115862f0ffa 0x1a5c35088ad07bd))) (q (q (w 0x166c1ff83571e6a 0x18cc3d08071159e 0x1c63cd8b9119ae 0x25e437582c50031) (w 0x5400890330a96 0xf941ff8bff0016 0x1e6c5c88cd70a66 0xb16189830d0ed2)) (q (w 0xb14222802b214d 0x17c43b480710c5a 0x14cc2638313061a 0x1f640ed8a7a80e3) (w 0xb1442e863c858b 0x3ee402a81610aea 0x16a430e81a308ce 0x7dc1ef8baf02ce)))))))) (q (q (q (q (q (q (q (w 0x3cd439d836306ae 0x2cec5ff85dd20ce 0x1b243cc8795088a 0xc342f88097080a) (w 0x335c29984c70626 0xa482b80cf0706 0x3f4c7cb87a08cab 0x22b65498a0690df)) (q (w 0x21bc316895d1842 0x401c73d90330e7e 0x20d428448fd87fe 0x1b1c59b80030e36) (w 0x16ec31e852708ba 0x2d745978853194a 0x13cc27a87d30fa2 0x22f480a8e8302de))) (q (q (w 0x285450f8a211212 0x25c7a686e713da 0x1f1c3198b9b20ca 0x23f422281f70056) (w 0x1aac66b80710caa 0xc4c18685f1012e 0x415c1c18533098e 0x187a001c029019e)) (q (w 0x1c67e98e6d1f2e 0x405a22ec209118d 0xc1d984f38dce 0x415c2638313061a) (w 0xe1c18029019e 0x8ac2f884010889 0x131e5038a0e8707 0xe0416e835310cd)))) (q (q (q (w 0x8ac0918449088a 0x5fa284c3a90f36 0x208a293c6c90dde 0x2552299cf9b1b06) (w 0x14cc16e8fd310a2 0x22b40ee453386a6 0x25c373892d141e 0x3dbc22e81c88be3)) (q (w 0x7261d482ad1ce2 0x39c41b090910be1 0x5340e486e7202e 0x243a0a6cb9d0752) (w 0x53483241c983f6 0x40408e82550972 0xdfc67e85fb0c66 0x149c2998b110702))) (q (q (w 0x33c1d4879b0062 0xa482b80030a12 0x36840d98794829b 0x247c492445d8d92) (w 0x1a143e68f890f5a 0x1fbc3f888090f5e 0x844844527812e 0x285449680219442)) (q (w 0x1b9c12789bd13da 0x149e04b852705f6 0x243c1f788bb2041 0x270c4998b89149a) (w 0x1172293c0970a4e 0xc6c13a8527061a 0x18cc0958b11070a 0x415c28480cf0f36))))) (q (q (q (q (w 0x111412081f7191a 0xea40a6844305fa 0x1c8a22ec0290006 0x5fc3cc87950cce) (w 0x110c18680310d92 0x17cc07687d282ff 0x28844848ec303ba 0x1b9c4de892d202e)) (q (w 0x1e6c1c0810120ca 0x110c18681f7191a 0x90404b845d02fe 0x14240a680cf088a) (w 0xa482b80030752 0x1b9c0a884c681db 0x3d340ee87d110a6 0x18b4120809703ee))) (q (q (w 0x7740b688ba82a3 0x24cc526890f07de 0xe1408081511386 0x25c0fb83a90f36) (w 0x33aa0a8c31b0482 0x42444528dc117ce 0x424c4df44c78752 0xd5c19584c68a4f)) (q (w 0xea43cd8b9112aa 0x76c5038526898f 0x82299c7af10b2 0x93c4de89ed142a) (w 0x14cc3f882fb0dce 0x419418d80971e9a 0x3b40a88275098e 0x3234018830d02fe)))) (q (q (q (w 0x90422182fd03ee 0x14241d4814d088a 0x33c01490570006 0x33f2010c45d0c5a) (w 0x3f1c68486bd07ae 0x21bc23586690cd6 0x10044118fd304e6 0x438a076c79b07fe)) (q (w 0xc9c43782b91fb2 0x2e0a0a6c6331622 0xf7c5a7819d0dce 0x2cec01541518bf6) (w 0x5fe1938fd512ba 0x5fc2f385d121c5 0x110c0a68fc702a2 0x335c1c180ed088a))) (q (q (w 0x415c3cd80211726 0x8601480030752 0x2baa076c3131359 0x109a0a6c3a9046e) (w 0x415c001814d1b2a 0x8413482670052 0x33d401480210626 0xa400180210752)) (q (w 0xe1414c8b8c829b 0x4ae1d4879b0256 0x112401580c51455 0x101409583a90626) (w 0xea4010814d19ea 0x2da001c0290006 0x1f4c3ea880915da 0xa60ff87248043)))))) (q (q (q (q (q (w 0x208a015c40120ed 0x68a05bc4170826 0x110a062c3df169e 0x26c3cb412b861a) (w 0x82c10288de829b 0x82c10e88d482a3 0x237487b88d482ff 0x3eca0cec8e311ce)) (q (w 0x111418583110742 0x1d0a1c1c23b088e 0x258222ec0151fa6 0x131e00a80110016) (w 0x814453830b11ad 0x2a8c48d45098412 0x7fc4694533947a 0x84447b45d1840a))) (q (q (w 0x36222e8c5d111aa 0xc5c12445f18d92 0x39aa2fdc4450886 0xc34774465590a6) (w 0x149e293908c8d7b 0x1b1e4718589143d 0x28646c48d0d202d 0x1c8e62c86e50dce)) (q (w 0x1c8c1d084130bf5 0x41da392c6350006 0x28d426347438476 0x1eb62c489ce898f) (w 0x13c44678589114d 0x372a3e3c63d0d8e 0x316450c8a1713de 0x1c9420c86e50dce)))) (q (q (q (w 0xe94705472596fa 0x1fbe185905c8f9b 0x28723f8c61f1f4d 0x35e46bb85dd019a) (w 0x27b41738f69141e 0x41443918a1912ae 0x20d637286e70dc2 0x111422181e51065)) (q (w 0x3172419c3a70f36 0x18c441a4851845e 0x20d631a800303a6 0x22a2391c3a10e45) (w 0x21be81c88d30436 0x22b646b82110a95 0x33342228da1016d 0x7dc31786350e46))) (q (q (w 0x214443740b7906a 0x20d405b83a7199a 0x1c945bd86350006 0x18bc09f8234816f) (w 0x1d0c4bc42358c62 0x18f4278807b0bc6 0x178c510407b8b6e 0x23d42c48a708e47)) (q (w 0xe0c2c488d68e4b 0xe0e1d583a10e86 0x20d6492882f108d 0x28844ab907900bd) (w 0x1b9c2288909125a 0x67441a903d1952 0xc31e885d0fb2 0x17e2db86351736))))) (q (q (q (q (w 0x1b1a0cec7ad11b9 0x1eb631a80030dce 0x4054507405f80be 0x131c3a188c0908f) (w 0x23d425889408e87 0xc346c1905090a3 0xe8437390171177 0x3d943168f0091fb)) (q (w 0x149c49749478c6a 0x149e42386850c5a 0x2e6c316908b145d 0x1f6429346858c6a) (w 0x149e342863d10ba 0x25264718ec318e1 0x21743ec86e705ce 0x18d400189470a4e))) (q (q (w 0x1dfc25888d28a4f 0x18d400188510be6 0x24242f98a208eff 0x18f44b2c6e712bf) (w 0x1b9c2c689bc92d3 0x3d9a2c6c85d0fb2 0x16344bbc63d0bc6 0x16342f187c69323)) (q (w 0x18d400189910e4a 0x1f6455588c48b1b 0x231642e80971e9a 0xc3404083571045) (w 0x22947b0879b1722 0x22964bb80818aea 0x211a462c58d118a 0x381c47149918dce)))) (q (q (q (w 0x25c4c886e705ce 0x7024ccc85d0fb2 0x267e3ec81dd0216 0xc04b89911e9a) (w 0x211a4c8c85d0c6a 0x428546258c4a 0x1b94427847f0e36 0x1554435882d106e)) (q (w 0x41f43ef810b08be 0x238c4f68d8b09ea 0x1b9c45e8a1f142a 0x7dc4cf88431126) (w 0x131431a8003128e 0x111411d86250bd6 0xc3e38f671e9a 0x8ec04b81f70c6a))) (q (q (w 0x1040a347df888a 0x1b942aa847f0002 0x20740ee87d50f82 0x13d459b810b0f7a) (w 0x285447189ed0f46 0x208c19f86e7117a 0x13147b3830d0bd6 0x210c3cd8b910c7a)) (q (w 0x20431a8003133e 0x25c3ef86251e9a 0x8ec4628991035a 0x23f4221844503ee) (w 0x18d400188fd0bf6 0x13c446340019822 0x6446e38823202e 0x18d4312854d0c66))))))) (q (q (q (q (q (q (w 0x18d40018249061a 0x20618b84428083 0x110c22280010082 0x1f1c2f187248083) (w 0xc4bb88a5028f 0x110c02083170c6a 0x2e67cd80b88083 0xc347d088c71fbd)) (q (w 0x6441ef83750172 0x18942a68a070c66 0x2e61d583a10c6a 0x259419fc23b0b31) (w 0xc4a3863d0172 0x1041d580010c6a 0x51e0a389768173 0x305c2f1807b1441))) (q (q (w 0x3ed4359407b8c7a 0xb6c17285a91cfa 0x3e6c37887a11c5e 0x1ec1c183171b6a) (w 0xc05c85b7028e 0xeac1d080010c6a 0x59c16240418082 0xc34279407b9b8e)) (q (w 0x25c124807b0173 0x110c22280030102 0x12c44ae407b8c6a 0x3b5446b90170c5a) (w 0x179c8284081898e 0x13cc2e181b8828f 0x217403d83a10fb2 0xcfc04b80010082)))) (q (q (q (w 0x238c08588468373 0x29ec0ed81d90142 0xc040814702ce 0x1ec1d087d90c6a) (w 0x206000804110ba 0x1afa0a3ce832259 0x12a482882b90d9a 0x284484816f0b7a)) (q (w 0x13cc53d8c17028e 0x2bdc3ec81b90102 0x217403d83a110a6 0x660880010082) (w 0x3b5410d830b1155 0xe841d3850911aa 0x40fb8445088e 0x33f2000c6350006))) (q (q (w 0x1e6c1a983612122 0x3da44af863c8083 0x208c212800080f7 0x43cd8b910082) (w 0x2064a389688083 0x18f20a3c6350006 0x51e0a38c170f5a 0x16dc41a8a7914f5)) (q (w 0x51c42e85270fb2 0x10441a983810202 0x2020a3c0010f36 0x17c31a80030a4e) (w 0x51c02fc4f3082a 0x2952020c0010082 0x32bc2f9858915b6 0x3f4c33689131d4a))))) (q (q (q (q (w 0x1004411897911ae 0x1e6c02083ff0806 0x41f286350006 0x17c20084f28083) (w 0x402083a10756 0x105410288d68083 0x1042e884111ede 0x10600086350006)) (q (w 0x1ecc387405fa04e 0x13dc2ec88fb0d6a 0x1f545978b170aa6 0x3d9c08081dd0fa6) (w 0xe1419e80970c4a 0x1a6c35281bb0476 0x1bcc22486c5053e 0xf943cd83130de2))) (q (q (w 0x1041d3826b04d2 0x18f42ee80010806 0x18d4001805f128e 0xc4411d84488103) (w 0xc4cc8080828f 0x1041d381470c6a 0x1041d381471e9a 0x1041d381471e16)) (q (w 0x4201805f0b1a 0x20602083a7028e 0xa6415289431ffd 0x257a0dcc3a704d2) (w 0x28820ddc6850efe 0x3a0a11dca2f10a2 0x247451082c58142 0x204373807a8617)))) (q (q (q (w 0x1ee31a80030c5a 0x322415586e70fe5 0x9241d387890d8a 0xe9c1f283130892) (w 0x8ec0dd8855165e 0x1ec42e87d90c5a 0xc00080410102 0x3604392407b8c6a)) (q (w 0x1f4459788530c7a 0x1b9c50841bb8fa6 0x14cc55182d28477 0xa7c1c289430202) (w 0x1e1c3c486c51912 0x18f442a8b2f074e 0x8ec18586351736 0x9a421390070f36))) (q (q (w 0x10418981bb04ce 0x17c040807b1736 0x18d4001800107ca 0x1b1c1628efe85a7) (w 0xc4c0dd82d3128e 0x109c80383e50006 0x4020826704d2 0x18d403d8b9b00be)) (q (w 0x86c46a40018102 0x814453405f8412 0x51c02fc05f1156 0x1041d380010ba2) (w 0x208a000c6350006 0x2e442228fa9082a 0x106112879b0756 0x105443387d71045)))))) (q (q (q (q (q (w 0x8942228fa90806 0x1054278874280f7 0x20631784c71422 0x3f4205cc0b9088d) (w 0x10543c388670f56 0x215459780b907ca 0x20488585e30c7a 0x18d40018f65044a)) (q (w 0xfec4bc40818c62 0x34dc685833312ba 0x3d9403d83a10102 0x18bc31a80030082) (w 0x10600082250c62 0x104040c3a715d5 0x28aa020c001044a 0xd5c19590910a9e))) (q (q (w 0x79418683811046 0x18c431784451b0a 0x2e63cd83ab1722 0x2f841a98e7f084d) (w 0x1e2438c86c52122 0x51e1f283ab0f0e 0x29ac5378e3d17c1 0x13fc18d82af0952)) (q (w 0xf441e985bd1252 0x247451081731c4e 0xf940a389d1145e 0x2bdc597823b0172) (w 0x217442988550f62 0x2e6c318879b0c7a 0x18bc1d586350082 0x1b9c7b440b98002)))) (q (q (q (w 0x18d431880030172 0x79422240b98002 0x3f54411838107fe 0xeac5c880b91e92) (w 0x432205cc0010f36 0x22fc3eb41478a9e 0xc341c0832b0fb6 0x1e6c222844303ca)) (q (w 0x19fc66e851e8377 0xd845f086570e26 0x1e6c1a990f50ec2 0xb1609f86310c5e) (w 0x6ec1628425084d 0xc05c8f65028e 0x18bc31a80410c62 0x199c00841bb8002))) (q (q (w 0xa5c5a4909d07fe 0x1e6c09f8333046a 0x51c0dd86310c5e 0x18d405c80031eca) (w 0x6ee000862f0c62 0x22ec3cd89fd0fb5 0x3d940a381bb0742 0x18c405c86350006)) (q (w 0x293a05cc0010c5e 0xccc7f48297032e 0x409c7b28147027e 0x99c1d38833084e) (w 0x1e6c02080b904d2 0x18c431786350006 0xc5c43740418002 0x238c10889088173))))) (q (q (q (q (w 0x112403d80b8827f 0x18d4001804103ee 0x22fc828407b8002 0x2e60fb8447061a) (w 0x2e47af886720a1 0x1ec1d080b90876 0xf8203dc0410002 0xb5443780b9830a)) (q (w 0x111c1d084f30fde 0x244a0a3c1f7088a 0x6ee45688d70422 0x51c20183ff0802) (w 0x431a800300f6 0x1040fb80810082 0x371a000c0b716fa 0x31d449440418322))) (q (q (w 0x367450c407b83b6 0x16b205bc6e70dca 0x3a944aa41478e72 0x105420884c68423) (w 0x10ac00080b6846b 0xb160498e00852f 0x29e2169c26d09ad 0x28fa185cdfd1632)) (q (w 0x1fea19ec9d102fa 0xc9c7de4383882a 0xe9c134900087f7 0x4ae20b812a884b) (w 0x3f5a21dc30d0de9 0x135e00882730016 0x284417817d1421 0x36a279c1dd03b2)))) (q (q (q (w 0x82439f88c71ce2 0x24040b789c081b7 0xca2104c1db2042 0x1b944764329823a) (w 0x3f4c451895489eb 0x2432284ccfd0656 0x152a293cc9d14f2 0x124422345339226)) (q (w 0x10545b44491861a 0x153e3a68f4e8a97 0x552126c24d0695 0x103c047415586ce) (w 0xd2e0098ae4811f 0xb4a2c6c62b1f15 0x88c0c142d38ed2 0x170e1d28fae8307))) (q (q (w 0x40222ecc0e31f71 0x1b9c33845fb84d2 0x21618780848c4b 0x17e2212c7690849) (w 0x9b47e445f986b2 0x19fe3318d968ce3 0x41b2342c7492049 0x306445746b3840e)) (q (w 0x1b5e13786d68deb 0x1c3a392cff307c1 0xd2a39fc6570e9e 0x1d1c65d434b802e) (w 0x21620580848e87 0x4332212c74d0849 0x7fc551477f9f36 0x1eae10b8e328f47))))))))) (q (q (q (q (q (q (q (q (w 0x95a0dcc74d0371 0x2632098c131025a 0x12f4290853b08da 0x148620087ee897b) (w 0x1eb66b680371d1d 0x1fc23d9c2db0c3d 0x227c7c347bd92aa 0x1f5e1388b290f2e)) (q (w 0x412a3edc2d50585 0x64469547df8742 0x1fce2ff89448fe3 0x30523fdc29720c9) (w 0x1164387482d8d2e 0x193469985b09067 0xd4c2fc837c8b63 0x230410088e686fb))) (q (q (w 0x80445445f99262 0x213e65188d4906b 0x3272428c4031cad 0x17f47b9486783f2) (w 0x7e441a45fda1f6 0x9542a74835909e 0x8440058011002a 0x1d741ff81b904e6)) (q (w 0xb741d5874d1722 0x5412a86908373 0x846139800b0022 0x5cc51b486b9fa6) (w 0x1fcc58a48a3922a 0x2912238c66d08e2 0xcc412c47f3a0de 0x26fc2be89c2914b)))) (q (q (q (w 0x160028dee915b 0x1bc205bc0b7019d 0x2cbc71f46a98d52 0x22ee3718a20915f) (w 0x299245fd0b100a9 0x72449948bb9176 0x18f20e4c2ad1186 0x7e448742ad8bc6)) (q (w 0x23ee11f864c918b 0x389a47ec5e3146d 0x201c57b83d11aca 0x174e28b85d29287) (w 0x251e1f7816d07a1 0x257647881f91231 0x33a4b2c3a11ce5 0x17a47d847fb8ff6))) (q (q (w 0x192c18b877e92d3 0x83445549778c9a 0x20d641a884f11ee 0x24b2427c6150c95) (w 0x22b44e749799292 0x263620b9076915b 0x5fe0a8817f124d 0x380a4c8c21b116d)) (q (w 0x8a45a149998446 0x26962f28a8e933f 0xf841ef833104ad 0x26b61ce88f09357) (w 0x175c27b85dd10e5 0x264446f48738bb6 0x26fe28787129323 0x27c64eb820b1259))))) (q (q (q (q (w 0x27ce4a8820b104d 0x26224fac47b1439 0x14e47ce4a038dca 0x28da291c52308d2) (w 0x2efc1be4a039406 0x194e27f865286fb 0x37f42aa89f514c1 0x148e2918e9493eb)) (q (w 0x3d6c5f982d70ce1 0x28be26784ba9447 0x29164f186e313ad 0x582527c3571cc9) (w 0x2b6a52ac49b093e 0x3a438b4a6b87de 0x8744534a6f81ce 0x24a44964a83843e))) (q (q (w 0x317c30d4a899276 0x240c10a88b69527 0x1b8c50f45258a4a 0x10d455083d0952f) (w 0x298a54cc819101a 0x80c4714a97952e 0x1eb600487ac9543 0x348a4dfc72f137d)) (q (w 0x15a20cfc00f033e 0x2dba2b4c45908aa 0xf1a268c46d09a2 0x96403783870246) (w 0x48e132826104aa 0x1bea12ac37b07c5 0x2ea4606437b975a 0x2a8e0aa90de878f)))) (q (q (q (w 0x187a555c5930ad1 0x2d147934aad861a 0x36920a7c239029e 0x160c4714ab78266) (w 0x129c15180529577 0xb7c04540538de6 0x319c61f87109583 0x36f2567c7470eee)) (q (w 0xa645eb4ad18d2e 0x2b9634286970d16 0x116c22c80171d25 0x58c1ad80fe95d3) (w 0x1b2409d4aef82ba 0x2bd6061899c95e7 0x2c3e4de86df1395 0x21a44ac876b12c1))) (q (q (w 0x209e0808137104e 0x2c4610381fd1151 0x2342590c17d0b75 0x31d459048d1812a) (w 0xfa461c4b2594f2 0x23a482289329687 0x27c4509405f80be 0x275c10f88bc93e3)) (q (w 0x212c54c4b4f9426 0x12b481e8e0496a7 0x24c40fe890c96af 0x237c0fc892696d3) (w 0x80c4694b839206 0x2e4e1da8fa89713 0x32e25d0c3971d11 0xacc5ab4ba98c52)))))) (q (q (q (q (q (w 0x41840848a7496af 0x2ebe3338f94975b 0x230a5dac72d1901 0x86654188e90432) (w 0x2842541c3131e55 0x2a4a5e2ca390dbe 0x2a6c573865709aa 0x2a4e5d4875120ae)) (q (w 0x30ba5e5d04f019d 0x438c4b64bcd89aa 0xc5c6214bd1899e 0x24071870a97a7) (w 0x254e07189528e17 0x3caa3f3c6310fcd 0x2e225ebc3bb1882 0x329c68b4b8983fa))) (q (q (w 0x81c45e4be18416 0x363a5f1c9d7125a 0x2fc6333826b0cd2 0x195c26a8d5f0c39) (w 0x2a4c3f98c0995ce 0x34b428287f2981f 0x32e43148a43181e 0x2a42607d0571526)) (q (w 0x1b246174a9188ce 0x302431a8c159522 0x2a4c6d08a930c6a 0x14142394c178c6a) (w 0x305c30c8baf0c2e 0x303e5499057181e 0x2a6a60bc7311fa5 0x13c7c24c0f981e)))) (q (q (q (w 0x1c441ba8ace984b 0x3aac2298e0f029e 0x41c45a28b030d3a 0x53e3a887290ee6) (w 0x86610c899113b9 0x254e2b289530225 0x26463a887291a1d 0xd444aa82dd12d9)) (q (w 0x357c388861d1d42 0x41c45a2899108a6 0x18a43a8872918ce 0x2b3e3508d2c9323) (w 0x1ca43b990711322 0x32e45498c0f0ea2 0x133c61b805c9323 0x3c6c8738bff173a))) (q (q (w 0x2d145488c090d92 0x1d443948c6720e2 0x254c4c88acf0c52 0x2d1483887731972) (w 0xf243a88c0f0e52 0x7ec00c405d9526 0x1c1c663847292a7 0x1c1e3a886c9175e)) (q (w 0x305a4c8c78b0e25 0x4ec3ca8313061a 0xf42567c6c91b2a 0xfd40674bffa07a) (w 0x106430c8ace87eb 0x16462c88b02959f 0x2f321cdc39b13ad 0x315260bca911812))))) (q (q (q (q (w 0x305c82b4c35975e 0x1d442ac8b8b1526 0x17431f85410c3a 0x346c5cc4c379972) (w 0x440c0588438987f 0x1a3c14c8fd30656 0xb84387871308a6 0x1dfc37682fd0f16)) (q (w 0x18f442e881b0942 0x2a2c61f857502fe 0x2e2c61b8d2d0c32 0x18fc31887510ab2) (w 0x2a4c02e8cb90abe 0x30dc6968d1b0bba 0x32e42ac8b8b1526 0x2f2a0bfc75100ba))) (q (q (w 0x106459d8d2d1116 0x5fe61b8a9302fe 0x5fc61b86191869 0x1dfa0bfc05d1526) (w 0x2d641a9841f05ba 0x3a841e48c4508a6 0x187426a8a930e52 0x1740bf85930a82)) (q (w 0x250e0b989429797 0x5fc54987691795 0x2784668884c9797 0x12b41f284190b72) (w 0x23ac59d84f70712 0x285c5c58b9114a2 0x2f2c6968a43146a 0x164c54987510bba)))) (q (q (q (w 0x1740bf85970b36 0xd4c6fa871294a3 0x1a8c35d8b9d1fa6 0x2e2e39487511596) (w 0x2e2a5cec3111e55 0x3a8430e84d5099e 0x2a4c52887290a82 0x2e2e02e817f0b26)) (q (w 0x2e2c30c8baf1a59 0x1740bf859714a2 0xf9c1e8405d9526 0x11143e989d51012) (w 0x4041ba88e110ce 0x15a45aa85950c8a 0x187442d878f0c52 0x4c23184650c46))) (q (q (w 0x5f418d8017001a 0x27dc2a6834b1256 0x186c3148aaa82ff 0x118c232875120e6) (w 0x15bc2ba8be088cb 0x344ea89f3104e 0x5c009845508b2 0x27e42a6834b1256)) (q (w 0x27bc4fb8a01095a 0xd2c14b80ce8697 0x1e2c30a89f90d76 0x1c5c387817f08ca) (w 0x116c22c845715d2 0x1d442ee83c900ba 0x235410788f680bb 0x28820bfcb831712))))))) (q (q (q (q (q (q (w 0x30c46dd40d381a6 0x1d447cc8629179a 0xd2e1ce88e6852f 0x15a648481f911c5) (w 0x24fc4da816f1ad5 0x24b22cbc8f31236 0x11ca30dc909112e 0x1745874827a05a)) (q (w 0x1b6e81686da912f 0x27ce18783151299 0x1882528c3371409 0x2b8a09bc285026e) (w 0x62412d46218c52 0xa041bf4aab831a 0x25625aac3330ac2 0xf120c6c18d0312))) (q (q (w 0x150467c4b83846e 0x319c70d4b898a76 0x2e2e29d85470e86 0x26f4492882f085d) (w 0xf941c88cd0885f 0x18f475088dd10ba 0x17742ba85410b36 0x166e4e18901042e)) (q (w 0x17454989c7182d 0xce41a980f0905f 0x151c4df85410e16 0x3024417861d0a76) (w 0x2ea454987511522 0xc0ce470b912e 0x10e440c88590c7a 0x82c4e18d9505fa)))) (q (q (q (w 0xe4c65c8631124a 0x225c54985dd1372 0x2ea44e189cf1336 0x2b3c385420b80ba) (w 0x82e44b8a930416 0x3c6c87390ed083d 0x1ca42cd8b450d92 0x36c456f459b9372)) (q (w 0x206630c870b9a5a 0x266c4e387510b36 0x225c10587690e52 0x82e549805d1752) (w 0x166e481889513c9 0x3022417c2310c99 0x3f4a44bca930c42 0x10242068acb0d4a))) (q (q (w 0x1b2414b87070276 0x2a4c30686110c52 0xa5e82b88970416 0x1a9647b82131155) (w 0x225c5498da11829 0x284a14bc29720ae 0x103c1fa439b8736 0xa5e54982970416)) (q (w 0x1aea1fac3131559 0x357c30e84cf09aa 0x53e2c9814e8e0f 0x40c244bc5411715) (w 0x2d644aa86a31e66 0x10242068c4508a6 0x1d4444b8ea10f22 0xc3148da10e52))))) (q (q (q (q (w 0xa5c1058cb90c52 0x156408948979526 0x1afc3f083d718ce 0x1e44204840d099e) (w 0x1d442a68ea10c3a 0x44e31886290e52 0x319c3d0840d12f9 0x44c29d85410e86)) (q (w 0x171c3338cb90c62 0x1ca41058751112e 0xa5c3b48a93052e 0x2cec38541139526) (w 0x1ca40898619081e 0x2a4c3a8820b052e 0x275c5c0892c8227 0x37cc03c8fe68417))) (q (q (w 0xa5e6ce811280f3 0x15d440d8d111689 0xf942dc8af9109a 0x2e243878ea109ee) (w 0x2a4410b829708a6 0x1ca43a885dd1202 0x27044e584ad1372 0x303c0a789c3137a)) (q (w 0x2d620a7c05d1526 0x1a74755845306ea 0x34b46d88b450ee6 0x44c3a8814f0c32) (w 0x271c5498c0f0e52 0x10bc067414f80ba 0xa5c40c8900852f 0x53c31486311386)))) (q (q (q (w 0x303c39487511396 0x1744e089c71526 0x2cfc4c7894c829f 0x18641288d2d1b62) (w 0x1422128c9c70e52 0x1b245ee858b0ac2 0x18a460487070ea2 0x2a4c0898c0f04a2)) (q (w 0x270c27888b500ba 0x26f40a78cb90c52 0x2d547e9405d80ba 0x96c03c8409081a) (w 0x146c0b88751026e 0xe0203cc7291fc6 0x5a42b08b450aba 0xccc7f1807908a6))) (q (q (w 0x1e6394875102e2 0x303c03c876900b9 0x280202eca930226 0x116c22b86df0d76) (w 0x27bc232870f0f16 0x1d4402e845b08b2 0x1e658886a480bb 0x247a089cf15143d)) (q (w 0x1cf209bc96917d2 0x203a0a7ce511f9a 0x76a0b4c3d117d2 0x21343ec817189c6) (w 0x20ca128c4dd0b7a 0x2a8c491429788b6 0xa8422e43d7a086 0xb843b987790e5a)))))) (q (q (q (q (q (w 0x41c485f8ebd0d42 0x2c642ab442f8e8e 0x2c0c619842e88cb 0x18442ff89450cce) (w 0x1d1c39482970c1a 0x1dcc3508b02885f 0xa5c217859320e2 0x152a217c7470e52)) (q (w 0x225448044dd847e 0x14264e089bd1396 0x1dda2acc1a11831 0x186a2aec79b0c86) (w 0x283c5108a1109fe 0x76453c903e8b27 0x171e04a81dc8b73 0x53a30dc0330f59))) (q (q (w 0xd741e0414f8c02 0x1a86315882e8783 0x13360b684cd1d35 0x4242352c0df039d) (w 0x4e2383c3a51ed6 0x207a385c007001e 0x207a06ac52901aa 0xd0a29ac535018e)) (q (w 0xd0e140869b075a 0xeb662282e11915 0x40c0a480c703b1 0x28743738994818f) (w 0x1dfe3bf864a8207 0x192632481bf02b9 0x192a3d6c1971c85 0x355c41f47e19f06)))) (q (q (q (w 0x1e6473f841e9033 0x207e12190b2883f 0x33ba417c22b03dd 0x89c76043a98752) (w 0x225627b8fe29067 0x3fbc38d8b1f1875 0x225638c8894912f 0x155a4b4c00113b9)) (q (w 0x2bb458b83710842 0x1e6c7a844218f36 0x26fe0b688a0932b 0xd643cb4a93863a) (w 0x1e6c39b87771547 0xf1e1e38ea2955b 0x1bc2077c0ef127d 0x16fa567c6ed054a))) (q (q (w 0x2d746984adf98ea 0x3bc46f14b1187be 0x5bc56f8c9e9633 0x62c35285d4967f) (w 0x1a9625087748317 0x67e161807d033d 0x54a568c74915a1 0x26725a2c7490d2e)) (q (w 0xf4a5aac8df021e 0x2bd2168c2d10596 0x184444f40b18162 0x2d6610184b095eb) (w 0x107a5c0c31d06e1 0x2a7c500441f9816 0x2e2e2ff90f89713 0x1a5c5d4c1531a11))))) (q (q (q (q (w 0x5c00c4baf8e92 0x67c1604bcb8026 0x2cf46f48658833f 0xb063518b650e92) (w 0x1cdc16083ad202d 0x16e44e042c19902 0x1d343e645278a4e 0x1f3652e89848b73)) (q (w 0x1f324c2cebd08e5 0x80c5d642c18582 0x47608e80ea975b 0x25125eec2470891) (w 0x1e6c573860d0f16 0x2f8632b86290c4e 0x36625f4c60513ad 0xc445ee4c098b06))) (q (q (w 0x303e2ee90ba97bb 0x29fc60ac20318e1 0x80c40d87d9086a 0x1b6620686d894ff) (w 0x16ea60bc1fd1211 0x326442d4c318bba 0x30d600680131402 0x1de24b2c23f12c9)) (q (w 0x302613c385184e 0xc4c8054c378116 0x310621183e0987f 0x3fa53eca7d03b5) (w 0xd647d545498a92 0x31a6315908698bb 0xab2158c3b50561 0xf043bc4c6b99c2)))) (q (q (q (w 0xed422143c18ee6 0x31fe122800298f3 0x33b407485cf0a3d 0xcbc3b083df0e2e) (w 0x322631580028ec3 0xb541708f1b1631 0x102464d8794992b 0x328e8558b02993f)) (q (w 0x2a123f0c2390fc1 0x1bc437682fd0d26 0x329e1cb8ee2950b 0x32be8488e1d0441) (w 0x27ea39dc73b2069 0x439c7788bbf0d92 0x32d65d8844293f7 0x14ec2e480e90a3d))) (q (q (w 0x26c427f8e248b93 0x26c64d989a71346 0x20fc806875f1d45 0x2c5c42688050232) (w 0x20fe27f884910fa 0x20a2553caa713b5 0x325a2bbc5770af6 0x1bc22bdc8131112)) (q (w 0xa842114c978d72 0x1a3265dc447088a 0x1d6a663c74f0cb2 0x19142534cd18e62) (w 0x1dfc32644a79606 0xb341a68bc28c8b 0x31c0a482930036 0xb360ee814b0872)))))))) (q (q (q (q (q (q (q (w 0x10d21a6c3e52149 0x29d421a42cd859a 0x29d670f8e288eff 0x26e25b4cb6913b5) (w 0x26ca5e1c9cf0726 0x240266ac93d1636 0x335e47b890d1a2e 0x2a9e4e08b69154d)) (q (w 0x8820a8c15113b9 0xaf460342218e92 0x120c3464c078f5a 0x229c1cb88ce8907) (w 0x1d9437c855299b7 0x35ac3ea8a81162e 0x33762c181091142 0xeac1a081b90891))) (q (q (w 0x337e57e89468373 0x3bb2023c293008d 0x2c4c80642938e9e 0x160c589c10f0aaa) (w 0x40d435b8fa699c3 0x1d3c381870d08a6 0x3d6c16a8d9488a7 0x1ac045470397e6)) (q (w 0x22e8748d9480d7 0x8946668bbf1975 0x1c360c2840f07c2 0x1ca05cc40f0171) (w 0x2cd4646407381ce 0x11141a88cba81cf 0x57c2518c2c966b 0x16944c944a382b6)))) (q (q (q (w 0xaf476845a58b3e 0x4642328c209327 0x29d63a68a74985b 0x447c36e86c91711) (w 0x1b944c146dd9056 0x260c5bf83989307 0xcc412c83790e9a 0x54610181508663)) (q (w 0x1d3454d86970d1d 0xcc6198803b06f2 0x40721ccc6110db1 0xccc3a686591d6e) (w 0x315411046d986f2 0x1b2435f8be7096e 0xccc36c82bd17e6 0x1d345c883310026))) (q (q (w 0x39d480d46d986ea 0x2f9c4aa82b7019e 0x1b6453a8caf0d46 0x1d345c883270666) (w 0x4072198c33106ea 0x18b409c46d997e6 0x1a8c53a49838006 0xc9c1998955075e)) (q (w 0x17645a2826494eb 0x2e3c1ff83fb057a 0x1d7475288230516 0x172145c3ab0f36) (w 0x247c48c475d970e 0x3b125bfc31b0656 0x2efc30f4b878afa 0x20b40ab4b8f8536))))) (q (q (q (q (w 0x43c2aa482d873a 0x2c742ab4c8d8afe 0xd0420281b8995f 0xd0661987788373) (w 0x18ec52781bd0e49 0x3272392c4051f4e 0x358c50e4c9d99be 0x238c4a48d7f0fa6)) (q (w 0x9141f285e9143e 0x288448481f70aba 0x310c7c7835306c2 0x1e6c1d08e4512ca) (w 0x28440be8629141e 0x18ac49689bd0c4e 0x22bc3e94353816e 0x111c1d481f71292))) (q (q (w 0x17a437886c505c6 0x26f4315892d1442 0x18a450786271422 0x2dc3fd84dd1212) (w 0x1b8459343619dd2 0x204067823f084e 0xd4c1b090171822 0x19046bc40818ff6)) (q (w 0x358a1a9c7fb0fbe 0xfbc2f48a1d16fe 0x2d741a98a210b26 0x1b843e98a1b1012) (w 0x259448481fb0a8a 0x33c45e9017012e 0x20418683170626 0x24b44de8a1102fa)))) (q (q (q (w 0x1fec31586270c52 0xe12040c0b70f36 0x1d342a783318662 0x190c3fd43618756) (w 0x6e41d58b310fc6 0x6e60408f4906c2 0x6e4212828b0f39 0x3d2453a8feb0702)) (q (w 0xeac5c8876906c2 0xfea0dcc0810e9a 0xb4c608901706a6 0xa2e05b8081080a) (w 0xffc1c085d904bd 0x1e6c80b8fd50742 0x97e0408a1713de 0x31fc4848fcf11c5))) (q (q (w 0x2d1c5078d0b09ba 0x6e450f8a1d0f36 0x189c508862b125a 0x2043fd828b1442) (w 0x25c6c5428b816e 0x2f7406788e3117a 0x97c1d383132016 0x24b450884ff0516)) (q (w 0x189c5078a1d143e 0x1e6c3fd862b168e 0x33fa05bc1b9016e 0x3f9a0dcc313171a) (w 0x97c18684011dba 0x20405b83330372 0x24b2040c0b70fc6 0x3f4c5a540b79542)))))) (q (q (q (q (q (w 0x1d4c62782d7171e 0x37cc1ac829b0666 0xccc3a98381070e 0x97e1368ef48373) (w 0xa2e3a6833106fd 0x7d213fc27f075e 0x189c4c143318bb2 0x19ac3d943538c5e)) (q (w 0x147428b813886b3 0xd861ae8c468273 0x240c49381fb116d 0x18b42e9407980f2) (w 0x5460a1815083f7 0xca21bfc2b91ce9 0x181c44f43298746 0xe160c089988703))) (q (q (w 0x1b721a1c3150685 0x18bc72a4387801a 0xe9e33384708743 0x1c1a1d4c4d509a1) (w 0x100c07343ab8e9a 0xfee3cd876081cf 0x36f2212d02d185d 0x22c175442782a6)) (q (w 0x11c60e984f285d7 0x1f72268c4671799 0x7f426644dd849e 0x13ce13689fa899b) (w 0x338228ec0171869 0xb7464a454f872e 0x16962d385a48abb 0x3522e9c74915c9)))) (q (q (q (w 0x3c60340d588a2 0x17a63a68c2688a3 0xe1a158c7470561 0x11bc26843878026) (w 0x13465a28ad088df 0x19ae1dc83b30015 0x1b767b680611841 0x1c4a383cd9b0aa5)) (q (w 0x308c77b85c908a6 0x3b8a3b0c40507be 0x2a401f47b38afa 0x1f765fd8922807f) (w 0x308a33bc67708fd 0xff404047df8e32 0x1f8e66087928103 0x1ef23fdc4131c25))) (q (q (w 0x423dec4051676 0x2502038c0711f32 0x13fc6a148af91a2 0xd2e1a58a3c91a3) (w 0x17462e888c511d1 0x268a462ca4f12a9 0x3b8c2b2839721c2 0xd5c50f86c71a32)) (q (w 0x1d4438c872d0e66 0x248400188e3040a 0x178c52e86570c62 0x415c0678d791442) (w 0x284c3168a110eba 0x3d622b2c62907fa 0x143c19781d71dae 0x159439f87110ac6))))) (q (q (q (q (w 0xff44f7875104da 0x415c0678a5d0cae 0x1b3c68e90168acb 0x75c239869b1dae) (w 0x285c4f785630a1e 0x2974282865707fa 0x158e2b280cf20ae 0x1b2c37884c90dd9)) (q (w 0x1b1c63544c98d9e 0x1b14510872b0bc6 0x132409d8af308e6 0x15942b1870f0e32) (w 0x297410286570a0a 0x415c00180cf11c6 0x27bc5088a13142e 0x18b43a8892107fa))) (q (q (w 0x400a2b1c6290c62 0x1c4614985658532 0x1d767368bed07c1 0x6ac0d2806d03a1) (w 0x57c120805480db 0x1684345405582c2 0x5f44de41618d36 0x38920d2c92d1422)) (q (w 0x134c35d41ab82fa 0x1f7449f45a189b2 0x25265e1899a8fbb 0x226a4b2c4c915e5) (w 0x35ea44dd0c305c6 0xfe44e849838726 0x24d21fccb751202 0x1b40e549358e62)))) (q (q (q (w 0x1c8e3918a1080db 0x26662eb8eb50bb5 0x27ee02f8e710391 0x219250bc3e91c81) (w 0xd643614865903a 0x133c09d46c38d76 0x6ba53ac64f0d76 0x150470a4aa180a2)) (q (w 0x277410988c295a3 0x1732292c525121e 0x1c5a2e6c72d1a0e 0x175474880e104b6) (w 0x145c67484b90ada 0x18f20fdc56303f6 0xb3c3d241b5836a 0x10d414887891c96))) (q (q (w 0xb1c26e4517886e 0x2b961e883cf00ce 0x2c9e47b83e717fd 0x17f2265c4cb0bed) (w 0x40f432d45f78c4e 0x389c57d8c0c8bfb 0x4de18e81368cb7 0x112422283ff1ee9)) (q (w 0x1f741cb88d5048a 0x1f7649f89230712 0x35a257dc4ff1801 0x1b8c4714b3198ea) (w 0x24ac4a9885a968f 0x216e0068013002e 0x11024a9c413218d 0x2a845814b4b8766))))))) (q (q (q (w 0x9a413583b91926 0x9ae308860d0c2a 0x2dd654d82e11889 0x2dfe4d38a931261) (w 0x2c125c6c3931509 0x2a8422e4b8f848a 0x19c45ba86d69543 0x7b40dc81591172)) (q (w 0x76c080824b02ce 0x18543cd820903ba 0x24c431f86410c1a 0x27dc51a86290c56) (w 0x3e406241ed8c4e 0x8260d7816501ba 0x8242528acb1789 0x10dc4e0838907ca))) (w 0x25417e84cd0872 0x284448689db16d2 0x24b9262 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1004403328727646255),(1,15034212505),(2,1338782651207984607975840436797446),(5,1026919682631073927),(8,1026919682631073931),(10,1026919682631073939),(12,657604719695413264),(16,86742604520875811462660118),(20,29319808829440772280672285),(21,869297544030847121),(24,15772180666),(28,9039909005499762663605),(31,59847953101607829880504455),(32,986391135013740701),(33,693282995252667918627511648273),(35,9740205157030922625030),(41,70125667436420721613602950),(42,4381495708741934918596408827347078),(45,15503532177),(46,133605495619799),(47,1008893188151312417),(53,918828892453724301),(54,4462669911486872350414054800654482),(55,74356096071763240099594374),(56,1058465771280498856),(57,8043586647342552670351),(60,864778000343892001),(61,264946977058585738679398121486),(64,1581239),(66,1058448728380383377),(69,16980467881),(71,1139514620849135674),(75,86871082655759),(77,616568497505045712391198146712),(84,10604380303),(85,963870386419859607),(88,1116998272919207993),(91,711652309243273249),(92,1139513521471742109),(97,1116998270905163831),(98,65893393987040002270527634),(99,708186330525489717430808944659),(102,1282437145588709876344517400990511179273355296),(103,46),(104,14967037982),(105,1134992873239355453),(106,2028471242300489109506482273075206),(109,477896845173195353846318374943),(110,116560246309013),(115,7121285480150742540412),(117,571997215149653851487989866646),(118,106114214781081),(119,1139505274328907806),(120,139104597401788),(121,15704719384),(123,309521583664748077786442694688),(129,1982578),(131,9297861641219789971484),(137,1135043461780512846),(142,571997215149653851487989866643),(145,5030646706844929297514140911353990),(149,139101174431917),(152,7158160953350030549130),(155,37783396492986988307603485),(156,73450324165839400142561414),(157,1062978719844090060),(158,963870386017198219),(159,702645111263707169),(163,616568194535689516738900566168),(166,5132066198221377662967195737981080),(167,4908915121298927841069898204201117),(168,1008911871862104089),(169,135255501365443),(170,711652309847171095),(171,2031736),(172,9335079425928473149594),(176,1108015266209218729),(180,309521584070553912365539541018),(184,1288072926284996634),(187,122407096840658888262115334),(191,864778000343957537),(193,999886538987937931),(197,67103500542396034423349388),(198,842259452384034894),(199,139101979648157),(206,9150422813660022513722),(207,73148646162831089302077611),(208,878304192523108507),(210,981886983951990811),(211,122060556427459),(212,981886983818403975),(213,104576031409769848825667615),(215,534854176828936409132123234440),(217,1103507265045233832),(218,8276094665860160089353458796740640),(219,71032804622058760063746207),(220,1094477526070411414),(221,54408008319310178454085665),(223,121508115734677),(224,10200932376),(226,66801121396443998319747208),(227,215421213946507966182341214239),(228,1008893188419747873),(235,1094503917638443206),(245,2072752),(246,5801395612314561740227414690365454),(253,609139950242909310945263804610),(260,296762117411280890821627682797160093655176),(261,475416730533405106881914126350),(264,609136323207223068872374845608),(268,1008911879848984609),(272,136904701575352),(282,8043649714780571410522),(285,14630469679),(293,239475540686010694854362560071559358025000246699573265),(294,1819518574713471015),(296,3394610780561505247258),(297,194620672491619),(298,9113533846159560491159),(299,873792345753075846),(300,873796743799586950),(301,124804368777350),(303,9335142475223409205418),(304,873791246241448070),(305,873793445264703622),(306,873797843311214726),(309,626465670110090427011580559513),(313,107214464712872),(315,11437526291494759424041),(318,10847144907794660253719),(319,1121499123834757255),(321,74357682703446403389423751),(323,100066833784966),(324,126456052383911),(325,1121499123901980838),(326,126456722620463),(329,1094503917638443174),(331,135256306770115),(334,16980091053),(342,12987070831177367224352),(344,1121529913448865973),(346,10994736874783114616842),(349,1058470170803519626),(351,102266125508746),(352,139104932790350),(353,128654404575370),(354,2332702436106670014641409597054993),(358,239478555724302879372056982676053456799775627191435274),(360,1414190210337841178),(361,139104462839981),(364,16711491729),(371,122601586933790),(373,1139539913643294865),(374,1062978719843852474),(375,76472675473257231524511897),(383,122601586679838),(388,247603725700719154157431570448),(389,284753715345052498618726211606),(400,14966013982),(401,139104932913199),(402,11289920815357093109778),(404,1107986125795041427),(408,67102319806644185816260750),(411,8965991420966902775942),(412,837769598330101906),(413,1089971177462849682),(414,9298140900131283918875),(415,106115489833105),(416,616568497062341871219030638776),(417,1040432130579177617),(421,9150566928847628410937),(422,57123921881760154756759566),(425,1004423123561496710),(428,130304208887976),(432,614092313313290003285789638808),(434,12987052816778924843040),(436,37783211944482009621430304),(441,75264155229773255257055264),(443,9187519002831255437463),(445,1445719259778662482),(446,57128644883333043824279686),(447,129207784399021),(448,1139547061408719053),(449,8412584596254762442891),(450,8191178614880561422481),(451,139103657549970),(455,1544764912113598486),(458,117570471193471488694116358),(460,1139534414541709485),(461,1008911880116879393),(463,16577749207),(464,986403780672577695),(467,9335160520411398807766),(468,8929291606847599067341),(469,1121523313090666662),(470,16711999661),(475,12214255663),(480,616568497062287809880083726488),(483,287236849089221411937397956634),(491,963870386419859479),(504,8966171565502290632876),(506,1026926829993599147),(507,10551974491763392094230),(508,1135009371148263485),(509,8966135555948537143477),(510,79),(527,9335115471768258035868),(528,8539466439748039542110470267093014),(529,1026919682966642856),(530,136355281420488),(531,9076843046387410739414),(535,1139547611231690973),(536,9150404801458388541468),(541,129757942915245),(549,1008928922748977238),(550,10551893420373096783894),(551,139103992979549),(552,73148682898672905106964619),(553,9335165024010891698363),(558,609139949984645883962880000168),(559,14794739153262386675778),(562,1292580927314640918),(567,136354878693581),(568,86446239720557494717898774),(572,1004402778501988382),(575,12027736546106405347334),(577,8560329705973458714759),(579,117661167575174),(580,126454440779806),(584,127556302250144),(593,4624936620792319960538468557439124),(595,5132024102819174781977622345949320),(600,86441406191725022686732313),(605,119860459298954),(606,599233709365912283561411625098),(607,76473228605323876575412256),(609,269902967976462551764787347462),(611,981883686357368922),(612,1058471271925915828),(613,2211030263823540322784191168659484),(614,19647221500728248306376718),(616,1121523315976642774),(619,1026919682631073959),(622,262473513392659557448776220682),(624,12617969311018599497743),(633,139100771786933),(634,126454038126616),(636,15704752156),(640,2028466291749516073564784185065478),(642,1094503917571203273),(643,916177787583101432530488442964),(644,4746623645332425715597820526059534),(645,12470512453668838203410),(648,9076798001594171072659),(651,64475265903537215234865257122017591328),(654,856725236540863406909151633439),(655,981902380739747986),(656,869297544030838929),(657,4990071994998751012456905913286790),(658,1008911880117420065),(659,86446239720617418101612566),(665,810742502202245148),(666,16617236399593237087901235419493253126),(674,10551803340134145040398),(676,995394484165582994),(677,106114483224733),(679,36574249186331140179812377),(680,12618090910408166268998),(684,8191340764260302307484),(686,76473745411448850015985837),(688,1121521114201645228),(689,16309280983),(690,15503532199),(691,1139513522210095258),(692,702645109988270111),(699,123314123386405015691821122),(700,1139539910891774106),(701,15200662100674456322073),(709,15772000401),(710,123709823377553),(711,9076843046386672410790),(712,76472970819354333613318338),(713,856730677555863145197710762062),(715,708176662587380121594640662619),(716,106115489857681),(717,38883813485617791311710777597212483598),(718,129208186937489),(720,129207784546445),(722,626470808561485763232178651289),(724,981871590655615111),(727,9150580475388960710808),(728,74961702850856956573515928),(729,819754099772031030),(732,1139547609419407541),(737,1121523862846480534),(739,10551893412126692392977),(740,121510397894811),(742,1121529913650462901),(744,8264852999535111446559),(745,136904701657270),(748,103366643605651),(755,1058452027854921882),(756,75264192524140601371189414),(758,123314123386407213708361757),(760,1139539913844727977),(763,68917073739262014017183889),(764,8043492068451037167649),(765,9298280542513239957673),(766,26255417257404275837624191931625431062),(769,1139544312226996437),(770,1116992768381034553),(777,75264044999740252650471581),(781,74357867130350348140667015),(783,1026919682631098536),(784,15503990999),(786,1139547607003177007),(795,8154447280511064170674),(796,1108012517094400166),(797,1139516821147566234),(802,1013431974969606304),(804,4564091871487704361947860422541448),(809,111829881547431942942285874),(810,1855604549021794336),(812,16242262243),(813,2332704912893258541233834354253850),(814,16712130787),(821,8412584594056007590023),(824,1139547061408465069),(826,123709823836320),(827,98531328466168114862940166),(831,32947139672586426409041964),(834,1121523315976356008),(840,9076838540038198575238),(842,1621353597059530792),(848,123709554942097),(850,9187586568370672705720),(852,76171477274750966398550184),(854,282270278373146871828672757766),(855,103),(857,2398328957001978265617),(862,16980123821),(864,864777994169081871),(865,1058470170803470504),(867,1116976276981882958),(871,129207784546474),(876,139103657803946),(877,1135044011000389853),(878,26125345419253054536899987026500122338348511674374),(884,1819512530419695662),(887,1139535513248047272),(890,68916963058801972490772634),(897,139103993348282),(899,42041297796418856933272514776873041942),(901,963857191877664907),(902,9335079428127496331421),(904,1094503917638443177),(910,13872496542212319518776),(911,549957784193497929607120731413282958934050),(912,5301854223),(913,1135026959375114318),(914,626459019985033346628990541982),(915,2515308503280075497729613917339700),(925,9335115467920034455733),(926,73148535482366097423524041),(927,1099011915513651410),(928,1117027414004367540),(929,1121529911972421813),(930,76171477328801312108085426),(942,8670987648018660417706),(944,76473561196225635710099634),(948,16980582593),(949,264946977058585753522872246294),(959,19647258430245742634549270),(960,1117021362931564587),(975,14351864145614343323654),(976,564566551271195428713596698780),(977,3579078226246335963158),(978,14315123789751604543522),(979,14942159955973048975366),(980,15089733908562725388294),(981,4612122915974116999197),(982,1058448728715944075),(983,3514655),(984,3547451),(985,36574286124867380379582496),(986,3285257),(987,856727654281533940799067652122),(990,9334921798841533825192),(992,3449113),(993,3514649),(994,3547417),(995,106394622395774242019573792),(996,136904701354157),(997,16979959953),(998,1884238),(999,139102986543292),(1000,3383583),(1003,626472622208429056065789198517),(1004,3547423),(1005,128654740119690),(1006,74961702693213374610087966),(1007,1139531664957333621),(1008,8412728729586524987545),(1009,16980541660),(1011,1040450275608092807),(1013,15089914059146635075594),(1014,3383599),(1015,869298093786652817),(1016,986394433817034909),(1017,15436873824),(1018,12618009843415447429145),(1019,3186995),(1020,76472970760795992041685149),(1021,1139544311153041589),(1022,869297544567718041),(1024,16926990841650492131688462),(1026,3547447),(1027,3383611),(1028,3416379),(1031,14020088512500852293692),(1032,215418493826497826570983694353),(1036,56830298138663674387236916285111795743),(1037,3547457),(1038,3187015),(1039,68917073743771113484394641),(1040,1139516820744831129),(1041,68916999794653686249390248),(1042,14942313105852063088706),(1043,116561924391106),(1044,15052993570294320398402),(1045,1035908187906162790),(1046,1040367251876093977),(1047,8191223650876633850006),(1048,626472924218563573681246240962),(1049,8302034735101583270038),(1050,711654513233231905),(1053,10551929453568162258970),(1055,859166961513258265664530341919),(1056,3514711),(1058,138554170466505),(1059,122601586999374),(1061,3514715),(1063,1139534415682338973),(1064,986394433816969373),(1068,3514721),(1069,878288799226003489),(1071,1116972981198831736),(1074,2957639),(1075,10551803339584254976022),(1076,1053922586415644778),(1077,74357461329000122922926248),(1079,702645114417979425),(1080,9335110970919423123616),(1081,4503237210804313755287719671758870),(1082,9334921798841869369497),(1083,16577749175),(1084,1860050425496748082),(1085,3416435),(1086,3449203),(1089,1139541007517171728),(1090,107),(1091,1139547059864952989),(1093,16980189263),(1094,1135037413930401964),(1095,26296350451642499535708185),(1098,1094477526070108243),(1099,309521584070549423609117614102),(1101,1139547611231649965),(1102,69823509818040105039192202),(1103,1139547061408727245),(1104,26296202859679909463449626),(1105,8486484144393913065499),(1106,7158178974346951868550),(1110,9150593984536695742522),(1111,9297870661063897899023),(1112,1179664),(1117,16913318012),(1119,792725903058739334),(1122,9335079442970366541992),(1128,10588949062850072731674),(1131,810742502202212376),(1138,963853886832238615),(1149,1013431976446140573),(1150,8486484127351483146333),(1154,139102986281117),(1167,11585118278274758623261),(1168,1294366),(1172,12765628834750780792858),(1178,1139544311152943261),(1185,8377244306560908820678865173569565),(1186,74357941011906633402073300),(1187,11585118260681968443421),(1188,9150449853955188408377),(1190,837768498281513018),(1192,864771402066083904),(1193,1139534413736353945),(1194,1026919683100868776),(1196,80273610948686),(1197,1523770),(1198,8928926776787827171359),(1199,1134992874514653262),(1200,981864992377716826),(1202,9335110972568959140020),(1203,1013431975707672733),(1204,8265145753304180457519),(1205,11806208973589243494429),(1206,14832738480),(1208,103366643630131),(1210,7896026202252887867535),(1211,8302034738952155693201),(1212,708157923351723369901733822496),(1214,139104597016749),(1217,96718677800160054364004384),(1218,9187541523577970458818),(1219,1753174),(1222,1139516820207960209),(1223,1121529912375042229),(1224,76473634983214576811262130),(1225,1058449279075737739),(1226,136905574047913),(1227,1139543762404065481),(1228,73148203427459771806204050),(1231,8191196629278802469009),(1234,284755528844466903997535723542),(1237,58639839069354975732777094),(1238,8928908745346887721017),(1240,856727655831627946571497652250),(1247,215419400557778545337688121373),(1272,1008911880251097121),(1273,837768498616868922),(1274,103372086837060417840930838),(1277,8265010639266368323617),(1278,16510656726),(1281,15436824666),(1282,1053945129088532618),(1283,871585959133831136440144814112),(1285,9799024774),(1291,37782916774043986778521632),(1297,9335169527061300396218),(1301,15436791894),(1303,121510666264714),(1314,15436611648),(1316,846824135148410040490903928854),(1319,139102986346675),(1320,73450877491616360816525446),(1322,7416487435122425118868),(1324,76169411027718040785748122),(1325,981870485908709403),(1326,1884207),(1333,2535600816706162261670368614023197),(1335,1108019114163789971),(1337,2629919),(1338,71335294344914990272282784),(1339,9150621011629736509529),(1340,10551947470165694996502),(1341,10603585566),(1342,19647110820264355939172366),(1343,1072112597870639041122626953241),(1344,3449209),(1345,136902151053472),(1346,8707408202121857138720),(1347,8264979067335235330075),(1348,104580717184511244448808986),(1349,8412692696941886718105),(1350,3088671),(1351,284755528881373903497283764246),(1352,1008927827197239452),(1353,284752505349182113926925770781),(1354,3088695),(1355,16644882552),(1356,8681480432176133911903036615426074),(1357,230),(1358,36574286084320138245832736),(1359,15839617219),(1360,184101253323800562191603673784132097702607393073103001),(1361,1139544860908789941),(1362,86441553801713007995387935),(1363,792347518684199853932508037176),(1364,29319808829428677921341469),(1365,1022419930287661190),(1366,9335174020214560587957),(1367,1008911880251637793),(1368,968374535870169230),(1369,11437526296992653131814),(1370,11806479192865622130736),(1371,8191322730618527293575),(1372,10551974489564368805902),(1373,684613669787197518),(1374,139104596893867),(1375,2629947),(1376,918831641232777354),(1377,309514328670813196232205615135),(1378,1013416029701980302),(1379,1891529437762207758),(1380,8154325639884241059904),(1381,16980467944),(1382,123709823869088),(1383,1933481),(1384,8560316192426871554242),(1385,139103993348298),(1386,19647258394216945615552526),(1387,10588976081698453446681),(1388,1013431975439237273),(1389,309521584070576447957808676896),(1390,1121520017172799521),(1391,1292583126337929242),(1392,1139513522008596634),(1393,15503966423),(1394,52174349017582079009859655311515041832),(1395,73450951463264434129682626),(1396,1108019112083669174),(1397,106115221495968),(1398,3449143),(1399,534854175943384603354314457224),(1400,37782289463144991374442527),(1401,1139539913509388492),(1402,1139547061408768205),(1403,3383643),(1404,29319845736440270149992480),(1405,36574286205931623916429337),(1406,2580767),(1407,37783211917454912755327005),(1408,12654858277971051143182),(1409,9335079445721964413122),(1410,1139531664957218976),(1411,1094502817254269129),(1412,139103322202272),(1413,3383607),(1414,10588976082247068418073),(1415,15704997946),(1416,126037453512867799282442322),(1417,284752808613717738307371589657),(1418,16980418780),(1419,3449175),(1420,8929070911222122463402),(1421,26599578080272879938953242),(1422,3383639),(1423,3088727),(1424,12765561280206010277919),(1425,7896026205551691227270),(1426,27808651527885493341773846),(1427,777474102996887604790609461278),(1428,9335079443522806939842),(1429,206716307021912),(1430,2892119),(1431,3416445),(1432,12802450262551355957273),(1433,9150593972441799458873),(1434,8412584595705744941216),(1435,14315123807345938333762),(1436,27808651527870649867649038),(1437,16980418748),(1438,1121523315976634537),(1439,225331384312115152915699851293),(1440,986376289995923603),(1441,37783396411922745173434393),(1442,16711999683),(1443,10201391128),(1444,869297544769192109),(1445,7121289988699447361689),(1446,1139516821147631770),(1447,1008911879311573025),(1448,29319845722916825407553568),(1449,7038605254280348607563309261258778),(1450,7084369463005371957271),(1451,3205006987011381251101328037863471),(1452,86441406191734919298015257),(1453,1094504467595583658),(1454,3416411),(1455,2842967),(1456,1544785255830536218),(1457,12765664863547799822362),(1458,1139547611231748312),(1459,16980222128),(1460,8043645194137707954209),(1461,139101174341792),(1462,26599578080260235488075790),(1463,73148203431966121018425546),(1464,15436333086),(1465,15704768542),(1466,16711557293),(1467,8929061886975671803965),(1468,76171514204268464082493656),(1469,12885426223),(1470,1572928),(1471,36225154674910634492945767123921403933),(1472,11437499272096353927190),(1473,614076596982460083579682824349),(1474,1094503917571219657),(1475,106390084357094681826557981),(1476,15839289450),(1477,76473487373228242582085826),(1478,8707408202121857130528),(1479,9335065932172423962777),(1481,1121502422235340957),(1482,14564270256),(1483,599233708111389553770645315756),(1484,15705309280),(1485,1135030266030686301),(1486,1121502421430042769),(1487,13872514559911175847992),(1488,4990044759108075033841701679734806),(1489,1053945679448522924),(1490,1116994424628682904),(1491,11806208971939372072977),(1492,9076843046387410714824),(1493,3383667),(1494,2398346975798534291481),(1495,1121523315976618184),(1496,12416581801),(1497,1116998273120780461),(1498,1121529913381945525),(1499,37783211921949166198521888),(1500,93696068076206599713513494),(1501,3039543),(1502,8191075032089131925651),(1503,102816753819802),(1504,66801195268999683409158331),(1506,15705260122),(1507,13872496542762679066649),(1508,129757942718609),(1509,107212048482320),(1511,1933361),(1512,129207449002157),(1513,106115020095633),(1514,9150639008432972570679),(1515,9187586552975899041952),(1516,13651153631026661179442),(1517,4464580488031405129753),(1519,19647258443765338347929626),(1520,626471110792954177688757313730),(1521,864777999538044961),(1522,8523395679932774531207),(1523,16242229475),(1524,1116998272918601785),(1525,1089970077414260850),(1527,74961665682618988334882871),(1528,135255434240182),(1529,139103993348266),(1530,111834973429807369564209202),(1531,139102985822269),(1532,139104597401820),(1534,1116999922856960055),(1536,4464634531228745654297),(1537,1117027414004408500),(1538,309519768837001462063827255318),(1540,12618117929806504124441),(1541,139104060407989),(1542,11585073225236054728730),(1543,1013428673951506525),(1545,15839584457),(1546,10551929459065653248025),(1547,702604427185627167),(1548,122060489121946),(1549,8929066404872709161106),(1550,1013416029702013078),(1551,1134973634403524686),(1552,10551929453568162258958),(1553,1139544860908855483),(1554,534850852282936972501587271825),(1556,8412728729038447247554),(1557,7084252354570109820987),(1558,26297162157928485549760526),(1559,1117022465396867272),(1560,1558366973212639258),(1561,9187505493132019597506),(1563,505132735110898818910633672840),(1564,4464548965583463874585),(1565,13872496542762007986201),(1566,113643639274792352479641625),(1567,123708011520153),(1568,68915708536077675994087578),(1569,106115020226720),(1570,16712040679),(1571,74960522106096258303393944),(1572,76171514222288910174322900),(1573,117570471175457090184601610),(1574,74961702850856956909060248),(1576,869297544030929050),(1577,139104060407869),(1578,9335110972568355045570),(1579,1013397337668722827),(1580,16980484143),(1581,1094498968359362743),(1582,1121531562716274869),(1583,1108019114164330709),(1584,74357904041855093361516698),(1585,1013412731167121555),(1586,1107986124989735047),(1587,1121531563521802409),(1588,8301908634863651774621),(1589,309520072655047512639608127520),(1590,139102986395821),(1591,986391685037899935),(1592,10551929440923711389721),(1593,16711999710),(1595,309504657042854804172140847118),(1596,1121502422705283248),(1597,139104597278893),(1598,37783212025546253091168285),(1599,122608499826841),(1600,136905574113496),(1601,36574286084320138514333728),(1602,986391685037965471),(1603,8228067599425534058550),(1604,14966579353),(1605,16711999664),(1606,12618009843414642122777),(1607,27808651491856696322809878),(1608,1121530463204991160),(1609,8412728726838417309849),(1611,129206240805035),(1612,104576031414278396255133725),(1613,134702725243050),(1614,37781108803955435071840278),(1615,1139540460647653546),(1616,68916704768357243251392650),(1617,76473081513331774044258480),(1618,12765709902292852490266),(1619,299616551934913580619228512281),(1620,29319845736440270149648410),(1621,623996742166823858302160109778),(1622,900821639964467334),(1623,1860034480363323414),(1624,986376289995956366),(1625,1139546511183241443),(1626,106115489988777),(1627,71637525804319498481320090),(1628,16309272791),(1629,8412584595705812050080),(1630,16926990841650492131721238),(1631,136354877866031),(1632,2072813),(1633,1544752266454679566),(1634,26599578134303431016497166),(1635,9113745542284175786150),(1636,9150404794861318774800),(1637,8966176093294126874824),(1638,1139516820946149533),(1639,123709823385689),(1640,626472622393013606887212892341),(1641,75264303285685782591512770),(1642,4908793782014780249806556933390362),(1643,856720400505552597449374777372),(1644,1094504467595583690),(1645,9150269686871960772624),(1646,20106906128769766346185588702034739225),(1649,1121531563521540265),(1651,8377343294610189243412733665468438),(1652,9076798002144061571207),(1653,129207784661197),(1656,67103352702715123545047175),(1657,4564091872694453267553924000710688),(1661,136904298954967),(1664,15839338695),(1665,1121529911972389045),(1666,851282596369686674),(1667,1121529913046130869),(1669,106115422855328),(1673,8412710713539151020189),(1674,71331087906225955992436768),(1675,12765561280205473407007),(1679,9298280544713001599177),(1682,11437373169657520209951),(1684,1697892797673570336),(1686,9335079443521531822237),(1687,106114683740217),(1690,135804787269792),(1691,869297544366383261),(1692,15839133801),(1693,999887088878010507),(1695,36574286084320138514137113),(1696,16309346526),(1697,1292583676697788442),(1699,8296213655892576140887563882840074),(1700,123617277192009961460531234),(1701,16617195862012035563948715911994859530),(1702,1121529913382019285),(1703,98967590600750),(1704,75264155229773255257063456),(1705,133055739748507),(1708,12953428128),(1710,8707408186728694349856),(1712,3039579),(1715,1108013067185733671),(1716,10551947485558790660121),(1717,10551785325185745502233),(1718,9076798001593969664135),(1719,616568497505077240885111349426),(1720,1139540462862344379),(1722,869298093987979421),(1724,139103993299125),(1725,11806479192865622130720),(1726,1562797455048327190),(1731,309521584070549411513952870417),(1732,129757875806377),(1733,36573216146123571549315086),(1734,1108012517094400198),(1735,9076843046387410452648),(1736,74357866968201516813566098),(1738,16980467888),(1742,15503966391),(1747,15772483789),(1749,7626953570371634206016490371997718),(1750,74960522106096258035064984),(1752,9187505488733838868674),(1753,10551929440373620023313),(1754,15570837649),(1755,106115221397649),(1756,1062978719844114637),(1761,80273610948655),(1762,4243165518152600313935),(1763,842273747780214938),(1764,1139539913844531345),(1765,76473265994284957477339293),(1766,1139539913106604205),(1767,1139540462862213293),(1768,1139509673315147823),(1769,11806479192865622065184),(1770,139104060407981),(1771,1139547610493149365),(1772,1112518865635172552),(1775,1139547609687875765),(1777,8929070911221921120426),(1779,1139539913106366621),(1781,16980467817),(1782,864788446711185552),(1787,1089990971155439762),(1788,9076843046385531363497),(1789,34760233285634986286137366),(1790,12618090910408166268950),(1791,309521584070535900715876286496),(1792,284753715345052483775252078606),(1793,8191178615430451511443),(1794,27808651491857247890653210),(1796,8707408186728694153241),(1797,9335174032858675609781),(1798,1139547609687883957),(1799,76473745596118427655225504),(1800,16926990841650492131713038),(1803,2332704912893443004169322554933273),(1804,1103488024195801248),(1808,16711925943),(1811,12765561280206010277917),(1813,116009685147786),(1816,15704965174),(1820,100065222598710),(1822,1094503917571096746),(1823,14020088505352482938909),(1827,123615100291544634567647238),(1829,114859759342597481028821024),(1832,8412728729037172129949),(1833,122105197422654854925770786),(1836,1490998),(1837,450647957474929413375727951926),(1838,819684821075894287),(1839,15436529718),(1840,1108019114164297941),(1841,1094503917571219669),(1844,1013412731167154318),(1846,1058470171877130378),(1848,106115020071065),(1850,129207784284330),(1851,986391134678106271),(1852,869295894964723857),(1854,103366643761299),(1855,15839240365),(1857,10551947455322220896270),(1860,4990044759108075033841701747089430),(1861,67102541172092063523791002),(1862,9298023808193931870364),(1864,873796744135131270),(1867,8043748777478558138458),(1868,9076838540037124964486),(1869,11806208973588706598929),(1870,968376734960574611),(1873,111829918476942290041921591),(1875,11437499272096421175334),(1876,106115422945453),(1877,9076847545038497456278),(1880,986404327542382734),(1881,106114214731921),(1883,1121531562649469094),(1886,16712040649),(1887,1008923974476701785),(1889,837756402579128347),(1890,12987070831177165439005),(1891,1589834447854518322),(1892,26296202859679909463449614),(1893,284755528881373903497283764250),(1897,999886538719502471),(1898,810742502202261534),(1899,8744815164959368052930),(1900,864790096045736000),(1901,8191196629278802469006),(1905,36574286124867380446691360),(1907,8191340768108727459987),(1908,16979984557),(1909,9076892588182670459046),(1912,102816753819818),(1916,123157785739322),(1917,1139539913509134509),(1922,8191322730618527391891),(1923,67101249746864174485553286),(1924,981863890114265167),(1926,1116971880478941263),(1927,136354475409528),(1928,1135026963334570077),(1932,8191201148272062488715),(1933,1139547611231781052),(1934,869297544769216672),(1940,76170628670473784838586524),(1942,1013432525933666450),(1944,8670969634721742692491),(1949,1139516821147680944),(1951,136905036996784),(1953,8043744303020015943879),(1954,609122721168231740982466625682),(1961,9150422813659485626426),(1962,1121531562716496041),(1963,9150404799260976144438),(1966,136904298455193),(1969,1134986279256858703),(1970,1117015867252736089),(1971,138548129792097),(1972,963853889651286094),(1974,1825580289944514897476308764278790),(1976,626464157735231702525732356240),(1977,68917073752778312739192985),(1979,128657490919471),(1980,846779546430816403),(1981,74357498204473872100819033),(1982,869294795721678902),(1984,7121262966551994310710),(1990,1008925627905581208),(1992,8191178615430451536019),(1996,15772459226),(1999,7084252339176946802713),(2001,8191178615430451511449),(2004,869295895300268189),(2015,1139539913106530491),(2018,13651113095330339184727),(2019,14698602679),(2020,9335169527058145902765),(2025,124806650757288),(2026,8412557571359201657000),(2029,103367400738063698075312153),(2030,1099011914909573335),(2034,68915671624569631903293594),(2035,1094478076094898346),(2037,609135415000036175628993880199),(2038,9335169527061367193780),(2039,103367622207080622914215958),(2040,76471531802160003930112030),(2044,9076626847213796155539),(2049,15503589545),(2050,15503728809),(2053,1013416030842986649),(2054,11437499272096421175318),(2055,1053941280395296874),(2059,98967590600782),(2061,15705358383),(2062,1917158),(2063,981870484633411611),(2067,16711688361),(2068,128654941454504),(2069,98967590600851),(2070,229),(2071,98967590600839),(2073,1008905284121591904),(2074,1139544861982597307),(2077,544755279439118145865691332752),(2078,711654509138894875),(2080,7896044219949998620695),(2084,1035926881885814886),(2088,1916975),(2089,9150620988537844391975),(2091,234),(2092,981891933634019483),(2093,11437373169657520111647),(2095,8191075032088930541703),(2098,15033172015),(2099,1835104),(2100,41875225666782005104206695762565955729),(2101,126458870366255),(2109,1013416029702013070),(2110,122408351372412926619615298),(2111,123315045737123898500644930),(2113,9076838516946373910663),(2114,123617129618052973334986786),(2120,136905574113464),(2124,1121520017038639257),(2126,74357904041852894002430098),(2128,123709756547229),(2129,1418650926796947470),(2132,11437274089915626496022),(2133,15503794352),(2135,1139539913844588713),(2137,68917073743771113484451993),(2139,12765583798204147130397),(2141,1013430876934217881),(2142,1013430877135978650),(2144,139103993299061),(2145,1139547611231649980),(2146,11843327642267988451354),(2147,1013416031648391321),(2148,14362001455),(2149,136904970133709),(2153,13909362977973501091862),(2154,262474119626695491017844785186),(2155,75264044999740254328471712),(2158,1139544311153205436),(2160,76171477315281164491440278),(2161,129206173704365),(2163,139104060121269),(2165,139103993389225),(2167,16980467761),(2168,139104932913325),(2172,626470808561485763232447283394),(2175,11806461178467179749408),(2176,16242262130),(2177,15705047104),(2181,16912449583),(2183,9298276025712023183453),(2189,13651113095329869389874),(2190,1116958680366063631),(2192,10604380175),(2201,2064508)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577049 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x204c1258ca31535 0x183404a81ed0fa2 0x2844498863f0c82 0x2c0c315861516d2) (w 0x92e31389f7146a 0x2fc06086d500d5 0x8244e0406b8de2 0x10dc1c483e507ce)) (q (w 0x204c03582fd0872 0x184430681ed0fa2 0x276c486863f0c82 0x13c315861516d2) (w 0x28d4581824b1182 0x26220f6c62713ee 0x24c450881ed0142 0x5720f6c62b0c4e))) (q (q (w 0x1afa125c16306b6 0x12a449e82af1322 0x13fc54483d30636 0xf9c59385bd09ee) (w 0x24944938e2702e6 0x2bdc40385dd11ee 0x122c6a581de855f 0x2c8481e84af0956)) (q (w 0x24244808cd71606 0x244447c8913120e 0x18542ee86270c56 0x18a44c38af70fa2) (w 0x12ae5f08a9a8917 0x32644f287b713aa 0x240c4ec89d702de 0x7b430a85dd0c52)))) (q (q (q (w 0x189c48390f88daf 0x18a43cd89fd0c2a 0x13fc2748a1c8f6f 0x7f42dd85bd1d06) (w 0x22e657b87d102de 0x24243db86df122d 0x1ede30a85dd1172 0x5245cc61509f1)) (q (w 0x92c57782df0542 0x40405d80bf02c6 0x7f474181d9011a 0x12ac45c48f982de) (w 0x1edc1d388f9120e 0x183430a86290f36 0x1f440f6863f0c82 0x242a45ccaf70dae))) (q (q (w 0x1b5c45c8a2911f2 0x190430686150c52 0x2bdc3e881ed0c7e 0x2eca36bc62b1242) (w 0xb7416a81af1fce 0x2a8245cc26d16ea 0x31247cc7a10542 0x18ac49049118bb2)) (q (w 0x185405a806a9323 0x3102035c6410c22 0x40f44808bbf02b2 0x2d6150816702de) (w 0x5661f0807307b9 0x2bbc004800f0159 0x438c2548cd693b3 0x566211853302b2))))) (q (q (q (q (w 0x245c0ac86c921cd 0x77c3e98b5d1252 0x10cc1f289d90202 0xe242ee89091206) (w 0x2d415082fd011a 0x5660fe8438811b 0x2340ac888b13ad 0x189c03580c105fa)) (q (w 0x18fc320860d0c2a 0x1b5c40981ed0c56 0x10ce1c4846b1322 0x4457783a30281) (w 0xb7c5608007001e 0x10cc05d80bf0542 0x183430a86290c56 0x11ac31f86410c22))) (q (q (w 0xd8c660879485bf 0xb7c0b281af06be 0x18fc320860d0c2a 0x2c0c00980ac85bf) (w 0x58c0d7803304e2 0x190430686150c56 0x5644ea40ad8c7e 0x18543138b03011a)) (q (w 0x18ac31f86410c1a 0x264436b881303da 0xbf416f80ad0712 0x244c0ac89e0811b) (w 0x204c30a82fd011a 0x2b41c489910dae 0x1ac060408d85be 0x2c0a035c641011a)))) (q (q (q (w 0x2fc560801313fa 0x1e6c16f806b0176 0x190430886150c52 0x1ec5798a0080d7) (w 0x5c4f78019012a 0x5bc22d800d0026 0x166c2558996811b 0x189c45b89d7012a)) (q (w 0x185431580790bba 0x3c428440ad9606 0x5940d7820906c6 0x10dc1c483e507ce) (w 0x3a0c3e8881302b2 0x189c04680ad2242 0x1904308860d0bba 0x18ac03c81ed0c7e))) (q (q (w 0x1ac81682fd0c2a 0x3c43b58916811b 0x8241b181011202 0xf940b28163035e) (w 0x2ee21c84370712 0x22e447c81010495 0x1f443db848b0b8e 0x190430686270f36)) (q (w 0x18ac03c81ed0c7e 0x2c0c48186291216 0x22a404a902d120e 0x2fe30a890900d6) (w 0x240c05f88130175 0x1774313808d1212 0x7b431f86410c1a 0xbf430a862b00f2)))))) (q (q (q (q (q (w 0x204c74d408d80d6 0x249c47b8925055e 0x6bc1af82088177 0x15741e140bf82ca) (w 0xa841a883751daa 0x5661508ff11222 0x92c57784231cf9 0x2fc1508ff102b2)) (q (w 0x23449788ab0176 0x18ac3cd82fd205a 0x183430a86270c52 0x1ac0f6863f0c82) (w 0x27544f080ac80d7 0x1ae03581ea811b 0x1b5427982a90f41 0x2e9c46386f10de6))) (q (q (w 0x2fe067838900f2 0x59c3db81b911fd 0x76c48581010232 0x204c3e88e8303ba) (w 0x33c04b808d017e 0x18ac03c86270c52 0x1c4814408d8c2a 0x566409896a817f)) (q (w 0x23dc4938925055e 0x82617e88be83d7 0x1422125c8130872 0xabe45a80951596) (w 0x2402125c7b70495 0x56216fc16f207a 0x278458141598f6e 0x241c581435f93aa)))) (q (q (q (w 0x14721bac6151226 0x26ec58144338d86 0x13c157448b938e 0x26f4492848b094a) (w 0x18ac30a85dd0c4e 0x133448b42af80d6 0x1ec3798acb05fa 0x2f84466448b812a)) (q (w 0x2ce446584ff1536 0x18ac81e85dd00f6 0x2a64459407b8c2a 0x323c42581010232) (w 0x1ec274879b0b7a 0x177424588a907ce 0x185431581ed207a 0x1ac02784a508c2))) (q (q (w 0x204c4a187b680f7 0x1bb417e878b1d36 0x242445e83e70de6 0x18542ee879b00f6) (w 0x1ac02784a503da 0x22ac10480ba80f7 0x144027804b00f6 0x7b430a862b0f36)) (q (w 0xabc314898700d6 0x28045ab80ce80f7 0x2c0c4f7845b15e6 0x18442ee86270cd2) (w 0x2c0a05dc62b0c2a 0x2ec54d89fd02a6 0x1e6c03d837507ce 0x1ee157862903da))))) (q (q (q (q (w 0x249c1af804f0159 0x18ac03d89d513c2 0xdd203dc06b03da 0x13c490835f03fa) (w 0x27f205dc61500f2 0x27ba0a9c6290f36 0x54c581820987fa 0x99413187a0855f)) (q (w 0x3fb40df8a508917 0xd6415c84a30ef2 0x176473e8ded011a 0x18443cd87a1081a) (w 0x12940f6863f0c82 0x144025848b009e 0x1ec157846108d6 0x189c30a806b0176))) (q (q (w 0x1c4c125408d8c56 0xf7c1c4835d0b92 0xcb42ec898702be 0x122c046840901f2) (w 0x185431386290f36 0x1ec0f6863f0c82 0x11ac230862b0176 0xabc025804f00a2)) (q (w 0x504251408d80d6 0x31406e8fd506a2 0x19c2062c26d0812 0x128c3bc81411fce) (w 0x1524252863f0f36 0x3143d082b7081a 0x1904230804b001e 0x189c314860d0c22)))) (q (q (q (w 0xabc235861500a2 0x18ac03580bb00f6 0xec47f38fc881bb 0x14431387a1081a) (w 0x1ec157846b0c2a 0x3e6035862b0176 0x3e412f8b650785 0x3143d082b701ba)) (q (w 0x189c314808d001e 0x1904308860d0c2a 0x18ac05d807b0c7e 0x1294028846b08c2) (w 0x12e03582af0096 0x129436f8acb1275 0xabc025862b125a 0x2b4493404b80d6))) (q (q (w 0x1184235804f0096 0x18ac0f6806b055e 0x1a246ac8fd28097 0x19043cd849f1536) (w 0x2bba027c04b12a6 0x20400a866b0282 0x13c028c1c516d6 0x183430a86290c56)) (q (w 0x12c13589530c7e 0x142027cb030c82 0x18a4315804f094a 0x254c31f860d0c2a) (w 0x2c0c320804b04d6 0x407c16f89c0809f 0x13e0a9804e80a3 0x1f4c1dc8b5d0865))))))) (q (q (q (q (q (q (w 0x15240b7883b02be 0x241c4f789a10282 0x3400b845713ee 0x189c315804f08b6) (w 0x18fc32086150bba 0x12c040898712a6 0x3acc139404f8c52 0x2fa035c85b131a)) (q (w 0x254c027806b04d6 0x189c30a86410096 0x12c3208b6b0c56 0x9ac5b58ed4809f) (w 0x12c4a9804f1256 0x311a025c6410c56 0x9b420b844716ea 0x1e44567404f8102))) (q (q (w 0x3b54035cbd7188e 0x389a03dc0810f36 0x1d8427b89251afa 0x20f2046c9870e26) (w 0x17f46fe89251622 0x160c046893d09fe 0xed41a8835d127e 0x1ec20984450712)) (q (w 0x24c447b88d51246 0xf5c4c385dd0f36 0x28446c407b8102 0x7640ef8c090ad2) (w 0x213442487d9162e 0xf5c4c385dd0b76 0x12c027807b0102 0x189c30a86410c7e)))) (q (q (q (w 0x1402046c62b0c52 0x2d7423e85bd08ee 0x20ec2c187d31636 0x294c4b789b311e2) (w 0x23427f895d143a 0x1ec04089870bba 0x190431f804b009e 0x189c31586290c2a)) (q (w 0x29b44688596815b 0x2044c385dd015a 0x104c22280b5076a 0x12c027807b04e2) (w 0x310c31486270c7e 0x2ee31586150c82 0x273c062c1f91649 0x23406ec91b11e6))) (q (q (w 0x2ec389876109ee 0xf5c2ee879b016a 0x18fc025804f00f6 0x9c431586270c2a) (w 0xed41ae83511886 0x18a43208413088a 0x2b5c293408d8102 0x261c389876109ee)) (q (w 0xf7c0b38cdc816b 0x2d451d8b7f1382 0x269c51e88e703f2 0xd441ae808d121a) (w 0x104c2228389076a 0x2041eb89870f36 0x18fc025804f00f6 0x18a431386150c82))))) (q (q (q (q (w 0xc6c05a408d8c56 0x27045bf89bf1476 0x28f43c78bc1072e 0x239c5eb81f9188e) (w 0x261c48689a7098e 0x117205ac08107ae 0x23404083a700d6 0x190431f804b009e)) (q (w 0x1ae3cd86290c4e 0x2b453684ff01b9 0x2f5c6238bc105be 0x2041eb89870bba) (w 0x13c03d808d016a 0x1844320863f0096 0x18a431386150c1a 0x2b6035879b0c56))) (q (q (w 0x2fac4a684ff0189 0x2b43de88d70a66 0x1ec04680b500d6 0x2044c383d7009e) (w 0x189c314862b0f36 0x184430686150bba 0x13e025863f0c82 0x25ac5bb882d086d)) (q (w 0x279c4788919139a 0x204c54d85bb09fe 0x149c3e987d116ba 0x1774314898705be) (w 0x12c315804f02fe 0x762035c6270c2a 0x15e448b407b9a86 0x5bc48485330dbe)))) (q (q (q (w 0x40c27f807b02ce 0x1774314806b130e 0x12c315804f02fe 0x18a44c3408d8c2a) (w 0x1b7c4cb88ee815b 0x23ac47088e31606 0x12c04680ad0216 0x23631589210c4e)) (q (w 0x27dc58189971789 0x236313808d146a 0x2b6067808b20a1 0x1b54609408d811a) (w 0x29d432b8a9a816b 0x18fc32090570da2 0x2343cd83a708ba 0x23605686270c52))) (q (q (w 0x3c45c4873121f1 0x23413886270d92 0x2ee04684090d56 0x13fc03d816f09f1) (w 0xf5c5e28b732202 0x2e8a03dc17f130e 0x189c314807b064e 0x12c315804f0bba)) (q (w 0x234204826d0c2a 0x102405d83f10176 0x24c203dc08d04da 0x12ac82b40bb83d6) (w 0x2343cd8731052e 0x269c54989c0818b 0x2ec035890d1476 0x16e470583d70712)))))) (q (q (q (q (q (w 0x5fc31f86270f36 0x1854025862b009e 0x18a403d8987011a 0x33744d3408d818a) (w 0x24344738a3b147a 0x2c405d805100d6 0x5fc313879b07ae 0x1854025862b009e)) (q (w 0x314314807b130e 0x29cc55340dd811a 0x5fc313806b0a4e 0x1854025862b009e) (w 0x234a07cc0c500f6 0x410447388df02b2 0x5fc31380f90216 0x1854025862b009e))) (q (q (w 0x314314807b130e 0x16ec1f38b5281f3 0x239c46f88d309fe 0x5fc080810b2082) (w 0x276a0a9c051130e 0x3e40a9806b0696 0x1774314862b0f36 0x1ec027804b0c2a)) (q (w 0x3740468627018a 0x24fc1ce80ba80d7 0x2ee0bf88d5124e 0x1ac53689ad13cd) (w 0x31404680bb01f2 0x12c027807b130e 0x18a4315879b0c2a 0xb0450f404b8c4e)))) (q (q (q (w 0x16fc2ab857509ca 0x13e27f8dfd1fde 0x13c035c3fd1421 0x2d74085804e80f7) (w 0x31c43ea8b170fa6 0x2592027c629130e 0xff4471408d9af2 0x24241f389d68177)) (q (w 0x3766608798818b 0x2f9c04640f98096 0x107a046cb15203a 0x15ea0a9c04b1982) (w 0xb846d641598b06 0x12c3cc8081171e 0x71465a845c838b 0x18a4313879b0e52))) (q (q (w 0x12c0a987fb162a 0x2c540e2845d0626 0x12c3fd879b0c4e 0x7160a986290e52) (w 0x105c3c68acf08b9 0x189c3148b15038a 0x12c0a987fb0f36 0xacc44788e2838b)) (q (w 0xc4c50d900b019e 0xff448489bd0d92 0x31ec3cb845d07ca 0x1e6c3fd81c50f26) (w 0x261c0258b150c4e 0x7164c881530c52 0x2a4c0f5c397143d 0x268c2b488e30ed2))))) (q (q (q (q (w 0x261c48489bd143a 0x26440a980810c52 0x34bc60641ed838a 0x2bb43e98809201a) (w 0x3fbc4da424b8faa 0x2c5c040824b134e 0x1a6c6b3424b8faa 0x33544fa905b08ea)) (q (w 0x26cc5368583072e 0x2bb458b824b1476 0x2040fc88670faa 0x16fc27381de84bf) (w 0x13fc125883f0a9e 0x243448c891b11fe 0x23ba125c08104be 0x13fc41f81ab1b2a))) (q (q (w 0x239c46d88f311e2 0x1444c3879b0496 0xf5c31381c51322 0x7b4314862b0102) (w 0x92e0a987692016 0x380458d84e7167d 0x3d4c4cd84ff03f2 0x23744e089cd1202)) (q (w 0x18a44c387690496 0x18ac4c880510102 0x402c0f68627038a 0x92e0a9831302a6) (w 0x13fc3298d610355 0x403c348882b063a 0x2c2d9894d098e 0x405c0388011002a)))) (q (q (q (w 0x2e3c5f584d71fa6 0x12c58a879b12a6 0x54c0408629130e 0x92c31381c51322) (w 0x2c36f81ec8017 0x155c23d8a5e8023 0x13fc3ea8b170842 0x245c51c8d6b063a)) (q (w 0x14400888ef14ce 0xf5c4c386271322 0x18a431581530102 0x71432c800b03da) (w 0x23fc59889b08023 0x261c00888db134e 0x1440a980810c52 0x71431586271322))) (q (q (w 0x2ab403840118016 0x12a42ba8f571b9a 0x2d7458b85bf0aa6 0x35a427f87d30faa) (w 0x236c4d989a711fe 0x30345fb8ea28357 0x1e6212fc87b1012 0x105c5f5426b8d92)) (q (w 0x1f4c12f826b0826 0x9c639081de84d7 0x1cdc038427380a2 0x1e643cb8a3d0da2) (w 0x303480683e5072e 0x6ac13588e71476 0x1444c3804b0022 0x1f4c404824b038a)))))))) (q (q (q (q (q (q (q (w 0x7b413987d515da 0x2c314808107ae 0x18ac31381531322 0x25346e689ca8023) (w 0x2cfc55684a9095a 0x37f427f89cf0aea 0x24044cd81f91fde 0x4446e89c1139a)) (q (w 0x12c13987d5162e 0x189c0e28991130e 0x54c04083d70496 0x2c0f686290c56) (w 0x189c03d81028017 0x1f4c5ae8629130e 0x692008c7d5162e 0x18ac008807187fa))) (q (q (w 0x2d6406740118c4e 0x5f44d3808113b6 0x18a44c38627034a 0x3fe44ce407b8c56) (w 0xd8c222806d0396 0x54e20d879706ba 0x54c76c80810b65 0x440a0a9cb15118a)) (q (w 0x33a0d5cb051bce 0x3e0445941c58d82 0x7140408419088e 0x7dc0d5815304d2) (w 0x30540ec81df1b66 0x189c3cd801100f6 0x18ac31489870096 0x5f413840118016)))) (q (q (q (w 0x13942ab407b91ce 0x1f545ae8b170b7e 0x5f427f807b0fa6 0x4447188e711e2) (w 0x4631489870c4e 0x261c008810b0175 0x4631589210c52 0x24d4056890508b9)) (q (w 0x18a43cd801100f7 0x2c0258b150c4e 0x2b6056845c8023 0x2c54313879b00f5) (w 0x1ee314800b0096 0x440c45b8d7905d5 0x12c58a82030402 0x403412f87fe82a7))) (q (q (w 0x6ae47388f102fa 0x5f4275854f1479 0x71618e88a11c22 0x5f43648c531759) (w 0x71451d89e72202 0x54e025862702a6 0x69450e8203009d 0x6ac0a98a1113ae)) (q (w 0x55403d80c30096 0x189c0088629130e 0x430457d404f8c56 0x235449e893f16e6) (w 0x12c313804f1262 0x18ac31489870022 0xd843cb404f80f6 0x13c20c823f088a))))) (q (q (q (q (w 0x441b3800b0096 0x1e34622808c8023 0x1ec025862701f2 0x256c02587e30022) (w 0x57402680148023 0x3c07082e50112 0x3f403681cb03a2 0x563a08c0308da)) (q (w 0x7447b88087103d 0x4411c804b162a 0x4164859404f8016 0x189c0c782e5039a) (w 0x4411c862b162a 0x2b402587990016 0x1e6c3cc8797002a 0x18a40258b150c4e))) (q (q (w 0x2c00882390c56 0x189c3cd80ac802b 0x1074314804b162a 0x415a03dc00b002a) (w 0x189c04680bf21d6 0x2c00a841d0096 0x4164027401580f6 0x9b420d82ef01f6)) (q (w 0x8e402586270c56 0x52027c00b0022 0x8e4025804f2132 0xf72005c00b0022) (w 0x1e84462861f011e 0x3d52008c3c9162a 0x4200ac6a30f36 0x18ac6608c0b159e)))) (q (q (q (w 0x46005804b0c4e 0x13e1ee87090eb9 0x12c0058c6d0021 0x11fc40e87b88017) (w 0x14b41a2804501ea 0x35c3e081490296 0x160c0ee8d8b0faa 0x7c3e0814a8023)) (q (w 0x38440ee80110faa 0x461cb85830212 0xe7447f80811205 0x1d5c8414045872e) (w 0x1ee05b89d68097 0x2a8a043c3b10095 0x137c2aa408986ba 0x389a046c7d5162e))) (q (q (w 0x23e27f8dfd16be 0x347a022c04511a5 0xcbc65d40ad8dee 0x3c7205bc3df07c2) (w 0x2ee42a940c3876a 0x437206bcb1d1616 0x83c48740f98c2e 0x26a4450893281f7)) (q (w 0x556005864682a7 0x27aa0d5c38118a9 0x2f1c3b3871b1bd6 0x14d20e2c5891126) (w 0x8c04c81ed892a 0x7640a5814906de 0x1f643e288051572 0x277c31e84c5038a)))))) (q (q (q (q (q (w 0x5442c4894f13a6 0xdba04cc1090c6a 0x1f644028ab905f2 0x424067809910ba) (w 0x2c44ce89e911be 0x47c09489508133 0x36540458318823f 0x5463a78eea8253)) (q (w 0x2bca0e2c5631971 0xa320fcc6c91b72 0x2e1423942018eaa 0x12b4702424b9cc6) (w 0x18bc82f8cb084bf 0x5f42df426b830e 0x14e40ae427189fe 0x294c7e28a2682bb))) (q (q (w 0x9ce332865f1466 0x28f44798fdb127d 0x31c2157ca2d14da 0xace47a8941067a) (w 0x6e20aec53f02b9 0x316c84e80e901ca 0x34fa0dcc3330ea6 0x7f448942b79d7e)) (q (w 0x234a0fec9e1126e 0x1932022c045187a 0x164433a42df8016 0x1e0412f42eb85be) (w 0x20ba12fc9cf14d2 0x3f4c75b42ef824a 0x8fc33a432789ae 0xcf63518f54847f)))) (q (q (q (w 0x3e8a1a2c57f15f1 0xcac84e434b845a 0x29841cb8b9e86c3 0x26bc4768a6314ee) (w 0xec63188f04874f 0x7cc0fa82250351 0xec20d4c6310266 0x18c44c341f3844a)) (q (w 0xec6080810f03ea 0xe5207bc58901ed 0x2460ee81d90122 0xcfa1e1c6270005) (w 0x1ae46c443f18806 0x19dc4328694883f 0xdbc07b8279091e 0x43c1cb8043191a))) (q (q (w 0x217440287c50afa 0x178c1b28853163a 0x2b64614864a8087 0x189c86b40f78c4e) (w 0x10ce0e181648843 0x1b246ca8dcf0251 0x4a414e867088ef 0x11fe1cb836e8253)) (q (w 0x122e4a38afd0a89 0x23604684e303b9 0x2c6a247c1190afa 0xa946fc449f89be) (w 0x12961228f728947 0xc9a254c08112fd 0x5cc48144ab875a 0x133636e81d8895b))))) (q (q (q (q (w 0x1884273cb4711d9 0x1bb435a868a89d3 0x5460a8810289f3 0x14060c2840f1d15) (w 0xc7475382e9079d 0x7ee12581fa85d3 0x233a284ce5d1165 0x1ca46d6451da23a)) (q (w 0x10140408abd05aa 0x111c2ae8c468a4f 0x9b42028081088a 0x68c00984a48a5b) (w 0x32ec30a85ff1cfa 0x2cec12280b7160a 0x2c169826d080a 0x2e9475441a38732))) (q (q (w 0x68e04081a30ed2 0xe663ca87050f39 0x111c65d82e107ba 0x2cec00581a30466) (w 0x68e169826d080a 0x18742318cf1066d 0x1e54548872f0b56 0xb840df819b07ba)) (q (w 0x3c6405b8cbb077a 0x1c345828445088e 0x9b42028b3b0456 0x2de0d1800305a6) (w 0x1ecc4da88a1127d 0x1774636415382a6 0x1ecc5cc415382a6 0xae416d8d710bba)))) (q (q (q (w 0x261c0a9831b07ba 0x7dc05b81a3080a 0x2041de83891a16 0x230c408893282a7) (w 0x35c42ee87b31352 0x18ec5a682db0636 0x68c4c3815302ce 0x9040fb80b7019e)) (q (w 0x54e04083891a16 0x10140a9871912f9 0x416c6a0905282a7 0x24c0ee87d515da) (w 0x26d449f88cf0232 0x261c1c483bd02a6 0x33c0d1800305a6 0x9040fb80b70102))) (q (q (w 0xb841cc40b79a16 0xc05b8b491e76 0x2de0d182d3080a 0x54e62881e30f39) (w 0x16a403980570179 0x3c6c172843f1522 0x1d1c0a981bd0492 0x99c13683c52186)) (q (w 0x14b409581a318a2 0xb4c05b852707ba 0x1e7202bc081080a 0x430c3a380570b8a) (w 0x3144133826d078a 0xb4c05b85270256 0x26ba02bc081080a 0x20472f40738dca))))))) (q (q (q (q (q (q (w 0x3c466883f4816f 0x2e8c1ee8d950f3a 0x24c1cb8e110636 0x1b9453188c911da) (w 0x15c2028b3b016e 0x33c0fb800b0ed2 0x8cc06784890102 0x54e2798c46817b)) (q (w 0x20405e81a3888a 0x1e7205ec769080a 0xd741a887610eb6 0x2f41238445188e) (w 0x1da420280810016 0x101404081a2817b 0xcbc3b041a38ed2 0x43c05b41bd8e62))) (q (q (w 0x1fca0dfc98709ce 0x13cc3de42e5817a 0xc5c6da84430552 0x1abc464432f880a) (w 0x2db2197c057065e 0x298c19bc0930022 0x9240d686e51272 0x33c0fb832f015e)) (q (w 0x2f43b48f650346 0x336a197c3fd130e 0x210c402836f09e2 0xe6613d847b0aaa) (w 0x1d941dec5dd0fbd 0x21644448a1f0c7a 0x7ac1b788031616 0x33c0fb827b0732)))) (q (q (q (w 0x261c05e87691eca 0xcbc11782e5037e 0x13c450c40bd8346 0xcbc11780bd1192) (w 0x33c27a82e50346 0x2044d140b7816e 0x66c7738998817b 0x25ec37380bc8347)) (q (w 0x40143de40bd8102 0x11d4663868e837f 0xdb440188410aaa 0xaa48578ba30636) (w 0xc4422183890536 0x1ae439241eb880a 0xd5c31b861c84f7 0x35c43ca873b099e))) (q (q (w 0x110a13dc40504f6 0x7ac3de831709e6 0x91c1178f6507ae 0x1da402b8405130e) (w 0x7ae05e80b70102 0x91e57d83bd151d 0x235407789331262 0x24c441903481df)) (q (w 0x2bec70086e10e32 0xa6c19b88c08537 0x233c1628a3c8537 0x24c661429b8536) (w 0x24e47388a71bfa 0x3bc04986e70535 0x92406781ad110e 0x2dc3378057130e))))) (q (q (q (q (w 0x3d940f581f7017a 0x2432049c1030ed2 0x308a077c91b048e 0x91e38c80d70caa) (w 0x1b842ee8fbf1471 0x28f41cb82471dc6 0x3bc4d28989134a 0x3be2028b3b0e1a)) (q (w 0x3bc46989a511cd 0x3be2028b3b0e1a 0x2e8c0b38c311f7d 0x2d741b6831b07be) (w 0x210c41e84ff100a 0x3bc5f78a491462 0x2f402b8405130e 0x40c3b48f6503ee))) (q (q (w 0x40d2077c1bd0126 0x68c1ab819f0d72 0x3bc6428c6f0c5e 0x15c20281bd0126) (w 0x24e05b8057037e 0x32140b38ecb11cd 0x3c42ee835707be 0x6f408180f31f7e)) (q (w 0x43c47490050f7a 0x261c7b2809307ae 0x2043b48057080a 0x24e0fb80bd016e) (w 0x1b247df8a9f1715 0x2c6a084051676 0xdb2077c0b70126 0x1f644028c210fba)))) (q (q (q (w 0x239c2c18a3c81e7 0x68e2aa855709fe 0x2c0c253802f00a5 0xbc0068286805f) (w 0x210c0d18475198e 0x40d4375809701e6 0x23141ab85af0bfe 0x261c13484f31e76)) (q (w 0x2f40f581f71676 0x8cc1eb879d019e 0x2c6a081030102 0xc6c3b48093016e) (w 0x101402b80ef1746 0x35040778ba3172e 0x101404080930016 0x2922017c0b700ae))) (q (q (w 0x54a029c8e9021e 0xbc22287690102 0x9ec35d402f880a 0x1a1c82880938d92) (w 0xa643de82890f3a 0x204067877d01ce 0x31fc11582451e76 0x101402b8875088a)) (q (w 0x120c3eb40b7805e 0x3be34684550b52 0x2c8c52a8ad100a9 0x1bac346845501de) (w 0xf6c5278355193e 0x6f43ad80931746 0x2043b483130f7a 0x3cec3be80e71676)))))) (q (q (q (q (q (w 0x1e7405b822b048a 0x15c43a844518fe 0x2f9a049c02f080a 0x24c22986591966) (w 0x21d42228c7f0f3a 0x24e017840500ae 0x2a440a0854100a9 0x1f6c0cf80070c3a)) (q (w 0xd5481a80f10da6 0x23140de8357065a 0x18ec5a6831307ea 0x9141158c7f0126) (w 0x39c43a8f3b088a 0x101459d8057005e 0x29a017c77d0102 0x41ec09e80558066))) (q (q (w 0x13a202bc081183a 0x350408140938212 0x39e33681b2816f 0x1962077c5ff2179) (w 0x20434b85d30562 0x50638b810281e7 0x99c0958b8316d5 0x4ae3b4808104da)) (q (w 0x54e0b983ef0cb5 0x261a0cfcae70205 0x126c34741a38232 0x15aa0d9c7490d3a) (w 0x23920dec56f0f36 0x36c470540938126 0x7dc2fb41bf8e96 0x1e60bf807903fa)))) (q (q (q (w 0x5fe1d68bb5064d 0xff40f5cc1713ad 0x1f6467341fd9242 0x91e08c885d10a6) (w 0x26f2124c9690951 0x1b9c5108a1115e2 0x189c00580cf04f7 0xdfc34d845c850f)) (q (w 0x195c2b183fb0f36 0xa24388845c8513 0x1e6c14383fb06fe 0x195c3138f990ac6) (w 0x7f482b89211536 0x36c76a428796fa 0x102c200828681b7 0x189c15c804f0c56))) (q (q (w 0x18a43cd886a809f 0xaa662190168537 0x224c60488951875 0x40c1998a7f1086) (w 0x42c1ce8897058b 0x32ac399873e85cb 0xc741c58ae4865b 0x15fc046432f8522)) (q (w 0x2d6c081408d8216 0x7d464488e28667 0x173219bc1010762 0x1c8c77143558cae) (w 0x1c64078437f8226 0xec64af8ee28733 0x1d4408143bd8226 0xfd63a3810287b7))))) (q (q (q (q (w 0x40a195c32b0205 0x1cc408143fb8e5a 0x114e3878102880b 0x40a23dc7130205) (w 0x195c08144838e2a 0x126e37b86588913 0x40a19dc6f70675 0x1cbc08144a58e52)) (q (w 0x139e2878102894f 0x40a274c5130205 0x1d3c08144f38a36 0x143e37b875a89eb) (w 0x40a289c72b0205 0x1bdc5f34335866a 0x149e37b8c488a37 0x40a296cc610205))) (q (q (w 0x32ac08145459a06 0x155e6a681028a93 0x40a282c5050205 0x317c08141d783ae) (w 0x15a630181028abb 0x40a2b5c6f716f1 0x1bdc39e456f99b2 0x164637b8b6e8af3)) (q (w 0x40a2cbc9450205 0x1bdc44f459b931e 0x16ae73081028b53 0x354a2d7c6f71b21) (w 0x1d1408145b38dee 0x16ee66581028b73 0x19c22dfcfdd0205 0x3c6c08145c98dee)))) (q (q (q (w 0x176637b8fec8ba7 0x40a2fbc6f70bf5 0x2c1c08145fb8e86 0x180e68381028bfb) (w 0x40a306d09d0205 0x438408146159c7a 0x188637b8de28c2f 0xb4a31bc73f0205)) (q (w 0x1bdc51142d38dee 0xea637b83a88c77 0x186a1c0c6f70701 0x1bdc291461b8dee) (w 0x18fe53781028a47 0x40a02ec05d0205 0x1bdc089464195d2 0x192e37b8af48227))) (q (q (w 0x40a25ec6f70979 0x1bdc58c445d88ba 0xa5e14b81028ca7 0x2e2a217c42f0205) (w 0xa4c08146558dee 0xac615881028527 0x306a228c6f708a1 0x1bdc6fb46578dee)) (q (w 0x169637b85a48cb3 0x266209cc1390205 0x226c081465b8dee 0x19c649a81028ccb) (w 0x40a2e6c5cd0205 0x71408145638ac6 0x3e607c8102838b 0x40a1b0c3610205))))))))) (q (q (q (q (q (q (q (q (w 0x1bdc1d3424b8496 0x4a637b8128874f 0xaba139c6f704e5 0x6e408142af8dee) (w 0x6ae37b81aa8373 0x40a0a7c6f7029d 0x1bdc02941fb83f6 0x5fe0bf810280a7)) (q (w 0x40a144c2890205 0x13c0814287850e 0xcb61968102809f 0xdfa081c3550205) (w 0x1bdc1de43558dee 0xef666488b686ff 0x256233bc6310ae1 0x1a5c80e46878dbe))) (q (q (w 0xd9459685508d13 0x24a346c5e50afa 0x13fc56b4691848a 0x132c3c2469d98e2) (w 0x193a265c71b101e 0x3cb2219cc930866 0x7e482b46b581d2 0x1b4e00580b68da3)) (q (w 0x5844aa86d11ba9 0x50427a866d080a 0x17f4376416189ea 0x2fa427883bc8bfb) (w 0x2ccc54243bd8f66 0x3c3c1dec3bd13ba 0x1e5438c85fd130e 0xc3c18682dd0a4a)))) (q (q (q (w 0x177436a83670de2 0x9bc59485ff0c16 0x120c2068d048bfb 0x5c22c845b12fa) (w 0x190427a84248907 0x7f43d9446188c2 0x118401783a117fa 0x7144c384830e32)) (q (w 0x116422b8a0913f2 0x177430585ff0bfa 0x1b546ea86d506ce 0xb7479f8830838b) (w 0x12942e98607052e 0x9bc0e283f50cca 0x5c1c341c58daa 0x5c5a2838683fb))) (q (q (w 0xe1c75e8b28870f 0x1b621fac6d504de 0x1e643e482d70a36 0xfd60e283f50daa) (w 0xfd4241c29d0b91 0x304c80d41c5838a 0x2d3a1fac6d5019e 0x2c5b587cb07fa)) (q (w 0x304c14645fd83ee 0x129c230821f08e6 0x304c835428d8f2a 0x2322303c9f908e6) (w 0xa342398c130dca 0x129c137860708c2 0x33c24186d50f2a 0x108c05c830d06ce))))) (q (q (q (q (w 0x1864137826704da 0x1b5437886d50f32 0x7dc5b58525155e 0x84c5e540b98f96) (w 0x11cc1af8375001a 0x21c41fa42138c22 0x2e4378830f0426 0x1e643ca84a716d6)) (q (w 0x17f40fb86d504de 0x2e636a8e7f0906 0x2754483820f11c1 0x1da40fb8add1c1e) (w 0xa3675e8d2c8427 0x9bc0c783871309 0x63e36a87950e6a 0x149430e830f16cd))) (q (q (w 0x1e643ca8735031e 0x2e43b481c50daa 0x213c109418f853a 0x7dc05c818f0016) (w 0x99c34240b984de 0xd9c6f3849b203a 0x63e20e86d50ba6 0x63c1d681fd0519)) (q (w 0x36320c7c6d504de 0x10742e441fd9a02 0x304c3fc4213831e 0x116c22c8160851b) (w 0x10741098795038a 0x9bc80e828d0daa 0x1b5420e821301f2 0x1b945c689e281f3)))) (q (q (q (w 0x33c1998cbf0666 0x9b407c8d950846 0x63c05c826f04ce 0x107410987950e32) (w 0x407207cc12b0daa 0x146c35789c91df6 0x204c5e784368257 0x278c1f38c0d100e)) (q (w 0x1b5435788a3122a 0x71435e80f90172 0x12b44ed412b8256 0x63e0b98a3c82c3) (w 0x275c109cd290ec5 0x120a146cbe9143e 0x84a095c12b21e2 0x63c48d42138726))) (q (q (w 0xa742e9418f8426 0x8ec1de825e86bf 0x1a4c06783c9051a 0x1af418780b90dda) (w 0x1744c38bd10bba 0x151c30e812b0ba6 0xb743cc81c50f2a 0xd9c07c86d51dd2)) (q (w 0x97c0c7816084bf 0x1af405c86ed0d26 0x3e40e2812b0ba6 0x58636a8ee905ba) (w 0x273c16e8d390425 0x2e436a8c6d0f32 0x22141098a68831f 0x2e436a86ed0d26)))))) (q (q (q (q (q (w 0x129c14e80f084bf 0x63c12f8bd10c3a 0x58409580f9038a 0x18745e89102831f) (w 0x10343cc87950a8e 0x71436a818f1372 0xd7c0b086bd01f2 0x25f20b0c12b0daa)) (q (w 0x5860b08719053a 0x2c0a0c7c42f0cc9 0x9bc27a80b50c82 0x58409583671536) (w 0x2d636a8dd50792 0x25244dc871919e5 0x2c6368793139e 0x2a6a0c7c18f0daa))) (q (q (w 0x9bc12fcb031826 0x58405a818f0daa 0xd9c05c86bd0256 0xc3e22d86d0853b) (w 0x58405a818f053a 0x1af405c81c506ce 0x71418740b58256 0x1b5405a83e50f32)) (q (w 0xf943cc826f04be 0x2f520b0c6d5016a 0x18745e886bd110a 0x7140b087950a8e) (w 0xf942e980f90f32 0x63e09586d5016a 0x2e6444287b314d1 0x63c2ee805d130e)))) (q (q (q (w 0x151c0b0861d17a2 0x1e643ca85d30e32 0x3e409580b507ca 0x17636a81c50172) (w 0x2d61b6827d06d5 0x59205cc9fb155d 0x3ea024c66b0092 0x3e7c4ee40f9843a)) (q (w 0x23a07cc0bb01f2 0x5cc0878e17028a 0x23a4106890e81f7 0x37f20a2c86f1186) (w 0x2ea0b0c4ff16c2 0x5020c7c62b0006 0x7f423940df81be 0x33ac27a86c90ad2))) (q (q (w 0x19a45d441fd8912 0x27b4066420d88d6 0x1b9c508895704bf 0x3dec83386ab04df) (w 0x2e6c34b80cf01e6 0x18bc31587490cde 0x8940fb8631130e 0x532079c3b50456)) (q (w 0x3cc0a6c7370826 0x18ac3188749076a 0x31646c440f38456 0x18bc16980cf017e) (w 0xcdc2ee808e84fb 0x242450889bd1346 0x33c82886e71af2 0x9f431889870c5e))))) (q (q (q (q (w 0x18ac01787691eca 0x8ac11286310102 0x1a32047c1e303ce 0x23fc46d834509ca) (w 0x321c4d189a9136a 0x18c44c381d308f2 0x78e317862b1736 0x2fc407985f70955)) (q (w 0x3ce040808f0f36 0x288445e8043143d 0x1b9c5088a1311c6 0x23c06780f303c6) (w 0x7dc112822f0456 0x261c315862f0cde 0x9ba021c6310102 0x229a047c987110a))) (q (q (w 0x23c2bf8f6909e2 0x41940678b9b130e 0x18ac318866f019e 0x23e31581450c5e) (w 0x10c2fb80c3036d 0x3ce38d8c008187 0x291c29080c31496 0x13fc07d86df1386)) (q (w 0x284c4878a4d11d2 0x18c44c38a431462 0x23c317862b1736 0x6ea07dc0811cb2) (w 0x39e46218ba5200a 0x1fba0a2c081062e 0x17dc5e981bb0f92 0x23c02180fb028a)))) (q (q (q (w 0x5161bf8a1e81f7 0x3d9406783890dce 0x18c418b8c8b1cf2 0x3ee07d808f0c56) (w 0x270a061c5210185 0x3cc52580c302a6 0x23a427f86df148e 0x26a4509890f149a)) (q (w 0x23c07d8a431462 0x2e6c3188081130e 0x18ac001862f0c56 0x29c42a789d0811f) (w 0x2bea061c9b711ea 0x1b9c5088a1f0226 0x261c0e083b701f7 0x6de2a580be82a7))) (q (q (w 0x33c0a985f71726 0x18ac317808f0006 0x23e02186310102 0x33340ddccc121cd) (w 0x33346ba82a1036e 0x415a0dbc62f0832 0x3d9465441e38be2 0x17940b9886f09fe)) (q (w 0x239c46e8599076a 0x208422288d311d2 0xb4c0f180bf0826 0x261c317862b036e) (w 0x18c4047802f0086 0x104c0dd844482e7 0x1da40f183c4836f 0x5cc0a181b70102))))))) (q (q (q (q (q (q (w 0x2fa0b9c043011e 0x111422484170626 0x10c31781b702e6 0x178c6e24043811e) (w 0x5ce78482e6811f 0x39646fe831d071d 0x199c10641b78aea 0x78e7b48a128377)) (q (w 0x1c8a0f3c62b0895 0x27b406685dd08ee 0x2214373905112ae 0x419410c81730cde) (w 0x33437381e2819b 0x18bc31881d303ce 0x33c31580431912 0x8743918a8e819b))) (q (q (w 0x284c7b4832316fa 0x261c08782ff0dce 0x18ac0e981c1019e 0x33c3188c890c5e) (w 0x5ce06783b70086 0x302c10e85dd151d 0x31646e88a111426 0x4ac0878b7d0dce)) (q (w 0x3d940678987076e 0x33c0b98153031e 0x10c317862b0c62 0x3822095c0cd1912) (w 0x31645098a1f043a 0x292a0b9cf650dce 0xe743d941e7a21e 0x287c089821d0e46)))) (q (q (q (w 0x43240b986e71426 0x83631890c882e7 0x4ac12483ad02e5 0x18c431580431912) (w 0x3c445a8426f8c5e 0xe41b1906907f2 0x42440f281e90a86 0x375c2e18c5d0442)) (q (w 0xc9c2bf821d074a 0x1a5c18a9067168a 0x9240b981bb05fa 0x10c64480cd0256) (w 0x1e6c31786310c56 0x842066c26f041a 0x6ec1d783a50ac2 0x5cc0668c8a8377))) (q (q (w 0x924644862f0c62 0x70431580430256 0x1112021cc89019e 0x2041f0865303c2) (w 0x2ebc26880ac819b 0x30ac4f540ad8e92 0x18ac419412b87f2 0x7860fb8acc82e7)) (q (w 0x69a0f2c403088d 0x1d9a0d0c1a10c02 0x2b7a0f4c553163e 0x26e2106ca7902fa) (w 0x239a095c12b07f2 0xe0a108c931040a 0xee4575426fa05a 0x1bc436586a884fb))))) (q (q (q (q (w 0x74426c8dd8853b 0x10441ad829d087e 0x16a43aa8467078a 0x1d2c0408ba507b6) (w 0xc4c5d841d1a05a 0xbfe357904885a7 0x74411b83b30a96 0xbfa0e8c75505a6)) (q (w 0x39c42a584490626 0xe9a169c755046e 0x299408481dd151a 0x1cc37288ed1272) (w 0x105414e40738102 0x25c039429d8886 0x36dc17f8fa90172 0x1d2c14e830d07b6))) (q (q (w 0x1322039c0cf0eaa 0x9a480e829da05a 0x16a40e882d300e6 0x1d543a583db073e) (w 0x152c5c1844280e7 0x4014814830d082a 0x1f3a0e8c0810e92 0x74480e42d38832)) (q (w 0x19f421d8fd283a3 0xa7432e84251b12 0x74623381d10d96 0x269a01fc0ab007d) (w 0x3ec4d489b71cb6 0x70606780ab8382 0xa7623684b30b21 0x1d2427a8f650382)))) (q (q (q (w 0xb4c04089871536 0x261a17fc1d11ce2 0x13d416980810382 0xb4e73887491eca) (w 0x1a0c3408187007d 0x62c3768265097a 0xea42c884d3096a 0x118c236808105a6)) (q (w 0x104419f8e7100b2 0xbfc23381d104d2 0x1cc17f901d09ea 0x39c47b281c0807f) (w 0x40743a484f52052 0xc3418986090c32 0x119c6ec898712da 0x166816808109aa))) (q (q (w 0x1aec32e867d185d 0x135426786ed00b2 0x1e748168467007e 0x40b4545403f91f6) (w 0x1ce8168b2880b3 0x30ca0c3d02d1941 0x40b4649418ba05a 0x74681685488383)) (q (w 0x36c2169d02d0ad5 0x40b462a42ffa05a 0xc8e8168d12861f 0x3f9219bd02d19a5) (w 0x40b47f5433fa05a 0xd7e8168dca868b 0x187a1b1d02d0c25 0x40b4411436ba05a)))))) (q (q (q (q (q (w 0x3ae81680ea86eb 0x30a21bfd02d0de9 0x40b47284383a05a 0xe3e816845c870f) (w 0x207a1cfd02d0f41 0x40b432a43a7a05a 0xece81687e08753 0x32ea08ed02d0239)) (q (w 0x40b421143b9a05a 0xf6e81684d6877b 0x19aa1f3d02d0b49 0x40b41a043f5a05a) (w 0xfe681689648683 0xc9a125d02d0495 0x40b407b4327a05a 0x10368168b3481ef))) (q (q (w 0x6aa208d02d0841 0x40b417541aba05a 0xa26816828885d7 0xa6a0fdd02d03f5) (w 0x40b40a7429ba05a 0xcb6816832c829f 0x6fa0bfd02d02fd 0x40b421941bfa05a)) (q (w 0x12681680488827 0x11fa0fed02d03f9 0x7b40a54417821e 0x1dea0f6c4c50292) (w 0xa2a20ccc9b1de2 0x9b43a683a5068a 0xd16571802e8517 0x10761c990ef0871)))) (q (q (q (w 0x7ea210c6e713d9 0x33ac2df88270a8e 0x7ee3aa84890a0a 0xa4a210c4211301) (w 0x2c740ac44238aca 0x293401789dc884b 0x39c0278338885f 0xa2415d433986ae)) (q (w 0x165c23684bb0513 0x1e742b1860d0672 0x75c14f848909ea 0x1c0048151050a) (w 0x10ce2b180b68673 0xce424484f51d31 0x18fc06f81ce8877 0x95c2d082ed066a))) (q (q (w 0x115c25d8a2f0d72 0x158c0dc82bb1cda 0xf6c03e8e7481bf 0x37c00783610d86) (w 0x13d42b1862b050e 0xce40eb829f0912 0x2dc0a8843b0102 0x2c3c5864681bf)) (q (w 0x74459e817e82a3 0x165c007851f02a2 0x13d441384810976 0x1b3c12586150666) (w 0x54606f84550912 0x1c24341cf8aae 0x1b3c30a84e70976 0x12240a8846901be))))) (q (q (q (q (w 0xa7e2b1864683af 0xccc73a8283090e 0x37c22a86cf0496 0x13d40a8855d08d2) (w 0x73c0eb832d0912 0x92c0a8855d02aa 0x115424484f50d9e 0x156c7a1415181be)) (q (w 0x33ec3b685ba82ab 0x13d40aa845303a2 0x55636980df0912 0xf401d876f1e89) (w 0x16ec02781410012 0xe3c2cb8f43090e 0x173459e8cfb0c8e 0x55406f848909ea))) (q (q (w 0x121427982648077 0x74444e8f430b72 0x4ec0cf84670076 0x37c22a848909ea) (w 0x5442b7807d0da6 0xf4236813a807b 0x1c144403d8912 0x191c2b184870b76)) (q (w 0xf435c846901be 0x12242d5855d02a2 0xcac6c7404f89ea 0x1f624484f504d2) (w 0xec0e8829f1e85 0x115441384d502aa 0x13c01e86d301be 0x6e400782be8077)))) (q (q (q (w 0xa640738d8f0c1a 0x127424086f30b2e 0x37c24484f50c72 0x13c0a8803d05b6) (w 0x101c7bc403b8076 0x13e13f902e807b 0x1a3a06fc5630c65 0x2f9471581870d32)) (q (w 0x4ee3aa8ce9090a 0xcf20a0c5cb0f31 0x546351879b066e 0x3ddc0aac6a30845) (w 0xe1a0c3c9891406 0x169c3bc864f0d4e 0xefc3cd862b050e 0x73e0fb8a82833f))) (q (q (w 0x33c31586e700f5 0x25fa13fc1cf03af 0x2972141c98b043a 0xa0c0aad05702aa) (w 0x73e0e7827f0176 0x275406082070031 0x24840e1800d0026 0xc315864f033e)) (q (w 0x5940d7816301b2 0x1de428982ab054a 0x9a43cd8c6717ae 0x360e783bf03ee) (w 0x73c00685a70005 0xc2d3833c801b 0x17a434740138f36 0x1a7c3cd83af0502)))))))) (q (q (q (q (q (q (w 0x30601d8a9a8033 0x12944ca40d9a0ae 0x3e341258a9a82c7 0xa5c2b1801301b2) (w 0x59682b879b0ee2 0x1e0c2d686c51d79 0x338c2b187190a26 0x178c1568855165e)) (q (w 0x3640b285750f36 0x360c3800d0026 0x22342898ebd0b59 0x61e34f824b0eea) (w 0x1e6c00689f90fe6 0x58c0b28f8d04ce 0x362b1801301b2 0x3e34133879b030d))) (q (q (w 0x5940068a0d0ac6 0x22ec00980d902c6 0x31aa006c163001a 0x122459e40138bc6) (w 0x36006801482c7 0x10842f085df0e4d 0x241c28f06802b 0x5960968181001e)) (q (w 0x13a0c0c1f91af1 0x101431b404f8516 0x10c3f94187865a 0x6be2f98a6a833f) (w 0x163a0c0c18107f1 0x1a520e1c7551d56 0x2a543b241cf90da 0x4241018c0483f3)))) (q (q (q (w 0xa7428a88268407 0x5e00b83230baa 0x137c2718b010aa9 0x29cc61042078232) (w 0x21ec751424ba1fe 0x9fe21087a684cf 0x351a140c4210f51 0x108422f42838842)) (q (w 0xa2e21088248513 0x20a214bc421166d 0x10843cf429f8842 0x5de21081768557) (w 0x19fa15dc4211c8d 0x108483e42bf8842 0xbb6210907e85b7 0xe52196c4211895))) (q (q (w 0x10842f643338842 0xce62108f6c866b 0x14d219ec4210d59 0x108416643618842) (w 0xe162108576859b 0x120dac4210369 0x108404840058842 0xe3e21084cc8123)) (q (w 0x7b21cac4210995 0x2047be41ed8842 0xefe0e985d0875f 0xd2a028c1d300a1) (w 0x18ac143434b8c56 0x9260408248850f 0x2ada193c749064d 0x18a40a743db8c62))))) (q (q (q (q (w 0x5fe27a817e829f 0x48a046c2050119 0x1d340dd41238102 0x14e0298a248377) (w 0xfe63ab82850b5d 0x101608c84651075 0x14fc0ae8cad02bd 0xe5c0f6415f8a72)) (q (w 0x108e15582968843 0xc7e1b6871d063e 0x3da21dc3931b55 0x2c899443f845a) (w 0xfe4093807a8887 0x41445be803b04f6 0x2404080cf0dce 0x248431586270016))) (q (q (w 0x260678a5d0c56 0xfe64eb86e70951 0x2f8c54244478102 0x414448486cd010a) (w 0x287c4968c1f15fe 0x13fc315800b0dce 0x3ac02583892216 0x2c0408087024e)) (q (w 0x13a025c4470012 0x238c1728a1f075a 0x12c88586e7125a 0x111c004862b0016) (w 0x189c11d86292192 0xec82b4009819e 0x287a004c6270012 0x283c50888e305ca)))) (q (q (q (w 0x2045be844d1442 0x33c0048a5c8097 0xf3c03383d08013 0x19e8628436809f) (w 0x2161f682d10f11 0x34dc201840d07c1 0x7c1c74087830a 0x21040a580c70aaa)) (q (w 0x349440187c30f5e 0x6c19c40eb8212 0x31e030814b018e 0x125400d85e106c1) (w 0x21640a581490c7a 0x32f403088030f86 0x4241028e1106da 0x6c0bd81ec80c3))) (q (q (w 0x52c0ec8ab90c7a 0x8143e187af10b2 0x1be4654401b8212 0xa24192817b0bc2) (w 0x1ee43dd87f70556 0x74064853701ea 0x8140a581490932 0xc7c19e40c9868e)) (q (w 0x5ec01185e10926 0x21740ec8ab90c7a 0x3243df87c50fa2 0x2f1c3b3836f068e) (w 0x18400d88911006 0x6e2c482050212 0x8e24a80b3008d 0x238a023c0b714b9)))))) (q (q (q (q (w 0xc9a059ca1f072e 0x400c1e240c98776 0x152c6db8c430192 0x28640408143062e) (w 0x4fc06786e50dce 0x33c373814303ee 0x1b9c45e821d16fa 0x405a064c21b019e)) (q (w 0x1b9c2a58e7101da 0x3240fb80bb019e 0x39c413e80da81db 0x18d402f81f70a96) (w 0x22f2076c0ed01b7 0x33c3738909042a 0x87c5be40ed81da 0x2422093c0ed1162))) (q (q (w 0x33c00186e7177a 0x60c484411b8236 0x282c0c780cf0dce 0x46e05d81f70236) (w 0x85c08d818f1da5 0x18d406480bb16fa 0xff44f8411b824e 0x50e85183d4827f)) (q (w 0x60e31381a11831 0x63e0d3860b0ab1 0x6fa0d0d0d30ec9 0x69e20d8e0d0c32) (w 0x32f20dfcc8b1535 0x2240d342158212 0x18b44f787231212 0x1b8c47e40898bba)))) (q (q (q (w 0x10620d3c7231176 0x1bb431e86b70aea 0x4240ec87d110a6 0x2fc2e186851346) (w 0x33c52e869720a2 0x128c2af8220842f 0x85a10dc79b0542 0x238c1bb821b075a)) (q (w 0x944067800314ba 0x6fc06886290c5a 0xb5416e83e0842f 0x2a6c6a88a208437) (w 0xf94201840f13ae 0x157c347421d9212 0xa641528a9b0442 0x2a6a10fc79b0542))) (q (q (w 0x8741ef80e72122 0x18b410f80bf177e 0x5bc1fe81bf0436 0x39e068821702ce) (w 0x1c20b7d0cb05fd 0x5ba038c6310c5a 0xc344eb416f968a 0xb041ae827b017e)) (w 0x41440b782211902 0x18b40388251019e 0x39c0df821f01a2 0x719536)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1004403328727646255),(1,15034212505),(2,143617366974359995321851920390),(4,123710024900743),(5,16980386015),(6,1121518917392867442),(8,1349333934173743100870158449731975586219433998),(9,37783211994024354503131168),(10,2515308503280075556285756197109812),(11,4766915968432169989640401739473011),(12,9187519002831188582569),(13,164713282907300581937537245383196120678425),(16,86742604520875811462660118),(17,145138823274502),(20,29319808829440772280672285),(21,869297544030847121),(23,139102583791803),(24,15772180666),(28,9039909005499762663605),(29,1058472921126355058),(30,842272646657949843),(31,999917878290948253),(32,986391135013740701),(33,127008559587443),(34,930978063257944152151251673116),(35,14899101743),(36,534848433988481306033139097735),(37,3189349609226225379731627767166091819653259286),(39,1414163272303001611),(40,981886983817388059),(41,6937138747480824195424324179132471),(42,83022792745098),(43,68009973429068588358238352),(44,977399330331181209),(45,15503532177),(46,16979959863),(47,1008893188151312417),(48,16617317566374688207582504735411003417),(51,284745856294081232413839851546),(53,1785946),(54,4462669911486872350414054800654482),(55,74356096071763240099594374),(56,75263860487194792958844960),(57,1139532216458084546),(60,68010157901031067291451425),(61,864778000074915873),(62,8671014676762780393586),(64,1581239),(66,114859537981668596111482906),(67,869297543158423709),(68,616561545111478049036470698012),(69,16980467881),(70,436896997912600601),(71,37783175050993312446734415),(72,963203790936997240536834424849),(73,1013393482733314071),(75,86871082655759),(76,5030619471559233034823523358998559),(77,616568497505045712391198146712),(84,10604380303),(85,41875712459469586383053874963440918575),(86,9298280536465590632563),(88,1116998272919207993),(89,1116976275706552375),(90,767611684168065468537604784168),(91,15503966322),(92,1008905832937685025),(93,1245208),(94,1581110),(95,119858848432296),(96,129207717544050),(97,5111781294601472406989464989786182),(98,864776895597092923),(99,214036185039945389884543622185169514101459907418177551),(100,6509830169),(102,58337607614444171949105267),(103,46),(104,14967037982),(105,1134992873239355453),(106,2028471242300489109506482273075206),(107,1022573837773095336522956595222),(108,15101280370),(109,7121154867514338713633),(110,16980345020),(111,1008928926708514930),(117,1003653327783565184292127319654322263709417497),(118,106112536551457),(119,1139534415481421978),(120,139104597401788),(121,37783396492984790827851801),(123,1013430325702033561),(124,1008911880117485601),(125,623996741243946143484949684249),(129,1121525515335147634),(131,9297861641219789971484),(137,1135043453391888462),(141,105563787370529),(142,69823694172875456475504787),(143,7932964726946336424000),(145,614092615581615862796298305670),(147,9664471073),(148,9335169523210123346035),(149,1135012671697158205),(152,7158160953350030549130),(155,37783396492986988307603485),(156,66196473861552366888730738),(157,571995401502796124848812802183),(158,963870386017198219),(159,123158188507169),(160,9335115471219240435867),(161,17833500702891379806879758),(162,5111781285532056648456095901614112),(163,616568194535689516738900566168),(166,5132066198220639748156705941659800),(167,69823768112991732306780275),(168,9187537018329813762217),(169,623996741244392052081371799599),(170,136900539990063),(171,2031736),(172,15200662100124700508185),(174,7859263322892843270280),(175,527426234951974958342899630214),(176,34760011924706101771321366),(177,9187537021627878678642),(178,999899733261787283),(180,309521584070553912365539541018),(184,1288072926284996634),(185,1013412731167154326),(187,14942272545964605792262),(191,1121523315305152626),(192,139103993348314),(193,1013430325769355422),(195,9150643533480057020530),(197,1121520016837673154),(198,842259452384034894),(199,9335052420823920361630),(206,9150422813660022513722),(207,1008928922748739680),(208,299616552598978336931411582998),(209,117651435413527),(210,981886983951990811),(211,1135033564565086301),(212,65894390138245978464043143),(213,76473708734152178757288051),(215,309521584070576445756839034909),(217,1121523315372531878),(218,1010265462141132823407404638240),(219,537320987417808517285672173590),(220,8338910223695779127410),(221,9187518997881440100524),(222,972895731106496662),(223,2039984),(224,1013429226861772953),(225,8523395679382079324310),(226,139102919172151),(227,215421213946507966182341214239),(228,1008893188419747873),(231,1837526379173314600),(232,76171477279255118197964914),(235,1013432524591005729),(240,123709823868961),(241,1008923974476439630),(242,869297544232173725),(243,9298276029017134923869),(244,36573843362474465589395478),(245,864776895596863519),(246,3122240456195116056904715727660354541403062278),(249,968380033428332691),(252,1400686012351053880),(253,8671010166568365080690),(254,9335110974217756622962),(256,1112507318345924655),(257,309519768837001462063827247129),(259,3247018813574862864415),(260,195),(261,475416730533405106881914126350),(262,27506087995559712257204246),(264,8043492068447883051041),(265,36574286156377732552253472),(266,16926990841650492131721241),(268,1008911879848984609),(271,1121518917191606441),(272,136904701575352),(282,8043649714780571410522),(287,1013430876867403933),(291,106690950599804599530684447),(292,123160269086784),(293,299607786041985620508739362830),(294,1819518574713471015),(297,194620672491619),(298,9113533846159560491159),(299,873792345753075846),(300,873796743799586950),(301,124804368777350),(303,156547503123621811077211596800599508926496),(304,873791246241448070),(305,873793445264703622),(306,873797843311214726),(307,126034796857414182844719159),(309,986376289995956359),(311,869298643206905995),(312,104576326557677776622018591),(313,1666451723256750181),(315,11437526291494759424041),(317,76170370253843043344187423),(318,106114214789273),(319,1823976541990764550),(320,1841990940500246534),(321,1012721393541430119660534218762),(323,1013432524591038578),(324,1805998431794724936),(325,1824012830304206920),(326,614076294640027436117242904608),(329,1058473471284396146),(331,1747451636638908488),(333,8523409194577598709928),(334,71032583247640519962632307),(335,1837523629186318408),(340,7121235940555579719758),(341,1751918947952836614),(342,12987070831177367224352),(343,6937198168602709920719459677266008),(344,1121523863517569138),(345,5801393134317497642352485331558432),(346,10994736874783114616842),(347,4543789635498434097596882393235481),(349,15089702383366206349318),(351,4021867635813772754988),(353,128654404575370),(354,3793263718511453111298992850067481),(358,29233222134314316329594321042099601097795785900042),(361,9298280536465255104627),(364,16711491729),(365,14942425704640249831496),(367,139103322177696),(371,122601586933790),(372,6369444173129812637842476311650351),(373,1139534415212855456),(374,15053106169082507141192),(375,8191322748760469225625),(388,247603725700719154157431570448),(389,284753715345052498618726211606),(391,1139539912905294018),(400,14966013982),(401,995415927595483293),(403,1121523312889266344),(404,1107986125795041427),(405,100617462112370),(406,14351814606019314769930),(407,427413762655321143917864083924467887513646),(408,67102319806644185816260750),(409,14351832620417824284678),(410,15052993577442286829597),(411,9187537022178238865602),(413,819754100241612915),(415,6899906535768945041562),(416,75264709114053753524732088),(417,1040432130579177617),(418,1139537714217492667),(421,1013410532143874201),(422,57123921881760154756759566),(425,1004423123561496710),(426,41875712444584986988392238206501191712),(428,130304208887976),(431,9335115477815706222749),(433,9187491980682326179997),(434,12987052816778924843040),(436,37783211944482009621430304),(437,98967590625448),(441,75264155229773255257055264),(442,8228076619823291138216),(445,1445719259778662482),(446,57128644883333043824279686),(447,8191340768109532520602),(448,1139547059865100403),(449,1013431426891710658),(450,15052993577442018517068),(451,1013431425616593053),(458,517249969361716922252418954640481151582236),(460,139103993036917),(461,1008911880116879393),(463,65893357062023359596052636),(464,986403780672577695),(467,8302025737250526142609),(468,9335110970919355957363),(469,1121523313090666662),(470,16711999661),(471,106114953125942),(472,5111553493986764110345656603181088),(473,1013431974969450649),(475,12214255663),(476,869298094256513184),(478,98967926169768),(479,1008892088638775327),(480,616568497062287809880083726488),(481,14967070873),(483,287236849089221411937397956634),(491,963870386419859479),(493,968361891486376071),(499,76473229073769164979773555),(504,106115422724241),(506,869296444452053127),(507,10551974491763392094230),(508,12886401088),(509,136905640812658),(510,79),(514,26297162157928485549760538),(518,869298094189404320),(520,1121520016971808928),(521,4564047298997345654331192781152392),(523,11437526309087280939033),(526,96723400680084068257685536),(527,8671010157770795475113),(528,25577627984503713000079161318581366893230698872838),(529,247613398103517339262421909510),(530,12655011417952782385177),(531,9076843046387410739414),(535,8265105218154795892800),(536,9150404801458388541468),(537,15503908978),(541,7626953570371634206016490975977494),(543,1013430325702025369),(545,15101321340),(547,1499200),(551,139103992979549),(552,71031291804385585078034547),(567,136354878693581),(568,86446239720557494717898774),(573,1108019662846050418),(580,129208120270962),(581,37781108803955435071840270),(583,36573585103549434169655327),(584,127556302250144),(589,15705333875),(591,26599578120805276585287706),(593,1108012515215155369),(596,12281446446),(600,86441406191725022686732313),(605,119860459298954),(607,76473228605323876575412256),(609,269902967976462551764787347462),(611,981883686357368922),(622,262473513392659557448776220682),(624,12617969311018599497743),(628,120410819158130),(634,16577781874),(636,9076856557736384094374),(640,76472749318795165126877341),(643,916177787583101432530488442964),(644,819734300642762767),(645,12470512453668838203410),(647,9150697576126098096243),(648,9076798001594171072659),(651,64475265903537215234865257122017591328),(653,15436898419),(654,1116971880478400527),(657,4990042282019808936601927029932147),(658,1008911880117420065),(659,76171514222283411542409331),(662,74357276834540539056701554),(665,810742502202245148),(674,1121511768218574962),(677,106114483224733),(680,12618090910408166268998),(683,1121523315909501042),(691,1139513522210095258),(700,69823657419017042332819571),(701,15200662100674456322073),(709,15772000401),(710,123709823377553),(713,856730677555863145197710762062),(716,106115489857681),(717,1121515066753458290),(718,129208186937489),(728,74961702850856956573515928),(729,121510196109427),(737,1121523862846480534),(739,10551893412126692392977),(748,9335169523759611019379),(755,1058452027854921882),(760,1139539913844727977),(763,9298280536463375671411),(764,8043492068451037167649),(765,1121511768487010418),(769,1121520564311597170),(770,1116992768381034553),(779,76171477238696330990370930),(781,74357129242571347149774963),(784,6936818044912748806259),(786,1139547607003177007),(797,9335169523212405391475),(802,1013431974969606304),(804,4564091871487704361947860422541448),(805,1139547060267753587),(811,6899902032168378056819),(812,981904029939548275),(813,67103463626397585247453299),(824,1139531664151781490),(826,123709823836320),(827,9076770979995400265878),(835,80273610948715),(836,16712024297),(840,8301904116411758010391),(846,299616249482075199291347124249),(848,123709554942097),(850,9187586568370672705720),(857,2398328957001978265617),(858,1013432525933666459),(864,864777994169081871),(867,1116976276981882958),(877,1135044011000389853),(884,1819512530419695662),(887,1139535513248047272),(897,139103993348282),(899,42041297796418856933272514776873041942),(901,963857191877664907),(911,549957784193497929607120731413282958934050),(913,1135026959375114318),(948,16980582593),(959,19647258430245742634549270),(977,3579078226246335963158),(978,14315123789751604543522),(981,4612122915974116999197),(982,1058448728715944075),(983,3514655),(984,3547451),(985,36574286124867380379582496),(986,3285257),(993,3514649),(994,3547417),(995,106394622395774242019573792),(998,1884238),(1000,3383583),(1004,3547423),(1011,1040450275608092807),(1013,15089914059146635075594),(1014,3383599),(1016,986394433817034909),(1018,12618009843415447429145),(1022,869297544567718041),(1024,16926990841650492131688462),(1026,3547447),(1027,3383611),(1028,3416379),(1031,14020088512500852293692),(1036,56830298138663674387236916285111795743),(1037,3547457),(1043,116561924391106),(1050,711654513233231905),(1053,10551929453568162258970),(1056,3514711),(1058,138554170466505),(1059,122601586999374),(1061,3514715),(1064,986394433816969373),(1068,3514721),(1071,1116972981198831736),(1076,1053922586415644778),(1081,4503237210804313755287719671758870),(1083,16577749175),(1084,1860050425496748082),(1086,3449203),(1090,107),(1099,309521584070549423609117614102),(1104,26296202859679909463449626),(1106,7158178974346951868550),(1110,9150593984536695742522),(1111,9297870661063897899023),(1117,16913318012),(1138,963853886832238615),(1167,11585118278274758623261),(1168,1294366),(1188,9150449853955188408377),(1190,837768498281513018),(1192,864771402066083904),(1196,80273610948686),(1197,1523770),(1200,981864992377716826),(1203,1013431975707672733),(1208,103366643630131),(1210,7896026202252887867535),(1211,8302034738952155693201),(1212,708157923351723369901733822496),(1217,96718677800160054364004384),(1219,1753174),(1225,1058449279075737739),(1231,8191196629278802469009),(1237,58639839069354975732777094),(1272,1008911880251097121),(1273,837768498616868922),(1282,1053945129088532618),(1283,871585959133831136440144814112),(1285,9799024774),(1291,37782916774043986778521632),(1301,15436791894),(1314,15436611648),(1324,76169411027718040785748122),(1325,981870485908709403),(1326,1884207),(1340,10551947470165694996502),(1341,10603585566),(1342,19647110820264355939172366),(1344,3449209),(1345,136902151053472),(1346,8707408202121857138720),(1347,8264979067335235330075),(1351,284755528881373903497283764246),(1353,284752505349182113926925770781),(1355,16644882552),(1357,230),(1358,36574286084320138245832736),(1362,86441553801713007995387935),(1364,29319808829428677921341469),(1365,1022419930287661190),(1368,968374535870169230),(1369,11437526296992653131814),(1370,11806479192865622130736),(1373,684613669787197518),(1375,2629947),(1377,309514328670813196232205615135),(1378,1013416029701980302),(1379,1891529437762207758),(1380,8154325639884241059904),(1381,16980467944),(1385,139103993348298),(1386,19647258394216945615552526),(1389,309521584070576447957808676896),(1392,1139513522008596634),(1393,15503966423),(1398,3449143),(1400,37782289463144991374442527),(1403,3383643),(1404,29319845736440270149992480),(1405,36574286205931623916429337),(1407,37783211917454912755327005),(1412,139103322202272),(1413,3383607),(1414,10588976082247068418073),(1415,15704997946),(1417,284752808613717738307371589657),(1419,3449175),(1421,26599578080272879938953242),(1422,3383639),(1429,206716307021912),(1431,3416445),(1433,9150593972441799458873),(1436,27808651527870649867649038),(1440,986376289995923603),(1441,37783396411922745173434393),(1442,16711999683),(1445,7121289988699447361689),(1448,29319845722916825407553568),(1450,7084369463005371957271),(1454,3416411),(1457,12765664863547799822362),(1462,26599578080260235488075790),(1464,15436333086),(1469,12885426223),(1470,1572928),(1472,11437499272096353927190),(1475,106390084357094681826557981),(1482,14564270256),(1484,15705309280),(1485,1135030266030686301),(1486,1121502421430042769),(1488,4990044759108075033841701679734806),(1492,9076843046387410714824),(1493,3383667),(1499,37783211921949166198521888),(1501,3039543),(1503,102816753819802),(1508,129757942718609),(1516,13651153631026661179442),(1517,4464580488031405129753),(1519,19647258443765338347929626),(1521,864777999538044961),(1522,8523395679932774531207),(1524,1116998272918601785),(1529,139103993348266),(1530,111834973429807369564209202),(1532,139104597401820),(1538,309519768837001462063827255318),(1540,12618117929806504124441),(1541,139104060407989),(1542,11585073225236054728730),(1543,1013428673951506525),(1545,15839584457),(1550,1013416029702013078),(1552,10551929453568162258958),(1554,534850852282936972501587271825),(1558,26297162157928485549760526),(1563,505132735110898818910633672840),(1564,4464548965583463874585),(1565,13872496542762007986201),(1566,113643639274792352479641625),(1567,123708011520153),(1569,106115020226720),(1570,16712040679),(1574,74961702850856956909060248),(1579,1013397337668722827),(1580,16980484143),(1582,1121531562716274869),(1585,1013412731167121555),(1586,1107986124989735047),(1588,8301908634863651774621),(1592,10551929440923711389721),(1593,16711999710),(1595,309504657042854804172140847118),(1596,1121502422705283248),(1598,37783212025546253091168285),(1599,122608499826841),(1601,36574286084320138514333728),(1604,14966579353),(1605,16711999664),(1606,12618009843414642122777),(1608,1121530463204991160),(1611,129206240805035),(1614,37781108803955435071840278),(1618,12765709902292852490266),(1619,299616551934913580619228512281),(1623,1860034480363323414),(1627,71637525804319498481320090),(1632,2072813),(1634,26599578134303431016497166),(1639,123709823385689),(1674,71331087906225955992436768),(1675,12765561280205473407007),(1690,135804787269792),(1693,999887088878010507),(1700,123617277192009961460531234),(1703,98967590600750),(1708,12953428128),(1710,8707408186728694349856),(1718,9076798001593969664135),(1719,616568497505077240885111349426),(1724,139103993299125),(1725,11806479192865622130720),(1731,309521584070549411513952870417),(1735,9076843046387410452648),(1738,16980467888),(1742,15503966391),(1747,15772483789),(1761,80273610948655),(1763,842273747780214938),(1764,1139539913844531345),(1768,1139509673315147823),(1769,11806479192865622065184),(1771,1139547610493149365),(1775,1139547609687875765),(1779,1139539913106366621),(1789,34760233285634986286137366),(1790,12618090910408166268950),(1791,309521584070535900715876286496),(1793,8191178615430451511443),(1804,1103488024195801248),(1808,16711925943),(1813,116009685147786),(1816,15704965174),(1820,100065222598710),(1823,14020088505352482938909),(1829,114859759342597481028821024),(1833,122105197422654854925770786),(1836,1490998),(1839,15436529718),(1844,1013412731167154318),(1846,1058470171877130378),(1848,106115020071065),(1851,986391134678106271),(1852,869295894964723857),(1857,10551947455322220896270),(1860,4990044759108075033841701747089430),(1861,67102541172092063523791002),(1862,9298023808193931870364),(1864,873796744135131270),(1867,8043748777478558138458),(1870,968376734960574611),(1880,986404327542382734),(1881,106114214731921),(1889,837756402579128347),(1890,12987070831177165439005),(1891,1589834447854518322),(1892,26296202859679909463449614),(1897,999886538719502471),(1898,810742502202261534),(1899,8744815164959368052930),(1901,8191196629278802469006),(1905,36574286124867380446691360),(1916,123157785739322),(1926,1116971880478941263),(1940,76170628670473784838586524),(1944,8670969634721742692491),(1961,9150422813659485626426),(1966,136904298455193),(1969,1134986279256858703),(1970,1117015867252736089),(1971,138548129792097),(1990,1008925627905581208),(1992,8191178615430451536019),(2001,8191178615430451511449),(2019,14698602679),(2025,124806650757288),(2049,15503589545),(2050,15503728809),(2054,11437499272096421175318),(2059,98967590600782),(2062,1917158),(2067,16711688361),(2069,98967590600851),(2071,98967590600839),(2073,1008905284121591904),(2077,544755279439118145865691332752),(2084,1035926881885814886),(2088,1916975),(2091,234),(2098,15033172015),(2099,1835104),(2109,1013416029702013070),(2114,123617129618052973334986786),(2120,136905574113464),(2128,123709756547229),(2132,11437274089915626496022),(2133,15503794352),(2135,1139539913844588713),(2139,12765583798204147130397),(2141,1013430876934217881),(2142,1013430877135978650),(2147,1013416031648391321),(2154,262474119626695491017844785186),(2175,11806461178467179749408),(2177,15705047104),(2181,16912449583),(2189,13651113095329869389874),(2201,2064508)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2577049 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2fa073c62d00d5 0x1c8c04489091bce 0x177431686e720a2 0x39c03885e5019e) (w 0x18a483381bf043e 0x2261cb821480e3 0x2f7a073c62920cd 0x242417b835f07ca)) (q (w 0xe745548c5914fa 0x6944f78a5d04f6 0x2220b7c3c90dce 0x9244d18089863a) (w 0x211c50f81a502de 0xc37388e30d8e 0x37c2a682fd019e 0x34431486310c5a))) (q (q (w 0x5be1e480e700e2 0x268c0008d9504f5 0x238c50f81a50112 0x33c00186e720a2) (w 0x43fa0dfc3c901be 0x108a10acc0d157e 0x130403284fd0b0e 0x76c68b90b70c7a)) (q (w 0x17943d7884b10b2 0x18b40b781be842f 0x1c406886290c62 0x329c46e416f81ce) (w 0xd520cec9cf033a 0xe7477183e50732 0x414447186c71872 0x18b406f80cf0006)))) (q (q (q (w 0x287c07386290c62 0xff404089d700e2 0x4243d1801a81bf 0xc47186c70166) (w 0x255c50f80df1346 0x34431483fd142a 0x1ac0b780e700e2 0x103c06e401b8c5a)) (q (w 0x17941fe87231212 0x256c00d85dd00d6 0x6e31680e702de 0x1c64ed817d1371) (w 0x400c3788359067d 0x18a400140d19b8e 0x39c10280ba81bb 0x235206fc01b01ba))) (q (q (w 0x39c06e80df0192 0x11ea00dc6310036 0x10ca06ec35d06a2 0x37e00d87550c36) (w 0x1e72073c75514b9 0x7fc819416f8036 0x1bf20dfc5331daa 0x419210dc27721aa)) (q (w 0x36c819421d824e 0x36e18981c9061a 0x33a10fc481104d 0x39c0b74047808e) (w 0x19642b940e7819e 0x41920b7c01b0cee 0x1b9c1cd423b8192 0x9de6448ed284a3))))) (q (q (q (q (w 0x1552152c01b15c5 0x17bc1768385091a 0x137c2718b6c8583 0xb564298ec485a3) (w 0xadc61c844f0225 0xade50f88e31426 0x5141f480411379 0x284c15b8acb1442)) (q (w 0xe74313801b03c6 0x185a020c8e3143e 0x61c24482850272 0x104149807d03fa) (w 0x405a020c3c313de 0x1674020807d80b6 0x287c1ce86b3117a 0x8140e9905114ba))) (q (q (w 0x284c00083c311c6 0x177465b40418c4e 0x26f441383731826 0x3e3401c873901c2) (w 0xa1438583531c56 0xeac2e182211922 0x6c4f780010376 0xf0c828859d14ba)) (q (w 0x25c2000c6271426 0x26f448480eb0322 0x255c1c88c050f56 0x189c50982050b6e) (w 0xe600d8a0f0216 0xe45be831718f1 0x317405680011346 0x414452e879b0206)))) (q (q (q (w 0x8140f181d31442 0xf0c47186271426 0xb6480b40018036 0x6828859d0002) (w 0x4203ec59d00f9 0x7745b687d105aa 0x268c03e8097117a 0x288433790510082)) (q (w 0x81450f857d03a6 0x283c08586271426 0xe744eb40118036 0x1bcc07d8897075e) (w 0x4450886330076 0x42c0e98a2120a2 0x4650f801b141e 0x104c555807f04b5))) (q (q (w 0x26f408e8c650472 0x2bc447189091346 0x446c38c2d0d6e 0x13e44eb8be3143e) (w 0x22f405484750d16 0x5446d380cf012e 0xa6480282a30542 0x415c54d83150946)) (q (w 0x28844f7879b202e 0x13fc315892d0016 0x6c50786271422 0x1bb437982e105fa) (w 0x242461283868023 0xc6457f8243074e 0x9a404083a313ae 0x303c3c140418382)))))) (q (q (q (q (q (w 0x2eac42588990b26 0x363c32886fb10fe 0x41446d381c10082 0x2c51089ef0f36) (w 0x284427f862b125a 0xb8400d8a0f0c4e 0x9a437686c50de6 0x21145d440418022)) (q (w 0x6c3cd849b203a 0xe74223407d8016 0x42c07988971346 0x33c52e804111c6) (w 0x2c5108a1f0226 0x284427f862b125a 0x10600d8a0f0c4e 0x62c1a0835d0ee5))) (q (q (w 0x4403e8da70082 0x149a008c79b13de 0x1063cd87730e72 0x268c4de8aed1701) (w 0x9d404083dd158e 0x6cc04b83190d6e 0x33c52e8001015a 0x317413682690036)) (q (w 0x18bc3cd86ed0082 0x2844173810b00ff 0x288447180c90026 0x4400d8a0f1426) (w 0x1bb436280410aea 0x10600d89868027 0xfec2e78bbf0eed 0x78a054c79b0bf6)))) (q (q (q (w 0x1012070c01b07fa 0x13fc0be820d09ca 0x2ea08eca3d143e 0x4e602081570b06) (w 0x1f3203ec68900f9 0x3841fe80110d2e 0x189c06c41398272 0x33a070c13901c2)) (q (w 0x26449341398962 0x6c319409993ba 0x61e0218a9682a3 0x6460a880431535) (w 0x6ce50f808d127d 0x7061ce8cc11ab9 0x1eea0f1c62f0366 0x3d400f80230f6a))) (q (q (w 0x52c2a985550196 0x2c742f584390292 0x3b8c1f9881b0f8a 0x37fc3d588931112) (w 0x78c8998c3d0e36 0x7e31781b3073a 0x16dc00f810b0641 0x419c07080410322)) (q (w 0x2c4030401f8492 0x273c570802f0636 0x79c41d8a7902ce 0xa454787d91236) (w 0xabc49f810f1086 0x295c4b989b5030e 0x7c4c380e1147a 0x1c434e40238036))))) (q (q (q (q (w 0xff41aa402993b6 0x407472f8181072e 0x8c0a880430a36 0x10ba011c01f01c2) (w 0x204c3df87d9059a 0x5ec06b88431386 0xe5c02980f302fa 0x13fc34e8afb07ae)) (q (w 0x67c4998a4b1352 0x8c4b18a411462 0x6c00f898701c2 0x24fc1688a1e8047) (w 0x1861cb8e5880a7 0x261c011862f00a6 0x1c6070801b003e 0x18f2065c2d11379))) (q (q (w 0x1f0c42c802503da 0x255c401880102f2 0x403418e8089142a 0x32c72c82d11626) (w 0x8c317805307ae 0x38400d801f130e 0x109464640cb80e2 0x2e8480e40d788ea)) (q (w 0x1e6c25f849b01ae 0x37fc1f2803881af 0x2344d180d72266 0x8c317805307ae) (w 0x38400d801f130e 0xc6c07540d780e2 0xbc0a281ad0fe2 0x3964168895713ae)))) (q (q (q (w 0x38406583c901ae 0x16dc00d801f130e 0x2c4a00fc0710046 0x7c490407189be) (w 0x200200fc0230c5e 0x8e589831d09d6 0x33a00fc01f20cd 0x7e00f80cb8476)) (q (w 0x70206bc39d0589 0x1c8c5a140eb81c2 0x3ac1fe89bd1442 0x415c2448a9a81d7) (w 0x55c12480eb0372 0x28b2075c01f0036 0x14ac3d940f58366 0xa0441c850b0a52))) (q (q (w 0x5d46048555004a 0x31c40ee8b1d02f2 0x255c4de8b0d02b2 0x104085808d01ae) (w 0x92449080f5073a 0x6c07585b70c5e 0x32c833801f01c2 0x3ae2448e88804b)) (q (w 0x3d6339867b17b5 0xdbc31e801d0841 0x1f1440288530296 0x2c6c4218b1d02f2) (w 0x1e6c075401d991a 0x186012806081d7 0x30ec1a784950029 0x52c31e82ad1656))))))) (q (q (q (q (q (q (w 0x1f1442988890292 0x43c6468843163a 0x11d40758a9a802b 0x6c4c3810f002a) (w 0x55c0308e5900d6 0x415c012801f01c2 0x1861128086802b 0x268a00ac01520cd)) (q (w 0x248400d8987011a 0x3d450c40878c5e 0x3ae1cb847501d6 0x52406381b10c79) (w 0x2c743ec87c510a6 0x2c6c5b6801d1086 0x415a00ec397191a 0x28544ab801d01d6))) (q (q (w 0x2484029808705a2 0x16dc4c3801f01c2 0x6c00a862f07ae 0x560659067004a) (w 0x287c42187d90271 0x249a00ec2af127e 0xfe4058401f8052 0x30f451f4025873a)) (q (w 0xa642188931bfa 0xacc1f488971381 0x24b200fc01f086a 0x189c00d86e70096) (w 0x7c067862b0016 0x94014881b0fb2 0x18ac020801d0016 0x6c07080150c4e)))) (q (q (q (w 0x42c490401d8102 0x18ac72c801d003f 0x69200ec0150082 0x31c40ee8b1d09c2) (w 0x2484586857b01ae 0x38472f8081148a 0x7c313803b0c56 0x189c00e803b152e)) (q (w 0x7600a80410c56 0x189c00fc0fb019d 0x54020801d0016 0x7600a86270182) (w 0x18ac04083fd00f5 0x7c72c4025802a 0x540058627004a 0x74060801b130e))) (q (q (w 0x2ec82b80150c4e 0x2c5c21d8552802b 0x26a00eca8115da 0x377c39b85c5177e) (w 0x189c00a801b0f36 0x180c1958d6e803f 0x1e6c0dd837507f6 0x128441340258036)) (q (w 0xe947c6877509d2 0x27fc2cd83fb0a8a 0x6c3cd80252092 0x52014c627002a) (w 0x2efc352404b875a 0x17ec29c85cf0b5a 0x6c3cd83fb0152 0x58a029c627002a))))) (q (q (q (q (w 0x1e6c34f8489084e 0x74c0a840878036 0x33c13d8b7c8137 0x30604d800b0153) (w 0x3962063c4f71989 0x13dc23d831b2152 0x1e6c5768b170aa6 0x35e00a83fb01c2)) (q (w 0x3ae84881470441 0x33c37386970021 0x3d654d809b002a 0x31740e686b50bf5) (w 0x190c0c584d9017e 0xeb45a285570d2e 0xec0bf8c450db6 0x2a6c005800d0f36))) (q (q (w 0x30407a809b050e 0xe44eb403b802a 0x2b2c72c913305a2 0x3843cd869718ba) (w 0x6c4c3803b002a 0x1bcc1bc807e8073 0x6ec6eb85c301d6 0x189c13680390756)) (q (w 0x414400d89870216 0xec06786970dce 0x18948994039802a 0xe443598203117a) (w 0x12c19380191346 0x2df437389bd0072 0x6c4c3810b019e 0xc646454039802a)))) (q (q (q (w 0x33c37386970002 0x54134826d003e 0x22f43128000803f 0x644d183910d66) (w 0x1a5c085804b064e 0x33c5be86e7141e 0x5400d8039003e 0x44ca000ca9b0076)) (q (w 0x17046bd89790ce2 0xe4406e88170faa 0x38c43ba80d7011a 0x1a248818b0f1732) (w 0x9b41fd81030052 0x74c00a879b04d2 0x19bc000803b0c4e 0x6600d89870216))) (q (q (w 0x1b9c0aa804b202d 0x5400c801f819e 0x14c00f40198002 0x401d80150032) (w 0x10c49040019536 0x23c51b40198002 0xf2c28b401f8dc6 0x1a438082ab000a)) (q (w 0x1fd4082810d0cf2 0x37f42a88af916c6 0x255c1738a1909fe 0x2cbc7258273003e) (w 0x206c58e8af71756 0x18f442e885310aa 0x67c0c081a71176 0x4074522862b0c5e)))))) (q (q (q (q (q (w 0x40708b711456 0x1600d80190a36 0x18bc00683ad0049 0x2e5200cc0151242) (w 0x205c2d6843905fa 0xe4406e80d70a72 0x38c41e08775021e 0xfec08186892206)) (q (w 0x18ac020801b0f36 0x54490862f001a 0x6600080050032 0x3400c804b017d) (w 0x400a89210c5e 0x32c000ca9b000a 0x532000c00103ae 0x5400d879b076a))) (q (q (w 0xac40818688800b 0x33c3738012801b 0x322c24d871906ae 0x1a5c056909101d6) (w 0x1400a83b50036 0x409c00a40058002 0x661d683268027 0x400a80050026)) (q (w 0x640439056800b 0x400a8005001a 0xcdc11040059536 0x145a2807d0d2e) (w 0xeb414d400d802a 0x542fb800d076a 0x2a6c00080050016 0x2ec002862701b2)))) (q (q (q (w 0x165438a308003 0x2006c42d065d 0x62401e40138006 0x6608c8b80802b) (w 0x193a00fc1190615 0x4a012c5a705a6 0xef406840298886 0x24240c6833f1b8e)) (q (w 0x1a6c34b811315fe 0x2df405486e70022 0x13fc0058627019e 0x4c00480290082) (w 0x46408e89ce8053 0x34c30790ba8073 0x7a41468ed70aea 0x2fa40898a1f150a))) (q (q (w 0x268c34986970232 0xff44f789d70022 0x13fc009800b0002 0x2a6c82b80290082) (w 0xa6009862700d6 0x1b2c25b808309b5 0xe8c19483a700de 0xd0c34c829b070e)) (q (w 0x2f8c00881eb0b16 0x1e6c06786e713de 0x24014862b0002 0x2654d90570026) (w 0x287c0f48387199d 0x94349869917d2 0x1b9c4f7801103d6 0x7dc009800b0002))))) (q (q (q (q (w 0xa40048e590232 0x10427f80cf0082 0x4c313806b1536 0x26009862b1242) (w 0x44c4de8c7d1441 0x39c43738a111212 0x30fc0128d590536 0x31fc067801b130e)) (q (w 0xc00583c30012 0x356414d400b8002 0x2c3fe8001187e 0x40048c7f0006) (w 0x31dc46740019536 0x362001c9cf127e 0x600986270002 0xd7a004cb2b14ad))) (q (q (w 0x405b400b8d92 0x29c41f48c0c8023 0x3672009c9e9136a 0xfa410a401b8002) (w 0x22d43e885c6804b 0x10744d140299026 0x288201dc9d7143e 0x26f450f89a31306)) (q (w 0x2c82b403d93ae 0x268c10a83e5018a 0x275c4de81a5143e 0x1061fe81d313de) (w 0x102021c57d003d 0x405b80a90036 0x27c41d981ea8083 0x40e9807b13de)))) (q (q (q (w 0x1061fe80410097 0x22843e9875f04cd 0x2b5200fc01f154a 0x9fa029c3e909c6) (w 0x94c17d8861004e 0x13dc37f86fb079a 0x59c0bc81750baa 0x1f4435581db15aa)) (q (w 0x10dc4098bab0fda 0x94c28340278002 0x218c41c82c100d3 0xbdc1e981d50576) (w 0x17742f58027013a 0x2c745d58b2f0f0e 0x10dc4098815100e 0x9e1f486ab0b6e))) (q (q (w 0x1a2035c11504fd 0x97441b828310c2 0xafc144829f0516 0x13bc0bc85eb0cc6) (w 0x76c407878509da 0x20543e88bab165e 0xfa438d8dd31026 0x75402940699ece)) (q (w 0x1a428488af004a 0x1aa029c1d31e1a 0x201c027806982ea 0x9460283e90dd2) (w 0x2fa45108813063a 0x255c50f803d1346 0x1042db866f00a6 0x1ebc196809080a7)))))))) (q (q (q (q (q (q (q (w 0x341c5880d0f4a 0x1fa2035c307060a 0x1be08a82b504fe 0x5d40358c051586) (w 0xc74182800302f2 0x26d4467851d14e2 0xe0e98a5712e6 0x1f9438f8bbb0169)) (q (w 0x1ee00d8e3880d7 0x93c16382db00d5 0x2edc3308295092e 0xe4c1098ac31bfe) (w 0xfa438d807b063a 0x14c001866f1ec6 0x1aac00d8ef90252 0x1ba40bc806880d7))) (q (q (w 0x2fa45108025180a 0xc03589571346 0x6c355866f00a6 0xe52001c1291df2) (w 0x20542978497165e 0x37fc5db821300a7 0x1c6c18e89830916 0x26a4599809507d2)) (q (w 0x292c50988c3149a 0xc0c01340699482 0x255c45e81131442 0x1a400186e7142a) (w 0x16dc3378ef90252 0x2532001c01b0082 0x1cc6bc89f3215e 0x26ec36481c51826)))) (q (q (q (w 0x1a610a8e58804f 0xf942ea816702ae 0x209c5fc87990a7a 0xe043648c1300e6) (w 0x1ae00081d3031e 0x94c43084ef05b5 0x17742ea84f70e02 0xafa039c0010d56)) (q (w 0x285c29882cb09de 0x13b40398b510f0e 0x201c5d58b2f079e 0x19c409881502ce) (w 0xfa418e86ab1ba6 0xb3c039878880cf 0x201c184887d1132 0xa44006838b1016))) (q (q (w 0x59c1f4831d0d56 0x3014163806e801b 0x5e40ba800d1586 0x36033831d0d56) (w 0x4c40687af02e1 0x29c44b98a57001a 0x3650f86e7136a 0x2f642c385ef01a9)) (q (w 0x37fc5db8179022a 0xfa40128c051756 0x44c5108813063a 0x255c01e89a317d2) (w 0x19bc00683fd142a 0xc4ad806b015e 0x14a001c0410036 0x37fc1098bb702da))))) (q (q (q (q (w 0xfa438d80251306 0x292c52689a91666 0x256c03580031482 0xe02085b70036) (w 0x36000818f03f9 0x14b408b80c703a1 0x122427a81670666 0xc05b40138002)) (q (w 0x43ce40038002 0x14e08c8c04804b 0x127a00ec1190039 0x15f408c887302ce) (w 0x12a44ce82a5130e 0x27744f4804116f6 0x19e000800313ae 0x4ec2b6851912a1))) (q (q (w 0x27543aa8059023e 0x123c4c3406b8002 0x12a44ce809900d6 0x19c25984b916f6) (w 0x27744f4804103a6 0x2c6a033c00313ae 0x137c27182970026 0x91c1b284ed0bd6)) (q (w 0x2dec254899d09de 0x7ec4f589870afa 0x1040e98067001a 0x26e44ef894f13aa) (w 0xc4eb89dd13d2 0x24740b682148007 0x2cbc40789d1136e 0x1bcc17e8437102a)))) (q (q (q (w 0x18042ff86990256 0x32ba006c5dd0706 0x204c2c085f501aa 0x2edc0b5809f09d6) (w 0x92c87f877f1bfe 0x252c4e2812b1202 0x4e4e8871b0232 0x13dc41d81672179)) (q (w 0x237400e80f30faa 0x274400983b31ea6 0x4e00081d30306 0x4c20e80270051) (w 0x26f44cd89490232 0xa940ab800d130e 0xc0e981830036 0x6ac32340138082))) (q (q (w 0x247200ec0010306 0x9e47f843100a6 0x4ac013816d00d1 0x288427580c2804f) (w 0x239418e8c051d92 0x9c1d98e590162 0x55c0068013003a 0xc0c182a5130e)) (q (w 0x400d81d30082 0x4e5bd800d8022 0x2b24013cc9d1205 0xa631a85b70c02) (w 0x237c05885830045 0x8e4ce811913d2 0x741d9802713d5 0xc7401481d30306)))))) (q (q (q (q (q (w 0x8c00089b9133a 0x267415289870232 0xc02080130952 0x4400689d71372) (w 0xc0e9813e8007 0x1e430081e0801b 0x74c020800d0306 0x16140da40038006)) (q (w 0x3627684ef053e 0xd941f590850669 0x12344048853181a 0xfdc58d87d30fa2) (w 0x4642be816d1526 0x45403184c28027 0x76c1ea8ca50f06 0x1ec4425889903b2))) (q (q (w 0x220443f8bab0fb2 0x34544c3401d8bc6 0x9e15d829e8047 0x31ca014c0011c41) (w 0x1a4432640418002 0x91407b40538002 0x15c4286821e80c7 0x19e00087550ada)) (q (w 0xf52034d0a11d85 0x9e424684c5004e 0x642aa836505ea 0x20245768b1710a6) (w 0x1f4c3ea87d109f6 0xc7408c8c21198a 0x210440c40278afa 0xdc419188030f5e)))) (q (q (q (w 0x25c17c83172156 0xc742be8909004e 0x268c50f80130232 0x1b9c50a89ef12ae) (w 0x33c00081d30102 0x22b41034013930e 0x18d400989bd1336 0x222009c9870102)) (q (w 0x284c03188e300d2 0x74c37389ef143e 0x1a655d8a1e804f 0x9e05e8027019d) (w 0x1f5437c8a811875 0x4646108cc51002 0x9c4ad406b872e 0x40088ae30026))) (q (q (w 0x341298ec68027 0x164033400d90c6 0x1660a7823e804f 0x39c42a5827d202d) (w 0x201410d406f846e 0x741c6885d07da 0x28841aa863d15b6 0x255c50a87230226)) (q (w 0x7618e8a11143e 0x224039c06f11c5 0x268c00981d3034a 0x1b9c4de8a1f0102) (w 0x842384079819e 0x74c37381a5137a 0x1bbc43f8bf48043 0x17c40c082170ca2))))) (q (q (q (q (w 0x1e400e89090d92 0x285482888850cde 0x6945088a1f12ae 0x8408a811103a6) (w 0x268c00989bd063a 0x7604080cf0dce 0x2564036804d04dd 0x3f40af815d0a76)) (q (w 0x8dc01f88270a22 0xfe000856d13de 0x2034026c2f707a9 0x24242f282171672) (w 0x2f942b684f7007e 0x45400e85750af2 0x1d5401081010222 0x10c044898711c6))) (q (q (w 0x287c50881a5063a 0x28544de89571346 0x74c04080cf0dce 0x261a00ec0010026) (w 0x74008403f95c6 0xc7400f8038803b 0x1654049401f82fa 0x7c01f403980a6)) (q (w 0x293409b890e803f 0x26a400f8a30807f 0x400e80130102 0x46401080ce803b) (w 0x7e05e831d0026 0x261c06780390041 0x7405e831d003e 0x31cc008895b0026)))) (q (q (q (w 0x1ac426e40138002 0x19414783490592 0x403460683d504e2 0x20143d88b5d03be) (w 0x210c41e865f0fb2 0x15d40db8dfd1bf6 0xc7407389870232 0x12200ec17d1cb2)) (q (w 0x72c4ac8539082a 0x39c0fb80170baa 0x7e00080fd1e62 0x1ebc404804d03bd) (w 0x1102010c8030ffe 0xe2417a82f9069a 0xe6010900d0032 0xa74413801f02ce))) (q (q (w 0xc5c48490ab0646 0x284c47180ed03fe 0x4640fb80310476 0x396418e80e7130e) (w 0x415c06786e70102 0x84200fc0010026 0x1426382351696 0xc60fb81d302fa)) (q (w 0x261c08c81f70071 0x20472c831d01ce 0xe401880508073 0x16c18b86f10d9a) (w 0x7c0099057019e 0xe473880da8063 0x17c0e48127000a 0x7c067801303a6))))))) (q (q (q (q (q (q (w 0x682002c95b0062 0x287c08980b300d2 0x2c244f7841100c6 0x39c4c381f7003f) (w 0x50a018c0811cb2 0x8400c82f505f2 0x193200cc31d0232 0x28440d28019003a)) (q (w 0x7dc0e983fd0062 0x261c0408e590232 0x4002801301ce 0x1600080b712b6) (w 0x2a6a009c00112ed 0x2d0442f4005800a 0x763b4863a8033 0x6f2010c57d04bd))) (q (q (w 0x469d4031806e 0x3f4c70c80f0806f 0x1742f8801d0dde 0x160028920803b) (w 0x667b2857d0031 0x3c0cc84b90cb5 0xff405940398002 0x18f442e8805201a)) (q (w 0x40407285d50bba 0x282c5a0819503de 0x6600089870032 0x287c484857d035d) (w 0x9ac06786e71442 0x1401c895b0032 0x74571898718e6 0x6683380011536)))) (q (q (q (w 0x10e000861b0351 0x2e6c48683ef02d1 0x25840f781f302ce 0x451e8a3f1d2e) (w 0x25643738d4e8093 0x136130826304ca 0x12bc00686e70fd5 0x2448d81071212)) (q (w 0x247c1ea85bd010a 0x1ec457b8b2f1502 0x2174429885510ae 0x2e6c18e91330c7a) (w 0x59c074856d0aea 0x1340f9812f03de 0x26000831d0092 0x287c36380b306a9))) (q (q (w 0x2401b812507fa 0x1aac3aa804312b6 0x2a6c00e80050cde 0x1c8c01040098032) (w 0xff44ab8a11143e 0x19bc3558009130e 0x2654d801d0032 0xc9c1da8c5d0889)) (q (w 0x1d2454186970922 0x340049066801b 0x402390571536 0x1c2004c209017a) (w 0xc7443c4019872e 0x1c643e3819d10a6 0x19446bc80f10bba 0x17c43818fd30dde))))) (q (q (q (q (w 0x8bc115805d0ed2 0x1454d80b70012 0x6451040218002 0x246a00cc8f514e2) (w 0x9fc1264037808a 0x11f402780710a06 0x1fd464682cb06e2 0x287c1b483cf021e)) (q (w 0xfbc71f897311e6 0x6401b85f3035e 0x1ec458e8b2f1502 0x214c42a8857100a) (w 0x261c7b28a0710ba 0x8ac77c831d15c6 0x840048225045e 0x40028a9b016e))) (q (q (w 0x260008a9b18e6 0x175a00cc0010c99 0x42ed40218002 0x10e00081f4806f) (w 0x7ba022c0010ad9 0x40f840478002 0x13e00085d48093 0x380a028c0011899)) (q (w 0x474540538002 0x1960008f2880bf 0x259a036c0011db5 0x46b640718002) (w 0x1ee0008f9080f3 0x16c203ec00106c5 0x41bf407f8002 0x21600085228107)))) (q (q (q (w 0x267a043c0011f45 0x432440898002 0x23e00083b2811b 0x1912048c0010661) (w 0x428040938002 0x2660008344812b 0x70a04dc00102c9 0x400b409d8002)) (q (w 0x600082ee802f 0x26833800920ad 0x13204fc0e7130d 0x238c0938b4104ee) (w 0x7dc373823b1426 0x39c01c8209009b 0x2a6c00880cf0012 0x32403940a9800a))) (q (q (w 0xf1a039c0091426 0xf9452d8a110226 0xfc51840ad8b32 0x1cc05681271496) (w 0x2a4373801d137a 0x33c004809f03ee 0x7dc0068a9b0022 0x122004ca9b0012)) (q (w 0x39c0fb804712ea 0x39640049056807f 0x43c00f40098102 0x18c15288e3130e) (w 0x2bec471401f8466 0x242402c806f130e 0x288400f8a11026e 0x1b9c4de8a1f0226)))))) (q (q (q (q (q (w 0x8cc54d801d019e 0x1682b8009000a 0x1600280111535 0x14004c0411535) (w 0x1f2002c0bd0412 0xf94078401d847a 0x1b241528022803f 0x1ec41748ab48047)) (q (w 0x1661f4881b100a 0xf3a039c00516f9 0x1bf417a8719003e 0x2c2c4038bab1566) (w 0x287c18e841d1026 0x26f403987030ca2 0x2aca00fc0cf0dce 0x2c2c40383cf05ea))) (q (q (w 0xf4510881307d2 0xc743738367000a 0x26f400f8a1f019e 0x7e06786e700e6) (w 0x284a01ec5dd176d 0x33c37389f10236 0xb7a039c005003e 0x224a03ec64b061e)) (q (w 0x238c5108c3d00b2 0x2842054c393087e 0x1c6c02c88812236 0x2dec1c980a91442) (w 0x1b9c18e809f125a 0x1b9c50f81f700fa 0xc00f807312b6 0x82406780051536)))) (q (q (q (w 0x16114813c8007 0x2454d80030021 0x7e10089868007 0xe067800320a1) (w 0x163202ccd49039d 0x1ce35085a30706 0xe0678003076d 0xe001801b1535)) (q (w 0x48a054c01b14b9 0x143c01240ad8eae 0x2d64288002815f 0xa05bc3ff0005) (w 0x101c00140bb8812 0x2fe15c8002817b 0xa060c2bd0005 0x65c00140c38336))) (q (q (w 0x31e0c28002818b 0xa064c1930005 0xf7400140cb8806 0x3561ef800281a3) (w 0xa06bc40f0005 0x100400140d987c6 0x386205800281bb 0xa074c3d90005)) (q (w 0x179c00140eb98c6 0x3ce734800281db 0xa02fc05f0005 0x3a74001406d80da) (w 0x3ee5df800281eb 0xa07ec5670005 0xdf4001402b8056 0x22604480028207))))) (q (q (q (q (w 0xa082c9ab0005 0x2964001410798d2 0x18603080028217 0xa086ca050005) (w 0x1884001410f873e 0x45e3d680028223 0xa08dc2550005 0x264c001411d88a2)) (q (w 0x4961d08002823f 0xa048c0910005 0xfc400141278cae 0x4ae3f880028253) (w 0xa017c02f0005 0x39dc0014095812a 0x3360668002826f 0xa09cc1730005))) (q (q (w 0x264001413b83ca 0x4f645280028133 0x1a1a001c0150005 0x431a00ac0c9018a) (w 0x19403f413f816e 0x13e1c1804e80cb 0x1d8c3b2849700b1 0xe4c409888921fe)) (q (w 0x3c438c8a8480b3 0x3ec222407f8d92 0xa5421c40f1816e 0x16638d805881f7) (w 0x1b2456980e90281 0xea0a0c18117e6 0x77437387d11026 0xe040d580668287)))) (q (q (q (w 0x242406b800a80cf 0x284440987d11d06 0x19c37380990076 0x50c0808119130e) (w 0x248454d80cf0132 0x372480b400ba0ae 0x287c5f4807f0176 0x2c05086c1012e)) (q (w 0x248454d8099019e 0x1b24622905700ba 0x2e72c8a9b20ae 0x284a01dc58300d5) (w 0x164c4848063170e 0x238c5ae885300de 0x308401d87d30fa2 0x288450f82a5130e))) (q (q (w 0x1040678b7b0dce 0x16201dca9b0016 0x77410587d10602 0x1764ab8a150856) (w 0x204c02c80fb0ec5 0x1663ea87d11502 0x20c01080d30079 0x288401384670966)) (q (w 0x13dc1bd84388043 0x15d41f980451ca6 0x284c2f18355176e 0x2424430808f04a6) (w 0x845088e8302ee 0x1aac33780cf0eaa 0x44c5108957142a 0x68c0ed8167143e))))))))) (q (q (q (q (q (q (q (w 0x42408a88e300b2 0x44c50f805d0202 0x28544ab8a210c0a 0x33c020803b0dce) (w 0x29ec0058a9b0cde 0x2fa40e34021819e 0xe5c0fc402793ae 0xaa201dc4170b06)) (q (w 0x238c1208eb31ab2 0x261c01383170076 0x287c17c82f3054a 0x2a6c05080090226) (w 0x33c01080970016 0x33c82880cf14f6 0x33c52e801b1cb2 0x863ac80248017))) (q (q (w 0x4ac05a80cb0819 0x72401581be804f 0xc5c7598c4303ee 0xae0fb81c9077e) (w 0xac07b80131069 0x2c0fb8b7d004e 0x4ec05c80da804f 0xae0fb802b0252)) (q (w 0x20d461f813f021d 0x58201ec1f71ab2 0x642ba80f102ce 0x17e41ad903b0bba) (w 0x1c42228313078a 0xf4065813b011e 0x3564006802b0026 0x4640fb802716fa)))) (q (q (q (w 0x36005809f1cb2 0x10ac009c6e70095 0x297400580cf001a 0x4c067400d819e) (w 0x248400680810016 0x3605b84448017 0x11a009c257024d 0x5ba013c04900aa)) (q (w 0x3a44021402b890a 0x14024403d814e 0xb0a002c0a30086 0x434093833b04da) (w 0x4c0978042808b 0x12e005811d014e 0x3e400280890025 0xcc07380950a4a))) (q (q (w 0x2c0fb80470092 0x224053806c800b 0x2b454d4055801e 0x2c08e801280b3) (w 0x261c7b280aa8027 0xdac045810a80bb 0x26c09b810305ae 0x16409e8105025a)) (q (w 0x21dc0c040298052 0x3f1c01c4059804a 0x212014c00b0052 0xaa031c759026a) (w 0x4cc06480c30eaa 0x2a74178803a8057 0x8c02a811311c6 0x15f44d186050026))))) (q (q (q (q (w 0x10450f82a5141e 0x1b9c52e90510016 0x2974509801b019e 0xee06786e716f6) (w 0xc0c13582231179 0x44c3d58a9d1212 0x181401183551442 0xec00d8041143e)) (q (w 0x2dec1528a0f0afa 0x41440058041143e 0x33c3738a1314ba 0x24242f2825e8037) (w 0x6c06180c71422 0x287c1528a0f0afa 0x29744ab8a130082 0x1b9c37086e50016))) (q (q (w 0x2f241b5401b819e 0x1ae400b80030d32 0x4dc07c8125017e 0x9c748805501ca) (w 0x39c01480390026 0x7dc02380490066 0x17200bc00b0036 0x33c002801300aa)) (q (w 0x11c024803301ce 0x2c020801b03ee 0x28c10c4005802e 0x1d5c02980870246) (w 0x1240198041000a 0x2c00d81f7008e 0x49a002c0cf14ba 0x1482b401780ea)))) (q (q (q (w 0x140638250800b 0x1600d800b019e 0x2c025822f01e9 0x36200dc0810026) (w 0x38c8158125083e 0x3b402380f101ca 0x10f464b81248047 0x29c06a80d91d62)) (q (w 0x174011822f007a 0x15408e80410132 0x33c00580810026 0x33c52e80050036) (w 0x16d200dc0cf20a2 0x27406f80790a1a 0x4cc02087550fce 0x4cc0218a5d006a))) (q (q (w 0x1400580cf0002 0x29402440018036 0xec2014c22f0047 0x268c50f81130166) (w 0x1047b286e71426 0x18452e8081005e 0xa4013822b0002 0x14067801b000e)) (q (w 0x39b482b40018016 0x324062825704b6 0x6e00580010186 0x4067802b14b9) (w 0x32014c01b0016 0x9f46ac902f07ea 0x10452e400d8456 0xbc006802b80ba)))))) (q (q (q (q (q (w 0x4061801b0052 0x14040800b019e 0x2e74026805c8003 0x9c02a80b72056) (w 0x474076801300be 0x39c0178081019e 0x2c02380490066 0x3600081f7000a)) (q (w 0x415a00bc0170089 0x204015400d801a 0x3146e1401b805e 0x9dc10e40298192) (w 0x39c061801b0052 0x4005800d019e 0x8c407a4001800a 0x400580130096))) (q (q (w 0x11a006c021000b 0x39400dc0a70462 0x304c05740219d62 0x3a4406c80298d72) (w 0x13c1188073008e 0xe40098021024a 0xae0058001001a 0x1ae413483190de1)) (q (w 0xf406c810b017e 0x8407781250056 0x3401c80010026 0x6c02140218016) (w 0x8409e80d90262 0x4005800d0072 0x3c1528062801b 0x4d40238231014e)))) (q (q (q (w 0x400580051562 0x33c07e8dd0800b 0x297402080648037 0x3a4406c80bf0036) (w 0x40678231008e 0x2c08e800d000a 0x287c27f87068043 0x2dec1d48a1100d2)) (q (w 0x297402080b10dce 0x4044c38001019e 0x1a46ff8a1e8057 0x2dec52e804117d2) (w 0xf94015910b0dce 0x8405380430122 0x33c009811d130e 0x1600680050016))) (q (q (w 0x11c09e813101b1 0x4005823118ae 0x4f412b80d88043 0xd608d80248057) (w 0xb8c35f80770086 0x30408b811f1d1a 0xe600580590056 0x3c09680a70085)) (q (w 0x3400280210072 0x16c52e40058016 0x4c08e902b014e 0x2f407080f3019e) (w 0x14000800b020e 0x3e0608034801b 0x4e4006807b0056 0x40058005044e))))) (q (q (q (q (w 0x276c44b89e8800b 0x2c446f89eb16aa 0x33c0029050801b 0x8e1188022800b) (w 0x2dec50f80691905 0x1e4c1f287190dce 0x261c36483a90f32 0x400480b101ce)) (q (w 0x34c641402b819e 0x2dec50f80690226 0x9c113802b0dce 0x40118007019e) (w 0x2405880e7130e 0x33c828800b000a 0x5a002c0cf0152 0x3ac02381210026))) (q (q (w 0x41a5822d0092 0x4c82840078016 0x160038004802f 0x39e402882a7186d) (w 0x18408e8311173a 0x3b402f80b72056 0x41ec019801301ea 0x2c0008233183a)) (q (w 0x4c07a80570102 0x41ec01982330102 0x415c000800b183a 0x4c07580168027) (w 0x20460e907b0066 0x4e000800b019e 0x278c476820f1229 0x33c00e80410dca)))) (q (q (q (w 0x4c0028001000e 0x36405f801a802f 0xcc0008c571d22 0x140fb80470092) (w 0x13a00dc00b0026 0x36407380370052 0x3940008c571d22 0xcc0108017007e)) (q (w 0x140fb80470092 0x7600980070016 0xc54815800300c9 0x5c00d801d0126) (w 0x8406c803f017e 0x315c748800701ce 0x11c02480330002 0x2c009800503ee))) (q (q (w 0x472001c0cf20a2 0x12401980a7001e 0x7dc0058003008e 0xe82b8013000a) (w 0x95c132842901a1 0x31c062825904c6 0x1600580030192 0x324062825b0282)) (q (w 0x1f2003c00b0006 0x3e00580010462 0x1440128d350c45 0x1c1ed800f0b1a) (w 0x8c400180c3018e 0x1e004800b0002 0xc06480c51415 0x3a435f400f8016))))))) (q (q (q (q (w 0xea425d8c0b0bb2 0x30c062864b0d92 0x4004800b0006 0x36006801e8027) (w 0x288450883031b0d 0x5e48488bd143e 0x30c012800d0dce 0x2400980a9018e)) (q (w 0x2c00180cf000e 0x31400a8868800f 0x1c828400d8192 0x2c7ae8007819e) (w 0xf9c00c40138002 0x40058007045a 0x1b9c00b8b7a802b 0x4c00a800504ee))) (q (q (w 0xc06180c7019e 0x33c828800b000e 0x8cc175802e800b 0x1e00080050016) (w 0x31412d82571cd9 0x2c00180c90186 0x15040188ac48027 0x4cc2d9846f0c46)) (q (w 0x31c06182a50cea 0x400582330006 0x204067801302a6 0xc0618005000e) (w 0x33c82880090016 0x37405f8110800f 0x167c07f815b07ea 0x484562802d011a)))) (q (q (w 0xc06480c7001e 0x4fc00582330102 0x260028001000e 0xfd406e83b90199) (w 0x2342cf80ff02b6 0x340908ac5005a 0x8cc003813f0012 0x3240638001000a)) (w 0x2974008800b0006 0x209019e 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z886 := (m.upC 17 0 [16, 21] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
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
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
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
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1755 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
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
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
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
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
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
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h40 h55 h59 h61 h87 h95 h103 h120 h125 h128
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
  have u119 := (R u55 Z2806 55)
  have u56 := (R u120 Z2859 120)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2577049 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3575,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z782,Z4094,Z782,Z782⟩,Z1528,Z2359⟩,⟨⟨(R Z270 u2 2),Z3841,(R Z270 u2 2),(R Z270 u2 2)⟩,Z952,Z1780,Z2628⟩,⟨⟨Z512,Z3945,Z512,Z512⟩,Z1187,Z2077,(R (R Z2938 u59 59) u61 61)⟩,⟨⟨Z645,(R Z4020 u87 87),Z645,Z645⟩,(R Z1390 u95 95),Z2231,Z3196⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3633,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z804,(R Z4113 u103 103),Z804,Z804⟩,Z1548,Z2379⟩,⟨⟨Z320,Z3878,Z320,Z320⟩,(R u82 Z1007 82),(R u98 Z1839 98),(R u120 Z2690 120)⟩,⟨⟨Z543,(R Z3963 u87 87),Z543,Z543⟩,Z1256,Z2114,Z2977⟩,⟨⟨Z665,Z4037,Z665,Z665⟩,Z1421,Z2265,Z3318⟩⟩,⟨⟨⟨Z146,Z3722,Z146,Z146⟩,⟨Z820,Z4133,Z820,Z820⟩,(R Z1653 u95 95),Z2465⟩,⟨⟨(R Z405 u104 104),Z3908,(R Z405 u104 104),(R Z405 u104 104)⟩,(R Z1071 u87 87),(R u40 (R u34 Z1906 34) 40),(R Z2751 u125 125)⟩,⟨⟨Z564,Z3980,Z564,Z564⟩,(R u18 Z1290 18),(R u98 Z2154 98),Z3015⟩,⟨⟨Z713,Z4055,Z713,Z713⟩,Z1441,Z2303,Z3434⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3773,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R u82 Z901 82),Z4155,(R u82 Z901 82),(R u82 Z901 82)⟩,(R u98 Z1730 98),(R u34 (R u18 Z2557 18) 34)⟩,⟨⟨(R u65 Z443 65),Z3927,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u82 Z1115 82),(R u40 Z1965 40),(R u63 (R u55 Z2821 55) 63)⟩,⟨⟨Z615,Z3998,Z615,Z615⟩,(R u82 Z1332 82),Z2203,(R (R Z3092 u59 59) u64 64)⟩,⟨⟨Z752,Z4072,Z752,Z752⟩,(R (R Z1497 u95 95) u125 125),Z2331,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3591,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z786,Z4100,Z786,Z786⟩,Z1533,Z2364⟩,⟨⟨(R Z296 u66 66),Z3858,(R Z296 u66 66),(R Z296 u66 66)⟩,(R Z965 u87 87),(R Z1795 u103 103),(R Z2641 u119 119)⟩,⟨⟨Z518,(R Z3949 u103 103),Z518,Z518⟩,(R Z1205 u56 56),Z2088,Z2947⟩,⟨⟨Z650,(R Z4024 u87 87),Z650,Z650⟩,Z1394,Z2242,(R (R Z3201 u61 61) u64 64)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3641,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z808,Z4117,Z808,Z808⟩,Z1552,(R u127 Z2414 127)⟩,⟨⟨(R (R Z350 u87 87) u103 103),Z3896,(R (R Z350 u87 87) u103 103),(R (R Z350 u87 87) u103 103)⟩,(R u82 Z1011 82),Z1852,Z2697⟩,⟨⟨Z547,Z3967,Z547,Z547⟩,Z1264,(R u34 Z2122 34),Z2992⟩,⟨⟨Z669,Z4041,Z669,Z669⟩,Z1426,Z2269,Z3327⟩⟩,⟨⟨⟨Z172,Z3737,Z172,Z172⟩,⟨Z825,Z4138,Z825,Z825⟩,(R (R Z1657 u95 95) u128 128),(R Z2484 u128 128)⟩,⟨⟨(R u1 Z414 1),Z3912,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u18 Z1081 18),(R u40 (R u34 Z1918 34) 40),(R u120 Z2781 120)⟩,⟨⟨Z588,Z3984,Z588,Z588⟩,(R u18 Z1299 18),(R u98 Z2161 98),(R u127 Z3049 127)⟩,⟨⟨Z719,Z4059,Z719,Z719⟩,Z1447,Z2309,Z3449⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3795,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u82 Z907 82),Z4160,(R u82 Z907 82),(R u82 Z907 82)⟩,(R u98 Z1736 98),(R u98 (R u82 Z2583 82) 98)⟩,⟨⟨(R u65 Z450 65),Z3931,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1130,(R u55 Z1974 55),(R (R u55 Z2829 55) u56 56)⟩,⟨⟨Z619,Z4005,Z619,Z619⟩,Z1344,Z2217,Z3101⟩,⟨⟨Z763,Z4077,Z763,Z763⟩,Z1504,Z2339,Z3524⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3613,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z790,(R Z4104 u103 103),Z790,Z790⟩,Z1538,Z2369⟩,⟨⟨Z305,Z3863,Z305,Z305⟩,(R u18 Z981 18),(R u40 (R u34 Z1810 34) 40),(R Z2646 u119 119)⟩,⟨⟨Z524,Z3953,Z524,Z524⟩,Z1225,Z2094,(R Z2960 u125 125)⟩,⟨⟨Z654,(R Z4028 u87 87),Z654,Z654⟩,Z1400,Z2254,Z3223⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3661,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z812,Z4124,Z812,Z812⟩,Z1623,(R u127 Z2427 127)⟩,⟨⟨(R u40 Z363 40),(R Z3900 u87 87),(R u40 Z363 40),(R u40 Z363 40)⟩,Z1025,Z1875,(R u55 Z2713 55)⟩,⟨⟨Z555,Z3971,Z555,Z555⟩,Z1273,(R u34 Z2131 34),Z2998⟩,⟨⟨Z678,Z4045,Z678,Z678⟩,Z1430,Z2273,Z3339⟩⟩,⟨⟨⟨Z187,Z3756,Z187,Z187⟩,⟨(R u18 (R u1 Z838 1) 18),Z4144,(R u18 (R u1 Z838 1) 18),(R u18 (R u1 Z838 1) 18)⟩,(R u34 (R u1 Z1668 1) 34),Z2488⟩,⟨⟨(R u1 Z421 1),Z3917,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u18 Z1094 18),(R u98 Z1937 98),Z2788⟩,⟨⟨Z598,Z3988,Z598,Z598⟩,(R u82 Z1316 82),(R (R Z2191 u47 47) u59 59),(R u127 Z3056 127)⟩,⟨⟨Z723,Z4064,Z723,Z723⟩,(R (R Z1470 u31 31) u61 61),Z2317,Z3460⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3813,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u82 Z914 82),Z4167,(R u82 Z914 82),(R u82 Z914 82)⟩,(R u98 Z1742 98),(R u55 Z2595 55)⟩,⟨⟨Z472,Z3937,Z472,Z472⟩,(R u55 Z1136 55),(R u40 Z2020 40),(R (R u120 (R (R Z2909 u104 104) u119 119) 120) u128 128)⟩,⟨⟨Z625,Z4012,Z625,Z625⟩,(R (R Z1367 u31 31) u59 59),Z2221,Z3113⟩,⟨⟨(R Z774 u95 95),Z4081,(R Z774 u95 95),(R Z774 u95 95)⟩,Z1512,Z2344,Z3542⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3618,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,⟨Z794,(R Z4108 u103 103),Z794,Z794⟩,Z1542,Z2375⟩,⟨⟨Z314,Z3873,Z314,Z314⟩,(R u82 Z997 82),(R u34 Z1815 34),(R u120 Z2679 120)⟩,⟨⟨Z531,Z3958,Z531,Z531⟩,(R Z1229 u87 87),Z2103,Z2965⟩,⟨⟨Z659,(R Z4033 u87 87),Z659,Z659⟩,Z1407,Z2258,(R (R Z3227 u125 125) u128 128)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3706,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z816,Z4128,Z816,Z816⟩,(R (R Z1631 u31 31) u64 64),(R u40 Z2450 40)⟩,⟨⟨Z400,Z3904,Z400,Z400⟩,Z1058,Z1898,Z2736⟩,⟨⟨Z560,Z3975,Z560,Z560⟩,Z1282,(R u98 Z2145 98),Z3007⟩,⟨⟨Z698,Z4050,Z698,Z698⟩,Z1437,(R (R Z2297 u47 47) u61 61),Z3412⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3762,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨(R u82 (R u65 Z864 65) 82),Z4150,(R u82 (R u65 Z864 65) 82),(R u82 (R u65 Z864 65) 82)⟩,(R u98 (R u65 Z1694 65) 98),Z2537⟩,⟨⟨(R u65 Z434 65),(R Z3922 u87 87),(R u65 Z434 65),(R u65 Z434 65)⟩,(R u82 Z1108 82),(R u98 Z1950 98),Z2799⟩,⟨⟨Z610,(R Z3994 u103 103),Z610,Z610⟩,(R u82 Z1325 82),Z2197,(R u127 Z3063 127)⟩,⟨⟨(R (R Z747 u31 31) u47 47),Z4068,(R (R Z747 u31 31) u47 47),(R (R Z747 u31 31) u47 47)⟩,Z1481,(R Z2327 u125 125),Z3467⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3833,(R u65 Z237 65),(R u65 Z237 65)⟩,Z934,Z1755,(R u55 Z2606 55)⟩,⟨⟨Z488,Z3941,Z488,Z488⟩,(R u55 Z1148 55),Z2065,Z2922⟩,⟨⟨Z632,Z4016,Z632,Z632⟩,Z1381,Z2226,(R Z3122 u128 128)⟩,⟨⟨Z778,Z4086,Z778,Z778⟩,Z1516,Z2354,Z3559⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3578,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z783,Z4097,Z783,Z783⟩,Z1529,Z2361⟩,⟨⟨Z282,Z3848,Z282,Z282⟩,Z953,Z1782,Z2629⟩,⟨⟨Z513,Z3946,Z513,Z513⟩,Z1190,Z2080,Z2940⟩,⟨⟨Z646,(R Z4021 u87 87),Z646,Z646⟩,Z1391,Z2233,(R (R Z3198 u61 61) u64 64)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3635,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z805,Z4114,Z805,Z805⟩,Z1549,Z2380⟩,⟨⟨Z328,Z3879,Z328,Z328⟩,(R u82 Z1008 82),(R u98 Z1840 98),(R u120 Z2691 120)⟩,⟨⟨Z544,Z3964,Z544,Z544⟩,Z1259,Z2115,Z2978⟩,⟨⟨Z666,(R Z4038 u103 103),Z666,Z666⟩,Z1423,Z2266,Z3321⟩⟩,⟨⟨⟨Z158,Z3724,Z158,Z158⟩,⟨Z821,Z4134,Z821,Z821⟩,(R (R Z1654 u95 95) u128 128),Z2468⟩,⟨⟨Z406,Z3909,Z406,Z406⟩,(R Z1072 u87 87),(R u34 Z1911 34),(R (R Z2752 u119 119) u125 125)⟩,⟨⟨Z565,(R Z3981 u87 87),Z565,Z565⟩,(R u18 Z1293 18),(R u98 Z2157 98),Z3016⟩,⟨⟨Z715,Z4056,Z715,Z715⟩,Z1442,Z2304,Z3437⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3774,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u82 Z902 82),Z4156,(R u82 Z902 82),(R u82 Z902 82)⟩,(R u98 Z1731 98),(R u34 (R u18 Z2560 18) 34)⟩,⟨⟨(R u65 Z446 65),(R Z3928 u103 103),(R u65 Z446 65),(R u65 Z446 65)⟩,(R u82 Z1120 82),(R u55 (R u40 Z1968 40) 55),(R u63 (R u55 Z2823 55) 63)⟩,⟨⟨Z616,Z3999,Z616,Z616⟩,(R u82 Z1334 82),Z2207,(R (R Z3093 u59 59) u64 64)⟩,⟨⟨Z754,Z4073,Z754,Z754⟩,(R (R Z1499 u95 95) u125 125),Z2332,Z3496⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3593,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z787,Z4101,Z787,Z787⟩,Z1534,Z2365⟩,⟨⟨(R Z298 u66 66),Z3859,(R Z298 u66 66),(R Z298 u66 66)⟩,(R Z966 u87 87),Z1799,(R Z2642 u119 119)⟩,⟨⟨Z519,Z3950,Z519,Z519⟩,Z1222,Z2089,Z2948⟩,⟨⟨Z651,(R Z4025 u87 87),Z651,Z651⟩,Z1395,Z2250,Z3220⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3642,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z809,Z4118,Z809,Z809⟩,Z1606,(R u127 Z2418 127)⟩,⟨⟨(R (R Z351 u87 87) u103 103),Z3897,(R (R Z351 u87 87) u103 103),(R (R Z351 u87 87) u103 103)⟩,(R u82 Z1012 82),Z1854,Z2700⟩,⟨⟨Z548,Z3968,Z548,Z548⟩,Z1265,(R u34 Z2125 34),Z2994⟩,⟨⟨Z670,Z4042,Z670,Z670⟩,Z1427,Z2270,Z3328⟩⟩,⟨⟨⟨Z176,Z3739,Z176,Z176⟩,⟨Z827,Z4139,Z827,Z827⟩,Z1659,(R (R Z2485 u104 104) u128 128)⟩,⟨⟨(R u1 Z415 1),Z3913,(R u1 Z415 1),(R u1 Z415 1)⟩,(R u18 Z1083 18),(R u34 Z1922 34),(R u120 Z2782 120)⟩,⟨⟨Z590,Z3985,Z590,Z590⟩,(R u18 Z1303 18),(R u98 Z2163 98),(R u127 Z3050 127)⟩,⟨⟨Z720,Z4060,Z720,Z720⟩,Z1453,Z2311,Z3452⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3799,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u82 Z909 82),Z4161,(R u82 Z909 82),(R u82 Z909 82)⟩,(R u98 Z1737 98),(R u98 (R u82 Z2586 82) 98)⟩,⟨⟨(R u65 Z452 65),Z3933,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1132,(R u55 Z1977 55),(R u120 Z2898 120)⟩,⟨⟨Z620,Z4006,Z620,Z620⟩,(R (R Z1363 u31 31) u59 59),Z2218,Z3106⟩,⟨⟨Z765,Z4078,Z765,Z765⟩,Z1508,Z2341,Z3525⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3614,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z791,(R Z4105 u103 103),Z791,Z791⟩,Z1539,Z2370⟩,⟨⟨Z308,Z3864,Z308,Z308⟩,(R u18 Z982 18),(R u40 (R u34 Z1811 34) 40),Z2647⟩,⟨⟨Z525,Z3954,Z525,Z525⟩,(R u120 Z1226 120),Z2096,(R Z2961 u125 125)⟩,⟨⟨Z656,(R Z4029 u87 87),Z656,Z656⟩,Z1401,Z2255,(R (R Z3224 u125 125) u128 128)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3670,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z813,Z4125,Z813,Z813⟩,(R (R Z1628 u31 31) u64 64),(R Z2430 u103 103)⟩,⟨⟨(R u40 Z372 40),Z3901,(R u40 Z372 40),(R u40 Z372 40)⟩,Z1038,Z1886,(R Z2725 u61 61)⟩,⟨⟨Z556,Z3972,Z556,Z556⟩,Z1274,(R u34 Z2132 34),Z3001⟩,⟨⟨Z681,Z4047,Z681,Z681⟩,Z1432,Z2274,Z3341⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3758,(R Z188 u66 66),(R Z188 u66 66)⟩,⟨(R u18 (R u1 Z840 1) 18),Z4147,(R u18 (R u1 Z840 1) 18),(R u18 (R u1 Z840 1) 18)⟩,(R u34 (R u1 Z1669 1) 34),Z2499⟩,⟨⟨(R u1 Z423 1),Z3918,(R u1 Z423 1),(R u1 Z423 1)⟩,(R u18 Z1095 18),(R u98 Z1938 98),(R u120 Z2793 120)⟩,⟨⟨Z603,Z3991,Z603,Z603⟩,(R u82 Z1319 82),(R (R Z2193 u47 47) u59 59),(R u127 Z3057 127)⟩,⟨⟨Z724,Z4065,Z724,Z724⟩,(R (R Z1471 u31 31) u61 61),(R Z2323 u125 125),Z3462⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3816,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u82 (R Z916 u66 66) 82),(R u98 (R Z1745 u66 66) 98),(R u55 Z2600 55)⟩,⟨⟨(R Z483 u2 2),Z3938,(R Z483 u2 2),(R Z483 u2 2)⟩,(R u55 Z1139 55),(R u40 Z2026 40),(R (R u120 (R (R Z2910 u104 104) u119 119) 120) u128 128)⟩,⟨⟨Z628,Z4013,Z628,Z628⟩,Z1369,Z2222,(R Z3118 u128 128)⟩,⟨⟨(R Z775 u95 95),Z4082,(R Z775 u95 95),(R Z775 u95 95)⟩,Z1513,Z2345,Z3543⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3619,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z795,(R Z4109 u103 103),Z795,Z795⟩,Z1545,Z2376⟩,⟨⟨Z315,Z3874,Z315,Z315⟩,(R u82 Z998 82),(R u98 Z1827 98),(R u120 Z2680 120)⟩,⟨⟨Z539,Z3959,Z539,Z539⟩,Z1235,Z2106,Z2966⟩,⟨⟨Z660,Z4034,Z660,Z660⟩,Z1412,Z2259,(R u127 Z3258 127)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3716,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z817,Z4130,Z817,Z817⟩,Z1643,(R u40 Z2453 40)⟩,⟨⟨(R Z401 u104 104),Z3905,(R Z401 u104 104),(R Z401 u104 104)⟩,Z1059,(R Z1900 u103 103),(R (R Z2747 u119 119) u125 125)⟩,⟨⟨Z561,Z3976,Z561,Z561⟩,Z1285,(R u98 Z2148 98),Z3010⟩,⟨⟨Z700,Z4052,Z700,Z700⟩,Z1438,(R (R Z2299 u47 47) u61 61),Z3417⟩⟩,⟨⟨⟨Z194,Z3763,Z194,Z194⟩,⟨(R u82 (R u65 Z866 65) 82),Z4151,(R u82 (R u65 Z866 65) 82),(R u82 (R u65 Z866 65) 82)⟩,(R u98 (R u65 Z1695 65) 98),Z2538⟩,⟨⟨(R u65 Z437 65),Z3923,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u82 Z1109 82),(R Z1955 u104 104),Z2804⟩,⟨⟨Z612,Z3995,Z612,Z612⟩,(R u82 Z1328 82),Z2198,Z3068⟩,⟨⟨(R (R Z748 u31 31) u47 47),Z4069,(R (R Z748 u31 31) u47 47),(R (R Z748 u31 31) u47 47)⟩,Z1490,(R Z2328 u125 125),Z3488⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3835,(R u65 Z238 65),(R u65 Z238 65)⟩,Z935,Z1763,(R u55 Z2613 55)⟩,⟨⟨Z497,Z3942,Z497,Z497⟩,(R Z1150 u31 31),Z2067,(R (R Z2933 u59 59) u61 61)⟩,⟨⟨Z633,(R Z4017 u87 87),Z633,Z633⟩,Z1383,Z2228,(R Z3123 u128 128)⟩,⟨⟨Z779,Z4089,Z779,Z779⟩,Z1519,Z2356,Z3560⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3579,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,⟨Z784,Z4098,Z784,Z784⟩,Z1530,Z2362⟩,⟨⟨Z287,Z3849,Z287,Z287⟩,Z963,Z1792,Z2630⟩,⟨⟨Z516,Z3947,Z516,Z516⟩,Z1196,Z2083,Z2942⟩,⟨⟨Z647,(R (R Z4022 u87 87) u103 103),Z647,Z647⟩,(R Z1392 u95 95),Z2235,(R (R Z3199 u61 61) u64 64)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3637,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z806,Z4115,Z806,Z806⟩,Z1550,Z2381⟩,⟨⟨Z331,Z3881,Z331,Z331⟩,(R u82 Z1009 82),(R u98 Z1841 98),(R u120 Z2692 120)⟩,⟨⟨Z545,Z3965,Z545,Z545⟩,Z1260,Z2117,Z2989⟩,⟨⟨Z667,Z4039,Z667,Z667⟩,Z1424,Z2267,Z3323⟩⟩,⟨⟨⟨Z159,Z3733,Z159,Z159⟩,⟨Z822,Z4135,Z822,Z822⟩,(R (R Z1655 u95 95) u128 128),Z2474⟩,⟨⟨(R u1 Z408 1),Z3910,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1076,(R u40 (R u34 Z1916 34) 40),Z2753⟩,⟨⟨Z584,(R Z3982 u87 87),Z584,Z584⟩,(R u18 Z1296 18),(R u98 Z2158 98),Z3017⟩,⟨⟨Z716,Z4057,Z716,Z716⟩,Z1444,Z2306,Z3439⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3793,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u82 Z903 82),Z4157,(R u82 Z903 82),(R u82 Z903 82)⟩,(R u98 Z1732 98),(R u34 (R u18 Z2561 18) 34)⟩,⟨⟨(R u65 Z447 65),Z3929,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u82 Z1121 82),(R u55 Z1970 55),(R u63 (R u55 Z2824 55) 63)⟩,⟨⟨Z617,Z4000,Z617,Z617⟩,Z1337,Z2209,(R (R Z3094 u59 59) u64 64)⟩,⟨⟨Z757,Z4074,Z757,Z757⟩,Z1500,Z2333,Z3505⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3595,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z788,Z4102,Z788,Z788⟩,Z1535,Z2367⟩,⟨⟨Z300,Z3860,Z300,Z300⟩,Z970,(R u40 (R u34 Z1800 34) 40),(R Z2643 u119 119)⟩,⟨⟨Z521,Z3951,Z521,Z521⟩,(R u120 Z1223 120),Z2091,Z2953⟩,⟨⟨Z652,(R Z4026 u87 87),Z652,Z652⟩,Z1398,Z2252,Z3221⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3644,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z810,Z4122,Z810,Z810⟩,Z1617,(R u127 Z2420 127)⟩,⟨⟨(R (R Z352 u87 87) u103 103),Z3898,(R (R Z352 u87 87) u103 103),(R (R Z352 u87 87) u103 103)⟩,Z1021,Z1866,(R u55 Z2701 55)⟩,⟨⟨Z550,(R Z3969 u103 103),Z550,Z550⟩,Z1267,(R u34 Z2126 34),Z2995⟩,⟨⟨Z671,Z4043,Z671,Z671⟩,Z1428,Z2271,Z3333⟩⟩,⟨⟨⟨Z184,Z3741,Z184,Z184⟩,⟨(R u18 (R u1 Z833 1) 18),Z4140,(R u18 (R u1 Z833 1) 18),(R u18 (R u1 Z833 1) 18)⟩,(R u34 (R u1 Z1663 1) 34),(R (R Z2486 u104 104) u128 128)⟩,⟨⟨(R u1 Z417 1),Z3915,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u18 Z1087 18),(R u34 Z1924 34),(R u120 Z2783 120)⟩,⟨⟨Z596,Z3986,Z596,Z596⟩,(R u18 Z1305 18),Z2170,(R u127 Z3051 127)⟩,⟨⟨Z721,Z4062,Z721,Z721⟩,Z1464,Z2313,Z3456⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3800,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u82 Z910 82),Z4165,(R u82 Z910 82),(R u82 Z910 82)⟩,(R u98 Z1739 98),(R u98 (R u82 Z2587 82) 98)⟩,⟨⟨Z459,Z3934,Z459,Z459⟩,(R u55 Z1133 55),(R u40 Z2013 40),(R (R u120 (R (R Z2906 u104 104) u119 119) 120) u128 128)⟩,⟨⟨Z621,Z4008,Z621,Z621⟩,(R (R Z1364 u31 31) u59 59),Z2219,Z3111⟩,⟨⟨(R Z771 u95 95),(R Z4079 u103 103),(R Z771 u95 95),(R Z771 u95 95)⟩,Z1509,Z2342,Z3536⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3615,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z792,(R Z4106 u103 103),Z792,Z792⟩,Z1540,Z2371⟩,⟨⟨Z309,Z3866,Z309,Z309⟩,(R u18 Z983 18),(R u40 (R u34 Z1812 34) 40),(R Z2670 u56 56)⟩,⟨⟨Z529,Z3955,Z529,Z529⟩,(R u120 Z1227 120),Z2097,(R Z2963 u125 125)⟩,⟨⟨Z657,(R Z4031 u87 87),Z657,Z657⟩,Z1403,Z2256,(R (R Z3225 u125 125) u128 128)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3697,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z814,Z4126,Z814,Z814⟩,(R (R Z1629 u31 31) u64 64),Z2435⟩,⟨⟨Z382,Z3902,Z382,Z382⟩,Z1046,Z1887,Z2732⟩,⟨⟨Z557,Z3973,Z557,Z557⟩,Z1277,(R u34 Z2135 34),Z3003⟩,⟨⟨Z694,Z4048,Z694,Z694⟩,Z1433,Z2275,Z3355⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3759,(R Z190 u66 66),(R Z190 u66 66)⟩,⟨(R u82 (R u65 Z859 65) 82),Z4148,(R u82 (R u65 Z859 65) 82),(R u82 (R u65 Z859 65) 82)⟩,(R u98 (R u65 Z1689 65) 98),Z2511⟩,⟨⟨(R u1 Z424 1),Z3919,(R u1 Z424 1),(R u1 Z424 1)⟩,(R u82 Z1103 82),(R u98 Z1948 98),(R u120 Z2794 120)⟩,⟨⟨Z604,Z3992,Z604,Z604⟩,(R u82 Z1322 82),(R (R Z2195 u47 47) u59 59),(R u127 Z3061 127)⟩,⟨⟨Z735,Z4066,Z735,Z735⟩,(R (R Z1473 u31 31) u61 61),(R Z2325 u125 125),Z3463⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3823,(R u65 Z232 65),(R u65 Z232 65)⟩,Z917,Z1746,(R u55 Z2601 55)⟩,⟨⟨(R Z484 u2 2),Z3939,(R Z484 u2 2),(R Z484 u2 2)⟩,(R u55 Z1142 55),(R u40 Z2029 40),(R (R u120 (R Z2911 u104 104) 120) u128 128)⟩,⟨⟨Z630,Z4014,Z630,Z630⟩,Z1370,Z2223,(R Z3119 u128 128)⟩,⟨⟨(R Z776 u95 95),Z4083,(R Z776 u95 95),(R Z776 u95 95)⟩,Z1514,Z2349,Z3546⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3620,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z796,(R Z4111 u103 103),Z796,Z796⟩,Z1546,Z2377⟩,⟨⟨Z317,Z3875,Z317,Z317⟩,(R u82 Z999 82),(R u98 Z1828 98),Z2681⟩,⟨⟨Z541,Z3960,Z541,Z541⟩,Z1248,Z2109,Z2968⟩,⟨⟨Z663,Z4035,Z663,Z663⟩,Z1413,Z2261,(R (R u127 (R (R (R Z3263 u95 95) u119 119) u125 125) 127) u128 128)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3718,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z818,Z4131,Z818,Z818⟩,Z1646,(R (R Z2458 u47 47) u64 64)⟩,⟨⟨(R Z402 u104 104),(R Z3906 u103 103),(R Z402 u104 104),(R Z402 u104 104)⟩,Z1069,(R Z1901 u103 103),(R (R Z2748 u119 119) u125 125)⟩,⟨⟨Z562,Z3978,Z562,Z562⟩,Z1286,(R u98 Z2151 98),Z3012⟩,⟨⟨Z701,(R Z4053 u103 103),Z701,Z701⟩,Z1439,(R (R Z2300 u47 47) u61 61),Z3420⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3764,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u18 Z886 18),Z4152,(R u18 Z886 18),(R u18 Z886 18)⟩,(R u34 Z1719 34),Z2539⟩,⟨⟨(R u65 Z440 65),Z3924,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u82 Z1113 82),(R u55 (R u40 Z1961 40) 55),(R u63 (R u55 Z2817 55) 63)⟩,⟨⟨Z613,Z3996,Z613,Z613⟩,(R u82 Z1329 82),Z2200,Z3071⟩,⟨⟨(R (R Z749 u31 31) u47 47),Z4070,(R (R Z749 u31 31) u47 47),(R (R Z749 u31 31) u47 47)⟩,(R (R Z1495 u95 95) u125 125),Z2329,Z3489⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3837,(R u65 Z239 65),(R u65 Z239 65)⟩,Z940,Z1764,Z2622⟩,⟨⟨Z498,(R Z3943 u87 87),Z498,Z498⟩,Z1182,Z2070,(R (R Z2934 u59 59) u61 61)⟩,⟨⟨Z634,(R Z4018 u87 87),Z634,Z634⟩,(R Z1388 u95 95),Z2229,Z3177⟩,⟨⟨Z780,Z4090,Z780,Z780⟩,Z1520,Z2357,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3589,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z785,Z4099,Z785,Z785⟩,Z1532,Z2363⟩,⟨⟨Z288,Z3854,Z288,Z288⟩,(R Z964 u87 87),(R Z1794 u103 103),Z2635⟩,⟨⟨Z517,Z3948,Z517,Z517⟩,Z1199,Z2086,Z2946⟩,⟨⟨Z648,(R Z4023 u87 87),Z648,Z648⟩,(R Z1393 u95 95),Z2240,(R (R Z3200 u61 61) u64 64)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3639,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z807,Z4116,Z807,Z807⟩,Z1551,(R u127 Z2411 127)⟩,⟨⟨(R (R Z349 u87 87) u103 103),Z3895,(R (R Z349 u87 87) u103 103),(R (R Z349 u87 87) u103 103)⟩,(R u82 Z1010 82),(R Z1850 u104 104),Z2693⟩,⟨⟨Z546,Z3966,Z546,Z546⟩,Z1262,(R u34 Z2119 34),Z2990⟩,⟨⟨Z668,Z4040,Z668,Z668⟩,Z1425,Z2268,Z3325⟩⟩,⟨⟨⟨(R Z164 u2 2),Z3735,(R Z164 u2 2),(R Z164 u2 2)⟩,⟨Z823,Z4136,Z823,Z823⟩,(R (R Z1656 u95 95) u128 128),(R (R Z2482 u104 104) u128 128)⟩,⟨⟨(R u1 Z411 1),Z3911,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u18 Z1077 18),(R u40 (R u34 Z1917 34) 40),(R Z2776 u56 56)⟩,⟨⟨Z587,Z3983,Z587,Z587⟩,(R u18 Z1297 18),(R u98 Z2160 98),(R u127 Z3045 127)⟩,⟨⟨Z718,Z4058,Z718,Z718⟩,Z1446,Z2307,Z3445⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3794,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u82 Z906 82),Z4159,(R u82 Z906 82),(R u82 Z906 82)⟩,(R u98 Z1735 98),(R u98 (R u82 Z2577 82) 98)⟩,⟨⟨(R u65 Z449 65),Z3930,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1126,Z1971,(R u63 (R u55 Z2826 55) 63)⟩,⟨⟨Z618,Z4003,Z618,Z618⟩,Z1341,Z2214,(R (R Z3096 u59 59) u64 64)⟩,⟨⟨Z759,Z4076,Z759,Z759⟩,Z1503,Z2335,Z3521⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3596,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z789,(R Z4103 u103 103),Z789,Z789⟩,Z1536,Z2368⟩,⟨⟨Z302,Z3861,Z302,Z302⟩,(R u18 Z972 18),(R u34 Z1802 34),(R Z2645 u119 119)⟩,⟨⟨Z522,Z3952,Z522,Z522⟩,(R u120 Z1224 120),Z2093,(R Z2959 u125 125)⟩,⟨⟨Z653,(R Z4027 u87 87),Z653,Z653⟩,Z1399,Z2253,Z3222⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3651,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z811,Z4123,Z811,Z811⟩,Z1620,(R u127 Z2424 127)⟩,⟨⟨Z353,Z3899,Z353,Z353⟩,Z1023,Z1867,(R u55 Z2703 55)⟩,⟨⟨Z551,Z3970,Z551,Z551⟩,Z1268,(R u34 Z2128 34),Z2997⟩,⟨⟨Z674,Z4044,Z674,Z674⟩,Z1429,Z2272,Z3337⟩⟩,⟨⟨⟨Z185,Z3745,Z185,Z185⟩,⟨(R u18 (R u1 Z836 1) 18),Z4142,(R u18 (R u1 Z836 1) 18),(R u18 (R u1 Z836 1) 18)⟩,(R u34 (R u1 Z1666 1) 34),(R (R Z2487 u104 104) u128 128)⟩,⟨⟨(R u1 Z420 1),Z3916,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u18 Z1089 18),(R u98 Z1936 98),Z2787⟩,⟨⟨Z597,Z3987,Z597,Z597⟩,(R u18 Z1308 18),Z2174,(R u127 Z3055 127)⟩,⟨⟨Z722,Z4063,Z722,Z722⟩,(R (R Z1469 u31 31) u61 61),Z2315,Z3458⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3801,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u82 Z912 82),Z4166,(R u82 Z912 82),(R u82 Z912 82)⟩,(R u98 Z1740 98),Z2594⟩,⟨⟨Z460,Z3935,Z460,Z460⟩,Z1135,(R u40 Z2016 40),(R (R u120 (R Z2907 u119 119) 120) u128 128)⟩,⟨⟨Z622,Z4011,Z622,Z622⟩,(R (R Z1366 u31 31) u59 59),Z2220,Z3112⟩,⟨⟨(R Z773 u95 95),(R Z4080 u103 103),(R Z773 u95 95),(R Z773 u95 95)⟩,Z1510,Z2343,Z3538⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3616,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z793,(R Z4107 u103 103),Z793,Z793⟩,Z1541,Z2374⟩,⟨⟨Z310,Z3868,Z310,Z310⟩,(R u18 Z985 18),(R u34 Z1813 34),(R u120 Z2678 120)⟩,⟨⟨Z530,Z3956,Z530,Z530⟩,(R u120 Z1228 120),Z2102,(R Z2964 u125 125)⟩,⟨⟨Z658,(R Z4032 u87 87),Z658,Z658⟩,Z1404,Z2257,(R (R Z3226 u125 125) u128 128)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3703,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z815,Z4127,Z815,Z815⟩,(R (R Z1630 u31 31) u64 64),(R u40 Z2446 40)⟩,⟨⟨Z396,Z3903,Z396,Z396⟩,Z1057,Z1888,Z2733⟩,⟨⟨Z558,Z3974,Z558,Z558⟩,Z1280,(R u34 Z2137 34),Z3004⟩,⟨⟨Z695,Z4049,Z695,Z695⟩,Z1436,Z2276,Z3375⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3760,(R Z191 u66 66),(R Z191 u66 66)⟩,⟨(R u82 (R u65 Z862 65) 82),Z4149,(R u82 (R u65 Z862 65) 82),(R u82 (R u65 Z862 65) 82)⟩,(R u98 (R u65 Z1692 65) 98),Z2525⟩,⟨⟨(R u1 Z426 1),Z3921,(R u1 Z426 1),(R u1 Z426 1)⟩,(R u82 Z1107 82),(R u98 Z1949 98),(R u120 Z2795 120)⟩,⟨⟨Z609,(R Z3993 u103 103),Z609,Z609⟩,(R u82 Z1323 82),(R (R Z2196 u47 47) u59 59),(R u127 Z3062 127)⟩,⟨⟨(R Z746 u47 47),(R Z4067 u103 103),(R Z746 u47 47),(R Z746 u47 47)⟩,Z1478,(R Z2326 u125 125),Z3465⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3824,(R u65 Z233 65),(R u65 Z233 65)⟩,Z922,Z1751,Z2604⟩,⟨⟨Z486,Z3940,Z486,Z486⟩,(R u55 Z1145 55),Z2064,Z2912⟩,⟨⟨Z631,Z4015,Z631,Z631⟩,Z1375,Z2224,(R Z3120 u128 128)⟩,⟨⟨Z777,Z4084,Z777,Z777⟩,Z1515,Z2351,Z3553⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z3632,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z797,(R Z4112 u103 103),Z797,Z797⟩,Z1547,Z2378⟩,⟨⟨Z318,Z3876,Z318,Z318⟩,(R u82 Z1000 82),(R u98 Z1829 98),Z2682⟩,⟨⟨Z542,Z3962,Z542,Z542⟩,Z1251,Z2112,Z2969⟩,⟨⟨Z664,Z4036,Z664,Z664⟩,Z1414,Z2262,Z3317⟩⟩,⟨⟨⟨Z139,Z3719,Z139,Z139⟩,⟨Z819,Z4132,Z819,Z819⟩,Z1649,Z2462⟩,⟨⟨(R Z404 u104 104),Z3907,(R Z404 u104 104),(R Z404 u104 104)⟩,(R Z1070 u87 87),Z1905,(R (R Z2750 u119 119) u125 125)⟩,⟨⟨Z563,Z3979,Z563,Z563⟩,Z1288,(R u98 Z2152 98),Z3013⟩,⟨⟨Z704,Z4054,Z704,Z704⟩,Z1440,(R (R Z2302 u47 47) u61 61),Z3432⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3765,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u18 (R Z900 u2 2) 18),Z4153,(R u18 (R Z900 u2 2) 18),(R u18 (R Z900 u2 2) 18)⟩,(R u34 (R Z1729 u2 2) 34),(R u34 (R u18 Z2551 18) 34)⟩,⟨⟨(R u65 Z441 65),Z3925,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u82 Z1114 82),(R u55 (R u40 Z1964 40) 55),(R u63 (R u55 Z2820 55) 63)⟩,⟨⟨Z614,Z3997,Z614,Z614⟩,(R u82 Z1331 82),Z2201,Z3087⟩,⟨⟨(R (R Z750 u31 31) u47 47),Z4071,(R (R Z750 u31 31) u47 47),(R (R Z750 u31 31) u47 47)⟩,(R (R Z1496 u95 95) u125 125),Z2330,Z3491⟩⟩,⟨⟨⟨Z244,Z3840,Z244,Z244⟩,Z951,Z1769,Z2624⟩,⟨⟨(R Z510 u66 66),Z3944,(R Z510 u66 66),(R Z510 u66 66)⟩,Z1184,Z2076,(R (R Z2935 u59 59) u61 61)⟩,⟨⟨Z643,(R Z4019 u87 87),Z643,Z643⟩,(R Z1389 u95 95),Z2230,Z3195⟩,⟨⟨Z781,Z4092,Z781,Z781⟩,Z1527,Z2358,Z3574⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
