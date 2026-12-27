import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s2398282 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 13825761358) (lf 90119) (lf 90119)) (lf 58827831877675) (lf 63227757748243) (lf 2039929)) (node (node (lf 9961593089371192508422) (lf 119860592590926) (lf 9961593089371192508422) (lf 9961593089371192508422)) (lf 1089970077883973778) (lf 66526963769429) (lf 3227941)) (node (lf 48932092846103) (lf 4094107697) (lf 1859683) (lf 3408215)) (node (lf 10625756950164750401552) (lf 99740291179273090748661770) (lf 129758144512202) (lf 3416479))) (node (node (node (lf 4764917767) (lf 16643981347) (lf 4764917767) (lf 4764917767)) (lf 4094042157) (lf 981902380739747986) (lf 16443482301)) (node (node (lf 1204243) (lf 123159932829786) (lf 1204243) (lf 1204243)) (lf 16443187381) (lf 12765570287405265141786) (lf 3162419)) (node (lf 50029725442059) (lf 11953940565911115726914) (lf 57731273252903) (lf 3514795)) (node (lf 1368227) (lf 6241755211) (lf 15906726093) (lf 119856431841296))) (node (node (node (lf 110512261243017) (lf 548918) (lf 110512261243017) (lf 110512261243017)) (lf 1360113478899417102) (lf 1098999269653364884) (lf 3162371)) (node (node (lf 14161240211) (lf 16241279077) (lf 14161240211) (lf 14161240211)) (lf 3825655833) (lf 12839352759550854397980) (lf 3375425)) (node (lf 103914654638235) (lf 118211393167559) (lf 66527500754985) (lf 3441003)) (node (lf 56628540153895) (lf 1504253957890424846) (lf 1990771) (lf 117657945423896))) (node (node (node (lf 7453250302387237781643) (lf 827450) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 132503030800529) (lf 118211661586583) (lf 3211535)) (node (lf 30238247673863) (lf 33539064487963) (lf 14832738461) (lf 3342663)) (node (lf 10403111055) (lf 12101532535098123534344) (lf 136904835670185) (lf 3391859)) (node (lf 7046897705) (lf 16175079629) (lf 2007157) (lf 117658213859356)))) (node (node (node (node (lf 1335431) (lf 14631067738) (lf 1335431) (lf 1335431)) (lf 58827831861259) (lf 102158438020455122562727954) (lf 66527500640313)) (node (node (lf 113809185431687) (lf 128656685744206) (lf 113809185431687) (lf 113809185431687)) (lf 4094074931) (lf 66526963769369) (lf 3162407)) (node (lf 84628054252200188107210772) (lf 1441184869865881632) (lf 106994141370980030466244642) (lf 3539287)) (node (lf 10805780625) (lf 129207314784459) (lf 1062978719843958954) (lf 3441023))) (node (node (node (lf 11208351879) (lf 548910) (lf 11208351879) (lf 11208351879)) (lf 12684992683) (lf 1744981) (lf 16376365244)) (node (node (lf 5570224147) (lf 131956025983066) (lf 5570224147) (lf 5570224147)) (lf 31339772796967) (lf 120960977617050) (lf 3424567)) (node (lf 10404368996933625331722) (lf 14228750536) (lf 1612345298024710182) (lf 3342691)) (node (lf 434217) (lf 14832738507) (lf 16175177901) (lf 128652524994576))) (node (node (node (lf 1812062219) (lf 15033172022) (lf 1812062219) (lf 1812062219)) (lf 3288719405) (lf 48934106587159) (lf 3285391)) (node (node (lf 29139004497941) (lf 133056342933606) (lf 29139004497941) (lf 29139004497941)) (lf 3825639449) (lf 123709890977949) (lf 3506497)) (node (lf 121508719730843) (lf 127008023109831) (lf 62129453998121) (lf 3178861)) (node (lf 56628540137479) (lf 13893165199) (lf 1666395641519816786) (lf 126454038577176))) (node (node (node (lf 86321394720907) (lf 16241279034) (lf 86321394720907) (lf 86321394720907)) (lf 32439284441139) (lf 118211594469526) (lf 3522833)) (node (lf 47832446984199) (lf 1414163272303001626) (lf 6510338127) (lf 3342667)) (node (lf 87971266216078) (lf 1908937) (lf 1117024664621220008) (lf 3539315)) (node (lf 12416524455) (lf 15101141137) (lf 13724904574675183108148) (lf 126454307012636)))) (node (node (node (node (lf 89070240874630) (lf 15435874339) (lf 89070240874630) (lf 89070240874630)) (lf 94569476931722) (lf 133605361361107) (lf 13872528070709319761976)) (node (node (lf 927820697673220230) (lf 119861129461846) (lf 927820697673220230) (lf 927820697673220230)) (lf 7852204085) (lf 51133398278171) (lf 3195179)) (node (lf 6789122479188201341064) (lf 1441222253261226016) (lf 133056612294818) (lf 3490139)) (node (lf 123705863938201) (lf 120410416439435) (lf 62129722712109) (lf 83572547584016))) (node (node (node (lf 13356032135) (lf 15033172014) (lf 13356032135) (lf 13356032135)) (lf 15906250925) (lf 7852466261) (lf 1056863)) (node (node (lf 10134659219) (lf 126458870415456) (lf 10134659219) (lf 10134659219)) (lf 1396146674501828646) (lf 1810525) (lf 3359035)) (node (lf 120407060603027) (lf 56630687899719) (lf 1044962122311188646) (lf 3457383)) (node (lf 1482915) (lf 1679501) (lf 62129722695729) (lf 85772107743256))) (node (node (node (lf 5033385995) (lf 16107044918) (lf 5033385995) (lf 5033385995)) (lf 7583703087) (lf 52232641470487) (lf 3416479)) (node (node (lf 99516339658901) (lf 136355146301546) (lf 99516339658901) (lf 99516339658901)) (lf 8120639513) (lf 121510733389981) (lf 3195205)) (node (lf 8117414157133615939732) (lf 963883583378350214) (lf 136905372803303) (lf 3285391)) (node (lf 92370185240710) (lf 16174932173) (lf 134706483716307) (lf 136349643374616))) (node (node (node (lf 112710479126669) (lf 14630469699) (lf 112710479126669) (lf 112710479126669)) (lf 32439284424723) (lf 66526426882133) (lf 3424537)) (node (lf 10268893319) (lf 4094124085) (lf 1843297) (lf 3457359)) (node (lf 53328528777241) (lf 50033081294923) (lf 59930564976683) (lf 3342709)) (node (lf 11879653513) (lf 1008919579920498832) (lf 136905641320629) (lf 136349911810076)))) (node (node (node (node (lf 1543626759) (lf 16107044899) (lf 1543626759) (lf 1543626759)) (lf 3288703019) (lf 120410953375891) (lf 136905574121656)) (node (node (lf 79724190736521) (lf 128657222615126) (lf 79724190736521) (lf 79724190736521)) (lf 12148170901) (lf 50033349713947) (lf 3440943)) (node (lf 828750302635262088) (lf 811075) (lf 958565) (lf 3318163)) (node (lf 319523) (lf 981897982156300426) (lf 13429734148748914294828) (lf 9664118800))) (node (node (node (lf 9740205152083657170950) (lf 16107044910) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 8707709976289488486540) (lf 14295916693) (lf 1056889)) (node (node (lf 10403111059) (lf 136354475212896) (lf 10403111059) (lf 10403111059)) (lf 1515577) (lf 51133398294557) (lf 3506491)) (node (lf 981870491076804746) (lf 56630687883271) (lf 66528037642343) (lf 3309929)) (node (lf 98967590600866) (lf 52232104534031) (lf 1657395039200673840) (lf 10200989720))) (node (node (node (lf 13624270987) (lf 13825065018) (lf 13624270987) (lf 13624270987)) (lf 3288670225) (lf 12617996333166656897046) (lf 3547567)) (node (lf 954862087519248530) (lf 136351858458792) (lf 15101305037) (lf 3342661)) (node (lf 10805797015) (lf 5973286983) (lf 136904835915945) (lf 3457393)) (node (lf 2751782921) (lf 13893181585) (lf 134156727894226) (lf 10469425180))) (node (node (node (lf 25839664226311) (lf 16107044931) (lf 25839664226311) (lf 25839664226311)) (lf 92487031301390908245950482) (lf 53332287348761) (lf 3244321)) (node (lf 14429642887) (lf 11658617006051033448476) (lf 12987084341976450695200) (lf 3277139)) (node (lf 2214797329) (lf 50033081278475) (lf 1630362445917274154) (lf 3449251)) (node (lf 15637749897) (lf 50033618231379) (lf 16712114389) (lf 1335350))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 14362001443) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 32438747488267) (lf 63228026183699) (lf 70926621122649)) (node (node (lf 9731956875) (lf 123159127523406) (lf 9731956875) (lf 9731956875)) (lf 133052920774802) (lf 53332287332377) (lf 3260709)) (node (lf 48929945329673) (lf 4094107681) (lf 63229100089443) (lf 3424599)) (node (lf 10805813401) (lf 99740291233316286277107722) (lf 129758144512170) (lf 3359103))) (node (node (node (lf 4765048839) (lf 16644333688) (lf 4765048839) (lf 4765048839)) (lf 7315267629) (lf 1089988771796639890) (lf 15906611389)) (node (node (lf 5570207763) (lf 14630559834) (lf 5570207763) (lf 5570207763)) (lf 12685058197) (lf 121510733439179) (lf 3277107)) (node (lf 50031738724379) (lf 1679561) (lf 1612345848116297798) (lf 3539297)) (node (lf 1400995) (lf 7315497035) (lf 15906726061) (lf 123154966773776))) (node (node (node (lf 900812294115631238) (lf 13825065014) (lf 900812294115631238) (lf 900812294115631238)) (lf 1360113478899384334) (lf 1761367) (lf 3187075)) (node (node (lf 14161436819) (lf 16643981413) (lf 14161436819) (lf 14161436819)) (lf 8120639543) (lf 123709890978005) (lf 3408193)) (node (lf 86322065875085) (lf 127007486189767) (lf 57731273269289) (lf 3457387)) (node (lf 30239724199943) (lf 12322848423038629232654) (lf 64329148555347) (lf 119856968712216))) (node (node (node (lf 1155085) (lf 15435874362) (lf 1155085) (lf 1155085)) (lf 97318323159184) (lf 14430126278) (lf 3375377)) (node (lf 47830433718279) (lf 33539064422427) (lf 8265136760400524181660) (lf 3424585)) (node (lf 1269911) (lf 1646791) (lf 1117024664621465768) (lf 3424627)) (node (lf 7046766601) (lf 15101173905) (lf 66528306159701) (lf 119857237147676)))) (node (node (node (node (lf 1204363) (lf 15033172003) (lf 1204363) (lf 1204363)) (lf 90067113590792198824411146) (lf 120410953392339) (lf 13872528070710125199448)) (node (node (lf 13892722831) (lf 131955220676686) (lf 13892722831) (lf 13892722831)) (lf 7852171315) (lf 103972048106303450790821912) (lf 3260711)) (node (lf 84628054252200188107210760) (lf 1441222253529727024) (lf 133606435250403) (lf 3178841)) (node (lf 15100813465) (lf 120410282221707) (lf 129207784521898) (lf 3473791))) (node (node (node (lf 13355835527) (lf 13825065006) (lf 13355835527) (lf 13355835527)) (lf 15906218155) (lf 6241820755) (lf 15839494332)) (node (node (lf 3422773267) (lf 133055537627226) (lf 3422773267) (lf 3422773267)) (lf 31339772796951) (lf 120960977551514) (lf 3473719)) (node (lf 10537361555) (lf 1630279) (lf 128108608643271) (lf 3359079)) (node (lf 10773348927599370633250) (lf 15906480331) (lf 15906480301) (lf 131951059927056))) (node (node (node (lf 2885804043) (lf 827446) (lf 2885804043) (lf 2885804043)) (lf 62125695688749) (lf 52232775721031) (lf 3293443)) (node (node (lf 46731190542357) (lf 136354877866086) (lf 46731190542357) (lf 46731190542357)) (lf 8120639541) (lf 14832853205) (lf 3522881)) (node (lf 121508719730837) (lf 118211393151111) (lf 108807456308923179341512744) (lf 3244397)) (node (lf 88858040197222780681601030) (lf 113813078204559) (lf 1666395641519816754) (lf 128653061865496))) (node (node (node (lf 95117487743115) (lf 16643981370) (lf 95117487743115) (lf 95117487743115)) (lf 63225610018867) (lf 14430027926) (lf 3162391)) (node (lf 10256777027746147745798) (lf 1414163272302936090) (lf 6376087639) (lf 3359055)) (node (lf 1318945) (lf 1646729) (lf 1925227) (lf 3178869)) (node (lf 11342766217) (lf 16174882961) (lf 13724918087123332661300) (lf 128653330300956)))) (node (node (node (node (lf 1105927) (lf 15436374118) (lf 1105927) (lf 1105927)) (lf 128654404575394) (lf 120410819158163) (lf 16712106216)) (node (node (lf 10035244966473436872716) (lf 123159664394326) (lf 10035244966473436872716) (lf 10035244966473436872716)) (lf 7852236853) (lf 51133398212635) (lf 3309867)) (node (lf 720660063086346376) (lf 581699) (lf 827491) (lf 3244381)) (node (lf 123705863938193) (lf 129206509461643) (lf 59930564993069) (lf 85771570872336))) (node (node (node (lf 13745036271623) (lf 827438) (lf 13745036271623) (lf 13745036271623)) (lf 12684992653) (lf 7852499029) (lf 25636634718)) (node (node (lf 10403094675) (lf 128657893703776) (lf 10403094675) (lf 10403094675)) (lf 1396146674501828630) (lf 53332555817045) (lf 3391803)) (node (lf 120407060603019) (lf 56630687948871) (lf 127558852591782) (lf 3506535)) (node (lf 1417385) (lf 15906611405) (lf 1657395039200706664) (lf 10200834072))) (node (node (node (lf 5033517067) (lf 16241279030) (lf 5033517067) (lf 5033517067)) (lf 62125695688721) (lf 47834326425623) (lf 3449251)) (node (node (lf 117108525703317) (lf 133057014022256) (lf 117108525703317) (lf 117108525703317)) (lf 136901614280857) (lf 14832853149) (lf 3227973)) (node (lf 8117414157133615939724) (lf 1035941177416278150) (lf 132506789404873) (lf 3375473)) (node (lf 1384489) (lf 13893214353) (lf 134706483716275) (lf 10469269532))) (node (node (node (lf 918828891648401546) (lf 15033172035) (lf 918828891648401546) (lf 918828891648401546)) (lf 63225878470707) (lf 48934106603545) (lf 3244315)) (node (lf 14429659287) (lf 4094124077) (lf 53332555800609) (lf 3490127)) (node (lf 2214830097) (lf 58829174317131) (lf 58830516477995) (lf 3252619)) (node (lf 15637815465) (lf 1080977173958426768) (lf 16443662549) (lf 376867)))) (node (node (node (node (lf 2617368583) (lf 16107462768) (lf 2617368583) (lf 2617368583)) (lf 4094009387) (lf 133605092909203) (lf 16712007864)) (node (node (lf 9731956877) (lf 131955757547606) (lf 9731956877) (lf 9731956877)) (lf 16443154611) (lf 12765570287955625001034) (lf 3457327)) (node (lf 1269787) (lf 630857) (lf 1892455) (lf 3375457)) (node (lf 352291) (lf 1053955576194228362) (lf 16175177963) (lf 9664151568))) (node (node (node (lf 84122371432583) (lf 16241279022) (lf 84122371432583) (lf 84122371432583)) (lf 26941189349415) (lf 16443482325) (lf 8657969249)) (node (node (lf 12013723795) (lf 15435874405) (lf 12013723795) (lf 12013723795)) (lf 3825655861) (lf 51133398229021) (lf 3522875)) (node (lf 1286173) (lf 98530627489893313900199942) (lf 62129454243913) (lf 3342697)) (node (lf 1368103) (lf 52232104501263) (lf 16175177961) (lf 10201022488))) (node (node (node (lf 11476885643) (lf 14362001466) (lf 11476885643) (lf 11476885643)) (lf 7583703081) (lf 12617969311018801217558) (lf 3383707)) (node (lf 1237015) (lf 136351858458776) (lf 123709890863261) (lf 3162439)) (node (lf 1319067) (lf 7047028807) (lf 136905372803273) (lf 3482023)) (node (lf 7046766631) (lf 16175079631) (lf 134156727894194) (lf 10469457948))) (node (node (node (lf 43433863553039) (lf 16241279043) (lf 43433863553039) (lf 43433863553039)) (lf 92487031319405306755432466) (lf 66526426882121) (lf 3293473)) (node (lf 963853893275631750) (lf 12685058205) (lf 12987084341976450662432) (lf 3293523)) (node (lf 53328528744465) (lf 58829174300683) (lf 1630361895557480490) (lf 3473785)) (node (lf 1400875) (lf 63227623530515) (lf 16712114357) (lf 475171))))) (node (node (node (node (node (lf 1138823) (lf 14362632278) (lf 1138823) (lf 1138823)) (lf 58827831894059) (lf 102157552558725185994768402) (lf 66528306077785)) (node (node (lf 113809185431691) (lf 13825253454) (lf 113809185431691) (lf 113809185431691)) (lf 1482805) (lf 66526963769417) (lf 3309861)) (node (lf 48932092911641) (lf 4094042145) (lf 106993846205060452603936802) (lf 3473751)) (node (lf 10805813393) (lf 120410416455883) (lf 1062978719843958954) (lf 3383707))) (node (node (node (lf 13355786375) (lf 442414) (lf 13355786375) (lf 13355786375)) (lf 7315365933) (lf 1089990970819895442) (lf 16376496348)) (node (node (lf 1812127763) (lf 126458467762266) (lf 1812127763) (lf 1812127763)) (lf 16443220149) (lf 120410684874907) (lf 3359031)) (node (lf 50031738707987) (lf 1745097) (lf 1612345848116297766) (lf 3162467)) (node (lf 1466531) (lf 7315628109) (lf 130307900154029) (lf 9664503824))) (node (node (node (lf 900812294652502150) (lf 14362001462) (lf 900812294652502150) (lf 900812294652502150)) (lf 1360112928808026126) (lf 52232775721043) (lf 3195139)) (node (node (lf 7748434236364146507923) (lf 128658296356966) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 66524279136297) (lf 123709890977997) (lf 3440961)) (node (lf 103914386186389) (lf 127008023060679) (lf 66528037642313) (lf 3506539)) (node (lf 56628540203047) (lf 13893198023) (lf 64329148424243) (lf 123155503644696))) (node (node (node (lf 15944059559947) (lf 15704342586) (lf 15944059559947) (lf 15944059559947)) (lf 131953275011240) (lf 118211594469526) (lf 3457297)) (node (lf 47832447000599) (lf 32439015923739) (lf 6510338139) (lf 3162443)) (node (lf 1269903) (lf 15638012103) (lf 1080992019110232232) (lf 3473779)) (node (lf 89464347826477860678582280) (lf 16174915729) (lf 66528306159669) (lf 123155772080156)))) (node (node (node (node (lf 1335435) (lf 15033720928) (lf 1335435) (lf 1335435)) (lf 90068884478223274941366282) (lf 133605092925651) (lf 13872528070710125199416)) (node (node (lf 13892706443) (lf 133054732320846) (lf 13892706443) (lf 13892706443)) (lf 4094107701) (lf 1794139) (lf 3457321)) (node (lf 84628054252200188107194376) (lf 1441222253529727008) (lf 128658297348258) (lf 3359067)) (node (lf 15100813457) (lf 129206375243915) (lf 1941613) (lf 3506559))) (node (node (node (lf 11208417415) (lf 14362001454) (lf 11208417415) (lf 11208417415)) (lf 12685025453) (lf 7852433491) (lf 134156258083004)) (node (node (lf 5570256915) (lf 136354072559706) (lf 5570256915) (lf 5570256915)) (lf 31339772698647) (lf 990912328639266970) (lf 3506487)) (node (lf 10537361547) (lf 47834058006599) (lf 127558852821190) (lf 3408231)) (node (lf 1384611) (lf 1810637) (lf 1080994218401956012) (lf 133050571571216))) (node (node (node (lf 5033287691) (lf 15435874358) (lf 5033287691) (lf 5033287691)) (lf 3288719401) (lf 52232775720983) (lf 3326211)) (node (node (lf 86321931657363) (lf 131957099724906) (lf 86321931657363) (lf 86321931657363)) (lf 3825541145) (lf 121510733455517) (lf 3547567)) (node (lf 6936696433977169445004) (lf 127007486173319) (lf 108807751456828358694338600) (lf 3309933)) (node (lf 88859811084653856798556166) (lf 113813011087502) (lf 1666395641519685682) (lf 131951596797976))) (node (node (node (lf 95118293049483) (lf 13825065027) (lf 95118293049483) (lf 95118293049483)) (lf 63225878454323) (lf 118211594469526) (lf 3211543)) (node (lf 10268893331) (lf 1414162721943142426) (lf 6376087631) (lf 3408207)) (node (lf 18143888220177) (lf 15638012041) (lf 59930565173323) (lf 3277173)) (node (lf 15637749927) (lf 16175079569) (lf 16712114419) (lf 131951865233436)))) (node (node (node (node (lf 1006706695) (lf 15704342563) (lf 1006706695) (lf 1006706695)) (lf 128654337392778) (lf 133604958691475) (lf 136905574121656)) (node (node (lf 10035244966473436872712) (lf 14362124374) (lf 10035244966473436872712) (lf 10035244966473436872712)) (lf 12416622771) (lf 52232909905947) (lf 3359023)) (node (lf 828750302635278484) (lf 614467) (lf 860261) (lf 3293533)) (node (lf 123705863905425) (lf 129207314768011) (lf 62129722466349) (lf 10939924496))) (node (node (node (lf 22541666230281) (lf 15435874350) (lf 22541666230281) (lf 22541666230281)) (lf 15906349229) (lf 14832804051) (lf 8658034801)) (node (node (lf 12013707411) (lf 131956428636256) (lf 12013707411) (lf 12013707411)) (lf 1396146674501730326) (lf 53332555817037) (lf 3440955)) (node (lf 14698111123) (lf 47834057990151) (lf 127008761233574) (lf 3539303)) (node (lf 1482921) (lf 15906480269) (lf 13577380161132188991536) (lf 10939990040))) (node (node (node (lf 13624254603) (lf 16643981366) (lf 13624254603) (lf 13624254603)) (lf 3288702993) (lf 52232641372183) (lf 3482023)) (node (node (lf 810733705035423890) (lf 136355548954736) (lf 810733705035423890) (lf 810733705035423890)) (lf 136901614182553) (lf 15101305045) (lf 3260741)) (node (lf 8117414155484147122316) (lf 1035945575462789254) (lf 132506789404841) (lf 3408241)) (node (lf 3288670247) (lf 15101190345) (lf 134706483585203) (lf 10940022812))) (node (node (node (lf 1171471) (lf 15435874371) (lf 1171471) (lf 1171471)) (lf 63225610002451) (lf 53332287348809) (lf 3391773)) (node (lf 118207768879239) (lf 4094124061) (lf 12987084341976450695256) (lf 3539279)) (node (lf 53328528777233) (lf 58829979623499) (lf 1630362445917470794) (lf 3375481)) (node (lf 12416524425) (lf 1080987069563076752) (lf 16443662517) (lf 1335342)))) (node (node (node (node (lf 4764852231) (lf 16241279011) (lf 4764852231) (lf 4764852231)) (lf 3020251149) (lf 133605361344659) (lf 136905574121656)) (node (node (lf 9731956873) (lf 133055269191766) (lf 9731956873) (lf 9731956873)) (lf 12685090997) (lf 12765570287955625000986) (lf 3506479)) (node (lf 50029725442067) (lf 696393) (lf 57731273482311) (lf 3440993)) (node (lf 417827) (lf 1053962173263995018) (lf 132507057873101) (lf 113259361976336))) (node (node (node (lf 92919001391241) (lf 16643981358) (lf 92919001391241) (lf 92919001391241)) (lf 25841409253391) (lf 14832803989) (lf 1056881)) (node (node (lf 14161207443) (lf 15704342629) (lf 14161207443) (lf 14161207443)) (lf 66524279136309) (lf 53332555767837) (lf 3277117)) (node (lf 85837127663781805736280084) (lf 98531217785703672605851654) (lf 62129454243881) (lf 3359083)) (node (lf 30239724216359) (lf 1504253957890457670) (lf 16175145137) (lf 10201096216))) (node (node (node (lf 13624369291) (lf 14630469690) (lf 13624369291) (lf 13624369291)) (lf 7583703057) (lf 12617996333166656798742) (lf 3293449)) (node (lf 30238247673875) (lf 136351858360472) (lf 15101304989) (lf 3211591)) (node (lf 1319063) (lf 7047159881) (lf 136905372803241) (lf 3506545)) (node (lf 3825606697) (lf 15101190289) (lf 134156727763122) (lf 10469531676))) (node (node (node (lf 43433863536651) (lf 16643981379) (lf 43433863536651) (lf 43433863536651)) (lf 98968060313746) (lf 48934106505241) (lf 3178789)) (node (lf 1253401) (lf 12684992669) (lf 15101304993) (lf 3342675)) (node (lf 6509830169) (lf 58829979607051) (lf 130307900334283) (lf 3187075)) (node (lf 32438747504683) (lf 63228026216531) (lf 16443416757) (lf 1335354))))) (node (node (node (node (node (lf 1204359) (lf 14630469667) (lf 1204359) (lf 1204359)) (lf 58827026554891) (lf 102158438002440724053245970) (lf 70926621024345)) (node (node (lf 9731956871) (lf 126457662455886) (lf 9731956871) (lf 9731956871)) (lf 3825639475) (lf 53332287234073) (lf 3326245)) (node (lf 84626873552489231146975240) (lf 3825606689) (lf 106994141352965631956762658) (lf 3490135)) (node (lf 15100813469) (lf 129206509478091) (lf 129758144315562) (lf 3408255))) (node (node (node (lf 10134610055) (lf 475182) (lf 10134610055) (lf 10134610055)) (lf 11879686315) (lf 1089990970954113170) (lf 16376496316)) (node (node (lf 3422740499) (lf 128657491050586) (lf 3422740499) (lf 3422740499)) (lf 16443154581) (lf 120960977617098) (lf 3408183)) (node (lf 50031738707979) (lf 1745101) (lf 1612345848116068390) (lf 3309923)) (node (lf 1859747) (lf 1679563) (lf 16175177933) (lf 126453501706256))) (node (node (node (lf 1138699) (lf 14630469686) (lf 1138699) (lf 1138699)) (lf 1450033) (lf 48934106587207) (lf 3227907)) (node (node (lf 15944596496403) (lf 131956831289446) (lf 15944596496403) (lf 15944596496403)) (lf 66524279136281) (lf 15101305051) (lf 3473729)) (node (lf 121506572230805) (lf 118210990497927) (lf 66528037642281) (lf 3539307)) (node (lf 56628003266567) (lf 13893197967) (lf 63228563054643) (lf 10201374744))) (node (node (node (lf 42333143965709) (lf 16107044922) (lf 42333143965709) (lf 42333143965709)) (lf 1466419) (lf 14430126230) (lf 3490065)) (node (lf 47832446984211) (lf 1414163272303001642) (lf 6510338135) (lf 3244363)) (node (lf 1237135) (lf 13490512009) (lf 1117020816129196200) (lf 3506547)) (node (lf 11879653543) (lf 16175079625) (lf 64329148440629) (lf 10469810204)))) (node (node (node (node (lf 1335443) (lf 1335397) (lf 1335443) (lf 1335443)) (lf 90068884532266470469812234) (lf 118211795902611) (lf 13872528070710125068344)) (node (node (lf 13892706439) (lf 136353267253326) (lf 13892706439) (lf 13892706439)) (lf 3825639445) (lf 51133398278219) (lf 3162411)) (node (lf 101715094462613) (lf 1441222253529661472) (lf 133056343859362) (lf 3391835)) (node (lf 88521223381137) (lf 129207314800843) (lf 62129722712141) (lf 3539327))) (node (node (node (lf 13355901063) (lf 14630469678) (lf 13355901063) (lf 13355901063)) (lf 11879686285) (lf 6241853525) (lf 134156258083004)) (node (node (lf 5570453523) (lf 15033213024) (lf 5570453523) (lf 5570453523)) (lf 30239992635415) (lf 120410617757850) (lf 3522871)) (node (lf 14698127515) (lf 56630151028807) (lf 127558852821158) (lf 3424615)) (node (lf 1417379) (lf 1941709) (lf 1974385) (lf 136349106503696))) (node (node (node (lf 2885902347) (lf 15704342582) (lf 2885902347) (lf 2885902347)) (lf 3288719377) (lf 48934106488855) (lf 3350935)) (node (node (lf 117108257235091) (lf 133056611369066) (lf 117108257235091) (lf 117108257235091)) (lf 8120639529) (lf 14832853197) (lf 3178821)) (node (lf 8117288054694580748428) (lf 127008023044231) (lf 108807751488355205353373736) (lf 3342701)) (node (lf 88859811120682653817520134) (lf 15101190349) (lf 1666395090623021106) (lf 133051108442136))) (node (node (node (lf 95118293082253) (lf 14362001475) (lf 95118293082253) (lf 95118293082253)) (lf 63225475784723) (lf 53332287348821) (lf 3293463)) (node (lf 118207768879251) (lf 1548349) (lf 6376054863) (lf 3440975)) (node (lf 2214830105) (lf 1663051) (lf 59930565173291) (lf 3309941)) (node (lf 12416589993) (lf 1080987069697327304) (lf 136905641320661) (lf 133051376877596)))) (node (node (node (node (lf 2617319431) (lf 15704809578) (lf 2617319431) (lf 2617319431)) (lf 1417261) (lf 133605361377491) (lf 16712106168)) (node (node (lf 10035244966473436856328) (lf 126458199326806) (lf 10035244966473436856328) (lf 10035244966473436856328)) (lf 12685058227) (lf 52232909840411) (lf 3408175)) (node (lf 828750302635278472) (lf 680003) (lf 893029) (lf 3342685)) (node (lf 1335331) (lf 1053962173398221003) (lf 13429720636300764741676) (lf 9664053264))) (node (node (node (lf 40133852274697) (lf 15704342574) (lf 40133852274697) (lf 40133852274697)) (lf 15906218125) (lf 16443416787) (lf 8658034785)) (node (node (lf 14161191059) (lf 133055940280416) (lf 14161191059) (lf 14161191059)) (lf 1396146124410372118) (lf 53332555816989) (lf 3473723)) (node (lf 14698111115) (lf 56630151012359) (lf 1908841) (lf 3211625)) (node (lf 1482925) (lf 1695823) (lf 1657395039200706608) (lf 10200924184))) (node (node (node (lf 11476787339) (lf 548922) (lf 11476787339) (lf 11476787339)) (lf 7583703085) (lf 12617996333166656897094) (lf 3514795)) (node (node (lf 954862087250813074) (lf 136355683172466) (lf 954862087250813074) (lf 954862087250813074)) (lf 101716906541208) (lf 123709890928797) (lf 3293509)) (node (lf 8117414157133615890572) (lf 1646665) (lf 136904835915977) (lf 3441009)) (node (lf 3825541159) (lf 16174932169) (lf 133605898215603) (lf 10469359644))) (node (node (node (lf 25839664226315) (lf 15704342595) (lf 25839664226315) (lf 25839664226315)) (lf 63225878437907) (lf 66526963769431) (lf 3178785)) (node (lf 14429642899) (lf 4094074909) (lf 106390194929471084095537184) (lf 3162451)) (node (lf 6509830173) (lf 58829979639883) (lf 1630362445917470762) (lf 3424633)) (node (lf 15637881001) (lf 1728595) (lf 134706483601589) (lf 442403)))) (node (node (node (node (lf 2617434119) (lf 16241680498) (lf 2617434119) (lf 2617434119)) (lf 7315234859) (lf 1089990970954121427) (lf 16443613405)) (node (node (lf 6493974569610265067656) (lf 136353804124246) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 12416622741) (lf 12765570287955624935450) (lf 3522863)) (node (lf 32437539397643) (lf 696397) (lf 57731273482279) (lf 3490145)) (node (lf 811043) (lf 1679437) (lf 132507057873069) (lf 117657408552976))) (node (node (node (lf 110511187435657) (lf 475190) (lf 110511187435657) (lf 110511187435657)) (lf 1360113478899417126) (lf 16443416725) (lf 1056865)) (node (node (lf 12013756563) (lf 16107044965) (lf 12013756563) (lf 12013756563)) (lf 3825655849) (lf 53332555702301) (lf 3350935)) (node (lf 85837127663781805736230924) (lf 98531217821732469624815622) (lf 66527500755017) (lf 3391851)) (node (lf 56628003282983) (lf 1504253957890457614) (lf 132506990739632) (lf 113259898847256))) (node (node (node (lf 13624500363) (lf 15033172026) (lf 13624500363) (lf 13624500363)) (lf 132503030833297) (lf 12617996332616565440534) (lf 3162383)) (node (lf 47830433718291) (lf 33539064487979) (lf 14832803997) (lf 3293511)) (node (lf 1319055) (lf 5973286921) (lf 132506789159081) (lf 3359091)) (node (lf 7046832169) (lf 16174932113) (lf 133605831098546) (lf 113260167282716))) (node (node (node (lf 43433863536647) (lf 117661569302606) (lf 43433863536647) (lf 43433863536647)) (lf 133052988022946) (lf 66526426882073) (lf 3195173)) (node (lf 31338296188951) (lf 103915929829532) (lf 15101296800) (lf 3359063)) (node (lf 6509830161) (lf 99739700883462732043010058) (lf 130307900137643) (lf 3219847)) (node (lf 58827026571307) (lf 50033618214931) (lf 1117027414004367540) (lf 13825064995))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x165a46cc41708c5 0x9443cb48db8a2e 0x13a41de48dd84ba 0xc4c18c852291bf) (w 0x6640cf852491c3 0x23961b183cc91c7 0x1caa473c8dd0b71 0x1de434c48e98f0a)) (q (w 0x22e2476c72f11d7 0x1b02477c8b10a72 0x196436548f18f0a 0x1dde3bc87768d97) (w 0x97418848f38d8a 0x23de285852c91eb 0x182a47cc7850d29 0x1e0c31948fb8a72))) (q (q (w 0x1e143ba48fd8cb6 0x24063c2878291ff 0x13ec481c6330e36 0x241e4748774920b) (w 0x13ea358c7850d61 0x1954398490982fe 0x1dd2486c5291217 0x243e31989019202)) (q (w 0x1a9234ac8f10d29 0xe3c25348ff91fe 0x244e0f685689223 0xca248ac7850ea5) (w 0x160a48bc3d307b2 0x1dcc3a5491983f6 0x24762cb86811237 0xc842cb891b0da5)))) (q (q (q (w 0x199e39086668b2f 0xc4248dc1c5047d 0x12dc3f6491f84a2 0x1e3431949219152) (w 0x249619583cc9247 0x11aa493c2f50fd9 0x139c448492981ea 0x13ac450492b89ca)) (q (w 0x239a495c92b1126 0x81412048e78a72 0x24be30485b8925b 0x1c6c3a9831109f6) (w 0x1df435049318d82 0x1a860d582790cfa 0x11aa499c2c30561 0x2454395493586c6))) (q (q (w 0xca249bc5b30e57 0x24e61b1835307a2 0x189a49dc29504f9 0x1b0249ec2290456) (w 0x17b42ee493f8d62 0x250e2cd85809283 0x424a2c55b0c25 0x3cc0894947900a)) (q (w 0x252e390871e9293 0x253e27c894d8d92 0x1bca4a8c75b0de1 0x254e34e86f38e42) (w 0x1c324aac6530d51 0x255e38d870d8f0a 0x1aca4acc6570d71 0x2564388495b8f02))))) (q (q (q (q (w 0x257631f885e92b3 0x424afc63f1141 0x203400848099012 0x1ff63fe8010901b) (w 0x1b624b0c12b025a 0x258e34383210c9e 0x13544b2c3d50651 0x25a627f896789b2)) (q (w 0x18ca4b2c4c512c9 0xf3c194496b8f12 0x25be26a832892db 0xe14255497189b2) (w 0x13bc4484973899e 0x234440497589da 0x195434d49779012 0x25ee363824312f3))) (q (q (w 0x25f6406808d1105 0x201443f808d0021 0x224a4bfc97d09ce 0x25fc4c0c4e909de) (w 0x20c4273882c92ff 0x211427588469307 0x4d409b8010930b 0x26263c286a4930f)) (q (w 0x1b024c5c8f30c1d 0x263e15a898d9312 0x1bfa4c8c7790e05 0x1fe400849938f0a) (w 0x26563ad878a8ff3 0x90c34dc6330d36 0x1a7e32c869e932f 0x266642282c3113d)))) (q (q (q (w 0x21524cdc4cf0651 0x2676424884508ee 0x22e24cfc9930e35 0x13e24d0c8490586) (w 0x1a8a32bc6570e3e 0x9ee341827b0c92 0xc82324c8050371 0x193c34348058d9e)) (q (w 0x17b430b464f8356 0x268e4a6830e8d0f 0x269642f84e710b5 0x1a9a48ec91d0355) (w 0x17b42ed49a792b6 0x26ae28585829353 0x1c6c4d6c7850dd5 0x26c61f38970935f))) (q (q (w 0xca2387c7810e1d 0x26ce2fc855b07c2 0x227a4dac72f0a4d 0x26c442849b78c72) (w 0x26ee2f686129373 0x225a4dac6531369 0x22e24dec89b0aa2 0x1aa24dfc63f0c72)) (q (w 0xe4425348eb91d6 0x23241fe88a49383 0xc3c47887829387 0xbd43f448f18c66) (w 0xbd443449c590c6 0x14e429349c78fde 0x272e39585b89393 0x3624e6c7f50021)))))) (q (q (q (q (q (w 0x273e059843d028e 0x119a400c8010021 0xda42b349d1881e 0x1c843c645678b7e) (w 0x274e32a87588f1b 0x275602e85870a21 0x275e41684771079 0x276611482350b0d)) (q (w 0x276e192832707e9 0xb6a4eec7850e79 0xc4216dc2dd036a 0x25ec18842dd849e) (w 0x1d8a4efc631049e 0x278e35a89e18ef2 0x1d7a39ec9150e79 0x6dc16c49158f0a))) (q (q (w 0x7bc13149e58366 0x211c0e288a493cf 0x27ae0e289de93d3 0x424f6c7750c21) (w 0xc324f7c0f901ee 0x24fc17449f18d82 0x5fc4ef49f3861a 0x220c27688a093eb)) (q (w 0x27e63be864093ef 0x27ee0d580030cfa 0x1832103c1ff040e 0x178c30749fd8a6e) (w 0x2806244860e93ff 0xaca501c7810ec1 0x1dd4353860f089a 0x1d7c3b0865b0ca2)))) (q (q (q (w 0x23fc30746518c62 0x173422884450566 0x912328c6310ca2 0x1e04396475f840a) (w 0xb0c468472d8ec2 0x90434a830e91ff 0x190c3208002940b 0x190e1b183548c83)) (q (w 0xf32503c1351019 0x1e0434b46438c86 0x1f42359c6b31413 0xbaa505c2c10586) (w 0x2836186893f927e 0x283e43582051079 0x2232508c2c31049 0x210a509c8b709d2))) (q (q (w 0x223a50ac84909d2 0x220250bc8b909d2 0x27de4fb84e509d2 0x1aea50cc3d70651) (w 0xb043e046598cb2 0x28061638a008d77 0x143a50dc1c50a51 0x1954355450f834e)) (q (w 0x16c02e858a943b 0x288628f82b0943f 0x162a511c38f0799 0x21fa512c05700b2) (w 0xe3c513c88309ce 0xc42514c9811256 0x14e44f64a2b8586 0x28b629c861093db))))) (q (q (q (q (w 0x1b1a517c59b0b05 0x17843124a318caa 0x18c417a89f29467 0x28c6518875893e7) (w 0xbbc3144a358622 0x189251cc5e1146f 0x9cc4f94a3b8b36 0x28fe13985ce947b)) (q (w 0x129c4cdc4cb1335 0x26064c08a269483 0x289e186898d0565 0x1d82521c0ef08c9) (w 0x163451947619412 0x17843144a098b92 0x291e1a0899a948b 0x1adc3a1c75b0e85))) (q (q (w 0x18ac15286249493 0x287650e87309497 0xba2526c5290562 0x8142bc4a4f84e6) (w 0x15e452482ea94a3 0x1cfe3c0873e9493 0x29562bd8a538d4e 0x295e40684e91001)) (q (w 0x18aa52cc4370845 0x29761778a5b8b1a 0x1d0252fc1890f3d 0x15d43b1c7630ef2) (w 0x19641734a618b92 0x25f4272897694c7 0x25de4fb83b7011e 0x25f642e84e510bd)))) (q (q (q (w 0x299645884e51149 0x221a533c43b0c55 0x285a534c8b109d2 0x1df437b4a178586) (w 0x1b963be86e48def 0x27324b2c4c312c9 0x18c447a4a6b811e 0x29b62fc862891eb)) (q (w 0x29be41c824f0f55 0x29ba538c47f0c21 0x23745374a7384a2 0x29d629b861294df) (w 0x11aa53bc34108d5 0x105c2574a79878a 0x29f63bc872e94f7 0x12aa53fc3490799))) (q (q (w 0x13141944a81898a 0xb4018846c9507 0x2a1e4c384ae950b 0x16d2544c3a90951) (w 0x2a2e11f85250ade 0x11b2546c15b09fd 0xe9c1ce4a8f8696 0x2a4e1b183289523)) (q (w 0x8fa54ac46b074e 0x2a5e15a88eb91d6 0xca254cc15b0955 0x2a7649a8a9b886a) (w 0x183a541c4c31505 0x2a6c2334a9f88fe 0x2a861a084ab075a 0x118a551c36308c5))))))) (q (q (q (q (q (q (w 0x28242ba4aa5878a 0x2a9e0ae84fe9413 0xad2554c9890ea5 0x184a50ec527143a) (w 0x14dc30d4aab8bc2 0x2a2a557c2b9155b 0x19543a986990e62 0x1aa4355865b0ca6)) (q (w 0xb1c29c82b50d4a 0x1592329c1c50c62 0x1956309861703ee 0x149a32dc435154d) (w 0x1a9631885b90e56 0x194a354c1f30c35 0x1d0c2bc465384a6 0x25b61ea896c8e57))) (q (q (w 0x251a0b0c1610799 0x42545c80909d6 0x27e436747b58f6a 0xcc367c3210006) (w 0x42c06580c7006e 0x27ea01bc16d0212 0x14924fcc26904e2 0x272e29c81c51396)) (q (w 0x2ac644784ed1159 0x13fa4e5c6311395 0x42559c467086a 0xf9c19441ad835a) (w 0x211c2768842956b 0x1efc27687c2956f 0x2aee28085da9573 0x21fa55ec3ad09fd)))) (q (q (q (w 0x25d64ba888109d6 0x18aa4b1c9630355 0x13bc3ce4abf85de 0x13bc4164ac18f3e) (w 0x13bc4454ac39056 0x13ac42e4ac59136 0x48c3f04ac790b6 0x23ac15b4ac99122)) (q (w 0x225c27588a491d7 0x23ae0e288ea9597 0x2b3641684eb105d 0x2b3e3e084eb0f85) (w 0x2b4644d84eb1151 0x22d4424825111d5 0x13a445948eb9062 0x13a44184ad39112))) (q (q (w 0x268c27b4ad59056 0x5a402e83cc9347 0x1c843ae4ad7811a 0x2b6620b84668ebb) (w 0x2b6e26783890955 0x12a456ec43b0bb1 0x131c3144adf8822 0x2b8e2b0861295c3)) (q (w 0x2b9630981f70c2d 0x2636159898d0621 0x12ba13dc27b0355 0x24043074a899512) (w 0x240c27b49018c66 0x2ba6387878695cf 0x1b3a575c6330936 0x14ca576c37106f2))))) (q (q (q (q (w 0x1762577c36906c6 0x8d43124af18a16 0x129c02e839a95e7 0x8d40dc4af58952) (w 0x185c5728625053a 0x18e44c5830c95ef 0x13fc0c983f29317 0x173a57cc327064a)) (q (w 0x182a57dc57b05ca 0x14b42ec85370bc2 0xefc4d784f495fb 0xffc1fc86ce935f) (w 0x2ad61f08ab495ff 0x2c0638887211245 0x2c0e194840b0731 0x13da582c34908d9))) (q (q (w 0x1d9a4abc49d12ae 0x2c1e38885c90e42 0x1ba2584c1f50085 0xc1c0864d0d7e) (w 0x2c362d085809617 0x1d7438f4b0f870e 0x5fc27d88e70ebb 0x14ec2d94b118f2e)) (q (w 0xa542cf81b88a77 0x167e30b8ae50caa 0x18d4589c59b1071 0x2c5e24484f6962b) (w 0x1e36319878d0e0d 0x4523c3c7870c65 0xc8258cc7b701b6 0x17cc2ec46d98db2)))) (q (q (q (w 0x1cc258ec50b1637 0x14e42918633132a 0x24ec30b47319072 0x17744cac4670176) (w 0x3cc3db4b1f8bde 0x148c48386109643 0x166c41a88390a72 0x209407987b7058e)) (q (w 0x2c8e23384630656 0x119c59184891641 0x20f42f985d90a02 0x148a590c7f5163e) (w 0x20e449bc539126e 0x20c4231832b07b6 0x17cc2ec85011642 0x16343fa8b1f107a))) (q (q (w 0x16ec3094b1f906a 0x2c8e2f786551643 0x13c42cd808b07e9 0x2c961aa83cd064e) (w 0x18ca067c0cf0229 0x1d643ad8b278f16 0x14e4595c5b31653 0x20c41ed8b2d9072)) (q (w 0x2b34591883d164a 0x2c7e41a858d163e 0x1de43978a750a45 0xccc27686330f12) (w 0x176428085ef106a 0x1c843834b238bde 0xccc49b8b128e0f 0x17642808b138b1a)))))) (q (q (q (q (q (w 0x2c9641e882d0be6 0x16ca597c18b09fd 0x2c8c5924b318ea6 0x20ac1a98463105a) (w 0x2c7e41a882f163e 0xbb4591c6590f1d 0x1fd44c34b258c66 0x1fd45438b1e930f)) (q (w 0x20e448788fa950f 0x2cce3fa827c963f 0x2a1e543857d1635 0x1e3c357c6cd0d5d) (w 0xb1c58dc6330566 0xbc2334b3581ca 0x5f45734b3788c6 0x240e48184f49673))) (q (q (w 0x195259dc1b704f9 0x24dc41e4b3d8b36 0x2241e6832b167a 0x20d4193858d07ea) (w 0x20f21fac59b1072 0xfd44158b13167a 0x140459b882d106a 0xfd654385f30bb2)) (q (w 0x25c4314829704f9 0x1c1fa89378fea 0xfd654385f30bba 0x17642ef85f71665) (w 0x2a1c00383f50afa 0x17de0c587b687eb 0x167a1facb1d07e9 0x17bc2ec85dd0a16)))) (q (q (q (w 0x1fd41fa8b15107a 0x2cdc1a9846287eb 0x2a1e04587968b3f 0xfd4589c3af0651) (w 0x2cce0c387d687eb 0x195259ec05b0421 0xebc59fc329086e 0x16345954b4187ea)) (q (w 0x20f429c863b09ca 0x20e44188b41106a 0x10445894b2b8b36 0x2cae1fa8b2b105e) (w 0x2c825a1c40d1625 0x2d042ce8329086e 0x16345964b4187ea 0xca4208840d159a))) (q (q (w 0x20f458a83f5075e 0x17da596c8351682 0x1c0c22b8b4588fe 0xccc31987890ef2) (w 0x20b41ed84ff1056 0x10442068435159a 0x2c54596859d0652 0xfdc5958b41107a)) (q (w 0x2cc2381c83507ea 0x7a430d4b2b8c76 0x6e2596c5590a5e 0x10dc2f883290b4a) (w 0x142c59686171663 0x2c108858a9683 0xca421083ab0b4a 0x10d457b8628968f))))) (q (q (q (q (w 0x2bde2d085ed0652 0x16942c58b3d0955 0x104419483ab0766 0xc822d2c82f0a16) (w 0x30c49d46d38da6 0x2cb45a08b310bb6 0x1fd41fa87030a16 0x14bc1a681d09663)) (q (w 0x9f259ec5690a5a 0xd4259ecb3d036a 0x14b45a0c52f0062 0x2cf25a5c5371693) (w 0x1c1422b4b3d8a16 0x14d43ac832b0eb6 0x14dc2b481ed0b66 0x275c2ed8b3d1692))) (q (q (w 0x10542068437105a 0xfdc2c687f51626 0x20e4381850b07ea 0x14d23acc4e51662) (w 0x1692489c52d1226 0x1c0c1fa87f50eb2 0x2cc65a183f48eb3 0x12341fa87f5168d)) (q (w 0x2cc6381850b1662 0x105421b89370bb5 0x1d6441883f51662 0x1fd42d287030a16) (w 0x184a2d2c70307ea 0x166c2d247038aa2 0x2c5457b883c8b4b 0xfd61fa87f50b4a)))) (q (q (q (w 0x27ba2d2c5ed0c49 0x5fc3cb47598fea 0x2bde1b7858693df 0x18ec41889710b49) (w 0x2cc61d684a6962b 0x2cf61c484c5094d 0xca45a3c3ad0b49 0x267c27a4b4d87ea)) (q (w 0xcac231499f88ba 0x1e243bc872f0a46 0xe1c2c085010c66 0x2d3e27283f50652) (w 0x176236bc6d70641 0x23ec29185e10a02 0x1e143bc87750e5e 0x14e431a87830f12))) (q (q (w 0x243c308472f8c66 0x243e1e7859e8f13 0x1cba5a7cb4f1061 0x139441a872f8c6a) (w 0x2d3c2cf4b519072 0x2d3441e85390c6a 0xca448788351072 0x2d3e1c48a40921f)) (q (w 0x20d431a83d31621 0x20ac1998b509623 0x20e441a89d71622 0x2b34416882f107a) (w 0x1cbc41e4b11969e 0x11fc2fb84fe8e5f 0xccc416883d0e5e 0x20c44b689711056)))))))) (q (q (q (q (q (q (q (w 0x243c4168acd1622 0xca441a8b4f105e 0x165a2fbc839169a 0x2844186472f8446) (w 0x14a40ed854e921f 0xf844184b118a46 0x2a1e0bf8a86969b 0x122423380ef0f6d)) (q (w 0x2d464eb8902969f 0x1b04508817f0619 0xbbc31987830f0a 0x2b5431587970c6e) (w 0x2ad41d683e51062 0xfd45a3883d07a2 0x2bb22fbc5f70652 0x14fc00f83ff07f2))) (q (q (w 0x148c29483bd08ae 0x1e1439986eb0dfe 0x267c38f871b0e42 0x1bae199863709ea) (w 0x185a37fc7f51329 0x2656186871f8572 0x1c424cfc2b31049 0x256424f47118e42)) (q (w 0x2764091836f05d2 0x2b943eb81b9104e 0x12c426f82ef052e 0x17bc3fa85a50c4e) (w 0x123456683f504ce 0x2d1e0c582d68e43 0x17bc2ee86ff0e41 0x132c2d246ff8bee)))) (q (q (q (w 0x2c8e59186328e43 0xfd437f8721105d 0x1cc441a46ff8bee 0x1cc603981548e43) (w 0x239a58fcb1f1069 0x18cc3c187850ea6 0x1e162f985f68f07 0x139441781630951)) (q (w 0x2d4c553883096a7 0x24445614b5388ce 0xef25a9cb53159a 0x18cc3c5875b0de2) (w 0x1e2e09188268de3 0xba25aac0d30881 0x209c3c58b239646 0x189c26f82ef0fae))) (q (q (w 0x99c2fb83f50c4a 0x12a25abc7850bba 0x2cec1084b5982b6 0x161c257805b017e) (w 0x132c3124b3b871e 0xfd45ab882f16b7 0x2b0a5abc7850bee 0x5bc4f94b5d8b3e)) (q (w 0x135c3db87d70f16 0x2d4c07988271422 0x2b34272883108ce 0x2d5c5ae8b3b105e) (w 0x1fd43c285dd04ce 0x1bfc41e85f707ea 0x160402f83988f0b 0x13543124b3b8b06))))) (q (q (q (q (w 0x20c45abc5f316a7 0x12c43124b5d8c6e 0x1fcc41486eb16bf 0x2d743c246eb9066) (w 0xfd42fb86ff107a 0x18cc574849c8bef 0x1e164b886248dff 0x237a574c3330779)) (q (w 0x8a41084b5d8666 0x2d8e1d3832896c3 0x2d244eb85370c15 0xd242314b65907a) (w 0x2c7658e85f696cf 0x2c7419483a90c55 0x142c2c0805f16c2 0x1fd41fa85f71356))) (q (q (w 0x13b41f187828bef 0x1fd616083108f07 0x2c5658a86351079 0x2c7624e878b0fad) (w 0x14325b0c3dd11cd 0x694140450d834e 0x7460d081d08503 0x842288c1a70a21)) (q (w 0x68c10942118346 0xa0e0d282828427 0x9f213fc1a504fd 0x68c10a427d834a) (w 0x24ee0d2893a842b 0x832535c08d14d5 0x18d447d420d8336 0x152e28a854a91f7)))) (q (q (q (w 0xcfa2f4c5190bd1 0xc541c1433f8626 0xe0618a83808707 0x83a1bfc31506fd) (w 0x14542a6420f8336 0x153e28a854e8a9b 0x9e22f5c5190bd5 0x6640e54279833a)) (q (w 0x166628b85988397 0x1012204c3170811 0xc5c2034405862e 0x82e0cd820a880f) (w 0x7320e7c199039d 0xc4c19e41cd8332 0xcee189833a867b 0x1412283c19f0a0d))) (q (q (w 0x67c2844505833e 0x2da607789d08a13 0x13ea500c6371401 0x6743504b6b8c76) (w 0x26be31d89ae8d43 0x2c2a57cc4d715f1 0x69c4ea4b0b862a 0x81e0cd820693ab)) (q (w 0x268a576c31515d9 0xc5c57f49a38c7e 0x255e272895695ff 0xa498c6391261) (w 0x1934001464b8c96 0x191632280028c9b 0x6aa001c6470005 0x19fc0d546478cfa)))))) (q (q (q (q (q (w 0x19fe34081aa8cfb 0x6aa340c6830355 0x1a340f241ab8d0a 0x1a0e368832083cb) (w 0xd82190c6d50641 0x1e3c31943618dc6 0x19d63c086748c67 0xd82338c7790ce1)) (q (w 0x1d6c33243618ef2 0x7963ad81e48ccb 0x1c92334c6cd0cd1 0x1df436d46858efa) (w 0x197e3be865e8d1b 0x1a22335c77d0cd5 0x1df434746898efa 0x1a463bf86908d1f))) (q (q (w 0x19f2322c77f0c89 0x1dfc341467d8efe 0xe3b980028d07 0x1b4a33fc7730cfd) (w 0x1d4434546cd8ee6 0x1a063a886808d17 0x1972190c7510641 0x1c64337465d8e32)) (q (w 0x19ee38c867a8cdf 0x1bea368c7190dbd 0x1c6438a46d38e32 0x192e38c864a8dab) (w 0x193236bc7190dad 0x684008464d8d7e 0x6c60d880108343 0x420d3c1a70021)))) (q (q (q (w 0x68c0084197832e 0x6960d280108347 0x420d7c1af0021 0x204c00846bf901e) (w 0x1b7e40f80108db7 0x42371c81b0021 0x208c00846fb8faa 0x1c6640b80108e2b)) (q (w 0x6e2008c7950021 0x340dc40098012 0x3e00781b8801b 0x14120dcc3190a0d) (w 0xc6428445058632 0x6e628981b88a0f 0x141a282c5130a09 0x13a44d745078a26))) (q (q (w 0x1c9631a88e68a13 0x1e123a8c05b13a9 0xfd42fb8329086e 0x1dce1d385808eb7) (w 0x11c436b47798ba2 0xf8441c477d88f6 0x1e2c37f477f962a 0x1e3e1fa87848f03)) (q (w 0x17dc3ad83f50ef1 0xf3c415475b8f1e 0x24ec30b477989da 0x1e5631c883c8f1f) (w 0x1e123eac37715d1 0x20f429c85b30b1a 0x20aa407c839167e 0x1762409c3db0faa))))) (q (q (q (q (w 0x17cc3ad88178a1a 0x204c407481b8652 0x20dc593895113a6 0x103441684370eb6) (w 0x1e12407c8350652 0x18e441e8b3f1642 0x2b3421b882f101e 0x203e194881b081a)) (q (w 0x203c56f84c31519 0x130e3ad850d0652 0x203e00680090349 0xc323bcc779105d) (w 0x30c2ed481385ea 0x2d0c3c2481b8842 0x176c19380c30842 0x130c3ad850d0bb2))) (q (q (w 0x20e43c1882a903f 0x20d441e83e1079e 0xb4418847838986 0x1e0e3c1882e9047) (w 0x1e0a473c8fd0d81 0x183a3c1c81f0bda 0x26be47e87751422 0x11644eac0e51049)) (q (w 0x1e0c2f6879495d3 0xe2c2554783903e 0x2af41d38a98903f 0x130c3c18a99898a) (w 0x1dfe1d7877e8987 0x177a3c1c43515b9 0x127a56ec5db086e 0xddc49187110f16)))) (q (q (q (w 0x2c56092820a8f17 0x16da59fcaa708cd 0x2d449b4b4384ba 0xca426a85dd0882) (w 0x2db614b827c926f 0x24de19485f3126d 0x20143498b150c81 0xcb410f83a50dae)) (q (w 0x126c250804b066a 0xefc1de85750af6 0x248c4a887430e22 0x1fcc4148833164e) (w 0x8d42d64b1586ee 0x2d4c5b8c62916df 0x2cca5bac3db16e7 0xcd4024864b023a))) (q (q (w 0xefc1de84a10e4e 0x2c544a887110372 0x1fcc4148b271246 0x20dc2e0882b06ee) (w 0x13fc41684290a36 0x10dc4178b7509aa 0x24dc1fb8411081a 0x1d6c261832909aa)) (q (w 0x103457a882e823b 0x24de4158ac309da 0x2cce5b38b591599 0x2dd6208840d1599) (w 0x2dd4599cb3309fd 0x1d6c26a811d126e 0x16da08ec3290986 0x2dd61ee893791ba))))))) (q (q (q (q (q (q (w 0x1c0a5bbc32b1225 0xcb43674b798bde 0x274c2db4b7b866a 0x2d2e2808b4a96fb) (w 0xc425bfc64d0e51 0x193437e4b8191ce 0x3c00489cc9707 0xfdc2ee4b85801a)) (q (w 0x6ec2994b8784ce 0x2e2e16786a09713 0x23c25c6c0db02d1 0xbbc55e816b11ba) (w 0xebc1f0862b1072 0x2e3e08e84d907c6 0x273255dc2671575 0xfdc2544b91869e))) (q (q (w 0x105c5614b938236 0x13141d383cf094e 0x47608e8b8f0ef2 0x1d6c5b98b790f29) (w 0x47419485f309aa 0x47608e877f0986 0x1724261c9e10ddd 0x1de619583bc8eb7)) (q (w 0x1e023bfc6cb0619 0x1c44399478187fa 0xddc19985230936 0x2e56473830c971f) (w 0x13fa5cbc2731049 0x10dc3144b99830e 0xd24553846a9737 0x2e7e4898834973b)))) (q (q (q (w 0x11625d0c96f09fd 0x16342d94ba381ca 0x1242504ba58c4a 0xcb45764ba7877e) (w 0x17842e44ba9866a 0x1ce25d6c5011757 0x193439d4baf8dae 0x2ece50185c89763)) (q (w 0x2d2e2e48b4b0c15 0x2e5631482ef1729 0x183a5dac59b1675 0x1b2c3ba830d1472) (w 0xb4457487091326 0xff45a2818b0f6e 0x1b5c3a6470982d6 0x20b44b78b3e95d3))) (q (q (w 0x47441d896f0e12 0x19f439b854a8e13 0x2ede5bf8504968b 0x5ac38484371729) (w 0xca40c587b705a2 0xb445ca470992de 0x20f43848ba0972b 0x2cdc05c89cc8e13)) (q (w 0x12a402e8ba188ce 0x2eee2058bb9894e 0x2e7a5decb97104d 0x2a325cfc32b0666) (w 0x2efe4b784a912de 0x10dc0c58b950f6d 0x13fc0b58329177e 0x1c24417883d12de))))) (q (q (q (q (w 0x23741688a348e13 0x62c0c687b716c2 0xf6c41c84ff02d6 0x20d251ac4ed1056) (w 0x20ac5668a35173a 0x2b0a51ac82f09da 0x3d44e64b959776 0x2ccc41a4a439486)) (q (w 0x23d436389d316c2 0x1e5c0c587b705a2 0x2e541ed83dd1072 0x2cce27f816b146a) (w 0x274c5ba858d0c49 0x20e416888f50d8e 0x6341ed87b70f2e 0x10dc2058ac30316))) (q (q (w 0x28d427f816b1666 0x20f44b783290e12 0x28d614e8b848e13 0x185c31286290b46) (w 0x25bc599c5f915ca 0x2dba5b0c3290e12 0x17e431286291642 0x2d84194870912de)) (q (w 0x2d865b8862492df 0x17e43124b718bf2 0x2e561b784a696eb 0xfdc2334b9d87ee) (w 0xc4451885b8977f 0x237441187b69463 0x2f06152862a9047 0x126a5e1c2a50bfd)))) (q (q (q (w 0x2cc06b4b07960e 0x2d2a5e2c15702a6 0x2c7c4b589e10eee 0x18945e1862a9697) (w 0x18a41fa8b6e9787 0xca42f984b116be 0x2f1e41d890316df 0xefc19a804b15fd)) (q (w 0xddc58a857b11be 0x1e1c39f87f31066 0x2d9258ac9230de6 0x6e458a88370a16) (w 0x151425986d70e4e 0x1ddc4a5860b09ea 0x20cc416896b1246 0x20ac41d883d1052))) (q (q (w 0x1b7419f4b658a36 0xefc2a2801d0d06 0x1ddc379860b11be 0x20cc259896b1246) (w 0x146c1cf88391052 0xddc221883d163e 0xc742034bc9905e 0x193437086fd067e)) (q (w 0x127c00e8049015a 0x26b438688df0936 0x2f2427a85090e36 0x20e43f9882906ee) (w 0x2c7c28d882f178e 0x2e42203c443107a 0x106c2c08913071a 0x20dc1fa85f70a16)))))) (q (q (q (q (q (w 0x20f458f8b65080e 0x2f1c1cf88391076 0x2d7a203c82b105e 0x248c4a584f5075e) (w 0x2c7e1fb84628a13 0x16025b2c49b0656 0x17842844b918752 0xc3a203cbc7080e)) (q (w 0x16fc12383e513de 0x12c431582ef0a13 0x18cc36584f50b4e 0x115a5e3c9231296) (w 0xfdc36b81b90662 0x191c2ec81ab0d0a 0x15d410085010596 0x2d7c2c688270af2))) (q (q (w 0x1fcc4148833096a 0x10a42f984f51076 0x14dc0f08bc70652 0x1ddc39f894b0c16) (w 0x1e1c49189011322 0x20ac41b837712d6 0x160a100c83b105e 0x1f5c2e882fd0422)) (q (w 0x12c425b8b5f0c56 0x174437588348663 0xfd441e85010a16 0x1dcc59d46eb8bee) (w 0x8041fa86eb0ee7 0x20ec417882b107a 0x4945bd4201905a 0x99c1fb82e908ae)))) (q (q (q (w 0x8242808add0bb2 0xbbc2bc85750652 0x18a42c685a7104e 0x12c425a843316be) (w 0x17843f988291066 0x87c2cc4b7b86ee 0x13d25e3c57b0aea 0x264439f894b16f6)) (q (w 0x25ac3c389230cb2 0x2e4459d4b7b8c66 0x20dc1fa86eb1476 0x20b410085e116f6) (w 0x80641d882f1056 0x1b243cb894b1211 0x2e142aa850907ca 0x18ac2fa82ef05fa))) (q (q (w 0x1f5c25885a716be 0xb443bf4509896e 0x15d43db874702fa 0x1634177850101a6) (w 0x2d7c31485d90882 0x142419485f3081a 0x142625884b70fae 0x1bae2d383ad0c49)) (q (w 0x26b43868b650779 0x1602484c4f50e36 0x2d7c19885d1071a 0xe364d7883c8663) (w 0xddc2068509102d 0x28ec2d388370652 0x242240bc4b116be 0x10342fb883706ee))))) (q (q (q (q (w 0x178440b86eb0652 0x20f42038201071a 0x80641d882f1056 0xccc41a850b173d) (w 0xe362fb83f708ae 0x1932203ca331695 0x128402786eb814a 0x193240bc3770af2)) (q (w 0x173c0538aed174e 0x101c2c688170a0a 0x12cc36b86d90e4e 0xcb419a84b1096a) (w 0x115c22c84f50666 0x1c3c39f86f31296 0x1e1c491899113c2 0x1fcc414883312d6))) (q (q (w 0x101e41683fd1056 0xcd425a88170db1 0x115c22c849b065a 0x1e1c4c8870f0e7e) (w 0x20dc214837712d6 0x16342d3859b0652 0x24263f988291066 0xae41688b1908b1)) (q (w 0x10fc4b589011322 0x12c45af8bc31466 0x20f41fe89090b82 0x2baa484c8311056) (w 0x24244814aeb86ee 0x20f4418882d080e 0x242600e833e880f 0xbaa58cc3bf11be)))) (q (q (q (w 0x6ac41382ef0432 0x20cc2f085e50c52 0x17225a5c4b10fe6 0x124c2828b4b091e) (w 0x1b743938b1906ee 0x151c2a286830dae 0x20cc2d985b70a72 0x196425984b51052)) (q (w 0x1bcc4b589e10c66 0x2d2e47e87531246 0x16345bdca33135d 0x12c4221883d1696) (w 0x14dc0dd852e973f 0x209c13986111266 0x20d45d3c8251422 0xddc2c685750a06))) (q (q (w 0x2f262e0856b0a22 0x2dee2588b7b1079 0x2dec2cd8bc9106d 0x1e1c35787770e7e) (w 0x20e441e863312d6 0x101c4158831173e 0x182c0f0854a880f 0x1ddc28185c31202)) (q (w 0x2ef42e74b7b92d6 0x2f26508883c973f 0x101e41884071205 0x20dc1bb85030ae9) (w 0x8025e5c58d0b36 0x8064178831080e 0x101e31582ef121d 0x2422487c4b1107a))))))))) (q (q (q (q (q (q (q (q (w 0x15d41df83bd0a06 0x20e42cd883706ee 0x1bcc487858d1696 0x1e1c49186cb0e7e) (w 0x1a0c36e883d0c66 0x20a441984b509e6 0x20f42408477090a 0x7432686e0921f)) (q (w 0x2c64201804f1697 0x15e424f88df077e 0x1cfc387837715d6 0x2f3649186f30f0e) (w 0x2c6420180491695 0x126c24f88df077e 0x2f3e07984669697 0x2f4e2e48bd187ee))) (q (q (w 0xdc436b87270a0a 0x181429c8bcd1696 0x1fcc41488330b66 0x1edc2408477090a) (w 0x1c3c4b589e10912 0x1d4c49186f30f0e 0x13841944bcd91fa 0x2f5e3158bd589be)) (q (w 0xf0408d807502d1 0x11ac1fb832b093a 0x2baa5ecc0f3179e 0x2f7641b8bdb97a2) (w 0x12243db8bd91055 0x248c37987870e1e 0x2f862708b3a97bf 0x2f7a5f1c5010b9d)))) (q (q (q (w 0x275c417882b121e 0xfd45ee4be5907a 0x2f625eec4890f6e 0x1e1c491870f0de6) (w 0x20ba5f3c7b717b3 0x2f7e41e89d717be 0x2c6446f851d0b65 0x1cfc37987530aea)) (q (w 0x2fa63c3892311fa 0x16341fa883706ee 0x17da5f5c477090a 0xcc641d8b6f0662) (w 0x164418682cb0355 0xddc3198be90d96 0x2e140e98331106e 0x18ac2fa82ef05fa))) (q (q (w 0x1fcc41c8beb16be 0x13cc258883b08ee 0x1a0c36e84b70fae 0x20a441984b50dae) (w 0x2d52198c4850902 0x101a5aac5f3081a 0xca447384b10b4e 0x12dc3eb833116aa)) (q (w 0x20ec5ef84b109e6 0x275c24487b717ca 0x20ac41e88310402 0x193c3a74201905e) (w 0x101e48188308663 0x2dbe130825f1709 0x2f7e5af85e1135d 0x242257dcafb0941))))) (q (q (q (q (w 0x1a0c1df83bd0dba 0x5f43db4be5890a 0x2fbe0be830c97db 0x24041fe848f17c9) (w 0x14142f282cb0b92 0x95c36b87270356 0x16dc29c85470a8a 0x278449186f30b66)) (q (w 0x12d459389d312d6 0xedc1004bf18966 0x24c25f9c48d09e2 0x1f5c3db818f11ba) (w 0x13e427d84b70912 0x2c7c2e4493182d6 0x181441a8505068a 0x236c11185b90a72))) (q (q (w 0x1b3436b874b0e4e 0x2fd61ab88291066 0x2fd41b88b6511bd 0x2f6c41e89d70902) (w 0x25ac4f087110de6 0x252c47e893117e6 0x2f3424487b71246 0x2c9c4e9890313ae)) (q (w 0x2f364878b65907a 0x17045e1858d17e1 0x252c4988bf3064a 0x2d9425888fd1246) (w 0x20cc41487f3107a 0x2fd60ea81aa97e3 0x23ec29285b90bca 0x2c642c885390a06)))) (q (q (q (w 0x25ac3bb8a7d17d2 0x1baa58ccb2713a6 0xff422c84a10092 0x237c1df801d1632) (w 0x1b745e68bf106ee 0x12cc34186d70db2 0x2fcc1ab8b65096a 0x1c1c388894b1262)) (q (w 0x20cc49188fd0de6 0x1bae41e87f31052 0x11ac23180bd0849 0x143c5b2c3451633) (w 0x166c19183251676 0x17044eb84f10402 0x2f3641b8839076e 0x14b25f4c16b09f1))) (q (q (w 0x2f325f8c3450aa6 0x12243db8be917b6 0x252c375848d13ae 0x252c27a883d1246) (w 0xc945b24bcd9246 0x2fa628085ca96cb 0x2f325f9c02d03a1 0x5ac27d490f921e)) (q (w 0x20d45f88bf78402 0xedc2cd8bcb0a22 0x252c2e0848d09e2 0xc945e14bcb9246) (w 0x13c40b5820117f3 0x12345e583b709f6 0x2f2e491894b0b82 0x16342cd8817106d)))))) (q (q (q (q (q (w 0x2fda40bc7f31052 0xcb436c881717f2 0xff422c8457066a 0x252c39f8bcb105a) (w 0x248c3c387070e22 0x13c41db88291066 0x12d425885c1091a 0x1bac41c8bcd0966)) (q (w 0xd1429646eb921e 0x20d4487c50b102f 0x20dc2d985370a72 0x2f745938bdb13a6) (w 0x2f2e24487b70b1a 0xcac5e6c0f308d5 0x20dc280850b0e42 0x8041918b3b17b6))) (q (q (w 0x2f6c4a58931106e 0x13c41db892311fa 0x2f2c24487b7091a 0x1bac41d89d71072) (w 0xc8c59d4bcb907a 0x2fde1bb883697bb 0x2f325fcc50b17e1 0xf944f74bfb86c6)) (q (w 0x2ff62fb840d0652 0x2ff25ffc3690b7d 0x248c4a584f917f6 0x1edc5ed88371076) (w 0x1bac4eb8bcb0912 0x2fe41fa4bcb907a 0xefc48483bc97b7 0x2f2e5e589029213)))) (q (q (q (w 0xcd422e80190785 0x2ff647b883697f3 0x20d45f2834506ee 0x274c2d985370a72) (w 0x2fac4918b270de6 0x121434186dd08ee 0x12cc25a88291066 0x3cc0b44beb8b1a)) (q (w 0x2f44250811b0306 0x1c3c37983bf00ea 0x20dc1bb87871246 0x1f5c5f588390b36) (w 0x2fae24487b7096e 0x9e2600c50b0b01 0x86417582e7024a 0xc3c16582c30356))) (q (q (w 0x18cc3658659061a 0xbec4138b8503a6 0x2fac31582ef05fa 0x12dc3eb84b10fe6) (w 0x1bac41d89d709e6 0x121419086a30dae 0x12d44148833107a 0xfd213ccbcb0966)) (q (w 0x24241bb8837121e 0x14dc2a286830dba 0x20a4419858d0b66 0x237a351c8350886) (w 0x2cec1b7832316ee 0x2fdc1db850b0b02 0x20f441a86a31212 0x1b7441c8443091a))))) (q (q (q (q (w 0x1a8e41488330d06 0xa4630882910bd1 0x1db4351853911f6 0x24c410083570642) (w 0x1ddc379894b13a6 0x25ac4918b2711fa 0xedc41488331072 0x12d424684f1107a)) (q (w 0x1bac41d8bcb0966 0x10342ec420184f2 0x14045f885088d47 0x2f6c41b83770aea) (w 0x1e1c39f8bdf0b1a 0x9e4375883b107a 0x1a8a284cbcb0402 0xa4430546a38be6))) (q (q (w 0xa4428e83bc8523 0xca41ab83210eda 0x14341bb85750d46 0x16342cd85a7106e) (w 0x12d441d88291066 0x1cfc4b587770966 0x20d449186f30f0e 0x17845e489008a3b)) (q (w 0x804284851d16be 0x9e43758bcb107a 0x115c24788de8403 0x6e458a8bfc8a13) (w 0x1b5c393883b106a 0x14dc19988291066 0xcb4190876d0522 0x1ddc37985090656)))) (q (q (q (w 0x20cc4b589231322 0x20b425984b51052 0x1bac5e582790402 0x15e441b4201907a) (w 0x14ca13cc58d0b36 0x169c57a451d868a 0x243e1db86eb8b36 0x76400a82ad0395)) (q (w 0xd841e085270c22 0x20cc34583210a7e 0x563bb8a7d1052 0xfdc258890f105d) (w 0xccc4b5899108ae 0x7661d083bc8397 0xc9c2df8b6f07e1 0x182c29b8bc3064a))) (q (q (w 0x18ac31285e1054a 0x6432642ad907a 0xd861e083bd009a 0x102429fc5c10559) (w 0x72c0ec80150df2 0x115c22e842b0152 0x248c4c887770de6 0x20f41db833312d6)) (q (w 0x20b4258820109e2 0x17a4480401593ae 0xa442a581a903c2 0x1a0c36b87370ede) (w 0x20920d4c96b0eee 0x27fc2e684590556 0x243a0e5c5e30856 0x6a41ab83290822))))))) (q (q (q (q (q (q (w 0x169c2d788291066 0x39c412468b9076 0x15d41bd864b0df3 0x14b42a585010e72) (w 0x154c010832b03c2 0x116422b89010c16 0xc7421584330652 0x1fcc414868b0852)) (q (w 0x264441a85af0962 0x1e1c39f896b0eee 0x166c41b85a70b1a 0x11742008360863b) (w 0x1c5c366832d08ae 0x72c1bdc4c10e26 0x1fcc4148833063a 0x1ddc4f08991105e))) (q (q (w 0x13ec0bb86f312d6 0xa420e5c9231296 0x1a14296876b0a6e 0xa4628088350372) (w 0xc762008bb116f5 0x36c2a5c12f02d1 0x12c148831d08b2 0x9e42ba832b00ea)) (q (w 0xe840ec83bf17f2 0x1f5c0e5831b063e 0x20a42cd883702ee 0x26442d7882f0fe6) (w 0x1e1c39f896b0eee 0x13ec0b5858d0de6 0x1bf20e5c9231296 0x1174054840906c2)))) (q (q (q (w 0x2e542ba427988ae 0xfdc57e850b106e 0x1e1c39f896b0eee 0xc76195883b105e) (w 0x20b410081cb1079 0x9e20e5c01513ae 0x1d42a5431f865a 0x6a2204c0db02d6)) (q (w 0x1bcc18f85af1066 0x1fcc4b589911246 0xc7422c41a99052 0xefc19584090522) (w 0xe840ec87d709f6 0x20bc0d484bf074a 0x1ddc4c888350962 0x248c4a586f312d6))) (q (q (w 0x13c441e83b70a7e 0x275c41684b10402 0x72c4b58777002a 0x14cc0f38b848353) (w 0x14dc2df82fd05f6 0x115c305862b0656 0x12f421584330fae 0x26443bb81cb0352)) (q (w 0x20b4258883d12d6 0x5600a883513ae 0x16fa0d4c3950955 0x2f44e641cb845a) (w 0x10ae18385b6863b 0x5dc1bd853f874a 0x152e3f988291066 0x20a4419817706f5))))) (q (q (q (q (w 0xbec5c2437b8fe6 0x11642e2899e8d17 0xe843eb83bf0812 0x152c480837b097e) (w 0x264431986af105e 0x2c9c4e986f312d6 0x1c5e491894b09f6 0x3fc15c81170f6d)) (q (w 0xdb422c861101b6 0x2bf429683f70a6e 0x9e4285832b071a 0x1fcc41487171076) (w 0x1bcc4b587771322 0x248c4a584fb02d6 0x20b44eb80151072 0x116207fc201107a))) (q (q (w 0xefc2ba84090b86 0x12fc1d283a10fae 0x20bc2a5890106f6 0x1e1c39f896b1322) (w 0x13ec59389d30de6 0x13021bdc9231296 0x15d21c6c6cd0e26 0xe341d283a10522)) (q (w 0xa46414883302ee 0xa42204c3f70bb1 0xdec18f82790656 0x20a441a80ff106e) (w 0x25ac3bb89910fe6 0x13ec37987870e7e 0x5441c89231296 0x80441e882d13ae)))) (q (q (q (w 0x115c2e1827881ff 0x146c19988fb0e42 0x20f43f9882901fe 0x26444eb882d0402) (w 0x248c379896b0eee 0x26ba00ac0151072 0x20f44eb80150866 0x17240578404802b)) (q (w 0x1c9c28240ff8b96 0x12a41ca8ba084f3 0xe242c04291894e 0x2eec5e1431f8b3a) (w 0x4cc4e6437b8b36 0x4ce25384ab0832 0xf041de804d0705 0xe340bb84fa8a97))) (q (q (w 0x17242ba85e306e6 0xd5c5f888350a06 0x2bd41fb840b0652 0x166c2d388370a22) (w 0x20a441982ad0b1a 0x12c4278883d076e 0x25ac3bb89e1002a 0x248c4a587870e7e)) (q (w 0xab62e08201105e 0x15140bb853f0719 0x20a441989010c16 0x2c9c4e9896b0eee) (w 0xd5e491894b09f6 0x6ac29c86d11211 0x5dc1c683a104ae 0x16cc2db85470a8a)))))) (q (q (q (q (q (w 0xd5c2f28a330b1a 0x12c43f988291066 0x13ec59389d30de6 0x10aa1abc9231296) (w 0x10a44ff8bc30b1a 0xab441c84fb06ae 0x110c258883d0b82 0x252c4b58777002a)) (q (w 0x80459389d31246 0xcac3ac846c855b 0x12a41b7805d077a 0xab441d8417094e) (w 0x5425889230de6 0x24a2156c201105e 0xe5419489cd068a 0x2fc419443578712))) (q (q (w 0xdec5e185110b4e 0x152c000833e8857 0x2f9436e86e70706 0x120424286830d9a) (w 0xcac49481328003 0x425f81d90fae 0x15ac148841906ae 0x1edc22188291066)) (q (w 0x20bc41a8bbb0912 0xd3c4c340018962 0xdbc25580f308d6 0x12c4414883317ca) (w 0x12243db84810886 0x76641a89230de6 0x1a440d5826d0415 0x1b4402582190b9a)))) (q (q (q (w 0xfdc30285470dba 0x16dc1df89090af2 0xe941d08af50b66 0x441b81d9073e) (w 0x20d45dd842b1072 0x110c1db87f31066 0x1cfc4b589e1090a 0x274c49186f30f0e)) (q (w 0x170441e82ad164e 0x80441784b1002a 0x16e41d2872e8003 0x82e29c81d98b66) (w 0x160c11483950421 0x20e42cd862b0b02 0x20a4419856b0416 0x146c28784b1107a))) (q (q (w 0xe0e195846a867f 0x172430280f30a46 0x2f0c2d38af507ee 0x140c2e0883d1776) (w 0xe842ba453f906e 0x14fc417459d874a 0x14fe4b589e114fa 0x16cc2dc859117e9)) (q (w 0x1814292853f1072 0x201437b80ff0bca 0x20dc281859d0dae 0x1cfc4e98001067e) (w 0x1e1c5938a7d13c2 0x20a441985c112d6 0x110c25883b70fe6 0x1214100882f002a))))) (q (q (q (q (w 0xab424487b70902 0x105c5dc4001907a 0xab4000883a855b 0x80441784b1002a) (w 0x1f5a00ac9030003 0x193c39d433f82ee 0x170e1a284628a7f 0x1a46186894d09ed)) (q (w 0x742368c3451799 0x2ffc494853303ce 0xdec4cd83450aa6 0x8a4108437b8b36) (w 0x290c23246f78c56 0x1bde37b899b06c6 0x1bdc20584a31785 0x143c2c08583072a))) (q (q (w 0x10aa1bdc59b06f6 0x10ae5f8899b1776 0x172c07f80af1705 0x11c30281c90b92) (w 0x273441285230a52 0x2d3c2318b370656 0x120423b87f31052 0xdcc2c985748def)) (q (w 0x193432086d90c8e 0x273413a81c1008e 0xcdc23580f5104a 0x179429185250656) (w 0x10642e485cf0c0a 0x20a441986f707ee 0x20bc24084850fe6 0x20d428184890f6e)))) (q (q (q (w 0x278439f842b0def 0x14444b5878714fa 0x275c41d837b106e 0x20f400a84890f6e) (w 0x2f3a1bdc201105e 0x275c1bd842b882e 0x12243db8201105e 0x266a1bdc83d002a)) (q (w 0x118c1488713868a 0xca429b88168523 0x16042c685a10b66 0x2f0c368899a8e2f) (w 0x172430285b30b1a 0x102c1ab87170a02 0x1edc14883f70832 0x275c41d883d0912))) (q (q (w 0x237c3ac83828523 0x16342c0836f072a 0x20d428785390b66 0x80441789d70522) (w 0x25ac4f0883d002a 0x248c59389d30de6 0xcfa148c37b1072 0x237c4cd836f0266)) (q (w 0x2f34195834f068a 0x1edc100882f13ae 0x13e437980150912 0x20f400089231296) (w 0x20ec14888370dee 0x20f400a820113ae 0x1cfc4b589e114fa 0x20bc4eb842b0f0e)))))))) (q (q (q (q (q (q (q (w 0x5424487b70402 0xa6c13e4001907a 0x4bc0438168802b 0x1edc3eb879701e2) (w 0x5ac0be817702fe 0x14d41b2852e8267 0xa4609782fe8403 0x142c60083a91675)) (q (w 0xdee1a7846a86af 0xc42215c5d10c4d 0x3bc4e646d18d82 0x33406240f581ea) (w 0x10ae2158b3a818b 0x1bde25580c10845 0xc9c2628389167a 0x455a8830898b))) (q (q (w 0x45a64717864a 0x1cbc38b87088e5f 0xb9a384c0011062 0x27543db456f8ade) (w 0x1cbe25884fe8e2f 0x25ba3b5c33308ad 0x2c6247dc3e707c2 0x1732484c32506c6)) (q (w 0x2424416490f87ee 0x131c3eb882f0f02 0x13fc258897109ba 0x1e0641d80011062) (w 0x24da498c5a71785 0x12aa49bcb2713a6 0x2c060899f8736 0x208a4d7caf50846)))) (q (q (q (w 0x18cc365818b031a 0x441887091072 0x1e063c0816b107a 0x20d2411c25d0b71) (w 0x1e2c41b88f70e4a 0x20f41b483e906c6 0x20bc26e87d70962 0x1e0408e84ff098e)) (q (w 0x2c9c4e980011062 0x362392c7091072 0x2c608b81190162 0x1e2e4808a390619) (w 0x23742c68abf061d 0x1e0408e83e9126e 0x20e431986cb02d6 0x441887250e12))) (q (q (w 0xc3417a88268e13 0x20f40c587b705a2 0x1b2c26e87d702d6 0x20c439287090c66) (w 0x3c418e40018002 0xe541df807502d2 0x4bc25484ab06de 0x5dc0be87d70f6e)) (q (w 0xc76593895102d6 0xca232bc6571245 0x1852268c4d1099a 0x3e41bd47098bc2) (w 0x1e0607c846a8e4b 0xe5458189cd068e 0x27fe258865693ab 0x1734521c5571555))))) (q (q (q (q (w 0x12a456d83f70652 0xba417a87d695fb 0x2ccc57e811b025e 0x25ac3c389e112b6) (w 0x4413882504e6 0x2ffc123830e95fb 0x17e417783890652 0x166c51d862b0b02)) (q (w 0x152c3728804962b 0x2d7423a83330742 0x10644ea4b3d885e 0x275625484ab15b6) (w 0x209413982f505d1 0x9dc2e64b4d904e 0x13437385e10006 0x237c1e0854b0caa))) (q (q (w 0x11ac1fb832b068e 0x3e459b84bf104e 0x261c09780130fae 0x13ec59e882d13aa) (w 0x252c3658b1509f2 0x248c31989e112a2 0x20d4287896b164e 0x1fcc414883315fa)) (q (w 0x15ac417883b076e 0xc76417831d0002 0x248c4a5817709f1 0x12c426987d70a97) (w 0xc764178831063a 0x74257ecbaf0a99 0x169c31240318062 0xfdc1b78a08962b)))) (q (q (q (w 0x14b2504c4a90956 0x172a018c52f0062 0x18ac2f082ef0ade 0x20e42d9858d0c4a) (w 0x209c01885370aa2 0x256c4e98bbd165a 0x25ac3c38b2713c2 0x1f5a2b7c0011076)) (q (w 0x282408d812f169a 0x1e1c4f0895b0e7e 0x15bc41a850312d6 0x20bc41b85111076) (w 0xfac268456f863a 0x2d3e5968030967b 0xd142354b5f8aae 0x2d7e5af800096df))) (q (q (w 0xbd40bb85e11329 0x27845de88270b96 0x140c31986cb12d6 0x134c3eb8b5f106a) (w 0x20dc288856f1336 0x20c441d8001063a 0x16c108431d905e 0x26562ab852c8adf)) (q (w 0x2e1240bc557102d 0x17ec30d822d03de 0x28ec2a8862b0b7e 0x2eb43094b5f8b36) (w 0x1bde37b84a696ef 0x2dee2d189d90c55 0x186c2fd82d51709 0x1edc0ec85370c26)))))) (q (q (q (q (q (w 0x13ec217847908ea 0x2e0e414883309f2 0x15be5bd856f0b15 0xd7457ec1df15f9) (w 0x12a25cac5b30b6e 0x2afc1864bad8262 0x2ec60f481d0957f 0x2ee62358531005a)) (q (w 0x12aa5dec3891619 0xdbc37b456f8ade 0xccc4b783bd064a 0x16225e4c82d098a) (w 0xbfc1bd82290a1e 0xe24262898702b2 0x189431585fb0282 0x427f85a115b6))) (q (q (w 0x50618e882f098e 0x186c0c581e905ad 0x189441a85fb15de 0x24dc379858d1792) (w 0x23ec41c84ff1246 0x5044b783e906d2 0xc744178001098e 0x24d40ac89d4898b)) (q (w 0xedc0a0896f098a 0xc7441784c709fe 0xc7454c882e8283 0x25ac4f085c8898b) (w 0x2ee441a8503126f 0x26bc309861b0bc2 0xc941b4836307ee 0x1444262896f15ea)))) (q (q (q (w 0xedc2638141106e 0x20bc18e80011076 0xcd41b0845e8283 0x14142e780ab15da) (w 0x1b641fe87f30a36 0x20cc1b886d70e4e 0x14dc293431d9052 0x261e5968b84898b)) (q (w 0x2e14583822715ed 0x17842fd81ef0a02 0x16fc258861b169e 0x166c5af85510e06) (w 0xbf431549d587fa 0x2c1a57bc5a31533 0x89c280858706de 0x7bc1d68b851676))) (q (q (w 0x12c430d85e10bf6 0x2d7c2a887030b7e 0x2d7e1fe848d0b36 0x1c9c30985051755) (w 0xcb40ec86d70a6e 0x2bdc5c184f30a12 0x12d425984b70fae 0x15ac41488330962)) (q (w 0x2d7c41c83fd0a36 0x11bc18e4509876e 0x240c24e849b08ea 0x1c1c38889e10a12) (w 0x25ac38d87530de6 0x41fe88fd1246 0x20c42b5883b0282 0x2e142808b2c863b))))) (q (q (q (q (w 0x14262f085fb0b92 0x1a2e3148ae50d15 0xca436085a1157d 0x14cc0be834511fa) (w 0xae416a81e90f6e 0x17ec5c285590c36 0x2ccc3eb8af70d16 0x184a55fc4b1096e)) (q (w 0x5f45f34b5f8bf2 0x23f438d84f902d6 0x50418e882d157e 0xd8218ec8310002) (w 0x117c23a86d90df2 0x20cc1fe833308ae 0x12cc25a87f31052 0x2afe0f7861a8df3))) (q (q (w 0x2eae2cd855d0b7e 0x6ac1448a210b95 0x1edc0be8257061a 0x14dc30d82b905aa) (w 0x16dc2d988250dae 0x20a4419858d0a76 0x2eac41c81d30fe6 0x1a3c10682ea8a77)) (q (w 0x237c3a483790926 0x7642d9832f11b6 0xae412b861b0a6e 0x20a4419830d061e) (w 0x45a0ecc4b3096a 0x1e5c07982d5007a 0x5ac0be817f0f6e 0x18ac41382ef03b2)))) (q (q (q (w 0x2e145d588390a76 0x20b434585e10bf6 0x12dc3eb8af70df2 0x15ac25884b50966) (w 0x1d4c36080011062 0x248c38386f311fa 0x256c4b589e112aa 0x20d441d81410f0e)) (q (w 0xd8436c41d9863a 0x11d423780a506e2 0x240c24e849b08be 0x20a441983fd0666) (w 0x1c4438386f30fe6 0x83641d81411246 0x1dca29dc5fb1709 0xb545f6468b8b36))) (q (q (w 0x186c2fd8b850df3 0x168c2d985370c26 0x121c5744a218b1a 0x1edc1cf88db0906) (w 0x16cc5ec83290446 0x20cc29b85610b72 0x240c00087531052 0x23f438d84f902d6)) (q (w 0x1be430d4ae98282 0x1c6c27c8b8515d2 0x42fd85f911fa 0x143c5ee85648df3) (w 0x1f5c5f08af695d3 0x28842b586f90a96 0x1a2c41c871b09f2 0x20b41db848d0a1e))))))) (q (q (q (q (q (w 0x23f43a981d9041a 0x20c418e88350282 0x2b94574420d8002 0x13e4510820d0c26) (w 0x1d4c0ec868b1072 0xc7428788fd0e36 0x123400083b71062 0xc9c4b741d98282)) (q (w 0x143c2c0420d864a 0x8a42808582863b 0x18942f085090b92 0x25bc4b885a10c56) (w 0x168c2808b3a8a97 0x184c2f085090b92 0x27842a583230aae 0x76424683b712d6))) (q (q (w 0x50441d83fd0002 0x185c16987168a13 0x15845c2454b8bf6 0x1be62d085a312de) (w 0x17842e682af1049 0x2ba61b78588855f 0x12c45c2849b127a 0x1be4157862515ca)) (q (w 0x14dc29383fd0a96 0x1be616a8716855f 0x1624091836f0941 0x2bdc11487d7104e) (w 0x2c722c4c5a30c56 0x2e142c484b109ba 0xff42a5861b0df2 0x29f44f0845f055e)))) (q (q (q (w 0x248c4b587070e22 0x142441a850f0666 0x76441d814107fa 0x1d4c41142af8002) (w 0x20e41f1879711fa 0x14dc1b288fb12de 0x8340a0848d1632 0x1426157882d03b2)) (q (w 0x18ac0b582ef0619 0x25bc4b885a1157a 0x23f436089090572 0x20b430d8141091a) (w 0x7642848001055e 0xbec17e8b8483b3 0x12dc3eb862b055f 0xd645a545098962))) (q (q (w 0x1424575890307fa 0x20e446f85b30b1a 0x20a428d85510ab2 0x20c41bb80010fe6) (w 0x1bcc47e87530a6e 0x76441b89230e22 0x19322a5c83b0282 0x209c57d82090806)) (q (w 0x20cc25a84b30db2 0x8262bd87f31052 0x20b41048b1f15d5 0xcac1998337065e) (w 0x152c41a85030a46 0x1c4453e89e10e7e 0x20ec491896b0f0e 0x5040ec883706ee))))) (w 0x2a5c5371062 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1116963082640941102),(1,14647012050793696149510),(4,98967590600839),(6,98967590600843),(7,98967590600851),(8,657604719695413264),(10,16443138194),(24,127558852821160),(27,3122240455364105195389349438561857214248787978),(88,64079857652130375701569672),(98,63475173277808086433841299),(103,7859141725702904266899),(122,968358042658750510),(127,916177787583101432530488442964),(142,133605763907630),(153,986362541938950177),(160,8928800644110813356078),(176,932356186828923031),(203,80273610948643),(208,91819019944070),(209,94018043199622),(210,98416089710726),(211,124804368777350),(212,1058466873409224843),(213,14905419600110310195234),(214,92918531571846),(215,95117554827398),(216,99515601338502),(220,194621209362531),(229,1085497268139172013),(230,10847144907794660253702),(231,10847144912192706764806),(232,11275657350),(236,8929282547962908106798),(242,128452205509049651562856456),(256,127008761258150),(259,2170465435547780508135207559380998),(260,276899940508696327518024208211173748053474071068131334),(261,500916914210005345403119199770224863281218),(262,123709353361454),(263,10994736881380184383498),(264,11544125578),(265,15704883371),(266,15704875146),(316,222108463186019),(317,2312442300355490579888528234397714),(318,12081062034),(319,16241819827),(320,133052988022930),(321,16241811602),(328,986392234323968155),(342,1094495670428688430),(343,103915124400174),(365,16644513944),(366,11806492698715896414225),(398,1090000867968205002),(399,1085496717980950733),(400,14794739153262386675778),(408,13466573562360965169186),(413,12027664488512367419398),(414,12027736546106405347334),(415,85768416903201),(427,73450951463264434129682638),(432,8296332500252447499213750187253778),(445,127008022642823),(447,12175256455500821782538),(448,12175328513094859710474),(449,14429634631),(454,247616118703174372530829410332),(506,1094505017351143470),(514,12470404365078758055954),(515,8264717857457403789358),(516,134156727894099),(533,601710194387003692096840892604),(609,3039567),(610,1612416766616059942),(616,121510733349021),(642,194620672491619),(643,194621209395299),(644,8707619860860862423086),(646,15705358563),(647,16242229475),(648,16242262243),(654,1044962121573015718),(669,1121531008933756974),(671,13318999609771288756258),(677,73148609278300105304825902),(678,13282196222757367775272),(679,13282196226605859799080),(691,9150670557827942449320),(695,1058470172011749578),(715,269902968788159846498022473772),(716,1639371844329504812),(718,1630361895557636173),(719,1035946125889749192),(722,136905507045596),(737,127008023134409),(756,1675403390463148084),(757,1675405039931916340),(763,1094503916161794094),(793,28992077918),(800,14351864145614343323654),(801,8486466158039661658246),(802,14499438098204019736582),(803,14315123789751604543522),(804,963869287847886934),(805,14942159955973048975366),(806,15089733908562725388294),(807,15089887040847405711394),(808,299616552599009877521965965362),(809,20106865613482366968483541180318138385),(810,1121530463741853896),(811,576514084926357536),(812,3547451),(813,123709354041495),(814,3318025),(815,3186959),(818,3481873),(819,3514641),(820,3547409),(821,3186967),(823,3318039),(824,3449113),(826,3416349),(829,3318049),(830,14499591230488700059682),(831,14647165183078376472610),(832,14794739135668052885538),(833,14499591248083033849922),(834,3187043),(835,16712097976),(836,3186983),(837,1085496717980942542),(838,3187015),(839,3186987),(840,316941969976585270537314828320),(842,2629935),(845,20335034462),(847,3547439),(848,282280554095039643588122443794),(849,133605831139541),(850,34155991790803598891679782),(852,136901547139241),(855,3547447),(856,3383611),(857,2580783),(861,963853888912826423),(863,80273610948709),(869,3547457),(870,14647165200672710262850),(871,2028448957264014187361744988487686),(872,1855553418979311648),(873,3318099),(874,3318109),(875,14942313105852063088706),(876,15052993570294320398402),(877,1035908187906162790),(879,1089951383434608754),(881,1080944184179867760),(882,3187019),(885,8892398117600668303566),(888,576512434652135494),(889,3514703),(891,8929215044004330766538),(893,702641815480746012),(895,4722789871818260496410),(897,136905574195431),(899,3514711),(900,136904768422005),(902,3383643),(903,3416411),(904,3514715),(905,1040453024656056519),(906,1116972981198831736),(908,1053922586415644778),(911,16712106041),(912,594280736814521845436060844078),(914,15503908999),(917,1914089222441615402),(918,3039591),(919,15100805213),(920,4462635249165255837419295248351370),(926,3023211),(927,3416427),(929,3481963),(936,1090000867430719627),(940,118207634554926),(941,1508769654561849426),(942,3023201),(943,11142315338119445266446),(944,3039535),(945,3039595),(949,103366958029716727928602703),(953,1062978719844090062),(955,3449209),(956,1504311683257589834),(958,122408203798455938494070850),(959,1950129011422593056),(960,14430027911),(961,133605831188693),(962,134156258123976),(963,27918336094),(964,4722911475605470642232),(965,792348120785633650647557931040),(966,23019389022),(967,136905573687442),(970,16644055086),(986,684627416971264024),(1002,100949254004975754705297487),(1018,11806492698166207709209),(1020,80273610948662),(1022,80273610948666),(1024,927821796849270862),(1026,14315123807345938333762),(1028,981864992377716826),(1030,1008886590141939808),(1031,810746350761476242),(1033,11806492700365767835677),(1035,1121523315976626377),(1037,73753441132045579415355603),(1039,990912328303329419),(1041,1657395039200673809),(1132,133605361377478),(1133,1639370194860736556),(1134,9664602161),(1135,1504255607157899334),(1136,196819561537603),(1137,196819561537571),(1138,113813011112078),(1139,21542994014),(1140,3383655),(1141,72543813782146313894576150),(1142,2941231),(1143,9150621011627119288416),(1144,576512433376854048),(1145,3088705),(1146,11806425166162566578193),(1147,1094503917638443206),(1148,3383599),(1150,27717009502),(1151,1117021357562339383),(1152,4722911482202540408888),(1153,576514084926357592),(1154,576514084926324768),(1155,3088743),(1156,133055538454729),(1157,3481959),(1158,1914086473058533414),(1159,1666447868389384242),(1160,1058466873409683663),(1161,9150666051479267770566),(1162,3383667),(1163,14228775057),(1164,129758144512043),(1165,11142297321521979711530),(1166,269902968788123804504984715298),(1167,11806492730052581908512),(1168,8855419025868775497821),(1169,28723642462),(1170,113813010628679),(1171,1080949679992578107),(1172,118210788794503),(1173,123159933796447),(1174,11142315338119512449038),(1175,111225898316026437010137136),(1176,9150675064175678095565),(1177,1396182408629731366),(1178,14430052502),(1179,4722888963654916227154),(1180,1085493968262193286),(1181,12416606354),(1182,16375980203),(1183,1445688469694529562),(1184,136905506832562),(1185,132506923581642),(1186,136905574195401),(1187,963850593868234838),(1188,968361891083747464),(1189,3514721),(1190,2892097),(1191,11843386209406458495008),(1192,3481935),(1193,2744623),(1194,3449143),(1195,316941969902793790644325449754),(1196,2842939),(1197,3416379),(1198,15033442362),(1199,123159933100122),(1200,86322065752122),(1201,2028448957264014187371642338213922),(1202,123709890977999),(1203,15101305039),(1204,15101190304),(1205,28186771550),(1206,15101231311),(1207,1013422079767216174),(1208,15101305032),(1209,120410416455834),(1210,119861130412127),(1211,1008926173097484383),(1212,3481903),(1213,1445681871819423758),(1214,123159932821562),(1215,8265105195616082903135),(1216,123159665295455),(1217,123159664386094),(1218,119861129502774),(1219,9187519004478174232622),(1220,3383607),(1221,4464634531777025081376),(1222,38687692510729859577937942),(1223,1445686270402805782),(1224,3449175),(1225,3383639),(1226,1121523315976511686),(1227,4722789847626051534862),(1228,136353803845689),(1229,14832853192),(1230,1117015867252219958),(1231,70730278001249820706291850),(1232,136354475016249),(1233,29319919527920163138961440),(1234,123159664386106),(1235,2580791),(1236,136905506963634),(1237,1094504467595583658),(1238,3383631),(1239,599233709292125307270466224332),(1240,16175079645),(1241,1121531013564801249),(1242,1896072624640409638),(1243,136353804197974),(1244,123709890101302),(1245,16712098024),(1246,9187528005075795230806),(1247,16644833409),(1248,990912328639307915),(1249,8929260079443331440723),(1250,126454307012669),(1251,133051376877629),(1252,13208413754460270542886),(1253,299615645461936823977917153327),(1254,80273610948654),(1255,121508115734677),(1256,118211795402899),(1257,3481969),(1258,5050916749441116304942525076660270),(1259,1117010361842343982),(1260,129206173802669),(1261,131956429463696),(1262,3383659),(1263,28714054462873773724016654),(1264,3449203),(1265,3039547),(1266,16644513965),(1267,101716705247376),(1268,1035947767102824487),(1269,255044362147287244147764895758),(1270,124524082331787358871683128),(1271,79171347136545),(1272,1855553419247812640),(1273,28714165183877209697525786),(1274,29319956259256182507708430),(1275,123159933730911),(1276,16616688732438838669006218255830958086),(1277,2028404384168011861222355525255174),(1278,13873000952519625441336),(1279,995365892903387168),(1280,13872496542762679066649),(1281,3416435),(1282,38687840053155602192662542),(1283,8265127718561686536288),(1284,916185044975410292786373419106),(1285,136349642858551),(1286,38687840102700145896063002),(1287,136347495784491),(1288,8120639534),(1289,1089994268951330911),(1290,123159127515190),(1291,9150593980132542062647),(1292,132505379922124),(1293,13208332681418425950255),(1294,31435871654542306642804758),(1295,129207784136843),(1296,7464543299920904193793791548047393),(1297,1058466322848465038),(1298,129207784038539),(1299,38687840089188797795008534),(1300,1058469072097337439),(1301,11806492734450561318944),(1302,113643749955255696299327544),(1303,132506923581610),(1304,4722875446805901213728),(1305,15839494261),(1306,851282045942693934),(1307,16376365117),(1308,14764908605),(1309,134156593750236),(1310,284754923200821343185275166746),(1311,13651108582383788974135),(1312,120410617757896),(1313,136904701452405),(1314,14765490293),(1315,995415928602222791),(1316,32644945066126123295129626),(1317,15839494325),(1318,31133455732197912253710374),(1319,11585073225236054728730),(1320,13355929156954310008879),(1321,2974007),(1322,1400678314561585194),(1323,8265069166818728394847),(1324,1103514963975757970),(1325,14765490285),(1326,14764843069),(1327,963858841211682832),(1328,35063092006408789468790858),(1329,1950091627960090666),(1330,1035951074228093023),(1331,134706013839548),(1332,1035951073422786655),(1333,113809252540462),(1334,136903963353276),(1335,16107307057),(1336,113643749955250747422998553),(1337,131951059410991),(1338,16712106089),(1339,118211393167510),(1340,118211393183894),(1341,1094495120404332698),(1342,3449191),(1343,1040449725315760270),(1344,1013430326440575130),(1345,123709890977992),(1346,118211594215559),(1347,932323744457015329),(1348,120410617782426),(1349,8043744266731232739423),(1350,15101296795),(1351,968389382498336903),(1352,128657491845258),(1353,14228750535),(1354,118211728728214),(1355,16926990832651539952484374),(1356,129757137445021),(1357,121510196510920),(1358,995413729310507158),(1359,113643749955257344492765209),(1360,66196621656208829318381718),(1361,14430126281),(1362,118211594543307),(1363,15101296791),(1364,3023159),(1365,16712007797),(1366,16711614569),(1367,16710967353),(1368,1117012568180719711),(1369,1013428127953846422),(1370,16175079636),(1371,119860592631862),(1372,981897978665754648),(1373,134156726853683),(1374,15101173920),(1375,136904768364713),(1376,963883579619401744),(1377,117661569376302),(1378,1080981572138434655),(1379,119861129502778),(1380,8043744272225300602907),(1381,1035947775424774239),(1382,119861129502766),(1383,981902376712265752),(1384,1080983771698561119),(1385,1053965471932301407),(1386,123159127515182),(1387,932353985255489675),(1388,133605361377430),(1389,129207314784410),(1390,133605831123122),(1391,1094498968963555482),(1392,134155519877308),(1393,136905573867689),(1394,16712106153),(1395,4722803383716721393696),(1396,1062978719843696715),(1397,38689574254288856049926223),(1398,2028466290842674116885172300431366),(1399,15503794342),(1400,1099011915513651410),(1401,134155184087213),(1402,8634067138824709456076),(1403,129207381631133),(1404,1080987619922919581),(1406,2434149150677748508063339809095729),(1407,2028466291749516060052333485178886),(1408,23287824478),(1409,64987548258139110620332170),(1410,1040449725517127830),(1411,287236849347507371761057022026),(1412,900821639964467334),(1413,262466865186225991416331452422),(1414,129207784546506),(1415,129207784562893),(1416,7302553858654636807934968194465862),(1417,15906537672),(1418,134156593627341),(1419,871548477747684348347361263641),(1420,1089990971021230278),(1421,4722789852024635015190),(1423,14430027859),(1424,136905574195437),(1425,4722789854223926706202),(1426,4722789853673566847002),(1427,28455207006),(1428,24764219486),(1429,1855545176132223073),(1430,136904701657257),(1431,15101296793),(1432,120410617782474),(1433,1121525514597212206),(1434,38690090763120168722120729),(1435,14430126215),(1436,4722803383716721393689),(1437,8707921672962785788108),(1438,1085489020929286289),(1439,123709823836370),(1440,70126220951341723301773511),(1441,1657395039200706577),(1442,2271889873848535090615370251567138),(1443,1013411633064902817),(1444,8560329705974331457736),(1446,1414193508000178202),(1447,136904768807138),(1448,74961296599084641446232110),(1449,134156258123989),(1450,8966108529952659054745),(1451,133606502310101),(1452,120960977617057),(1453,134156258074837),(1454,12322888965331752706122),(1455,16712007893),(1456,1099010266179010764),(1457,14228742344),(1458,1089998118048161993),(1459,127008023134415),(1460,118211795427475),(1461,12987016787982040104992),(1462,12685041810),(1463,127008023060630),(1464,9187559541275551768780),(1465,73753330487613782870368460),(1466,136905037152469),(1467,13651712138410866925650),(1468,1121529914053157077),(1469,129207381868717),(1470,1914100217960824880),(1471,13097485548602093813766),(1472,576512433108418592),(1473,4103816275477969599603269347666584246715531296),(1474,98967590600750),(1475,134156726722611),(1476,127558852591655),(1477,2454453842596057850413397265711122),(1478,87971266150423),(1479,17780534069267299817583672046115242063),(1480,1062978719844114637),(1481,120960976576539),(1482,500916914189722936403893545663245757022274),(1483,63225878437934),(1484,15101296797),(1485,120960574972092),(1486,120960976576587),(1487,1666395090623021102),(1488,968389379008577582),(1489,103366625961301253300871193),(1490,13577902637514178306152),(1491,7626953603621189602768035972317230),(1492,2028466291749552967052931537059858),(1493,136905372819625),(1494,990912328638898323),(1495,13318999627365622546498),(1496,12416508038),(1497,1878064824006230098),(1498,8892389113699881304268),(1499,262474119589653374185372729350),(1501,990912328974901294),(1502,129207784661197),(1503,14429634643),(1504,134706013896885),(1505,1117025764334338260),(1506,544757697290793403921059741836),(1507,110025605532102609328504906),(1510,14430027929),(1511,14430126233),(1512,14429659219),(1513,13651558972585377947746),(1514,14832697501),(1515,129755795390621),(1521,1666456664415027250),(1524,1666456664482406450),(1526,83569393647649),(1527,11806492721256757395481),(1528,1085494518957662409),(1529,11275657367),(1533,14430052505),(1535,132506990485680),(1536,1094504467595583690)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2398282,get4 s2398282 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2398282 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2bf22c4c5a9130d 0x237c2db85b306b6 0x20cc2c685891072 0x162628d86011052) (w 0x14c237cc7790a59 0x237c195850903d2 0x184c30d85fb0b12 0x172a284c4b3096a)) (q (w 0x209c30985e1172e 0x142441a85030b13 0x25ac3a986f313c2 0x144441d88fd1246) (w 0x5040ec883706ee 0x14262a580011062 0x144449186f30df1 0x5040ec883706ee))) (q (q (w 0xb9441346f98a96 0x15ec30985e10b96 0x1c444f0873f093e 0x140c491896b0f0e) (w 0x152c28486f9106a 0x20dc1bb883b0002 0x20b2284c14103b2 0x152e19583331632)) (q (w 0x25bc2dc83e311b9 0x20e447e87530a12 0x429b85510aae 0x40ec8511169e) (w 0x20d42a586f08df3 0xddc284820d0df2 0x50424681d9106e 0x12dc57b87d68283)))) (q (q (q (w 0xabc31741d98962 0x1e341fe876a8a13 0x1bc62858b4e8a97 0x1f5a37cc99b0b49) (w 0x12c425b8629055e 0x1dae2c686268e2f 0xca219fc2af067d 0xb4c5f64779875a)) (q (w 0xe9c57a478d970a 0x1bc04f48dd894e 0x16cc19f876a91f7 0x23f438d875309f2) (w 0x184c29b8ae51062 0x40a085ed0ed7 0x2bee2d48626930f 0x169219fc78d067e))) (q (q (w 0x10444cd83290b4e 0x20e419f86568f1b 0x185c5728831130e 0x261e00081410bda) (w 0x169431482351469 0x2b9430b89870962 0x261e00081410bda 0x192a40dc81b0bb1)) (q (w 0x142c40b4a35814a 0x2c761b4861295fb 0x261c08e8b4b8bda 0x14b2000c0010282) (w 0xe1437b411d8692 0x1b8418d833c8283 0x144052864d1616 0x115c24d849d0042))))) (q (q (q (q (w 0x1c6c4c9870d08b2 0x8ac108431b89ea 0x2c2e2fc8654930f 0x137c5994b858652) (w 0x2c2e1928b0a972f 0xca20e4c1c91049 0x1c2c2454bb9886e 0x2c6419d84290d1a)) (q (w 0x148c011832b06b2 0x10d4599448b8a4a 0x1c2e5b383491632 0x2c6419483c51619) (w 0x2b9419f4bc99212 0x2f242fc8b0b0c2e 0x14d219fc70b0a1e 0x4742ac846b17e6))) (q (q (w 0x110c245470b8692 0x162629b85888917 0x1c2c41a85030916 0x20ec19f88370a22) (w 0x13e4415817d0c02 0x1c6c53e89e109ea 0x424688fd12d6 0x2144e6433f9062)) (q (w 0x29ac1e640858112 0x103c24d836f0113 0x1602245c46307ee 0xbfa5e5c48b078a) (w 0x1b941c04bd9853a 0x14dc5bb4381900a 0x1b9651085b30b02 0x20e44ea859b0639)))) (q (q (q (w 0xe041d184f90dca 0xff441488330ad6 0xc76028836f1076 0x190429b83390a45) (w 0x173c2f080ab0c26 0x17aa372c5030b92 0x27562e485cf0516 0xf5c510c5f90651)) (q (w 0x2e5441c83d10e06 0x1b9441a89d50ada 0xdd440283210eda 0x20a4419831d106e) (w 0x1804000882b0fe6 0x1d4c38d846f08ea 0x25ac4f08a7d11fa 0x126c24e80511206))) (q (q (w 0x20ec1fe89230e22 0xc8612c864e863b 0x20b21bac3930421 0xc76418833f063a) (w 0xe3c19fc1670799 0x1c2a372c0011056 0xd2423586e50a22 0x1c2e000882b105a)) (q (w 0x2dde4cd8b330ded 0x2e5621d84371221 0x2ec25d1c4791745 0x155c1e6861b0052) (w 0xe3c5bb834315de 0x1c2c22180011056 0xca25edc31d105e 0xc9c0a04b7196e2)))))) (q (q (q (q (q (w 0x155c2a8899b16e2 0x2f6c0a0c511169e 0x4415870b0886 0x2c72385c31d105e) (w 0x15bc4cd8b1d8c3e 0x19325edc38f0b02 0x173c412804704ea 0xcec1fb87590dc2)) (q (w 0xd64011846308d6 0x20a429185250656 0x2f4a5eec82d0fe6 0x2f7429b86130bc2) (w 0x13e427a817d0f6e 0x1c6c53e89e1105a 0x20dc28188fd12d6 0x20bc000882b17b6))) (q (q (w 0x2c745bb4bdb9076 0x143c1c785810ade 0x266c5ba8328963b 0x111c2c4852296eb) (w 0x29f44f084f5173e 0x140c47e896b0e36 0x2f6c2218b1d106e 0x20bc38588350a1e)) (q (w 0x20c4000882b063a 0x1441c0431d9076 0x111e26884aa8703 0x116422b80210679) (w 0x15f45198b068b13 0x140404283cd06de 0x244c4ed8435081e 0xd245b283f71632)))) (q (q (q (w 0x15f6417883b16ce 0x20b44eb83fd0635 0x1fcc414851b0afa 0xc7441880011056) (w 0xc6e41d882f0ad6 0xf141c9875908d5 0x20ac2d9858d0b02 0x2d4459389d30002)) (q (w 0xc6c41a850f0a72 0xc7441e88311072 0x248c388848a8637 0xd2458c80011056) (w 0x122e41780011056 0x15f619283411631 0x1c6c386859b1795 0x1e5c194817f09f2))) (q (q (w 0x143c2be83df07a2 0x20bc000882b0916 0xc74418831b16a2 0xd24372846a8637) (w 0x24d2245c0011056 0x15bc4cd83410dca 0x20ac1c7848b0a1e 0xc745a8448b8002)) (q (w 0xc6e18d848b1062 0x2c64207808513b5 0x1eda042c34916ce 0x3d6244846b01ea) (w 0x122e488841914d5 0x30422b8a6b1249 0xe3c48884ab07ee 0x1abc3bb8ba68dcb))))) (q (q (q (q (w 0x20c427a87230e3a 0x144418e883b107a 0x140e8470b8636 0x14d40f6870b01ea) (w 0x20f44188349023a 0x20ac18d8511063a 0xc744188b510002 0x1c761b489128e17)) (q (w 0x1edc5ee860517a5 0x422184f50912 0x29f447e871b0a06 0x20f441a896b13c2) (w 0x275c27a47599076 0x20dc47e871b0eb2 0xc74418831b0e16 0xc7619284e28637))) (q (q (w 0x1c2e12b825b0c9d 0x7062a081c10a49 0x17da143c2870d41 0xe1c60045f78682) (w 0x2bf435183f50652 0x1c7447b47598a16 0xac238ec3490a16 0x17dc23149118572)) (q (w 0x17b43b588388bef 0x2f323b5c83d0636 0x12243db89258692 0x4415860113ae) (w 0x126c1d1838093b7 0x1d4c38885b3093a 0x105c41788fd1246 0x20cc2b585f707ee)))) (q (q (q (w 0x14e4000882b1052 0x1494011833a8703 0x126c2b687210bef 0x1a0c36e8bcf07ee) (w 0x20a441985b30b1e 0x1d4c41c88350a72 0x29f4491871111fa 0x20dc23b800112d6)) (q (w 0x121424088350702 0x275c24487b71072 0xab21c0c9db0c02 0x20ba2b6c8d9148e) (w 0x18044eb856d0702 0x441584070ed6 0x1e5a18dc31b1062 0x28621c0c17f07be))) (q (q (w 0x106c233440787a2 0x2d9c20684068adb 0x20ac1c086568ed7 0xdbc1e647978002) (w 0xc6c3cb883093b7 0x1e5e1d48a9a8637 0xf32523c5570c25 0xd341e6448b8916)) (q (w 0x1c6c4c986e49537 0xc6c258883109f6 0x12a2372c0011056 0x15440184afd8826) (w 0x2eb25a8cb2d163b 0x24144184b77883a 0x11ac05e8b66973f 0x79c2994ba78692))))))) (q (q (q (q (q (q (w 0x18ac15785550b7e 0xdd42c14bad8b36 0xdd62cd81d90b02 0xf3441e839301e9) (w 0x2c645d68085172e 0x82a042c8310692 0x2e5c5e440f5890a 0x23f43a980f5107a)) (q (w 0x20d428783751072 0x20a4419856b010a 0x20bc25b87d70966 0x20ac18d84b11062) (w 0x7b45f940858002 0x14d45cbc52d08d6 0x7241044bad8692 0x184c2f085c9091e))) (q (q (w 0x14a441e853706ba 0xc6c41887210a46 0x1cfc49187110a06 0x25ac53e87871406) (w 0x2c7c4ea41c9906a 0xcec01185250a72 0x201436b868d0ede 0x20e40e4832b06b2)) (q (w 0x12cc25a88291066 0x441688310636 0x29f43c38a030a06 0x1422011c83512d6) (w 0x7262fc8ae51642 0x20f42448bcd0f6d 0xf441eb83290392 0x20bc25b87d70962)))) (q (q (q (w 0x17242478bc68393 0x1ce43a68b110c0a 0xcac291835d0dae 0x29f401185af0392) (w 0x1e1c4b5873f1406 0x14445d688350a06 0x20b45cf8085106e 0x441588291066)) (q (w 0x20bc41d84b3096a 0x1622011c8310636 0x1732042c8050d1a 0xc9c49841c98bc2) (w 0x156416a861a8413 0x76429d87168a13 0x1d4c52d85b28a77 0xc6c258883911fa))) (q (q (w 0x14445a785510a6e 0x1f5c28482af0a76 0x14ee418831b096e 0x23f438d87531705) (w 0x15ac0ec83751072 0xc6c41880011056 0x1e1c50189d483b3 0x143c0ec88370a06)) (q (w 0x1edc3b7853b106a 0x275c23a84790dae 0x110c1fe8b9f08ee 0x20bc25a84b30046) (w 0xc6c41888291066 0xe3c24540239076 0x20ac1a4831b0962 0x2a140e841d98002))))) (q (q (q (q (w 0xca41c2808886eb 0xd241ba840b0832 0x47429a81ed06d2 0x8c1a481d90a22) (w 0x275a044c0011056 0xe3c37286f71666 0x20ac18d84b11062 0x22441680230002)) (q (w 0xdd61a1899483b3 0x29aa245cb4d0719 0x5044eb453b826a 0x20c404481d9173e) (w 0x226000882b0046 0x20ac258838f0add 0x22428780230002 0x11d424541418636))) (q (q (w 0x27045d041d9905a 0xd8c58986248917 0x12942e483cd0bc2 0x7645dd848b07ee) (w 0x123441888291066 0x16744ad8b9f085e 0x1cfc504853b0236 0x12c43c38a030a06)) (q (w 0x20d40a088370636 0x20ac011883b0112 0x1d6438e40238002 0x16941ba83f48113) (w 0x2244eb41418a16 0x6cc2d640898282 0x4742e881d10c4a 0xca4002836915de)))) (q (q (q (w 0xcfc20683a7073a 0x2241a48b6708d6 0xc6c2588023173e 0x226000882b1062) (w 0x5062f68ae50e2d 0x5044eb876b0111 0x2e7c18d8023105e 0x226000882b1062)) (q (w 0x1d4c47485f70a45 0x121423b80f50a0e 0xb2c32740f58a72 0xabc2f081d30c1a) (w 0x16342c8862b0c4a 0x23f43bb87530b66 0x20e429c80f512d6 0x170425880010fe6))) (q (q (w 0x1b6425b87d70046 0x20143468685106a 0x12cc4198829090a 0x101c18d8831096a) (w 0x122404487b716aa 0x20ac0a0883d13ae 0x1f5c01184b10002 0x20c418d882f096e)) (q (w 0x12c41564089973e 0x22604480230636 0xabc169823505fd 0x2b9430b87b70c52) (w 0x275c23c85ed0b4a 0x8c0448b9f105a 0x8e18d84b11062 0x1102044c3fd08b1)))))) (q (q (q (q (q (w 0x109c1fe85cd0bc2 0x9cc0698925105a 0x5f441287b7104e 0x12c441d896b13c2) (w 0x1f5c1e983d90652 0x8c18d882f096e 0x3d6000882b1062 0x2e920a0c6af1221)) (q (w 0x2142e6835b0bc2 0x1c1c4f0875308ae 0x216491896b11fa 0x2120ecc12b02d1) (w 0x2da4139882d07fa 0x5f441287b7104e 0x13cc414883301ea 0x20ec41c84b3096a))) (q (q (w 0xf64194851b0962 0x8c18d882f07a6 0x27bc000882b1062 0x28b2042c8310046) (w 0x20e4585883d1422 0x1ddc01184f3106a 0xf4c1ec832912d6 0x20ac18d8831010a)) (q (w 0x20c401189ef0002 0xfd417e85ac810b 0xca42f986250c52 0x1f5c25883d307b2) (w 0x20ac418831b096e 0x8c04289ef0002 0x20ac1c08831105e 0x21641880230002)))) (q (q (q (w 0x3b407ac3911399 0x4bc0b481330956 0x20ac0be87b702d6 0xc6c25880850002) (w 0x8c54388310046 0x1f5c000882b1062 0x8e418802302ee 0xbaa042c8fd13d9)) (q (w 0x8344b6413392b2 0x601180011056 0x185a011c61f0c25 0x10ec194420d8bf6) (w 0xabe31f8830855b 0xc6e000863d1071 0x18921c0c5f50c4d 0x2ad42fc84d50b76))) (q (q (w 0xfd655a85f90c26 0x4157831b0f2a 0xabe5d987008003 0xad218dc65905d5) (w 0x48c24e448b8d5e 0x15be28589128a77 0x167601680bd0341 0x17de323868f041d)) (q (w 0x12ba302c12b0ff1 0x1a3620c846d0796 0x1ee2347c2d110a9 0x21544ce848901e6) (w 0x142c2c546e589e2 0xf341e9839c8e03 0xd2c25283cc8e2f 0xd2c235471d951e))))) (q (q (q (q (w 0x181609686048e43 0x1a4624482d10d21 0x1d36124824d0c8d 0x136e26d84d70651) (w 0xb2617882c90619 0x6aa3acc4df14d9 0x1fe23cac249049a 0xc823ebc00f001a)) (q (w 0x243eb432184aa 0x1fce280852c8faf 0x18a2412c07513b5 0x3042534827852e) (w 0xeac1cc48338956 0x241c29348358b06 0x8c431548378c22 0xe8c2d9483d845a))) (q (q (w 0x1d4c39986f3077a 0x266c254473391d2 0x244613985ca920f 0x1b9a489c72d0b91) (w 0x36c49a46e78cfe 0x24c62c685b6924b 0x1cf62bd873d0b71 0x2656231859d08d5)) (q (w 0xfc24ebc69f0481 0x266c4fb49db874e 0x18c41608a2693db 0x2632504c2f513df) (w 0x263c188498d8582 0x289e07c880c9423 0x1de2516c0bb0349 0x12bc2558a6d886a)))) (q (q (q (w 0x177c00a85d8950b 0xb044c7830c802b 0x177a4c7c63105ea 0xa6c2ef4a87882e) (w 0x27ea547c4170bb2 0x9f42ef4b1f8436 0x2632547c417151e 0x4d452b498d8c62)) (q (w 0x2842599c9f7026e 0x3dc4044a118582 0x7b40e84b4d81f2 0x11aa5aac52d0a6a) (w 0x24ac4fb8b838692 0x9c40e1864a973f 0xb2415982b50f2a 0x1d1c36586af0622))) (q (q (w 0xe4c45382050af6 0x14040be82c106de 0x2d543e18047079a 0x3e40798b4d02ce) (w 0x211c42e8b9f01b6 0x24ac4fb86310692 0x201c451882f1142 0xf7c3d04b9f90e2)) (q (w 0x2e86128824f1152 0x262415a80db08d5 0x5f416083110d82 0x18c45d08bcd0f86) (w 0x141a5d2c847038a 0x64053827316fe 0xac429482050406 0x23a411f8243056a)))))))) (q (q (q (q (q (q (q (w 0xc4436088f91312 0x2e845bfc1c50c62 0x2e861958871100e 0x202406c812d02d1) (w 0x10dc05b82a712ee 0x1f0c0798bcf022a 0x211c15c82c10c2e 0x2e7c5328ba50696)) (q (w 0x27dc49588a1105e 0x3040968808975b 0x22c0798bcf02d2 0x5dc3d087c30fc6) (w 0x22b25d9c17f02fa 0x2ecc5d082c3175a 0x211c42e8ba50696 0x20bc450892b13ee))) (q (q (w 0x1f0a5cfcb9f14ca 0x81411f4ba182fa 0x8fc35982ea975b 0x2ece0b7898e8d67) (w 0x2eee17a8173061d 0x1f145e3c0cd0229 0x2f2642482b90582 0x22dc3e2841b0189)) (q (w 0x277c133827302f2 0x2eec3f28bc90562 0x1a6447c89550d82 0x217c42486310486) (w 0x59403a892b01ee 0x27dc04587a3049e 0x3165cf84e51062 0x3140e28ba71161)))) (q (q (q (w 0x1394424883113ee 0x1e8a062c92b173e 0x93c45a89df87be 0x3042334bc984a2) (w 0x24ac07b80c502d2 0x2f3c21c8114818b 0xae416087c51797 0xcac3f2817316fe)) (q (w 0x1c844068ad7025a 0xf7c3d183d10652 0x217c424880b10e6 0x5a449a88311792) (w 0x2e7c27280c512ee 0x1e8a5e9c92b13ee 0x2dfc194817307a6 0x186c32a82b9086e))) (q (q (w 0x23bc29b880b10e6 0x20c40e2832b0d4a 0x1f94233851b116a 0x2f2442f8ad7025a) (w 0x3144bb8169126a 0x2124418892b13ee 0x2f4e5cf84e517a6 0x2b5c5e983491161)) (q (w 0x24ac4fb8721101a 0x2b5e0628b9f09ca 0x1e8c5e9c17911e9 0xca449c83d3116a) (w 0x22d458588ee97b7 0x93c0bc8b7e97bb 0x2f744ef8bdf8582 0x242c360852717b6))))) (q (q (q (q (w 0x71415a86ab1312 0xcac1a4834114ca 0x20c4405887313ee 0xb0407c80db10be) (w 0x24ac56b80f30f8a 0x2f6e5cf84e51092 0xc4445a817913bd 0x1cfc3aa86cb0b72)) (q (w 0x140429b857b0e8e 0x7144588b550a66 0x8145e48a970376 0xf341b783931166) (w 0x20343e282c117b6 0x2b5c06d80f901e6 0x212442f80c512ee 0x24ac5cf84e51062))) (q (q (w 0x1cf2062c63113ee 0xf7c1e688b506de 0x15ea39ec6310116 0x23e44ee8241104a) (w 0x1e8c0bc83110d82 0x14cc28085370e7a 0x20c45e486310a6a 0x3ec05c8a848eab)) (q (w 0x20961a68349078a 0x22cc1c781611509 0x2bbc06288250eaa 0x23c54d416181fa) (w 0x2a1409b8135101a 0x4dc5034825871e 0xd341e4816912ef 0x209445981610eaa)))) (q (q (q (w 0x2a120b0c0c515de 0x3141a683c512ee 0x3c4076880c8eab 0x2a141c883c702d2) (w 0x24fc5dd4a07818a 0x4bc42f87e505ea 0x58249fc6310236 0x24fc50387c50582)) (q (w 0x140429b873d0f46 0x22cc3aa85350a66 0x7144588aef104a 0x20c45e481bb018a) (w 0x22cc102885e82c3 0x3140b08aef104a 0x21240e288b10376 0x14042bd41619062))) (q (q (w 0x1d5613989ee8e7b 0xafc1958b7f1161 0x162c0d583cd0a16 0x22cc32588b7071e) (w 0x80c138826904e6 0xba40fd820503fa 0x1b0447c86b1047e 0x22bc4398631061e)) (q (w 0x22e249fc8311016 0x140445886551396 0xe3c2c58825172a 0x20c40fd82051166) (w 0xf6419486b3116a 0x5cc3d183df07a6 0x23c17a8bc9127e 0x25dc42f87e50026)))))) (q (q (q (q (q (w 0x20c4062811b025e 0x186a359c1611092 0x1f14503882586d2 0x212415c89a10582) (w 0x1d45c649cb8d66 0x23e44c48243056a 0x203407880d6940f 0x2dc21c82a702d2)) (q (w 0x5443148391078e 0x1f9426984a90956 0x1b0418582ef05ea 0x18c45e489cb140e) (w 0x5844248831018a 0x119a0b0c85f0d66 0x20c40686b38832 0x272e0b38981010e))) (q (q (w 0x284c1fb8501147d 0x260453d84af0b16 0x1641bd8090940f 0x7ec10288b3140e) (w 0x22c447c89150482 0x5e418889eb0d82 0x28544c086310582 0x93c0b3807510be)) (q (w 0x2a6e41889cb0f46 0x260456bc02b1251 0x3140b08a9b0f8a 0x2eec26987e49537) (w 0x20c4127885f0c62 0x281c1028ad2971b 0x1b0447c89150482 0x16402b84ab171a)))) (q (q (q (w 0x1e8c1278a9b0122 0x20c406280751396 0x272e42f8161142a 0x281c0fd859b11d5) (w 0x140c45983950b02 0x173c2808b5514d2 0x9cc15986a71406 0xfdc20b84611426)) (q (w 0x3dc52b80db10be 0x3cc3e282c101f2 0x2d52475ca151302 0x27b44588a07868a) (w 0x1aac3a1857b0a06 0x284c28882730566 0x2b4c1028a151302 0xc2a4f6c85f1062))) (q (q (w 0x192c3ca81ab05e6 0x6f40e1827104d2 0x1b2c35782b50566 0x2a3c280857b0e8e) (w 0xe54569820513da 0x23ac25784a906de 0x1f1452b82c1008e 0x36c07c80f301ee)) (q (w 0x31431889cb02d2 0x20c440588af10e6 0x217c0b08a151302 0x1e54101864a91d7) (w 0x1b2c32c830b05d6 0x293439a827104d2 0x1cd60e286310a52 0x14d24e5c4671301))))) (q (q (q (q (w 0x6ec0e288b1069e 0xae430b89a093db 0x14042f089ed0562 0x25544f085cf0b9a) (w 0x284c13982e90d6a 0xbd44e583f7082e 0x4bc59981630fca 0x285442f88eb0236)) (q (w 0x5844c08831018a 0x162c4c3858082c3 0x21fc015846a8d6b 0x23ae0b084e909ce) (w 0x281417a84d30fbd 0xca24c3c24f0c62 0xecc28789cb96de 0x81456985870b16))) (q (q (w 0x1e74255817f130e 0x2004041805900ae 0x1d4062840b0832 0x216441584e710fe) (w 0x23ac0b084e902ca 0x21fc0628467082e 0x5960b084e709d2 0x592475c24f1319)) (q (w 0x3dc3da416582ce 0xd2429a49878f82 0x6844f586db149b 0x29ac4bf81a70022) (w 0x23c045808d00ea 0x45c1a0804294d7 0x5fc53582b908d6 0x6b4045801102c2)))) (q (q (q (w 0x1fe4046808f12fe 0x59c0b2808f011a 0x594047808d0f6a 0xca41b5811292ff) (w 0x1f8254dc413016e 0x281417a8b6f89a6 0x12a41c78899040a 0x2e361278631095e)) (q (w 0x2e343e089731535 0x260c3cf89a502fe 0x3144bf81350d1a 0x22c03a816109ce) (w 0x2eda4bfc16702ca 0x9042e782050406 0x227447c891504e6 0xfdc20e81c30d82))) (q (q (w 0x2e344fa89eb0622 0x26940bd824f0d76 0x200c437879f108a 0x28409a868d1306) (w 0x58427380c50c62 0x59c0b2808b00ea 0x29aa346c97f01fa 0x23c04687f90582)) (q (w 0x25fc346801102f6 0x594046808b011e 0x102c06c416582c2 0xb043da8bcf022a) (w 0x5dc51e468d8572 0x6c454786df0d1a 0x1fe43fe86fb034e 0xd3c39a8a688d1b))))))) (q (q (q (q (q (q (w 0x2a3c23685010656 0x4c51e8a13082e 0x45a39ac2f5142a 0xb043df846b004a) (w 0x1f7c0bb87350572 0x1ffc4158a1510b2 0x1a3438e888510da 0x4bc08d816109d2)) (q (w 0x5940628169026e 0x10fc15380d88d1b 0x266435d81150c2e 0x3140b4812f0572) (w 0x1c760b084e7108a 0x225c0de832b0a51 0x142c0d583cd0a02 0x2264325838f0b16))) (q (q (w 0x7ec10281fd0406 0x1b0435888e905d6 0xc3444e826904e2 0xbd438e8a3d13e6) (w 0x26943f0801302ee 0x22544a3882d108a 0x1a344c0880310de 0x5a408d812f026e)) (q (w 0x58427380c50c62 0x277439e468d82ca 0xc3444b86c10a6a 0x8144c782f5038a) (w 0x5c44168631134a 0xf341c7889906de 0x5842738981018a 0x139c35d417182ca)))) (q (q (q (w 0x71454b471d82c2 0x2bbc1eb889714de 0x1d5239ac82d07b2 0x10440a8889d05de) (w 0x134419484a90872 0x5f444c82050e6a 0xf344b989a5071e 0x1c740b887e1025e)) (q (w 0x3c4016802f0f82 0x260406d8165018a 0x5c60b084e7105a 0x1c761e683631509) (w 0x211239ac391026e 0x260439a894702e2 0x5940b084e7018a 0x140c52a41718d1a))) (q (q (w 0xb0410286df056a 0x7140d387fd151e 0xe3c36d87190ff2 0x69c1e6853506de) (w 0x1bea39ec7350342 0x12a40be898f09a2 0x1b6c0e281630ffa 0x1cf41a4834108c2)) (q (w 0x139c079898701b6 0x1cf607c87350ff2 0x27323aac955056d 0x1cd607c87350e7a) (w 0x54a39ec46302e1 0xbbc3ce806909a6 0x28244f788eb0fbe 0x25fe1a28328928f))))) (q (q (q (q (w 0x1cf41ca850d0876 0x2a3c2ee84a91512 0x9cc509841714f6 0x21640be894704ce) (w 0x20045998a150f7e 0x3cc07c87351056 0x31434680db02e2 0x5c60b2816109d2)) (q (w 0xad4346c1bb15dd 0x15ec19487470d5e 0x1774280850d0876 0x28245b747358bbe) (w 0x81439a889d04e6 0xb041b7838f1132 0x12bc2548a8902fa 0x260441688450f82))) (q (q (w 0x3b405d80bd134a 0x4d40b480db01ee 0x139c062816502e2 0xd245aa40c582c2) (w 0x596128883082c3 0x5c60e381bf13f5 0x18a431383b309c5 0x1cf628185c88e6b)) (q (w 0x3124a3c2730b99 0x16342c3498f82b6 0x27be0ae80c4939b 0xf324f9c32b16fd) (w 0x29561c889f59542 0x119c20c87210f6a 0xd045e64a6b8f86 0x102c4fa83850652)))) (q (q (q (w 0x9445084a9b88ce 0x10641c887f89543 0x574233872113ea 0x31442484e5108e) (w 0x280c2e64b33931e 0x2dfe34f823e96df 0x2e563d184e50f41 0x2e7e3e284e50f85)) (q (w 0x2f6e41884e5105d 0x1c8423384190ff9 0x119c20b86de97bb 0xac413986b30e42) (w 0xb0418886c11312 0xac25eecbdd02d6 0x29545ee4be184e6 0x29562468a9b14d6))) (q (q (w 0x21c442e89f31749 0x23e411f819b1142 0x5ac31883110d82 0x7924f9c1c5018a) (w 0x191c040853d006a 0x19040fe82690cc2 0x21cc457885f0c8a 0x66c02589f309ca)) (q (w 0x262411f82430562 0x38436086c711f2 0xb04550831101ba 0xedc062816b0c62) (w 0xad201ac251038a 0x6ac33682bf01d6 0x9c413486450c96 0xba40fe820300f2)))))) (q (q (q (q (q (w 0x2624358823f0486 0x2eec09186c111f2 0x202c42f87e505ea 0x18c42728873115e) (w 0x22b455686a483cb 0x2e9415c82c30656 0x2e540f288a113e6 0xd45cf81830312)) (q (w 0x18c40e2825114aa 0x27bc5998443018a 0x106407a4035931e 0x1c84417846713ea) (w 0x27bc01a883109ca 0x6841004035931e 0xe4428883290db6 0x102c20c838f070a))) (q (q (w 0x1c8423389f5082e 0xd44c780c502ba 0x79612887f481eb 0x19b642484e5108d) (w 0x29941a489ef08d5 0x22a201ac03501ea 0x8fa07ac8b509ca 0x139445546a58d2a)) (q (w 0x6245cf47f5916e 0xc3412782c1172a 0x3140b58631061e 0x1394456483197b6) (w 0x1fd24f9c2c31342 0x184c4f982b104e6 0x262447485270a6e 0x10d451b88310d82)))) (q (q (q (w 0x7144be840d086e 0x11ac195893917b6 0x1c845c18a6508ce 0xd601a80f50cda) (w 0x3d618c851313f5 0xd6062815d0069 0x119c2058a770651 0x19b41c289f48cdb)) (q (w 0xd64c7803513de 0x11aa336c9351509 0x262415847f586ca 0x186c50b48318d82) (w 0x29a24beca150572 0x6ec0e285010a5e 0x19b44fb498f8b9e 0x27ce01a80c502b6))) (q (q (w 0x262448a898f0561 0x18c44be83110d82 0x9cc56a80c502d6 0x17324beca1510be) (w 0x256c50182e71472 0x27b4102823f0d2e 0xe2452b851115a6 0x25f43fa83290716)) (q (w 0x128c20583f715aa 0x105c509885f04e6 0x263e50a89f708ce 0xac44f6c23b05cd) (w 0xc3436089890d62 0x1f944fac2c105ea 0x1e8c0c481850f8a 0x217c139898f049e))))) (q (q (q (q (w 0x285456a816b0c62 0x31423384171426 0x27d43ef498f93ee 0x1e740c481850f7e) (w 0x20024fac16b049e 0x2fc41a783290716 0x6ec0e28a690a6a 0x285a51bcad513ee)) (q (w 0x28dc15882b90c2e 0x173c2e685010bc2 0x1f7a50bc989122a 0x28de17a87bf0306) (w 0x1b04188830f0582 0x222c13989f5142e 0x27cc4c784e910b2 0x285456a816b0c62))) (q (q (w 0x105c509840b07ee 0xd44fb80c508ce 0x79451b830e93e7 0x2b4a4fac25102d6) (w 0x7ec102858d0b06 0x1f7c17a82e70b6e 0x94406286310306 0x2a1250bc4e915aa)) (q (w 0xd3c19488010716 0x71453485350402 0x1efc16082b10376 0x274c2e78501142e) (w 0x1b1c4c486b1122a 0x216413989f50d82 0xfdc50a863109d2 0x119c20b8a130816)))) (q (q (q (w 0x27cc4fb80c502b6 0x266a4fac03515aa 0x263c4be84ab0fea 0x284c4f9825113ea) (w 0x56c23383f7082e 0xd456a89f7018a 0x27bc01a89f70d66 0x2b9414e82d6806b)) (q (w 0x178438f497d8c2e 0xa401585348e3f 0xf2e1e586b48053 0xd6062815f0069) (w 0x27342db49839306 0x274c4e6ca29131f 0xa9c06b49ef9132 0x18b40aa8437016e))) (q (q (w 0x134c2c68063171a 0x15e4049812f0306 0xbd439f86670fc2 0x281434b869d05de) (w 0xe3c44c82050482 0x18e0b5863106de 0x199e09784d30955 0x8144e9898f1131)) (q (w 0x2eec50286c703f6 0x18c33387e105ea 0x3140b58631134a 0x139c01a892b1302) (w 0x2262031c98304a6 0x8144f74697939a 0xc3c50286c703f6 0x3140b5863105ea))))))))) (q (q (q (q (q (q (q (q (w 0x216c4c18251006a 0x18c3cf81850fc2 0x18e2738035018a 0x1a76002800b01f5) (w 0xbac0fd82050d2d 0x1b0436386b113a6 0x4bc3f082f5061e 0x24ac0b586310236)) (q (w 0x260c2738251134a 0x1c7234bc035018a 0xd449589811452 0x14dc2988896931f) (w 0x16e40dd85010a3e 0x27744e9823f0af6 0x14c636086c711f2 0x1f840c186bb1089))) (q (q (w 0x14c4187831105ea 0x8140b58631078a 0x1d434b898f1132 0x139c12889a500c6) (w 0x26041b780c51306 0x164407a4531806a 0x3d602480ab04d2 0x24ac4c085310e39)) (q (w 0xd403180750d2e 0x18c40f2884880c7 0x18c4c180c502d6 0x277452d85788a63) (w 0x22cc10285310d82 0x199c3e2836f071e 0xbd43f2818309a6 0x260c4958981018a)))) (q (q (q (w 0x14c6177803500c6 0x46c4bb8013127d 0x81403a88b3131e 0x24ac4c0823f0486) (w 0x1b0447c8983006a 0x5ac0318165061e 0x1a5e3188531018a 0xbac2bd80f50af1)) (q (w 0x1ac44ee824105ce 0x70c0de820511f2 0x1a5c1b788b30d82 0x56c38e898f061e) (w 0x5ac318884902be 0xd44958981018a 0x18c0b2880b1306 0x18e01a89a50a62))) (q (q (w 0xd444d84e71169 0x71445840f580c6 0x26644de85be82cb 0xc34281858d048e) (w 0x1b042bd8579061e 0xb9c35b86b10e86 0x1cc2298c27302d6 0x18ac52c85a9016e)) (q (w 0x61426986290952 0x14c417782f50fc2 0x35c3984531913a 0x2ddc21b85f50b52) (w 0x134c31484a90c56 0x1f8434bc183030a 0x1aea35bc2ef05ea 0xc3c186824f14be))))) (q (q (q (q (w 0x260c062816b0c62 0x286235dc035108a 0x27742bd850115be 0x81429886bb0d82) (w 0xe444c788991306 0x57c38e836f070a 0x26040ad89a5108a 0xd4495806301ea)) (q (w 0x14c435b8631018a 0xe141c88899040a 0x211438e898f06de 0x3d403189830c62) (w 0x56c4d2815f1302 0x18e01a892b018a 0xbbc17a86970fc9 0x1c741c88385134a))) (q (q (w 0x57c07a806309ce 0x260449580c502b6 0x10444834531806a 0x268418646978652) (w 0x10ec3a387030d96 0x140428684a90af6 0xf5c1948adf0822 0xdbc0b586310a62)) (q (w 0x260407a871d070a 0x57c4c788b3040a 0x139c49580c502b6 0xd44d2898300c6) (w 0x1b045e4830e81eb 0x5ac31882e70d62 0x263c45982051302 0x260c062815b02be)))) (q (q (q (w 0x269407a88b704e6 0x18c2738849006a 0x132c5cd890682bf 0x3944754531864a) (w 0x60c0c287c50f46 0x9cc0af82f50fca 0x139c42480f5116e 0x3140b589a500c6)) (q (w 0x14ba01ac983006a 0x39450840638aa2 0x1e84567824f0c62 0xd40b5818d0316) (w 0x135c4b640c589d6 0x3c440440f589fe 0x34c4b6415f81da 0x1ade0af8035022a))) (q (q (w 0xd2059c0b30229 0x31435dc97512d2 0x2b3c0bc81e4818b 0x18c45dd87e30d6e) (w 0x177235bc25312ea 0x9cc45584150be6 0x2cc3e1473184ce 0x13ac06d80e502d2)) (q (w 0x1f0c0af80ce8167 0x1cc405982b30582 0x14cc1e4834d1516 0x26244e985b90a6e) (w 0x2b1c35b86c10d8e 0x25b456887a104a6 0xd431883db07ba 0x71456581bb09d6)))))) (q (q (q (q (q (w 0x2b42059c975018a 0x18c429b85510b6a 0x177445540cf8c36 0xcac22d83f70b8a) (w 0x18442f085370a66 0x13ac318847f0c1e 0x9cc563415f84ce 0x155c4b885a51156)) (q (w 0x22b4067858d0c36 0x3944c684eb02be 0x1b143bb86c11326 0xb0418886c713a6) (w 0xd4318818b159e 0x6343d0824f02d6 0x6ec0e28acb0166 0x211c2758035018a))) (q (q (w 0x13fc01a40b389d6 0x33e1398a08818b 0x2b1c2f780e51156 0x1f8c0b58613130a) (w 0x62c56784eb030e 0x2b442dc8537006a 0xc4436389d307b6 0x93c05982b902d6)) (q (w 0x25b4318818d0f42 0x1aec4ba803509d6 0xf26072884682bf 0x1aec0c5815f05b5) (w 0x191a059c0350166 0x31c2db86410b2a 0x42c08480330192 0xb6a019c631006e)))) (q (q (q (w 0xca064c0350316 0x201c45180338792 0xae402384eb10e2 0x1b6403380968213) (w 0x31c071815f8c9a 0x1524086810b0196 0x201c451810903c6 0xae402384eb10e2)) (q (w 0x31c03c815e8197 0x78c0ed81070486 0x19f417b813e818f 0x25c1d285950206) (w 0x1cdc34180670b6e 0x11f422680c70a9a 0x32430080cb08e6 0x21c440388a30a36))) (q (q (w 0x61c3f180b3008e 0x1b0447c818b159e 0x1b1433886c30cea 0xc44363866513a6) (w 0x93c0b586310572 0xd4275818d0f42 0xf341ea8354812f 0x31e0028393006a)) (q (w 0x18c41888b7d0d8d 0x6343d0824f02d6 0xda064c4eb006a 0x206a065c451088a) (w 0x1cf2081c5ed16a6 0x32c08188ab1556 0x1434064858d0b1e 0x14e445680c7114e))))) (q (q (q (q (w 0x201c45180971596 0x2cc046804710e2 0x62c56781870fc6 0x1b1433886c1122a) (w 0x5ac31882b90622 0x2b4427587a1049e 0xd44ba818d07b6 0x11542258036812f)) (q (w 0x32628188a6806f 0x23428d8523018e 0x25c2dc40cb92ea 0x274c4ba83db15a2) (w 0x18c415c83110d8e 0x6343d0824f02d6 0x22aa04bc03509d6 0x163c01b80cb0206))) (q (q (w 0x16d42b180378b1a 0x21c440388a30b5e 0x2b3c0c387e3008e 0x19c436088e90316) (w 0xc4436389d30d8a 0x93c0b586310572 0x14dc01a818d0f42 0x13ac453809703ee)) (q (w 0x2cc04680c70a1a 0x2b42065c51b12ea 0xd4065810387b6 0x18c453840cb92ea) (w 0x15442dc8ad0820f 0x2b2c08388ad0213 0x274c04b85370196 0xc4436286c70eee)))) (q (q (q (w 0x2b3c0b586310572 0x6343d0824f0316 0x42204bc03509d6 0x16d2065c5370c62) (w 0x228c01a8631006e 0x11c2758871100e 0x31c453850d0206 0x41c45680cb1596)) (q (w 0x23a43bb867113a6 0xc4436086c50d8e 0x25d4059808d0c62 0x2b3c0c387e302d6) (w 0x6343d0824f0316 0xde29b803509d6 0x2b3c01b82c1108d 0xde01a84eb0316))) (q (q (w 0xde01b80970c35 0xf6c56885470065 0x1ddc33889d3020e 0xb4418886c50d8e) (w 0x93c01b88ad08fe 0x62c3f187a1159e 0x18c40b58187031a 0x21c440388a3006a)) (q (w 0x25d4059804709d6 0x172a019cacd0d76 0x30c3c740378a06 0x17b404bc5db0bb2) (w 0x160c1d5858a8167 0x32e0b28848818f 0xf0a081c3891501 0x41e44588c70666))))))) (q (q (q (q (q (q (w 0x1862084c63b0b65 0x298c319410b86d2 0x3400486de821b 0x3400487fc827f) (w 0x8041a8415f801e 0x76e285853482cb 0x10820f1c50b0a5d 0x299c2ff42db886a)) (q (w 0x1fc424487b086ab 0x22b424487c28793 0x112e2cd85be888b 0xefa228c3770779) (w 0x2a241cd445586ee 0x17b4313445b895e 0x158e281884c8a93 0xde61bc837115fd))) (q (q (w 0x189c31483b30b59 0x16ce418830a8b2b 0xf8e1f183e90651 0xe230cc43b0ef1) (w 0x6aa00bc35f002e 0x25410e80170cba 0xbf431340178126 0x2560f785be8073)) (q (w 0x94410ec5390b69 0x19761b1852c86bf 0xfc089455f8abe 0x166c5e08a3a8ccb) (w 0x189c30c862a8ce3 0x1ade2a885be8c33 0xddc49186f3077d 0x27842e746bb89da)))) (q (q (q (w 0x1cc631f8b388d87 0x189a3a3c4f1006a 0x17ec312478f8b36 0x23ae1bb849e9063) (w 0x148a495c3eb0651 0x1c1a949139226 0x18a249fc4251632 0x124175498185f6)) (q (w 0x81447c86b10482 0x261610285769307 0x26360d985690061 0x18aa4c7c9530485) (w 0xbf431749a58962 0xb045c049bd97aa 0x2c9a4e6c17d0c7e 0x1eea486c503121a))) (q (q (w 0x15a24f7c86b08fe 0x11fc3e249f386d2 0x11e445c49f588ee 0x1f024fac9f50fa2) (w 0xab24fbc8930912 0xab655e84ff06d2 0xa6c2ea80c30501 0x148c39685ce8503)) (q (w 0xc9419383f28e5b 0x27d44fb889e9413 0x118c1b2859e93eb 0x284e1b5804293ef) (w 0x2392039c3b500e5 0x186a1dac323073a 0x18aa50ac46306ca 0x132427f4a178b42))))) (q (q (q (q (w 0x286606d81168993 0x18a42fec5fd0651 0x3c43fc4a29875e 0xbfc3154a3781da) (w 0xce221803294ab 0x203a52bc5f316b5 0x13ac044480f801e 0x13ae27687d48113)) (q (w 0xd7a3eac63b09f1 0x18fc5f7435f8c6a 0x152e276854a94bf 0x240a067c16f019d) (w 0x18dc34849038c76 0x5c60cc81708d23 0x2e8a531c4ef171d 0x13a41df4a6589ce))) (q (q (w 0x1f5627487d494cf 0x240a0f2c63d03c9 0x13b4575490389d2 0x1a460be869094d3) (w 0x82a535c63d1541 0xbd4478420b8c6a 0xccc03d83c094e3 0x12c425444e789ce)) (q (w 0x23dc2858b4094ef 0x2a1628185249503 0x149a544c38f0e39 0x1ca42834a8b8666) (w 0x2a861d383989537 0x15a2556c35308d5 0x842563c52f0402 0x2b2e2c1858100be)))) (q (q (q (w 0x235a29fc53f0a99 0x2342566c8c90a72 0x1c52567c8c50a72 0x2b46004800d001e) (w 0x190a0b2c1650a69 0x15ea321c0050726 0x10dc2334ad386ee 0x2bae1b6804495ab)) (q (w 0x2bea599c3fd0b91 0x69a59cc5a906aa 0x2d06004800d001e 0x1af25a9c00f0341) (w 0x14e430646bd8d02 0x2df620b8b3696b7 0x29da5c6c5f90c2d 0x9cc1594a7787ee))) (q (q (w 0x110c07c8986971f 0x25ee4bd830a972b 0x24006800f0f69 0x2bce57986289737) (w 0x3c00680090e31 0x90434a830a973f 0x3c00481a28d2b 0x3400488009747)) (q (w 0x7144214ba5801e 0x23b41214bc1910e 0x26143b185ca91db 0x8fa3b1c2730a06) (w 0x29223b0c5cb0ec2 0x2ebc2a74a49840a 0x220c1bb88a097b7 0x261452982b097bb)))))) (q (q (q (q (q (w 0x294e1398503038a 0x153c1d1842d175d 0x173c2e5835b03be 0x8fc29285290af6) (w 0x25e4281820514a6 0x280c35587431216 0x71413982b10d4e 0x2ebe03d888c94a7)) (q (w 0x213a50ec1c51439 0x195a5f2c83f040a 0x12245734be78c6e 0xd442f87bb0c6e) (w 0x3c004880c97d7 0x5d40084bed801a 0x3400780090df6 0x2fbe31b890482eb))) (q (q (w 0x115642784551085 0x4fa5f9c00d0021 0x254c1df413f801e 0x2dfc31949538482) (w 0x21540e288ca96ff 0x2fde1b188d897eb 0x90c11f804b163d 0x2fe65168466963f)) (q (w 0x2aea5fec6a50615 0x183449985250bc2 0x2aee3bb895514fa 0xada601c251061d) (w 0x301e0528c0584e2 0x251a604c5fb137d 0x134c314494787fa 0x186a605c8910fc2)))) (q (q (q (w 0x2312156c617055a 0x90c496884f038a 0x303e0f78264981b 0x304631e863911a9) (w 0xf025c0c2c31701 0x4cc24f4c138666 0x30561688a5e8267 0x1dc260bc8f30615)) (q (w 0x121427d470b8e16 0x90400d81ce9833 0x7c0e641cf847e 0xb1415e864e839b) (w 0x306e1008328857b 0x73e3238689039d 0x15da2cbc3a50b2d 0xa40b24c1d8e86))) (q (q (w 0xc6e18d86328053 0x173a60fc3870b0d 0x135c1f14c21880a 0x2b7421044d789fe) (w 0x2de455a4c238bbe 0x227c4fa8bee96f3 0x2c8a612c893006a 0x15542254ac99592)) (q (w 0x27f62f089fc984f 0x14ea614cbff1335 0x10b42f54c2b896e 0x1a263448646985b) (w 0x554317818f00e5 0x2d40db829b02a2 0xa0c13f800b017e 0x63c11b807284ff))))) (q (q (q (q (w 0x2fc05a815102aa 0x174c14080150016 0x1ce13f86290c56 0x266213fc5e1121d) (w 0x2c92140c2b90d0e 0x28cc3064283824e 0x174e10e85390b1a 0x293a487c5ed0c51)) (q (w 0x12dc32b4a338d62 0x30c61018640985f 0x1ad409b8a250e39 0x8142834a25871e) (w 0x6401082450a52 0x1d34342866b01d6 0xad45f0826904e2 0x1312619c1c50562))) (q (q (w 0xd6c2a744c58656 0x2c8a2a7c5250a52 0x18cc3578271180e 0x30d61ef887e980f) (w 0xca461bc5570c35 0x30ee1f6879e9873 0x30f6128824f1136 0x244219dc3bb0675)) (q (w 0x184c44e85010bc2 0x21142a886f1169e 0xb140de82b08777 0x70c0de89f8858b) (w 0x432378c1fd0406 0x6f44fd410d840a 0x2a6c0e049118386 0x70613889f90c9a)))) (q (q (q (w 0x29f460a8c330615 0x25ac365869f0d5e 0x1a5a4fdc63f0c66 0x166c0978bff15b6) (w 0x9440bb889b0fc2 0x18fc185830d048e 0x227c4cc89fa9537 0x224c01a8803112a)) (q (w 0x297c61949fb908a 0x2ca52fc63f0616 0x185429b85250a02 0x25ac53e81c50bda) (w 0x112c44d4adb908a 0x91c1288537187f 0x6401082430a4e 0x80c0fe81ab0c96))) (q (q (w 0x43417382b71132 0xaec56d889d04e6 0x29f452f82b9057e 0x256c365869f0d5e) (w 0x1e1c319896b180e 0xd4401889510de 0x21140e288930c7e 0x27ee416885b13f6)) (q (w 0x81444c859b1355 0x3ac00c824503f6 0x9a444d81ab0cde 0xad4128824d0492) (w 0x1abc60a830b1266 0x18cc60386cb0d3e 0x211442d8803112a 0x224c31f8035105a)))))))) (q (q (q (q (q (q (w 0x2f84357863294bf 0x211442d8a5f113a 0x297e449863f006a 0x6e454d857b1131) (w 0x49c02886851122 0xbac13489f90e9a 0xc2c124823b05ce 0x18cc4ad873f0d96)) (q (w 0x225443785c10f0e 0x18fc01a885b1006 0x21140de81c31126 0x8ec1854a9b905a) (w 0x256c36582e715b7 0x227413987870c66 0x211442d8a5f1536 0x224c31f8035105a))) (q (q (w 0x27ec44f8999112e 0x94435b889a94bf 0x15dc11f858d048e 0x14042858899040a) (w 0x1cfc34f80b3180f 0xca260ac7870c66 0x305444b4c418b4e 0x2a6c15c8686982b)) (q (w 0xd4449863f182a 0x101a54dc85b105a 0x30b42e74c158bf2 0x1dc42828c2d8b96) (w 0x310e323864f0d0a 0x311e15f8c458576 0x7f46238adb0561 0x280c36586af05ce)))) (q (q (q (w 0x4343c3863312b6 0x225454d889d04e6 0x20b4422885b1006 0x1804449863f006a) (w 0x2b6e28580b29537 0x27ee4fd8a9b14bd 0x280439884330bd1 0x193c3b88c330912)) (q (w 0x2f8416f823f049a 0x1abc3bb8a7d1266 0x714319896b0d3e 0x280617882f30c7e) (w 0x226c3cf807d1869 0x944127824d13f2 0xb7c122823f0032 0x22544378933056a))) (q (q (w 0x14ba3cfc2f31006 0x27f628585db13fa 0x1342cc82511259 0x22642bd85770746) (w 0x99c16f89f913fa 0x2254327874f10de 0x297e178880305e6 0x2f54308807313e9)) (q (w 0x27f429782010a6e 0xbbc449863f0a16 0x216c4fd82f50fc2 0x28d2039c999113e) (w 0x8142bd8b2500a2 0x297c58d80731132 0x6ac32386850372 0x1e7c0dd81c3037a))))) (q (q (q (q (w 0x1cfc34f86af0eee 0x17043c3863312d6 0x225c17882f30c7e 0x27ec44f89991402) (w 0x211441680351126 0x21bc44a880310b6 0x192c101828280e7 0x173c2f180a9080a)) (q (w 0x1b4c3c38a030b96 0x3f40be8c248507 0x81459280a501d6 0x19bc34282830a0a) (w 0xb140e181ab0c8e 0x18cc58d86af17c2 0x2804039889d04e6 0x2114401889510de))) (q (q (w 0x224c31f8035105a 0x216c4fd82f105e6 0x24ca039c999113e 0x3f60e2835f1552) (w 0x1404141ca750a49 0x243c26f84d31036 0x255a1afc1c50bda 0x17ac60584310866)) (q (w 0x192c05485cd0bc2 0x1dc410182e30032 0x6ac327823f0486 0xadc15f83030602) (w 0xd7c44e827317c2 0x280c34f86af14fa 0x7143c3863312d6 0xd4401889510de)))) (q (q (q (w 0xbcc17788930c7e 0x180417a87e105e2 0xd7e5238bd48153 0x178e44b85ed121e) (w 0xac41808bad188d 0x296a337c27305e6 0x144448857909a6 0x724605479f824e)) (q (w 0x1e7c3258125015a 0x30b42828205164a 0x191c32786850ee2 0x19bc0e181bd0356) (w 0x1cfc501869f0d5e 0x227413987870c66 0x225443780a90bc6 0x224c31f80351006))) (q (q (w 0x1f8417882f305de 0x27ec039860105ea 0x1ce416884510b6 0x91c29b8539187d) (w 0x6401082430a4e 0x7262c889848153 0x163429b85b51135 0x142c4d5852f145e)) (q (w 0x14142f285ca8bc7 0x27e2337c7270356 0x7f411f479f8032 0x27ee061827c92af) (w 0xad2500c5f30c51 0x262447481c10152 0x1b0410181fd11f2 0x226461e830b17fa)))))) (w 0x18e4401889510de 0x30f45fe40a9838a 0x18e405481c1840a 0xa9838a))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,770094),(1,14647012050793696149510),(4,98967590600839),(6,98967590600843),(7,98967590600851),(8,657604719695413264),(10,133605831098514),(11,24846642993034439720108549797581597120959063662606),(17,136905104359645),(20,8523413693231168536719),(24,127558852821160),(25,14630510679),(26,1835103),(27,13651113095330943262770),(28,134156257697949),(49,1121528813870399654),(57,15034138710),(66,38690090848697360352739384),(68,12618090910408166268950),(74,1085497268139139241),(75,136905574211810),(84,2509125136647665312730804034220397206052429871),(88,64079857652130375701569672),(89,16712098018),(98,14765260895),(99,129207784546474),(100,8634058074443668545626),(101,1035951066040360999),(103,34760122461037210118594582),(122,123708950970525),(126,36574175493948579189768239),(127,916177787583101432530488442964),(129,1058469622188712090),(131,6774919088359350094984720541106190),(132,1657386792527921249),(133,136905573867704),(134,38689574254271261716135983),(142,1044962122311327951),(153,232760536037143348928926007322),(159,1089970077414260850),(160,1950160347168391206),(175,98967590600762),(176,1040455773166624902),(178,8523413693231168536710),(184,2089335797133173826439968242941962),(186,54408008319310177917214753),(203,80273610948643),(208,91819019944070),(209,94018043199622),(210,98416089710726),(211,124804368777350),(212,1058466873409224843),(213,14905419600110310195234),(214,92918531571846),(215,95117554827398),(216,99515601338502),(220,194621209362531),(224,37388878134050932378732569081795698726),(228,109411956121223638827786285),(229,1085497268139172013),(230,10847144907794660253719),(231,411078048925814595148352666896638757109794),(232,11275657350),(236,720662262109593742),(237,1094503917571063974),(241,1094503917638443174),(242,11806425144171730042905),(256,127008761258150),(259,2170465435547780508135207559380998),(260,1117025764669882573),(261,61146942257474661218891842470466355266),(262,16711614645),(263,10994736881380184383498),(264,11544125578),(265,15704883371),(266,15704875146),(270,111225898316026438285582384),(316,222108463186019),(317,2312442300355490579888528234397714),(318,12081062034),(319,1666466566462398514),(320,133605024776249),(321,13208990287230585815078),(323,282280554205729115229634494482),(328,986392234323968155),(342,136904298660000),(343,1544798451580813394),(350,123617129618052973334986786),(354,11437526291494759424041),(356,11806492700365566509081),(365,995415378779332754),(366,11806492698715896414225),(397,4722789854223926640666),(398,8265136760399987286172),(399,1085496717980950733),(400,15089887040847741206545),(408,13466573562360965169186),(413,98530959567315437690675206),(414,12027736546106405347334),(415,113813011087511),(426,9150688575525389566132),(427,73450951463264434129682638),(431,1121530463137800349),(432,8296332500252447499213750187253778),(442,1121523315976560841),(444,2028466291749516073564784185065478),(445,127008022642823),(447,12175256455500821782538),(448,133606502006965),(449,14429634631),(454,247616118703174372530829410332),(474,8634058125027780444298),(477,916150893595841530539868340283),(484,9150287705671201398812),(485,8670987641972084301962),(497,15101231249),(506,16712081633),(514,12470404365078758055954),(515,16174973135),(516,134156727894099),(533,601710194387003692096840892604),(546,9150566928848098377817),(547,986399382491603098),(549,132506923630768),(552,12322906978081263181894),(554,100953939941841238550298638),(557,8634062630277010899082),(581,1950089428668301334),(609,3039567),(610,1612416773058781222),(612,123709756276893),(616,121510733349021),(619,123705796829329),(621,123709890822301),(627,100949106403997718168330257),(629,12322906983029065572431),(642,194620672491619),(643,194621209395299),(644,136904701190297),(646,15705358563),(647,16242229475),(648,16242262243),(654,1044962121573015718),(664,120410818969754),(669,104575551798932480008347677),(671,2434149150677748454006948261855266),(676,136905507045564),(677,38689869442725882091987023),(678,13282196222757367775272),(679,891425031574052344718489354278),(687,1085494518957547689),(689,1035891143395270710),(691,9150670557827942449320),(694,133605092409491),(695,74962367014719950362837190),(702,1089990971021189321),(708,6937391252185562137352696987500616),(714,1099010266178748588),(715,269902968788200383292715319340),(716,1639371844329504812),(718,116009685147786),(719,1035946125889749192),(722,136905507045596),(729,38687840089188797795139622),(737,127008023134409),(745,7627097201337585109571650724495408),(753,61149417013541459335671784744782839856),(756,1675403390463148084),(757,1675405039931916340),(763,2150183023526277184971203076702218),(766,134703866249397),(770,86322065752118),(780,15839330492),(793,28992077918),(800,14351864145614343323654),(801,8671005660219421343883),(802,14499438098204019736582),(803,14315123789751604543522),(804,963869287847886934),(805,14942159955973048975366),(806,15089733908562725388294),(807,15089887040847405711394),(808,299616552599009877521965965362),(809,20106865613482366968483541180318138385),(810,1121530463741853896),(811,576514084926357536),(812,3547451),(813,123709354041495),(814,127558852821193),(815,3186959),(818,7416311777694326096017),(819,14698496157),(820,3547409),(821,3186967),(822,986406529451376790),(823,549957784193497929607120731413282958934050),(824,132506923532469),(826,3416349),(829,3318049),(830,14499591230488700059682),(831,14647165183078376472610),(832,14794739135668052885538),(833,14499591248083033849922),(834,3187043),(835,16712097976),(836,10884029392041627942946),(837,1085496717980942542),(838,15503794215),(839,136343267491865),(840,4464548966684787441689),(842,38687840089184949303066638),(843,1094495119666118810),(845,20335034462),(846,117657945956491),(847,3547439),(848,282280554095039643588122443794),(849,133605831139541),(850,1445681871819456550),(852,136901547139241),(855,3547447),(856,3383611),(857,120410952876179),(858,129207784521866),(859,1121528814205984944),(861,576519582283063310),(862,11695686131284848214050),(863,80273610948709),(865,1896078671618916402),(869,3547457),(870,14647165200672710262850),(871,2028448957264014187361744988487686),(872,1855553418979311648),(873,3318099),(874,3318109),(875,14942313105852063088706),(876,15052993570294320398402),(877,1035908187906162790),(879,1089951383434608754),(881,1080944184179867760),(882,1116975727226069046),(883,12212194965348715659298),(885,8892398117600668303566),(888,2028404386284037923464322595741730),(889,3514703),(891,8929215044004330766538),(892,1121529913717514440),(893,702641815480746012),(895,4722789871818260496410),(896,1094503917571096746),(897,136905574195431),(899,3514711),(900,136904768422005),(901,13761780040724289822754),(902,3383643),(903,3416411),(904,3514715),(905,1040453024656056519),(906,1116972981198831736),(907,70730204160225928333607050),(908,1053922586415644778),(910,986402131404865678),(911,16711065657),(912,118211392749703),(914,15503908999),(917,1914089222441615402),(918,34760454700612563551961138),(919,15100805213),(920,436900847076179993),(921,888879638002563292213115723846),(922,9003020034147788226716),(926,13651113095330943262802),(927,3416427),(929,3481963),(931,53332488683545),(934,14315123789751940145186),(936,1090000867430719627),(938,1896045683048497174),(940,136903493386397),(941,1508769654561849426),(942,3023201),(943,11142315338119445266446),(944,287236849347309189185243791398),(945,287236849716500806075570118703),(949,1094507216106086607),(953,1062978719844090062),(955,3449209),(956,14832795848),(958,122408203798455938494070850),(959,1950129011422593056),(960,14430027911),(961,133605831188693),(962,134156258123976),(963,27918336094),(964,4722911475605470642232),(965,792348120785633650647557931040),(966,9187573055922657452232),(967,134156593750204),(970,14905419600110645796898),(971,121510196502728),(975,136123914096138966376498939951768081129482),(986,684627416971264024),(1002,12987016787981905813536),(1003,98967590600758),(1017,127558852591715),(1018,128107534688406),(1020,80273610948662),(1022,80273610948666),(1024,927821796849270862),(1026,14315123807345938333762),(1028,981864992377716826),(1030,1008886590141939808),(1031,98968060395688),(1033,11806492700365767835677),(1035,1121523315976626377),(1037,9003105606939157643476),(1039,990912328303329419),(1041,1657395039200673809),(1042,16711753912),(1043,134155184021683),(1048,136905037152437),(1049,120960977551507),(1050,71032730812578762820239498),(1051,316949223900487379383126261798),(1054,14765400237),(1132,133605361377478),(1133,1639370194860736556),(1134,1053963273782313166),(1135,1504255607157899334),(1136,196819561537603),(1137,196819561537571),(1138,113813011112078),(1139,21542994014),(1140,3383655),(1141,104576031423286146071388186),(1142,1616818657659502606),(1143,9150621011627119288416),(1144,576512433376854048),(1145,3088705),(1146,11806425166162566578193),(1147,1094503917638443206),(1148,3383599),(1149,53199119357155448965939336),(1150,27717009502),(1151,1117021357562339383),(1152,4722911482202540408888),(1153,508960090381549647),(1154,576514084926324768),(1155,120410617741466),(1156,133055538454729),(1157,3481959),(1158,38689869460746878073749542),(1159,136905506914492),(1160,16616688722534411512784511945324773386),(1161,35063091988392191936053318),(1162,3383667),(1163,14228775057),(1164,129758144512043),(1165,11142297321521979711530),(1166,269902968788123804504984715298),(1167,11806492730052581908512),(1168,8855419025868775497821),(1169,28723642462),(1170,14430052375),(1171,1080949679992578107),(1172,118210788794503),(1173,132505379897489),(1174,11142315338119512449038),(1175,111225898316026437010137136),(1176,1657454963591094320),(1177,1396182408629731366),(1178,14430052502),(1179,4722888963654916227154),(1180,1085493968262193286),(1181,12416606354),(1182,16375980203),(1183,599232500292500700848365093064),(1184,136905506832562),(1185,132506923581642),(1186,136905574195401),(1187,111829918476942290041921591),(1188,968361891083747464),(1189,3514721),(1190,2892097),(1191,11843386209406458495008),(1192,3481935),(1193,28412671679800195573694478),(1194,3449143),(1195,11142099159290017587238),(1196,2842939),(1197,3416379),(1198,15033442362),(1199,123159933100122),(1200,86322065752122),(1201,2028448957264014187371642338213922),(1202,123709890977999),(1203,15101305039),(1204,15101190304),(1205,28186771550),(1206,15101231311),(1207,1013422079767216174),(1208,15101305032),(1209,120410416455834),(1210,119861130412127),(1211,1008926723457204320),(1212,3481903),(1213,38687840089184949303033870),(1214,136905573769368),(1215,1040449725651321031),(1216,134155184021661),(1217,124825538748690652589318155),(1218,13355929156955920621615),(1219,5608490317826732245016),(1220,3383607),(1221,4464634531777025081376),(1222,9150666051479267770541),(1223,1508732266602610702),(1224,3449175),(1225,3383639),(1226,118210788909194),(1227,4722789847626051534862),(1228,136353803845689),(1229,14832853192),(1230,1117015867252219958),(1231,70730278001249820706291850),(1232,136354475016249),(1233,29319919527920163138961440),(1234,15839232093),(1235,2580791),(1236,136905506963634),(1237,1094504467595583658),(1238,3383631),(1239,599233709292125307270466224332),(1240,16175079645),(1241,1121531013564801249),(1242,1896072624640409638),(1243,136353804197974),(1244,123709890101302),(1245,16712098024),(1246,1099008064873668765),(1247,16644833409),(1248,990912328639307915),(1249,8929260079443331440723),(1250,126454307012669),(1251,133051376877629),(1252,13208413754460270542886),(1253,1040449725651320982),(1254,436900844592824345),(1255,121508115734677),(1256,118211795402899),(1257,3481969),(1258,112443752355270242096283730),(1259,1950085030084952078),(1260,129206173802669),(1261,1008919579853389968),(1262,3383659),(1263,1085490669390921744),(1264,3449203),(1265,3039547),(1266,16644513965),(1267,101716705247376),(1268,1035947767102824487),(1269,255044362147287244147764895758),(1270,94902890714777104454901799),(1271,1116976276444995642),(1272,1855553419247812640),(1273,136355549880488),(1274,1117015867252736089),(1275,1049465171444646094),(1276,16616688732438838669006218255830958086),(1277,14161445043),(1278,7626787720865035874071287012728888),(1279,995365892903387168),(1280,133605428469948),(1281,3416435),(1282,38687840053155602192662542),(1283,1040455773166575750),(1284,131955691208848),(1285,136349642858551),(1286,38687840102700145896063002),(1287,136347495784491),(1288,38687655585709916623675414),(1289,92368641532038),(1290,1121514518809747640),(1291,129207381893308),(1292,828750302635163671),(1293,13208332681418425950255),(1294,31435871654542306642878486),(1295,129207784136843),(1296,136905641001160),(1297,1058466322848465038),(1298,129207784661199),(1299,8265109701964690702432),(1300,1067474071389175989),(1301,11806492734450561318944),(1302,98416425255046),(1303,132506923581610),(1304,4722875446805901213728),(1305,15237528551830545948698),(1307,84122774093878),(1308,14764908605),(1309,134156593750236),(1310,284754923200821343185275166746),(1311,13651108582383788974135),(1312,120410617757896),(1313,136904701452405),(1314,14765490293),(1316,32644945066126123295170586),(1317,15839494325),(1318,1040455773166624934),(1319,11585073225236054728730),(1320,13355929156954310008879),(1321,163354646046384696539016463816118745096239),(1322,1062970470419497116),(1323,133606502260949),(1324,1103514963975757970),(1326,14764843069),(1328,35063092006408789468790858),(1329,2170475350252355925755882562535503),(1330,12618009843415447429145),(1331,1504255607157899278),(1332,4722848418613416312911),(1333,34154183757651457591156758),(1334,14832787656),(1335,16107307057),(1336,4722789853673432547357),(1337,131951059410991),(1338,16712106089),(1339,120406858768467),(1340,118211393183894),(1341,1094495120404332698),(1342,3449191),(1343,1040449725315760270),(1344,73450914556265487358607560),(1345,123709890977992),(1346,13208386729564038815782),(1347,1094498968963571890),(1348,1058466322848104590),(1349,13208337187767973437478),(1350,15101296795),(1351,1094498968963571858),(1352,128657491845258),(1353,14228750535),(1354,118211728728214),(1355,16926990832651539952484374),(1356,129757137445021),(1358,995413729310507158),(1359,113643749955257344492765209),(1360,119860593516682),(1361,14430126281),(1362,118211594543307),(1363,15101296791),(1365,16712007797),(1366,8486470661089399062662),(1367,16710967353),(1368,1117012568180719711),(1369,1013428127953846422),(1370,16175079636),(1371,119860592631862),(1372,981897978665754648),(1373,8539496120686536751460354921783334),(1374,15101173920),(1375,136904768364713),(1376,963883579619401744),(1377,117661569376302),(1378,1080981572138434655),(1379,9150666051479267508390),(1380,4422095179085708050017213064110130),(1381,129758144512172),(1382,9150675058121249792105),(1383,9150639029324163661929),(1384,1116991675178483832),(1385,13355924648408021327914),(1386,134704604553366),(1387,118207768813703),(1388,133605361377430),(1389,136905507037415),(1390,133605831123122),(1391,1094498968963555482),(1392,134155519877308),(1393,136905573867689),(1394,16712106153),(1395,4722803383716721393696),(1396,1062978719843696715),(1397,1049431082355728518),(1398,2028466290842674116885172300431366),(1399,15503794342),(1400,1099011915513651410),(1401,16376365229),(1402,8634067138824709456076),(1403,129207381631133),(1404,1080987619922919581),(1405,134156593365165),(1406,990912328840200339),(1407,2028466291749516060052333485178886),(1408,23287824478),(1409,64987548258139110620332170),(1410,1040449725517127830),(1411,287236849347507371761057022026),(1412,900821639964467334),(1413,136905305669845),(1414,129207784546506),(1415,129207784562893),(1416,7302553858654636807934968194465862),(1417,15906537672),(1418,134156593627341),(1419,871548477747684348347361263641),(1420,1089990971021230278),(1421,4722789852024635015190),(1422,1121528813870399656),(1423,3367548648892260790728930442054176270729756678),(1424,136905574195437),(1425,4722789854223926706202),(1426,4722789853673566847002),(1427,28455207006),(1428,24764219486),(1429,1855545176132223073),(1430,136904701657257),(1431,15101296793),(1432,120410617782474),(1433,13651113095330339184727),(1434,38690090763120168722120729),(1435,14430126215),(1436,9150675064173530349741),(1437,8707921672962785788108),(1438,1085489020929286289),(1439,123709823836370),(1440,124806650757288),(1441,1657395039200706577),(1442,2271889873848535090615370251567138),(1443,1013411633064902817),(1444,8560329705974331457736),(1445,16712097993),(1446,981902926401323098),(1447,136904768807138),(1448,136905372786914),(1449,6641602578041531351174),(1450,127008761233542),(1451,133606502310101),(1452,120960977617057),(1453,113643749955257346237980728),(1454,12322888965331752706122),(1455,16712007893),(1456,1099010266179010764),(1457,14228742344),(1458,1089998118048161993),(1459,127008023134415),(1460,118211795427475),(1461,12987016787982040104992),(1462,12685041810),(1463,1878064824006098994),(1464,9187559541275551695048),(1465,73753330487613782870368460),(1466,1121526064285843656),(1467,1094495670428213395),(1468,1121529914053157089),(1469,129207381868717),(1470,133605361377415),(1471,4722789847626051567654),(1472,4722911470105294929952),(1473,127008023109782),(1474,1121528264047296712),(1475,134156726722611),(1476,127558852591655),(1477,2454453842596057850413397265711122),(1478,16711852216),(1479,11437499272096421175318),(1480,1062978719844114637),(1481,120960976576539),(1482,968357492902936600),(1483,1040455773166551207),(1484,15101296797),(1485,810742502202212376),(1486,120960976576587),(1487,1053941280395296874),(1488,981868288160776225),(1489,810742502403670154),(1490,927840490828922958),(1491,127008023109779),(1492,2028466291749552967052931537059858),(1493,136905372819625),(1495,8929151935873978343439),(1496,12416508038),(1497,28714165179367012799029270),(1498,8892389113699881304268),(1499,262474119589653374185372729350),(1500,134704336044232),(1501,11806492700365230940177),(1502,129207784661197),(1503,14429634643),(1504,1035941169227751463),(1505,1117025764334338260),(1506,544757697290793403921059741836),(1507,6789122481387425939603),(1508,1008920122427318319),(1509,7933059319581545537686),(1510,14430027929),(1511,14430126233),(1512,14429659219),(1513,11806425166162566520849),(1514,14832697501),(1515,129755795390621),(1516,103916265373852),(1517,2434166482744992868098160277864488),(1518,8265123242997524987979),(1519,17115737447974693725267195275279278097),(1520,11437499272096421175334),(1521,1666456664415027250),(1522,128646484713515),(1523,544988887534764064),(1524,1666456664482406450),(1525,8264825958691867410464),(1526,1008905284121591904),(1527,544988887534731296),(1528,1085494518957662409),(1529,54408008319304680359378960),(1530,1117019159478525991),(1531,133605361377481),(1532,968389380619190406),(1533,14430052505),(1534,38687840089184949303066662),(1535,132506990485680),(1536,1094504467595583690),(1537,11806492730052850343968),(1538,11437247068317056942099),(1539,492779050709281475661369049026094690590758),(1540,134705208270977),(1542,91282533492991351870316558),(1543,131953811923116),(1544,16644964481),(1545,12322888963682485264398),(1546,136905641304271),(1547,1697927432289845296),(1548,106390195037559124553965600),(1549,1040455772965273766),(1550,1914089222441812010),(1551,1062978718568915114),(1552,7505328435577908255056601729613842),(1553,8966135553199758000274),(1555,1085496718316142761),(1556,1085497267401220272),(1557,104575662488404121520398365),(1558,112443752355270242096021554),(1559,4722803383716653826077),(1560,963137300016976988774896648198),(1563,136904701452472),(1564,1121523315037012152),(1565,1085491219616415760),(1566,1013427569674297391),(1568,132507057684680),(1569,503637843795665278203456558679590902759458),(1570,4125801216374089959042716313193170709441216546)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2398282 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2a251acc3d0b65 0x71431c8a3504e6 0x291e55a889a8153 0x174c5234a5b84a2) (w 0x1a6447c87770ea6 0x18a42f98a5b047e 0x18e413982df113a 0x1f8426e82ef038a)) (q (w 0x226a2e9c0a905ea 0x18ac2c6859b01fa 0x81461e823e81fb 0x1aac4bc80fd1132) (w 0x1f8426e85d31266 0x71405482ef05ea 0x226c2a3879e8153 0x1ddc517860d056a))) (q (q (w 0x80c0fe85e11312 0x176c36086c503f6 0x142c185897b17fa 0x200c44a886f187a) (w 0x9cc44e82670c72 0x3f40e0889881fb 0x266405488970c72 0x21144168073113e)) (q (w 0x305c4fe40fd90b6 0xdfa0e0c639187a 0x15ec2c984970772 0x1c9c37481b9130a) (w 0xbac4fc864b0c9a 0x1ac44ee898311fa 0x9cc18586950d82 0x226461e83b984e2)))) (q (q (q (w 0x70c0de86f10382 0x9cc44e80fd0376 0x200c44a886f04ce 0x266405488970c72) (w 0x21144168073113e 0x178c44e40fd90b6 0x80c0fe864b0cde 0xba417380a503f6)) (q (w 0x1ac448a89d30566 0xc2c36086c71312 0x22544378899187a 0x6ec05488971006) (w 0x18e451a81bd0386 0x1b0461e830a8153 0x2a410282e70d62 0x227c4cc863901fa))) (q (q (w 0x216c422882d00e6 0x3f61b188f68153 0x70628585f31835 0x18aa24bc4dd1731) (w 0x125c3f0459389ba 0x216c05485d385ea 0x131c27f40a980e6 0x243c26e87e08bc7)) (q (w 0x25c234ac2ef05ea 0x184c27f869986d2 0x2262374c5ed0316 0x225c1dc879f95b6) (w 0x2ff40e281c3037a 0x2114401889510de 0x150c370833a8773 0x27e432685250a52))))) (q (q (q (q (w 0xad460380e1112e 0x80c0fe86f112f6 0x9c44d485010772 0x200c44a886f04ce) (w 0x23a44c488f9108a 0xc2c36088fd13ba 0x8143cf88968677 0x16cc17383b9838a)) (q (w 0x1b0435888450676 0x5e461d433b8616 0x301c14188968a87 0x225a3cfc5010bda) (w 0x26a43cf81c516f2 0xac23cfc89b04ce 0x27743cf82e70772 0x23e44c486b111d2))) (q (q (w 0x226c2a183090d82 0x1ba43e0833b0c7a 0x211442d86950502 0x20b40548073187a) (w 0x179c24a84048503 0x1bf428285cb0b9e 0x192c3268c430e4e 0x294102820303fa)) (q (w 0x23f45c78a4f05ce 0x6f44c486b1122a 0x16cc36081c50386 0x13fa19dc2730616) (w 0x10161f383b992e2 0xeec44c44958316 0xb9c0e28205112e 0x2624358891517c2)))) (q (q (q (w 0x1f042a183090d82 0xcec31e889b092a 0x1804401889510de 0x2114139882d187a) (w 0x25d4564433b8ba6 0x226c26e84c70c7a 0x62c4b4849509fe 0x174c19d82c10f82)) (q (w 0x216c140889d04e6 0x1ce0548073108a 0x592054ca8d0955 0x8c42c342818a16) (w 0xf944954231844e 0xeee10282e68677 0xbac17380ab050d 0xa8414e8626850f))) (q (q (w 0x7062d081c0892b 0x183430884310bd1 0xcc619885988863 0x2f5a2a1c3a30b31) (w 0x1cec2a745b387d6 0xddc52845d38c9e 0x6560ca84fe8bcf 0x1f6234ac07b0481)) (q (w 0x93c51546e98586 0x1e7e19585328e4f 0x200e3eb855d10a1 0x20b6189831708bd) (w 0xbe212cc2590621 0xccc50d42f98d7a 0x17542eb80968d7b 0x15862b0861a8bab)))))) (q (q (q (q (q (w 0x8b435b45d78652 0x1a3c3dc4897846a 0x944478468f9416 0x23e60068ba291d3) (w 0x24ae2fd82d30c2d 0x16e24bdc5a1183d 0x7144cb49839652 0x23542cd88d0932f)) (q (w 0x11bc25f89629333 0x1ec502496388ea 0xb0c3cc49dd849e 0xc3412789fd8f5e) (w 0x9442db4a05861e 0x1f543ae8108946b 0x291e1d683f08ebb 0x29463ea894d123d))) (q (q (w 0x1b6252dc9e70c35 0x21da25ec4bf097a 0x12fe18b887114d2 0x149a449c63f1125) (w 0x263c60948ed91da 0x48c3ef498f838a 0x14543054a5f9102 0x2ffc4ed460b8a32)) (q (w 0x2a6e2a8861a951b 0x54a554c4b50cad 0x3c5f94ac980de 0xbbc11c4b298012) (w 0x2e8e038814e96f3 0x53a564c2fd1591 0x442266c4cd01a6 0xbec0a84bad81a2)))) (q (q (q (w 0x283c46840d181a2 0x2fce17a8792941f 0x2ff62d182fd0a91 0x301e31c82511701) (w 0x2c8a474c63d11d1 0x19143304c0b84e6 0x5fc3c94c178102 0x17c430b4c1b82ee)) (q (w 0x7145454c1f85a6 0xb0c23b86109517 0xccc29446118c7e 0x30ce03a8244984b) (w 0x223a374c6e90fe1 0x2b4261ac8430586 0x1bea61dc7d70586 0x30f60068009001e))) (q (q (w 0x30fe16a85590c29 0x311e17e82fb02bd 0x1b8a624c4d30c55 0x312e0068009001e) (w 0x173a626c1770fbd 0x29c2627c27307fa 0x24ea628c63f02ee 0x49c32540c38186)) (q (w 0x2c2c2eb4c53824a 0x12b61fb84ac8baf 0x21aa62ac1c51509 0x2d6e431886716b6) (w 0x315e435820511a1 0x233262cc80f1845 0x1e7262dc867040a 0x1f3262ec88b04a6))))) (q (q (q (q (w 0x2d0462c4c5f82fa 0xccc4634c59801e 0x1efc244888e98c3 0x1eec244886a98c7) (w 0x54c21e80d698cb 0x203c4d44c67829a 0x31ae2cd8aca98d3 0x2d4a636c9f30239)) (q (w 0x2bd25a9c00d0012 0x18ac2ff85ab086e 0x2b542ff45ab8c52 0x260e29c898295ab) (w 0x1f8c3f585e70fbd 0x31c65f5886a98df 0x11604f836b0089 0x31ce3d7807b111d))) (q (q (w 0x2baa5d7cbaf0f59 0x3cc5ca4aeb83f2 0x304e2778c12972b 0x208a228c4ed08a1) (w 0x139461548238c7a 0x247e31e891e89cb 0x872274c4e91831 0x13545b9421d8c6a)) (q (w 0x14fe28a853e96e7 0x165a59cc1b71671 0x67437845978a2e 0x135e0c784d68de3) (w 0x27e2198c5170661 0x18fc52849f9833a 0x5e0cd801694a3 0x23aa274c63709d1)))) (q (q (q (w 0x17cc5b948eb89da 0x306631e8a3496e7 0x2e02393c6390e4d 0xc9c4cf4b818c72) (w 0x116e22d8423086a 0x23e210ec21d1151 0x48c3f5422b8456 0x30ae0868b23133f)) (q (w 0x216a63ac5c70af5 0x20b443749ef93de 0x43461588a6905b 0x1fa409188a49857) (w 0x216c23b885e98ef 0x284e509811890b7 0x1c341748b870a75 0x105c2cf470d8d62))) (q (q (w 0x29340f68c6c970f 0x105c2534c6d823a 0x2ace55983e298f3 0x22b22e1c5c30651) (w 0x2fb210ec8a5043a 0x19263248ad108ee 0x235444d84771169 0x31f642d886a98f7)) (q (w 0x23aa63fc4b71159 0xbbc5244c818246 0x32160be87ba9907 0xc3a316c58d0c59) (w 0x9444c146a58d4a 0x54417d800e990f 0xf401f8bd51592 0x1c2c218400f819a))))))) (q (q (q (q (q (q (w 0x322620685dc8e17 0x12a2645c18f0299 0x239c16e4c8d89a6 0x10941928aac91cf) (w 0x6740cf85ce955b 0x324623b889c991f 0x962556caad08cd 0x8a459c4259859e)) (q (w 0x2a7a167cc6b145e 0x1b043c54c9385a2 0x8a4635478b91fa 0x188c6144c95945e) (w 0xa6e14d88269853 0x2fe05f80c10bbd 0x1e421e3c3c70731 0x1bea413c17f02fa))) (q (q (w 0x9b40b84c9782ee 0x2bcc17f86289933 0x229427688869937 0x22a4276888a993b) (w 0x328627687a0993f 0x25b2644c5f31911 0x28c2651c035081a 0x3296318853905a2)) (q (w 0x25b4653c40d08cd 0x23d45f9879a9953 0x2a9425348f5861a 0x6dc11a85aa954b) (w 0x2bd42058bc30b5a 0x1cf22d5c035098e 0x102c2cf45ad87ee 0x2fce21c81128e7b)))) (q (q (q (w 0x223a57ec13515f9 0x23d244fc89f09de 0x4dc40f48f58c62 0xd4e1b28352903f) (w 0x32ae42c84ed10b9 0x2e9c4ca81a71499 0x13b44174ba78692 0x32843ce482f9056)) (q (w 0x1f7c27687e29943 0x2bd41ca84a6995b 0x2f0c1d785aa995f 0x278e4f18a4e8b57) (w 0x25b22d5cab50b55 0x32c61ed83cf16e6 0x235c3f88a3d10d5 0x329612e8ca49967))) (q (q (w 0x215442687990f72 0x28f44314cb590a2 0x61c0b588c90fd2 0x7144994cb7806a) (w 0x32ee0b987909973 0x32f63c981790f61 0x32fe44484ed114d 0x12a2660c26b1265)) (q (w 0x2bd2661c46702b2 0x1e4a57ac3270822 0x5a2662c16f02f2 0x32e44634cc7811a) (w 0x3dc2b64cb990a2 0x32ee65d87b09993 0x332e3d581790f99 0x33360d081ad158d))))) (q (q (q (q (w 0x21b43ff8bdf10b1 0x11ac4f5832b00f6 0x25d455b815d105e 0xd40c68ca102d6) (w 0x223427688aa93d7 0x277452f82ea89db 0x6a25efc2f5040a 0x13bc3ef41a9826e)) (q (w 0x13bc44647e18fc2 0x32e441c4ccf913a 0x211427788429073 0x1efc27787c0908b) (w 0xd2e1a5878099a3 0x208e3cd882310cd 0x13bc07280cf10b1 0x333c669c84500e6))) (q (q (w 0xd266ac7e119a2 0x1a3454b4cd792e2 0x194c1298205193a 0xfa465083e7193e) (w 0x25d449a80db006a 0x2ae44178ab7058e 0x335c1b18bcd1956 0x194e5588cbf12ea)) (q (w 0x194c66b8b4b1211 0x2f7c655465392ea 0x1b04358882f152f 0x1b043588a9697bf) (w 0x61c656882f0e4e 0xfb427f8ca102d6 0x2ac455b80350c62 0x32845ef8bd28d63)))) (q (q (q (w 0x5ac0c3818d195a 0xb1c01a8c9f0c62 0xd435884ff156e 0x1ac665f86531562) (w 0xd43588b2f1571 0x2cbc01a46b18ca6 0x1bf448a8c208e4f 0x21c4403864d0d82)) (q (w 0x384091811f061a 0x33c51e82f501ba 0x1bf6019863104e6 0x243a438c40d0b3d) (w 0x18ba54bc5ed12fa 0x2ad42fc897d1642 0x14445964ab1806a 0xebc41882d7152e))) (q (q (w 0x28c429b861b07e6 0x5ac0c68ca104ba 0x327c55b8ab90582 0x13fc39386311562) (w 0x20c601a86530d62 0x20c464e85ad0b3d 0x14dc48a86130bc2 0x9745e98a310d82)) (q (w 0x2a5c2768ab1193e 0x5ac0c68ca10582 0x1ac439384ff1572 0x32fc4ba80350c62) (w 0x24222d6c653156e 0x16b43588727152e 0x2d9a2d6c9750ca6 0x259c01a46539946)))))) (q (q (q (q (q (w 0x32a2418c5ad0d63 0x32c401a4967954e 0x1bf628186fc97bf 0x233446387ed10ce) (w 0x16b41ed88d310a2 0x308601a818702d6 0x1fa44318123196d 0x327e01a8187114a)) (q (w 0x23443f886fd10d5 0x61c0b58acd0a72 0x2b3664f8c21006a 0x1eb43c986fd0f35) (w 0x2b34518825d0f52 0x16b41ee8631193e 0x308401a818702d6 0x213465287988dfb))) (q (q (w 0xf7461086fd10aa 0x1bf60b580350b5a 0x1f3c3d881231479 0x1bf43dd87c30f72) (w 0x2f7c2888c6d0852 0x1c9c34785ad07b6 0xd40c3816b1062 0x13fc01a85ad12da)) (q (w 0xcc0398831006a 0x20c626d84fe8dfb 0x10d421d8b670ca9 0x194c2888160959b) (w 0x2cfa329c5ad0696 0x194c32a8437159a 0xd44b683db07aa 0xcc03985ad0dfa)))) (q (q (q (w 0xf9c54184fe8b5b 0x105c20585aa8ca7 0x16b401a84c711ba 0x1bf64b280348b57) (w 0xf3c194840b1549 0x1bf637e803507aa 0xd22d5c5ab0b5a 0x2a9c01a4965898e)) (q (w 0x186a552c5ad12ca 0x6bc16b87250aca 0x189415282ff0366 0x2dc41d7881f0c32) (w 0x237420c8aa5126a 0x1c9c27f81871562 0xd42d586fd12ca 0x25942d642a58b5a))) (q (q (w 0x1f846698cd08b57 0x333c27f81870316 0x16b401a8ab515ea 0x1ca37ec2a50b56) (w 0x163431285e1153e 0x1b1c3bb89d30b6e 0x2b045e9825d0d8a 0x62c0c68cd11416)) (q (w 0x2b1444f88450c62 0x16ac15280350dfa 0x9762d5803509fe 0xd41ed82c310a1) (w 0x227e13988668dfb 0x1bf446985e10ca2 0x23544288bdf16c2 0xf3c2d582a51136))))) (q (q (q (q (w 0x194601a825d07b6 0x1f3c3dd844d171d 0x18c454f860f0f72 0x11346598854889b) (w 0x1b0436289890eee 0x46c34788f500e6 0x241c0b581870316 0x2f7c2f0843709fe)) (q (w 0xf543288b6112da 0x9741e783db07ba 0xa942d680350b56 0x334c54b8cce84bb) (w 0x131c12e81870fc2 0xa9466885ad006a 0x16b401a84c709fe 0xf6c1ea8b70854b))) (q (q (w 0xd4263825d079e 0x178a12ec2a50b5a 0xd412e82a58316 0x2e6401a425d8b5a) (w 0x16ae0e28c9e889b 0x24d42068abd0651 0x3cc01a818b179e 0x62c32945ad92ea)) (q (w 0x194e0fd86a48ca3 0x44c08b829f01b1 0xca454a8b0c8d4b 0x119c12e850b081a) (w 0xc645db46fd926a 0x38408f819911bb 0x28f45f085cf01ba 0x1bf427680cf04e6)))) (q (q (q (w 0xfdc3608989122a 0x20bc2338c9d05ba 0xb040ae89eb1956 0x61c0c68cad1942) (w 0xd42b5863102d6 0x2ae455b897504ba 0x2ecc0e28c9c819f 0xda41b18cad11ee)) (q (w 0x97401a897109ba 0x20bc6558ab9156e 0x38606780c481bb 0x3844b8892501b9) (w 0x25c206ec975006a 0x37406280e19212 0x33e4ba8035019e 0x33c2d680e10e4d))) (q (q (w 0x2e1a067c03512ea 0x2ad206ec0cf17ee 0x9742638a3b0be6 0x58c37e40e1806a) (w 0x2fdc20b80dd120e 0x2bbc54040dd819e 0x284429b81bb1782 0x13bc072816f1462)) (q (w 0x2b0c16087e104a2 0x33442268ac500e6 0x18c407080dd108a 0xd406784c704ba) (w 0x2e3c4d38a4e81bb 0x12ac2058a9481c3 0x3140ad815d1986 0x2e62062c035098e)))))))) (q (q (q (q (q (q (q (w 0x37208fc035098e 0xd406784c7165e 0x47c0628cd481bb 0x33c15280dd019e) (w 0x33e35880c5806a 0x1cc01a80c512ce 0xf6c65a40dd8066 0x47e01a80c507ba)) (q (w 0x1a3c2d582ef0ca5 0x2c2c08f86290b16 0x119c5c184370a1e 0x29bc553816b14f2) (w 0x1c9c4b7896912da 0xf3c12e8631019e 0x3141ea83dd07b6 0xcc03980dd006a))) (q (q (w 0xe3c26380a88067 0xd412e80c50066 0xd66628cba8067 0x2a63dd816f0fb5) (w 0x11aa062c2050f95 0x1d1a015c02b004e 0x33e45087c3088a 0x1efc631817b15cd)) (q (w 0x37601988830f3a 0x47e441817f0f39 0x1ea212ec17f0f41 0x5f43e5444d82fe) (w 0x13be580853a89db 0x22ca2d5c3e709b5 0x5e43d1444d889a 0x9122d6c8270f8a)))) (q (q (q (w 0x18c601981c50d36 0x1c62329c0330cad 0x8442c3469b8106 0x10262048a688d63) (w 0x5bc16882051419 0x1f7c3df888905ea 0x1faa37ec88f14be 0x1c9e0198a690a76)) (q (w 0x1c9a3a3ccc90029 0x1c9e01987870e1e 0x1f8601986fd0001 0x1b2c3f18bbb0f41) (w 0x29cc01986330e4e 0x118c1fb87e10002 0x2fec01983e306c6 0x25c426a84b11362))) (q (q (w 0x18e444747e189ba 0x20be31c88ac904f 0x3042422c3471251 0x1f863f088f59362) (w 0xfdc35c871109c9 0xbd41028bcf05d6 0x297c3ef88890dfa 0x1ae64df88831102)) (q (w 0x1f6237ec03311f9 0x1a3c6158b1b05ea 0x119c5e7826701b6 0xeb427184351912) (w 0x24560198001137e 0xd145e683eb01b9 0x1f2a06ec4b117aa 0x252c45988d1162e))))) (q (q (q (q (w 0x2496019892314d2 0xcc450844515cd 0x16b44df89251253 0x2f541a28bcd07d6) (w 0x12c42e183f701ba 0x245426f84e1137e 0xd1c49c40dd8fc2 0x1cc43df4939979a)) (q (w 0x2f5449c873198c6 0xcc26f84b11106 0x249625889249273 0x29a4276c4ed1165) (w 0x26fc25880cf124a 0x252c27c88b2924b 0xcc258892314d2 0x259427c88a092cb))) (q (q (w 0x26fc491894b0962 0xd1c34d49678066 0x46c5ea844d02d2 0xcc2588a69093a) (w 0x93412489f88d37 0x2dfc158807f00fa 0x81416181c50c62 0x22b445388a5108e)) (q (w 0x1abc4b3869b1146 0x12fc3c386330e1e 0x24940c180f308d6 0x14343a383f71272) (w 0x12c4000891501ba 0xcc66487e1137e 0xcc35c800081bb 0x22cc64087e4897f)))) (q (q (q (w 0x248c387894b09f2 0x1ae64df80330f0e 0x81409182f50265 0xcc45987e517ba) (w 0x1ae635c84be8267 0x1ae44568be71141 0x237c3f246b98066 0x23ac23181230656)) (q (w 0x1c9c38786f307ee 0xcc1bb87871246 0xfdc5e784ec91bf 0x2282393c72711be) (w 0x1ae439387e302ee 0x1f8425889bf097e 0xd145e68730897f 0xcc258888317aa))) (q (q (w 0xd145e684ec8d73 0x22cc4668bd50faa 0x12c44918a691296 0x170c1fb89bf0066) (w 0x1ae635c84e109be 0xd145e68ba11251 0x12c435c88a117aa 0x12fc06e87e1137e)) (q (w 0x1c9e64380008d73 0x221c019888b111e 0x1c3c34d4731937e 0x11ac019878712ca) (w 0x1cc4492818301e6 0x37466487e1137e 0x14343a383f7097e 0x2fec5ea40dd8d72)))))) (q (q (q (q (q (w 0x12c425f80dd019e 0x3bc08940cf8fc2 0x281c19440dd819a 0x142c39283b30d46) (w 0x249c18640ef86ae 0x18cc365868f123e 0x41f38bfb0066 0xcc26c84d50652)) (q (w 0x28c1618b8a897f 0x4f429d830d051e 0x19d438786cb0432 0x18cc591831b11e2) (w 0x1f9409182f50f0e 0x12c425f88af1172 0x26fa051c0330b82 0x2ffa051c0a311ea))) (q (q (w 0x23bc385413d8b36 0xbc4123813d116a 0x202c457830d0622 0x1b2c3ba89a11172) (w 0x1704077863311fa 0x137c19489bf019e 0x28c01984e109ba 0xecc35184e28147)) (q (w 0x2147c3570a16 0x25c41f388a911d2 0xcc26e87e305ea 0xc72051c0a31142) (w 0xeb4271431d8646 0x19d62cf8435097f 0x33c34dc28f063a 0x26fc4ff46b989e2)))) (q (q (q (w 0x2385c03309e2 0x1c2c051473194a2 0x19d64b886748147 0x19d4385c3e70639) (w 0x3f21abc59b06ae 0x3f6147897106d2 0x25c401984ef0fc9 0xa3e258859f07ee)) (q (w 0x248c388853b1979 0xfdc19283e317f6 0xc74019836308c6 0x33c25880fd051e) (w 0x268418540fd8146 0x4f4215824705de 0x1c9a147c59b1546 0x1b0414788b50066))) (q (q (w 0x2f5407788b111fa 0x3f426e84e11172 0xd5a07ec033019e 0xa3e4df8c1109ba) (w 0x1f8c1f181730f41 0x3f445084d509ba 0x3f606780a3051e 0x3f21abc1770fc5)) (q (w 0x4642d644ef8d72 0x2d040f781f104c2 0x10ac17d814b05fa 0x2cec1948aa3027a) (w 0x1384278816b0b36 0x944185414b89be 0x3cc62f868f0ceb 0x161c108805702d2))))) (q (q (q (q (w 0xbbc0a482fd06de 0x2a8c1fb842b0936 0x4270816b0962 0x30cc0b441498066) (w 0x20e407981c505ca 0x23544638c5f10a2 0x163424e8c190236 0x12c4551814907ee)) (q (w 0x1c4447e87530d82 0x18cc357869f1246 0x2f54077816b051e 0x28c07e84ef0296) (w 0x33e01980cf0002 0x2f540678bfb1741 0x28e05180fd09de 0x33e2f686990c25))) (q (q (w 0x11ac14e80f305ad 0x26a4644852b0e6a 0x2b9430986871276 0x176a07eccc90bda) (w 0x332407e850d1276 0x28c06786870bda 0x176c20d893a81fb 0x2f542ab850d13ee)) (q (w 0x17b4309868701fa 0x276417f40fd8146 0xc7439a8797053a 0x10d434385ed019e) (w 0x22d431e8a308293 0xa3c31f8656851f 0x1a453985ad0066 0xbec14f812d029a)))) (q (q (q (w 0x57405982d7034e 0xae45e680f90002 0xd943fa80330836 0x52426e8bd50ab6) (w 0x12c407e8adb13ee 0x184c29b8ae50d0e 0x1432051c0a30bda 0x80207ec7470b86)) (q (w 0x5262858345172e 0x166c2158aa30651 0xd963478310851f 0x10ae01981230e19) (w 0x13be3d381c50f31 0x170e12f826102bd 0x2faa1e0c0330781 0x2aea32bc85f190a))) (q (q (w 0x10d42cf46998586 0x231c0e288508d73 0x21ac31c8a688e1b 0x219442e84b1019e) (w 0x136426a80fd07ee 0x1d5c1f48822819f 0xf9c43385390d32 0x40a48863038a)) (q (w 0xcc41f886b0c72 0x216406789711696 0x2f4432b40cf8146 0x2194258886b14d2) (w 0x102207ec95d10b2 0x219a0a4c8650a1a 0x1a1c38182b90e62 0x217c25887db02ee))))))) (q (q (q (q (q (q (w 0x5241af80330bda 0x12c44ae80fd0bda 0x28c067885910ba 0x3f4067869a81fb) (w 0x2f3463289a28293 0xd8c0a582ef048e 0x1384258828f027a 0xcc0518bd509be)) (q (w 0x16e434c87568297 0x52c433853904a2 0x21ac31b8001038a 0xcc05180ef10c6) (w 0x217c07e8149107e 0x532077c0a3019e 0x253c1864149821e 0xae42cd854905de))) (q (q (w 0x1f6c0bb86870caa 0x17b442f84b1063a 0x219a0a5c03312ba 0x156c2c68c850eba) (w 0x184c24a82d30a6e 0x2ff45718b410d0e 0x217c258814b17aa 0x3bc56d80b30bda)) (q (w 0x28c42c80cf01fa 0x33e13385de8147 0x22d2077cc4d1105 0x1bfa07ec7ed02ee) (w 0x166c30c414b8066 0xd7e5a08c68851f 0x28c2cf86b9127d 0x115e01984568813)))) (q (q (q (w 0x13da27dc03309f5 0xcc24f44f78066 0x1276019849c893f 0x13e224dc0330935) (w 0xcc27a44f98066 0x1176019845c89eb 0x116222fc03308bd 0xcc25044598066)) (q (w 0xefe01983be8943 0xf0a1dec0330779 0xcc57343c38066 0x1a6e0198b6a8caf) (w 0x2cd235cc0331635 0xcc48046ff8066 0x18ce01986328e4f 0x1e1a398c03312d5))) (q (q (w 0xcc49147358066 0x1d760198b268eaf 0xd823c3c033160d 0xcc59243618066) (w 0x1a4601986908fc3 0x1622000c0330001 0xcc08345898066 0x1f8e0198904820f)) (q (w 0x14ea399c0330e65 0xcc486453b8066 0x20e601989369047 0x29c246fc0331399) (w 0xcc22a48f58066 0x23f6019895288ab 0x2e02480c0331645 0xcc5f749058066))))) (q (q (q (q (w 0x24560198be6921b 0x23c2086c0330219 0xcc61748f18066 0x24960198b7e9247) (w 0x263a494c033132d 0xcc55449378066 0xc6e019831a9273 0x301a4a7c03318a1)) (q (w 0xcc47449538066 0x25960198c0a91d3 0x1e22042c0330109 0xcc41647898066) (w 0x239e01988e6905b 0x1e2a4b3c0331305 0x7bc09f40338066 0x25ae54184088f17))) (q (q (w 0x11724b7cb210c49 0xccc22f49758e0e 0xf842dd8b3a9307 0x16dc112853e931f) (w 0x1a40a749978b72 0x120c24386d89347 0x121e15082d68907 0x24d3c32b0781)) (q (w 0x81447e49cd80f6 0x253427d49eb86ee 0x18ac1d783f2929b 0x13e41d285b693ff) (w 0x2ee2503c71b0ea6 0x283630d86170ab6 0x1592508c4b509f1 0x89c3c54a318fea)))) (q (q (q (w 0x75e0eb823e8f17 0xb7251ec5f90e05 0x81446d494d929a 0x14fe0f0853e91b7) (w 0xc2a0e7c1d7039d 0x192c0d582bb05e2 0x6f40e181fd0406 0x1b2c34f82430482)) (q (w 0x5a404e811283af 0x1eb404ec0cd0256 0x1f3c0bb87ef02fe 0x1b7a528c16b02fa) (w 0x44a52fc0870106 0x1bf438d4a71828e 0x34c19d4a7989ea 0x18aa552c1131503))) (q (q (w 0x29c408981451262 0x234c12886fd0ea6 0x4b436f803b154a 0x20ec5288a5f02d2) (w 0x1fbc0bf87ad0c7e 0x5ac0be87cf02ee 0xb0c30d88d69263 0x9c44884a518572)) (q (w 0xacc15a82f105e6 0x16e429b8a510616 0x1bf436586af0ea6 0x207443d88c10c66) (w 0x1b7c02380db0c7e 0x5f43e780ed01e2 0x20ee41d88d304a2 0xcea488c3950ccd)))))) (q (q (q (q (q (w 0x20ec540814f09be 0x1b7c034812d10d2 0x214c49880ed01e2 0x5fc3e787ef0f5a) (w 0x1b7e0b5817d02ee 0x20ee31b847714f1 0x44a498c379093d 0x13fa528c4ff139e)) (q (w 0xebc2c34a5f89ba 0x5cc1f487ac94e3 0x22dc26e89710fde 0x1b2c3194a798dbe) (w 0x1b7c27f88b6954b 0x53a36fc16b14f2 0x323253cc069025a 0x8143f04aa9825e))) (q (q (w 0xce31c80329563 0xf1a55bc63f0fc5 0x264c22c43c7874e 0x2ae61fe814a9327) (w 0x18a255dc3fd0941 0x2b062fd8617053a 0x298a4f1c9e3128d 0xea41cc4a638a06)) (q (w 0xef45ce845e9587 0x1aac35689510e0e 0x2b1631f8bec8d57 0x18fc18482f50fc9) (w 0x18fc31e88b4959b 0x18a2573c96d15c7 0x294c424497d92fa 0x21cc45888b3116e)))) (q (q (q (w 0x3042529c63f115e 0x21aa580c9bf07b6 0x18e446b4b078c72 0xca426a8b709617) (w 0x2c3657183d5079e 0x101c10985f91279 0x22c2586cb01161a 0x18f44694b178c7e)) (q (w 0x226c1fe88a89637 0xa7447c4b238c7a 0x18a447ccae50c2e 0xca42fc84d5127a) (w 0x2c0457183d5079e 0x24f447c8626964b 0x166c58084070bf2 0x22ca47ccb0d164a))) (q (q (w 0x18045294b0d8c7e 0x2e343c180010572 0x257428685af0c4a 0xf441948a3d0bf2) (w 0x2c841ed8b0107ae 0xf5c1e883290bf2 0x10ac3604a539602 0x18fc5e48acd0fca)) (q (w 0x10c089800102d6 0x2ec16b895d000e 0xbbc15c829d1276 0x10f45c68bab0bba) (w 0x18642588bd5086a 0x28bc2cd8a3b0a1e 0xca42fc8a3d14a6 0xf6c1eb83d112be))))) (q (q (q (q (w 0x22da021c8f91602 0x18fc42448f98c7e 0x2b3631e8c4a94a7 0x2c042fc818b12f9) (w 0xf3c194896909aa 0x10e0218ae307aa 0x2dec314829d1599 0x2b141ed8acc879f)) (q (w 0x2b9430b8af3053a 0xf562fc84cb0c52 0x101a4bec55b0045 0xf561ea8ae707aa) (w 0x10a169c2d30c39 0x2342021cb0107aa 0x18e43f843d58c72 0x267a566c123030e))) (q (q (w 0x18f4433499f8776 0x267e4cf88a695cf 0x22a2580c63d0fd9 0x18f43e64b258c7a) (w 0x2cd631e889a964f 0x10c1ef83dd15c5 0x10c31f88828087 0x2cfe31f88ae9677)) (q (w 0x26be2f6861f135d 0x26fc4d480c30bb1 0x71413987608187 0x1ec31f87a28ec3) (w 0x8145864b4b9676 0x2b8c1778c9505d6 0x39442a42eb92ba 0x2c1a5b5c6390fa2)))) (q (q (q (w 0x2b345244b7f959a 0x24143d74a49960e 0x2e1e26c82089703 0x232a5c5c63910a9) (w 0x48c5734b8d8c72 0x2e6631e88c6972f 0x222a157c2af08ad 0x21425cec0430c7a)) (q (w 0x64c27f4bb381ca 0x2b941e7419389ba 0x1d6a1e7cc110c2e 0x1d6e1fe84eb0a06) (w 0xee60c683e90771 0xd8c2998bb11049 0x2cbc5714bb186d2 0xbd44f18b1a976f))) (q (q (w 0x2b9c4288a970bc2 0xdbc1bb88cd079e 0x2edc592863d1822 0x2b8c27f81871602) (w 0x19c0328afe879f 0x19a438780930942 0x1ec1df86f50dda 0x20641e7800114de)) (q (w 0xcd4592816b117e 0x2c0431e87ab065a 0x2e5c57184ff030e 0x2b8c27f81871602) (w 0x2b8c27f818d164a 0x2b8c0c684fe80cb 0x24e4e683c080cf 0x30441fe8a971635))))))))) (q (q (q (q (q (q (q (q (w 0x12ec367418d964a 0x2bb4250849b0242 0x37c071847d08e6 0x26440c6845f08ae) (w 0x24c37686ef0e1e 0x19c3d581871602 0x22fc43c881900ca 0x2c9457184ff0c7a)) (q (w 0x2142032cbb7164e 0x2b9c17a8123149e 0x24c58086f50cb2 0x2c9457184ff030e) (w 0xebc2d28b1b0c7a 0x226c608893507e6 0x10c31e87ab00ca 0x2c6206fcae3154e))) (q (q (w 0x282406f832b152e 0x2edc032889b00ce 0x19631e8c110086 0x19e2fd829d15c1) (w 0x1940338b4709fd 0x1b8a033cc1115c6 0x20cc37b881f0e4a 0x20941f98565074e)) (q (w 0x10c03386870c36 0x2b8c1f180651822 0xebc52a40678c7a 0x64416a882507e6) (w 0x6d457184ff0086 0x27fa06fcc110366 0x12ac0ac82ff126a 0x38e57184ff0086)))) (q (q (q (w 0x6d40718aa71529 0x61c57183e30366 0x19c571806509fe 0x4860e2800081c7) (w 0x2e6419986ab056a 0x7a4428853301ca 0xd8c1b488250572 0x2cd437b83a70652)) (q (w 0x17b406f8b2701c6 0x30441f1806715ca 0x19e0328ae30c7a 0x2b845798bd90c2d) (w 0x10c0338af90bf2 0x1960328ae31822 0x19e38289510125 0x2c049c09102d1))) (q (q (w 0xa7c06c89cf000e 0x3943e68113022e 0x2c8c033845f01b6 0xdac1b489bb1636) (w 0x25c4608804309fa 0x19426384dd09aa 0x2b8c1dc87ab166a 0x36408940678c7a)) (q (w 0x2ec4003802d01b3 0xdac29981e905ae 0x184c30d85fb09fa 0xcac1998b990aae) (w 0x25c4608885100ce 0x2cd403284dd09aa 0x2422033c63d15c6 0x25c426380670146))))) (q (q (q (q (w 0x1960218ae300ca 0x19e1f38971154d 0x294c17a82c101c1 0x36c033895d0f8a) (w 0x1940398bcf08ce 0x37e1fe83f70c7e 0x386233806700c9 0x2c342cd8aa317ad)) (q (w 0x293c17682ef040a 0x9cc5c786a712b6 0x1f1452987e50582 0x119c06d80e112ba) (w 0xfdc06f8073179e 0x18fc032800107fa 0x3864fb861281bf 0x2dfc20240e38e06))) (q (q (w 0x18620acc065137e 0x10c55180e30c42 0x225c19d89e6831b 0x2a8c2cf8a9b0d6e) (w 0x10c07185f90c56 0x2a8c62042d7831a 0x1cc07185f905ae 0x10c1fe80df02b2)) (q (w 0xe6206fc3f700ca 0xeb42c383cf8016 0x166c51d893d1276 0x17742868295101e) (w 0x17b42ec855d0aa2 0xfd447c86871376 0x2d5c55a42958086 0x2d414d80d488e7)))) (q (q (q (w 0x13542f984410bba 0x62c5858497156a 0x37c14a89bf080a 0x2d603283f7091a) (w 0x20bc20284c716b1 0x2d41fa80d5937e 0x2a3206fc06507ee 0x17e417f822d0676)) (q (w 0x10c3128a4b0c56 0x129c254812f0dd6 0x125430e447d8086 0x156c55f44a79812) (w 0x140c3b0456580ca 0x2c345a88205162e 0x19a600088f90a22 0x130e2e584c3077d))) (q (q (w 0x28bc2c3850106de 0x189c5a585e10cd2 0x2b1411682270002 0xfac12382730aca) (w 0x23e44ae8bff14a6 0x266c2ad84a71376 0x35406f895f08fa 0x8c03283f7016a)) (q (w 0x257c23e899b0ab6 0xfdc05a80d501be 0x25f44df40b580ca 0x189c2f0866881bf) (w 0x91c2b28ac5045a 0x37c2538bff14a6 0x11f44cd855b1376 0x37e4ae89bf00ca)))))) (q (q (q (q (q (w 0x4f42c382310421 0x12bc09b80df0b36 0x26fc032847d1336 0x2d2c28084c281bf) (w 0x451785e104e6 0x8b4113862712ba 0xfac5298565158a 0x23e42cd813d094e)) (q (w 0x11f44cd855b1376 0x37c1b789bf00ca 0x91c5a588fc895f 0x25741028bff07d6) (w 0x1944df847d1336 0x12bc58680df06de 0x266c2ad80230002 0x8e4df806508fa))) (q (q (w 0x2c5c2f0850314c1 0xc942118bf10c26 0x144447c8b0d0b1a 0x2c1b789bf1376) (w 0x10c2cd85a70736 0x37c5af832881bf 0x187206fc9bf0b4e 0x266c2fc862917b2)) (q (w 0x11f633389bf0652 0x2257c613137d 0x257458b8a530ec6 0x12bc2f089af17e2) (w 0x144406f847d064a 0x26fc02189bb11f2 0x2c342d385a90b1a 0x9cc39640df8b36)))) (q (q (q (w 0x294c449895d0666 0x2c5c20588f90a06 0x156c2a883290f1a 0x166c58680df0a6e) (w 0x26fc05a80650b4e 0x14464c40df8046 0xb9c292857b0156 0x1964485874305d6)) (q (w 0x81418987690eca 0x257400089130b92 0x2b141778503042e 0x18ac47c85e1161a) (w 0x2c5c58a831f1496 0x2dd44cd878d0a1e 0x14dc2ad855d0aa2 0x18aa028cb3f137e))) (q (q (w 0x72e26780ab8396 0x19a2175c6210c25 0x2ffc52982470462 0x128c17586270bc2) (w 0x26ec0e58b750156 0x2ffa055c95d137e 0x2ac562899b157e 0x20e5c9bf094e)) (q (w 0x254419d83bf1696 0x1734333876506de 0x18ac2f085f905fe 0x294c13981cb0c4a) (w 0x23e4253895d0156 0x8c06f80511376 0x8e4df8065016a 0x2c6431083630c31))))) (q (q (q (q (w 0x26ec21a841f0c26 0xcec52d4051937e 0x189431585f9045a 0x26fc03280510b7e) (w 0x24fc20f40518046 0x10c2d286250bf2 0x1442a8855b0046 0x156c53689bf00ca)) (q (w 0x1464df806500a2 0x2ae4df80c30d0d 0x2384250833718a5 0x1c443b7852311c6) (w 0x1d043a285eb14fa 0x23e4281857514c2 0x17e4142895d0156 0x2b1458b850d0852))) (q (q (w 0x156c2ae85510652 0x26fc30080650a6e 0x2982055cb0d06ee 0x23e41bb85031556) (w 0x107a061c9bf1376 0x28f42968329068a 0x26ec28880c3162e 0x169c2cd8b0d0156)) (q (w 0x194028858d0b52 0x8c4af89bf016a 0x2ae2888b5080a3 0x170405540df8b36) (w 0x8c02882950157 0x2ec20e5c065137e 0x18ac30c8ac3000a 0x89c11681cb0b0e)))) (q (q (q (w 0x37c35b81ef158a 0x1c0c2a885fb0c36 0x14414a85c10086 0x72e0328023137e) (w 0x10c2c083a71769 0x224c2f0875a850b 0x2c5c4af82d70c4a 0x72c2878285161a)) (q (w 0x26fc02882950b82 0x298a16bc0650046 0x1e1c44985e114ea 0x140c16b84b1031a) (w 0x2d41428b0d06ee 0x72c2878b1712be 0x26fc02882950b82 0x224a0c6c0650046))) (q (q (w 0x29f4291833301c6 0x15d429b85e10e82 0xddc28180c314c2 0x6342c6859b161a) (w 0x14414a81cb162e 0x10c4df802312be 0x192011c0b500ca 0x1465af8023156a)) (q (w 0x1e12061c0650b76 0x30c02889b30ab6 0x192028c0650046 0x2d22061c0231362) (w 0x2071c0430886 0x8c02884051492 0x1634177837700ca 0x28ec312862907aa))))))) (q (q (q (q (q (q (w 0x14441780650186 0x1c440ac84a08187 0xddc28185c90ece 0x146c2878bb507aa) (w 0x17045c380b50086 0x14441780650046 0x5620c6c0c30bc2 0x278c583415980a2)) (q (w 0x178430c82ef02b2 0x1941f3882f1716 0x566061802300a2 0x2e340ac85bb01c5) (w 0x1442e08511031a 0x566032802307ce 0x26dc033c06708cd 0x19455a843702b2))) (q (q (w 0x56602880c30046 0x26dc5b58b8f160d 0x17243b486af00ce 0x56421b8bb50a02) (w 0x10c5c5868f156a 0x2e1c202818b016a 0x19401180510b82 0x2c42033c0c30bc2)) (q (w 0x1d94341890b0e6e 0x181c1ae831506e6 0xabc53085c90a2a 0x30e28183331226) (w 0x14a42bb823d0001 0x254448587431826 0xc8418441598666 0x1ebc4ea81010ee2)))) (q (q (q (w 0x180c0ce828b0fa2 0x1d9422f84570b9e 0x14640ac86c70e0a 0x16bc19985030186) (w 0x62c0b583b9016a 0x8c0328051080a 0x2d40718b8c816b 0xf54288858d0b76)) (q (w 0x28ec31289b705de 0x10a421b840b15c2 0x131c06a8ab507ce 0x1442e08067091a) (w 0x320a033c02300ca 0x20bc3148acd06ee 0x13f455a86970be6 0x8c202815b07ce))) (q (q (w 0x19c5858001160e 0x1942d3858d00a2 0x8c0328ab516ae 0xf5402880671616) (w 0x166c23940b580a2 0x1440338b0b016a 0x2a62011c02300ca 0x2eac28840518b52)) (q (w 0x1962ae89bb165a 0x209a033ca3d1569 0x8c5ce8b3b07ea 0x269427c40238086) (w 0x20ac16e86c91296 0x19c3ce8883023e 0x2e942d4833b112e 0x17ec0328a3d0046))))) (q (q (q (q (w 0x101c54d82b90e06 0x1bf43684043947a 0x218c494883e80cf 0x266c31440b5981a) (w 0x3561fe845e8187 0x38e194899b15f9 0x8c42f88130fc9 0x157404a861c8203)) (q (w 0x2f540ba8652812b 0x185a0acc02317da 0xf6c1eb8159053a 0x188c310809507be) (w 0x5664b288b6812b 0x1a1c15c842b13e1 0x5cc450812302b2 0x21243f2885f1336))) (q (q (w 0x194a0acc0230f46 0x25417e81591836 0xf5c01182ef0c42 0x186204ac3df07b6) (w 0xf5c04a8c151642 0x56660a896e812b 0x12c40ac4095812a 0x5e44734095812a)) (q (w 0xeb4114862a82b3 0x21fa0bac5a9145e 0xcac06d845308d2 0x14dc15c85230d72) (w 0x1cc453e86130c2e 0x172c2e785e107ee 0x1cc44f0888704e6 0x8c04a80431086)))) (q (q (q (w 0x220c0778652831b 0x8c25884c70397 0x134c0e54285812a 0x63442c41cb898e) (w 0x22342818095111a 0x221c2b5850d0166 0xa120c6c043012a 0x17c51d8ac309a6)) (q (w 0x2224517859b0b02 0x2b0a142c095031a 0x72e01184b10396 0xcec123811f11e1) (w 0x2e942ae844b156a 0x72c31582ef0452 0x17c14285fb0bf2 0x166c0118a2f0b02))) (q (q (w 0x72e04a818d1112 0xc345a089bd01dd 0x12542ad82ef1362 0x17b42a485a50572) (w 0x143c5d586871376 0x634444859b0396 0x10c04a86fd0d82 0x19745a440438046)) (q (w 0x72e4e9875c831b 0x1d7403389d3125d 0xa56383845e850b 0x18ca157cb6f0e69) (w 0xdbc24f42d78efe 0xc26395875c85d7 0xefa18fc3e71061 0x3340a7432186ee)))))) (q (q (q (q (q (w 0x36619280d887ab 0x9921fac52b0c25 0x186a20fc1b5036e 0x1d72234c613090e) (w 0x62c4b444738e86 0x121e2f98b6088fb 0x127e0ca83e912e1 0x129e0db85fb0b29)) (q (w 0xc7a257c1df1689 0xaa42a741918322 0x13f637987568987 0xc222a7c3010561) (w 0x11d436c430986ee 0x8c478455d88de 0x5cc2ddc2f50acb 0xccc4ba87568bd7))) (q (q (w 0x181e57f84568c07 0x21aa239c4730af5 0x16a42b3461d8586 0x9cc3f045678366) (w 0x1976128823e8c47 0x234a334c0231249 0x214c00086df12a6 0x22745e787ce8d07)) (q (w 0x10dc4c584770912 0x18ac5e185e105de 0xb0c30086df1476 0x1a9e341859b10a6) (w 0x252c5e78c9109ed 0x204c34886c90f9e 0x137c21a87ef138e 0xb0c01188690dbe)))) (q (q (q (w 0x1de2355c4b110a6 0x271c34846c786c6 0x2c6407984d30f9e 0x1aac36384b108d6) (w 0xb743d646918d4e 0x13dc391833b0d96 0x1aac348889d08ee 0x436f86a70962)) (q (w 0x1a0c42982c30046 0xc241b984c08d23 0x22342bc84f90852 0x16fc1ef858d0676) (w 0x1b543b684310a6e 0xc3417887950d02 0x1ddc3d6871b1026 0x93437e86cb0e7e))) (q (q (w 0x1cc447382470492 0x241410286330e6a 0x20744608691119e 0x8c43480010dbe) (w 0x130634188530586 0x61c12785eb0fdd 0x41f684ff0f5a 0x2a94409469190d2)) (q (w 0x1b7c34885ab0fde 0x214c161802310d2 0x130626088b70d06 0x1fc4fc854f0219) (w 0x1abc124824d00fa 0x81431989250c62 0x21a4460887b119e 0x4f44cd454f838a))))) (q (q (q (q (w 0x89c0ba862b0732 0x31ac2c08c9500be 0x23242a7859b145e 0x401188530a1e) (w 0x130446b8043076e 0xdbc4d683be80bf 0xc442c38baf0d82 0x1444123878b0676)) (q (w 0x37c2df82b90542 0x154454d8b510e06 0x10c1db805f147a 0x235c01180010dbe) (w 0x8a42c1405f8982 0x1d6461c40df8c56 0x271c15c8a170a9f 0x8c474806705de))) (q (q (w 0x234c26088d704a2 0x16ae00086df00be 0x271c15c8c3717a9 0x8c2d588e900ce) (w 0x234c12884c111ae 0x16ae00086df00be 0x54c09f82370c55 0x60c2ac8bd50236)) (q (w 0x1f3c297820105da 0xb040dd82a9094e 0x24943f782ef0cb2 0x23d4474863300ce) (w 0x16ac28888cf040a 0x130446b802310a6 0x1b7c02f88d304a2 0x249211bc00110d2)))) (q (q (q (w 0x16ae43488cf040a 0x17ec1948561027d 0x18a450b875915ee 0x19c17789c70572) (w 0x1b7c26088d711d2 0x8dc46481c50b56 0x17c469825110a6 0x22aa09fc0010046)) (q (w 0xb8c269858b05d6 0x24944e3871103f6 0x4fc25888e90eae 0x143c46481c50b56) (w 0x17c4698251046e 0x442988690046 0x63c332405f8dbe 0x8de12885b8827f))) (q (q (w 0x309a175c059078d 0xb0415a43c7848e 0x195c53b84588983 0x3522b0c7311322) (w 0xe9c53840d58666 0x22ac01b88a68b57 0xde01b87ea8ccb 0x1a0e30189c308b1)) (q (w 0x1992348c0230ead 0x1092332c5cd07fa 0x1442353c617086e 0x1aae5268a7f0726) (w 0x1b1e002806b0089 0x30a367c3a70799 0x13da061c3250bf2 0x102c48344f788ee)))))))) (q (q (q (q (q (q (q (w 0x155c4cd46d1864a 0x1b661288c5a8dab 0x2dca2ecc5ed0bb1 0x133c10446df864e) (w 0x18f631e8c028413 0x32ba375c18514f1 0x18ec50346ed9382 0x96631c82588ddf)) (q (w 0x12ba363c1b30d8d 0xdac06c44af8a2a 0x1bd6192891681b3 0x2282382c63512cd) (w 0x87c46d41338266 0x18e631c86988e1f 0xc3a34cc1771245 0x18d4042430f8046))) (q (q (w 0x18d631d87e2810b 0x1a6231dc3db131d 0xecc2a446998c7e 0x148419e43b38c52) (w 0x1cae4728b12867b 0x1b5a396c1230fc9 0x1eaa25cc4bb0972 0xddc42e473780f6)) (q (w 0x1d161d383968e83 0xabc50186651385 0x1d66642885e8ccb 0x203a3adc2c70e4d) (w 0x26a448785a5046a 0x187630e883e8ec3 0x1d8e42882c311a9 0x16923b2c63511a9)))) (q (q (q (w 0x37211ac90f046a 0x17d44c04767831e 0x1de619984568ed3 0x8ae2c0822b0b15) (w 0x1dfe38389f508b1 0x1e8a3c2cc611115 0x1e1e60d87e502e6 0x1e2e2d189d90a91)) (q (w 0x44a2f8c5f1012d 0x8aa3c6c03b0312 0x169c31545f18be2 0x293a3d6cbd50652) (w 0x94c49b47cf92b2 0x28844f9425380f6 0x23423f7c1b306d2 0x29a2407c84f1456))) (q (q (w 0x8c39a481d8046 0x209e0118ab8903f 0x20ae08b829f0225 0x2b92417c55712e1) (w 0xbd43ef48338bda 0x21a6102831a90a7 0x256c5278a39128d 0xb043e148799406)) (q (w 0x21fe419835e90f7 0x22444568c930f85 0x33c480488d8046 0x48c29d82f507ee) (w 0x22e2067c7570e22 0x127c45c453b8eca 0x5cc0bb87d10f5e 0xbd418d476582de))))) (q (q (q (q (w 0x5fc3d748918246 0x6143d748939172 0x255c323489d8fe2 0x22ae15d82bf0e9a) (w 0x22de101807d0c61 0x37a464c0e71809 0xa741af40df8b46 0x20ce48786871066)) (q (w 0x80205fc50b017d 0x233e2858345132a 0x234e2068bf915b9 0x1f1246bc4df1401) (w 0x1f9246dc7b102ee 0x238646d817d02de 0x238e432850310c5 0x1f8a2b1c563109d))) (q (q (w 0x81448d48e588ee 0x23d601184fc91e3 0x1a3c15a48f98782 0xfa61f48a8291fb) (w 0x2ed2419c2351065 0xad2489c59b1722 0x1ca415e8789089e 0x1d7448585250a0e)) (q (w 0xc6a15ec6330d5e 0x2cc2227c9010de2 0x2fdc20b83f113b6 0x21c078816887e3) (w 0x35c15181528de3 0x1f8a06bc00b00d2 0x72c2dc417b82f6 0x894373837e8397)))) (q (q (q (w 0x19a1bfc5170746 0x2ccc44a46e7848e 0x146428988a31182 0x230623b8456912b) (w 0x19a332c6650e69 0x17b41d9492394de 0x24be38384588767 0x2de249fc8e70f45)) (q (w 0x251e188830d048e 0x101a358c9d90d61 0x19a4abc463086e 0xa14486495984a2) (w 0x7dc563428584a2 0x7e42b441f78a5e 0x18842ee436d86da 0x20c0b4456996da))) (q (q (w 0x118400a495d825a 0x2d04031495f96aa 0x1b3c194406396a6 0x1dae3b580a292cf) (w 0x167a438c32510e1 0x6144ae496f9546 0x259e1a4896692eb 0x259a4bec4e50fd5)) (q (w 0x118a4b3cb67081a 0x120c3f143f587ea 0x120e3ab894b1422 0xb3612682cd00cd) (w 0x5f416884891299 0xd743048bda8fc7 0x30a451d460983c2 0x4f609e828e929b)))))) (q (q (q (q (q (w 0xca4c7c48f0779 0xfec2e740338962 0x1d2c32086cd04de 0x9be2cc83310e92) (w 0x7411181df0b62 0x914492835b009a 0x242c319869f150a 0xe8c39a8a030eba)) (q (w 0x2ad21fdc50308e6 0x17722ccc3db10e2 0x1142366c43b086a 0x131c3b544fd89fa) (w 0x119c05d827c8e6b 0x2ad4644840d0536 0x1cf22ccc5990e6a 0x1cd655a83db064a))) (q (q (w 0x2ad41ed83250b3d 0x15d410f826e8e7b 0xcdc25d804b04b2 0x1b2c4f08743065e) (w 0x1d7427e8a690d76 0x140c23986330e62 0x1dbc4ea426f86ee 0x9bc4f0832f0972)) (q (w 0xfdc39884fd14d2 0x2ed43e585030e7a 0x1ec401187350f86 0x1efc1f68791092e) (w 0x2ad4193842907b6 0x1ef43d987c90a1e 0x10140b585af0f8e 0x1ee2137c59900be)))) (q (q (q (w 0x14d406d81bb11fa 0x18cc19586af08d6 0x8c2b584fd0a22 0x28ec0ae8ad4865f) (w 0x28f419787cb0ce2 0x12345b28971156a 0xf6c3df8599080a 0x2e43da426f84de)) (q (w 0x1b443768467166e 0x131c55a83e10816 0xcbc13787c2865f 0x1ec42f5879084df) (w 0x1f3412884970772 0x9be3db87bb04de 0xcbe419882f1375 0x1a3a214cbf71505))) (q (q (w 0xb5a25cc2b90c36 0x2d8225dc0230d1e 0x10a40514599886e 0x17ae2c685e68853) (w 0xef20edc1db00bd 0x117c1bcc47506f2 0x1c1c37983330c06 0x8dc3e646718eae)) (q (w 0x14dc30887d10aa2 0x1dd43e482378a66 0x1aee37e86710ea6 0x127211bc63f046d) (w 0x249224ec4f30892 0xf02376c31b060a 0x126c576807f066a 0x1cd623a846f09e6))))) (q (q (q (q (w 0x201239ec8ab17c1 0x1272259c4b3096a 0x1de439a845f014a 0x1fc338449d8666) (w 0x1c4424e84491826 0x12763ab86f30e0e 0x252c338c98f09e9 0x1bcc3a4c3330d22)) (q (w 0x1dae3e2863f0d22 0xadc45580af0c81 0x36c0e288b7056a 0x1ecc23387590f72) (w 0x1a7c1fb87c70f7a 0x1f1431f86330d5e 0xf023b5c76b0f82 0x1bcc3b5807f066e))) (q (q (w 0x1f0219bc7b70d22 0xcdc3db849d12de 0x18fc3e387b30a36 0xcde1db83f70f8a) (w 0x1f840de82f313f1 0x1840fd86ed0636 0xf041b7849900fe 0x11c34886f3077a)) (q (w 0x35e06b86ea8ed7 0x1f1c3de832b0ed5 0x1ee43db87590c7e 0x1a43e28083025a) (w 0xfdc23188db0b5a 0xc1424c89008ed7 0x18cc37981d70786 0x1ad23c8c2730d22)))) (q (q (q (w 0xdbc1bb87cb0a16 0x1ec634886f30786 0x5a403a879100be 0xd3c3da80a10256) (w 0x1dac5ca846d0656 0x1ecc3ac87b70f72 0x236c31f87c70f7a 0x1f241fb816b0f8a)) (q (w 0x1a744ba476b866e 0x1fc1bc86708f23 0x17c3e387b30f62 0x1bcc37e871b07fa) (w 0xde63db863f0eae 0xc1c4558c311249 0x114c11b81bb056a 0x1edc1bc832b066a))) (q (q (w 0x1f1c3de87b30eb2 0x1a7c19b87c907fe 0x1dd43a986330d5e 0x18fc3e087b90dfa) (w 0x1f1446d876b0f22 0xc1418d43358b5a 0x1f4101812703ae 0x190425984f4866f)) (q (w 0x116422b8021065a 0x1bcc38387110e6a 0x1bf43ab83370e36 0x1f2a010c63f0c66) (w 0x9443e6813d0642 0x1ecc31981d7048e 0xcde31f87c70f7a 0xcda1bcc3b300bd))))))) (q (q (q (w 0x5a403a87570de6 0x1ed40508021130e 0x5ac3e387bd0f66 0x1aec3e043378c7e) (w 0x36c5ca802f005a 0xcdc009808702d2 0x1ee431f87c70f66 0x1ae219bc16b0f6e)) (q (w 0x109450a82731416 0x2f5426f829f00be 0x54c633814d0146 0x25d4034879101b6) (w 0x1ee431f83370016 0x5361db848d02d6 0x16342cd8c190f99 0xddc3e5862b0f6e))) (w 0x1d4c38884b10942 0x18fc37e87570296 0xa6c14d0236 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,46),(1,14647012050793696149510),(4,98967590600839),(6,98967590600843),(7,48362825755862776908226697),(8,657604719695413264),(10,133605831098514),(11,3033037474735649379896063207712596204756017166),(16,9135466943337510551024358322696230338334883586066),(17,129),(20,8523413693231168536719),(21,14429577351),(24,127558852821160),(25,544986688108560416),(26,85772108693537),(27,916146356987535491015058538524),(28,134156257697949),(33,16712081486),(34,435805674616520401644369838214),(40,132505916514461),(47,1982578),(49,9187564043223227007144),(50,136905372786857),(51,70372502667296),(57,1753174),(66,544997684231733304),(68,12618090910408166268950),(73,62265583361893805205831814),(74,16712081615),(75,136905574211810),(78,5903665252851260743825),(81,1094496220117393614),(84,85772107989025),(85,1121528814071767155),(88,64079857652130375701569672),(89,16712098018),(90,91282533493029285021474830),(95,1094503917570711699),(97,136903896244412),(98,8633760806078177959960),(99,129207784546474),(100,8634058074443668545626),(101,1035951066040360999),(103,73450582046421375026421789),(104,8117382631936224346265),(106,103367400792108542871592982),(107,544757696257672149703024844939),(108,60755163984163364022698130),(110,7932820613957418115208),(111,129207784669357),(112,9187577553474702426318),(113,120410215088275),(119,1008919576698273825),(122,123708950970525),(126,1080987066341130273),(127,916177787583101432530488442964),(128,11806925099258993901600),(129,1058469622188712090),(131,827016490278240978391219650574),(132,1657386792527921249),(133,136905573867704),(134,4722848401019082522671),(142,1044962122311327951),(143,1008919575892967457),(144,6912663591),(153,4746638510286148659736794567761967),(158,132506923270320),(159,7416298266895443984529),(160,1950160347168391206),(164,465521373494125413362618785932),(165,576511335945879578),(166,255918429107248295184718909136727376666648),(172,576491541783322641),(175,98967590600762),(176,1040455773166624902),(178,8523413693231168536710),(184,2089335797133173826439968242941962),(186,1085496717980836013),(189,576514084523155473),(198,1044962122311319758),(200,132506251927705),(201,15100780689),(202,123709823328401),(203,80273610948643),(208,91819019944070),(209,94018043199622),(210,98416089710726),(211,124804368777350),(212,129207382007947),(213,14905419600110310195234),(214,92918531571846),(215,95117554827398),(216,99515601338502),(220,194621209362531),(224,9039999101135031689382),(228,109411956121223638827786285),(229,70376328331312),(230,10847144907794660253719),(231,411078048925822023393198867443441444667426),(232,11275657350),(235,589390329183402363656569190938310137233422),(236,720662262109593742),(237,1058472919313989746),(241,1094503917638443174),(242,11806425144171730042905),(251,9150666051479267647654),(256,127008761258150),(259,2170465435547780508135207559380998),(260,1117025764669874381),(261,61146942257474661218891842470466355266),(262,16711614645),(263,10994736881380184383498),(264,11544125578),(265,15704883371),(266,15704875146),(270,911198831170329092483483123760),(277,1058470170803470504),(280,129206173704365),(282,136905506914477),(283,511845829022624448054191624325342142259224),(297,34155954825249060334985233),(300,1441218403963764753),(302,981863890114265121),(311,123709487775768),(316,222108463186019),(317,2312442300355490579888528234397714),(318,12081062034),(319,1666466566462398514),(320,73450914551752541345202310),(321,13208990287230585815078),(322,4722911480553473957920),(323,52174511276858908223245567086349860904),(327,132506923368636),(328,986392234323968155),(330,1932092074401251350),(333,14765433011),(338,15101288601),(342,136904298660000),(343,576524531696025650),(350,11693362448918108144847275701522611863064840290338),(354,11437526291494759424041),(356,11806492700365566509081),(358,576486593578401817),(359,1117025764670005474),(361,1121530463204581529),(363,70372771168288),(365,995415378779332754),(366,11806492698715896414225),(373,14631395471),(380,247606446115881701997610811420),(388,4722852930459380867114),(391,175925887369248),(397,576493741612023834),(398,1008927827197239452),(399,132506251952285),(400,1504261105521385486),(407,136905507004641),(408,33853944681719847509622818),(410,67705454118490842612375576),(413,16174973073),(414,98531328466168114862940166),(415,113813011087511),(421,14430101639),(425,1049465170840576134),(426,9150688575525389566132),(427,981870487184031777),(431,1121529909959033000),(432,1012735900356279738309762277394),(434,11807033183453174956064),(438,136355549880457),(442,1121523315976560841),(444,136902956515442),(445,127008022642823),(447,2211005499581924213504224828604426),(448,133606502006965),(449,14429634631),(454,247616118703174372530829410332),(474,8634058125027780444298),(476,1843345),(477,11585037196439035723823),(478,183623744045126),(479,183623744045070),(480,183623744012302),(481,1504245711217672206),(483,1085496718316085297),(484,9150287705671201398812),(485,8670987641972084301962),(487,981897982156300435),(490,66496823744058005826723980),(497,15101231249),(500,123709890977937),(504,8966126546550326411408),(506,9187577554025263587538),(509,1427404240707645428194422476832271544059478050),(514,16175079584),(515,16174973135),(516,8486497689285240144072),(527,16107610289),(532,1094498419341975758),(533,1022612225890252600466699935773),(536,931043344366741608341088698420),(546,9150566928848098377817),(547,986399382491603098),(549,132506923630768),(550,1053965467771551777),(551,2596396037224760788993072257359898),(552,1504261105521385542),(554,12323478996806590185486),(555,1540279456911474758),(556,1540279456911474710),(557,599233709255209296722970951818),(558,1540279456911376406),(559,1540278906820018198),(564,136904768290968),(569,576519582752784426),(574,15101190297),(577,1010197761372883686389249736729),(579,8966198612391037149388),(581,1950089428668301334),(586,15839207605),(587,1843357),(589,1558296054712647754),(590,174241687702447372324246150223557462081569),(591,15100747921),(592,1558295504352788506),(595,1121528264315601077),(598,990912328102002771),(599,277330306866150144393750085666),(601,117269494288334069109948482),(604,15570501689),(605,136349642883104),(606,123314123386407213708361757),(607,1008927827197329564),(608,1396146123604959254),(609,59822521210098784730594229708680224808),(610,1612416773058781222),(612,123709756276893),(614,66196547657538609962229900),(616,121510733349021),(619,123705595469969),(621,123709890822301),(626,12765583798204147130397),(627,100949106403997718168330257),(628,12987052816778052313120),(629,12322906983029065572431),(630,1053965468308422689),(631,1035907082286850064),(635,106390195037559124419862560),(636,1585337444088905760),(637,1585337444088872992),(638,576519582283063366),(642,194620672491619),(643,194621209395299),(644,136904701190297),(646,15705358563),(647,16242229475),(648,16242262243),(654,1044962121573015718),(664,120410818969754),(669,9150666047623862616096),(671,297137347494716231541116469282),(673,1639371844329496620),(676,136905507045564),(677,38689869442725882091987023),(678,13282196222757367775272),(679,9187518992384083296413),(686,123314123386405015691821122),(687,1085494518957547689),(688,542264285573855104046893105174),(689,1053968764360220726),(690,4026925088),(691,1117025214175510701),(692,1094496219580309650),(694,133605092409491),(695,74962367014719950362837190),(702,1089990971021189321),(708,846849518089030855946956030024),(713,129757473112221),(714,1099010266178748588),(715,32947139713123221101887532),(716,8855491118653964443852),(718,116009685147786),(719,1035946125889749192),(722,136905507045596),(725,15772262570),(726,123155504037921),(729,1085497265186119825),(733,32438814507037),(737,1085466478122246202),(745,487304290122605574901487157182466651111458),(746,136905506840755),(747,9187559539075454533801),(748,136905506963666),(753,15101288608),(755,109411771653779054783848495),(756,1675403390463148084),(757,109416530913750071848165423),(760,9187573052624592257192),(763,2150183023526277184971203076702218),(766,134703866249397),(769,4722830402015615115286),(770,86322065752118),(771,465522895143708307142464802077541291606022),(772,277330306792439746886575341625),(773,1693423836756484184),(776,13872496536165609562167),(780,15839330492),(782,16643473465),(785,4722884429266077171738),(790,134155184078957),(792,4722830383870988599310),(793,3539072),(794,62128917250080),(796,127248408177052279909048358),(797,8892389117548709028058),(798,1441214007192444960),(800,14351864145614343323654),(801,8671005660219421343883),(802,14499438098204019736582),(803,14315123789751604543522),(804,74961665921321318558793817),(805,14942159955973048975366),(806,15089733908562725388294),(807,15089887040847405711394),(808,132506252435609),(809,70375254491168),(810,1121530463741853896),(811,576514084792107040),(812,3547451),(813,123709354041495),(814,1360149213027319846),(815,3186959),(818,4908922549543367785345734207529010),(819,14698496157),(820,26391433527334),(821,3186967),(822,986406529451376790),(823,549957784193497929607120731413282958934050),(824,7140235163120835929147448484290630),(826,11806492730052850417711),(829,3318049),(830,14499591230488700059682),(831,14647165183078376472610),(832,14794739135668052885538),(833,6937183316949163393809462680215574),(834,3187043),(835,16712097976),(836,10884029392041627942946),(837,1085496717980942542),(838,15503794215),(839,16644243513),(840,428),(842,11142189231282564972561),(843,1094495119666118810),(844,6510305309),(845,1585329197751664672),(846,117657945956491),(847,3547439),(848,282280554095039643588122443794),(849,133605831139541),(850,64078972100324597892792456),(851,9187568539678109270162),(852,136901547139241),(853,73148535450834849361936523),(855,3547447),(856,1062978718233239690),(857,120410952876179),(858,129207784521866),(859,1121528814205984944),(860,576491542320398358),(862,108202661326189092844003375),(863,80273610948709),(865,1896078671618916402),(867,53199119357152700186869899),(869,3547457),(870,133605495578802),(871,113813212414094),(872,120410953392282),(873,3318099),(874,1121524415823847643),(875,14942313105852063088706),(876,1080992556718088235),(877,1035908187906162790),(879,1094506666551681237),(881,1080944184179867760),(882,1116975727226069046),(883,97315369451552),(884,136349911293980),(885,990878239617589387),(886,38687803155161106098692122),(887,15200626076826045120544),(888,720660613043462279),(889,3514703),(890,13893181585),(891,8929215044004330766538),(892,1121529913717514440),(893,702641815480746012),(894,3383424),(895,4722911466257004249113),(896,1094503917571096746),(897,136905574195431),(898,66528037625904),(899,3514711),(900,136904768422005),(901,1085489020862537884),(902,1080990361922691111),(903,13429720619805338624043),(904,3514715),(905,1040453024656056519),(906,1116972981198831736),(907,70730204160225928333607050),(908,1053922586415644778),(910,986402131404865678),(911,16711065657),(912,118211392749703),(914,15503908999),(915,576527280542253112),(917,1067469673812541582),(918,8264843959346414444571),(919,15100805213),(920,3440768),(921,108505815185859775874834502),(923,8855085735304879267855),(926,64473846090296095888964230058988584994),(927,3416427),(928,981843547941068858),(929,3481963),(930,128657491869899),(931,133605831139538),(932,6774641751403133912251707448516687),(934,14315123789751940145186),(936,1090000867430719627),(938,1896045683048497174),(939,3506304),(940,123155503333409),(941,4722911482202137485337),(942,3473536),(943,11142315338119445266446),(944,9187573047676387098792),(945,136355548889145),(946,136347495178269),(947,7932807100959110078600),(948,133605428207773),(953,1062978719844090062),(955,3449209),(956,12618036865563303231567),(958,122408203798455938494070850),(959,1062227515372777581783139631126),(960,14430027911),(961,133605831188693),(962,8855473096552094556231),(963,123155772473377),(964,576527279736946744),(965,1121529913650266285),(966,689133216293068935),(967,134156593750204),(968,963856642121801867),(970,14905419600110645796898),(971,121510196502728),(975,127558852329543),(982,1085484071852146845),(986,684627416971264024),(999,12802558334100885135386),(1002,12987016787981905813536),(1003,98967590600758),(1009,4722911471754025312273),(1015,1103513865739141293),(1017,127558852591715),(1018,128107534688406),(1020,80273610948662),(1022,80273610948666),(1024,927821796849270862),(1025,9187527986388124172342),(1026,14315123807345938333762),(1028,981864992377716826),(1030,1008886590141939808),(1031,96723216208143582576902176),(1033,11806492700365767835677),(1035,1121523315976626377),(1037,9003105606939157643476),(1038,481935743771099215),(1039,416),(1041,4722884455657577693222),(1042,16711753912),(1043,517964540790104090),(1045,815239503753166984),(1046,188030850195478),(1047,1121524415823880413),(1048,123708481208477),(1049,16712098012),(1050,71032730812578762820239498),(1051,316949223900487379383126261798),(1052,576524531696156754),(1053,66526963794007),(1054,14765400237),(1058,118210990121095),(1065,927827290380279867),(1069,1008923972396064826),(1076,4722848401019082498074),(1084,1032508487927246966222481711130),(1085,981868287690743863),(1087,136905506586796),(1094,113648177610738079072419930),(1096,576510784042254365),(1097,1117015862554853409),(1098,1666464917665529957),(1099,1121528813870096557),(1102,1116981226327212048),(1103,1080927140004159539),(1109,7870322672225898957079418149060642),(1115,38689426612764127604891659),(1120,12618117935304398225478),(1124,11437373171306787553299),(1127,8966176092743297212554),(1129,8966135551550423122054),(1131,133604958503069),(1132,133605361377478),(1133,1008892088638775320),(1134,32040297801453765893636102),(1135,53330005327897),(1136,123155772538913),(1137,1053968764360220730),(1138,576527279267176480),(1139,576491541783379985),(1140,62126433886240),(1141,12765628834750780792858),(1142,31435871654537908059422734),(1143,9150621011627119288416),(1144,91277847448039477437923375),(1145,3088705),(1146,335),(1147,1094503917638443206),(1148,5302173710),(1149,53199119357155448965939336),(1151,1117021357562339383),(1152,576493741612089370),(1153,508960090381549647),(1154,66524144861216),(1155,120410617741466),(1156,133055538454729),(1157,3481959),(1158,66526963761184),(1159,136905506914492),(1160,129207314391179),(1161,8892389113700082729166),(1162,66526963793952),(1163,14228775057),(1164,129758144512043),(1165,11142297321521979711530),(1166,269902968788123804504984715298),(1167,1441214006924009504),(1168,8855419025868775497821),(1169,1080943083996512288),(1171,1080949679992578107),(1172,4722830383871055749134),(1173,16711590041),(1174,11142315338119512449038),(1175,1932092624492707862),(1176,470967413034733159802024464445375066095622),(1177,1396182408629731366),(1178,14430052502),(1179,31133049944360137064308750),(1180,576514084724908064),(1181,12416606354),(1182,16375980203),(1183,67705159137225994754449440),(1184,136905506832562),(1185,132506923581642),(1186,136905574195401),(1187,792352958149339777471309348896),(1188,968361891083747464),(1189,3514721),(1190,9003096604687772131504),(1191,53330273763357),(1192,3481935),(1193,544997681010171936),(1194,3449143),(1195,1103514414287020230),(1196,576522878468874272),(1197,3416379),(1198,720662262109577355),(1199,73450766955282499596599430),(1200,86322065752122),(1201,136129065544308750253478729796626371854365),(1202,4722884429816101527578),(1203,8966158069548157829262),(1204,15101190304),(1205,8486515705333017067720),(1206,15101231311),(1207,126458267320526),(1208,15101305032),(1209,120410416455834),(1210,86321730297995),(1211,1008926723457204320),(1212,3481903),(1213,129206509478058),(1214,856725235101792191927217176635),(1215,1040449725651321031),(1216,134155184021661),(1217,12618036865013211848726),(1218,13355929156955920621615),(1220,3383607),(1221,4464634531777025081376),(1222,9150666051479267770541),(1224,3449175),(1225,1860035030454779926),(1227,500916914189722934589397835936150573088802),(1228,1117023007769755754),(1229,14832853192),(1230,1117015867252219958),(1231,52176945458194211648724393209652174875),(1232,136354475016249),(1233,66496823744058005491163275),(1235,183631797149710),(1236,136905506963634),(1237,1094504467595583658),(1240,16175079645),(1242,1896072624640409638),(1244,123709890101302),(1245,16712098024),(1246,1099008064873668765),(1250,126454307012669),(1252,13208413754460270542886),(1253,1040449725651320982),(1256,118211795402899),(1257,3481969),(1259,1950085030084952078),(1260,129206173802669),(1262,38688541083473598684069905),(1263,1085490669390921744),(1264,3449203),(1266,16644513965),(1267,101716705247376),(1268,1035947767102824487),(1269,32342123337929554938683406),(1270,94902890714777104454901799),(1271,1117010365533331514),(1274,1117015867252736089),(1275,1049465171444646094),(1276,2028404386284037923462673126735878),(1277,14161445043),(1278,136349105987600),(1281,3416435),(1282,96723215802819613026541600),(1285,136349642858551),(1286,1121528812528042168),(1287,136355146301483),(1288,12987084341976249245728),(1289,55616786528941771397922950),(1291,129207381893308),(1292,828750302635163671),(1293,13208332681418425950255),(1294,31435871654542306642878486),(1295,129207784136843),(1296,136905641001160),(1297,1058466322848465038),(1298,129207784661199),(1299,8265109701964690702432),(1300,1067474071389175989),(1302,98416425255046),(1303,132506923581610),(1304,8855486620552029077654),(1305,15237528551830545948698),(1306,1657395039200706607),(1307,84122774093878),(1309,134156593750236),(1310,136905372786901),(1311,13651108582383788974135),(1312,120410617757896),(1313,136904701452405),(1314,14765490293),(1315,1008927826391924880),(1319,11585073225236054728730),(1320,68008718901850589315121288),(1323,133606502260949),(1324,1103514963975757970),(1326,14764843069),(1327,15100805277),(1330,12618009843415447429145),(1331,1504255607157899278),(1333,34154183757651457591156758),(1335,16107307057),(1337,131951059410991),(1341,1094495120404332698),(1342,3449191),(1343,1040449725315760270),(1344,1085453832127946897),(1346,13208386729564038815782),(1347,1094498968963571890),(1348,1058466322848104590),(1349,108202698242195238399959087),(1351,1094498968963571858),(1352,128657491845258),(1353,14228750535),(1357,136905372786872),(1358,995413729310507158),(1359,113643749955257344492765209),(1360,119860593516682),(1364,14698561693),(1366,599232500292500697545736077446),(1367,16710967353),(1368,4722848400468722704410),(1369,1013428124396994705),(1370,16175079636),(1371,6510280736),(1373,12765664862997775466522),(1374,15101173920),(1376,16711909557),(1377,995415378242396298),(1379,9150666051479267508390),(1380,8117346603139205382289),(1381,129758144512172),(1383,9150639029324163661929),(1384,1116991675178483832),(1385,13355924648408021327914),(1386,9150688575523980214422),(1387,118207768813703),(1388,133605361377430),(1389,136905507037415),(1390,133605831123122),(1391,1094498968963555482),(1392,134155519877308),(1394,16712106153),(1396,1062978719843696715),(1397,128103306305670),(1399,15503794342),(1400,1099011915513651410),(1401,16376365229),(1402,8966171583096624423118),(1403,129207381631133),(1404,1080987619922919581),(1405,134156593365165),(1409,64987548258139110620332170),(1410,1040449725517127830),(1412,900821639964467334),(1415,129207784562893),(1420,1089990971021230278),(1422,1121528813870399656),(1423,3367548648892260790728930442054176270729756678),(1428,810742502202146832),(1429,1855545176132223073),(1430,136904701657257),(1431,15101296793),(1435,14430126215),(1436,1117025764669620397),(1438,1085489020929286289),(1440,124806650757288),(1441,1657395039200706577),(1444,8560329705974331457736),(1446,981902926401323098),(1447,136904768807138),(1448,136905372786914),(1449,98967590600871),(1450,127008761233542),(1451,133606502310101),(1453,931005871798895127404382470200),(1454,12322888965331752706122),(1456,1099010266179010764),(1457,14228742344),(1458,1089998118048161993),(1459,127008023134415),(1460,118211795427475),(1462,12685041810),(1464,9187559541275551695048),(1466,1121526064285843656),(1467,1094495670428213395),(1469,129207381868717),(1470,133605361377415),(1472,9150233609146070204432),(1473,127008023109782),(1474,1121528264047296712),(1476,127558852591655),(1479,11437499272096421175318),(1481,120960976576539),(1482,118207634554904),(1485,810742502202212376),(1487,1053941280395296874),(1488,981868288160776225),(1489,66498483964537087903039633),(1491,1040449725315235974),(1492,2028466291749552967052931537059858),(1494,55617266144289887205113992),(1497,1080925489058750487),(1498,8892389113699881304268),(1501,11806492700365230940177),(1502,129207784661197),(1503,14429634643),(1504,1035941169227751463),(1505,1117025764334338260),(1506,544757697290793403921059741836),(1507,6789122481387425939603),(1508,1008920122427318319),(1509,7933059319581545537686),(1510,14430027929),(1511,14430126233),(1514,14832697501),(1516,103916265373852),(1520,11437499272096421175334),(1521,1666456664415027250),(1522,128646484713515),(1524,1666456664482406450),(1526,1008905284121591904),(1528,1085494518957662409),(1529,7859263322892843270280),(1530,1117019159478525991),(1531,133605361377481),(1534,1121529913650028701),(1535,132506990485680),(1536,1094504467595583690),(1543,131953811923116),(1545,1504258906229694478),(1546,136905641304271),(1547,193138594659002634868287946758),(1548,202317723697199),(1550,1914089222441812010),(1551,136905506594969),(1553,8966135553199758000274),(1554,13208332681419566997542),(1556,1085489020929548464),(1558,112443752355270242096021554),(1562,136353266909241),(1565,1116991675178483769),(1566,810742502202245148),(1567,1121530463137374361),(1569,503637843795665278203456558679590902759458),(1570,4125801216374089959042716313193170709441216546),(1571,103915124400186),(1572,129757070459037),(1573,1080962878159519856),(1575,111829881506892948957519927),(1577,122407096840672632358789126),(1578,108203104088588605979025455),(1579,1117021358501781547),(1580,8966099522201434030248),(1581,1080992560945946667),(1582,8855364976073895190575),(1583,1080947480969617441),(1587,465519862336850895076083253388),(1589,132506923581612),(1590,9150666051479267893455),(1591,7342811698354348181614135569932316),(1592,9150593950445526794272),(1593,9150512881256066572303),(1594,109412029908191688335450154),(1595,8486484144393913065499),(1596,1094495670428688586),(1597,9150666047630171045977),(1598,1117015867252219962),(1599,9150566911255912357917),(1604,133605092925618),(1605,56825306493165181198278796),(1606,120410617389210),(1607,203417369329699),(1610,132506923581629),(1611,5756041752418271895585),(1613,134155184013468),(1619,133605092925590),(1620,1094498418939256982),(1624,133606368092367),(1628,93700606493183583889801263),(1632,11437526324480443850790),(1635,932333094131908747),(1636,16309215379),(1637,1080947483117223969),(1638,74962256293718157952106630)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2398282 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17c2f08273055d 0x163434785a50c4a 0x1b2c1288c190616 0x18fc37e87530c66) (w 0x155421b896e853f 0x2ffc31285bf0652 0x166c2f387ca866f 0x9841f283370b1a)) (q (w 0xedc3dc829f0f9a 0xa7e31f875d0e86 0xa7c051890917a9 0x2e6c17783b7091a) (w 0x240214fc2fd05f6 0x1f040108271024a 0x1ef43d987b7053e 0xbbc3dc863f0f8e))) (q (q (w 0x236c19a8759029a 0x52a0a6c5ad0f8a 0xa7e31f8021024a 0xcac1a48a1b0f91) (w 0x1a8c2808463066b 0xcde3db87b9081a 0x143c28185810f95 0xd2419a83c50f92)) (q (w 0x24643e5433580be 0x4743e488f11236 0xe4c5ca8b82823b 0xf3408e85110a1e) (w 0x28d429b858d066a 0xf7c3e682510396 0x1a7c3dc8917066e 0x242c37e87530c66)))) (q (q (q (w 0x47604587b70eba 0xca41ef8bd5090d 0x305a19ac6f50a16 0x94432e89290406) (w 0x14a419c83df0f9a 0xcd43e481c51192 0x1ecc2808c4f00be 0x1abc34f87bf0f7a)) (q (w 0x27843ae890b0c66 0x17a19ac7b70e62 0x163451a40b38166 0x23c40fd87cb0b06) (w 0x71431f82510cba 0x160406243378f72 0x14b40dd83c50cba 0x28d429b858d0a5e))) (q (q (w 0x94419b87c90396 0x1f0419a83df0f9a 0x1d643db83d3023a 0x18cc34f87b902fe) (w 0x5343df86fd0ea6 0x1f1431f85ad11b6 0x32342cc8916818b 0x47654485af09a6)) (q (w 0xf4c08e83df0f99 0x3143e1812f0116 0x1f2208ec5ad11b6 0x117c1958333046e) (w 0x36c3df83f70b3a 0x53459e84a8829b 0x1d5c3a987750e0e 0x4bc3db863f0dfa))))) (q (q (q (q (w 0x27b45f0414d8f72 0x134c5bb423784e6 0xc14183823700be 0x21c3da80a103ae) (w 0x1abc32c816900ea 0x1ef43d98633029a 0x4bc3db863f0f8e 0x31220a6c16b0f72)) (q (w 0x1f1431f830b05de 0x14dc60c858d0972 0x1bf40e586cb0ea6 0x9443e2863f0c66) (w 0x1edc3ac814d0f9a 0x1f043c880c50f86 0x4742d687c511b6 0x106404387b4823b))) (q (q (w 0x5365ca846702d2 0x53426986d101ad 0x3143e1812f023a 0x4760b585ad11b6) (w 0xaba0a6ca8700bd 0xcd613986231726 0x1f3219bc0f101b1 0x18dc27d43499766)) (q (w 0x10661fe80728767 0x17a243c4c70951 0x2ffc30c44b98bbe 0x126e1fe849a89eb) (w 0x12e2296c9f905cd 0x14be1fb85010b8e 0x21e22aac9e11885 0x250402f45998962)))) (q (q (q (w 0x177e05185a48b8f 0x4722b6c56d00bd 0x5fc008463781ca 0x19d601186748c7f) (w 0x2f120e5c0230395 0x2332117c22f045a 0x2ea41df46bb959e 0x13bc03d8bc08e6b)) (q (w 0x1cde39b888a8eaf 0x17a3b5c9ab00bd 0x17d402f4417882e 0x176e2ed805e8beb) (w 0x17a2eec5dd00bd 0x17042ff450b8a16 0x14462e085108bff 0xc422e8c5d100bd))) (q (q (w 0x8c18543118046 0x10962e084248617 0x17a27dc02309f5 0x17cc02f45ed8bda) (w 0x183e011860e8be7 0x17a306c0230c19 0x104402f440d881a 0x105620a805e8823)) (q (w 0x109a211c5c10845 0x107402f44278b82 0x106e20d805e883b 0x16d22dbc0230b6d) (w 0x8c27c45b58046 0x17be2f7805e89f3 0x16e2186c0230619 0x17043a845b98046)))))) (q (q (q (q (q (w 0x1e4653d805e8ea3 0x143a3d8c5c114b1 0x8c32b450f8b82 0x1ece56f805e8caf) (w 0x17a35cc0230d71 0x8c37f45a58b4a 0x1ed65ab805e8dff 0x2f0a36fc6df00bd)) (q (w 0x1a8c02f47b78b82 0x1efe47b805e8d47 0x1c9a37ec0230df9 0x8c31947278046) (w 0x1cc601187308c67 0x17a3aec0230eb9 0x2b7402f47838f06 0x1f0e52b805e8f83))) (q (q (w 0x2d923e3cc0100bd 0x236402f47cb8b82 0x1bde2e086f68fa3 0x17a3f0c5c11211) (w 0x8c2a5481b9036 0x15be2b7805e8a97 0xb222bec5c10af9 0x2a3c02f42c98046)) (q (w 0x25e04b805e90e3 0x2eea34bc69700bd 0x8c39948798046 0xd562e083548e67) (w 0x20e2411c0231045 0x26a402f48398046 0x236e5be805e91b3 0x2ce2329c0230ca5)))) (q (q (q (w 0x152402f48f78b82 0x23f60118a9e8a93 0x17a00ac01500bd 0x8c48046f98df2) (w 0x24265fb805e9203 0x43248ccad900bd 0x243c02f410d8046 0x1a1e343805e921f)) (q (w 0x17a492cc2300bd 0x8c218494195b6 0x1c06380805e8863 0x182a0e0c1c100bd) (w 0x8c16e460b8046 0x24a6011892885bb 0xc6a49cc0231271 0x8c4ee431b8046))) (q (q (w 0x261e0118b5a92df 0x259241bc023106d 0x170456a49658046 0x2656578805e931f) (w 0x239a3c4c0230f11 0x322402f48e78046 0xb3e2e082ce934b 0x17a104c5c10411)) (q (w 0x170455649a99952 0x28e051805e9357 0xd92318c0230c61 0x1d1c02f43658046) (w 0x26b657a805e8e8f 0x17a4d7cc7900bd 0x2ff402f442b8856 0x18e631c805e9367))))) (q (q (q (q (w 0x17a0a5c0230295 0x175402f49b79992 0x26fe0118a108bab 0x116a4cbc023132d) (w 0x316402f445b8b82 0x19e01180669383 0x2d20ebc02303ad 0x176402f40b58046)) (q (w 0x26ee4dd805e8bb3 0x188a0acc02302b1 0x8c40946238046 0x270e0118a049027) (w 0x180a0f1c1e300bd 0x8c23946038046 0xc26011830888e7 0x158227bc02309ed))) (q (q (w 0x170434145618046 0x170435346838046 0xabe01182ae8d4f 0x17a355c5c10d55) (w 0x1e2c02f4235846a 0xd7e1af805e8f17 0x2c6243fc87f00bd 0x1da402f49c78b82)) (q (w 0x1d863b0805e8ed3 0xb5a448c0231121 0x8c5a142d78046 0x273e0118ab0939b) (w 0x17a3adc0230eb5 0x203a067c023019e 0x17c402f480f8046 0x22de01188b68be3)))) (q (q (q (w 0x17a373c0230dcd 0x8c16648d791ae 0x233e467805e859b 0x113a434c02310d1) (w 0x2fc02f444f8046 0x1f8e01187e2817f 0x24fa2b4c56900bd 0x8c4ac493f8046)) (q (w 0x248e011892292b3 0x1992142c0230509 0x2252332c5c10046 0x8c24145c18b82) (w 0x22564af805e8907 0x17a4afc96700bd 0x234c02f48339066 0x259e653805e91a7))) (q (q (w 0x251a1f8c3f100bd 0x32c402f49478046 0x5ee011817a93ab 0x239215ec0230579) (w 0xa0402f48e58046 0xfee01183fa8503 0x13f2366c6cd00bd 0xcbc02f44fd8046)) (q (w 0x10a6214805e865f 0x1272376c0230dd9 0x8c338449d8046 0x1d2601187488ce3) (w 0x17a011c0230669 0x177c02f43358702 0x17e60f805e8703 0x246a0cac3e90329))))))) (q (q (q (q (q (q (w 0x1ce40d5854d043e 0x16e41d2835d0dae 0x20844e989791832 0x87e12888c310fa) (w 0x22e21d2c92710cd 0x140c56943e998fe 0x177e16082d68a9b 0x18ac31485a70bf9)) (q (w 0x1d742818c1c8b4f 0x228423b88ac8bfb 0x213c18488428e73 0x21944118862924f) (w 0xeec14982ae93b7 0x2776319865904da 0x278e45c84e50fe1 0x21944318c55107d))) (q (q (w 0x27c60be80c493db 0x1ae24f9c76d1859 0x280616089ff84e6 0x273a502c7cd10a2) (w 0x17843934a0784e6 0x48c4134a098bba 0x18ac17785649423 0x28ae37e871a942b)) (q (w 0xc9c1c484cf0ded 0x28d624f87988def 0x1cc251cc18b0d1d 0x292e0448a499322) (w 0x252423280b70d49 0x25c426a836306d6 0x1f62232c0f3092e 0x212426e894982de)))) (q (q (q (w 0x2122526c7b902fa 0x28d60bb8173146a 0x5fc4244a53949a 0x295652987d909ba) (w 0x1d9c4ae88450ff1 0x1fe252bc03f01e6 0x25764ae813f019a 0x184c41286210291)) (q (w 0x1a41b4883b10aa 0x12c4302895d146e 0x295c03984dd1092 0x51c09f414997aa) (w 0x2f540a486f101e2 0x1f6452a8799027f 0x51e0b58a4d14a6 0x21c30283d50ff1))) (q (q (w 0x117204dc09b0106 0x180c383884d0f3e 0x186c039899d0d22 0x36c07981f303ce) (w 0x2b240b48265181e 0x210c19d809b093e 0x45a0a4c0d3122e 0x4b451b883d181e)) (q (w 0x526069833b0292 0x28dc3eb81ef0221 0x55c37582fb05fa 0x44604d809f0292) (w 0x5a430281430f19 0x26c0888069146e 0x2b2406887d68137 0x26c01d803d0c0a))))) (q (q (q (q (w 0x1f62068c14702d6 0x1ee2068c0d1146a 0x2122088c0d11292 0x3443dc817d0326) (w 0x125c42440d18222 0x446068879902fe 0x1e6408881730fb1 0x1bf436040d181a2)) (q (w 0x4520a3c30b0223 0xcec6074149887a 0xa7416c41e7813e 0xa7629b81ca84cb) (w 0x19641618a0f05cd 0x30a221ec63305ae 0x8d42a4845d845a 0x1f5e32988b88f3f))) (q (q (w 0x24143f885bb10d5 0x134c123825f0f0e 0x266c2d48bff098e 0x25261168566907b) (w 0x1e1c17789c30001 0x18ac55a833b00a2 0x1b2c2d487c3107a 0x1e7e2d4879f0c66)) (q (w 0x24a222ec45d15f5 0x20f6123800100f6 0x22c419d87a309ea 0x188426580430ca6) (w 0x16a425884c708ba 0x131c4cd83eb0f0e 0xae4033445d89a6 0x117435b82470c36)))) (q (q (q (w 0x266c2ad83eb0f0e 0x117626984c70b52 0x172a265c11b12c9 0x238c54282d70552) (w 0x278453e886310ca 0x46c256495d8e62 0x12b613989650b9a 0xe9c256878712b9)) (q (w 0x27842f080510676 0x156c5ba85370e62 0x8a42878a2f156a 0x16a431582ef112e) (w 0x117457985f90f3e 0x1174315822d0b7e 0x101442f445d8b52 0x187416b816b02ee))) (q (q (w 0x252447b44ad8fb6 0xc2a4a4c79f08ba 0x450782c3046e 0x196417386af0d96) (w 0x23dc177863304e6 0x24aec79f08ba 0x25742564a35821a 0x117447b82fd05de)) (q (w 0x28cc43544ad8f3e 0x27d44a3898b0d82 0x56c0b18405022a 0x6dc16c89070236) (w 0x8a411982ef0366 0xca421b843f0bc2 0x16a44a68bff0412 0x117447b822d095a)))))) (q (q (q (q (q (w 0x132c483415b8f3e 0x1e3405442338c3a 0x69c08d816312ca 0x10143c380e3120e) (w 0x118c119815b02d6 0x2534194843f086e 0x161c2c183950a56 0x25245ff85bf095a)) (q (w 0xbbc17e822d0452 0x1e7c22e820911ee 0x216c39340a98b52 0x38e35c827310d6) (w 0x6dc16c811501b6 0x224446415b8366 0x1ab44c487070eea 0x1d644fa8637171e))) (q (q (w 0x226039816b02b6 0x2220adc2fd0639 0x2260b584050152 0x16a447b815b0f6d) (w 0x8ce054815b864a 0xca44de83e50f0d 0x11762d481b70bfe 0xaba231c7650fe1)) (q (w 0x38c42d844904e6 0x10fc4de84630e4e 0x16a4044823308ba 0x2260b5840500e6) (w 0x441d813310bd 0x118c1ef8af30962 0x1cc2d489bd0f0e 0x17840b584050152)))) (q (q (q (w 0x2a4202815b0112 0xbf447b408982d6 0x1abc5c7885a81c7 0x5a4319878901b6) (w 0x1e1c1ef8aa10ea2 0x160c1758537080a 0x8a44ec84630896 0x22447b82fd045a)) (q (w 0x2262d4816b0152 0xd8c4588b890485 0x1e8c194883d00f6 0x183c30684770a6e) (w 0x18cc398869f0eee 0x47a0adc001048e 0x1784039815b080e 0x2242d486270be6))) (q (q (w 0x16a431584e11126 0x8ce2d484f482b7 0x8ca0adc78702b6 0x56e0ad823384be) (w 0x56a175c4d90651 0x16a431385f3156a 0x1ed455a415b8112 0x238222ec5a90893)) (q (w 0x15a42ee80bb0292 0xcec2f98625086a 0xbf416c845d0f0e 0x6cc0db808902b6) (w 0x2f2a044c16b0b52 0x238419d80f302d6 0x6dc16c82fd0f0e 0x5260b584050366))))) (q (q (q (q (w 0x28c0adc5f3080d 0x16a447b862b0c4e 0x2a40448149095b 0x24942c3850c8113) (w 0x15c02c8aef11ee 0x9f40a9816917aa 0x16a40db812d00da 0x15c119878680af)) (q (w 0x12b40d981af03a2 0x118a02bc16b0152 0x8e403781498586 0x16a412f813d042a) (w 0x1e1a037c0890016 0x282c15c806f178e 0x20ea037c16b0112 0x224c02882158962))) (q (q (w 0x2a425680730f0e 0x4e2119c0891342 0x1bc4043803b11f6 0x15c002823304be) (w 0x5ac50580a900de 0xfc30c40578112 0x97c041806b013e 0x8540a9403f8b52)) (q (w 0x1e1c449812d00da 0x3c407681af007e 0x12b40398a0b00ae 0x5ac04489a10152) (w 0x52201fc16b080a 0xfe01f808905fa 0x15e3ed817710bd 0x1fa414f849d0e91)))) (q (q (q (w 0x5dc3e987e70fba 0x140435e406b86ae 0x22843f288b1019e 0xe04258807300d6) (w 0x25443988a7d046a 0x267a036c0ef0eba 0x9cc4b28c95021a 0x196402b806d0a1e)) (q (w 0x1e1c1ef80010c66 0x225c17780a90b52 0x1012036c03f05fa 0x1b6036806f82d6) (w 0x4cc035840900e5 0x18ac07784b1063a 0x1d744a8800100ae 0x97c09e83df0d6e))) (q (q (w 0x2a401f806d0f0e 0x2f54028406b8b52 0x1f84039408987d6 0x152435b813d0cca) (w 0x2f3c03940cf8bc2 0x178415783f707fa 0x4743cd82730c4e 0x16a42a4817f02fa)) (q (w 0x1ac036808904ba 0x1062099c03f0152 0x20f445882af0f96 0x10c31385e1019e) (w 0x217c139805117aa 0x22409987a31142 0x16a4036854900d6 0xfe03780a9007e)))))))) (q (q (q (q (q (q (q (w 0x1ae17e85a90b25 0x1ca036c1b31639 0x13f4275832b138e 0x254445088b31162) (w 0x143c489875d0ca6 0x12c417e85a90a92 0x33e02183b709be 0x8c40e880051541)) (q (w 0x1b45ea851115de 0x10c1db80cf0d6e 0x152401f80a90366 0x14403582fd0b52) (w 0x21ac47888ca80a3 0x33e02880e280d7 0x18ac26e84b10fad 0x2412071c2fd0b52))) (q (q (w 0x38c3d68bff048e 0x33c46b8051007e 0x1d72028c5a905fa 0x38e29280cf9216) (w 0x22b2099c6c11025 0xbd416b414993c6 0x30b20a9c7df10b2 0x193c3b6873b0986)) (q (w 0x8ce15d82bf0d02 0x1b9c16b82ef09e9 0x16bc43087fb0466 0x29f401f85a9042e) (w 0x174a11cc73113c2 0x2545da425d849a 0x238c11c425f82ea 0x2a4287825f0c02)))) (q (q (q (w 0x187417782d68473 0x8e4431440991ee 0x259211cc03f0812 0x31dc3f4840985ea) (w 0x28bc06482328833 0x48c0cd81fb1146 0x204c52782e70586 0xfc10b85af05ea)) (q (w 0x196436582730a1e 0x1cc44f08a7d0c66 0x2a402882390832 0x127628187ea8193) (w 0x23dc2f0825f006d 0x8ca01bc5a90c4e 0xb5c51782c3093a 0x1f9c01b82ef0452))) (q (q (w 0x278420c80c90fa6 0x8e4139873114fa 0xfc10b85af0a1e 0x1ada01bc0a900a2) (w 0xb5c2b286e9048e 0x17845f4806c8193 0x8e62d4862711ee 0x12c432989a10201)) (q (w 0x1784194862509aa 0x140428885cb0b56 0x1cc44f086330d96 0x1b2c4b8810084bf) (w 0x25c44d044198c66 0x106625886530832 0x2bcc2f082c30c19 0x97c5178a0f0832))))) (q (q (q (q (w 0xb9c2df8bff0a6e 0xbbc44b822d0452 0xfc2d482730472 0x18cc32c803700a2) (w 0x8a639889e10eee 0x1444147870b0c55 0x1b62d4806d112e 0x12c44d884f910bd)) (q (w 0x252c30685e10c4a 0xc3436286c90eee 0x16fc29b886b0c3a 0x97e39688a08473) (w 0xc3224ec1231159 0x8e2256c60d11e6 0x23dc177822d0452 0x2a42d4803700da))) (q (q (w 0x12b201bc051007e 0x12743f8406d8586 0x8e625886528453 0xfa4064449d846a) (w 0xfc054865300da 0x159c2df853700a2 0x1b445c40c98b52 0x16a42df85370192)) (q (w 0xf3c13e406d807e 0xedc28686cd0f16 0xeb4021809709c6 0x1b435b82350bda) (w 0x14405485a9036e 0x10ec25f4043806e 0x18ac02880a90c4e 0x10e2d48043045a)))) (q (q (q (w 0xc34364894b09f1 0x1b642f849d0c3a 0x144054831d0831 0x10c2f085a90c4a) (w 0xae434340c9807e 0x10ac3608101046b 0x12c403688a10fca 0x32424e85a90c4a)) (q (w 0xfc05480430bc2 0xdc22e803700a2 0x189c21d8ab4806f 0x16a401b82ef0c56) (w 0x18ac313843b097e 0x2a4028803705de 0x73415840378b52 0x11dc042403f8566))) (q (q (w 0x21ec0828a4a8087 0x1abc3194051971e 0x1cc31b805100db 0x134c08e875901a2) (w 0x1f84194405189ba 0x14427084d309be 0x21607b8a2680a3 0x2382054c305046d)) (q (w 0x238426a803507c6 0xcdc0d6405180a2 0x32626a816b05d6 0x41659481731879) (w 0x1d4c13985b710cd 0x453986fd0d72 0x3620e6c6270b1a 0xbfc00581cd01b6)))))) (q (q (q (q (q (w 0x3b45288092846f 0x8dc0648007063b 0xae416a80d10bfe 0xf9c02080b112d2) (w 0x1440b5810505d6 0x732020c78709aa 0x3260da82b904ca 0x284c15182c30399)) (q (w 0x284a064c1b50192 0x4160da82a1054e 0x36c1f380c908c5 0x20ac078810501a2) (w 0x10426a82eb06d6 0xb4c0b580510f0e 0xdac41580f1020a 0x1354175836902d6))) (q (q (w 0x10602887870082 0x3260db831d035d 0x218a082c007066d 0xad441685c102e2) (w 0x2784135827304ea 0x1cc435c86af0e0e 0x74429986330d22 0x36406d80d10002)) (q (w 0x414064800b008e 0xd8c1b580b10572 0xbac4b4836908ca 0x1040db81b3042e) (w 0x131c26a805102d6 0x5dc3f440418f0e 0x2ec48c40b19162 0x1fe2064c871029a)))) (q (q (q (w 0x12a402e88db026a 0x69a06cc417135e 0x4dc3fc410581ee 0x2e648c88db0172) (w 0x2e43c883950209 0x2e648c88db0192 0x1f4406487130a19 0x251205cc0b901b2)) (q (w 0x3662cd86f90bda 0xae439186cb0619 0x416258861709f2 0x20320a6c9e10e61) (w 0x310a0e6c01102fe 0x1f3c272423785e6 0x219c3f68851074a 0xa8e161830c84cb))) (q (q (w 0xa9e09a81370ff9 0x257a169c4b10c5d 0x219a16ac6ab15de 0x104419442eb92b2) (w 0x288c367851115de 0x53a013c0270a6a 0x1a4218ec05500ba 0x63c4d14295852a)) (q (w 0xcde537830e831f 0x1b0a1cac50b16a9 0x1ff4281873104e6 0x19521e7c7190db6) (w 0x2d541e743e78bda 0x106632d896c87d3 0x72c383852108bd 0x94410286910cd2))))) (q (q (q (q (w 0x22d4459885f1162 0x13ec4c9871a8857 0x117649f80008877 0x2232c4a305b5) (w 0xf7c22e449d92b2 0x1f14160849d116a 0x10ea22ec4191092 0xfdc06d807313ea)) (q (w 0x5541e4443b8832 0x13e41778445096e 0x1b0438d830d09f6 0xe7402e80550dfa) (w 0xf4421c84350816 0x117404a843b080e 0xbc3678a0c80ab 0x55605e80fb011e))) (q (q (w 0x55423089570c2d 0x15602a82b90d1e 0x119421084371475 0x55602a838f017a) (w 0x3e40d181a7145d 0x2f402a839302aa 0x40e28a6a80ab 0x2e9c5ca87f90db6)) (q (w 0x3e405e80db0dc6 0x2f4353868682ab 0xad41e4c2b90d1e 0x7943e443d181b6) (w 0xf461e881c50e1a 0xf4442883c912b1 0x1bf4360873112aa 0x42c1b243c98002)))) (q (q (q (w 0x29cc37e81e90d82 0x257c48b800103a2 0x58428885d1081a 0x23407c83c905aa) (w 0x5541c8839302aa 0x9c548410b80aa 0x3ec34e802f005a 0x19a0aac10b017a)) (q (w 0xc9432a42d58582 0x10ec41984230f62 0x55405e846508ba 0x10820aac10b00aa) (w 0x10ea1c2c327070a 0x76c19284370caa 0x5541c784270842 0x42c07d802d005e))) (q (q (w 0x15605e845d00aa 0x128207dc14910d5 0x22843f2885f0246 0x6b40d889c08217) (w 0xe3c1c98427035e 0x15407980f1017a 0x42c23b80fa8293 0x1a44383871108b2)) (q (w 0x10e40ae831d1066 0x36c2138421073a 0x1cc1b7841907ee 0x154079838508ca) (w 0x176a07dc149017a 0x42e0d387f907d2 0xcac08587b10bd9 0x6c42b082950c92))))))) (q (q (q (q (q (q (w 0x20340d781ad145a 0x52407d8391094a 0x15407980f100e6 0x106405e83f701b6) (w 0x58c0b3871c80ab 0x118422f807281f7 0x42e1fb80db0656 0xcac1fb80db0529)) (q (w 0x28a20a4c46100e6 0x1f1c3e0827d16da 0xcfa0aac3250a16 0x1d5202ac0550292) (w 0x36c3fe873104e6 0x402a80d1038a 0x245c31f4149817a 0x69c51680550f82))) (q (q (w 0x52420c80bd101a 0x42e383810a8293 0x2d540aec32b0529 0x52436d816100e6) (w 0x2f40d383f701b6 0x109c285839c8293 0x167405e80270a6a 0xbc36783cd01f2)) (q (w 0x1a42013c149011e 0x16b41ef86550efe 0x17445118421064a 0x58e1fb850f0a1a) (w 0x3e420c809713e9 0x116219fc43701e2 0xfdc06d833f1492 0x3e4210842700e6)))) (q (q (q (w 0x2994215433f817a 0x47434883df0e0e 0x129454480010b5a 0x1cc0138163067e) (w 0xbc07c80f1079a 0xfdc06d8149011e 0x1540688419017a 0x1e5c21c831c804f)) (q (w 0x16b447083d9122e 0x106434e8461079a 0x9c046805502d6 0x1e1c1ef8b60805f) (w 0x5ac1e68393063a 0x10e421b815d011a 0x36c21082db064e 0x9c20c80bd07ee))) (q (q (w 0x15401780f300e6 0xbc1c880fa805f 0x10940514027804e 0x15634f8632805f) (w 0x1a7c1e08bc10485 0x23e34886330de6 0x19a4319875713ad 0x52639a83c081f7)) (q (w 0xc54000820508e5 0x2e0a0aec8570632 0x4f20b1cb67004e 0xc44151824705de) (w 0xc6451f431d8586 0xdc565433f862e 0x166c0ae88770a16 0xcfa1c2c15d10ee))))) (q (q (q (q (w 0x215c1c2833f829a 0xe760678528870b 0xc641898829038a 0xca21c2c38510ea) (w 0xc4c50d43c98bde 0x86c2fb43198632 0x1d744a883bc879b 0x215a18ac3150626)) (q (w 0x142c512433f867e 0x21d4067831887a3 0x21b4414816307b3 0x11f43de43e9862a) (w 0xfa4437882d01ca 0xfa618a886d1492 0x29f418c894110e9 0x21dc19f88290e62))) (q (q (w 0xc4c460431982ba 0x142c6364313862e 0x21f4189886f07b2 0xcfc52488770632) (w 0x21b41c2882902ba 0x21041f48873062a 0x142c003801482bb 0x175431d856e8627)) (q (w 0x1efc28583250f82 0xca41f0856e862b 0xc4c18a8421119e 0x2d8a189c005000e) (w 0x25c2ab85f10bde 0x1efc0f6850b0626 0x5204bc39503b6 0xd141cc800b0842)))) (q (q (q (w 0x31c38083290686 0x52063c0970a16 0xf141cc41ed8a16 0xf1457c82fe8627) (w 0x168c2f986290536 0x31c3e08783145e 0x25c285876b0e02 0x64c2f98c9a818f)) (q (w 0xa6c1b183f30652 0x187c051881a8537 0x55214dc29b0f06 0x25c42f98995082a) (w 0x142c14d83430652 0x16842cd80c70afe 0x1f0454940c7812e 0x25c28585a1018e))) (q (q (w 0x1ed44b68772812f 0x74204bc50b012e 0x155c23440c7965a 0xabc38f86b882ab) (w 0x2cdc4228b028537 0xc5e2448656862b 0xbe425b83050ca5 0xcc218cc25704b6)) (q (w 0x88e1118251049a 0xb3412482890c9d 0x237c24186b905ae 0xcc60ae817d0582) (w 0xb7219fc16f1025 0x5d44c6417982f2 0xe1c1c08acb0646 0x24644e585a10f8e)))))) (q (q (q (q (q (w 0xb5a0bac50b0d46 0x1bf4360863d0ec6 0x222c61a89588687 0xe16382884c8703) (w 0x25e41218bf5120a 0x21521c3c2510eba 0x1a3a1c2c251070a 0x10bc10f4395893e)) (q (w 0xe544d0853b0faa 0x27f41c28953057e 0x2564146838700f6 0xd0c348894b0eba) (w 0x1f4320421f8702 0x219a1c2c15d00fe 0x1d341c2824505be 0xac448280a70512))) (q (q (w 0x1c3446a8763056a 0x87c45f881910a2 0x25e439889550702 0x76210fc3430eba) (w 0xb3432741d9830a 0x176a1c3c15d0906 0x20421cac2670bc2 0xf160cc819f184a)) (q (w 0x14721d9c4770765 0xd3c0ed43d98fea 0xb5a016c37b005a 0x77414341db874a) (w 0x1b2c32c830f061a 0x60c1d28336850f 0x8e425443378312 0x3f420e8135116a)))) (q (q (q (w 0x4d42548c8d098e 0x1544964239883a 0xe9600088cd00ab 0x40eb83070151) (w 0x5740b5816900ea 0x60c26981508153 0xb5c0ed82ef019a 0x3a415b43e1826a)) (q (w 0xb9c101823b0c96 0x40eb87950602 0x256c319816900ea 0xaec3988955103e) (w 0x258c27c43e982ba 0x22d44a78255156e 0x5743d588bf1032 0x60c0c487ed0316))) (q (q (w 0xafc45f881907d2 0x1acc44d42558576 0x2a41f0825507e7 0x22fc40c80a104e6) (w 0x219c37e871b0c66 0x1cc44aa881f12b6 0x214409a80ed0472 0xb5653982d484ab)) (q (w 0x281406d834907e5 0x8e611c886704aa 0x99212ac9ff10a1 0x1fb445a82658246) (w 0x1fb21f0c1830316 0xab445a8bc704ca 0x95415c876307c2 0x22a444d83fd01da))))) (q (q (q (q (w 0x13e212ac8670472 0x9963f6892102ee 0x1c4b4849f0121 0x62c0b482ad8016) (w 0x3b411c8265116a 0x135c07a809084cb 0x2d521f0c00b000e 0x24a4463850b0796)) (q (w 0x1c0458a6f074a 0x1d443388510016 0x1d8c15a43cb8002 0x142c14081bb018e) (w 0x11bc30440c790a2 0x2a2c30182b506e2 0x22fc463870d020e 0x242c34886f31116))) (q (q (w 0x214439889550eba 0x14045aa410782ba 0x316c1e08ad30656 0x255408380c7119a) (w 0x1d7439886f30e86 0x22d41e5888b0d22 0x5a403a800107c2 0x22a400382650306)) (q (w 0x95444d80ed0472 0x222c19088cc818f 0x9560b58336820f 0x5a2063ca2b018d) (w 0x2f1a0c4c1890116 0x22d40bf82dd0572 0x1b0443c87ed07c2 0x40b488670dfa)))) (q (q (q (w 0x3b40c48a6f0f56 0x22d449086528503 0xa040b581830316 0xaac1f442818472) (w 0x841fc81488557 0x5260ae86910de6 0x193c258855d0cad 0x26fc17782f102a2)) (q (w 0x22d41558149061a 0x93413280cd09ae 0x24431981d70492 0x9540b4886700ea) (w 0x222c37e86c10e36 0x2c00380010502 0x22a445f88190142 0x214444d80ed0472))) (q (q (w 0x1fb2063c15d018e 0x1d9a0a4c8a90d32 0x8e40a4800f801e 0x5a404882ad116a) (w 0x1c37e86c104aa 0x52606380ed0016 0x1e4320873d10cd 0x24a44bc895500ee)) (q (w 0x231c386875d0e62 0x206405089b71706 0x214400080ed117e 0x6243d58a6f02ba) (w 0x1de07680c70292 0x22d203cc7370001 0x8e42588921165e 0x304a063c0770256))))))))) (q (q (q (q (q (q (q (q (w 0x2fc463849f00f2 0x1bcc38888eb119a 0x2f3c44d8a110d22 0x30408d88a91116) (w 0x4ac3f6823910ce 0x62c4b480c700ee 0x1e434c88b480f3 0x22a403b812b0fda)) (q (w 0x3dc0ba40778472 0x31e160817880f3 0x2c140b083f717c5 0x1c341608be08293) (w 0x1f3400380010292 0x18cc357827300ee 0x526428881f1406 0xcfc3d581d90fd9))) (q (q (w 0x416083cb018e 0x52442886fd0d82 0xad20a4c0770f9a 0x5e600082c10e1a) (w 0x1f343f682c1067d 0x214437e86c100ee 0xf2c0ec87aa84ab 0xd243e68a05018e)) (q (w 0x214437e86c100ee 0x95400081491136 0xf4c1e488d48293 0x142c3d588fd076a) (w 0x177425c80c70bc2 0x59c50280010582 0x1b043ba86af02f2 0x214444d86fd0c66)))) (q (q (q (w 0x36c05e80bb01ee 0x1dc3e6800b0292 0x64c3d540bb8472 0xd241988159116a) (w 0x22a445f88191136 0x214416080010472 0xb5205ec0770f9a 0x3dc0b481d902d6)) (q (w 0x1dc3e6812b017a 0xe1a05ec00110a2 0x22d462f80c78592 0x1b040eb82490326) (w 0x1d404886fd0c66 0x21440008255017a 0x2064050800b000e 0x22a403b87cd117e))) (q (q (w 0x219c0ae80bb0472 0x2460ae820680ef 0xa05dc15d0ef9 0x574325400382ba) (w 0x5260ae864c817b 0xe320acc15d0415 0x57436b416782ba 0x81e0ae880482f3)) (q (w 0x1912105c15d0c81 0x5741b0423982ba 0x5c60ae817084ab 0x27e2132c15d163d) (w 0x5742cb428182ba 0xab60ae84bc8557 0x75a16ac15d18a5 0x5742ae41d782ba))))) (q (q (q (q (w 0xc360ae844e85bb 0x8214fc15d053d 0x5741fd402182ba 0xcde0ae852c8643) (w 0x18ca0aec15d0965 0x2144000870d0916 0xe1e27889f086c3 0x8ba017c02f05b5)) (q (w 0x1418a422f836e 0x9de13b89ce85b7 0xc5618782e30481 0x10e45f98b090229) (w 0x2341c8871c871b 0x105c2544391826e 0xf261058206876b 0x2a121e5c24f0d29))) (q (q (w 0xbc44cb43d3819e 0x19c2b2875303c2 0x24ba0e5c6fd0396 0x1d6c35c86910b8a) (w 0xaca0f0c2c701ca 0xb1e161860f0b8a 0x13e173804f05d1 0x7621f0c20b0c8d)) (q (w 0xc0c17343e981da 0x18cc4aa8659171e 0x17f21f9c2730e62 0x227c42843218642) (w 0xa341ae853e87f3 0x1c6c18783110d36 0x2f542d3435d8d82 0xcc18b43fb85f6)))) (q (q (q (w 0xefc1d08652862f 0xd721d0c6910de6 0x10562dc85b7044a 0x191a032c06508d1) (w 0x80c2e5820b0a32 0x10660cd827303fa 0x10763cd816d0fb5 0xc6c0fe82030501)) (q (w 0xba6319865905d2 0x5b63d4816d0fd5 0x109e3528bf308cd 0x19a2215c4f30e4d) (w 0x15442f443b8196 0xfdc25c40559166 0x10920a5c1a70296 0x11ac0128b3717e6))) (q (q (w 0x5a43c3812f000e 0x11160b580f915ae 0x113e49d8bad04f9 0x29cc35d84510439) (w 0x18ac3d68a170b1a 0x1e1c08f88930c1a 0xca42f083790652 0x1dd43a986910de6)) (q (w 0x51431482b90dfa 0xd3c01281170226 0x28c3c3816b0656 0x22c21a7c84512ce) (w 0x11aa1bcc7a702fe 0x1e1c0978445069e 0x2b5c39081690002 0x25aa1a7c16b01f2)))))) (q (q (q (q (q (w 0x11164228b2f0e4a 0x14f414480a704c9 0xad40cf851318b6 0x14a448d85270562) (w 0x13f44624451838a 0x51c2288887114a 0x1cc434f86af14fa 0xcec12382310c66)) (q (w 0xca40f3809f074e 0xcac0a182b9025e 0x1e3408b842717e6 0x4c0038bcf08d6) (w 0xd3c01d884502d2 0x3443908001088a 0x50e0b580f915ae 0xc0c15f88c305d1))) (q (q (w 0xec404f41e78586 0x50e39281428463 0xd3e0b588310b59 0x109e3ac8a0709d9) (w 0x5b60b68a070839 0x5b41a7834708d5 0x50c213826f1566 0x40b4811b01a2)) (q (w 0x5b60b580f90056 0x141a7c12f1541 0x5a40a18035083b 0x140b686b50e42) (w 0x3e401587250a1e 0xd3c470442782d6 0x5b435a84271566 0x143c01581690e42)))) (q (q (q (w 0x50c07c800502d6 0x1074470402b8e4a 0x1c840b48ab30286 0x5b60b580f9010e) (w 0x161c177886909d9 0x8bc20f8211178a 0xc9c03883af0462 0x2384000816b07de)) (q (w 0x103459b422f8eb2 0xd3c19d822e869f 0x5b43c08025068e 0x46c470812f0146) (w 0x21c0b487211566 0x50c07c800502d6 0x10a427f40258056 0x16b401580f91352))) (q (q (w 0x96012816b0286 0xd2015c0f70d65 0x2f3c137414387c6 0x4dc09786fb02de) (w 0x5b60158025090e 0xa9c37d840901a1 0x9408d8137025e 0x8be0b684170056)) (q (w 0x5bc5cd81951651 0x6c40d781ad02e6 0x65601580250df6 0x3cc0b480590cd9) (w 0x13240b581950286 0x5ac0b6840b045e 0x1ad410083ce80b3 0x1bcc533836f088e))))) (q (q (q (q (w 0x1d41fb81a10d22 0x6240b484671002 0x344008811d172a 0x69c0bf817d0192) (w 0x5ac0158025101a 0x1bcc4d3401180b2 0x1d408f8691179a 0xe44079816912ea)) (q (w 0x36c500414382d6 0x5b608e85ad12ea 0x5b41da890909a1 0x440a1875901a2) (w 0x325c406401180b2 0x1e1c07981690106 0xac012801111c2 0x25da008c05902d6))) (q (q (w 0x4409b812f192e 0x46012802b00b2 0x4e40608bcf11c1 0x21a445940598022) (w 0xbd44b2856c8183 0x9440687e504be 0x11b209bc8e101e6 0x2a209cc41b134e)) (q (w 0x1abc0bb87d30fce 0x18cc37981390cb2 0x4dc64b80a10d22 0x5a406880ef00ea) (w 0x940b580590312 0x3cc3c380570022 0x100c2e7405991c2 0x6f40e185010832)))) (q (q (q (w 0xc0c3f58be1143e 0x1abc4f0817705e2 0x259431186330e62 0x4de08d8a0704e6) (w 0xbbc43486990fd5 0xca41d785870c56 0x4dc4b384bf126a 0x402b801106ae)) (q (w 0x16c02e811b01a2 0x1e1c02c808302d2 0x4de0b588e101e6 0xca41d785870181) (w 0x17408d8001126a 0x164041816900b6 0x5ac47080f30f0e 0x15c09b87e505ea))) (q (q (w 0x16c4b2896680b7 0x46c09b87e505ea 0x164041816901a2 0x238402b878701e6) (w 0x764406405982d6 0x32c376405b810a 0xe4c0308a7f03f6 0x22c02d812d00d2)) (q (w 0x164000885f004a 0x1034285859e80bb 0x31416089ff0d46 0x3444ba80db01e6) (w 0x306450885f064a 0x4de04289d11019 0x10ea060c0250182 0x18453f8bc903f6))))))) (q (q (q (q (q (q (w 0x16c08d80690726 0x94060808b00ba 0x17602c80010022 0x27fc35181630a19) (w 0x36c07980c50582 0x94045805b12ea 0x44450885f01a2 0x1b1a02dc05900ba)) (q (w 0x3cc0308213044e 0x4b44ba808300d2 0x16c1cb813700c3 0x44012816b00ba) (w 0x2e8202dc32700b2 0x494054405d870e 0x65c3fe8719140e 0x103c20688090d7e))) (q (q (w 0x18cc357865908ce 0x3060008011004a 0x69c38c8a070d45 0x30408d812b12c2) (w 0x16406880250002 0x3cc1c38b4c8183 0x14dc59586e2818b 0x26ac3098b1d0dfa)) (q (w 0x6c42c282d90b1a 0x103c21b81a70346 0x44c08a8bcf007a 0x940b5896701a6) (w 0x17406283270732 0x16400880c50182 0x3cc02e403d80b6 0x4401e89750183)))) (q (q (q (w 0x30201ec05b00b2 0x502060c05b0022 0x18cc069811504e6 0x40e283870d46) (w 0x1b6c4b08809034e 0x25d45c1816903b2 0x16c01e808b0182 0x344008802502d6)) (q (w 0x4b406b403d80b2 0x16c02880a280b7 0x3060b580f3018a 0x52a062c12b07a9) (w 0x1c5461d85e10856 0xbbc4b2835f0bb6 0x5ac0a781570236 0x69c008880901a2))) (q (q (w 0x2a206bc0250ffa 0x44e31986af0cb2 0x9cc0868815117a 0x1ff40628758822b) (w 0x514315413782d6 0x9444f5807502d2 0x161406b8b9f0002 0x6940d781ad0dc6)) (q (w 0x69c0d188010362 0x44012816b1012 0x31402e40d792ea 0xcec1d7813701ae) (w 0x5ac03883ad074e 0x245c0608975004a 0x17602c8011007a 0x1ad439885010d85))))) (q (q (q (q (w 0x9cc0a882ef022a 0x41fb841b016e 0x5ac050812b08ce 0x25d4008839901a2) (w 0x44212846680e3 0x45c3b082d881af 0xca40d881ad06ce 0x69c1c380d7179a)) (q (w 0x940b580711012 0x1c64ba89170022 0x4dc0ec809901b9 0x5ac03887fd0eb2) (w 0x245c0608975004a 0x17402c8011007a 0x35c095800e80bb 0x30402e80a300a2))) (q (q (w 0x164008816b122e 0x44c4db400f807a 0x25d440680a10256 0x22bc40580d1004a) (w 0x17602c800f10be 0xb0448b89ff0145 0x3cc042811d00b6 0x3c42f805d01b6)) (q (w 0x440b580d1007a 0x4b4663400f80b2 0x24a40b18378807b 0x1d4068805d8002) (w 0x93c406812b02d2 0xf400080250f46 0x1c60b585ad01e6 0x1d402e840714e5)))) (q (q (q (w 0x18fc095816916d2 0x401e807101a2 0x16b4079802502d6 0x5ac095809280bb) (w 0x3cc01281cd004a 0xd1452340718b5a 0x1c400589ab08d6 0x3cc012805d0146)) (q (w 0xcac47c405d8b5a 0x5a403a811f08d6 0x1c409685ad01e6 0x1c602c816b001e) (w 0x119c1a0838d0651 0x3cc012816b179a 0x7341d880c4810b 0x174038803d010a))) (q (q (w 0x16400785ad01e6 0x3e008802502d6 0x96007816b1579 0x13fc05187e109b5) (w 0x2a745e7403d81ea 0x13fc01e803501e6 0x3c008802502d6 0x27fa007c00f0772)) (q (w 0x32008c9650606 0xf02012c2fd05f6 0x94431a81cb06b2 0xd634886f312a6) (w 0xb045a689ff0191 0xf606d8b950662 0x16637e86c1018d 0x186c58e835308d5)))))) (q (q (q (q (q (w 0xc2202ec2b91876 0x1c641788223040a 0x1b8c02e82d7145e 0x69c000800f04a2) (w 0x6c440081970346 0x119a038c1af035a 0x1c5415c88d90d4e 0x24e4038890500ce)) (q (w 0x1fe4007812f1012 0x1b8a042c1a5034e 0x19c494803500ba 0x69c3fc8001001e) (w 0x6b40d88801032e 0x102c19d4035835e 0x1c4371880908ce 0x1d41d0803504a2))) (q (q (w 0x200401e808502d2 0x1fe40008185001e 0x65c35f81a70ffa 0x36c2608b94806b) (w 0x176262846a807b 0x1c615c8c3b0c36 0x1c45f088d3122d 0x1cc43578a7d007a)) (q (w 0x6b40d781c50c66 0xd40b086db0362 0x1fe440687fd034e 0xcec10f40358002) (w 0x146c16b82ef121e 0xac40518267134a 0x5a4097800f17c2 0x714043818501f2)))) (q (q (q (w 0xf941cc403d80da 0xdc2cd82110b0e 0x1c615c861a80db 0x7e42eb81f30461) (w 0x3c10f80711462 0xe0c29340858572 0x29f40e2805c8127 0x714049405d8e62)) (q (w 0x203a049c73114fa 0xba418088f10c36 0x1b402e80930a2a 0x46c009800f010a) (w 0x1b0415f82b90a36 0xf4319869f0dfa 0x3e40b4812f0e42 0x401a8087030a))) (q (q (w 0x1ee416d8586807b 0x2f9402c859b07ca 0xc6c42881fb03fa 0x3c42587f711d2) (w 0xec09f809a80bb 0x17417980590f72 0x211c42487f71096 0x46c390800f007a)) (q (w 0x61407c8169025e 0xf60008035010e 0xc2443480a314b9 0x22944628a07040a) (w 0x4bc0008725110e 0x1c840c281690236 0x87a02cc0f9010e 0xbbc315890f0b36))))) (q (q (q (q (w 0x2bdc00481d305d2 0x4c00780a30ed2 0x7ec41a86b480bb 0x22ec02e86230a1e) (w 0xf402c837b0002 0x6140b4811b025e 0xd407c80870e42 0x164392884c80b3)) (q (w 0x87a01ec035007a 0x103419483e507ce 0x407c8721001e 0x14041ce4059868e) (w 0x11ac1958059002a 0x3e43928863038a 0x1ad200ac001107e 0x143c19589db1542))) (q (q (w 0x218c0e2801508d6 0x4bc01e883f0e4a 0x21c07c872102d2 0x560008185006a) (w 0xd61cc8ac31745 0x2d419d825100ed 0x18cc34f80350d6a 0x119c287840f016e)) (q (w 0x61401580010ada 0x76404580750256 0xf645ea402b81ee 0x90c17781bb02a2) (w 0x18cc34f825111d2 0x614000800f00ee 0x3dc0ec80750256 0xac207833b016e)))) (q (q (q (w 0x5407b8467002a 0x186c0fa8468802b 0x16f4234402b95d6 0xd6015809f04c2) (w 0x1ee442a86e5062d 0x3cc347800f1092 0x31c201ec01512ea 0x36c00784b113fe)) (q (w 0x544ba80f30d1e 0x10e402d403d807a 0xba02cc1850dd6 0x16421a803d082e) (w 0x25d4079800b004e 0x1d14030402f802a 0x1bac254843f1476 0xfac19d83df17aa))) (q (q (w 0x540968185005e 0x20c0028185006a 0x544ba80f300d2 0x319c1778342805f) (w 0x4b40348001001e 0x25d407981850016 0x6d420f8044806b 0x9460786a8807b)) (q (w 0xd4015809f045a 0x3cc017803d18ce 0x20c4ba812d00d2 0x61400a80050016) (w 0xc5402481708017 0x1a7c37e86c10cd2 0x26d439840158c66 0x2fcc2104025857a)))))))) (q (q (q (q (q (q (w 0x2822015c00f02d6 0x213c2e388d111fe 0x13cc498829e805f 0x1a44388802f08ea) (w 0x213c45e88151112 0x3c03988650002 0xd3438b402f914e 0x2494286802f006b)) (q (w 0x113c0438013000a 0x1bc4097802b0236 0x5dc3f5816b001e 0x13b4078844d0076) (w 0x1401a403d89e2 0x1abc1818be0806b 0x23140e2863312ca 0x440738020808b))) (q (q (w 0xff402280351112 0x46c09788a7007a 0x22f440a80870de2 0x1fac4328001109e) (w 0x1cc276844d02ee 0xf6278816b001e 0xff400881250041 0xb9a022c00f00e6)) (q (w 0x191c45581fd0552 0xaec18181d7070a 0x16634f8307057e 0x70c18582490501) (w 0x1ae415a82e1037a 0x207c4ad812500b2 0x18cc35786fd0d82 0x99c0e1802e80b7)))) (q (q (q (w 0x1641fb86b9056a 0x1abc40f895b0042 0x229c44480450c66 0x1cc427800110ca) (w 0x8640a88bd001e 0x9c418683030565 0x1abc02d80211192 0x22f440a88890c66)) (q (w 0x11c4328001109e 0x5dc3f5897501b6 0x13c40078073089a 0xa646454021914e) (w 0x245a017cb6d04fa 0xa6c47f404581a6 0x17741fe827313fe 0x1140c78c8b0c42))) (q (q (w 0x213c4538021004e 0xbc4ba80db10ca 0xf438c812d00d2 0x5dc3f5800f00e6) (w 0x8627884ed089a 0xca423b882511a1 0xfdc1c5810f08b2 0x36c25484ab031e)) (q (w 0x4b403484cd12ea 0x1c6401086910e0e 0x11340bb87eb007a 0x13c40b5807309da) (w 0x1fac01084d3001e 0x3b404e402182ee 0x11340bb87eb0042 0x860b584f109da))))) (q (q (q (q (w 0x1dbc2f4828b0d71 0x12c4522402782f2 0x2f8428f8504805f 0xab425a82f901fe) (w 0x193c36981790e52 0x36c5df403d8356 0xf413582b30b9a 0x2054017860d03be)) (q (w 0x280c37e8775117a 0x121431986af103e 0xbbc23b88990902 0x203c16b86530442) (w 0xbe30086fd0d82 0xf600d801d1045 0x1af415b82670a5d 0x152c4264045838a))) (q (q (w 0x195a02dc843108e 0xbcc0e740338066 0x186179830e80bb 0x1162034c50b0d15) (w 0x1ddc4aa8991058e 0x292c341888080db 0x16c39880e51322 0x9cc1fe885c80b7)) (q (w 0x2600481648107 0x2162fa82fb0f1d 0x232c3bc83330ce1 0xfa049c88f115a) (w 0x924143403f8d12 0x141c0a487288133 0x91436c82428137 0x27e30588c2813b)))) (q (q (q (w 0x98a05ac2d1067d 0x1e3c2d98355036a 0x2de2cd88f7027a 0xbf418783c715a1) (w 0x30605b82ef05f6 0x263a062c8d70f59 0x31e5ea862907f6 0x228206bc4df080d)) (q (w 0x1ca06ec8ad0766 0x16e2072c47702c6 0x8140e740f786ba 0x43e05e869281ff) (w 0xfa08ac75301ed 0xfe17982f104b6 0x18636080610229 0x1ecc20880bf03d9))) (q (q (w 0xda40c640bf8a16 0x4562858bbd0652 0x47e28a85170211 0x101a01fc03f0545) (w 0x4ae0988c8d0826 0x46c1b78c75139d 0xfdc10289071482 0x4c628085da825b)) (q (w 0x4de0cc865d1031 0x4e6453897d1165 0xbdc32782ad09f1 0x261c2f28318827f) (w 0x20fc30e89050546 0x120424281588283 0x50442e41438ea6 0x21843fd886b10ce)))))) (q (q (q (q (q (w 0x50637e87750d82 0x231445d881101fd 0xb0c4a9803e81ff 0x20444268273120a) (w 0x1bf436088c71176 0x11ca01fc73112aa 0x30b416f85770a86 0xbcc327874f0ee2)) (q (w 0x52639889e105e2 0x5240ef81d507a5 0x52e28182d700ce 0x53e29c83010b71) (w 0x2e4064831d0a19 0x193c3b8843082af 0x1434351840682b3 0x1f2424f87a682c3))) (q (q (w 0x1a140ae41659162 0x18d40a1891482db 0x35445641438dfa 0x209414740d59196) (w 0x19c2b282b905de 0xcea0bcc44b048e 0x6320c7c6130bf2 0x28f419d418d8aa2)) (q (w 0x65e12d8310832b 0x65a0d0c2b90c29 0x166c2d24197857e 0x31ac113813c8347) (w 0x1eb209ecc95145e 0x69617789c50186 0x38620b85ed01c1 0x148a0d6c23512b1)))) (q (q (q (w 0x158c199814b155e 0x1804426884b109e 0x52e3988a7d078a 0x1bf43a984150ac9) (w 0x185c0a28bd8835f 0x1b4420584410b46 0xca45ba85f90186 0x5165de88171336)) (q (w 0x25fa05fc0bf0229 0x456233846b0816 0x156496802100a9 0x1eea0d8c5e1055d) (w 0x8445941cb83c2 0x26e0cf809a8043 0x9ac19083390121 0xadc4ed853d04ea))) (q (q (w 0x1fec43081c513da 0x2554432883f10c6 0x19820cfc73114fa 0x640e6c0810472) (w 0x3a446e8c4e839f 0x12405281ce83a7 0x15e42f0862c83ab 0x12c42488493055e)) (q (w 0x9e20ecc81f0e7e 0xbb20efcc4f05aa 0x196413689dd0932 0xb5413b41e18c66) (w 0xdf40f081ab02e2 0x158c2fe857b0b22 0x207c39f87f71096 0x6fe42681c7037e))))) (q (q (q (w 0xa520e3c6531091 0x232404d80e9008a 0x71419986bd116e 0x29f431986af0ad6) (w 0x242452040458e62 0x105c280847306de 0x17620f0c2050192 0x176a0f9c8d913f6)) (q (w 0x1e1450d41f584fa 0x8062cc882683f3 0x21ac42c85391515 0x3ea108c86710c6) (w 0xce462e809b0406 0x14e44e48a8b01c6 0x714464873114fa 0x304a07dc6330d5e))) (q (w 0x1eba109c88b0e6e 0x84c07d888f04a6 0x26a07dc6910de6 0x1634574421381d2) (w 0x27bc0e5886a844f 0x69c66641cb80e6 0x8be0078072845b 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,46),(1,1787947744971800582),(4,571996610354788217590283305126),(5,123159732002961),(6,98967590600843),(7,1761313),(8,4243016879569996300310),(10,140212951718164885283699897911573632737298),(11,3033037474735649379896063207712596204756017166),(16,128657893703713),(17,66499000275189672045895722),(18,164715609238867092016240209018022726516770),(19,2373324204182447391987775830417430),(20,8523413693231168536719),(21,65894242384129611611045921),(22,1058472920454586482),(23,4746383463504526401792493467656224),(24,127558852821160),(25,544988887131815968),(26,70730683825116388485349511),(27,16174653495),(28,134156257697949),(30,517972787932028935),(31,72544035224150440552128544),(32,995381289220464673),(33,4464621029226963460152),(34,581866276650408881920485548079),(39,1414163272303001611),(40,121506236358689),(42,747786514153224225637118779406),(43,123155771768865),(44,589421233734336549391709442841101262397458),(45,69521278336062065973321753),(46,3367551376800415157656411500290138221190660130),(47,136901345615986),(48,8356649896469834682718156923093024),(49,9187564043223227007144),(50,1121528813937549464),(51,3758489632),(52,8892389116448660373618),(53,747790745615228557737144483887),(54,127243907144467899847467030),(55,16175079457),(56,16712007737),(57,1753174),(59,16107331696),(60,1058472920454684786),(65,8043298377928838406195),(66,1085496714960543858),(68,132502762266769),(71,8486430053915760648206),(72,264949393471234821048244518918),(73,479174403896440057110419891295303877984343),(74,16712081615),(75,1058472921126355058),(76,71946777714159531832676183560560132128),(77,4206335084793312657414),(78,11142914413077152972814),(79,206724829847640),(81,995415378846400626),(84,4828538781645441308013817529345676446766735378),(85,1121528814071767155),(88,1035951070067343393),(89,16711958642),(90,1441218405171699737),(91,9150670557275367907443),(92,120410952581174),(93,14942407690241203429452),(94,1823976541990764550),(95,8671010166568298070130),(96,6490985164274471726193355281817632),(97,136903896244412),(98,1085477473976819826),(99,614091105199181172742953287795),(100,124259512541298),(101,1035951066040360999),(103,359),(104,442401),(106,6937198172229634782358807857717270),(107,132505983901853),(108,1121528814138777714),(110,106394622720074096650674208),(111,129207784669357),(112,9187514497032605253746),(113,57181517660198),(114,1040445321497026649),(119,1008919576698273825),(122,123708950970525),(123,68462706006797076615730122034721865760),(125,2765619113909524782231227106745515764236083247),(126,1080987066341130273),(127,411099983824577139094696388581190034382892),(128,11806925099258993901600),(129,1058469622188712090),(130,9187577548518980026400),(131,100954161428932486692036622),(132,1657386792527921249),(133,235859405758615),(134,481918149437308975),(135,1346594981489491974),(136,321),(137,3123862495734449787848293985034258),(138,1040451924875903126),(142,123155503128600),(143,202317723639905),(144,6912663591),(149,1085487920612352147),(150,896334784510454822244691959855),(152,134152364900451),(153,1855515485828022301),(155,1360219032015683619),(156,856725237611053821546581344315),(158,16175161570),(159,58488060295678794111627699401722691613),(160,614090803521209615954037129248),(161,36574175484941382955311136),(162,9187537021628550176983),(163,4026990640),(164,492748808054210104164257477494990757494818),(165,492770244269541035034822493135763956744224),(166,371),(167,13577348635934461501497),(169,927827290380238880),(170,1121523314298519704),(171,792354471409763837773624524832),(172,62476170255734852596577957397422997538),(173,134706349334642),(174,14315123814493904920648),(175,98967590600762),(176,8892384612299075870834),(177,15503909071),(178,1035883995830878224),(179,30226576990133590396829724),(182,13097638705629074513992),(184,255045873156951779398740230154),(186,1058472920454709362),(188,1121528814138884128),(189,53332219731985),(196,932329795529916561),(198,9187564043226314358990),(199,136905372795025),(200,132506251927705),(201,15100780689),(202,136905372786833),(203,1441214006856851488),(207,579425455863445901374073987094),(208,136905574121529),(209,1121528814138785906),(210,75264524637602518370402365),(211,124804368777350),(212,129207382007947),(213,14905419600110310195234),(214,1121458986961723424),(215,36271944012020025127092256),(216,134697892593714),(220,194621209362531),(223,318542513075634129344008459559992750850087),(224,9039972078437486870642),(227,123151476768800),(228,109411956121223638827786285),(229,9150548914450796593207),(230,23575307942155871548686342),(231,23575307964674969264316426),(232,11275657350),(233,4125794409231288888138392282597397246993645578),(234,2877845212730971258895),(235,8782530964222715566986650928168974),(236,465500215336639020521167863835),(237,1080949679992537120),(239,503637012845616319352831089184252593659910),(240,8080642240884012179503),(241,1058473471284396146),(242,11806425144171730042905),(243,614036093244564480353424850950),(246,1058472920119132274),(249,136904365736050),(250,1099002565973131378),(251,9150666051479267647654),(252,59487821159194543596866790298415980591),(256,126034759855837443466387482),(259,1747451636638908488),(260,1117025213437550707),(261,1751918947952836614),(262,16711614645),(263,10994736881380184383498),(264,7261716728910819167330478689017903),(265,282282369144133660350315905034),(266,121504155836503),(270,911198831170329092483483123760),(271,9150666050928168525856),(273,4021732510230953451554),(275,1058470168655405131),(276,9150566931048664883227),(277,1058470170803470504),(278,9150666051473898553478),(279,704545),(281,4126125166018348756271647798104106132606124066),(283,4125801216374089959042716460785138797541392418),(298,123624987836459926845317138),(300,1441218403963764753),(302,3991996744684384869592982791661288652735299618),(306,411077715827796721407849408258558233034758),(317,2312442300355490579888528234397714),(319,1666466566462398514),(320,247605841542286926641138581510),(321,13208990287230585815078),(322,544997683828744224),(327,132506923368636),(328,986392234323968155),(333,9186996507748172447766),(334,15637291056),(338,15101288601),(341,4021867640762111950892),(343,63779392602162),(354,11437526291494759424041),(356,1441184319908610073),(358,25841274978329),(359,1117025214511464563),(361,134156257820765),(362,14942272559708702466054),(363,4026990624),(366,15052993577442018517068),(372,247606143921333798935885725702),(373,1080895800164605984),(380,247606446115881701997610811420),(389,175925887434800),(393,981896882577531018),(398,11807001703885046210592),(399,132506251952285),(407,136904701649010),(410,129754990026866),(411,52174227224088951577941800193437548550),(413,16174973073),(414,98531328466168114862940166),(415,1441184320109912089),(417,1117024653010133024),(420,1080947480969535511),(421,14430101639),(427,981870487184031777),(432,1080990361922764822),(434,1441288230401343520),(438,136355549880457),(442,1121523315976560841),(444,1035951069262037025),(447,2211005499581924213504224828604426),(448,9150666037725439057952),(450,14351922699557398528015),(456,14698537099),(458,124252666609715),(464,436892599731879950),(466,8855491059270000443406),(476,1843345),(477,11585037196439035723823),(478,183623744045126),(479,183623744045070),(481,1504245711217672206),(484,247613398103517339262421909510),(485,1360130521329647633),(486,2150183024433192946639856491315210),(488,1058472920723611762),(496,247603725516224686323537100806),(497,15101231249),(499,1121528264047263858),(500,707149264002883726),(504,8265127751551598854258),(505,4243016879570600337430),(506,9187577554025263587538),(508,131949113770035),(514,16175079584),(529,963886882650996851),(536,113652751966364216383176756),(541,8486511133002704478250),(542,74962034162581921828585504),(548,132506990682226),(549,132506923630768),(551,54105334093007506828837000),(554,12323478996806590185486),(555,1540279456911474758),(557,579422134970316159343226077299),(561,136349911810081),(564,136904768290968),(569,58830449360938),(574,15101190297),(586,15839207605),(587,1843357),(589,12765664863547799822410),(591,15100747921),(595,1121528264315601077),(599,277330306866150144393750085666),(605,136349642883104),(627,100949106403997718168330257),(628,12987052816778052313120),(631,1035907082286850064),(634,132506990379184),(635,12987052816778924843040),(642,194620672491619),(643,194621209395299),(644,136904701190297),(645,129208120270962),(646,15705358563),(647,15436898419),(648,15705333875),(664,120410818969754),(676,136905036890226),(678,109412029908202684592807978),(679,9187518992384083296413),(682,573055446647536724749984978595671617896482),(687,1085494518957547689),(689,1053968764360220726),(690,4026925088),(702,981902930159935603),(708,846849518089030855946956030024),(714,1099010266178748588),(722,136905037152370),(726,123155504037921),(730,1657386792527921200),(731,202317723697200),(732,202317723664432),(733,32438814507037),(736,1666451723256750181),(737,1085466478122246202),(750,134154512908402),(751,32989040082969),(753,15101288608),(755,109411771653779054783848495),(756,1675403390463148084),(757,109416530913750071848165423),(758,16712114290),(761,16443416690),(770,86322065752118),(771,465522895143708307142464802077541291606022),(775,1693419988130136120),(776,13872496536165609562167),(782,16643473465),(785,517946396431958042),(792,463901001343385614),(793,432),(796,127243907139973097386860582),(798,1441214007192444960),(801,8671005660219421343883),(803,14315123789751604543522),(807,15089887040847405711394),(808,132506252435609),(809,6510313504),(812,3547451),(814,1360149213027319846),(815,3186959),(819,14698496157),(820,26391433527334),(821,3186967),(823,549957784193497929607120731413282958934050),(826,1441214007192518703),(829,3318049),(830,14499591230488700059682),(831,14647165183078376472610),(832,14794739135668052885538),(834,3187043),(838,15503794215),(839,16644243513),(840,428),(843,986400482003206258),(844,6510305309),(847,3547439),(848,282280554095039643588122443794),(855,3547447),(856,1062978718233239690),(858,129207784521866),(860,30790016974870),(861,9150666053128802877545),(862,108202661326189092844003375),(874,1121524415823847643),(879,1080992568530608242),(881,1080944184179867760),(882,1116975727226069046),(887,15200626076826045120544),(888,720660613043462279),(889,3514703),(890,13893181585),(891,1058466323318284403),(894,413),(895,544983387359035417),(897,136905574195431),(899,3514711),(900,136904768422005),(902,1080990361922691111),(903,13429720619805338624043),(904,3514715),(906,1116972981198831736),(914,15503908999),(915,66528238829624),(917,1067469673812541582),(919,15100805213),(920,420),(921,13245271208861257801798),(923,8855364976076176875535),(924,9150593986729276547159),(927,3416427),(928,981843547941068858),(929,3481963),(931,124259244064882),(934,14315123789751940145186),(940,123155503333409),(942,424),(943,11142315338119445266446),(945,136355548889145),(948,120958427046002),(953,1062978719844090062),(963,123155772473377),(964,66527433523256),(966,689133216293068935),(967,134156593750204),(970,14905419600110645796898),(982,1085484071852146845),(993,129757070663794),(997,1040451375120064627),(1009,544988884380098577),(1015,1103513865739141293),(1017,127558852591715),(1020,80273610948662),(1025,9187527986388124172342),(1031,11807033228531675299872),(1033,1441184320109936669),(1038,481935743771099215),(1039,416),(1045,815239503753166984),(1047,1121524415823880413),(1049,16711909490),(1051,36573843430029008950460454),(1052,63779392733266),(1065,927827290380279867),(1076,481918149437284378),(1084,1441184319573041169),(1085,981868287690743863),(1087,136901278662770),(1096,50031738830877),(1097,1117015862554853409),(1098,69823804979423094368157810),(1099,1121528813870096557),(1102,1116981226327212048),(1109,7870322672225898957079418149060642),(1115,3800385095994014294027),(1124,11437373171306787553299),(1131,117110606110834),(1132,136904365719666),(1136,123155772538913),(1137,1053968764360220730),(1138,66526963752992),(1139,30789479956497),(1140,62126433886240),(1142,31435871654537908059422734),(1143,9150621011627119288416),(1144,91277847448039477437923375),(1146,335),(1152,32989308665882),(1153,508960090381549647),(1154,66524144861216),(1158,66526963761184),(1159,136903963148402),(1160,129207314391179),(1162,66526963793952),(1165,11142297321521979711530),(1166,269902968788123804504984715298),(1167,1441214006924009504),(1169,131951059468320),(1170,8338910223695174844530),(1171,8634004027399043727402),(1172,463901001410535438),(1173,16711590041),(1174,11142315338119512449038),(1177,1396182408629731366),(1179,31133049944360137064308750),(1182,16375980203),(1184,136904970133618),(1185,132506923581642),(1189,3514721),(1191,53330273763357),(1192,3481935),(1193,544997681010171936),(1196,62126165450784),(1200,86322065752122),(1204,15101190304),(1207,2914855805465093472273),(1208,15101305032),(1209,120410416455834),(1210,86321730297995),(1213,129206509478058),(1216,134155184021661),(1217,12618036865013211848726),(1218,13355929156955920621615),(1228,1117023007769755754),(1229,14832853192),(1230,1117015867252219958),(1232,136354475016249),(1235,183631797149710),(1238,8634067138824910782578),(1240,16175079645),(1241,1121525511442636914),(1244,123709890101302),(1245,16712007794),(1249,11807033179050565034016),(1250,126454307012669),(1251,981902930495455347),(1254,202317723697169),(1255,481917599077490714),(1257,3481969),(1258,128657961640050),(1263,1085490669390921744),(1264,3449203),(1266,16644513965),(1267,101716705247376),(1268,1035947767102824487),(1270,108207494967626950399967279),(1273,120906233092572646318964786),(1274,1117015867252736089),(1275,1049465171444646094),(1283,4243233054552609906714),(1284,7748434218219788238904),(1285,136349642858551),(1290,129757136420896),(1291,129207381893308),(1292,828750302635163671),(1293,13208332681418425950255),(1294,31435871654542306642878486),(1296,136905641001160),(1298,129207784661199),(1306,58827899101234),(1308,136354542657593),(1309,134156593750236),(1313,136904701452405),(1319,11585073225236054728730),(1327,15100805277),(1337,131951059410991),(1342,3449191),(1344,1085453832127946897),(1348,1058466322848104590),(1349,108202698242195238399959087),(1357,136905372786872),(1364,14698561693),(1371,6510280736),(1373,12765664862997775466522),(1374,15101173920),(1376,16711909557),(1379,9150666051479267508390),(1380,8117346603139205382289),(1381,129758144512172),(1385,13355924648408021327914),(1392,134155519877308),(1394,16712106153),(1399,15503794342),(1401,16376365229),(1415,129207784562893),(1430,136904701657257),(1431,15101296793),(1440,124806650757288),(1444,8560329705974331457736),(1447,136904768807138),(1448,136905372786914),(1449,98967590600871),(1450,127008761233542),(1454,12322888965331752706122),(1456,1099010266179010764),(1464,9187559541275551695048),(1466,1121526064285843656),(1469,129207381868717),(1472,9150233609146070204432),(1474,1121528264047296712),(1479,11437499272096421175318),(1502,129207784661197),(1514,14832697501),(1520,11437499272096421175334),(1522,128646484713515),(1526,1008905284121591904),(1528,1085494518957662409),(1530,1117019159478525991),(1546,136905641304271),(1548,202317723697199),(1562,136353266909241),(1567,1121530463137374361),(1569,503637843795665278203456558679590902759458),(1570,4125801216374089959042716313193170709441216546),(1571,103915124400186),(1572,129757070459037),(1573,1080962878159519856),(1575,111829881506892948957519927),(1579,1117021358501781547),(1581,1080992560945946667),(1583,1080947480969617441),(1589,132506923581612),(1591,7342811698354348181614135569932316),(1593,9150512881256066572303),(1597,9150666047630171045977),(1598,1117015867252219962),(1606,120410617389210),(1607,203417369329699),(1628,93700606493183583889801263),(1632,11437526324480443850790),(1637,1080947483117223969)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2398282 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x84a118c08d0c85 0xa6a109c6bd116e 0x288430b423587fa 0x2d0400442398aae) (w 0x1404627850a8013 0x94e05184fe848b 0x50e021822f0285 0x217a12fc50f1449)) (q (w 0x48449941418282 0x9cc319803f0d5e 0x10c433403f8282 0x872090c85f10c6) (w 0x162c2c6836f1576 0x293c0fd83050b06 0x664054811b0c46 0x36c07389330b82))) (q (q (w 0x1c44357865913c2 0x18cc39886b90ea6 0xb0c28786fd0d22 0x506139822f001e) (w 0xb0c01f822f0242 0x16344e6403f84be 0x7ec32f85830102 0xadc45580190096)) (q (w 0x247c0e289291236 0x9cc1db800104a2 0x1a7c37e87530d82 0x73a10ec6330d5e) (w 0x246c15b88c90096 0x412881c51252 0x1abc10e822f02fe 0x232c13986330d3e)))) (q (q (q (w 0x22e441088c311aa 0x143c1db803f10d6 0x218c0a18866807f 0x50e161886110be) (w 0x44a0e7c21f0001 0x71445d80b1025e 0x73c11780e70002 0x66416186b901b6)) (q (w 0x9cc31986af1266 0x44c0a081ce8227 0x44e01f856b0286 0xdc416e80e704a9) (w 0x199c456809301aa 0x118c5ae833306de 0x1bcc38381cf045e 0x232c37e86910e36))) (q (q (w 0x22e441088c3111e 0x143c167803f0226 0x8bc4a98000807f 0x187443588670242) (w 0x247c31c86c48127 0x71443585390c3a 0x1dec4e985b881ab 0x94406a822f0c22)) (q (w 0x219c43585390002 0x35601f885f10c6 0x1a7c0fe824b047d 0x71429c8633004a) (w 0x95c1788158804b 0x241416b877504b6 0xca089c2c30dfa 0x248c0ed800b18f6))))) (q (q (q (q (w 0x4090c2c312a6 0x5044a988b48283 0x10b42c441418002 0x19f43b686dd0bd2) (w 0xbcc17881438d02 0x15142a386751022 0x10e28a84770086 0x1bc42ee812f0055)) (q (w 0x1b8c06d82670076 0x3f41b087ab1972 0x1abc2f0804300ee 0x1e2439387070d82) (w 0xedc34886fd0c66 0x8bc23b817f02d6 0x8c4161817d023a 0x9445a402b801e))) (q (q (w 0xac40588af1162 0x15ac0008141045e 0x202012c0d5007e 0x1d2c00c870f139a) (w 0x22ac33f82b70cbe 0x1abc17982df0406 0xaec3a986ef0d3e 0xd0c4948669057e)) (q (w 0x9444ac86fd0c66 0x23544618821076e 0x14f414082b08057 0x79c357820303fa) (w 0x1404319866901c6 0x113c08d812f124a 0x4c01d86f101e2 0x22c08e83e90e2a)))) (q (q (q (w 0x224c231817d0462 0x944015816b001e 0x2354465800117ea 0x35401288b91186) (w 0x10cc1554025807e 0x10c1798c191206 0xae23b85450cea 0x222c1b088c90425)) (q (w 0x29f401588c70e1a 0x1c1c36087530d5e 0x18cc39887890e4e 0xb0c04986910dfa) (w 0x40a0822f08ee 0xae2b5803f004a 0x1ccc238847b0791 0x20dc07380e900fa))) (q (q (w 0xccc50e88ed1516 0x32c44188ef04a2 0x202c45788b1116a 0x50411782c30056) (w 0x1af2015c001004a 0x1abc53e88c90136 0x1fc03e86330e62 0x94410f822f126e)) (q (w 0x223c46a88cb17ea 0x94000802b10d6 0xfc2012c03f0ad6 0xae2cd87c30676) (w 0x9401dc1110639 0x22c435e88828137 0x446177828e81ab 0x112c12383d70aca)))))) (q (q (q (q (q (w 0x1cc453e85250a6e 0x91c50a41599196 0x1cc225802b0146 0x29f429286bd0a6e) (w 0x564447859b0e62 0xfc04d88cb17ea 0x94000813d0a02 0x26e06786bc8057)) (q (w 0x1c9c2f082151475 0x286415a40cf88ee 0x1abc22581ef03e2 0x2d0407186330a6e) (w 0x16b43c381c5010a 0xdc01f83df06f2 0x5ac000813d0a02 0x35201fc0250056))) (q (q (w 0xfc39880cf14fa 0x409e85010586 0xfe015822f004a 0x224c1ef809b111d) (w 0xac117803f1196 0x94000813d0a02 0xae4648058804b 0x1e6a01fc5071435)) (q (w 0x2c63e405987be 0x5a403a8630810b 0x26e174811b05ca 0x24cc15a80db01d2) (w 0x93431986af038a 0x26a06ac2c3028e 0xac406d80e9049a 0x18cc35782b5028e)))) (q (q (q (w 0x5661dc879a8137 0x76a0e7c3950561 0x7be24b82c312a6 0x7c609e850f0891) (w 0x940f782138b36 0xfb43cd42158002 0x5cc0b78164843b 0x72c23e821082cb)) (q (w 0x5be3988a7d04e6 0x25a410883b901f5 0xac40b7873114fa 0x3c0b5856b038a) (w 0x18cc3578215045e 0x3ee01280010586 0x3ec0b284970fd1 0x84c012821509e2))) (q (q (w 0x11f41b240fb804a 0x125c2314165843e 0x94000825102ca 0x3ec37e86c111aa) (w 0x15ac4cc81f082cb 0x940b280fb0b5e 0x185c13f89f6804b 0x17c43f40fb8c36)) (q (w 0x384051405f9366 0x3a413240e19066 0x246c15b88c90336 0x5be16f8165838a) (w 0xf320f8c57d1709 0x218c494891b0096 0x204462142118ff6 0x84413982f302ca))))) (q (q (q (q (w 0x23a40cb8959051a 0x1a7c37e86c104a2 0x1cc44f086330d5e 0x4c093820a82cb) (w 0x2f8446488ab0402 0x219c38688a90dc6 0x17040b2881900ee 0x2c3c0f880730462)) (q (w 0x18042b5850f144a 0x18cc357869f103e 0x4e012873113c2 0x6b4463870d0505) (w 0x4c2f680b30a02 0x94000873114fa 0x146428985ca824f 0x94414e80708427))) (q (q (w 0x3a4105407192b2 0x3ec03988c9042b 0xadc45588b70572 0x1c3444583f917c2) (w 0x206445f88c710ce 0x18cc357869f00e2 0x231a10fc73113c2 0x1cc0d681f983f2)) (q (w 0x87c059850101c2 0x43988a7d024e 0x29c08740e1804a 0x640cd821b041e) (w 0x2f8415882b50096 0x43e0e289291236 0x2f8417881bd1885 0x218c408827305e6)))) (q (q (q (w 0x49e1288675021e 0x7ec2c1858d1831 0x310a107c2511236 0x9cc10fc2e703fa) (w 0xaec10788631022 0x15ac0938303057e 0x1a7c37e87530d82 0x170431986590d5e)) (q (w 0x384007873113c2 0x1804000850f144a 0x7540eb420f804a 0x232415b8201060e) (w 0xfe4454817f17c2 0x22d440c88670e1a 0x143c51285c1041e 0x278431986af103e))) (q (q (w 0x8bc00780010e62 0x38a0eac3b701c2 0x17c08e40e3838a 0x17e45880b102fa) (w 0x14044dd853701c6 0x401281d50166 0x43c33a41d581c2 0x89c5ae410f84a2)) (q (w 0x80642f88591832 0x84c15b82150c8d 0x80413988c903fa 0x7ec08782bf0576) (w 0x24a448d804b0336 0x944287856b038a 0xafc15d821e8403 0x22ec13981270606))))))) (q (q (q (q (q (q (w 0x15ac10088631022 0x80611780250c02 0x1c34445802b17c1 0x206445f88670057) (w 0x1bf43a986c10402 0x18cc32c86af0d3e 0x1cc44f086910de6 0x754070822f0002)) (q (w 0x23240bf81cc8403 0x220c3ff83390096 0x286c494891b10b2 0x1abc34f81c50d7a) (w 0x8bc3988a7d0c66 0x1404128805f0097 0x14040fc80250166 0x8bc0ea82010166))) (q (q (w 0x43988a7d01c2 0x27340ac405f804a 0xef41b785810b1a 0x218c43388590666) (w 0x3860b58969045e 0x23a40cb82bb0421 0x218443382eb04a2 0x18cc34f86fd0d82)) (q (w 0xae407d807282b3 0x84c300895902ca 0x25c207dc73113c2 0x2cbc0c5811706d6) (w 0xae416080db0f9a 0x3ec3868be1056e 0x15ac009815904e6 0x431986af00be)))) (q (q (q (w 0x38402f4013804a 0x1a4437986fd0ea6 0x82a070c0130a1e 0x24a446482b70032) (w 0x7f46218647038a 0xaec02782e70336 0x9440938303057e 0x661398213045e)) (q (w 0x25a400c88190055 0x8bc07082730426 0x18042b5801302d6 0x1a7c37e86c100be) (w 0x278431986590d5e 0x4e01280010e62 0x4c1f383691375 0x14dc3844013804a))) (q (q (w 0xcac1fb8527055e 0xadc06d846b08ce 0x1cc453e86330d5e 0x62202fc0730057) (w 0x39c05440e18236 0x1964357822f01b6 0x3d20acc11b01f7 0x7401f40f5830e)) (q (w 0x80c45581cd0d0a 0xc1c48d89290336 0x5ac0e288c90136 0x18cc357869f045e) (w 0x1e6a00ec73114fa 0xfe3ed817307ba 0x26e01280950025 0x246c14682bf02dd))))) (q (q (q (q (w 0x1abc34f856500ce 0xf7c1bc416f8c66 0x250c1b783bc839b 0x4c287813c83ab) (w 0x38c08288b083f3 0x1524280853705de 0x4f42f681790b4a 0x9400080130b36)) (q (w 0x1af442c40e383f2 0x156c5ea410590c6 0x2c61bc80b1031e 0x12c442824f0039) (w 0xbbc08280b1008a 0x4f42d285490a02 0x1cc453e856b0b36 0x38c11780250026))) (q (q (w 0x7604d800103f2 0x7e4022c9b10345 0x4e00e8013004a 0x2cba00ec1351511) (w 0x219a012c49f0082 0x106000886b12a6 0xafc15d82f30aa9 0x12e4ac88e90e62)) (q (w 0x26e41088c311aa 0x4c28d856b0282 0x2c602082730002 0x26c05881ef0001) (w 0x146c2b5804104e6 0x9204dc0010026 0x89460c4025892e 0x1d4c149854705f2)))) (q (q (q (w 0x1bf40a387270f12 0x31f442f825102ee 0x43fd886110ce 0x2c6161809b001e) (w 0x188c182823d03ad 0x664054811b1202 0x36c0738be10426 0x1ae4357865913c2)) (q (w 0x9cc11786330e62 0x26c00080b10153 0x940e540b18586 0x2c404d8025801e) (w 0x26c00082c30152 0x2f420085ce8163 0xadc34281c30a0a 0x7f407d81ab0c8e))) (q (q (w 0x2404173804f0236 0xaec357865913c2 0x18cc3988303057e 0x208446182730152) (w 0x26c11780b110d6 0x4009851b0ad6 0x2c601d886a8137 0x310a071c8e500e5)) (q (w 0x253c15f82bb0492 0x15ac06087f11026 0x84c37e86c10a36 0x2084139873113c2) (w 0x4c058803b1172 0x87201dc09b0002 0x26c000861d11ce 0xee44e140b18076)))))) (q (q (q (q (q (w 0xc7406087f105ea 0xec05886fd0d82 0xee04d80010026 0x21ac30e80cf10bd) (w 0x70c15b40b1845e 0xb1433740c181d2 0x19cc094813b08c6 0x7f40608003017a)) (q (w 0x2404173804f0336 0x10042f0878f05de 0x84c2e782450b96 0x1cc4357865913c2) (w 0x8bc28d856b0c66 0x409e850104e6 0x4c04d803b0162 0xc012803a8007))) (q (q (w 0x19440c88228804b 0x2a450582c303ce 0x431986af0182 0xc01d822f0136) (w 0x2252001c02504e6 0x142c016817500f2 0x256447288b4804b 0x4f4016c2c300e6)) (q (w 0xc00080250a16 0x256446a403b8026 0x4c001850b027a 0x24742db40798002) (w 0xd0c3a986ef05e6 0x94446188210dfa 0x1e415f82bb11aa 0x15ac01d886b1172)))) (q (q (q (w 0xc000850b027a 0xf4405f403b8026 0x4c012803b012e 0x1abc0e740258006) (w 0x78a01dc6330e4e 0xec3c481bb0a6e 0x7ac018403b8a16 0x1e6285836d03c6)) (q (w 0x20ac4f281e916a5 0x42c356409b822e 0x3c415a81ed16aa 0x6ec04d80db01da) (w 0x4f403c802502d6 0x26e00980030a16 0x2b2c07681c103e9 0x7dc0da81b3022e))) (q (q (w 0x940b5809b158e 0xc285813d00f2 0x27d401d409b8026 0x9400782c30136) (w 0x108201dc0030026 0x34c0f6822d1222 0x45c08c80ed01e2 0x5f408e809b0572)) (q (w 0x5ac01d88b908c6 0x4f403c8025001e 0xee00980030a16 0x4c01d85e3012d) (w 0xe012816b0006 0x186c2fc852b138d 0x1b5423440258c2e 0x10d41fa403b9582))))) (q (q (q (q (w 0x1f2c19485f915e6 0xca42fc8ae480f3 0x26e11c861a812f 0xe2431581a90d61) (w 0x1f32058c5a1099e 0x30c49582ef0bbe 0x155c08483291896 0x1bf43a980310a6e)) (q (w 0x266c5ba80df0b1a 0xc59680310aae 0x24ac01d40bd8026 0x4c05880bd1682) (w 0xae404d403b8006 0xc4338959017f 0x178457240cf8026 0x278406782730b96))) (q (q (w 0x34e00180010e62 0x9cc5ba8a430b95 0x278401d80cf0b46 0x2f4280873101a6) (w 0xc00980010162 0x76c00587aa8077 0x42415c88e7017b 0x2d3c2fc85370c2e)) (q (w 0x1d4c2c685a10652 0x58c3b980010dfa 0x9442da40fb8f96 0x24ac1a482348217) (w 0x14dc0858c4b1152 0x45e37e87530062 0x163408b8273019d 0xc56585a1165a)))) (q (q (q (w 0x24f208cc0730026 0x160c1d485571442 0x168c06f822b0062 0x464094c1b70366) (w 0xc009800101f6 0x125410640fb8076 0x25e3e580968233 0x219c4ac82b90049)) (q (w 0xfd2012c0030026 0x173c2e583f70bc2 0x1cc44f0802504e6 0x140400180130002) (w 0x24ac43d8958804b 0x34c1228b411152 0x940398501019e 0xec07d80130002))) (q (q (w 0x34e001873113c2 0xff415c87091071 0x4d6433885d12b2 0x22a42f081a112b1) (w 0x4d413982450b96 0x168408c8b410ab2 0x140439889e101a6 0x4c000802500e6)) (q (w 0x34e01d80fb0006 0x201c4ac81971889 0x15ac13982451152 0xb7455b41358a36) (w 0x65c1cf82bb0c9e 0x1fec43380cf12b2 0x1b044f085c1026a 0x180400986fd0e62)))))))) (q (q (q (q (q (q (q (w 0x34c10b80730006 0x401d80fb004a 0x22d4139804a804b 0x9442f880b115e) (w 0x4300851b0ad6 0x2a6a012c0030026 0xdc225818f13ce 0x4c00180250aa2)) (q (w 0x317c4958c4a804b 0x1d4c06f858d0212 0x155c37e899b16ea 0x2ef459680310a6e) (w 0x42c1fc81168077 0x163459680310a6e 0x1bf43a9822f1596 0x409480030026))) (q (q (w 0x9400980030076 0x238402889808077 0x472025c5fb1256 0x4c001817d0a12) (w 0x2aa402b4051804a 0x172c41c827307ee 0x2dd42ab86130bc2 0x12c0288b410b46)) (q (w 0x2784280800f0dee 0x4c012803b0e62 0x9141ab40518006 0x33e117801300ae) (w 0x27842e580831071 0x168c01c40838e62 0x20c2f08c3f1682 0x33c025817d023a)))) (q (q (q (w 0x140439889e100a2 0x8bc00980030076 0x2fc0544039804a 0x406f83a90077) (w 0x12c596822b17da 0x217c01280130006 0xec000404b8072 0x3c00980030dee)) (q (w 0xee01c885f004a 0xec450814d0489 0x4c01c885f0096 0x20a01cc025045e) (w 0x279c280809b0162 0x184c2f08c15031a 0x154401b844b031e 0x94007822f0072))) (q (q (w 0x22012c0130006 0x2b045a9822b071e 0x131c0a280df165a 0x8ac18985348013) (w 0x184a006c00d16a6 0x342fd8ac1105e 0x1684565400d965a 0xc2004c009001a)) (q (w 0x240d980df105e 0x17e457783288013 0x156430d8ae503d2 0x40c1488a16801b) (w 0x2b040048b41001a 0xc0098025098e 0x155c1528468801b 0x2dec2fc83890652))))) (q (q (q (q (w 0x131c00681b315e6 0x360098003004a 0x2b044b8892b02a9 0x178404140399682) (w 0x25c57280730077 0x3401280090a02 0xbfa025c0130006 0x6d426c8a17092e)) (q (w 0x9400480390096 0x11a201cc0130006 0x6cc57987ef165e 0xc0128039006e) (w 0x155c01d8612806f 0x1e4039803712e2 0xc01280090a02 0x2601c800d0026))) (q (q (w 0x2426c83a716f5 0x6ba004c0250072 0x363fd886704a2 0x23a40cb82bb046d) (w 0x3d401f402592b2 0x4c4a08002806f 0x9cc21e80038012 0x4e0b589688013)) (q (w 0x244340827513e5 0x27432e821b007a 0x14e429e863d0576 0x219443382eb038a) (w 0x218443188e313da 0x1a7c37e86c10ff6 0x1cc44f08a7d0c66 0x17a01cc0010006)))) (q (q (q (w 0x49c0b281c50572 0x1bf436088cd118a 0x278413982130d5e 0x1a7c39880010072) (w 0x234430080030c66 0xc00088cd12a6 0x23c41808be08077 0xf6139810d038a)) (q (w 0x163416a8c4913d1 0x19742db81ab0386 0x231c4e28251032e 0xbbc17882f3007a) (w 0x814503810d026e 0xe413982130076 0x1a7c37e87530d82 0x1cc44f086330d5e))) (q (q (w 0xa2c41c40398002 0x197422980910b9e 0x286c29e80e901ce 0x2194433819f038a) (w 0x218443188e313da 0x278453e86330d3e 0xee00080030e62 0x231400c82c3021d)) (q (w 0x1a7c37e86c1119a 0x278431986590d5e 0xec00080030e62 0x56200cc039045e) (w 0x81450383f3026e 0xec13982130032 0x18cc34f8039045e 0x66000873113c2)))))) (q (q (q (q (q (w 0x14c073857303a5 0x1c4431180111576 0xff46478c4f0d22 0x4639889e1045e) (w 0x4da011c5e10045 0x146c00640398336 0x217c0c58abc801b 0x187415c809b001a)) (q (w 0x1bf43608867123e 0x219c4a981e50f76 0x437e86c10032 0xee072890c801b) (w 0xfe4cd897316e1 0x8e263802315c1 0x12e4668251101d 0x247c4a980f71341))) (q (q (w 0x1d4c360851b04a2 0x18cc34f80390dfa 0x29ca028c34305e6 0x2354482802d0016) (w 0xd0c17a80510fda 0x1b0401288cc80a3 0x278413982130dfa 0x18cc34f80390e62)) (q (w 0x2b40d88626804b 0x70c024858d0416 0x197449686470b6e 0x1d4c3608251032e) (w 0x1cc44f082130dfa 0x814319869f0072 0xbcc17882ef140e 0x194a029c273021a)))) (q (q (q (w 0xdd401f88a903b2 0x323201fc11b0a22 0x1e6061805f8846 0x22a41bb81d90935) (w 0x1eac005807300f2 0x1dc01f888b0796 0xbd402988b50fda 0x281c086811b05de)) (q (w 0x1443008025040a 0x1c44319869f0a36 0x241201fc2730d22 0x1fb446a819314e6) (w 0xd0c02582f500a6 0x41a028c6fd0d82 0x3d40c988a90e6e 0xbbc17a87ed0046))) (q (q (w 0x94102810d00a6 0x146c01f80510c02 0x434886f30032 0x3600682730006) (w 0x54421c80cd0845 0x3062011c4d3191a 0x151c2f282f90b22 0x31f430886750c1e)) (q (w 0x1d4c360886b0c3a 0x219443086fd0eea 0x2162012c85f0006 0x217455d803506ee) (w 0x46c4b0812f010e 0xdd442c403590ca 0x12c45ea83fd103a 0x57c0118ac910ba))))) (q (q (q (q (w 0xd44958509188e 0x5dc0bf879b004a 0x144442f875900ae 0x3c0b586910e22) (w 0x960018865045e 0x21641fe872f1039 0x942f1801310ba 0x5ac00c886510ce)) (q (w 0x1a7c01c800d045e 0x4e00080030c66 0xbcc07381bd07c1 0x1241f9865d05e2) (w 0x814503810d004b 0x84c34f802100aa 0x9cc060873113c2 0x8bc00186330d5e))) (q (q (w 0x77c008403f84a2 0x8bc39889e1114e 0x434012892c8023 0x178c0088205140e) (w 0x5ac34f8251007e 0x30439889e10426 0xc31986af04e6 0x5641f94011845e)) (q (w 0x444668c5b140e 0xe400982730426 0x18cc34f80190a36 0xc000873113c2) (w 0xa5c253400d801a 0x3400188d903e6 0x44197850c8023 0x340d680408027)))) (q (q (q (w 0x24a00cc00110ce 0x96001850d0022 0xbbc17c82170b29 0x1c9c2a385e10526) (w 0x187463e8611028e 0x3c43087fb10d6 0x5dc433800104a2 0xc42f86fd0eea)) (q (w 0x26ea01fc019045e 0x311c4878bd50aae 0x9401f85ed187e 0x64006875900ae) (w 0x1ec2b883be804b 0x1e6c01fc3cb139a 0x1bcc01b885907c6 0x18cc34887530d3e))) (q (q (w 0x219400686df0dfa 0x400c88670006 0x44c4684019804a 0x9645e88150d76) (w 0x254c012825100d5 0x18cc34f8019001a 0x2352012c0010006 0x401288b50242)) (q (w 0x240c2c682d2804b 0x178402182ef1832 0x11dc16187270cea 0x94421d806b0c22) (w 0x1dd43a986c1001a 0x1c1c319869f0dfa 0x4102822f0d22 0xc01280210032))))))) (q (q (q (q (q (q (w 0x35418288f0806f 0xdc45f88c711aa 0x5ac11780210002 0x64319869f004a) (w 0x18445c40258006 0x1a7c01c825112a6 0x6400086fd0c66 0xb201bc0250a36)) (q (w 0x1d8c00088e7017a 0x1caa016c03711aa 0x2d8431283270756 0xde04586f517aa) (w 0x1a1433f81b90391 0x59a020c6770cf2 0x8142f3857906e6 0x12607383848087))) (q (q (w 0x16c40138207125a 0x151421980430b1e 0x18cc34f87890e4e 0x50a013c81f0e7e) (w 0x184404f87270a8a 0x1c1c37e877508ee 0xdfa021c2c30d22 0x163c02680bb0c0e)) (q (w 0x26142bd8545067a 0x1b843b881b90862 0x22bc32781ab0e52 0x1a4438387750086) (w 0x944496881f0e7e 0x81432e81c3037a 0xbcc17886330d3e 0x1bf436082c30cea)))) (q (q (q (w 0x47c01389028087 0x9e37e875308ee 0x10414086ff0301 0xfc03e8027115e) (w 0xbd417882f30086 0x19d449681bd0386 0xe416182510cba 0x1d4c360822f0a36)) (q (w 0x1bcc319869f0dfa 0x81440f873f0d22 0x2b4c45640278042 0xdbc02686670102) (w 0x1ca432f81b90af6 0xbc4179864f0c8e 0xeea020c8211186 0x70c02086750552))) (q (q (w 0x19740bf892d037a 0x9c23188b904a2 0x196439f8001040a 0x18cc40f86c10d3e) (w 0x9428d80190dfa 0xc0168021001a 0xfdc1968456804f 0x99c1348a09095e)) (q (w 0x8bc18282490776 0x10e31986590f12 0xa0432380490d71 0x6f417882f30093) (w 0x19a40a3807f00fa 0xdc4458043074a 0x316c39387070bc2 0x5fc3d580010d22))))) (q (q (q (q (w 0x3f446a876318f6 0x9c40c88bf116a 0xb4007822f0042 0x9428d80190006) (w 0xaec1114025801a 0x152417782d70aca 0x26142bd858d0746 0xe40d688cd18b6)) (q (w 0x18cc40f869f0e7e 0x44280800d0032 0x9e0018001004a 0x88c18582a90cd1) (w 0xbbc1dd819d04d2 0x26142c683a30a92 0x11cc36086590e7e 0x81437e8633103e))) (q (q (w 0x140400080270042 0x3400180250022 0xf2c5c040118032 0x11f424f838114e6) (w 0x29ca012c6330d3e 0x814012836507c6 0x1b7c37e86c10096 0x40088019001a)) (q (w 0x3400940258006 0x9600180250022 0x9e3d481730fd5 0x9a016c6df07c5) (w 0xfc4294027892e 0x19d417a8a5f0f26 0x9444968c730586 0x64016802713aa)))) (q (q (q (w 0x1a44379800d02d6 0x1a7c37e87530d82 0xc01280110c66 0x4400680130002) (w 0x11f439b40138006 0xf8c5398ccb074a 0x3400186df0026 0x401280110032)) (q (w 0x465f880c6801b 0x2adc335847701d5 0x7c00482f30c8e 0x1ae431986af1266) (w 0x714660401384e6 0x1fec430886305f2 0x7e23b80328033 0x32c277800b00e6))) (q (q (w 0xb5c473801917c2 0x92431986af0586 0x4ec0008905049a 0x1e6c0428ab68033) (w 0x14c402f402590be 0x58c03980dd0256 0x8241cd8666804f 0x9c008807301ba)) (q (w 0x29416a820b008e 0x1d340d586230236 0x36c0cc81c30476 0x9cc5c78be10426) (w 0x239c00c802505e2 0x18cc35786911296 0x934124873113c2 0xb5c1778001120a)))))) (q (q (q (q (q (w 0xc28882c3001a 0x218409f87da8023 0x29400940198ff6 0x2e3c50387e70fa6) (w 0x121400c82f505e2 0x40455b802f0912 0xb0c16b80030022 0x1bf436086911296)) (q (w 0x93412486330d5e 0xca008c001120a 0x4e42f879b010a 0xcc23b816100e5) (w 0x9600182c3001a 0x416188e713be 0x18aa013c011001a 0x1ea43ce87a10bd6))) (q (q (w 0xc00580c90146 0x23241c2402d8002 0x32c441874d0ebe 0x7c40588af1166) (w 0x1434013802d00e6 0x1abc34f89050006 0xbbc40f873f0c66 0x239c008801305e2)) (q (w 0x9e16182d70002 0x1ea41b187f31309 0x1eb42c6855307d6 0x235c009802709ea) (w 0x1cfc00088e70006 0xbbc4828247103e 0x44161800d05ae 0x9e1c2875e8027)))) (q (q (q (w 0x29c0ce82890e9a 0x24cc28a80190272 0x18e40a983f7056a 0x940ab8747038a) (w 0x1cc4001850d138a 0x1a444a5871105ae 0x92431986af0d3e 0x12140008905049a)) (q (w 0x40400f80730066 0xb0c37e86c10026 0x31ba012c011001a 0x6417a87eb03c2) (w 0x9407284f50b1a 0xcc00f848500e6 0xbbc00880130202 0x1cfc1238249049a))) (q (q (w 0x241416b894b0d82 0xc34886fd103e 0x461618001001a 0x1fc3a682f1066d) (w 0x23244478385116e 0x230c005807307be 0x9244658bf51042 0x4e12787af049a)) (q (w 0x9c41c283df1869 0xbd4409810d1156 0x1d7c3d780130fe2 0x21ac0358bf5049e) (w 0x315c41088d11186 0x1a7c37e86c10002 0x4431986590d5e 0x30d2009c00d0006))))) (q (q (q (q (w 0x1ebc47383cb02c6 0x66319869f0016 0x36c0b4808b0051 0x2e3c3d7889d0376) (w 0x18cc35788e717c2 0x6ac16a88ac803f 0x282c15f81830046 0x6403980c1003e)) (q (w 0xbbc17982f10236 0x14440048273140e 0x208446888c310d6 0x18cc357800118ae) (w 0x4ec00980030022 0xbbc1f580c48033 0x7e47382d70f5e 0xbbc46b83d70f59))) (q (q (w 0x1bf436083df1386 0x9c415480268047 0x1a7c2b2810d0e9a 0x102012c2bb0c66) (w 0xc0449686690036 0x8c44783cb004a 0x21ac00c801f057e 0x315c41088d11186)) (q (w 0x1cfc319869f0002 0x340018011103e 0x1a5a009c0130a36 0x22b41f5811b07ca) (w 0x224400489c310d2 0x1b0400987f105ea 0x21ac4688c570dfa 0x400680030022)))) (q (q (q (w 0x5fc02c81048023 0x34054885f11c6 0x19a2009c003045e 0x3a413d80910492) (w 0x24cc15a828b014e 0x18440e287270a82 0x218442f886318fa 0x1bf43ba82c30ff6)) (q (w 0x35200cc6330d5e 0x93c1ef83790f4a 0xb0c117816b028e 0xc1447881cc8047) (w 0x64319869f0046 0xb0c3988a7d0026 0x84007822f001a 0x8e00080030022))) (q (q (w 0x27c06a8043110d 0x1bf43ba822f02d6 0x4340ce82c3028e 0x22bc06a88b0804b) (w 0x8bc0b5802508ee 0x6f402440258042 0x221c013c01b00fa 0x24b433488111176)) (q (w 0xc1417982f111e2 0x1a7c161822f004a 0x8c01082050c66 0x1c1c53e80130032) (w 0x342d786910e62 0x44010822f001e 0x6616180010006 0x2d541a8855f0061))))))))) (q (q (q (q (q (q (q (w 0xd406d86f10312 0x34001851100da 0x961ef800c8047 0x26b4014c7410ae9) (w 0x2d24194858d0a02 0xfac2df83e517aa 0x9442c800d0006 0x16342808028805b)) (q (w 0xbec19a803109a6 0xb42e182610ed2 0x14dc011802510b2 0x31f40bf86110f36) (w 0x5ac42f875900ae 0x1cc4010822f001e 0x1bf43ba86910e22 0xc006881f0e7e))) (q (q (w 0x4c2007c0110032 0x1634086898504ce 0x8e314862505de 0x115a012c0d702b6) (w 0x282425783f706b6 0x1bf43ba84770c22 0x11fc0c040298586 0x220c0d580430cf6)) (q (w 0x99c1348029115e 0x93c124824d033a 0x841178147021a 0x1a343d640298586) (w 0xbbc18288d70cd2 0x16bc09d80250052 0x81428d881f0e7e 0x1a5c39c40258042)))) (q (q (q (w 0x48c1f583e50086 0x21a4014819d0236 0x8bc2d78147021a 0xa628d82c30042) (w 0x19a43f387d3004d 0xbcc17a82f1125a 0xf7c0778029060a 0x81405480250f0e)) (q (w 0x8bc1618019001e 0x1a7c34887070042 0xc008800d0c66 0xc0c086400f8002) (w 0x8a00cc0a904e6 0xf945ea83290be6 0x224c231801907d6 0x207c39f800f10d6))) (q (q (w 0x3400180110042 0xfb43c9400f8002 0x1b0410e8813092e 0x3c00086fd11ce) (w 0x1fc2008c2c3001a 0x3c00482f5092e 0x282a004c01110d6 0x282a00cc01f0322)) (q (w 0xbd440989c3093e 0x1b0400480190fe2 0x4008886b0dfa 0x3c037800d001e) (w 0x9ac17c4009801a 0x19c1588221049a 0x3e31986af05ae 0x460ff82491235))))) (q (q (q (q (w 0x19c00782f704b9 0x16bc471823305ae 0x21843fd8601001a 0x1cc44f08a7d038a) (w 0x24319869f0022 0x2cc001886510c6 0x3e00480030a1a 0x15445a885111375)) (q (w 0xc000800f0033 0xe6a007c009001a 0x69433383df0646 0x188c16a88a512ea) (w 0x1fa4178823b0f2a 0x7140e180db0f4e 0x204c16b80670332 0x1b045f08b8f11ce))) (q (q (w 0x84c31986af0dfa 0x439889e104e6 0xc004800f001a 0x82c180804e803f) (w 0x1cc07488c902de 0xadc40a88ab0056 0x1abc34f81c5007a 0x9cc10986330cb2)) (q (w 0x9615c873113c2 0x3cc07680791149 0x1d400d816905aa 0x6ac49686690306) (w 0xbbc1798301138a 0x8144e7810d0236 0x9446288110f92 0x7c15d82c1057e)))) (q (q (q (w 0x1a7c00182730426 0x3c39889e10c66 0x143405980010012 0xc00c80090006) (w 0x2aa007c009001a 0x6600680090006 0x218c00980110465 0x1fec430800111c6)) (q (w 0x84300800d0b5e 0x29f4319869f0006 0x3c004873113c2 0x29f400980008023) (w 0x28d2009c00f0e62 0x4413980130606 0x101400780030042 0x2cc007816b001a))) (q (q (w 0xe00480030a1a 0xc2a889bb0032 0xc7a001c00d0012 0x1d4c0a74009830e) (w 0x213437e834312b2 0xc068885110aa 0x740d3400d8002 0x239a007ca250722)) (q (w 0x6140c187990d1e 0x46001860502d2 0x44009c6e51219 0x442a86990fb2) (w 0x3e001800f108e 0x3c00cc3db1091 0x1ee2007c003001a 0x2d443489c301c2)))))) (q (q (q (q (q (w 0x20fc00887d905ea 0x1bf4360800310aa 0x4c42a40118002 0x3c42780110032) (w 0x5c2007c003001a 0x28412082430406 0x1fe412782f105e6 0x22c04687991386)) (q (w 0x1b0434f800f00ea 0x212c41f86fd0c66 0x3e0008003109a 0x1b041ef81111385) (w 0x1ca008c3d70dfa 0x4e42a88e50696 0x19a400983db0195 0x2f941ef8799049e))) (q (q (w 0x4001800f0022 0x3600180d1001a 0x256434f82f100b9 0x3e128863311d2) (w 0xc42a803b0019 0x2142006c0031092 0x1f6417a88e907b6 0x4001883f092e)) (q (w 0x3600180d1001a 0x4600681ad0001 0x20fa009c2f511d1 0x49400a40198006) (w 0x1ad41b78abb05c6 0xbcc0f880730462 0x1594587871105e2 0x213442382510d22)))) (q (q (q (w 0x34001884b10a2 0x143c0008a250032 0xdbc3338846802b 0x19a423987d9037e) (w 0x2f9442782510b76 0x400188510ac6 0x214200ac019002a 0x4600a80030022)) (q (w 0xbbc3ec897b0a9d 0x23a44a781fb0572 0x3428d800f12b2 0x94442587f7107e) (w 0x2124000800310a2 0x3a00ac0110006 0x1fdc425885117ca 0x4428d8003107e))) (q (q (w 0x32007c001002a 0x3e007800d812a 0x214424b80130fb1 0x460008003107e) (w 0xc068800d001e 0x3e2178166801b 0x4142807110a9 0xc424800310a2)) (q (w 0xbd44b740118022 0x210c3cc87d917ca 0x34001883f092e 0x5600180d08027) (w 0x4600180d10021 0x204c4a782cb0445 0xdbc42386670fb2 0x26142bd854d0746))))) (q (q (q (q (w 0xb3c2b1884f17ca 0x1bf43ae86c10e86 0x2124421884d10aa 0x44001883f0fee) (w 0x66000800d0a1e 0x212200dc0f30229 0x76001885501c6 0x1f64347833f0f71)) (q (w 0x82400e800b0036 0xc41f86fd0d82 0x3a00cc0190022 0x21e4486891509d2) (w 0x93c360871b0742 0x21543cc86fd00f6 0x20fc42588491086 0x123400c800d0006))) (q (q (w 0x2dc22a400f8002 0x1e644e1807b05de 0x25443ec801d0016 0x1bf43ae86990d82) (w 0xc4248843108e 0x3c0008011001a 0x1bf409987d8801f 0xc41f84970d1e)) (q (w 0x644dc8b2e8033 0x6600885af0006 0x3e00180d1001e 0x1e64235807b134d) (w 0x210c039800b01e6 0x52a00dc003001a 0x16bc00d833303aa 0x44004883f002a)))) (q (q (q (w 0x1d0c4a8884d0a1e 0x34421800f0eba 0x159200ec0010006 0x5242bd83a30446) (w 0x158c4278be5130a 0x1ee416682c9027a 0x1d743608743003a 0x18042d7850f0dfa)) (q (w 0x212c3fb883f002a 0x40018011001e 0x225c577828e803b 0x2d3c03181d10a22) (w 0x1c0c15085510a12 0x154403280111536 0x76008800f003a 0x3c40088a810f19))) (q (q (w 0x6e47a801a803f 0x2a6c07f859b0c55 0xbbc17984b109ce 0x1a7c4a882b9051a) (w 0x1d7447385650ca6 0x1e64127801b0c66 0x212441f8015003e 0x210c008800f0012)) (q (w 0x740008003001a 0x1ec127808e802b 0x3e423587990656 0x210c039800b0e4a) (w 0x116a00dc003001a 0x143c02d8c6b025e 0x5ec3cc81950112 0x1ee400d844308f2))))))) (q (q (q (q (q (w 0x740028007002a 0x2400680031092 0x16000800f0022 0x158c427812d0b91) (w 0x186c2f0855b027a 0x4434c88470c2e 0x27843ae87430a1e 0xbd416b82b90e62)) (q (w 0x3c41f80050fb2 0x1e001800101a2 0x1e6400383ed1091 0x1f6417a8565049e) (w 0x44001883f01a2 0xb5a003c001000a 0x1f6417a8a9b0572 0x3c0088003107e))) (q (q (w 0xc0688007000a 0x1f8c00b890c800b 0x9641e582f10486 0x1e644e1807b049e) (w 0x198c36088551096 0x1e319869f0dfa 0xffc24783850785 0xccc27b845702ba)) (q (w 0x1c0058073133a 0x1c6c4a8870709d2 0x211c37e875d0d22 0x210c42587f7107e) (w 0xc4248855001a 0x2e44ce8ab6800f 0x400280070013 0x2122003c0031092)))) (q (q (q (w 0x2600280030012 0x2e0018699108d 0x212400387d90012 0x194425d40078006) (w 0x125c3ec82f50022 0xc41f884d000e 0x2bc4c18072801f 0x28e43508253014e)) (q (w 0x1c1c10c81dd0596 0x1a442b282d71202 0x3c42388910246 0x1c24b87d905ea) (w 0x212c4218855109a 0x140068003107e 0x71c0b681b8800f 0xddc4a5847309d2))) (q (q (w 0x44278be50d22 0x1c28d800500d2 0x34421884b0022 0x24423884910aa) (w 0xc06880190006 0x4400280d9000f 0x17b426980228013 0x24427875d0e86)) (q (w 0x20fc00280070002 0x200c0bc400f8006 0x16bc2cd81191366 0x14008800301a2) (w 0xa5c0f94015800e 0x163428088d90a92 0x14003892708e6 0x34421884f06ee))))) (q (q (w 0x400a8be50006 0x36001800f108e 0xbd43198099129d 0x14004800117ca) (w 0x2124068884b107e 0x26001800d0fb2 0x1f64004800b1091 0x112004c003001a)) (q (w 0x440038009000a 0x41f68012800b 0xc0688009000a 0x22) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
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
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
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
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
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
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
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
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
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
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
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
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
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
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2975 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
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
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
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
  intro h32 h55 h59 h61 h79 h95 h97 h104 h108 h114 h126
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u96 := (R u32 Z1606 32)
  have u34 := Z1712
  have u98 := Z1713
  have u40 := (R u104 Z2011 104)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u93 := (R u127 (R u95 (R u79 Z1595 79) 95) 127)
  have u91 := (R u127 (R u95 (R u79 Z1598 79) 95) 127)
  have u87 := (R u127 (R u95 (R u79 Z1599 79) 95) 127)
  have good : Claims4 f s2398282 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3994,(R u1 Z8 1),(R u1 Z8 1)⟩,Z1032,Z2080,Z3071⟩,⟨⟨(R Z322 u15 15),Z4104,(R Z322 u15 15),(R Z322 u15 15)⟩,(R Z1286 u93 93),Z2235,Z3491⟩,⟨Z575,(R u32 Z1617 32),Z2488,Z3718⟩,⟨(R Z799 u15 15),Z1875,(R (R Z2747 u119 119) u125 125),Z3875⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4013,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u18 Z1087 18),(R Z2112 u97 97),(R u126 Z3222 126)⟩,⟨⟨Z406,Z4124,Z406,Z406⟩,(R u82 Z1329 82),(R Z2302 u61 61),Z3553⟩,⟨Z627,(R u34 (R Z1729 u2 2) 34),Z2604,Z3763⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 Z1910 34),(R u126 Z2787 126),Z3908⟩⟩,⟨⟨⟨Z187,(R Z4036 u91 91),Z187,Z187⟩,(R (R Z1153 u31 31) u55 55),(R Z2166 u108 108),Z3317⟩,⟨⟨(R u65 Z450 65),Z4147,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u32 Z1400 32),(R Z2354 u62 62),Z3614⟩,⟨Z700,Z1777,Z2656,Z3805⟩,⟨Z926,(R (R Z1983 u40 40) u55 55),Z2912,Z3929⟩⟩,⟨⟨⟨Z244,(R Z4057 u93 93),Z244,Z244⟩,Z1227,Z2211,Z3384⟩,⟨Z520,Z1453,(R u126 Z2375 126),Z3651⟩,⟨(R u79 Z761 79),(R Z1824 u40 40),Z2693,Z3835⟩,⟨(R u18 Z985 18),(R u104 Z2051 104),Z2965,Z3950⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3998,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1043,Z2089,Z3091⟩,⟨⟨Z333,Z4109,Z333,Z333⟩,(R u18 Z1293 18),Z2242,Z3498⟩,⟨Z588,(R u32 (R Z1627 u31 31) 32),Z2513,Z3724⟩,⟨(R u79 Z808 79),Z1886,(R Z2751 u125 125),Z3883⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4020 u87 87),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z1107 82),Z2117,(R (R u126 (R Z3226 u125 125) 126) u128 128)⟩,⟨⟨(R u1 Z421 1),Z4129,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1343,(R (R Z2325 u111 111) u125 125),Z3575⟩,⟨(R Z640 u15 15),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z2620 u55 55) u59 59),Z3774⟩,⟨(R u18 Z891 18),(R u98 Z1936 98),(R u126 Z2794 126),Z3913⟩⟩,⟨⟨⟨(R u1 Z205 1),(R Z4041 u91 91),(R u1 Z205 1),(R u1 Z205 1)⟩,(R u32 Z1184 32),Z2174,Z3324⟩,⟨⟨Z471,Z4155,Z471,Z471⟩,(R u32 Z1406 32),Z2359,Z3618⟩,⟨Z707,Z1789,Z2666,Z3810⟩,⟨Z937,(R u104 Z1991 104),(R (R Z2933 u59 59) u61 61),Z3934⟩⟩,⟨⟨⟨Z275,(R Z4062 u93 93),Z275,Z275⟩,Z1236,(R (R Z2220 u108 108) u123 123),Z3399⟩,⟨Z532,(R (R Z1470 u31 31) u61 61),(R u63 Z2390 63),Z3670⟩,⟨(R (R u79 Z772 79) u111 111),(R u104 (R u98 Z1837 98) 104),(R Z2699 u114 114),Z3841⟩,⟨(R u82 Z998 82),(R u104 Z2055 104),(R Z2990 u62 62),Z3955⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4005,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R (R Z1070 u87 87) u93 93),Z2096,(R Z3096 u59 59)⟩,⟨⟨(R Z349 u87 87),Z4114,(R Z349 u87 87),(R Z349 u87 87)⟩,(R u18 Z1303 18),Z2283,Z3519⟩,⟨Z612,(R u32 (R Z1631 u31 31) 32),(R (R Z2539 u97 97) u114 114),Z3739⟩,⟨Z816,Z1893,Z2757,Z3895⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4025 u87 87),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z1115 82),(R u34 Z2131 34),(R u63 Z3235 63)⟩,⟨⟨(R u65 Z434 65),Z4135,(R u65 Z434 65),(R u65 Z434 65)⟩,(R (R Z1363 u31 31) u59 59),Z2329,Z3589⟩,⟨Z651,Z1754,(R Z2644 u123 123),Z3789⟩,⟨(R u82 Z903 82),(R u104 (R u98 Z1944 98) 104),Z2872,Z3918⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z4046 u91 91),(R u1 Z212 1),(R u1 Z212 1)⟩,(R u32 Z1191 32),Z2183,Z3331⟩,⟨⟨Z497,Z4160,Z497,Z497⟩,(R u32 Z1413 32),Z2364,Z3633⟩,⟨Z720,(R Z1794 u97 97),Z2678,Z3823⟩,⟨(R (R Z964 u87 87) u91 91),(R u104 Z2040 104),Z2946,Z3938⟩⟩,⟨⟨⟨Z288,Z4083,Z288,Z288⟩,Z1247,Z2226,Z3434⟩,⟨(R u79 Z543 79),(R u32 Z1501 32),Z2435,Z3684⟩,⟨Z790,Z1854,Z2710,Z3849⟩,⟨(R u82 Z1008 82),(R u104 Z2059 104),Z2995,Z3959⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4009,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u18 Z1077 18),Z2103,(R (R Z3121 u108 108) u123 123)⟩,⟨⟨Z380,Z4119,Z380,Z380⟩,(R u82 Z1322 82),Z2294,Z3539⟩,⟨(R Z617 u108 108),(R u34 (R u1 Z1669 1) 34),(R u34 (R u18 Z2561 18) 34),Z3756⟩,⟨(R u18 (R u1 Z833 1) 18),(R Z1900 u97 97),(R Z2779 u62 62),(R Z3901 u91 91)⟩⟩,⟨⟨⟨(R Z165 u2 2),(R Z4030 u87 87),(R Z165 u2 2),(R Z165 u2 2)⟩,Z1126,(R u98 Z2152 98),(R u63 (R u32 Z3271 32) 63)⟩,⟨⟨(R u65 Z443 65),Z4139,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1394,Z2336,Z3595⟩,⟨(R Z669 u93 93),Z1766,Z2652,Z3799⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),Z1973,(R (R Z2884 u40 40) u55 55),(R Z3923 u91 91)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4053 u93 93),(R u65 Z233 65),(R u65 Z233 65)⟩,(R u32 Z1199 32),(R Z2193 u59 59),Z3339⟩,⟨(R Z510 u66 66),(R (R Z1442 u91 91) u96 96),(R u126 Z2369 126),Z3641⟩,⟨(R u79 Z751 79),(R u34 Z1801 34),Z2682,Z3829⟩,⟨(R u18 Z973 18),(R u104 Z2044 104),(R (R Z2959 u123 123) u125 125),(R Z3944 u91 91)⟩⟩,⟨⟨⟨Z306,Z4095,Z306,Z306⟩,Z1259,Z2230,Z3471⟩,⟨(R u79 Z556 79),(R Z1525 u62 62),(R Z2459 u40 40),Z3703⟩,⟨(R u32 Z794 32),Z1867,(R (R Z2724 u55 55) u61 61),Z3861⟩,⟨(R u82 Z1012 82),Z2065,(R u126 Z3003 126),(R Z3984 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3995,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1037,Z2083,Z3083⟩,⟨⟨(R u79 Z328 79),Z4105,(R u79 Z328 79),(R u79 Z328 79)⟩,(R (R Z1287 u91 91) u93 93),Z2236,Z3493⟩,⟨Z580,(R u32 Z1618 32),Z2499,Z3719⟩,⟨(R u79 Z804 79),Z1877,(R (R Z2748 u119 119) u125 125),Z3880⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4014,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u18 Z1089 18),(R Z2114 u97 97),(R u126 Z3223 126)⟩,⟨⟨(R u1 Z415 1),Z4125,(R u1 Z415 1),(R u1 Z415 1)⟩,(R u82 Z1331 82),Z2307,Z3559⟩,⟨Z628,(R u98 Z1735 98),(R (R Z2615 u55 55) u59 59),Z3764⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 Z1911 34),(R u126 Z2788 126),Z3909⟩⟩,⟨⟨⟨(R Z190 u66 66),(R Z4038 u91 91),(R Z190 u66 66),(R Z190 u66 66)⟩,(R (R Z1154 u31 31) u55 55),Z2170,Z3318⟩,⟨⟨(R u65 Z452 65),Z4149,(R u65 Z452 65),(R u65 Z452 65)⟩,(R u32 Z1401 32),Z2356,Z3615⟩,⟨Z702,Z1778,Z2657,Z3806⟩,⟨Z934,(R Z1984 u55 55),Z2920,Z3930⟩⟩,⟨⟨⟨Z247,(R Z4059 u93 93),Z247,Z247⟩,(R (R Z1229 u87 87) u96 96),(R (R (R Z2217 u108 108) u111 111) u123 123),Z3392⟩,⟨Z521,Z1455,Z2377,Z3654⟩,⟨(R u95 (R u79 Z762 79) 95),(R u104 (R u98 Z1826 98) 104),(R Z2695 u114 114),Z3837⟩,⟨(R u18 Z986 18),(R u104 Z2052 104),Z2968,Z3951⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3999,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1044,Z2091,(R Z3092 u59 59)⟩,⟨⟨(R u79 Z335 79),Z4110,(R u79 Z335 79),(R u79 Z335 79)⟩,(R u18 Z1297 18),Z2247,Z3503⟩,⟨Z590,(R u32 (R Z1628 u31 31) 32),Z2525,Z3725⟩,⟨(R u79 Z810 79),Z1887,(R (R Z2752 u119 119) u125 125),Z3884⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4022 u87 87),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z1109 82),(R u34 Z2122 34),(R (R u126 (R Z3227 u125 125) 126) u128 128)⟩,⟨⟨(R u1 Z423 1),Z4130,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1344,(R (R Z2326 u111 111) u125 125),Z3577⟩,⟨(R u79 Z645 79),Z1746,Z2623,Z3784⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1937 98),(R u126 Z2799 126),Z3914⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4042 u91 91),(R u1 Z206 1),(R u1 Z206 1)⟩,Z1186,Z2175,Z3325⟩,⟨⟨Z472,Z4156,Z472,Z472⟩,(R u32 Z1407 32),(R u126 Z2361 126),Z3619⟩,⟨Z716,Z1790,Z2670,Z3813⟩,⟨Z938,Z1997,(R (R Z2934 u59 59) u61 61),Z3935⟩⟩,⟨⟨⟨Z276,(R Z4063 u93 93),Z276,Z276⟩,Z1239,(R (R (R Z2221 u108 108) u111 111) u123 123),Z3422⟩,⟨(R Z534 u15 15),(R (R Z1471 u31 31) u61 61),(R u63 Z2394 63),Z3680⟩,⟨Z777,(R u104 (R u98 Z1838 98) 104),Z2700,Z3842⟩,⟨(R u82 Z999 82),(R u104 Z2056 104),(R Z2991 u62 62),Z3956⟩⟩⟩,⟨⟨⟨⟨Z88,Z4006,Z88,Z88⟩,(R (R Z1071 u87 87) u93 93),Z2097,(R (R (R Z3118 u108 108) u123 123) u128 128)⟩,⟨⟨(R Z377 u40 40),Z4115,(R Z377 u40 40),(R Z377 u40 40)⟩,(R u18 Z1306 18),Z2285,Z3524⟩,⟨(R Z613 u108 108),(R u34 (R u1 Z1663 1) 34),(R u34 (R u18 Z2551 18) 34),Z3745⟩,⟨Z818,Z1894,Z2763,Z3896⟩⟩,⟨⟨⟨Z146,(R Z4026 u87 87),Z146,Z146⟩,(R u82 Z1119 82),(R u34 Z2134 34),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨⟨(R u65 Z437 65),Z4136,(R u65 Z437 65),(R u65 Z437 65)⟩,(R (R Z1364 u31 31) u59 59),Z2330,Z3591⟩,⟨Z653,Z1763,(R (R Z2645 u119 119) u123 123),Z3791⟩,⟨(R u82 Z906 82),(R u98 Z1948 98),(R (R Z2880 u40 40) u55 55),Z3920⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4047 u91 91),(R u1 Z213 1),(R u1 Z213 1)⟩,Z1192,Z2185,Z3333⟩,⟨⟨Z498,Z4162,Z498,Z498⟩,Z1436,(R u126 Z2365 126),Z3635⟩,⟨Z721,(R Z1795 u97 97),Z2679,Z3826⟩,⟨Z970,(R u104 Z2041 104),Z2947,Z3941⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4085,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1248,Z2227,Z3445⟩,⟨(R u79 Z545 79),(R u32 Z1502 32),Z2448,Z3686⟩,⟨(R u32 Z791 32),Z1855,Z2719,Z3854⟩,⟨(R u82 Z1009 82),(R u104 Z2060 104),(R u126 Z2997 126),(R Z3981 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4010,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u18 Z1081 18),Z2106,(R (R (R Z3122 u108 108) u123 123) u128 128)⟩,⟨⟨(R u104 Z383 104),Z4120,(R u104 Z383 104),(R u104 Z383 104)⟩,(R u82 Z1323 82),(R Z2297 u61 61),Z3540⟩,⟨Z618,(R u34 Z1719 34),Z2594,Z3758⟩,⟨(R u18 (R u1 Z836 1) 18),(R Z1901 u97 97),(R u126 Z2781 126),(R Z3902 u93 93)⟩⟩,⟨⟨⟨Z172,(R Z4031 u87 87),Z172,Z172⟩,Z1130,(R u98 Z2160 98),(R u63 Z3272 63)⟩,⟨⟨(R u65 Z446 65),Z4141,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u32 Z1395 32),Z2338,Z3596⟩,⟨Z671,Z1768,Z2653,Z3800⟩,⟨Z917,Z1976,(R u104 Z2897 104),(R Z3924 u93 93)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4054 u93 93),(R u65 Z237 65),(R u65 Z237 65)⟩,(R u32 Z1200 32),(R Z2194 u59 59),Z3341⟩,⟨Z512,(R (R Z1443 u91 91) u96 96),Z2370,Z3642⟩,⟨(R u95 (R u79 Z753 79) 95),(R u34 Z1802 34),Z2690,Z3830⟩,⟨(R u18 Z974 18),(R u104 Z2045 104),(R (R Z2960 u123 123) u125 125),(R Z3945 u93 93)⟩⟩,⟨⟨⟨Z310,Z4097,Z310,Z310⟩,Z1260,Z2231,Z3473⟩,⟨(R Z562 u91 91),(R u126 Z1545 126),(R Z2460 u40 40),Z3704⟩,⟨Z795,Z1868,(R (R Z2726 u55 55) u61 61),Z3862⟩,⟨Z1023,Z2074,(R u126 Z3004 126),(R Z3985 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3996,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1038,Z2086,Z3085⟩,⟨⟨Z330,Z4106,Z330,Z330⟩,Z1288,Z2240,Z3495⟩,⟨Z584,(R u32 Z1620 32),Z2511,Z3721⟩,⟨(R u79 Z805 79),Z1880,(R Z2749 u119 119),Z3881⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4017 u87 87) u91 91),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u18 Z1094 18),(R Z2115 u97 97),(R (R u126 (R Z3224 u125 125) 126) u128 128)⟩,⟨⟨(R u1 Z417 1),Z4127,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u82 Z1332 82),Z2320,Z3572⟩,⟨Z637,(R u98 Z1736 98),(R (R Z2616 u55 55) u59 59),Z3765⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z1922 34),Z2789,Z3910⟩⟩,⟨⟨⟨(R Z191 u66 66),(R Z4039 u91 91),(R Z191 u66 66),(R Z191 u66 66)⟩,(R (R Z1155 u31 31) u55 55),Z2171,Z3319⟩,⟨⟨Z455,Z4153,Z455,Z455⟩,Z1403,Z2357,Z3616⟩,⟨Z703,Z1780,Z2664,Z3808⟩,⟨Z935,(R u104 Z1985 104),Z2922,Z3931⟩⟩,⟨⟨⟨Z249,(R Z4060 u93 93),Z249,Z249⟩,(R (R Z1230 u87 87) u96 96),(R (R Z2218 u108 108) u111 111),Z3395⟩,⟨Z522,Z1464,(R u63 Z2385 63),Z3661⟩,⟨(R u95 (R u79 Z764 79) 95),(R u98 Z1828 98),(R Z2696 u114 114),Z3839⟩,⟨Z995,(R u104 Z2053 104),Z2969,Z3952⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4000,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1046,Z2093,(R Z3093 u59 59)⟩,⟨⟨(R u79 Z341 79),Z4111,(R u79 Z341 79),(R u79 Z341 79)⟩,(R u18 Z1299 18),Z2276,Z3512⟩,⟨Z591,(R u32 (R Z1629 u31 31) 32),(R (R Z2537 u97 97) u114 114),Z3733⟩,⟨(R u79 Z812 79),Z1888,Z2753,Z3885⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4023 u87 87),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z1113 82),(R u34 Z2125 34),(R u126 (R Z3228 u125 125) 126)⟩,⟨⟨(R u1 Z424 1),Z4131,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1349,(R Z2327 u125 125),Z3578⟩,⟨(R u79 Z646 79),Z1751,(R (R Z2641 u119 119) u123 123),Z3786⟩,⟨(R u82 Z901 82),(R u104 (R u98 Z1942 98) 104),(R Z2802 u114 114),Z3915⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z4044 u91 91),(R u1 Z207 1),(R u1 Z207 1)⟩,(R u32 Z1187 32),Z2177,Z3327⟩,⟨⟨Z486,Z4158,Z486,Z486⟩,(R u32 Z1411 32),Z2362,Z3620⟩,⟨Z718,Z1791,Z2671,Z3816⟩,⟨Z940,(R (R Z2010 u111 111) u119 119),(R (R Z2935 u59 59) u61 61),Z3936⟩⟩,⟨⟨⟨Z281,Z4079,Z281,Z281⟩,Z1242,(R (R Z2222 u111 111) u123 123),Z3424⟩,⟨(R u79 Z539 79),(R (R Z1473 u31 31) u61 61),(R u63 Z2396 63),Z3682⟩,⟨Z788,(R u98 Z1841 98),Z2706,Z3847⟩,⟨(R u82 Z1000 82),(R u104 Z2057 104),(R u126 Z2992 126),Z3957⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4007,(R u1 Z89 1),(R u1 Z89 1)⟩,(R (R Z1075 u87 87) u93 93),Z2100,(R (R Z3119 u123 123) u128 128)⟩,⟨⟨(R Z378 u40 40),Z4116,(R Z378 u40 40),(R Z378 u40 40)⟩,(R u82 Z1316 82),Z2289,Z3536⟩,⟨(R Z614 u108 108),(R u34 (R u1 Z1666 1) 34),(R u34 (R u18 Z2557 18) 34),Z3747⟩,⟨Z821,Z1898,Z2769,Z3899⟩⟩,⟨⟨⟨Z158,(R Z4028 u87 87),Z158,Z158⟩,(R u82 Z1120 82),(R u98 Z2148 98),(R u63 Z3269 63)⟩,⟨⟨(R u65 Z440 65),Z4137,(R u65 Z440 65),(R u65 Z440 65)⟩,(R (R Z1366 u31 31) u59 59),Z2331,Z3593⟩,⟨(R u79 Z657 79),Z1764,(R (R Z2646 u119 119) u123 123),Z3792⟩,⟨(R u82 Z907 82),(R u98 Z1950 98),(R Z2881 u55 55),Z3921⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4048 u91 91),(R u65 Z227 65),(R u65 Z227 65)⟩,(R u32 Z1196 32),Z2188,Z3335⟩,⟨⟨(R Z506 u66 66),Z4163,(R Z506 u66 66),(R Z506 u66 66)⟩,Z1440,(R u126 Z2367 126),Z3637⟩,⟨Z722,(R Z1796 u97 97),Z2680,Z3827⟩,⟨(R u18 Z971 18),(R u104 Z2042 104),Z2948,Z3942⟩⟩,⟨⟨⟨Z300,Z4091,Z300,Z300⟩,Z1251,Z2228,Z3452⟩,⟨Z547,(R u32 Z1503 32),(R Z2456 u40 40),Z3688⟩,⟨Z792,Z1860,(R (R Z2721 u55 55) u61 61),Z3858⟩,⟨(R u82 Z1010 82),(R u104 Z2063 104),(R u126 Z2998 126),(R Z3982 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4011,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u18 Z1082 18),Z2109,(R (R Z3123 u108 108) u128 128)⟩,⟨⟨(R u104 Z386 104),Z4121,(R u104 Z386 104),(R u104 Z386 104)⟩,(R u82 Z1325 82),(R Z2299 u61 61),Z3542⟩,⟨Z625,(R u34 Z1720 34),Z2597,Z3760⟩,⟨(R u18 (R u1 Z838 1) 18),(R Z1903 u97 97),Z2782,Z3906⟩⟩,⟨⟨⟨Z184,(R Z4032 u87 87),Z184,Z184⟩,Z1141,(R u98 Z2161 98),(R u63 (R u32 Z3273 32) 63)⟩,⟨⟨(R u65 Z447 65),Z4143,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1398,Z2342,Z3602⟩,⟨Z694,Z1769,Z2654,Z3801⟩,⟨Z922,(R (R Z1979 u40 40) u55 55),(R u104 Z2904 104),Z3926⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4055 u93 93),(R u65 Z238 65),(R u65 Z238 65)⟩,(R u32 Z1202 32),(R Z2195 u59 59),Z3357⟩,⟨Z515,(R (R Z1445 u91 91) u96 96),(R u126 Z2371 126),Z3644⟩,⟨(R u95 (R u79 Z756 79) 95),(R u34 Z1813 34),Z2691,Z3831⟩,⟨(R u18 Z981 18),(R u104 Z2046 104),(R (R Z2961 u123 123) u125 125),Z3947⟩⟩,⟨⟨⟨Z316,Z4099,Z316,Z316⟩,(R (R Z1282 u91 91) u93 93),Z2232,Z3488⟩,⟨Z565,(R u126 Z1546 126),(R u104 Z2476 104),Z3706⟩,⟨(R u32 Z796 32),Z1872,Z2732,Z3866⟩,⟨Z1025,Z2076,(R u126 Z3010 126),(R Z3986 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3997,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1039,Z2088,Z3088⟩,⟨⟨(R u79 Z331 79),Z4108,(R u79 Z331 79),(R u79 Z331 79)⟩,(R u18 Z1290 18),Z2241,Z3496⟩,⟨Z586,(R u32 Z1623 32),Z2512,Z3722⟩,⟨(R u79 Z807 79),Z1881,(R (R Z2750 u119 119) u125 125),Z3882⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4018 u87 87) u93 93),(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z1103 82),(R Z2116 u97 97),(R (R u126 (R Z3225 u125 125) 126) u128 128)⟩,⟨⟨(R u1 Z420 1),Z4128,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u82 Z1334 82),(R (R Z2323 u111 111) u125 125),Z3574⟩,⟨Z638,(R u98 Z1739 98),(R (R Z2619 u55 55) u59 59),Z3773⟩,⟨(R u82 (R u65 Z866 65) 82),(R u104 (R u98 Z1932 98) 104),(R u126 Z2793 126),Z3912⟩⟩,⟨⟨⟨Z194,(R Z4040 u91 91),Z194,Z194⟩,Z1182,Z2172,Z3321⟩,⟨⟨Z460,Z4154,Z460,Z460⟩,Z1404,(R u126 Z2358 126),Z3617⟩,⟨Z704,Z1781,Z2665,Z3809⟩,⟨Z936,(R u104 Z1988 104),Z2932,Z3932⟩⟩,⟨⟨⟨Z262,(R Z4061 u93 93),Z262,Z262⟩,Z1235,(R (R (R Z2219 u108 108) u111 111) u123 123),Z3397⟩,⟨Z528,(R (R Z1469 u31 31) u61 61),(R u63 Z2388 63),Z3665⟩,⟨(R u95 (R u79 Z767 79) 95),(R u98 Z1829 98),(R Z2697 u114 114),Z3840⟩,⟨(R u82 Z997 82),(R u104 Z2054 104),Z2975,Z3953⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4003,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1048,Z2094,(R Z3094 u59 59)⟩,⟨⟨(R u79 Z344 79),Z4112,(R u79 Z344 79),(R u79 Z344 79)⟩,(R u18 Z1302 18),Z2281,Z3517⟩,⟨Z594,(R u32 (R Z1630 u31 31) 32),(R (R Z2538 u97 97) u114 114),Z3735⟩,⟨Z814,Z1892,Z2756,Z3886⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4024 u87 87),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z1114 82),(R u34 Z2128 34),(R (R u126 Z3229 126) u128 128)⟩,⟨⟨(R u1 Z426 1),Z4133,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1355,(R (R Z2328 u111 111) u125 125),Z3579⟩,⟨(R u79 Z648 79),Z1752,(R (R Z2642 u119 119) u123 123),Z3787⟩,⟨(R u82 Z902 82),(R u104 (R u98 Z1943 98) 104),Z2859,Z3916⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z4045 u91 91),(R u1 Z211 1),(R u1 Z211 1)⟩,(R u32 Z1190 32),Z2179,Z3328⟩,⟨⟨Z489,Z4159,Z489,Z489⟩,(R u32 Z1412 32),(R u126 Z2363 126),Z3632⟩,⟨Z719,Z1792,Z2673,Z3817⟩,⟨Z941,(R u104 Z2039 104),(R (R Z2938 u59 59) u61 61),Z3937⟩⟩,⟨⟨⟨Z287,Z4081,Z287,Z287⟩,Z1245,Z2224,Z3428⟩,⟨Z542,Z1500,(R u63 Z2399 63),Z3683⟩,⟨(R u32 Z789 32),Z1852,Z2707,Z3848⟩,⟨(R u82 Z1007 82),(R u104 Z2058 104),Z2994,Z3958⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4008,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1076,Z2102,(R (R (R Z3120 u108 108) u123 123) u128 128)⟩,⟨⟨(R Z379 u40 40),Z4118,(R Z379 u40 40),(R Z379 u40 40)⟩,(R u82 Z1319 82),Z2291,Z3538⟩,⟨(R Z616 u108 108),(R u34 (R u1 Z1668 1) 34),(R u34 (R u18 Z2560 18) 34),Z3749⟩,⟨Z830,(R Z1899 u97 97),(R Z2778 u62 62),(R Z3900 u87 87)⟩⟩,⟨⟨⟨Z159,(R Z4029 u87 87),Z159,Z159⟩,(R u82 Z1121 82),(R u98 Z2151 98),(R u63 Z3270 63)⟩,⟨⟨(R u65 Z441 65),Z4138,(R u65 Z441 65),(R u65 Z441 65)⟩,(R (R Z1367 u31 31) u59 59),Z2333,Z3594⟩,⟨(R u79 Z659 79),Z1765,Z2647,Z3794⟩,⟨(R u82 Z910 82),Z1958,(R (R Z2883 u40 40) u55 55),(R Z3922 u87 87)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4051 u93 93),(R u65 Z232 65),(R u65 Z232 65)⟩,(R u32 Z1197 32),(R Z2191 u59 59),Z3337⟩,⟨⟨(R Z509 u66 66),Z4165,(R Z509 u66 66),(R Z509 u66 66)⟩,(R (R Z1441 u91 91) u96 96),Z2368,Z3639⟩,⟨Z723,Z1799,Z2681,Z3828⟩,⟨(R u18 Z972 18),(R u104 Z2043 104),Z2958,(R Z3943 u87 87)⟩⟩,⟨⟨⟨Z303,Z4093,Z303,Z303⟩,Z1254,Z2229,Z3469⟩,⟨(R u79 Z551 79),(R u32 Z1512 32),Z2458,Z3697⟩,⟨(R u32 Z793 32),Z1866,(R (R Z2722 u55 55) u61 61),Z3860⟩,⟨(R u82 Z1011 82),Z2064,Z3001,(R Z3983 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4012,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u18 Z1083 18),(R Z2111 u97 97),(R u126 Z3220 126)⟩,⟨⟨Z400,Z4122,Z400,Z400⟩,(R u82 Z1328 82),(R Z2300 u61 61),Z3543⟩,⟨Z626,(R u34 Z1723 34),Z2598,Z3762⟩,⟨(R u18 (R u1 Z840 1) 18),Z1905,Z2783,Z3907⟩⟩,⟨⟨⟨Z185,(R (R Z4034 u91 91) u93 93),Z185,Z185⟩,(R (R Z1151 u31 31) u55 55),(R u98 Z2163 98),(R u63 (R u32 Z3274 32) 63)⟩,⟨⟨(R u65 Z449 65),Z4145,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u32 Z1399 32),Z2344,Z3613⟩,⟨Z697,Z1770,Z2655,Z3803⟩,⟨Z924,(R (R Z1982 u40 40) u55 55),(R (R Z2907 u119 119) u128 128),Z3928⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4056 u93 93),(R u65 Z239 65),(R u65 Z239 65)⟩,Z1224,(R Z2196 u59 59),Z3382⟩,⟨Z516,Z1452,(R u126 Z2374 126),Z3649⟩,⟨(R u95 (R u79 Z758 79) 95),(R u34 Z1814 34),Z2692,Z3833⟩,⟨(R u18 Z983 18),(R u104 Z2047 104),(R (R Z2964 u123 123) u125 125),Z3949⟩⟩,⟨⟨⟨Z319,Z4103,Z319,Z319⟩,(R (R Z1283 u91 91) u93 93),Z2233,Z3489⟩,⟨Z571,(R (R Z1547 u93 93) u96 96),(R (R (R Z2484 u108 108) u111 111) u128 128),Z3716⟩,⟨(R u32 Z797 32),Z1874,Z2736,Z3868⟩,⟨Z1027,Z2077,(R Z3015 u114 114),Z3993⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
