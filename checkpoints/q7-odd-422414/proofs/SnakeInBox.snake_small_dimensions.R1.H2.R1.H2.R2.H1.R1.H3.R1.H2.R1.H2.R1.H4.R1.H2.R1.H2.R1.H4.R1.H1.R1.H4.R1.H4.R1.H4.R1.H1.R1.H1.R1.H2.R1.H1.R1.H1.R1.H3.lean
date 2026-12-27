import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s2567410 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3309933) (lf 155655) (lf 155655)) (lf 127005875314855) (lf 129207314768011) (lf 1117020816129196200)) (node (node (lf 87420906365067) (lf 86871887822876) (lf 87420906365067) (lf 87420906365067)) (lf 1433647) (lf 12470512451469814947858) (lf 134706483585203)) (node (node (lf 100615985504407) (lf 131956428636256) (lf 100615985504407) (lf 100615985504407)) (lf 16443220149) (lf 66526963769369) (lf 2040033)) (node (lf 12684894365) (lf 139100905971869) (lf 794719) (lf 3440955))) (node (node (node (lf 11208351879) (lf 3277173) (lf 11208351879) (lf 11208351879)) (lf 11342766217) (lf 14832771277) (lf 129758144315562)) (node (node (lf 114910844559501) (lf 119857371365406) (lf 114910844559501) (lf 114910844559501)) (lf 62125695688749) (lf 6241820755) (lf 13724918087124272185396)) (node (lf 48929945346069) (lf 828762948696850582) (lf 9150593986187708924056) (lf 3383707)) (node (lf 10551960982613777367054) (lf 1745097) (lf 12986944728738332016672) (lf 3359055))) (node (node (node (lf 1138699) (lf 3506557) (lf 1138699) (lf 1138699)) (lf 10994736874783114616842) (lf 6510223437) (lf 132507057873069)) (node (node (lf 12013707411) (lf 131953610063926) (lf 12013707411) (lf 12013707411)) (lf 63225878454323) (lf 9003002018649834406036) (lf 1693419988130267224)) (node (lf 7969822190145161576596) (lf 136901614297241) (lf 53332555816989) (lf 3293473)) (node (lf 10625756950164750401552) (lf 117661167575174) (lf 16242262243) (lf 3391835))) (node (node (node (lf 112710479126669) (lf 128652524994576) (lf 112710479126669) (lf 112710479126669)) (lf 3020251149) (lf 132505178546321) (lf 16175177937)) (node (node (lf 47830433718291) (lf 1982578) (lf 47830433718291) (lf 47830433718291)) (lf 1089973376486105234) (lf 118761685926038) (lf 1711436585663037532)) (node (lf 14698143883) (lf 12685107371) (lf 121510733455517) (lf 3408175)) (node (lf 1482921) (lf 14027399305) (lf 127008761233574) (lf 3260771)))) (node (node (node (node (lf 1204363) (lf 3441009) (lf 1204363) (lf 1204363)) (lf 127005875298439) (lf 1679437) (lf 59930564976683)) (node (node (lf 96217938927759) (lf 117658213859356) (lf 96217938927759) (lf 96217938927759)) (lf 11142112670088899674126) (lf 118211795902611) (lf 134156727763122)) (node (node (lf 118209782161559) (lf 128658296356966) (lf 118209782161559) (lf 118209782161559)) (lf 31339772796951) (lf 119311441764505) (lf 3187075)) (node (lf 12684861581) (lf 1135011022027194524) (lf 6376087583) (lf 3162431))) (node (node (node (lf 13356032135) (lf 3375481) (lf 13356032135) (lf 13356032135)) (lf 15637815465) (lf 14832738445) (lf 68727060930667)) (node (node (lf 6493974569610265067656) (lf 131951999451166) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 11215841098488869093392) (lf 7852499029) (lf 136905641320629)) (node (lf 84628054252200188107210760) (lf 101167352037526) (lf 12765570287955625001034) (lf 3490077)) (node (lf 1318945) (lf 5839069255) (lf 15101272273) (lf 3490127))) (node (node (node (lf 5033517067) (lf 3441023) (lf 5033517067) (lf 5033517067)) (lf 102815948431499) (lf 7583965257) (lf 139104396091597)) (node (node (lf 1466515) (lf 119859250413626) (lf 1466515) (lf 1466515)) (lf 11289668611578937106450) (lf 48934106488855) (lf 16712114393)) (node (lf 10671595667) (lf 1116994424628740264) (lf 68725987057749) (lf 3260709)) (node (lf 88521357598865) (lf 5973286983) (lf 56631493189671) (lf 3539291))) (node (node (node (lf 1140973579) (lf 85772107743256) (lf 1140973579) (lf 1140973579)) (lf 7315365933) (lf 1080987069898653840) (lf 16174948529)) (node (node (lf 47832447000599) (lf 123159664394326) (lf 47832447000599) (lf 47832447000599)) (lf 7852171315) (lf 1777753) (lf 16980549869)) (node (lf 837756402579685514) (lf 33539064504349) (lf 123709890863261) (lf 3211569)) (node (lf 30239724216359) (lf 8560262142083443769480) (lf 62129454243881) (lf 3408231)))) (node (node (node (node (lf 2617368583) (lf 3539313) (lf 2617368583) (lf 2617368583)) (lf 3288670247) (lf 6241787981) (lf 13355929156955920744490)) (node (node (lf 783705509597364358) (lf 128653330300956) (lf 783705509597364358) (lf 783705509597364358)) (lf 97318524510351) (lf 133605092909203) (lf 2007157)) (node (node (lf 100615985488007) (lf 131957099724906) (lf 100615985488007) (lf 100615985488007)) (lf 11437260579666835947542) (lf 136903762043081) (lf 3293443)) (node (lf 8117414157133615890572) (lf 4228309039) (lf 1843297) (lf 3195205))) (node (node (node (lf 110510650499207) (lf 3506553) (lf 110510650499207) (lf 110510650499207)) (lf 8560118009301034123400) (lf 5436432399) (lf 68726792478765)) (node (node (lf 7674638256168252850312) (lf 1425454) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 132503030849705) (lf 14832804051) (lf 1117027414004367540)) (node (lf 119307280507017) (lf 66524279136297) (lf 121510733439179) (lf 3440927)) (node (lf 18144022437905) (lf 5839052807) (lf 1859683) (lf 3359063))) (node (node (node (lf 11476787339) (lf 83572547584016) (lf 11476787339) (lf 11476787339)) (lf 129204361715851) (lf 7583965201) (lf 1135039063399170220)) (node (node (lf 86321931657363) (lf 136351925076026) (lf 86321931657363) (lf 86321931657363)) (lf 133602945179827) (lf 12617996333166656798742) (lf 16712016057)) (node (lf 12550643859) (lf 1531963) (lf 68725987057693) (lf 3211559)) (node (lf 123705863938201) (lf 7047159881) (lf 1612345298024710182) (lf 3375457))) (node (node (node (lf 3154255887) (lf 1245208) (lf 3154255887) (lf 3154255887)) (lf 11611234445) (lf 63227757764691) (lf 64329148424243)) (node (node (lf 30238650327047) (lf 123159932829786) (lf 30238650327047) (lf 30238650327047)) (lf 12416622771) (lf 53332287348809) (lf 139104664395965)) (node (lf 981886983818330250) (lf 68723570860061) (lf 9298167940976811344076) (lf 3359031)) (node (lf 56628540203047) (lf 58829979623499) (lf 66528037642281) (lf 3539303)))) (node (node (node (node (lf 10134560903) (lf 3473779) (lf 10134560903) (lf 10134560903)) (lf 7046832169) (lf 14027432139) (lf 129207851638955)) (node (node (lf 1187857) (lf 100066161770526) (lf 1187857) (lf 1187857)) (lf 96768768688270) (lf 1089990970819895442) (lf 68727329415253)) (node (node (lf 6715326495144419672198) (lf 138554572243056) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 101717107957927) (lf 136903762026649) (lf 3449251)) (node (lf 10551960966121102950414) (lf 630857) (lf 53332287299617) (lf 3342661))) (node (node (node (lf 110511187435657) (lf 3375485) (lf 110511187435657) (lf 110511187435657)) (lf 32438747488267) (lf 1504253957957566478) (lf 13429734148749316948012)) (node (node (lf 3422740499) (lf 119858981978166) (lf 3422740499) (lf 3422740499)) (lf 1080961229026328744) (lf 16443449557) (lf 66528306077785)) (node (lf 119309428072601) (lf 101717107974297) (lf 1810525) (lf 3178785)) (node (lf 53328528777241) (lf 127008023060679) (lf 194621209395299) (lf 3490135))) (node (node (node (lf 13624500363) (lf 1179664) (lf 13624500363) (lf 13624500363)) (lf 1053944578930204810) (lf 62128917192721) (lf 1657386792527921200)) (node (node (lf 954862087250813074) (lf 1835104) (lf 954862087250813074) (lf 954862087250813074)) (lf 133602945163411) (lf 119311441649815) (lf 2072701)) (node (lf 14698373277) (lf 1414164371881812018) (lf 123709890978005) (lf 3309867)) (node (lf 1008894837821505680) (lf 15638012103) (lf 127008828350631) (lf 3490145))) (node (node (node (lf 25840603750407) (lf 128653061865496) (lf 25840603750407) (lf 25840603750407)) (lf 15906250925) (lf 50033618214931) (lf 1666395641519685682)) (node (node (lf 87421443301523) (lf 136354072559706) (lf 87421443301523) (lf 87421443301523)) (lf 12685090997) (lf 48934106505241) (lf 2072825)) (node (lf 10478020867438799912972) (lf 139100906021045) (lf 9298154428528259072156) (lf 3211577)) (node (lf 100617059377319) (lf 12175328519691929477130) (lf 132506789404841) (lf 3441003))))) (node (node (node (node (node (lf 141838208024582) (lf 3285391) (lf 141838208024582) (lf 141838208024582)) (lf 100617059360903) (lf 119860459298954) (lf 1117024664621220008)) (node (node (lf 96216999387275) (lf 100066027552796) (lf 96216999387275) (lf 96216999387275)) (lf 26941189316623) (lf 12470512453668838203410) (lf 133605898215603)) (node (node (lf 118208171548823) (lf 133055940280416) (lf 118208171548823) (lf 118208171548823)) (lf 9002857885867424759956) (lf 103972048106303450790821912) (lf 1974497)) (node (lf 14832378013) (lf 139100905906333) (lf 6510338079) (lf 3473723))) (node (node (node (lf 13355835527) (lf 3309941) (lf 13355835527) (lf 13355835527)) (lf 15637749927) (lf 15906513101) (lf 1062978719843958954)) (node (node (lf 97317584773257) (lf 123155906297886) (lf 97317584773257) (lf 97317584773257)) (lf 62125695688745) (lf 7852433491) (lf 13724936101522781667380)) (node (lf 31338296188951) (lf 101167352135846) (lf 1794139) (lf 3178773)) (node (lf 10805829783) (lf 1745101) (lf 12986944727638820388896) (lf 3408207))) (node (node (node (lf 1006739467) (lf 3359103) (lf 1006739467) (lf 1006739467)) (lf 102816082665643) (lf 7583965261) (lf 139104127639757)) (node (node (lf 1237139) (lf 136351656640566) (lf 1237139) (lf 1237139)) (lf 32439284424723) (lf 1761367) (lf 1693419988130267192)) (node (lf 7969822186296669536392) (lf 136901614280857) (lf 68725718605909) (lf 3178789)) (node (lf 88521357631641) (lf 126457260597382) (lf 1892455) (lf 3440987))) (node (node (node (lf 112711552868493) (lf 131951059927056) (lf 112711552868493) (lf 112711552868493)) (lf 7315234859) (lf 132506252353681) (lf 16175177905)) (node (node (lf 17044108140551) (lf 2031736) (lf 17044108140551) (lf 17044108140551)) (lf 1482805) (lf 972895731106496662) (lf 1711436585663037500)) (node (lf 14698373279) (lf 12550824107) (lf 121510733389981) (lf 3457327)) (node (lf 1482925) (lf 15638143177) (lf 1908841) (lf 3309923)))) (node (node (node (node (lf 9799024774) (lf 3457393) (lf 9799024774) (lf 9799024774)) (lf 819750800968704134) (lf 5436448843) (lf 1630362445917470794)) (node (node (lf 96217938911371) (lf 119857237147676) (lf 96217938911371) (lf 96217938911371)) (lf 11142112670088899641358) (lf 133605361361107) (lf 1099011914909499570)) (node (node (lf 100615985488019) (lf 131956831289446) (lf 100615985488019) (lf 100615985488019)) (lf 34638307680295) (lf 123709622509769) (lf 3195139)) (node (lf 14832345229) (lf 4228341815) (lf 778327) (lf 3350935))) (node (node (node (lf 7305658333200028598407) (lf 3408249) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 12416524425) (lf 15906480269) (lf 62129722712141)) (node (node (lf 7674566190327676371080) (lf 133051511095326) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 97318524526737) (lf 6241820693) (lf 139104664576213)) (node (lf 84122774184073) (lf 100617260679318) (lf 1558297154291458130) (lf 3522845)) (node (lf 18144022470681) (lf 6912811079) (lf 15101272225) (lf 3162451))) (node (node (node (lf 1155211) (lf 3473791) (lf 1155211) (lf 1155211)) (lf 129205167038635) (lf 5436416017) (lf 1135039063399416012)) (node (node (lf 1728659) (lf 123157785346106) (lf 1728659) (lf 1728659)) (lf 11289920813158069854226) (lf 47834326425623) (lf 16712114361)) (node (lf 10671595659) (lf 1116994424628740248) (lf 53332555767837) (lf 3309861)) (node (lf 123705863954585) (lf 7047028807) (lf 1612345848116297798) (lf 3244381))) (node (node (node (lf 1140973575) (lf 86871619387416) (lf 1140973575) (lf 1140973575)) (lf 90673421238059478307651596) (lf 1080987069898621072) (lf 1085497268139327664)) (node (node (lf 30238650327059) (lf 128657222615126) (lf 30238650327059) (lf 30238650327059)) (lf 4094107701) (lf 53332287348821) (lf 16980549853)) (node (lf 981871590655541386) (lf 68723570860085) (lf 139103322218653) (lf 3244337)) (node (lf 56628003282983) (lf 1663051) (lf 66527500755017) (lf 3424615)))) (node (node (node (node (lf 4764852231) (lf 3359091) (lf 4764852231) (lf 4764852231)) (lf 3825541159) (lf 7315529805) (lf 1630361895557480490)) (node (node (lf 783713206245908618) (lf 131951865233436) (lf 783713206245908618) (lf 783713206245908618)) (lf 97318524477583) (lf 133605361344659) (lf 68727597867123)) (node (node (lf 118208171532423) (lf 136355146301546) (lf 118208171532423) (lf 118208171532423)) (lf 11437233557518980268054) (lf 119311441666201) (lf 3326211)) (node (lf 1302559) (lf 4228309023) (lf 53332555800657) (lf 3227973))) (node (node (node (lf 92919001325703) (lf 3539321) (lf 92919001325703) (lf 92919001325703)) (lf 1400875) (lf 5436399631) (lf 68727060930637)) (node (node (lf 7674638256168252833928) (lf 102266795671606) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 132503030849681) (lf 16443416787) (lf 1135041812513849524)) (node (lf 119307280490633) (lf 66524279136281) (lf 14832853203) (lf 3473695)) (node (lf 53328528793625) (lf 6912794631) (lf 63229100089443) (lf 3408215))) (node (node (node (lf 13624270987) (lf 85771570872336) (lf 13624270987) (lf 13624270987)) (lf 129205167022219) (lf 62128917192781) (lf 1974385)) (node (node (lf 117110136283283) (lf 138550948364346) (lf 117110136283283) (lf 117110136283283)) (lf 133603213615283) (lf 12617996332616565440534) (lf 16711884985)) (node (lf 14698127507) (lf 33539064487979) (lf 68725718556701) (lf 3326247)) (node (lf 123705863938193) (lf 7047028745) (lf 128108608643271) (lf 3408225))) (node (node (node (lf 25840603750411) (lf 117657945423896) (lf 25840603750411) (lf 25840603750411)) (lf 15906218155) (lf 63228026200147) (lf 63228563054643)) (node (node (lf 47830836371463) (lf 126458467762266) (lf 47830836371463) (lf 47830836371463)) (lf 12685058227) (lf 66526963769431) (lf 1139544861982818492)) (node (lf 981886983952547978) (lf 68723570810909) (lf 8265136760400524181660) (lf 3424567)) (node (lf 56628540137479) (lf 7181393995) (lf 13282196222757367775272) (lf 3309929)))) (node (node (node (node (lf 11208302727) (lf 3506547) (lf 11208302727) (lf 11208302727)) (lf 7046897705) (lf 14832738507) (lf 129758144512202)) (node (node (lf 44531361898509) (lf 102265185058846) (lf 44531361898509) (lf 44531361898509)) (lf 96768768655502) (lf 1089990970954113170) (lf 68727329415221)) (node (node (lf 7895918115861830975622) (lf 138554706460786) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 101717107957911) (lf 123709622395033) (lf 3482023)) (node (lf 10551960982613844549654) (lf 696397) (lf 12986944728738600517712) (lf 3162439))) (node (node (node (lf 900812294115631238) (lf 3391869) (lf 900812294115631238) (lf 900812294115631238)) (lf 58827831894059) (lf 1504253957957533710) (lf 13429788191944845393964)) (node (node (lf 5570224147) (lf 123157516910646) (lf 5570224147) (lf 5570224147)) (lf 1080961228892078224) (lf 14564368533) (lf 66528306077753)) (node (lf 119309428007049) (lf 136901614297269) (lf 53332555817045) (lf 3211553)) (node (lf 53328528777233) (lf 118210990497927) (lf 133606435250403) (lf 3539287))) (node (node (node (lf 86321394720907) (lf 119856431841296) (lf 86321394720907) (lf 86321394720907)) (lf 1417261) (lf 123709085556881) (lf 1657386792527724592)) (node (node (lf 954862087519248530) (lf 1884262) (lf 954862087519248530) (lf 954862087519248530)) (lf 133603213598867) (lf 118211661586583) (lf 68727329366109)) (node (lf 12550660243) (lf 1414164371881812010) (lf 123709890977997) (lf 3326251)) (node (lf 1008894837687255184) (lf 13490512009) (lf 127558852821190) (lf 3514795))) (node (node (node (lf 2080497671) (lf 131951596797976) (lf 2080497671) (lf 2080497671)) (lf 15906349229) (lf 63227757748243) (lf 1666395090623021106)) (node (node (lf 100615582834835) (lf 138553095848026) (lf 100615582834835) (lf 100615582834835)) (lf 12416622741) (lf 66526426882073) (lf 2072817)) (node (lf 10478164982626875768844) (lf 103916399599773) (lf 9298167940976408625308) (lf 3277113)) (node (lf 96218610196615) (lf 129207314784459) (lf 136904835915977) (lf 3457387))))) (node (node (node (node (node (lf 1138823) (lf 3375473) (lf 1138823) (lf 1138823)) (lf 127005875364007) (lf 128656552321162) (lf 1925227)) (node (node (lf 87420906365063) (lf 102265050841116) (lf 87420906365063) (lf 87420906365063)) (lf 25841409253391) (lf 120410953392339) (lf 134156727894226)) (node (node (lf 100615582834823) (lf 136354475212896) (lf 100615582834823) (lf 100615582834823)) (lf 1499191) (lf 123709622509781) (lf 138555110064352)) (node (lf 12684861589) (lf 1135011022429913260) (lf 6376087639) (lf 3506491))) (node (node (node (lf 11208417415) (lf 3342709) (lf 11208417415) (lf 11208417415)) (lf 12416589993) (lf 14027432077) (lf 129207784521898)) (node (node (lf 114910844559497) (lf 126454441230366) (lf 114910844559497) (lf 114910844559497)) (lf 62125695688721) (lf 6241853525) (lf 13724936103172250435636)) (node (lf 48932092846103) (lf 101167352135830) (lf 51133398278219) (lf 3522841)) (node (lf 10805829775) (lf 14228750536) (lf 15101305049) (lf 3440975))) (node (node (node (lf 2885804043) (lf 3383707) (lf 2885804043) (lf 2885804043)) (lf 96218878664843) (lf 5436448785) (lf 139104127639725)) (node (node (lf 12013723795) (lf 138550679928886) (lf 12013723795) (lf 12013723795)) (lf 63225878470707) (lf 48934106587207) (lf 1693419988130136120)) (node (lf 7969822190145161576584) (lf 136901614182553) (lf 68725718605901) (lf 3195173)) (node (lf 88521357631633) (lf 1646665) (lf 57731273482279) (lf 3473755))) (node (node (node (lf 918828892453707914) (lf 136349106503696) (lf 918828892453707914) (lf 918828892453707914)) (lf 4094042157) (lf 1080987069898653896) (lf 16175145169)) (node (node (lf 30238650343447) (lf 2064508) (lf 30238650343447) (lf 30238650343447)) (lf 3825639475) (lf 118761685827734) (lf 1711436585662906428)) (node (lf 14698373267) (lf 103366643826858) (lf 139103053766813) (lf 3506479)) (node (lf 12081004712) (lf 14564270217) (lf 66528037642343) (lf 3342691)))) (node (node (node (node (lf 1105927) (lf 3482023) (lf 1105927) (lf 1105927)) (lf 1035923583082487942) (lf 6241755211) (lf 1630362445917470762)) (node (node (lf 96217938911367) (lf 123155772080156) (lf 96217938911367) (lf 96217938911367)) (lf 11142112669538808283150) (lf 133605361377491) (lf 1099011914909499570)) (node (node (lf 118208171532435) (lf 136354877866086) (lf 118208171532435) (lf 118208171532435)) (lf 30239992635415) (lf 136904298930391) (lf 3227907)) (node (lf 14832607389) (lf 4228341807) (lf 6376054815) (lf 3547567))) (node (node (node (lf 84122371432583) (lf 3424633) (lf 84122371432583) (lf 84122371432583)) (lf 15637881001) (lf 8707854109071898132620) (lf 62129722712109)) (node (node (lf 7674638247921714299016) (lf 136350046027806) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 132503030849709) (lf 7852433429) (lf 139104664576181)) (node (lf 119307280507029) (lf 1515577) (lf 1558297154291458122) (lf 3359007)) (node (lf 18144022470673) (lf 56630687899719) (lf 15101206689) (lf 3293523))) (node (node (node (lf 11476770955) (lf 3506559) (lf 11476770955) (lf 11476770955)) (lf 102816082649227) (lf 7584096337) (lf 1135039063399415980)) (node (node (lf 14161436819) (lf 126456320278586) (lf 14161436819) (lf 14161436819)) (lf 102816619602099) (lf 12617996333166656897094) (lf 136905641107641)) (node (lf 12550660253) (lf 1116994424628641944) (lf 68725987057741) (lf 3326245)) (node (lf 123705863954577) (lf 5973352521) (lf 1612345848116297766) (lf 3342685))) (node (node (node (lf 25840603766799) (lf 100065759117336) (lf 25840603766799) (lf 25840603766799)) (lf 11879686315) (lf 1728595) (lf 1990771)) (node (node (lf 47830836371475) (lf 133055269191766) (lf 47830836371475) (lf 47830836371475)) (lf 7852204085) (lf 66526426882133) (lf 16980484317)) (node (lf 981886983952629906) (lf 33539064438813) (lf 139103053717661) (lf 3162419)) (node (lf 56628540153895) (lf 6107537483) (lf 66527500754985) (lf 3457383)))) (node (node (node (node (lf 2617434119) (lf 3391859) (lf 2617434119) (lf 2617434119)) (lf 7046766631) (lf 5436448781) (lf 130307900334251)) (node (node (lf 783713206245908614) (lf 136349911810076) (lf 783713206245908614) (lf 783713206245908614)) (lf 792729753094504590) (lf 981902380739747986) (lf 66528306159701)) (node (node (lf 118209782210711) (lf 138554169589866) (lf 118209782210711) (lf 118209782210711)) (lf 11437260579666835849238) (lf 136903762043033) (lf 3350935)) (node (lf 18144022421519) (lf 4228243487) (lf 53332555800609) (lf 3260741))) (node (node (node (lf 110511187370119) (lf 3187075) (lf 110511187370119) (lf 110511187370119)) (lf 32438747504683) (lf 5033746447) (lf 68727060930605)) (node (node (lf 1204243) (lf 1490998) (lf 1204243) (lf 1204243)) (lf 132503030833297) (lf 14295916693) (lf 1135043461982617780)) (node (lf 119309428007061) (lf 11511025036863824265240) (lf 14698569931) (lf 3490079)) (node (lf 53328528793617) (lf 56630687883271) (lf 194620672491619) (lf 3424599))) (node (node (node (lf 1400971) (lf 86871082516496) (lf 1400971) (lf 1400971)) (lf 837765199746654346) (lf 53331750395921) (lf 62129722695729)) (node (node (lf 99516339658901) (lf 1753174) (lf 99516339658901) (lf 99516339658901)) (lf 102816619585683) (lf 119311441748167) (lf 136904835801273)) (node (lf 12550643851) (lf 34638576115755) (lf 105180088500219139439820828) (lf 3162411)) (node (lf 123705863905425) (lf 14027399367) (lf 128108608643239) (lf 3440993))) (node (node (node (lf 2080497675) (lf 119856968712216) (lf 2080497675) (lf 2080497675)) (lf 12685025453) (lf 50033483997203) (lf 1666395641519816786)) (node (node (lf 47832447049751) (lf 128657491050586) (lf 47832447049751) (lf 47832447049751)) (lf 12148170901) (lf 53332287348761) (lf 778303)) (node (lf 1286173) (lf 68723570745373) (lf 9298167940976811344028) (lf 3506487)) (node (lf 10847144907794660253702) (lf 6107521035) (lf 136905372803303) (lf 3342697)))) (node (node (node (node (lf 13355786375) (lf 3539315) (lf 13355786375) (lf 13355786375)) (lf 11879653543) (lf 15906480331) (lf 129758144512170)) (node (node (lf 44532435656719) (lf 1294366) (lf 44532435656719) (lf 44532435656719)) (lf 96218677297294) (lf 1744981) (lf 68727597867093)) (node (node (lf 7896026205551422750854) (lf 138555109113976) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 101717107859607) (lf 136903761928345) (lf 3514795)) (node (lf 10551960982613844549646) (lf 178126521466952) (lf 12986944728738600517664) (lf 3162443))) (node (node (node (lf 900812294652502150) (lf 3416479) (lf 900812294652502150) (lf 900812294652502150)) (lf 58827831861259) (lf 1504253957554880526) (lf 139104396091627)) (node (node (lf 5570453523) (lf 126456051843126) (lf 5570453523) (lf 5570453523)) (lf 1466419) (lf 16443482325) (lf 66528305946681)) (node (lf 6789122479188201341064) (lf 101717107875993) (lf 53332555817037) (lf 3244321)) (node (lf 53328528744465) (lf 127008023044231) (lf 15705358563) (lf 3211609))) (node (node (node (lf 112709673787531) (lf 123154966773776) (lf 112709673787531) (lf 112709673787531)) (lf 3288703019) (lf 132505178579089) (lf 1657386792259289136)) (node (node (lf 1237015) (lf 1917034) (lf 1237015) (lf 1237015)) (lf 837769598330101906) (lf 118761685926086) (lf 68727329366077)) (node (lf 14698143891) (lf 1414164371814629418) (lf 139103322218715) (lf 3457325)) (node (lf 160532187676712) (lf 14564335817) (lf 127558852821158) (lf 3539297))) (node (node (node (lf 3154239495) (lf 136349643374616) (lf 3154239495) (lf 3154239495)) (lf 15906218125) (lf 63228026183699) (lf 134706483716307)) (node (node (lf 118207768879251) (lf 126458870415456) (lf 118207768879251) (lf 118207768879251)) (lf 16443187381) (lf 66526963769429) (lf 2072801)) (node (lf 10478164998020239958036) (lf 139100906021037) (lf 6510338139) (lf 3359035)) (node (lf 127005338443943) (lf 120410282221707) (lf 136904835915945) (lf 3539307))))) (node (node (node (node (node (lf 1204359) (lf 3408241) (lf 1204359) (lf 1204359)) (lf 127005338427527) (lf 128657491845258) (lf 59930565173323)) (node (node (lf 96216999387271) (lf 1277980) (lf 96216999387271) (lf 96216999387271)) (lf 11142112670088899674150) (lf 133605092925651) (lf 134156727894194)) (node (node (lf 118207768879239) (lf 138553498501216) (lf 118207768879239) (lf 118207768879239)) (lf 31339772796967) (lf 136903762043093) (lf 3162371)) (node (lf 14832345237) (lf 1135011022429913244) (lf 778331) (lf 3522875))) (node (node (node (lf 13355901063) (lf 3252619) (lf 13355901063) (lf 13355901063)) (lf 11879653513) (lf 15906611405) (lf 1941613)) (node (node (lf 114910844690577) (lf 128653464518686) (lf 114910844690577) (lf 114910844690577)) (lf 62125695639569) (lf 7852466261) (lf 139104933028083)) (node (lf 48932092911641) (lf 828762948696850582) (lf 12765570287955625001034) (lf 3375389)) (node (lf 87971601760398) (lf 1630279) (lf 15101304993) (lf 3457359))) (node (node (node (lf 5033287691) (lf 3408255) (lf 5033287691) (lf 5033287691)) (lf 129204361732267) (lf 6510223433) (lf 130307900154029)) (node (node (lf 14161207443) (lf 1523770) (lf 14161207443) (lf 14161207443)) (lf 63225878437907) (lf 48934106587159) (lf 1693419987324829752)) (node (lf 7969822190145161560200) (lf 833265998702641304) (lf 68725718605853) (lf 3227941)) (node (lf 123705863954589) (lf 5436416071) (lf 57731273252903) (lf 3490139))) (node (node (node (lf 1171471) (lf 138548129792016) (lf 1171471) (lf 1171471)) (lf 7315267629) (lf 1080978823225868432) (lf 16175145137)) (node (node (lf 47830836387863) (lf 119861129461846) (lf 47830836387863) (lf 47830836387863)) (lf 4094074931) (lf 118211594469526) (lf 1711436585126035516)) (node (lf 14698373259) (lf 1548349) (lf 123709890928797) (lf 3522863)) (node (lf 1368103) (lf 15638012041) (lf 62129454243913) (lf 3359079)))) (node (node (node (node (lf 1543626759) (lf 3506545) (lf 1543626759) (lf 1543626759)) (lf 1035927981128999046) (lf 7315497035) (lf 1630362445917274154)) (node (node (lf 711647915559436422) (lf 126454307012636) (lf 711647915559436422) (lf 711647915559436422)) (lf 97318524510375) (lf 120410953375891) (lf 133605831098546)) (node (node (lf 118209782145171) (lf 138553901154406) (lf 118209782145171) (lf 118209782145171)) (lf 11437260579666835947558) (lf 123709622509721) (lf 3260675)) (node (lf 121506572181645) (lf 4228341791) (lf 778271) (lf 3178821))) (node (node (node (lf 92918464454791) (lf 3449251) (lf 92918464454791) (lf 92918464454791)) (lf 15637749897) (lf 5436432455) (lf 68726792478797)) (node (node (lf 7674638256168252850316) (lf 138549069316126) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 97318524493969) (lf 14564368595) (lf 134706483601589)) (node (lf 101715094462601) (lf 66524279136309) (lf 1558297154224275530) (lf 3408159)) (node (lf 53328528793629) (lf 6912925767) (lf 1013430876934635680) (lf 3342675))) (node (node (node (lf 1171595) (lf 3539327) (lf 1171595) (lf 1171595)) (lf 129205167055019) (lf 6510223377) (lf 1135037413930401964)) (node (node (lf 10182981059645284720658) (lf 131953878499386) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 100617462112403) (lf 12617996333166656897046) (lf 16712016089)) (node (lf 14698143901) (lf 1116994424494424216) (lf 53332555702301) (lf 3162407)) (node (lf 88521223381137) (lf 7047094345) (lf 1612345848116068390) (lf 3318163))) (node (node (node (lf 2080514063) (lf 102264782405656) (lf 2080514063) (lf 2080514063)) (lf 12684992683) (lf 50033618231379) (lf 64329148555347)) (node (node (lf 47832446984211) (lf 138552827412566) (lf 47832446984211) (lf 47832446984211)) (lf 7852236853) (lf 48934106603545) (lf 16980353213)) (node (lf 981886983952629898) (lf 68723570860077) (lf 139103053652125) (lf 3309875)) (node (lf 30239724199943) (lf 7181279307) (lf 66528037642313) (lf 3506535)))) (node (node (node (node (lf 9597689991) (lf 3424627) (lf 9597689991) (lf 9597689991)) (lf 3825606697) (lf 7315628109) (lf 130307900137643)) (node (node (lf 783713206178758790) (lf 138548935098396) (lf 783713206178758790) (lf 783713206178758790)) (lf 96768768688294) (lf 1089988771796639890) (lf 66528306159669)) (node (node (lf 118209782145159) (lf 136355548954736) (lf 118209782145159) (lf 118209782145159)) (lf 11437260579116744491030) (lf 123709622493337) (lf 3416479)) (node (lf 34636696838159) (lf 11732412989545260630046) (lf 53332555735073) (lf 3293509))) (node (node (node (lf 92919001391241) (lf 3219847) (lf 92919001391241) (lf 92919001391241)) (lf 58827831877675) (lf 1504253957957566534) (lf 68726792233005)) (node (node (lf 1543675923) (lf 117659958689846) (lf 1543675923) (lf 1543675923)) (lf 132503030800529) (lf 14832836821) (lf 2039929)) (node (lf 119307817394313) (lf 11511308765289616048152) (lf 120960977617098) (lf 3522847)) (node (lf 18143888220177) (lf 12027736550504451858438) (lf 194621209362531) (lf 3473751))) (node (node (node (lf 1663115) (lf 100065222246416) (lf 1663115) (lf 1663115)) (lf 1053937981860438154) (lf 62128917192777) (lf 1657386792527921232)) (node (node (lf 117108525703317) (lf 1785946) (lf 117108525703317) (lf 117108525703317)) (lf 133603213631667) (lf 119311441748119) (lf 1121530463204868280)) (node (lf 14698127499) (lf 11584834534455804051498) (lf 105181121517887267174711324) (lf 3244331)) (node (lf 1008894837821505688) (lf 14564270279) (lf 128108608413863) (lf 3473761))) (node (node (node (lf 3154239499) (lf 123155503644696) (lf 3154239499) (lf 3154239499)) (lf 11879686285) (lf 63228026216531) (lf 1666395641519816754)) (node (node (lf 47832446984199) (lf 131956025983066) (lf 47832446984199) (lf 47832446984199)) (lf 16443154611) (lf 66526426882121) (lf 25636356158)) (node (lf 51131384602653) (lf 103916399665309) (lf 9298167940976811278492) (lf 3522871)) (node (lf 10847144912192706764806) (lf 7181262859) (lf 132506789404873) (lf 3391851)))) (node (node (node (node (lf 10134610055) (lf 3178869) (lf 10134610055) (lf 10134610055)) (lf 12416524455) (lf 13758980237) (lf 1062978719843958954)) (node (node (lf 44533509529617) (lf 117658348077086) (lf 44533509529617) (lf 44533509529617)) (lf 1450033) (lf 5973385299) (lf 68727597867061)) (node (lf 1253401) (lf 100617327796375) (lf 9150593986187843240136) (lf 3547567)) (node (lf 86441664369572614550765582) (lf 1679561) (lf 12986944728738600452128) (lf 3342667))) (node (node (node (lf 900812294652559497) (lf 3441021) (lf 900812294652559497) (lf 900812294652559497)) (lf 10994520702001000833034) (lf 1712209) (lf 132507057873101)) (node (node (lf 1220755) (lf 128655075131446) (lf 1220755) (lf 1220755)) (lf 32439284441139) (lf 16443416725) (lf 66527500640313)) (node (lf 7969714099905612644488) (lf 136901614297257) (lf 68725987057755) (lf 3277089)) (node (lf 10625473221738958618640) (lf 126458200129735) (lf 16242229475) (lf 3359067))) (node (node (node (lf 95118293082253) (lf 126453501706256) (lf 95118293082253) (lf 95118293082253)) (lf 4094009387) (lf 123709085524113) (lf 132507057856689)) (node (node (lf 17044108140563) (lf 1966192) (lf 17044108140563) (lf 17044108140563)) (lf 1089971177462849682) (lf 972895731106496662) (lf 68727329235005)) (node (lf 12550660235) (lf 12685107379) (lf 123709890977949) (lf 3359023)) (node (lf 1417385) (lf 15638077641) (lf 127558852591782) (lf 3162467))) (node (node (node (lf 3154370575) (lf 138548666662936) (lf 3154370575) (lf 3154370575)) (lf 8707709976289488486540) (lf 12470512453668972429395) (lf 134706483716275)) (node (node (lf 87421443301511) (lf 128657893703776) (lf 87421443301511) (lf 87421443301511)) (lf 12685058197) (lf 66526963769417) (lf 2040049)) (node (lf 10478164998020239958028) (lf 139100906021021) (lf 6510338135) (lf 3391803)) (node (lf 100616656707719) (lf 129206375243915) (lf 1080992019110232232) (lf 3244397))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x22c248fc48d09b9 0x10da490c859054a 0xe92491c44d0b02 0x248432e492587ba) (w 0x1f9e42287e6924f 0x2412396c8450e59 0x21ea494c8fd0bca 0x24ae48b89010a02)) (q (w 0x2022496c82f1059 0x1974497c82d105e 0x24ce2dd85da9263 0x1d7a49ac5130749) (w 0x20bc3ea4937908a 0x24ee2d08939905a 0x1794360493d8d8a 0x250639687d0927f))) (q (q (w 0x210c37b4943833e 0x211441449458e42 0x252642287d0928f 0x1f444a5c8451085) (w 0x253e2d0894d8dee 0x1fb24a8c8450ef9 0x254e2e887ed8e36 0x1bdc4a5c94b1051)) (q (w 0x251e4a3877092ab 0x180a4abc32d0649 0x211440249598446 0xc924aec84312b7) (w 0x1cda4afc0fb05b2 0x209c3ff49618e3e 0x18ee1ce863b0f26 0xa1a3ffc24f0539)))) (q (q (q (w 0x24c449f496383e2 0x259616b83249263 0xd9249bc9371009 0x213437b496785ae) (w 0x1bdc38f884e92d3 0x203439947378e6e 0x30c0d3496b8ec6 0x17440f3832a92db)) (q (w 0x11640de85a092df 0x25ce1c688b092e3 0x22d44bac3931139 0x1384084810312ef) (w 0x13cc28088d510e2 0x41c272497989d2 0x140446a887112f7 0x239a4bec4e909e6))) (q (q (w 0x249a4bfc57d0afe 0x8ec14449278bca 0x15040e188889303 0x13cc28088e710e6) (w 0x260e0d485a10b3e 0x2a4c2c2070bbd 0x7340d3498785b6 0x1d0c41a876c9313)) (q (w 0x1ad2165c1dd0596 0xdac371476d85fa 0x17c432c498b8d3e 0x6c01e498d8546) (w 0xf541ee84e4931f 0x1b1c49786589323 0x6724c9c6290bca 0xbc416e496b92d6))))) (q (q (q (q (w 0x265e0e888d8932b 0x235c46c855d11c9 0x266e10285dc9333 0x22c445a88db0bea) (w 0x1f4a2fac8e311be 0x69a4cec83b107a 0x22c005499f8206 0x268e39088389343)) (q (w 0x1f624d2c33d0279 0x20343d349a78fb6 0x1ea63ed87a88f4f 0x1c643b947658eca) (w 0x26a64a0859e8ee7 0x54c4d5c1570015 0x1efe42287be935b 0x1c743c249af8fa2))) (q (q (w 0x26ce41e877e9363 0x23224d8c9b10f8d 0x55400549b5935a 0x26d44dcc151136f) (w 0x26ee3df8838936b 0x5244dec14b0015 0xe7438a8798937f 0x212437b49c18e9a)) (q (w 0x24d628489349093 0x5b24e1c71b0ec5 0x2a0b6c16f0012 0x27160ae816f82c2) (w 0x1dd23b8c8450ee1 0x1dd639a83150e3a 0x1cc43dac82f0f69 0x1ec24e4c4d1138f)))) (q (q (q (w 0x273641489cb908a 0x204632e871f1021 0x212a4e7c38f1139 0x1d8e37b8763101a) (w 0x1c7c3b349d18516 0x27563da87a493a7 0xcaa4ebc2450531 0x13cc46149d9840a)) (q (w 0x1f424edc8bb116e 0x20f441d49dd9396 0x1c7638e873493bf 0x14ac005816111ad) (w 0x1d1239ac46d0196 0x27860ee8779106e 0xe724f1c9c90331 0x1c543a649e58f1e))) (q (q (w 0x13c14e471583ba 0x32418c800b0e9b 0x13424f3c24306ca 0x57c00549e98f62) (w 0x27ae463815b118e 0x231c4f6c15b0015 0x27c602a836493df 0x13824f9c24d0015)) (q (w 0x57c4f649f5891e 0x27e6127829693ef 0x18824fdc3911161 0x1a9c34349fd849e) (w 0x27fe2dd861c8d4f 0x1e82500c57f0b3d 0x28163e88a03908a 0x20f43e04a078876)))))) (q (q (q (q (q (w 0x14ac505c7b31413 0x283e2dd868e941b 0x1cca508c7eb0b9d 0x1c645084a138f4e) (w 0x7f42fc85de9423 0x27264e4819e942b 0x1e9250bc55b02d9 0x8142ef4a19905e)) (q (w 0x2876102829c9437 0x1c0c47185e511bd 0x11dc4704a1f8e02 0xe544584a2191ae) (w 0x17942e74a23913a 0x22ac2d988a6944b 0x28a62d988fe944f 0x1382515c2f501b5))) (q (q (w 0x28be2848a2d8912 0x67a426c7db1099 0xb541924a318e6e 0x202a51ac0fb1467) (w 0x202e32e871b8e36 0x28de02b86210b81 0x2234483854711e1 0x9bc13d86209473)) (q (w 0x28f621186509477 0xd6a497c92f0d8d 0xd2a51fc3710476 0x205a1a5c34d03c2) (w 0x1e063c0834d905e 0x205e02680510151 0xd22520c8451025 0x204a521c1df03c6)))) (q (q (q (w 0x8b41f448139346 0x291641486c69347 0x20b43728719107d 0x291e086800a907f) (w 0x277c4154a498226 0x293641a87069497 0x293e0ee80030e86 0x1b12528c6950d89)) (q (w 0x1a4c4564a538a02 0x295e41e881494ab 0x174252cc23b0519 0x20f43f44a5b83ce) (w 0x61409e4815902a 0x295652a88ae94bb 0x1c1e38487070005 0x1b1a384c6930cf1))) (q (q (w 0x9624a3c315128e 0xe9c26f4a5f84da 0x1c7e38f878694c3 0x17423c3c33314a5) (w 0x254441c4a5383e2 0x15402b862494c7 0x144029862494cb 0x168c49c86c694cf)) (q (w 0x29a62f286c68b47 0x19744adc95b0f41 0x29b6119829c94d7 0x1972537c0290535) (w 0x160446c492f925e 0x1fee40687fa94e3 0x9d414c47838f06 0x87414c4a7384de))))) (q (q (q (q (w 0x29de11d860e94eb 0x1e0e307878306b5 0xd5a3fbc83d0fed 0x24dc1444a798e3e) (w 0x1eae41a87aa926f 0x17942d14a7b8f1e 0x1a4436245a388b2 0x1e7641a879c94fb)) (q (w 0x29fe1ed83d90461 0x5ba540c6290dcd 0x238a541c5370196 0x162c46a4a858666) (w 0x2a261eb83c2950f 0x814545c4e709c2 0x2a3e4e288d6951b 0x139c2c3853511ad))) (q (q (w 0x23642d581a69523 0x13942c78581113a 0x2a1c01080250052 0x2a56314865a9527) (w 0x2a4c2c789c51139 0x1faa549c58711ae 0x156c1d2482f905e 0x2a661b88886952f)) (q (w 0x139a54dc0550531 0xe9254ec0250052 0x16cc4a94a9f896e 0x2a8e2c388d69543) (w 0x83a552c6fd11c9 0xf5c2704aa794ea 0x2aae0ae88d69553 0xaea556c58f1139)))) (q (q (q (w 0x139c46a4aaf83c6 0x141428583a49563 0xccc19488b49567 0x32c0b84ab5865a) (w 0x16ac29a84e0956f 0x236446b88d5034e 0x16042c3858b113a 0xaf41954ab98b1e)) (q (w 0x2af60ef834e9577 0x2a462c58a9111a9 0x2ae454880231389 0x161c46b858f113a) (w 0x2ae655984e49523 0x189c55fc62111b9 0xa2437182330476 0x20ec458892106e2))) (q (q (w 0x23446388870ebe 0x1c8438b8067010a 0x69c5418163029e 0x1b1444e88291056) (w 0x237c47286930b1e 0x1c0c37e85ab156a 0x143c286887111c6 0x123447084e509d2)) (q (w 0x139c5488a930dea 0x1c5e5518a71150e 0x2ae23afc4b10749 0x161c46c88d70ab6) (w 0x1c5e54387170b02 0x249a415ca910a6d 0x1df4404835b14da 0x20a441687210e32))))))) (q (q (q (q (q (q (w 0x2ad422883710d86 0x239442c88710d26 0x287c0e588e311be 0x1c0438186fd1312) (w 0x135424685af11c2 0x8c54986f51056 0x53c4438163118e 0x22744e283bd11b6)) (q (w 0x235438b88d70b1e 0x156454b47198b16 0x27141dd87190e43 0x163c2c5889d11aa) (w 0x238a38cc8d70e2e 0x161c38c477d8e02 0x202627d86c48e33 0x271401185ad034d))) (q (q (w 0x161c46b87170e32 0x23722d6ca71155a 0x1c6646d87178b66 0x2274415c1611491) (w 0x20122d6c5ad0b1e 0x94414e47718ee2 0x16b62d68aa2905b 0x2a1a493c7fb0c1d)) (q (w 0x20443b345ad8b5a 0x204610f820c8ecf 0x29c61958a6d864a 0x2a1e0858a838192) (w 0xe740018a4d0f1d 0xafc1618a4e8f1f 0x2a4618086b4949b 0x32c00546f18de2)))) (q (q (q (w 0x2a8e16b832a9527 0xf024e0c9c103b9 0xe8c2bb4aad87ae 0x11642d045758aea) (w 0x2ad63ed880e8aef 0x25ea55cc48d09c1 0x12f4342497b926a 0x2aa655484e69583)) (q (w 0x2b0e21084290159 0x43c562c1170015 0x2b2616b868e958f 0xc92565c5d90b7d) (w 0x20f43974acd859e 0x1bdc4a586c4959f 0x1672568c6931297 0x28244234ad3929a))) (q (q (w 0x2b5e37b852715ab 0x1e3a56cc57d0a7e 0x138256dc3ed07ea 0x15c2024add8a1a) (w 0x1a0435844058a6e 0x13642604adf85ee 0x18a430544d989b6 0x741ed803c95c3)) (q (w 0x1682572c22b15c7 0x66a4eec4d113ba 0x2b3c3e04ae7871e 0x11e4237878e8f83) (w 0x146c28b83a4959f 0x2bae1f9852c95d3 0x2bb6005824503c9 0x2bbe17b830106c9))))) (q (q (q (q (w 0x113c0ce89410b41 0x24ec363494180de 0x25b249dc5e50a02 0x12142014af1838a) (w 0x5c01e4af3874a 0x14b257ac0b3015e 0x29d414e4af78a7e 0x2be637e838894eb)) (q (w 0x2bee29589af0b39 0x1f1c33a87db1035 0x2bfe321861a95fb 0x1f62580c1c9034d) (w 0xb5c3434ab5956a 0x179c22b86569607 0x2c1e226859e960b 0x271e26789c7033d))) (q (q (w 0x1772584c44d0cad 0x1682585c2010bf2 0x14042ce4b0d888e 0x2c4610e820c961f) (w 0x2c4e3f185b90b95 0x213637b884d0f71 0x1cdc5734b1589a2 0x2c6642386f6962f)) (q (w 0x27a258dc55115a5 0xcf419449e9908a 0x14fc5694b1d83fe 0x20ec41e8846963f) (w 0x211e370883b8dee 0x1b8a3ccc7990739 0x25242cd4b219072 0x1f6c3dc48439086)))) (q (q (q (w 0x3d41c98b148f73 0x2c5612989869293 0x1bdc1ae871f109d 0x2c961e184dc9647) (w 0x1dda593c8390dc1 0xc4442787778f1a 0x3a41998b298dee 0x137401384e09657)) (q (w 0x1f6c42086e6965b 0x2cbe2ce88418fb2 0xc5a598c37106b1 0x2cb45924b338eee) (w 0xa40138328964b 0x25564aa893e966b 0xc8c19280250419 0x2ce64d7859e966f))) (q (q (w 0x66a59dc3af0999 0x257437b4b3d81ea 0x2cfe2f285ca92bb 0xc925a0c2250651) (w 0xfac3124b43818e 0x2d1e10085dc968b 0xb443434b498bfa 0x1e4c1ce4b4b8d52)) (q (w 0x177401483c08f27 0x17825a7c5db169b 0x2c624acc5db12b2 0xd6c3bfc77f107a) (w 0x2d462868b24907b 0x2aa366c6cd0649 0x156c29b4b53805a 0x1f3c589455b87f6)))))) (q (q (q (q (q (w 0xc56787110bce 0x13441fa8479001e 0x1ec4491843b099a 0x1f6c42287ef0f42) (w 0x15fc2cd87d90fa2 0x17fa3d0c44d075e 0x16c42e545ff8446 0x139c08485208f63)) (q (w 0x1e5c1ce47d989ba 0x21162d886848f2f 0x1a1434782f70d69 0x2d56133863a9627) (w 0x1bda5abc1af0b39 0x28142cf48439086 0x2b6a5acc06f0872 0xe725adc47908de))) (q (q (w 0x281c2d04a7b94f6 0x1f1e3ed87c6940f 0xc42425c84b0ded 0x35c2604b5d81ea) (w 0x2d7e2828b248983 0x187430d80590805 0x1dfe3bf835896c3 0x14aa3f5ca190fd5)) (q (w 0x10da50cc6f715aa 0xebc4914ad5875e 0x2d96062800a96c7 0x1bc0ce4b6789c2) (w 0x263e110898e96d3 0x1bc2515c0c11455 0x3f451746f1897a 0x2dae2c48ae6945f)))) (q (q (q (w 0x2c72416c08b1059 0x15f457b4b1d820a 0x2cf61c98b3c95ef 0x25da4bfc97f1305) (w 0x15a450b498393d6 0x27762bf89dc942f 0x2c7a4a0c58f1281 0x15f457d4b1f8afa)) (q (w 0x1cd62d6873495f7 0xa388c7110005 0x1c2c00147138e26 0x1c3638680028e17) (w 0x772001c70f0005 0x1d140ee470f8e86 0x1d163a381dc8e87 0x7723a3c74903b9))) (q (q (w 0x1d7413541dd8e96 0xe5e3c4839684d7 0xe723a4c7910739 0x213c37b439d8f2a) (w 0x9ae406826a8def 0x1c92394c7db0e51 0x1e3439547258f1a 0x1d2e41a87de8e57)) (q (w 0x1d3a3aec8350f35 0x20d43aa474f906a 0xe5e41a83968eab 0x1d0a385c8370e15) (w 0x20dc3a44743906e 0x1c36413870c8e93 0x1e4a3a2c8270e89 0x200c3f04789904e))))) (q (q (q (q (w 0xe40180028f1b 0xe723a3c8030e8d 0x1f3c3a0439d9006 0x1e463e787ac8e83) (w 0x1e5a388c7cf0e21 0x1e2c3a947938f9e 0x1d6e3c5875a8ea7 0x2b7a389c78b0e25)) (q (w 0x163459e478b8966 0x1e5e1c68a3e8f2b 0x25023cdc055146d 0x16344a447ad836a) (w 0x1f6e36d86568f9f 0x1f7e27b84ed0f25 0x1f8658c8a090a5d 0x1e8a401c3f315a9))) (q (q (w 0xc6c4ca480d9412 0x20d600d820c904f 0x14ba41bc0210655 0x282458c484f87e6) (w 0x25261f98ad69283 0x27024cac3cd1381 0xcaa51bc5eb0bda 0x31c5384a3f9022)) (q (w 0x257432d4ad5800e 0x2b7e4ea843c95af 0x1a3a560c4b11581 0x67259ec6870966) (w 0x26ec2964b6d9426 0xdc42a386e716df 0xec41d4878e96e3 0x2dd6085800a96e7)))) (q (q (q (w 0x257432b4b778222 0x2dee2a38aea96f3 0x2baa422c46d1089 0x31c24a4b7d9282) (w 0x2e06066849496ff 0x1f925c1c2090651 0x11b43444b858e26 0x178c0f385de970f)) (q (w 0x1cdc0cd4b89874e 0x2db65b684389717 0x2db25c6c00702e1 0x6c45b6c06f08a2) (w 0xb640858324971f 0x2b5e3148ad69723 0x139a5c9c10909c1 0xef42734b958922))) (q (q (w 0x2e6623e8ada972f 0x1fa25cdc80d0a4d 0x26ec2954b9d93be 0x14ac50584ce973f) (w 0x11dc27d80e71743 0x206c3e3852a9747 0x2e9e3e387ee974b 0x2e7e1b88b9f0dc9)) (q (w 0x14aa5d4c7a70879 0x2eae3728b310ce2 0x2eb632b895b086d 0x18945d7c2730ca1) (w 0x2ece07484ce9763 0x1b125dac0210015 0xea456d483f907e 0x1fca5dcc3b1176f)))))))) (q (q (q (q (q (q (q (w 0x6c44e347f38f26 0x20024e3c4fb01ce 0x18e613486390f26 0x69a400cb850b69) (w 0x1bc4f14bbb810a 0x30c00549e3875e 0x267e0e5899e977b 0x69a5cfc547173d)) (q (w 0x18cc4e04bbf81ba 0x18a432b4bc18c6a 0x2f1623684e09787 0x14aa5d5c5471755) (w 0x33456a4bc78a8e 0x2f261a687c295ab 0x36257ecafd0a4d 0x139a06cc191017e))) (q (q (w 0x4c1db4bcb8046 0x210e2268842876f 0xe925e6c10309c1 0x149a5e7c56d0ade) (w 0x121c2604bd188da 0x85c3614bd38d56 0x1b825eac5f10cba 0x31c24c4bd78c52)) (q (w 0x176a5ecc4e509ba 0x19da5edc3b90bee 0x11b42954bdd8b62 0x2f861dc85da97bf) (w 0x13925edc5bb17b5 0x1e443f14be38206 0x10da3c8c5b70902 0x2c4a1dbc439076e)))) (q (q (q (w 0x16ec30d4be58b76 0x1b1c17686a297cf 0x1aac243868497d3 0x2fa65f486c097d7) (w 0x1a1a5f6c10909c9 0x103421b4bef8d5a 0x3c3894bf18822 0x2fce21d8437008e)) (q (w 0x133426880bb0905 0x120c5f987ae97eb 0x2fde26684d10176 0x2f72164c3090591) (w 0x54c0054bdd857a 0x1e243e5855697f3 0x18fc1fd861a8aaf 0x10dc02383f88f13))) (q (q (w 0x107c05547cb8876 0x2e5e08b8b96883f 0x2d525fdc48f0015 0x179432b865d082e) (w 0x2ff61d384e496ab 0x2ffe20b840d0c15 0x13723fac7150fe9 0x26742ce4c018772)) (q (w 0x2b045894c038dca 0x2f5e3498bd6980b 0x1892603c0370461 0x1772604c40100aa) (w 0x2d82605c5e107b2 0x30362dd8be70836 0x1392607c3bd09c9 0x26a40cd4c118776))))) (q (q (q (q (w 0x304e15e83109353 0x305635682d30d0d 0x156c24bc0cb092d 0x3241924c178746) (w 0x306e41d86e49833 0x2b6a5e8c3eb17a1 0x11b42664c1d81e6 0x30861258650983f)) (q (w 0x186a1efc3df0b5d 0x195a610c6251842 0x30962218c238c66 0x309e1d083b917b1) (w 0xc8a614c0dd1789 0xdf40f24c2b85ae 0x284e5098438985b 0x30be2b185610749))) (q (q (w 0x186c3128427175d 0x1d143ab8240975f 0x30c60898c0e8eaf 0x167a619c11309c9) (w 0x30de2268c35929a 0x1e763e5879d13c9 0x167a3f9c7f30be5 0x21062a883711082)) (q (w 0x17742ed80290415 0xca417882e09873 0x4441048c3b8656 0x11ec07684d2987b) (w 0x144428383a4987f 0x144602a82548a0f 0x310630d86250c8e 0x303a5f0c5fb17c1)))) (q (q (q (w 0x13ac2cd4c43822e 0xf5c5a74c458a92 0x10844924c478bb6 0x125c29b4925896e) (w 0x2bfe1fd8afe892f 0xb7e1b280c905bd 0x31260d980e713b9 0x1d403d87130f3d)) (q (w 0xebc61f843b0f96 0x21241a686749897 0x313e2f185da989b 0x512628c2d50655) (w 0x11cc5cc4c53806e 0x16744d7852c9733 0x2cee23b8b3a98ab 0x1b34343484d909a))) (q (q (w 0x315e249868e8d9b 0x2e0a62cc0e50335 0x11345e14b83820a 0x1aa4169868898b7) (w 0x317e02f80a898bb 0x2e063428b810d0d 0x2f8259bc2d7166d 0xdc45d54be18b76)) (q (w 0x28b60868a2c9757 0x1da2630c27304a9 0xba435247698e86 0x2eca174c6750cf6) (w 0x1a4c37246a589ea 0x24e649c859c9767 0x15ca631c46d09cd 0x7b42e64c658742)))))) (q (q (q (q (q (w 0x3d40cf4c678bda 0x31ae1d385ca98d3 0x31b63c988230d41 0x14b2637c5e30bbd) (w 0x1382638c9690f8e 0x1382639c491021e 0xe8c28f4c758922 0xf8c28f4c77873e)) (q (w 0x1d7e20d875e8a3f 0x208a63cc3a709a1 0x13cc2d04c7b8f26 0x31fe257849898fb) (w 0x32062ed83e312b1 0x197240dc7b91035 0x2ad622c8577156a 0x2f8a641c477099d))) (q (q (w 0x11dc2664c85926a 0x32262f2865c990f 0x200a4d8c9b106b5 0x2102645c3f31736) (w 0x15445974c8d88b2 0x323e08081a6965f 0x1732498c5e51261 0x1972648c1e70b62)) (q (w 0x1a4c41f4c93889a 0xf8c1148602907f 0x1a7c34e8bc0992b 0x25662dd8958992f) (w 0x1ba435a81e30ca1 0x94063800a8dd3 0xa6c10385bc9933 0x198c14c4c9b849e)))) (q (q (q (w 0x5240054c9d8c42 0x328628784e4993f 0x2a651c2810121 0x16ec3124ca580aa) (w 0x32a61b886e6994f 0x2f02655c44f0b3d 0x792656c5ef0be2 0x1b92657c37b06ee)) (q (w 0x26bc2944cb185da 0xe92659c59f0a53 0x2bea65ac5690ace 0x12bc3424cb78a82) (w 0x21c14d4cb98972 0x32f615982989977 0xa6265fc5bb1971 0x12bc24a4cc1855a))) (q (q (w 0x321c23b8a0c9987 0x2b2e3368aca941b 0xa7254bc4b7152d 0x14da52fc29b14be) (w 0x39c4e44cc58196 0x331e159829a9393 0x2dfa664c1fd0bb9 0xfcc3094b7f895e)) (q (w 0x33364e58a449997 0x2cea294c5290b39 0x133256fc3af15be 0x100a505c52f1416) (w 0x333e312861d083a 0x2fa2668ca050871 0x2fc0c84c7b98f6 0x2f9c2dd8bb099a7))))) (q (q (q (q (w 0x311c1f183a49763 0x1a1a623c5bb197e 0x1b8266ac2d30d52 0x8c2724cd78d72) (w 0x21145704cd9834e 0x336e0fe8296908b 0x67266ec0c906c9 0x8ac01f4cdf8b12)) (q (w 0x20bc2e64ce18276 0x174440a867499c7 0x137464c84e4902b 0x178c0f3894699cb) (w 0xa224a3c5db0bc2 0x1d9c1454ce793a6 0x2a5411d89368ecf 0x33a663f84e4926f))) (q (q (w 0x1a3c34282f705b9 0x33b61a081da99d7 0xa74677c05514bd 0x33ce31886e299e3) (w 0x1a3a67ac48f1515 0xbdc3474cf7891a 0x1a3a67cc48d0d0a 0x33ee2468cf905ba)) (q (w 0x82a67ec2050651 0x82e2ed85e10446 0x206267fc113034d 0x318430d480b9016) (w 0x291c4394c618c4a 0x34061dc83a4948f 0xc92681c46d0cf5 0x8340f0821f05c2)))) (q (q (q (w 0x2e743724d059876 0x1a242d886910ba2 0x1e0433c4b9d8d1e 0xfac31386208f03) (w 0x342652b86789a0f 0xc3a685c9d3050d 0x8c5444d0d858a 0x30ea687c4e709c2)) (q (w 0x2ff2688cd050042 0x8c2f04bfd89d2 0xee42724d138042 0x345e01385e09a2b) (w 0xca4191811116c9 0x292e52586e29a33 0xd5a063c0c70d11 0x346e1c582bf06d6))) (q (q (w 0x2aea68ec69311f5 0x16cc33b4abb83ce 0x187420e86249a3f 0x1c403f8854883b) (w 0x348e1d7843a9a43 0x22d2692c4510cb9 0x1fc51849fb93f6 0x34a658f88d69a4f)) (q (w 0x1682695c45110b9 0x133a668c44d19a2 0x6d442c4d2d81ea 0x1672697c8d9113a) (w 0x190430e4d318aa2 0x34d602b84029a67 0x34de0d480b31a5d 0x34d269cc44d0871))))))) (q (q (q (q (q (q (w 0xd8c20e86250a6a 0x29e653c86f69a77 0x14b269ec07f1139 0x2ce637a85411672) (w 0x34fe11f87110eb1 0x3fc6a0c08d034d 0x14b440684389a87 0x13cc57d4d458dea)) (q (w 0x3526027808e9a8f 0xa6414b804f1769 0x352e1f98b38976b 0x22926a6ccdd1769) (w 0x12c424c4d4f875e 0xdf44f345338a66 0xfcc5b78a809aa3 0x292c3614d538dea))) (q (q (w 0x355612181e49497 0x9e433b861d0e2d 0x20a45208bb50b7e 0xaf42e185e50d86) (w 0xb5c4708cdd03ca 0x202a38bcd5506ca 0x177c22886770bc6 0x344c01188590b62)) (q (w 0x3544405c29f0556 0x1c5c46d8bb5053a 0xaf41a088e3065a 0x238466e81e50632) (w 0xcf46aa836505ae 0x273c4638a230672 0x25e46684d5792ee 0x27f446c8d2f07d6)))) (q (q (q (w 0x1bcc2e086fd0a66 0x9e415580671a26 0x1bd45da829d1aa2 0xc6416b8cdd1446) (w 0x25dc4e788c706ca 0x34bc4bc85a299a3 0x1bf429c853311b2 0x9e415586f310b2)) (q (w 0x334446d82971446 0xc640f28d570d22 0xcb41b28cdd05ae 0xcf46aa834111c6) (w 0x231c51189770672 0xab45da45a3939e 0x168c66e88df19a3 0x273c4638d5506fa))) (q (q (w 0xce419e81e51446 0x202c4f345a392ee 0x1c5c46d8bb5053a 0x23843498cd111be) (w 0xd9415e82d70632 0x35541a088e3065a 0x79451189cf118e 0x23944bb8339067a)) (q (w 0x41419547178b46 0xe9c558480b8406 0x1f9c5e385d108ee 0x1c5a6a8c6f50f7e) (w 0x273c4638d5519ba 0x25dc19c833d1446 0x18a42f28a4a8e2f 0x1f444bc8b569497))))) (q (q (q (q (w 0x235c6a888d90a8e 0x33440b280cb0e06 0x1a4c2d98a4b11be 0x2d5e46d88e30dea) (w 0x35463438b3d0ed9 0x16f45ab8d5791c2 0x2d5e472832d0c0a 0x151c3488b6f0dc9)) (q (w 0x59406588d70d12 0x18745da83eb0b7e 0xc645ab88dd13fa 0x1bd40f38205063a) (w 0x9ec443829711ca 0x1c5c1b3827506f6 0x231c6aa81e50b46 0xce41a0833d113a))) (q (q (w 0x168e4e78a2312ee 0x22c238bc08d0015 0x231c1c68b57852e 0x2eca5b7c1011546) (w 0xaf42a886771026 0x221c381832b11b2 0x22c41c688c706f6 0x16cc52588df052e)) (q (w 0x236c5b788e10d26 0x9bc08088e306ce 0x25f2409c1e504ea 0x1544005883f0052) (w 0xdec443815b02be 0x5245da483f86ce 0x231c1c3838d1162 0x237c38188d9107e)))) (q (q (q (w 0x236c36c86931496 0x9d413788e306ce 0xc646a888e103ca 0x168c196833d1026) (w 0xbe430285bd0db2 0xa6c04689ee870f 0xe14409c297049a 0x290c1c58225043e)) (q (w 0xe1c4fd88b50692 0xe1e17c86d90b46 0xa5a41fc08d14e5 0x9bc13a883f041e) (w 0xd041a289fb03ca 0xe1e2d182f9070e 0x22c0468cdd0015 0x231c4fd8d55053a))) (q (q (w 0x168a41fc8b50716 0xe2c46389fb1026 0x235a409c225116a 0x13a409f497d87e6) (w 0xaec4c981c9005a 0x264e07f829f11be 0x2dbe2d180ff034d 0x35661f9844f1671)) (q (w 0x2dbc0d481cb11b2 0x58c0a688d7110e 0x238c4c982b310b2 0xcb446d81e305f6) (w 0x204c41f83430536 0xe2c46385a3070e 0x93400589fb116a 0x22d41c588c7053a)))))) (q (q (q (q (q (w 0x22c38b438793f6 0x168c4fd83871027 0x22d41c588c702b6 0x1c0c46c43878b46) (w 0x2f3446a84f3107f 0x1b142f284e911be 0x19dc52088290d86 0x33447086930b66)) (q (w 0x168c19682bd05b2 0xe1c1a088e311b6 0xe1c2d181010656 0x11dc3498b9e9327) (w 0x4041954b6f91c2 0xa6c1228716973f 0x2e9238bc2ad052e 0x235c44386790a8e))) (q (q (w 0x2a8c0b1814d11c2 0x18a45934ba58dea 0x14fc29588df0f7e 0x123445888d70e2e) (w 0x2e944638c3b071a 0x13cc46a8bcd08da 0x2c9e08086f509d2 0x69c52581c31531)) (q (w 0x22c438b881311be 0x347c4704a4b871a 0x290452588c71546 0x40459386c51052) (w 0x221c64688589497 0x18a40d481c30392 0x1c5c40988df034e 0x2a8c463838d1162)))) (q (q (q (w 0x1bd4525869311c2 0x2f2429647178202 0x16cc1f985470cee 0x238446b88870d26) (w 0x231c5518163029a 0x1bd440988b1071a 0x2f3409c81a69497 0x11b423b88d5164f)) (q (w 0x58c5d288e111ae 0x32362d181011546 0x1c5c0d381cb11b1 0x264c5cf82bd1496) (w 0xcf408081e511c6 0xcb41c383390682 0x204a1c3c8db0b46 0x354238bc1a70196))) (q (q (w 0x238435b86d90632 0xbc46a849938d26 0x1a4c47089930692 0x87c30285bd0db2) (w 0x235a4c9c6b7070e 0x221c42c88d91ab2 0x70c0e481cb02c6 0xe2c4638d430352)) (q (w 0x292e4fd88b5041e 0x2e7e1c3821f0b46 0x20561d784771029 0x1fec3818ae111bd) (w 0x19d429f881911b2 0x2f3240cc6f515fa 0x11b42738a9d1512 0x16cc40a88d51032))))) (q (q (q (q (w 0x355c1f981e711b6 0xc642d181010d6e 0x16f44c98387173e 0x1b1240ac6d90c0a) (w 0x80c45848199272 0x231c005838d1273 0x264e0ae816302c2 0x235a544c4f311a9)) (q (w 0x168c5cf88151326 0x6ec6ac4815870e 0x238c1a08a4a9327 0x168c1c3821f102a) (w 0xbc418c8348870f 0xe344634815843e 0x81410488b113ee 0x27ae1c589ea9497))) (q (q (w 0x292c4fd88b5040e 0x2bf61c385a31497 0x22c25cfc973118d 0x231c1c68d1f94be) (w 0x356446b816302c2 0x6a40e488590c0a 0x72c46c81c3110e 0xcac16c85c09ab7)) (q (w 0x22d445888130bc2 0x356a6aec38b071a 0x356e57e85a3034a 0x27da6afcc0b0781) (w 0x2a8c2e085e10046 0x168c1c38afd0c0a 0x27ec0468982870f 0xe1e2d188c7070e)))) (q (q (q (w 0x204c4c1c0c90655 0xe2c1c688b51162 0xe1e2d18afd070e 0x40407c881313f5) (w 0x231a1c3c5a3070e 0x2c14e838b049a 0x3fc07c89fb116a 0x1a4c4704d618202)) (q (w 0xe1c6b081a69ac7 0xe1e2d18afd1ab6 0x1a4c19582bd1919 0xe344638aa311c2) (w 0x27ec1a088e31162 0x1c0c2cd88d895fb 0x1a7446f8a370826 0x1b9c2f286b90d3e))) (q (q (w 0x1f4441c85cd0dca 0x14b43e287bf0fda 0x28ec30e83eb0b62 0xd9c12d88e30dea) (w 0x221c2a388db04f6 0x292c0b1814d11ae 0x2bf40f3831906ca 0x79412583410b46)) (q (w 0xe34463833d0672 0xe1c46e89fb1162 0x2bf601089f68d73 0x8c23684771561) (w 0x58c4fb8ba511ae 0xcac15e8aa311c2 0x2bf455188e10d26 0xd0446388e30d72))))))))) (q (q (q (q (q (q (q (q (w 0x168c45889fb071a 0x2ac62a38aaa8d73 0x23525d2c5bb0bc1 0x1772646c8db075e) (w 0xce445a4d5b8b76 0x358646381e50716 0xa6c1278247044a 0x2ac42964d65853a)) (q (w 0x5743e3888711ae 0x173400587ef0292 0x17942d883eb00ae 0x9e446f861d0c42) (w 0xce410181e5055a 0x79c1c388dd0dea 0x168c52588db043e 0x231a558c6b9051e))) (q (q (w 0xd241c582f906ca 0x1ae41478ab1116a 0x2ac640a88e3043e 0x358612782471ac1) (w 0x236426584591965 0x2a740d481cb11aa 0x1fb418985d11a86 0x14b43e487c50eee)) (q (w 0x221c15e86830a8e 0x16c42df83eb11ae 0x18840b1814d06ca 0x231c46f88590c3a) (w 0x29cc15682ab04f2 0x22d410781e50716 0x1bd455883410686 0x292c46d81e7065a)))) (q (q (q (w 0x87c6b082990b46 0x1ae41c388dd1aca 0xebc5ce8b6e8627 0x1bd42e18d0f11aa) (w 0xcac0f383710a8e 0x236a1c3c38b116a 0x238c19583871496 0x235c1c588b50682)) (q (w 0x32c0ae89ef110e 0x22c40980c90292 0x168c35c8313011a 0x3fc4f588b48627) (w 0xc4e2d183130202 0xd241c3c2f906c9 0xe2c46386f9102a 0x358418988e5116a))) (q (q (w 0x1a2235ccd65043e 0x1a4400589eb8196 0x1f9c41486c300ae 0x17942d885bf0b9a) (w 0x9e446f861d0c42 0x79447188db055a 0xd041018319040a 0x358414c86b90672)) (q (w 0xcb46b281e7043e 0x23642a08d448d73 0x235c46f86fd08a2 0x5240ae86fb110e) (w 0x1bec46f49ef80ce 0x18841f589ee9563 0xcf40f28d610c8a 0x204c18988e50672))))) (q (q (q (q (w 0x168c35c808910b2 0x89410f829693df 0xdf45cec1e516df 0x231c1278cdd05f2) (w 0x204c4f788b50716 0xc4c47285a30d72 0x11dc5cb88d48d73 0x1f0c1a6867b08da)) (q (w 0x16fc1f585410a5a 0x187431088d90b62 0x235c44388e10dfa 0x58c0a682bd05ae) (w 0x19141be836513ee 0xcf446381e50496 0x22c44fd838d0672 0x23942d186f50d72))) (q (q (w 0x7245dd46b98626 0x27bc4c9885893df 0x58c0a688d7110e 0x1bf446c88dd13ee) (w 0xc4c47285a30202 0xe9c2f04cb38d72 0x35863f385cc9a8b 0x19743c982a703b9)) (q (w 0x18343098459081e 0x19ec0e4835510b2 0x13f434b846d0e2e 0x1b1c361897909fe) (w 0x1fdc52b88051052 0x16cc2e687e90fce 0xa9e2f2838d1162 0x13cc1aac4e511a9)))) (q (q (q (w 0x11642e785a1074e 0x20c442c87e7134e 0x6a40e481391052 0x1a3c34887170d86) (w 0x179415388e10d0e 0x79c10288db0b7a 0x237419686f50656 0x238c2d181010d72)) (q (w 0xcf40f2825b0682 0x23641c688b10672 0x239437d88df0dfa 0x204c67841398626) (w 0x1ae409c83190192 0x231c1c688b10b46 0x11dc6a341399966 0xc4e4a987c4854f))) (q (q (w 0x6a435c8d5911b9 0x72c46c81c910b2 0x1ae62d181c3110e 0xa7414d82251aa9) (w 0x32ce1be82de9063 0x27ec2d18d4313ed 0x4e445a838b118e 0x2344fb46b98d72)) (q (w 0x356625884949a8f 0x231c0b186b911ad 0x168c09c88b50716 0xd601a813e8273) (w 0x168e14e824714bd 0x91c35cc6450c39 0xe1e17883869acb 0x359e112821f0529)))))) (q (q (q (q (q (w 0x225e29f8541112d 0x232a6b4c2030539 0x72c0d34d6b93ee 0x35be5cb8d0e9adb) (w 0xa6a593c101164d 0x12340b84d71811a 0x23417081c3164e 0xce4003880b1a86)) (q (w 0x35d65258a709ae7 0x32419582050785 0x32c27384e107ae 0xcac6ba81150016) (w 0x35de08a800b0192 0x23626bac1151ae9 0x6a42748cb70b56 0x35e646b888708da))) (q (q (w 0x2a926bdca1f0b9d 0x1f1c39a8d7d8a8e 0x35ee46b8d7b0fde 0xaac471833b03c9) (w 0x76c65b80ad0a02 0xf0c1ea8d7b11b2 0x35e427283a715ca 0x21c444388d711b6)) (q (w 0x584025814b0272 0x35dc02781a70352 0x2a2c236821f03ce 0x45418c8d75040a) (w 0x2254280886895cb 0x23e428088749aeb 0x2b9414e8b9e90eb 0x2b966bb804f00aa)))) (q (q (q (w 0x281e37a844f140d 0xcaa6bbc6f911c9 0xd3c1018d7985e2 0x2e7a6bdc139173e) (w 0x35c6112821f1ae2 0x4545728d7f9af6 0x2342d181e49b03 0x360419d8b9f0406)) (q (w 0x2b9657280051ae2 0x22d26b8c6ff0575 0x360e4638d818716 0x221646585411109) (w 0x16da465ca030871 0x10da6c2c7150fca 0x12445454d8787e6 0x362e5728d829b13))) (q (q (w 0x36360d3811313ed 0x362c0ad88131b16 0x33a26c8c1a31b1f 0x352a6c9ca9d0052) (w 0x221c46e8d4b889a 0x1bfc46c88df11ae 0x6a41c3824f0e02 0x363c6c5814d02c6)) (q (w 0xa6a1a5c1390696 0xd2c1a38225043e 0xa721a3c8130272 0x80c1a5c32b06c6) (w 0x57c1a3800b1b1f 0x56c6c588131b22 0x18a45d643479b16 0x239446f83f308a2))))) (q (q (q (q (w 0x1f125d6c6f511ae 0x80c1954ba99752 0xac1f28ce09b23 0x113c2d04ce189ca) (w 0x56c4098d8c9b2b 0x236465b88869b1b 0x13a42868d9791ae 0x69c23684e50352)) (q (w 0x2c0108a9d0052 0x57c0b1815b029a 0x362c10f8387069e 0xd1c4fd81150272) (w 0x204042800a9b33 0x367619f81e49b37 0x35ba6cfc22d069d 0x58c005802319d2))) (q (q (w 0x31445518da182be 0xd1c4fd81151b32 0x2eb446e4da39b16 0x34ec37e8703143e) (w 0xcac0b1885911b6 0x2c1de85bf074e 0x4545518c5102be 0x16ac2704bad93f6)) (q (w 0x57c0058ce1175a 0x31446d181a7039a 0xd1c4fd81151b16 0x17ac5cc4bad9b32) (w 0x1efc49686c70a5a 0x1b4c3e887d511c6 0x236c2a08cb70b3a 0x235c46c888711c2)))) (q (q (q (w 0x1bd42708b9709d2 0x338600689fb065a 0x19ec2d9862511b9 0x150429587c3069a) (w 0x236444388e111b6 0x310c2df86f511ae 0xe841d184af15e6 0x2c670846d0932)) (q (w 0x6a40af8163029a 0x362c6288aa3034e 0x4546cc832b057a 0x36845d6834713f6) (w 0x362c6cc8aa318a2 0x2eb61a389fb022a 0xd8c0058a9d0655 0x33860ad811502be))) (q (q (w 0x365a69dc15b1b15 0x69c0d484e90b56 0xcac014802109ca 0x58c0a683630016) (w 0x33842368d3b02be 0x362c4fd8115175a 0x2e6c21e4347868e 0x154447d4b9b8dea)) (q (w 0x2e82445c8971116 0xebc4ee48978dea 0x2eb62d988bc9743 0x2ea637a8ba90a59) (w 0x33864fd8d4310e1 0x25da69dc37906c9 0x27dc4bb4ce199c2 0x93c6674ce199c2))))))) (q (q (q (q (q (q (w 0x1df627d877c999f 0x1a3c4704d8b99c2 0x225c641846d1b2f 0x362c46c4d998dea) (w 0x184c2d88d9909ea 0x1f143e187fb0f6a 0x8cc67086f50a5a 0xfcc4fd829d06c6)) (q (w 0x366637e88d89b17 0x151c2a08da191ca 0x3a40d380251b16 0x23540b188d719c2) (w 0x33864fd88b51b1a 0x23743ff8025034d 0x204c443800b19c2 0x33860af814d13f6))) (q (q (w 0x23825c3c691170d 0xe842bc4d8b8d12 0x1a344704d8d873e 0x237a337c5b10cde) (w 0x56c670468d8e06 0x28e64458a3899c3 0x25da6d1c629114d 0x2cb408c4ce199c2)) (q (w 0x81c14d4da589c2 0x7ec65d4da79a26 0x21c041800a9b53 0x36b604382949b57) (w 0x36be22d845f0749 0x36c600f80250535 0x7926d9c27303c9 0x36de1588db5855a)))) (q (q (q (w 0x7942df82471a65 0x26526dcc2d9059e 0x99410b82eb0822 0x196437186e10cae) (w 0x187402c861a932b 0x11a41cf846a9b77 0xa6c028825888d3 0x36f62f2865888d7)) (q (w 0x10da6dfc039027d 0xb224eac4cd13aa 0x10e2164c2e50172 0x161c1f989690f52) (w 0x5a602b816885cb 0x22826e0c34d0cf5 0x11841d24dc387e6 0x2f6400383c29b8b))) (q (q (w 0x18a45bc4dc78932 0x37261f1860296f3 0x18326e5c6d5045a 0x14fc4504dcd8476) (w 0xf8c1eb89329b9f 0x374e2fe85dc9ba3 0xca26eac6031871 0x1c24a4dd7845a)) (q (w 0x35441924dd98782 0x375e6eb85dc9bb7 0xca26eec32905b9 0xe8c2014ddf8da2) (w 0x18fc2fb83a49bc3 0x379602b81729bc7 0x212a6f3c04d00c9 0x31c24a9c5b312a6))))) (q (q (q (q (w 0x4e40a0438d871a 0x230c27d886c98e3 0x13cc27d88769bd3 0x21f427a89049bd7) (w 0x42c4c1487d9bd6 0x45438b84e09307 0x1a0406682e08e2f 0xebc2e74ded85ee)) (q (w 0x119a6f8c7e71bdf 0x354a6f9c3a10746 0xe841e14d538a8e 0x37de1f989149beb) (w 0x37b62708ded0649 0xa5a6fcc0cb09c1 0x3141704dfb80a2 0x13926fec3290646))) (q (q (w 0xf642ff4dff8786 0xca46f682050dae 0xd1c37f811509ca 0x140427a88e311aa) (w 0x37b6274887111b2 0x173c2a38ba70a55 0x236c4e28a1f11ae 0x79c1028203110e)) (q (w 0xca40e383a708da 0x2b9438b84e509c2 0x238c27d88d5022a 0x1bf438088e510e2) (w 0xd44274889d1bda 0x2e7c6c0838f0dea 0x3044d0471786a2 0x1b5a4d0cc71034e)))) (q (q (q (w 0x25e466888e30bfe 0xe8425a84bf00aa 0x30451581e50016 0x2802060c4e905ea) (w 0xdc422c86e5133a 0x239446f86910aa2 0x238c37c86ff0dae 0xf6c64288d509e6)) (q (w 0x50c01d839f07ce 0x236442c88870182 0x26840d481c90386 0xc940fc82050406) (w 0x13a445a81010652 0xe2c38b8b9f0272 0xf8401d40c186a2 0x31c405f88128717))) (q (q (w 0x72c6c181011ada 0xd4427480c1173e 0x13cc44f40c18e2e 0xe3c060889c87c3) (w 0x12fe084889e8183 0xa6a38bcdfb0535 0x31624bcc2290446 0xc4c297499d8356)) (q (w 0xc4e37a83f30b66 0x23023f9c3a90fe5 0x3540a349a1889a 0x1e6403987129403) (w 0x12ec06a852095cb 0x2a5e2858a96974f 0x14ca26bc4d716fd 0x162429645338196)))))) (q (q (q (q (q (w 0x31662c68d2c96ff 0x27ba638c5851905 0x45c6c849ef81fe 0x2bae2c38aea9907) (w 0x200a5e9c50917a5 0x16245e348038b0e 0x2da62c78b68978f 0x31125bdc58716f5)) (q (w 0x161c59d4c458afe 0x30fe2c68c3e9677 0x2e8a634c58d18d1 0x1c61e4ba38b0a) (w 0x312627a8c48987b 0x34da426c5871099 0x7c6b74d2d8326 0x1fce1d787f29a6f))) (q (q (w 0x271a5b6c58f16d9 0x161450549c78b1a 0x16362c689c89417 0x278a4e4c58b13a9) (w 0x163c3f049d58b16 0x278e2c78c4a8fc3 0x24e04980050129 0x1a9204ac56d17a5)) (q (w 0xe3c66f46a58afe 0x2f4e2c28c86871f 0x34e2625c39318d1 0x16045834c698b02) (w 0x27ae16d89ea960f 0x2522421c5811085 0x163c5c749498b0e 0x28362c28a0c971f)))) (q (q (q (w 0x322a56fc58b15bd 0x146b94c878b16 0x113c038843a9917 0x1a1a69cc57f075e) (w 0x2f2a6b7cb3d0d6a 0x80c61d4bcb803e 0x364601385de9ae7 0x2d326f6c477196d)) (q (w 0x17325a6c9330b76 0x145c64dfb8b66 0x2cbe37a8b2e971b 0x214a700c44f10cd) (w 0xdc45974e03889e 0x1c5c1398258965f 0xfcc5b84e05852e 0xe7c0e4898e96e3))) (q (q (w 0x13432780ad015e 0x22414c827304b2 0x113c42c404d9c0a 0x13621f804d04e7) (w 0xe7c13881c51bcd 0x18041f380b1015a 0x113c42c80890532 0x9c621f820503f2)) (q (w 0x9c414d808904e5 0x2364026866b04e3 0x360437d87030dfe 0xd445cf89cf087e) (w 0x3604138883e809b 0x9c61a88b9f139e 0xa6410182510015 0x2cba139c8130536))))) (q (q (q (q (w 0x2bc44b688870352 0x236422788590112 0x1bec381862711ca 0x9cc21f80c10cd6) (w 0x273c1a88b9f009a 0x1bfc138404d9b02 0x14fc555404d809a 0x273c06086f50b36)) (q (w 0x13341d788da84e3 0xcac1a3820511aa 0x1bd423680cd064a 0x42c1a88b9f0182) (w 0x362a327cd81139e 0xd3c36282fd0d26 0x36e4192832d0272 0x2e7c060820503f2))) (q (q (w 0x36044e7810b06a2 0x358c3624af191c6 0x3464195832d05b2 0x272c496864f15e2) (w 0x239413887d10faa 0x1bfc37d88d911c6 0x42c00480c10e06 0x16e2138cd81139e)) (q (w 0x134138464f8fca 0x19c1f98ade84e3 0x6a429f82a695bf 0x25b446c88e311ca) (w 0x235c38186ff0df6 0x4e437f834e95e3 0x27145784b2f9722 0x9640f18b2f11c2)))) (q (q (q (w 0x2e7c14d829903f2 0x273c004800706a2 0x2aaa578c2711b02 0x2bc413888dd15be) (w 0x1a3a56fc0c1139e 0x11b456f88e105b2 0x10ec3d287b5099a 0x1bd446d85bd075e)) (q (w 0x9c40268d810182 0x302a026caf100ce 0xcac1e082d90b82 0x2bc402682051aba) (w 0x1c1a88b9f0986 0x9c46c089cf0216 0x34640668a8c809b 0x13446a8347064a))) (q (q (w 0x360400380090216 0x1361a88b9f139e 0xa6414d82031949 0x1344098d8104e3) (w 0x1364e78351173e 0xc9400580cd1515 0xebc4874adf868e 0x2cbe179832495e3)) (q (w 0xcaa207c40f0f41 0x1e86409810b05b2 0x16c43454d5d8536 0x20bc26685d108da) (w 0x114421d87a50f6a 0x19c0448859075e 0xd445cf80c10dea 0x16f406582729ac7)))))))) (q (q (q (q (q (q (q (w 0x357410286890d0e 0x916122800a9b73 0x2bb616882d915d9 0x1b2c0f28b910489) (w 0xa645768db90d52 0x9166ae81f90406 0x2b7c3658d6311a9 0x204c0858b9105b2)) (q (w 0x80c46d82450116 0x2e7c6ae81e7040a 0x1341a889cf11be 0x1c0446c42459b02) (w 0x280c3e889711abb 0x21c446a83af0876 0x81409c834711b6 0x30437a832b064a))) (q (q (w 0x3604409810b00ce 0x273c044885908a2 0x18326b1c351173e 0x358a6dcc8e50c52) (w 0x204c02688df0192 0x358e4e78351173e 0xcec6f3c24703c9 0x11dc189832511ba)) (q (w 0x271400588d70192 0x7e40f389cf00aa 0x81446d83af0406 0x381e1a88b9f1b02) (w 0x9cc3db8aa111b9 0x381c06e810b09a2 0x273c06086f5075e 0x79c14c824511c2)))) (q (q (q (w 0x358c14d820511b6 0x9161a88b9f1b02 0x235408a805515bd 0x81414c89cf048a) (w 0x36046b1829b0406 0x235a122c351173e 0x73442c4273829e 0x35fc68c4aa188a2)) (q (w 0x57400582030222 0x2e7c4e78d8102c2 0x32945da4d6386a2 0xca406482031aff) (w 0x9c2703c347064a 0x20a2138c0c91026 0x236c2f286c71be2 0xc940f38a4b065a))) (q (q (w 0x9c447180c10656 0x13446f8e0711aa 0x273c1a88b9f048a 0x6e4443404d9b02) (w 0x9c602a8bb4848b 0x134088810b1afd 0xd445cf89cf1b02 0x17746058602809b)) (q (w 0x178c1d38a1a9be3 0x179466684d09c0f 0x2e82666c6f5075e 0x1de419a4ba1889a) (w 0x42c60c43358e86 0x2a6e0458a9a8ef3 0x139425789c50931 0x81410181151516))))) (q (q (q (q (w 0x382e34185be9c13 0x187430d805904a9 0x17ce3fa85f284ab 0x2a3fac3ad159d) (w 0x3152706cd190406 0x4446bd4c558a82 0x35ee4e78d8106a2 0x2162707c1110015)) (q (w 0x2ddc0d34e1188a2 0x384404488d9039a 0x384e22689731b02 0xf942d786fd1b19) (w 0x216415780ab007a 0x52c025810108a2 0x1421f81a702c2 0x360446c8aa10116))) (q (q (w 0x384c4b9844d009a 0x384e04489889543 0x273a70acb650645 0xb442e04aa19542) (w 0x38661b88bb29c2f 0x386e30e841d0ca1 0x13414f80c11261 0x3044974e1d9542)) (q (w 0x24be550804d053e 0xd4400582030b45 0x273c4b988131b02 0x151c5408abe9c3f) (w 0x15c44388d706e2 0x201c4ef814b02c2 0x9b470f82791aee 0x8946c0833b03ca)))) (q (q (q (w 0x1882710c9cf009a 0x239454a88dd00ae 0x9e4550829f0df2 0xcec0f2826d1c3e) (w 0x388402682251b02 0x357e6af85e09c3f 0x273c6c089831c3d 0xfac1f98abe9c43)) (q (w 0x5243808cec9c47 0x42c7108293034e 0xcec0f282ab1c3e 0x1346c0822511c6) (w 0x35da676c9cf12e6 0x200c5018805152a 0x35de550804d053e 0x11b44438cb71ab9))) (q (q (w 0x2b7c54581a90296 0xca41498203034e 0x1346c080c1022a 0x196a70fc9cf12e6) (w 0x1c6c5b18bd3081e 0x1f443eb8a031396 0x2364472853f0b36 0x30437a87010df2)) (q (w 0xebc550804d053e 0x170c70f88d51aee 0x31e450d440f91ae 0x2bb43fc82290f6a) (w 0x357c2d885c10c26 0x13406086f507e6 0x23544b98d81040a 0x20b450e823311ba)))))) (q (q (q (q (q (w 0x37408881150116 0x81467e83231a32 0x360446b840f11b6 0x3832207c9cf12e6) (w 0x103c0b089c5000e 0x273c4b98d8111c6 0x11b4427440f99da 0x235431084e711ba)) (q (w 0x73415d83af04f2 0x38342d0805711b2 0x358c3bc81a911ae 0x269c51283a7034e) (w 0x201440787bf0fce 0x7e414785e50cba 0xca446d81e70526 0x360406086f519fa))) (q (q (w 0x194c4b9804d053e 0x103c35b89cf1542 0xcac10288da8faf 0xd3c49782f10bca) (w 0x1f5c1968139044a 0x1adc4b9804d1b02 0x15414e47d7881e 0x25cc409831d0ff3)) (q (w 0x1f5c08581110016 0x37c2407c9cf1b02 0x3682497caed0b82 0x1c6c3e88a9512e2) (w 0xe9c26887b71396 0xabc11488591436 0xa7c06086f5125e 0x3745508653009a)))) (q (q (q (w 0x45446a810110e2 0x1adc14e880f0646 0x20b446e8813081e 0x1f5c08581110016) (w 0x203e4b98d81139e 0x19741d789e91009 0x1bd440788db0bca 0x2a84026829f0182)) (q (w 0x45446a840f01ba 0x203e4e78d810fae 0x133c2e6846d0cdd 0x197440289cb0fce) (w 0x236c70e85e50d22 0x203c0f38205063e 0xa7c06086f511aa 0x103c5508973009a))) (q (q (w 0x36043eb811501ba 0x35ec5ba440f939e 0x3464178833b0656 0xac415681e51b02) (w 0x1344b9840f11be 0x19bc04587f88cdf 0x1f5e4b98d81040a 0xc923fcc6f518a9)) (q (w 0x1bec472480f868e 0x3045068547125f 0x76a4b8c40f11be 0xbf434449e98e06) (w 0xebc4b888e11722 0x52446a88d7110e 0x2b7c167815d0196 0x1f5c46d8d810016))))) (q (q (q (q (w 0x237c15882ad03ca 0x280e0268973081e 0xc9409c89e9034d 0x7941598d8105a2) (w 0x103c46f82b1055a 0x38224f4c04d12e6 0x360424d84991bea 0xebc4b84aa192e6)) (q (w 0x2b7c54588d495bf 0x221c4f488e11542 0x5840a5829d11ae 0x25cc501800900aa) (w 0x1a2a4f4c7d711b6 0x151c37287350d22 0x16c45f788e506e2 0x1fb450489df0ba2))) (q (q (w 0x1ecc0f3831f11c2 0x235c44389710f6e 0x52c1d784d1053a 0x2ddc46a805502c2) (w 0x1bd44f480dd022a 0x1f5c46d8d810182 0x237c15882ad03ca 0x3060268973081e)) (q (w 0xa4c08582cf0655 0x7946c080c11026 0x103c46f82b1055a 0x19ba026c04d12e6) (w 0x360402680050406 0x5aa026c9cf12e6 0x30c08c40c18186 0x19be1238296881f)))) (q (q (q (w 0x1cd60cc83f31425 0x1c061820d0641 0x25c608483248faf 0x354225fc4bf10d5) (w 0x8042de497385ae 0x273e16b8c2b1ade 0x2a524f4c5691565 0x151c5d14a0388a2)) (q (w 0x2a8616681e49427 0x230a259c4b30d65 0x15c0b546b38d26 0x37a445b4adf99ba) (w 0x2e8e2f286c296eb 0x35323b4c7690551 0x12343424c55849e 0x33b62468b2c98f3))) (q (q (w 0x2e4a6a8c0e30e25 0x28742df4b9388da 0x35de043829c9ac7 0xb5c61580250649) (w 0x7fc55083249af7 0x13c0054d81804a 0x37a66d8800a9b43 0x2c3a6facb6f1445)) (q (w 0xf5c54f46f58dea 0x31c2587c4e109ce 0x7c1944e0989f6 0x206c33c4e1d8042) (w 0xd940278a729037 0x30b61bc8c2c9c3f 0x19da710ce1d0015 0x9e430e4e2594ae))))))) (q (q (q (q (q (q (w 0xc92714ce1b1c4f 0x8141914e2b821e 0x20ee41d8bb29c5b 0x2e1e2958b870dc9) (w 0x25a44a287c71072 0x38c62f285cc9c5f 0x2fda719c1651769 0x13dc3604bf7875e)) (q (w 0xc4271acbc1195a 0xe1c5ce4e37858a 0x367619d8d9c973b 0x38e64b487a90879) (w 0x291e2618113148d 0x14dc236878106b9 0x90c66e4781809a 0x38f616783229c77))) (q (q (w 0x1cc633b834d0e61 0x1e0e026823b0f05 0x21ca71fc3f311e1 0x1382439c0f501ca) (w 0x1346864e4181ba 0x361e2c38d869a1b 0x22da721c587109d 0x21b6439886d01ce)) (q (w 0x21ce0d881b310b9 0x1e9245bc5010b35 0x1d9421c4e458ee6 0x342c37b47658512) (w 0xf641f1891e9a17 0xf541ee891e9c8f 0x2c1c03f894287bb 0x3926026884a9287)))) (q (q (q (w 0x392e1d7807f0879 0x1dfa726c0f50629 0x92c35c477f809a 0x25cc3658b028d73) (w 0x394612589669c9f 0x228a729c6cb0d11 0x2a743ff4e5580fe 0x188272bc48d1796)) (q (w 0x198c7144e5987f6 0xb0c18b4e5b8c3a 0x31e5b280c69cbb 0x2a215c42b0ca1) (w 0x46272fc0fd020e 0x2400283430676 0x39861ca889c8233 0x2422731c92111bd))) (q (q (w 0xa2c4c088bf03e2 0x399e11282b89ccb 0xae2734c6291b99 0x39ae05780ab044e) (w 0x1382736c2d70d11 0x32f2737c0cd018a 0x78c55e4e718112 0x26c64d8852c957b)) (q (w 0x39ce13e8279015d 0x1b9a73ac5490f25 0x114c61146378c6e 0x39de02a8aee9847) (w 0x39e615582af03c9 0x39ee2a685490f31 0x2c3273ec4010c49 0x153473a4b0d89fe))))) (q (q (q (q (w 0x39fe3368dfc9ceb 0x7d2740c7e30b6d 0x8d438a4015802a 0x17744bc8df09d07) (w 0x335e66b859a9d0b 0x3a1e198832f0e29 0x93470f4e898c6a 0xc8c0118b649c3f)) (q (w 0x8b44bc871719fa 0x8142f08df10452 0x5440054e8b9336 0x3a3e36e86589d1b) (w 0x3a4653382510531 0x302c2f08d130781 0x3a562a08c349d27 0x18324ebc08313ad))) (q (q (w 0x9345ce4e978ff6 0x845514e99957a 0x3a7624986889d37 0x374a74fc44d129d) (w 0x3a5c7244dd383fa 0x18fc72c4ea18c52 0x1a3c59e84949cb3 0x3a962278c349d47)) (q (w 0x3a9e37386090a59 0x2e1e4ef8a09170d 0x1c1a754c1e70529 0xf343c74eab81e2) (w 0x10c25680b7001e 0x16742cf86e5082a 0x5fc0be819d0336 0x1ca438e89a71072)))) (q (q (q (w 0x15441ac878512a2 0x10e2c1804d06e2 0x14aa05bc7c115d5 0x1d3c387417d8a82) (w 0x33e25580ce882b 0x2da2255c44d1275 0x25845b444ad8e6e 0x3a52394c59f0fba)) (q (w 0x7a41874737809a 0x134591474f8662 0x25460758eaa8f83 0x166a74ac5b90b99) (w 0x8ec53c4eab89fe 0x1d2c2da4a79809a 0x1cc3884ead8e1e 0x21b444f4eaf80f2))) (q (q (w 0x3ace2dd8d5e9d63 0x140a75ac2470c41 0x1882281c7490f7a 0x37123a4c26d04f2) (w 0x8ec1ab47bd88ba 0xeac22384369b8b 0xfe63cf879907f2 0xc8c38b8db116c9)) (q (w 0x2c1a75bc20519fa 0x16cc33d4eb98a7e 0x3af607d800a9d77 0x50a5a3c22d168d) (w 0xb445f74ebf8072 0xbcc17c83229d83 0x3b1603f838e9d87 0x315a763c04d1289)))))) (q (q (q (q (q (w 0xfcc53b4c5785b2 0x3b260fc8dfc94ef 0x2802765c0dd0651 0x34a44724ecd8672) (w 0x247429f88f89a53 0x3b4658389169d9f 0x22c2769c46d18b1 0x79c1418ed58536)) (q (w 0x1bda141c29f00ce 0x13a457d4ce799ce 0x191e32386209daf 0x35da529c3af14a5) (w 0x111c4ee4d77849e 0x191a4eec3a909e2 0x32f446f4ed98496 0x22c469e8a309db7))) (q (q (w 0x13cc4324edd913a 0x31f2655ccab0b3a 0x31f276fc8951c06 0x3b7c2a8891d1c02) (w 0x11344314c7d9956 0x17f42ef4cab889e 0x3b860378a309dbf 0x306a771c4f510e1)) (q (w 0xaac14c4c1b8a7e 0x21c2773c2431dcb 0x3a44354a85950a 0xa6a774c4c310da) (w 0x1972775c2af03f2 0x7c44e84eed92ba 0x102c03c8ae493a3 0x14b466f847d093e)))) (q (q (q (w 0x28241e689610a56 0x2c6461a86f715a6 0x35843e84ae58a82 0xad415b81e49ac3) (w 0x3bc622688de9ddf 0x216a779c07110b1 0x22ba77ac8670a7e 0x13c0b54dcf9b9e)) (q (w 0x3be658388de9def 0x152e2a7854b0f31 0x1dfa2a7c1e71bdd 0x8046fe4efb857a) (w 0x3bfe1f988609dfb 0x3c0647380f51171 0x18e2781c2011855 0x18e637086e50826))) (q (q (w 0x2824370c40b0a59 0x3c1629e8b19186a 0x3c1e002800702d5 0x239c4448ae511d9) (w 0x3c2617b81e491db 0x3c2e002800702e5 0x3c362168cd31bc9 0x3a52787c0d50279)) (q (w 0xdf47284e958e96 0x314e19e8c529ca3 0x25c23b1c7630519 0x502788c33905a2) (w 0x3b45c54f1381aa 0xf945e74f159d5e 0x9fa78bc141027a 0x9fe02f824b0c82))))) (q (q (q (q (w 0x1dfa78cc4030c41 0xebc59f4f1b858a 0x3c7e11283489e3b 0x2a790c5b10ba1) (w 0x3aaa791c5bd0412 0x2e642954eab888e 0x7c46f74b998a5a 0x3c9606b81409bdf)) (q (w 0x11dc33d45198a32 0x88441a4f27858a 0x245429f88f4906b 0xe9c6278b089e53) (w 0x27864f08336989f 0x1e62795c4710f1d 0x1e40ca87131e0a 0x8ec5914f0580e6))) (q (q (w 0x2c8e15e82d7118e 0x1fd626787f509a1 0x208c3cc85eb17d1 0x2b4c78a87130a76) (w 0x1fd40ca80ed163e 0x20a4279807900e6 0x1ce42487b5128a 0x1cc29e86e10b35)) (q (w 0x251458c87d11412 0x6bc443407389e6 0x1b8611d835c80f3 0x2baa3fac541110d) (w 0x11dc29548238a82 0x3cb613681e49e2b 0x252a6fdc1f11bf5 0x2e8c4894f2f89e6)))) (q (q (q (w 0x2342798c9091222 0x3cce46688cf1746 0x22ba79ac025027d 0x226a79bc8d3071e) (w 0x6bc5734f3980fe 0x3cf60d988709e77 0x234279fc38103c9 0x14044284f418a02)) (q (w 0x16742cf844f10ca 0x238442688da9e87 0x21fc280891c9e8b 0x21be7a0886e923b) (w 0x16842ce853f1c01 0x3d0c29f891c9e83 0x21fc27a88ee9e8f 0x3d1e7a38f409e93))) (q (q (w 0x21aa66fc07f19bd 0x21427a5c1b5037a 0x21467a588550366 0x31ea7a5c53f1085) (w 0x7c5514f4d8952 0x139c0148a8a9e9f 0x32e45894f518652 0x3bd443a8d949ea7)) (q (w 0x23ea7a3cf431e8e 0xe8c2904f379e6e 0x30ec0148d049eab 0x78477e4f5795aa) (w 0x1f4422788ca9dfb 0x29164a28a449197 0x138427383d70a41 0x3d6e2f28a449eb3)))))))))) (q (q (q (q (q (w 0x23227aec2f705c1 0x11344544885910a 0x114c22b8f4c9193 0x253c56989551052) (w 0xcd27a6c5e5128a 0x3ec5664f5f8436 0x50425a8a2a959b 0x28ae084897109c2)) (q (w 0x2576152895d1a49 0x179422c82a50cb9 0x3bb62f28eec9ec3 0x17727b1c629108d) (w 0xa227b2c2010452 0x1544701496b92d6 0x2a0447b4e019c02 0x3d9e17382ca9c07))) (q (q (w 0x3da643484f51111 0x383c0d3814b1c41 0x82468c4e0f9722 0x108c7394f6b8016) (w 0x2eea325c64d0c96 0x4540d34f6d8222 0x13c0484d9b9b36 0x3dbe2468bca8123)) (q (w 0x69a7b8c7d11e8d 0x10aa048c1150122 0x454407427d84fa 0x203e1408e628857) (w 0x275a523c103148d 0xc1477449d78556 0xd6602683589cc7 0xd721adc04d06b5)))) (q (q (q (w 0x1341ab435d809a 0xe5e026839686af 0x2602598c04d1661 0x162c6914981809a) (w 0x5f62be817c9a47 0x2672774c5831e75 0x162c725499d8726 0x2c362c08b0c9c97)) (q (w 0x9fa063c007018d 0xbe4597427f856a 0x24de0268936965f 0x26c23ebc0c90fad) (w 0xe444e849b1809a 0x160e2c189a893a3 0x250a4d4c04d1cc9 0x6bc02149438b02))) (q (q (w 0x349e2c78d268087 0x2eaa41ec04d1079 0x7844e74bab809a 0x38e62c38e38939f) (w 0x31f2256c58f0959 0x161478a457f8afe 0x163e2be8ae48b0b 0x3932572c5bb0d09)) (q (w 0x13471b4c7d8726 0x1d3e1c8874e9c6f 0x2d72726c5811d55 0xdec13f4b5d8726) (w 0x37160268dc484ff 0x250a370c04d0dc1 0x15f460d4943872a 0xe561ca8d268afb))))) (q (q (q (q (w 0xfe22c3c5871731 0x162459143f98b02 0x16262c58bf68b03 0x10e22c5c1af0b1d) (w 0x2f5c430458f889e 0x58c6c989f69647 0x8c6744b99822a 0x179455a4bf79796)) (q (w 0x306e1368256956b 0x3882674c71f06b1 0x4540d3804f0ef2 0x364e31488fe9a4f) (w 0x5a2710c0711301 0x3996347853705b2 0x20ea755c7791ed5 0x241448189071472))) (q (q (w 0x26344c58d849e2b 0x348a4c6c6291cd2 0x114449b4d8588a2 0x386e13d8e1a926f) (w 0x2a4fcc1f913f1 0x8146f84f3b85aa 0x243c57889529ee7 0x23be48d88ef122a)) (q (w 0x22327bac20313ed 0x1bc433488d9aea 0x2acc5924867915e 0x3b226bac48d0ab6) (w 0xa9449b4ec983c2 0x3dde2468536926f 0x2f12600cc010749 0x151c70c4bc589d2)))) (q (w 0x12346028e649c33 0x1d4400081f6980b 0x844000c7430596 0xd6c146826505ce) (w 0x270c11d89810dc2 0xb2e39787331366 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,282281158557949450902709796903),(1,220453289410566),(10,10847144907794660253719),(26,65289410570967669760229511),(33,4612122900030191558685),(38,516155),(57,164715609178002529324320066899938461868047),(60,85768416796703),(72,64986515096331602600525958),(73,95668115996815),(74,9335146994218279608473),(91,157787099988059),(96,981871590655582346),(99,1099011909875818634),(103,10183021592041931055122),(108,544757697290793403921059741836),(140,9187311814154826997899),(156,12416393279),(180,914332989542072466),(182,119859250970780),(183,120407194747014),(190,1558298803491717149),(238,222104838832168),(261,8523413684433464967302),(290,85768416796697),(298,8707921672960638042284),(309,128452353101016640017219596),(312,96768768491659),(313,10671595610),(318,138554573168781),(319,8892389092256384262289),(321,3288653839),(339,36574249231379233229168672),(356,1378133375638200343),(357,5821333838919515568113521405583374),(367,8929070911221921120426),(370,481935193276923918),(372,921139219441970303187357958226),(393,284758551601751306392155185190),(410,2103172047373022330904),(419,118209916428351),(421,6899906538517589835918),(422,3449203),(426,118760544583766),(427,1414163272303001642),(428,172627352576050),(429,172627352576042),(430,172627285393450),(451,102816753819818),(453,941344690761965702),(454,3468402267055859392559),(455,10551947470165694996494),(458,25840670990358),(459,1751934893287653406),(462,220457719136328),(475,827042477460491792596444201032),(494,1094495120404390089),(495,8597196169225585631392),(496,7895918098815776399390),(508,8276050094276458852959615952977930),(514,1053963273782313164),(519,819742003801809030),(522,162181455118376),(526,129207784546474),(527,62871706699349633019265160),(533,968374537145278527),(564,131956429430928),(565,70729023428980979902275750),(587,8929215044004330766538),(597,299615645461932319828600946713),(598,34087008198673),(601,1135041812513841332),(607,6752219982737719935000),(608,73752592536779443454320793),(619,119861331779735),(620,73752592532275843088703636),(641,36271058496239748084465688),(643,136903762043084),(648,102266259734699),(652,75263491412736369298186390),(655,9150634522432981614804),(660,240188780772735502628699062304),(665,16242155731),(677,1837521980522823709),(679,1612380482799722583),(683,37480131907821365445066780),(685,1058469622188753101),(698,1135030266232520860),(699,106389641527148872540094481),(702,4612208489316584243260),(703,871585959133831136440144814112),(704,601694174053358496465805500447),(705,29319845686886377241960470),(706,1558308699163549783),(707,12765664863547799699462),(708,6937411062853300212682059015684176),(709,34760196392132542531362845),(710,217903743633626957657296543758),(711,12322861942083848118286),(721,6862977020473640075402),(726,95),(761,36271648864101102147436584),(762,8338468814851498491950),(767,1080992019110232231),(795,14020088496555383291949),(796,7707625169460437423097580949741640),(797,37480722275689318188646444),(803,1058458625931321514),(805,76171182140358783877128334),(807,224308023345251),(823,1058442681200779430),(838,1843312),(850,12618009843415447429145),(851,1139547611231699122),(857,9150404784419448447030),(860,1139539913509134509),(870,75264598406563314047271062),(880,1414189110826254383),(884,9150688574425945243852),(888,136355885326525),(890,106389936675052950703570969),(891,28991799358),(899,213856219643910),(900,13651153631026661179442),(901,216055242899462),(902,218254266155014),(903,213308745809960),(904,222652312666118),(905,224851335921670),(906,224853617901608),(907,96768768655499),(908,128658296430691),(909,3481969),(910,3514655),(911,3547451),(912,123709890977992),(914,3547417),(916,240188780772685948735791030289),(917,3547421),(918,3383583),(920,1292596872448065586),(922,264947581521500049593612812302),(923,29319919523412165397839901),(928,3318049),(929,216057524879400),(930,218256548134952),(931,220455571390504),(932,129206173704365),(933,3187043),(934,96218677297291),(935,11437526291494759424041),(937,3350823),(938,3186987),(939,32038452888361113923944458),(941,3350827),(942,3187015),(943,121510196502728),(945,3468267134875634810894),(946,232756908632441156741873614862),(947,279805883901564223847603159054),(948,1918682085339255078928),(950,1135043461982617785),(952,3023159),(953,3449143),(954,10588710352276196474902),(955,3547447),(956,101167351980179),(958,123701031526425),(959,51681073520690),(960,544759813427198308464242081834),(961,3984978645767349035055),(963,13872496542762679066649),(964,1085496717980950733),(965,136355885244595),(966,3285347),(967,3099395317538511470598),(968,34458149440711615975153682),(969,222656742391880),(970,1288077325875019807),(971,11585118287070851620893),(972,224306009833544),(973,133056746512523),(974,6774587279321063975440068133847110),(976,8965941874773059690639),(979,3481935),(980,3514703),(981,3187027),(982,436897546527563793),(984,1612413468148555846),(986,3449175),(988,3514711),(990,132505379938449),(991,3383643),(992,51681006338090),(995,3514715),(997,827043686533885362014318592070),(999,396364600662482975),(1003,8486331036854822174867),(1004,614085967264501865862003212471),(1005,111225787617547597250273360),(1007,1824024375511933004),(1008,409872651034017823),(1011,3383655),(1013,2941263),(1014,3481959),(1017,36271648796553706417479720),(1018,85768417288283),(1019,3416427),(1020,29319808829433625991970845),(1021,3481963),(1023,1058448728514674830),(1024,3911169165215450349574),(1025,12322906983029065572432),(1028,13872496542762007986201),(1029,824256600088977543),(1030,2842959),(1031,131951059410991),(1032,1035929630799093894),(1033,96217938935951),(1034,136351858450599),(1035,6494024117452704669832),(1036,299616551934922590019721297952),(1037,1544798451580682290),(1041,1558304301452582941),(1043,837771247530205330),(1045,120410952949911),(1046,1058442130840871051),(1047,3449191),(1048,6899915548466227757198),(1050,126455515504777),(1051,824256598411174023),(1053,37783396492988639789695036),(1054,51681073520682),(1055,1974368),(1056,309517654397566396361548759069),(1057,508960090381549630),(1058,896342341883292443312474710090),(1059,4612208495364099768382),(1060,28186492990),(1061,28454928446),(1062,4243215057748501389374),(1063,1558304301251256402),(1064,711652313672720417),(1075,1134993977180651535),(1078,963870386016215063),(1079,9150422813660022513722),(1081,1008885483583037465),(1082,9150566928848098377817),(1086,1117015863091470423),(1090,8265123232005697019962),(1093,1135026963334570077),(1094,9150593952648576835612),(1099,27808651554922487624491030),(1115,106389936675054052161749017),(1124,1080950778497736734),(1125,13023838216884811079694),(1142,329429556983175493383717258991095421075487),(1143,5111766453829881984455967901204518),(1166,9298275989428407902297),(1167,1094495120471548102),(1168,95667176218673),(1169,1504264404458881094),(1170,14832836817),(1171,1914089222441615402),(1172,9150621011627119288416),(1173,9150666047626010296409),(1174,3449209),(1175,1974396),(1176,36574286196931021798768688),(1177,1094503917638443206),(1178,119311441690777),(1179,37783101309035418944151566),(1180,100616522227758),(1181,2454451367624149564049094705676313),(1182,299616551934922587820161171488),(1183,13872496542763753201752),(1184,23287545918),(1185,34155733486820580227538966),(1186,27716730942),(1187,4685796227187585439156907138277398),(1188,481935743771099198),(1189,4464634535077439062072),(1190,23690199102),(1191,3579091737048506679328),(1192,1751930493697449994),(1193,34760565381074805980643366),(1194,36574286196931022201487422),(1195,100617260548153),(1196,74962367014719950362837190),(1197,3023183),(1198,4169432586700812836881),(1199,1094475876802961555),(1200,3547423),(1201,91277699689437103546294314),(1202,1094477526137757846),(1203,1094478076094898346),(1204,28723363902),(1205,232751467506954641783738589198),(1206,87971601735822),(1207,108205613165563492789141574),(1208,968375087236792473),(1209,76171477315281164759933111),(1210,10603716663),(1211,12215107647),(1212,128104850071694),(1213,968386083359498375),(1214,14630608971),(1215,871575682010008341325995057232),(1216,11142315338119512449038),(1217,100616455315603),(1218,1044962120431952007),(1219,1094477525801844870),(1220,1013397337400287374),(1221,14020088512500382261301),(1222,4237642543515028428393852329292736487647207468),(1223,109962371203209),(1224,118211527385238),(1225,3948040130969706143761),(1226,63145794036037720617211347521329856569),(1227,88521223381088),(1228,121504357154906),(1229,1044962122311065775),(1230,10551960978765486727193),(1231,1013428124329910414),(1232,1080963972637270070),(1233,65289669010057027776749704),(1234,55314591967526261657600136),(1235,3514721),(1236,747786514375139103323181146126),(1237,120407060529286),(1238,14698127494),(1239,2892123),(1240,28413151371721600211050538),(1241,3416379),(1242,86320656105530),(1243,102814874484870),(1244,12550643846),(1245,3121499),(1246,87421711696006),(1247,10671595654),(1248,3099395317540793450536),(1249,3481903),(1250,14698143878),(1251,299607786669183913019509448718),(1252,3247018815225808371782),(1253,3383639),(1254,3088727),(1255,623996742166819330510323900585),(1256,3800452647788931833870),(1257,3547439),(1258,31133086873864435977601041),(1259,96218878451851),(1260,1040432131183337622),(1261,9150593984536427307062),(1262,436896997509955606),(1263,3416445),(1264,4427475311459307946008),(1265,56831271429371022594851252093598662687),(1266,213310893555784),(1267,56826413437437686706446470),(1268,1013431426757615773),(1269,134156727574675),(1270,102815008637062),(1271,87421443252359),(1272,103366643826827),(1273,842269349062525062),(1274,986407080079573139),(1275,12550660230),(1276,8670811988390934077609),(1277,12215238719),(1278,1062978718233223343),(1279,1094504467595583658),(1280,65288783476248604570755208),(1281,13577366650333239312401),(1282,2892111),(1283,29319698067898341047541774),(1284,3416411),(1285,3357703786016606339142),(1286,4243165518152600313926),(1287,1094503917571162290),(1288,1896072624640409638),(1289,309521584070549423607439925273),(1290,1085494517078286505),(1291,1013431425952071838),(1292,423388948615282750),(1293,1044962120432017583),(1294,1040432130981970062),(1295,15100354663),(1296,133055537406035),(1297,11678236735),(1298,13208413754460270542886),(1299,8929278060856559296542),(1300,8634085096041432768608),(1301,65289927187904618030137497),(1302,972895731307503763),(1303,118211795427475),(1304,3468267126628559273998),(1305,842274297670189203),(1306,842274297670213779),(1307,36573880323514957748928556),(1308,1135030266030686301),(1309,129206173802669),(1310,1135039063399211180),(1311,69520060747405050101547142),(1312,3383667),(1313,136351858475181),(1314,4464580491881910616120),(1315,968361341193633816),(1316,118208171532426),(1317,127004801491007),(1318,17833685210871661313736710),(1319,1918659564040838266886),(1320,13872496542212319518776),(1321,13208332681419566800943),(1322,9298275992726473170974),(1323,3416435),(1324,91277847263391892178780174),(1325,1612380482732572742),(1326,57128534099272615930806408),(1327,8633913992245169733770),(1328,972895731106103367),(1329,3121467),(1330,15772434571),(1331,129207784038539),(1332,13872496541113814548536),(1333,1508768004556062768),(1334,69519986937908557633470598),(1335,896313094615187591),(1336,8486326530506415587462),(1337,103915594293390),(1338,96218677321870),(1339,13355929156955450859567),(1340,3948026603128125538351),(1341,186372858675272),(1342,1693488158186602552),(1343,7416487435123968778406),(1344,14020088508102268911676),(1345,8486326528305781694598),(1346,136349642858551),(1347,8486326528306385674374),(1348,117655865139289),(1349,1035946125889290374),(1350,64987511261052226436776070),(1351,10671407194),(1352,1135043461982617789),(1353,14161100934),(1354,13577366650333239574576),(1355,1013431426891849943),(1356,85770296074299),(1357,96768768598155),(1358,118211594215559),(1359,121510599164104),(1360,842273747646120104),(1361,1094477526070509718),(1362,1843324),(1363,69519950030907412308934790),(1364,118211594494102),(1365,10671513690),(1366,119311374540934),(1367,1080963428250878096),(1368,2072688),(1369,123709622509772),(1370,2454451367624149564053492215316497),(1371,981900729727025290),(1372,1094495120471548054),(1373,100615380688935),(1374,136351858401432),(1375,129755929460842),(1376,133605831188693),(1377,8154384215269987958920),(1378,968374535333232778),(1379,118209782145162),(1380,1094498968359362743),(1381,124807925784691),(1382,828762948898070675),(1383,27506272503542194532073478),(1384,37783396492988639521259576),(1385,3579091739248066805792),(1386,1035943925054292115),(1387,37783101309054662612598832),(1388,4612122917624525439038),(1389,3357685765020355543046),(1390,1121520016703504534),(1391,65893947393870761792094364),(1392,13356005721448725102666),(1393,109412682498185),(1394,1099011915513651410),(1395,10551960980964577107990),(1396,123709622419609),(1397,190222693007451),(1398,73448995856160252103032966),(1399,134702725243050),(1400,1135033558256771143),(1401,7933050323380293140618),(1402,515043509127709532471063355532),(1403,1558314197057232970),(1404,1013413832088191132),(1405,3579082731499056414752),(1406,102815545680015),(1407,1139539913509396685),(1408,716156463458951310),(1409,1099011914909311159),(1410,13577312604388663763017),(1411,1585329197751697440),(1412,1657386792527921249),(1413,1085494518957400233),(1414,1585333595798052896),(1415,995413729243398294),(1416,1035925232752582790),(1417,9298276039463033012434),(1418,8966176068551625236614),(1419,3468267141472033431574),(1420,27918057534),(1421,37782510954694209008042013),(1422,100616656593031),(1423,4612122917624927993888),(1424,1855551773738893372),(1425,7707895048851962056212470370631696),(1426,1035946675981140168),(1427,64987511270063823201181838),(1428,3468267139824309649430),(1429,36573474423075646063656985),(1430,118761685926023),(1431,103916131229846),(1432,1414199006430904349),(1433,15975159621249294188566),(1434,109413756493959),(1435,73450729886136926427529384),(1436,29319808793404828973006877),(1437,12618090917005437370455),(1438,133605831123122),(1439,13208413754460270772294),(1440,824256049930616982),(1441,950360688727310483),(1442,129207784259659),(1443,1040455771153162409),(1444,1121523315976364201),(1445,1121529913046130869),(1446,8966176093294126874824),(1447,1044962122311319752),(1448,9187514500331140169928),(1449,62870046267194771252543623),(1450,61147003124512628533347499552801423432),(1451,96768433111086),(1452,240188780772685955332860796945),(1453,3357699280217485934598),(1454,11437373169657520209951),(1455,8486515702034347999432),(1456,1062978719844090060),(1457,12322934004627232448586),(1458,98416425255046),(1459,7969961829223145488518),(1460,1288063580436160529),(1461,10551947470165694996502),(1462,4169297461117792280593),(1463,101716571013289),(1464,37782916841613926255255581),(1465,3210111812980367835146),(1466,9150548930945954291766),(1467,100615985488010),(1468,37783101309060161110409278),(1469,1558314197728321565),(1470,481936843349909566),(1471,1558296054712582175),(1472,9003105606939157643476),(1473,1040432681274515591),(1474,195164521971718),(1475,1032515441575152629865475956796),(1476,127000640020519),(1477,423372451981025302),(1478,119859250954375),(1479,4169297461117725122577),(1480,1094475876803010707),(1481,972895729294188627),(1482,1094492920239800467),(1483,1040449725516931207),(1484,73147945028910507017625746),(1485,27808651527893742229381134),(1486,842274846889312426),(1487,12483674175),(1488,34155954870290006558375958),(1489,13872496542763753201720),(1490,1094503917571063974),(1491,74961665934843113161072789),(1492,3394610777815276576782),(1493,7708172398800109287982643586490397),(1494,8486321992267675230262),(1495,9298240006267967611082),(1496,76171292834334579537576138),(1497,14020088512500852293692),(1498,96768768688274),(1499,27506272508045244336586758),(1500,3357699280767241740306),(1501,720663361621205127),(1502,10134569094),(1503,87971601694743),(1504,37783101318056363772248104),(1505,13577366650333239771216),(1506,118207567044691),(1507,12765709898993713274909),(1508,3039579),(1509,118211594018951),(1510,972895731106177177),(1511,139103053611165),(1512,12766097270135124099163),(1513,12618090910408166268998),(1514,113652604392412726822567977),(1515,114852565094406983399596124),(1516,8929206035155875692742),(1517,8966203116541158547657),(1518,1666456668710273139),(1519,1558361475855908955),(1520,9187573052624927908041),(1521,972895730300870809),(1522,76171477315286115515269330),(1523,1094504467595583690),(1524,931043344219167655751412547668),(1525,1139544311555875029),(1526,972895730301067417),(1527,1139544311555596466),(1528,1504253958830006342),(1529,123624987904019421229932562),(1530,6937420966373282454330931436748870),(1531,73148055835457595490033799),(1532,120407060463750),(1533,986406530055225478),(1534,118207567044679),(1535,1630361895557636173),(1536,8523368657785053659340),(1537,309520072249205632218914324512),(1538,41875712506513727092880381938026922140),(1539,70124486732194071539032209),(1540,129207784661131),(1541,127008761258150),(1542,8966180598543021744346),(1543,1040450275608019079),(1544,972895730502123655),(1545,11437787504121840328726),(1546,1139544311555645621),(1547,8929282601297611768013),(1548,101167351906451),(1549,1053939631262097546),(1550,225331384385906642155947089938),(1551,12618523257621661278278),(1552,76171182131347189529133243),(1553,13577366650333038387277),(1554,1657393389933232205),(1555,8929264583050610270409),(1556,118761684885527),(1557,1094477526137757862),(1558,139100906021032),(1559,121510733349021),(1560,1040450275608092807),(1561,972895730300870791),(1562,3579091739247529934880),(1563,4169401061505434632224),(1564,8560329705972183711912),(1565,8929061901822569136274),(1566,8929264565456209174663),(1567,12618090908207934595091),(1568,8670987640872774353070),(1569,1040450275608289415),(1570,12987070831177098764368),(1571,8966176092743431536844),(1572,3579060207452397232153),(1573,10551929453568162258958),(1574,4280162592940142247998),(1575,111229698818183583327068231),(1576,842273746773524627),(1577,65288746528717261354746001),(1578,1058449279075877039),(1579,1094498968963309715),(1580,12617969311018801094687),(1581,13577366650333239771233),(1582,1121529911972421813),(1583,53199119357155448965939336),(1584,8670987639222433071242),(1585,118210788769875),(1586,8265136760399987286172),(1587,13208413748962376736809),(1588,1504264404458881038),(1589,1612398074985767010),(1590,36272091640008665385730100),(1591,127006881923177),(1592,12618090910408166268950),(1593,1094493471136735379),(1594,1094493471136465043),(1595,1117015867454570701),(1596,1099011914909573335),(1597,7626493056676983223126425174900808),(1598,11437373169657520111647),(1599,1089990971155439762),(1600,9150666051479267909830),(1601,968374537145409671),(1602,968386083359547545),(1603,32342566118351713927315536),(1604,13577348635934461657136),(1605,532370438769445160685529145479),(1606,15436791879),(1607,824246703410585742),(1608,1612413472376422503),(1609,1657386792259428400),(1610,1117024664621359281),(1611,37783396502006285545832488),(1612,116009685147786),(1613,68613440138143526198296711),(1614,8892389100502855794830),(1615,87421711630470),(1616,1013428126947156118),(1617,648596970684858415),(1618,11476811910),(1619,1094503917571096746),(1620,14020088505352482938909),(1621,131951059804241),(1622,37783396483989687744757812),(1623,103916399558813),(1624,14020088496554242416693),(1625,76473487157030168680571050),(1626,123709890822301),(1627,3579078226249758539805),(1628,133605831155925),(1629,792729752825897095),(1630,1085463728873414798),(1631,1094503917571219669),(1632,1085463729074946190),(1633,981904030141407378),(1634,120960977551507),(1635,1085463728604979342),(1636,1044962122311000233),(1637,1630361895557619754),(1638,299615645461891783584133873686),(1639,8670987648018593210506),(1640,1085463729074946194),(1641,8117414157133615882380),(1642,1121529913046163637),(1643,63145469517485573163278127267844948048),(1644,7969961801734012715143),(1645,1040428282691272873),(1646,103366643761299),(1647,10551947471815969079327),(1648,102816552321087),(1649,1896072624640639014),(1650,972895730300936330),(1651,3468267135425726201870),(1652,238048294428722),(1653,8966135548799832473746),(1654,1094495120471548039),(1655,8633913992245505474702),(1656,1053944579131490446),(1657,14020088509751536091181),(1658,8486488680432355401862),(1659,1094498968963571890),(1660,1094498968963571893),(1661,73450582456316567458594962),(1662,1040432681274695830),(1663,968361891486351495),(1664,1040449725651321031),(1665,1666447868322136114),(1666,599232499111764944048062873734),(1667,129204025663563),(1668,1878064824006098994),(1669,3468267135425726201894),(1670,11437499272096421175334),(1671,1035946125889290383),(1672,599232499111764944048062873743),(1673,127008760782983),(1674,1040450275608436886),(1675,1040455769877831815),(1676,828762947891486858),(1677,11585118260682304167978),(1678,9298140864396686942298),(1679,8633913987295756763182),(1680,86871082655759),(1681,1504258906229702670),(1682,1657386792259026961),(1683,968375087236645023),(1684,9298140851200600817696),(1685,1008885488952279121),(1686,67707520536664406315245599),(1687,123155906691105),(1688,106390084249006641569333277),(1689,1085496717980573866),(1690,14631403723),(1691,968389380887666823),(1692,12322888965331752443921),(1693,1139513522210095274),(1694,10603585551),(1695,17531121683048928624328710),(1696,788217906391597191),(1697,788217906391621767),(1698,127008760971335),(1699,102816082550927),(1700,86871083442310),(1701,34156102444244243891617821),(1702,846779546095444138),(1703,1035914781552861214),(1704,15089576277628300705802),(1705,37783101309053012204290077),(1706,842272098110234792),(1707,9298276030114432434290),(1708,995415378779332754),(1709,1094503917638443174),(1710,2039904),(1711,1040455773099180166),(1712,1589827849979445286),(1713,8929246549407895470222),(1714,1139539913509036205),(1715,833262149740863630),(1716,824254950485901447),(1717,1008893736698773562),(1718,1013397337601654926),(1719,9298276039463032750258),(1720,1121493625538412688),(1721,73146875099735434166681735),(1722,73450914547254989904601288),(1723,8670811983992216232071),(1724,833266548525547670),(1725,1094477526137757831),(1726,123701299994653),(1727,96768768491654),(1728,6899911046515666509959),(1729,12483739711),(1730,12322934004626560786446),(1731,1504261105521393734),(1732,8966153565944704819334),(1733,134154512908402),(1734,1135028616763613340),(1735,6899906538516516028551),(1736,1044962118284271751),(1737,8634085101539662078048),(1738,12986944728738331623441),(1739,124258908258418),(1740,2072672),(1741,7932924198398517723281),(1742,136901614297260),(1743,1117020813109133464),(1744,9799065734),(1745,8633787863964255625246),(1746,65289927304997658451706002),(1747,1040455770549117063),(1748,792729753027223687),(1749,96217066512527),(1750,6494042137350181625991),(1751,123709286916241),(1752,96768768532615),(1753,130304208887976),(1754,1085466478122492072),(1755,132503232192687),(1756,13356577678601401155626),(1757,129758144512139),(1758,13577348635934797389872),(1759,65289410570967669760229521),(1760,1896078671618916402),(1761,981871587366625310),(1762,11585037196439035723823),(1763,599232500292505206097327055048),(1764,1117024664621359272),(1765,131957033476281),(1766,13355929156955920621615),(1767,9298140884736309698590),(1768,1094503917571219657),(1769,1121523315976298665),(1770,614090803558139179633424580776),(1771,8523413676186255278230),(1772,8043744303020015943879),(1773,76171477315281164491440278),(1774,56221839824645732097507474),(1775,1121524412602171542),(1776,119861063278730),(1777,8892398125847945208020),(1778,981896331680530578),(1779,1058444880224018600),(1780,792729751819272330),(1781,1008889887535603799),(1782,34760196392146838866886685),(1783,13208337187767973240879),(1784,9150666051479267508390),(1785,131955691233424),(1786,833259400894595135),(1787,1135035757280059467),(1788,118761685434515),(1789,108203104088588605979025455),(1790,8929061902373466046630),(1791,8486475169636828758150),(1792,9297861653862831333457),(1793,940906973449409311594649436220),(1794,8744810635517526139046),(1795,1040432130981437511),(1796,103367622207080622914215958),(1797,126459072635059),(1798,6789226074074862731402),(1799,73449032767654550889013386),(1800,9664602193),(1801,1013406134097330321),(1802,6789226069126523469958),(1803,1053967119656853683),(1804,114852565094406981922807837),(1805,76171182140359338062487722),(1806,101167351849095),(1807,842270998598623371),(1808,11142315338119512449041),(1809,129753781329995),(1810,1878064824006230066),(1811,1058470169125691562),(1812,9298240006267967250602),(1813,968375087236792467),(1814,1040432681274720431),(1815,601692660903777071975251820604),(1816,13208413754460270772262),(1817,986391134543929514),(1818,62476251402708055010567876863376916520),(1819,11437499272096421175318),(1820,409868252719071246),(1821,846779546028318867),(1822,828762948898177171),(1823,1008926170479853643),(1824,118761685925911),(1825,190222692999250),(1826,2744631),(1827,1094502817254269129),(1828,28454928443),(1829,12322888959833321889823),(1830,1585333595798208585),(1831,9298253512116429856951),(1832,9335147005211651268781),(1833,1121529911972405426),(1834,1008893184392421391),(1835,73450914497709894297575559),(1836,1085496717511073962),(1837,1135036313881682090),(1838,93694038682141518159069203),(1839,118207768879242),(1840,10603716655),(1841,711652309847171095),(1843,1080965627274182828),(1844,109412398870107956040917039),(1845,594274089419844137426158207116),(1846,1099011913835569335),(1847,118761685672083),(1848,1085463728873529489),(1849,8744693534779314937998),(1850,1824026575072108616),(1851,134702725243019),(1852,98967926202513),(1853,1837537373954220104),(1854,1058470171944239243),(1855,6863017558368784269427),(1856,222109000056931),(1857,15089702393262884872232),(1858,74962256293718159898493070),(1859,1842038771873669164),(1860,123617277286611945135743031),(1861,9150666051479267631279),(1862,102814874419334),(1863,111225787617547597250011184),(1864,1058470169058599051),(1865,1040455773099180175),(1866,117581244339748101895807014),(1867,1914089222441812010),(1868,9150427335406826750091),(1869,8965959893568541810823),(1870,1099011914439475347),(1871,4169401061505166196768),(1872,37783101309056862575353898),(1873,8966135553199758000274),(1874,3579091739246321729553),(1875,7708172341677700133828069851365419),(1876,792729753094307879),(1877,1040432681274564746),(1878,3911169165217732329512),(1879,1823983689688825871),(1880,7896026205551489368087),(1881,8966176092743229816966),(1882,1062978718233125037),(1883,1040432681274704047),(1884,12987070839973862924320),(1885,13651108587333000773682),(1886,824242854582894726),(1887,65289410679054060817121425),(1888,1139544311555612853),(1889,103916131229862),(1890,10551947470166701637663),(1891,27716730939),(1892,8929061902373466005673),(1893,101167352037399),(1894,65288746582760457151651976),(1895,9298276025712023183453),(1896,106394622792077815088644128),(1897,12618523254323059023903),(1898,96768164479022),(1899,8006323827737442795552),(1900,1058458625931436205),(1901,788223403010146416),(1902,6420178558073256017942),(1903,1121523314097201318),(1904,3468267126628559274001),(1905,83569393999959),(1906,788225053955334286),(1907,842269349196734606),(1908,10551974491763392094230),(1909,824254950418817166),(1910,36574175471425634928410672),(1911,132503232192657),(1912,16106922065),(1913,9664061455),(1914,9298140877039728304144),(1915,981871590655541391),(1916,1585399016740061216),(1917,98412599410747),(1918,8929264565456276480169),(1919,1053921483749416976),(1920,8043744286519219970071),(1921,8966158054153451397289),(1922,132045178640181866207150280896558869397519),(1923,119857371906183),(1924,134702188298408),(1925,119859250970759),(1926,321263112565330333312722423503567937839244),(1927,55617266144289887205113992),(1928,1094492919233421465),(1929,65288783476248604570755222),(1930,41875712504037242514240564064210632764),(1931,626464459819058608748285313172),(1932,8707921668563799457930),(1933,517965638221127735),(1934,13208413754460270772311),(1935,1116994424628740273),(1936,1612413468081176614),(1937,8634098644228005576842),(1938,65289853400915678606860438),(1939,111829881506892948957519927),(1940,9298212975316300472413),(1941,284752506234715910802440798214),(1942,98967926169768),(1943,36574286124868479891259448),(1944,931005871798913197877985361976),(1945,931005871798895159290219675704),(1946,65288156192370657376403591),(1947,708177872841491411418101317646),(1948,837756396002205711),(1949,842273747645841542),(1950,83569393541151),(1951,1139514621117661341),(1952,871585955296642629242349879328),(1953,871584746666182590624483213344),(1954,8929260009623403552830),(1955,7140032177226632102037442515419168),(1956,9298122867041077305433),(1957,4612194978517702344766),(1958,20605488388512722794067303033911885856),(1959,8965959893569615552647),(1960,8486470663287348846742),(1961,9298276039463033053394),(1962,9150593986187239162008),(1963,599232500034174211926862971030),(1964,74961665925842512922214550),(1965,36574175471425635465281592),(1966,1103514962096447634),(1967,3874072990348069928984),(1968,111225640025575111036100625),(1969,37783212016547850399481918),(1970,1040455771018895529),(1971,34456636605016344422055954),(1972,7895909108658951888924),(1973,8523224525001234464906),(1974,824246703410520199),(1975,1094495120403849351),(1976,8356976753445732327474277592580128),(1977,74962256293718160435437736),(1978,842273747377643679),(1979,1094495670428688586)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2567410,get4 s2567410 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2567410 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3c72397c23b0f81 0x11ac14b4e658b66 0x228c55a885488d7 0xcb42554ab5915a) (w 0x3c762a088f88957 0x3de61d381e71449 0xe9c33d8abb0ba1 0x2aee27084e508da)) (q (w 0x349a7bdc2d51c55 0xe9c59f4f7d868e 0x2aee2d98aba9eff 0x3d627c0c1f90e2d) (w 0xb6408786890972 0x27d225cc49118e6 0x113469149f5821e 0x3e0e79e889c9eb3))) (q (q (w 0x2162106c2210419 0x34f41464f85837a 0x3e260738ba09f0f 0x2a8a7c5c9f71f05) (w 0x29c27c6c2d714da 0x69a7c7c2d5021e 0x3e460d481011026 0x3ec51a881118a1)) (q (w 0x3e460ad8f909023 0x2c0255dc1091575 0x134446a4f938112 0x30ea7cac0dd0212) (w 0x1c127cbc32b019a 0x29b46284f998b22 0x2e8446a4a6d85aa 0x31464fb8a229743)))) (q (q (q (w 0x1fe47cdc3f311b9 0x15c44388d70c4a 0x3e76126815502ce 0x3e74005810f1741) (w 0x1f9c6354f9d81ba 0x11b42d987d109ce 0x32dc46e86f511aa 0x235c31285411bda)) (q (w 0x5540b38057110e 0xc92635c5e5049a 0x31ac00582d50956 0x12ae7c588711f3a) (w 0x235c635cded110d 0x236a65bc16502a2 0x4245d044ab8956 0x35825d0c8db01ba))) (q (q (w 0x150446e859d0b66 0x15c44388d70c4a 0x9340f3815502ce 0x32dc46a4f9d8652) (w 0x2e847ce800b1ef6 0x1794255813911b6 0x275c0f24cb791b6 0xb3400581f903b2)) (q (w 0xc941948a351456 0x21c44fb81090272 0x13a4279850111aa 0x22720ecc9b90b22) (w 0x32dc51acf91035e 0x26e444381d90956 0x30aa0ecc5bf11c2 0x13c0f281f91ace))))) (q (q (q (q (w 0x9344b3837906fa 0x12e47c488d48957 0x27dc44e84ab0016 0x12e646d859110e2) (w 0x12e409c8ba10649 0x4e44b844b985ae 0x13cc28088d510e2 0x12e451a8f8a9743)) (q (w 0x76444382d71742 0x231c7cc8c511372 0x3a7a0ecc8df009a 0x235a25cc8710a02) (w 0x5540b388870b16 0x12e67c584b88b17 0x2c7c6858b11c1 0x13cc46a88110212))) (q (q (w 0x22c44fb889d1d3e 0x6bc4dc88868b17 0x162c408c9f7113a 0x227a25cc1d90972) (w 0x12e446f458b91da 0x23b67c288708973 0x28d606881cf0279 0x164c32b860716a9)) (q (w 0x13f42f2852f0a56 0x12346824c5189fe 0x11b42e58c5111ae 0x42427284e1074e) (w 0x13cc28088d510e2 0x1f1c4178e9f09d2 0x25144b48849100a 0x2446d85e50db2)))) (q (q (q (w 0x341627088d4996f 0x3a7c7c2c4e909e6 0x3e2600580c30196 0x6e44384cb7996e) (w 0x52c0d388870202 0x1bca7cec04f0352 0x39ac13a8039179e 0x10fc31380af0156)) (q (w 0x25144028eed1b7a 0xa8c15083349f3f 0x255417686911f3e 0x47c2f28305148a) (w 0x25144028f6110b2 0x14aa176c8db1162 0x13cc2ca88d51726 0x25a43e382ed09d2))) (q (q (w 0x235c0d788870352 0x22740d7888702ae 0x12c0278f9d1f06 0x11dc0be42ed996e) (w 0x349c44388e111aa 0x1f5a5c8c1491722 0x3e0c0b68a35006e 0x30c0d488d71722)) (q (w 0x1e603c889c8faf 0x216251ac15d02a6 0x1f1c1968f610fae 0x25144b48a45100a) (w 0x30c0658f85146a 0x179465b82ed0016 0x76425c88b111b6 0x3dfa176c8df1f32)))))) (q (q (q (q (q (w 0x235423684e518a2 0x3a7c27484f31f0a 0x20144638b1701ba 0x20bc4b487c7128a) (w 0x3de461d44b99092 0x2dac43a47d789ca 0x374084886b10de 0x21d61288e7c90df)) (q (w 0x221c46b894102f9 0x235408a8f8508da 0x52c0b08e9f09e6 0x235c2a08c36946b) (w 0x2e460b38155110e 0x12fe06e8b8b097d 0x3e1446a848d0fad 0x37474f84e909e6))) (q (q (w 0x21245c588d7105e 0x2446d889d0972 0x3e6436c8a351722 0x1fd446b44b983b2) (w 0x76425c8f888faf 0x13cc51084ce8973 0x153e2a783208feb 0x16c42cd8bff16a9)) (q (w 0x128c63d868508a6 0x3e5426783ad08da 0x1a4427985e501ba 0x330c7924a358cda) (w 0x1e25c0c6851702 0x2e467c58f9102aa 0x1b6406e8a350fe9 0x20a440287d11f06)))) (q (q (q (w 0x1fdc4b487b9128a 0x235427989551632 0xbd478b81908feb 0x6a42a782e105e6) (w 0x235403c8f830012 0xca46488b8085e7 0xcb434887f505e6 0x23542798f5b12aa)) (q (w 0x1e47c180090352 0xbce424882f0bca 0xbd646e884f11ad 0x139c312854f88da) (w 0x173c2e683a70b62 0x424196832903ce 0x3aa42e747f59f06 0x139432e83a7053e))) (q (q (w 0x1fd47ad84e90b32 0x1f1c41782f30212 0x25144b48849100a 0x55c46d8f830bca) (w 0x1545c88f9d00f2 0xbce02b804b009e 0x3e1446d89571eb5 0x2c06480c30196)) (q (w 0xbb40ec8f9905e6 0x2a2a0ecc8df0972 0x2f1429542ed97be 0xbce4b487c715a6) (w 0x390225ccb8b01ba 0x76447147f589d2 0xe842578dfe83b3 0x13cc6f6484f8932))))) (q (q (q (q (w 0x28d647088d5110e 0x288c25c86fb1115 0x4244384b818326 0x2e4e0418cbc9723) (w 0x238446e8abb10e1 0x396c14c4abb91b6 0x3e3c0054bc594ce 0x30de23b8eba97bf)) (q (w 0x31464708ad111c9 0x2f4a63dc04d118d 0x246e3dc891b15e2 0x3b72578cb1f11c9) (w 0x21ba648c0dd022a 0x213c545486f822a 0x32460048c91109f 0x3d0265bc86f109d))) (q (q (w 0x1cc79b494d929a 0x160444e4cc3915e 0x2c7c4974d2791ba 0x1b8637089149bff) (w 0x37fe5cf8dff03b1 0x3cdc58b80b91e09 0x25a438e86e1115e 0x22ba370c6f70e3e)) (q (w 0x39f64b4871d1d8a 0x2f12754c2b11f01 0x2b545454bc584a2 0xb6456a868e9d8b) (w 0x2c7c48d4ad58016 0x100a48dc4f312d2 0x7e414b4edd8836 0x4244274f058562)))) (q (q (q (w 0x300e3498c029e2f 0x2d0a79bc3a71909 0xf6c0a14b43819a 0x12fc270414387ae) (w 0x13a427985010b16 0x288c44588b115a6 0x2b4a1ebc15f02aa 0x56c0a88a231116)) (q (w 0x12fe5ef8a890016 0x126c44e8b8111ad 0x240af815507ae 0x23521ebc1d9097e) (w 0x13cc2808f8510de 0x23540658cb6897f 0x34a42798501097e 0xf5c5cf89690e3a))) (q (q (w 0x162e51a88d687af 0xdd423983f1146d 0x2bec29682e30d82 0x79444386931766) (w 0x238446b88e511ba 0x277c3e887bf11b6 0x16743ea892d0fa6 0x3aa46688a359116)) (q (w 0xf5c004805502aa 0x5442c54b8183b2 0x2af451a458b8016 0x222c0fc8ad30272) (w 0x30c0a88f7b0656 0x2e042c5800b0192 0x2e442704a3587ae 0x28d428084e91512))))))) (q (q (q (q (q (q (w 0x2e8425c88d69513 0x33444458aa1113a 0x1540af81551d52 0x2a24065849b0016) (w 0x126e0ec83d7146a 0x12e663d8b1f11dd 0xa740f3849b11ae 0x23be02a83d7009e)) (q (w 0x31ec0cd8af11141 0x4247a387dd12c2 0x23bc42780dd022a 0xf5c5c980090936) (w 0x3dc2477c1d900aa 0x213c43781090e5a 0x13cc28088d5146b 0x2402a8b9311de))) (q (q (w 0xf5e24d81d907ae 0xcb419081e70971 0x30c0648c7b18a2 0x12e624d83d70016) (w 0x314425c832d1c55 0x31ec00580c911ae 0x3e1224dc3d70936 0x126c0058bbd0196)) (q (w 0x59c00543d787ae 0x221a25cc1650937 0x2b4c477c8e50aa2 0x2bc60ab8c7b1513) (w 0x31ec00581531511 0x2e0625c8af11513 0x2124417834d1575 0x13cc46a850109d2)))) (q (q (q (w 0xf5c25c8b8118f6 0x29946678bde87af 0x16fc1eb8a650b16 0x162e0b2800a8973) (w 0xf5c2df8a650972 0x25365c9894c8973 0x31ec46a891b11ad 0x31ec648491b8972)) (q (w 0x34a255dc91b0972 0x28d25c0c4b918f6 0x140446a8abb1726 0x2402a8b8109e6) (w 0x246a51ac4b903b2 0x2c06580c31516 0x2994544491b946a 0x27d40054a358b7e))) (q (q (w 0x28d427484f311aa 0xf5c25c891b14ca 0xf5e0ec86fb0b7e 0x15457786fb1add) (w 0x2b2458180cb0016 0x16f41eb81d905ae 0x243c0a58cc28973 0x224248dc00b1116)) (q (w 0x246a397c8850e5e 0x258458f866d0df6 0x22c446b8ad30dee 0x221646a84f3173e) (w 0x1a2c34889571e5d 0x221406480c30196 0x1a2e46a85bd173e 0x31ec00580551299))))) (q (q (q (q (w 0x3240618dda910b 0x13cc34586fb110a 0xf5c0ec88d711aa 0x1cba345c4b90b7a) (w 0x2b54538814b057a 0x1cbe45885bd022a 0x221625c8dff11ad 0x1cbc37d86e111a5)) (q (w 0x21bc179853f0a82 0x1a2c0ec86f712c2 0xf5c46b8b9f0b22 0x13f428084b91162) (w 0x3bd2370c88509fe 0x251456987d11b2a 0x794788891c8e5f 0x235c29f82f2910b))) (q (q (w 0x221437b896110de 0x334463d872f0a02 0x2c02a8ea91726 0xf5c37086fb0d16) (w 0x1a3a179c4b903b2 0xbcc25cc0c90196 0x126c179c5bd07ae 0x13cc578800a8d17)) (q (w 0xbcc34588d50df6 0x1bec602468b83b2 0x2714564800b02ae 0x12e40ec868b091a) (w 0xbce1eb85bd05e6 0xe240f08387166d 0x1540aa89f11476 0xb5c37d800b00ae)))) (q (q (q (w 0x2b4c4b0891a8d17 0x18f446b8b1f0dee 0x2c02b80550c42 0x2e7c45888d509e6) (w 0xbcc0ec866d0d16 0x255c4a546e187ae 0x29b45cf8f85110b 0x32c34486910186)) (q (w 0x1b861eb86e10192 0x366a48dcf8f0d15 0x1cbc73e888b038a 0x29c2397cb1f15a6) (w 0x258425f886f0d06 0x1cbc2808a650dee 0x188431e88d7118e 0x22c4005805700aa))) (q (q (w 0x764370891b173e 0x2a2a25fc3d705e6 0x12fc061872f8196 0x15464e44bf8dc2) (w 0x3c62370c057009e 0xe8c0f28641048e 0x1a2417e876d03f2 0x30c06583250656)) (q (w 0x1bec370800b0192 0xf5c17981d9097e 0x14dc6468c1e897f 0x212456987b50a72) (w 0x2c92437c8d509e6 0x15ec1d0888b896e 0x18fc437848d0a6e 0x1540ab86210c7a)))))) (q (q (q (q (q (w 0x1a2c5cf800b00ae 0xf5c17981d90b22 0x1a44442457b897e 0x59463d86891f0a) (w 0x15ec06480c30196 0x19aa25fc4bf07ae 0xab4320893d087e 0x7e41d081e50c02)) (q (w 0x1a4419682fd0eda 0x1a24192832b1f0a 0x2c06480c30196 0xbcc25f86fb0dc2) (w 0x229a179c1d907ae 0x3d1446b43d795d6 0x3e0a25fc8d509e6 0x3e74005457b9e2e))) (q (q (w 0x2ddc541800a8c03 0x21be179868b9f3a 0x15ea25fca23097d 0x3e0c25f81090e5e) (w 0x3a8a25fc2f310de 0x15ee46b85bd1a4e 0x133472585eb16b5 0x18142dc8c8d0b96)) (q (w 0x3cc38887e30af6 0x227403981a101da 0x20bc3da866d11ae 0x1e9c37b89611092) (w 0x235427980411096 0x14fc176407391b6 0x349c2a7868e85db 0x18822a7c8d70b7a)))) (q (q (q (w 0xbb4472854f0c7a 0x1cc08481d911ae 0x3e0c0058de500aa 0xbcc4088b191412) (w 0xc9c106813c80e7 0x32406180bf147e 0x3e0c51188b100e6 0xbcc0d484bf0d16)) (q (w 0x8360ae860080e7 0x83610689ad00f1 0x332a039c2f300e6 0x2b042b842ed8b66) (w 0x12fe51b86c0864f 0x153e44381bb10b1 0x30c0a481a70112 0x15ee0d48f9d0016))) (q (q (w 0x166c57b840b146d 0x1f44504869f0d3a 0x251458c894b148a 0x79412d85eb8a7e) (w 0xcb419c88d711ca 0x1bec195832503f2 0x32406180cb1f0a 0x20441598c7b1afe)) (q (w 0x15ec7c18d2f11b6 0x76403982f30b22 0x238c039c2f3041a 0x96e23d8f2a841b) (w 0xc82179c1c7034d 0x25cc6bd457b85f2 0x18f601484e48c03 0x22c2345c00717ed))))) (q (q (q (q (w 0x1244347486f853a 0x43c67a488585b2 0xff61fe85369237 0x2e5249ec4b5027d) (w 0x25362e0800b158e 0x14da1fec3fd0809 0x3bf24abc4050802 0x366c0484a35968e)) (q (w 0x28ee7318eb08123 0x2b04589875f175d 0x24de03889368ebf 0x101251fc1131775) (w 0x31d2536c3a30916 0x340448f4a83821a 0x2aee089800a9513 0x35b256ac11319b1))) (q (q (w 0x1c845364af181fe 0x2b5656a800a966f 0x4fc0a282fb01b5 0x2e462d689449703) (w 0x23ea5caca851169 0x23d25cfc91515d6 0x28245cf852b1c06 0x13925d0c5ad13be)) (q (w 0x2dc25ddc023003e 0x235c46e88e50c52 0x2dc62d688df110e 0x29125fbc5ad0a55) (w 0x238c43888d90a02 0x228a602c5ad172a 0x2146428887710e6 0x2bac439c5ad1281)))) (q (q (q (w 0x21c40d5889c9283 0xdc44d841ab910e 0x2df24d8c3f30b5a 0x2baa60fc5ad009a) (w 0x3bec7174c518f7e 0x15e263ac5ad009a 0x30342dd84271582 0xe7c1d0857098f7)) (q (w 0x1c4465859e9923 0x69a465c5ad089e 0x11b450c4abb9576 0x23647528858993b) (w 0x7c43b14cb78b5a 0x2df446e47638b5a 0x16ec213832696fb 0x113c3944327981a))) (q (q (w 0x14e45be47298b5a 0x2c92661c5ad009a 0x330c1938c9d993a 0x1c0c648804d0a72) (w 0x2df266cc8d70b5a 0x235a67ac5ad009a 0xdc463a4d279986 0x37fe66c88de9b2b)) (q (w 0x380e29c8d95110d 0x16b45f28bd11761 0xe9c2d88b3e97a3 0x236c23684dd1626) (w 0x159c2b48bd117ee 0x349c29c8dff1c06 0x21244178b191412 0x238c2d6804d19b2)))))))) (q (q (q (q (q (q (q (w 0x2f0436e8bd497a3 0x210c7268b0909fa 0x236c46c85e5089a 0x20a463a836b11be) (w 0x25a44a289a7100a 0x2c1a6ffc5ad009a 0x37fc4714e038fa6 0x336429c8bd1064e)) (q (w 0xc9a5e8c8d71a4e 0x330c5f08c7b196a 0x13464e4be197a2 0x324464ec5390b5a) (w 0x2f465e88be10e02 0x2baa413c0c5104d 0x250a4ddca811376 0x22a24a1c1b301ca))) (q (q (w 0x2f4446b4be19b46 0x2d4e5dd8b5297a3 0x30d25e8cbd111c9 0x16945e84c358b5a) (w 0x33641938cc299b3 0x364c4804cc391ae 0x33d667a88d69b27 0x144409e832b1485)) (q (w 0x1a0c04680170042 0x1440c38d0f0016 0x52430d8621034e 0x14841a881030386) (w 0xc1c2e84511896e 0x166c4b8842f116a 0x269c41782bd16fe 0x21243e0832d1412)))) (q (q (q (w 0x236c2f58b1912d2 0x31d41b788d9113a 0x16c411985ad009a 0x1444471861b0c42) (w 0x106c21384e90a72 0x33d446b84b70a42 0x15c464885750a72 0x330c66c8bd1096e)) (q (w 0x14464b68aba896f 0x1bfc2f5c84311bd 0x290e274804d0a72 0x2aee08a8183034d) (w 0x336425b8a4311b1 0x18a453b44b797a2 0x29de22688f69487 0x210c43d81b31151))) (q (q (w 0x2b820d9c5ad15a6 0x12dc4724bd187e6 0x16b40268a18896f 0x330e1dd897a98eb) (w 0x16b45ca8b291169 0x33d64a488dc99b3 0x1bec25b4da38a72 0x368e2368da29bff)) (q (w 0x1e446c4e2b9802 0x33ac062868e9c5f 0x1dd40cd40c589c2 0x3f409f47758b5a) (w 0x1bb46064e4b81a2 0x39f62b588d89cc7 0x16ec2138beb0ae5 0x1bf44784c0d981a))))) (q (q (q (q (w 0x31961cf8c649d4b 0x762754c44d1561 0x16b455d86fb1776 0x304608b8c109577) (w 0x33a615e8ce90fb9 0x398c64e86fd18c9 0x12dc73e8d27096e 0x235a64ec4b71d4a)) (q (w 0x3194592846d18ea 0x12dc69385391cc6 0x301263acc9d0b22 0x237c2f28b3f1e6e) (w 0x2d842d888db11c6 0x2aec424882f0dda 0x398c2b78591009a 0x349c64e8c750df6))) (q (q (w 0x18ea55dc5ad096e 0x19745bf826707da 0x20143e384fd1612 0x25a422688430bca) (w 0x227447188df128a 0x2aec46d85ad009a 0xf1430286d90a72 0x31d437d8bcf1cc6)) (q (w 0x235c25b8d27193a 0x23b647688d88c77 0x12de25b86f90c75 0x302c27280250415) (w 0x25162dd863b8772 0x236255dcb3f1149 0x13a402685390bd6 0x12de25b85a51bfe)))) (q (q (q (w 0x15d25bfc5ad16f9 0x2dc66f4c058e06 0x237263ac915115e 0x26ee63a88df1376) (w 0x31d62d689771431 0x2dfa64ecc3113ed 0x349e29c8cdf99c2 0x81470f8ec315f1)) (q (w 0x288c4dd4af993e2 0x27c41b38af91162 0x31cc62182d70016 0x30144638c9d1a4e) (w 0x16942d38539096e 0x39dc00549bb8aea 0xb5c3008b031ade 0x16f459284911a4e))) (q (q (w 0x12dc4638d8d1376 0x26ee2ba85a50b4e 0x6dc42c8d9b19bd 0x6ac0ad8871110e) (w 0x231c2ba85a71376 0x27da4ddc539096e 0x2be6287899f1776 0x376a602c5a70ae9)) (q (w 0x42419584e50bb2 0x15d42878d2705ae 0x31d44b98a2a9887 0x310c2de8b2508da) (w 0x2be42878d8d180a 0x15d425b88c71376 0x1a4442249bb8a72 0x2c647b189490fee)))))) (q (q (q (q (q (w 0x12dc463484587e6 0x2d7e2588b5e95f3 0x18f6551863d1f19 0x56c310825315a9) (w 0x236c5ca8f5a95ab 0x16b467088e311be 0x69c74d800a9887 0x143c621811502be)) (q (w 0x106c0ad8ad509d2 0x2b562ba8579084e 0x39ac690880f19cd 0x8cc129800b1776) (w 0x2c9424886211db2 0x22c421484210e06 0x2be44fe8a23180a 0x2d7c2bc84270836))) (q (q (w 0x26ec6c6857518f6 0x1c0c56a85a50b5a 0x26ec63d8b5f15f2 0x235c6028d8d0aea) (w 0x21162d688448af3 0x21641f980710879 0x22d24ddc5ad11ba 0x398469e88db0ec6)) (q (w 0x15d4380857895ab 0x15e62278b588aeb 0x1f425accdb1181d 0x16b4227859f18a2) (w 0x15e62d6857896bf 0x21564538b5f10a9 0x53429c8977196d 0x2d7e2ba870315f2)))) (q (q (q (w 0x43c0848e990015 0x814641832b1856 0x2be45af8c0585ae 0x81c65d4b5f8dfe) (w 0x314615989b91887 0x2d7e2ba8af916be 0x5345af8c511a5d 0x2d7e2ba870315f2)) (q (w 0x1ca40ce80b710c1 0x11b453040b78b5a 0x16c02f82568e53 0x82408b8aa294c3) (w 0x259c02a8e8c98a3 0x14e44fd8b7c98eb 0x31d25afc5ad16be 0x2d7c6288b7d831a))) (q (q (w 0x235c25b8575118e 0x31ee30089b696bf 0x31ec64ec97719e9 0x12dc29c88c7029a) (w 0x2c4c248846d0aea 0x2d7e5af85bd1582 0x2d7a26bc4d70d99 0x3002366c8d70dfe)) (q (w 0x2d7e2b3856913d2 0x31ee3e287fb17a1 0x169c2d28ce11c55 0x16962b48567180a) (w 0x25322d3c9fb1b45 0xee42d38c5102aa 0x169e2d28cb516be 0x16944f4863b1969))))) (q (q (q (q (w 0x1bc463a45a58b4e 0x169c2d28c511606 0x169e42288de8b4b 0x1c1231dc8e511ba) (w 0x15d436688c70b4a 0x2cb44dc45a5896e 0x17f418181e48de3 0x26140c382430da2)) (q (w 0x1a0c4dc8365077a 0x231c378818d0cfa 0x1b461de89848bfb 0x231c2fe86cf1372) (w 0x2de05b88548bfb 0x261a378c1fd1dbd 0x1782422c68f165a 0x26e44a6c3bd040e))) (q (q (w 0x169425b88c70bfa 0x5544c345fd8aea 0x52c6d24b5f86ca 0x27c433f86d7068a) (w 0x31740f280c304ae 0x9247464c0589c2 0x2cb463a8b5f180a 0x17f446384dd0ba6)) (q (w 0x9262d284b70aea 0x34bc69080b711b1 0x22c429c81830156 0x139c4fd81130032) (w 0x26e41de8c511796 0x92428389250852 0x169438085fd118e 0x21e205bc4b70aea)))) (q (q (q (w 0x92645f89111286 0x25840ce88551145 0x2ac3e48d2f1a42 0x16b429c81830a56) (w 0x30c46078bbb0032 0x241a283c9fb1162 0x3e0c2ce48559b26 0x23741f9860b10aa)) (q (w 0x1f143df87fb0fa2 0x14542d6814d0a56 0x26e4628850709d2 0x12c42b884210852) (w 0x16c446380b708da 0x15d42d287010bfa 0x2de29c84b70d9a 0x926575824907ad))) (q (q (w 0xb5c6ce82010645 0x15d40c680b68843 0x10a66288c74816f 0x1782283c9b9118d) (w 0x141c00283bd19ca 0x27ec0d988d88a0f 0x53428a8c7509d2 0x16744d782488a57)) (q (w 0x13a40a688d91f06 0x14ac62888b10b5a 0x92628a87010a72 0x135e16b84d71591) (w 0x231c283818d0491 0x12dc2d285fd016e 0x2de46b86cd0aea 0x18ea124c1b50af1))))))) (q (q (q (q (q (q (w 0x26e4300814d12ee 0x2dc2de88c70a72 0x235c25b85750d9a 0x169a295c7010a0f) (w 0x6cc47f457992ee 0x246442189068367 0x13a428a81b30af2 0x11b464e41b392ee)) (q (w 0x32440a681b3164a 0x141c25b88c70a56 0x14e42ba86cd016e 0xb5c6418b7c8367) (w 0x18f408b89b68a57 0x135c2de88850a56 0x15d428388c70366 0x235c05b85bd096e))) (q (q (w 0x6ce258888a816f 0xd945968683199d 0x12de12789b902aa 0x15d42b48ab3031a) (w 0x106c4fe44d7816e 0x6cc2b84507884e 0x135c64883270a0e 0x251226bcaf9016e)) (q (w 0x14ae2dd875f13d2 0x16c45d781550805 0x22d450f81f10b9a 0x2be4424882f11b6) (w 0x2dc381852b0ad2 0x135c4fd88b10aea 0x30444dc452b8b5a 0x15d429589e9196a)))) (q (q (q (w 0x53456a452b95f2 0x106c31082330ad3 0x15d40d98571084e 0x135c4588c9115f2) (w 0x15e605b852b064e 0x14840ff8f1103c9 0x2f7c563863d1546 0x106c76c862104a6)) (q (w 0x32440d98571084e 0x39b22d2c0b7064e 0x15e22d3c4b1097a 0x2be426b852b0b4a) (w 0x22c2295c70109af 0x141c31082330ad2 0x106c213857515f2 0x2dc19381b30ae2))) (q (q (w 0x25922b4c52b1922 0x3b641298d9d158e 0x109c20d862115f2 0x324426b81b30ae2) (w 0x15a405b852b064e 0x15ca193c6fd016f 0x37444a244d78366 0x1ddc06e8c128a57)) (q (w 0x11b437b8b0f0d1e 0x15a62d685391292 0x235a2bacbcd10e1 0x237a2bcc53916fe) (w 0x6a446c86fb1a96 0x221c46e88d719c2 0x2be405b83270af2 0x2dc37e8c0c8af3))))) (q (q (q (q (w 0x114403887668b4b 0x1c646f8859101e 0xf0c00e8bbb1585 0x40c58045fd89ca) (w 0x13a452385fc8c77 0x3e1c2cd88b7053e 0x1fbc4e989a7050e 0x113403885cd0fe2)) (q (w 0x236446f81f10bca 0x16c446d88e3116a 0x186c458823304a6 0x15cc20d85070c42) (w 0x14e437d86ed0366 0x15e42d28af9016e 0x106e2d6832718ca 0x106c4fd850709ad))) (q (q (w 0x15e42d2832718ca 0x13a4600441b95f2 0x23744a4846d15a6 0x12dc29544d78b5a) (w 0x12de46b84d71ba2 0x15a45428cc31371 0x27f226bc5bd11ba 0x15bc0aa86ed0806)) (q (w 0x17942d88d608a57 0x1bb446f8b61160e 0x14ac45881f10df6 0x14e425b88db09ae) (w 0x2be41bf856d0ade 0x236445a88e311ae 0x2dc20d8bcf0ad6 0xe472589b6896f)))) (q (q (q (w 0x34bc7c185131986 0x2f3c25b81a9029a 0x15ac57c856f11b2 0x25da25bc0b70836) (w 0x2be420d84b7029a 0x12de2d68a188837 0x106a26bcdc3114d 0x259a20dc0b70df2)) (q (w 0x3144005456980aa 0x2c0c73685bd0922 0xb5c37786eb13e2 0x15b620d80b715f2) (w 0x18f408b81d911b1 0x792290c5ad0a42 0x14847888971067a 0x319460685730a0e))) (q (q (w 0x39442d382d7064e 0x2be42b680b70df6 0x2ad445443278836 0x3484407896b114a) (w 0x8427480a91a5e 0x2a8c31e8e670036 0x35ec1198a231162 0x5340c1818b022e)) (q (w 0x14ac2148c7512ce 0x1bec193856b06fe 0x106c2b68af91ca2 0x2dc37c85ad016e) (w 0x2c940d98dc6816f 0x298c5984183816e 0x27a461343279c32 0x16b440c441b996a)))))) (q (q (q (q (q (w 0x320c087800a8853 0x16b40cd45078656 0x67e2d6819e8337 0x1682266c5ad0999) (w 0x16b42ce45218b5a 0x6762d6819c8a57 0x6820ccc5ad0331 0x16b429641a18b5a)) (q (w 0x149e2d685268a5b 0x166a2b5c5ad0b3d 0x16b4268456d8b5a 0x134e2d684d289a3) (w 0x14ba267c5ad099d 0x16b421c452f8b5a 0x10ee2d6843a8873 0x10f221bc5ad086d))) (q (q (w 0x16b4518443d8b5a 0x15ce2d68ad28adf 0x2b422bbc5ad0aed 0x16b457345798b5a) (w 0x16762d6893a8b37 0x2caa2cfc5ad1651 0x16b44a545a18b5a 0x169e2d686f68b4b)) (q (w 0x2c622fec5ad1091 0x16b44b4463d8b5a 0x1bb62d6884a8d9b 0xeda377c5ad0f95) (w 0x16b45f943b78b5a 0x1d7e2d687c08def 0x2e2a3e0c5ad17e9 0x16b45d547cb8b5a)))) (q (q (q (w 0x20662d68bf08fe3 0x1e72420c5ad1081 0x16b4763479d8b5a 0x212e2d6894e9093) (w 0x2de21c6c5ad0719 0x16b44a948798b5a 0x222e2d68c4c910b 0x267245bc5ad12a9)) (q (w 0x16b43b249078b5a 0x211e2d688468ecb 0x1dfa41dc5ad1075 0x16b4724477f8b5a) (w 0x250e2d68ea09277 0x29e24a2c5ad1d4d 0x16b456b494b8b5a 0x254e2d68b86929f))) (q (q (w 0x1cda4aac5ad19ad 0x16b468547378b5a 0x25a62d689d092cb 0x3b8241ec5ad1079) (w 0x16b47a1496b8b5a 0x26762d68f1a92e3 0x3d6a4d7c5ad1e99 0x16b47b149b78b5a)) (q (w 0x25762d6895c93a3 0x3c5239ac5ad0e69 0x16b42c74a198b5a 0x28c62d68d308b1f) (w 0x2912523c5ad1e8d 0x16b458d4a458b5a 0x29e62d68c0294c7 0xbd2039c5ad00e5))))) (q (q (q (q (w 0x16b40ec42f58b5a 0x2a162d68e9e83b3 0x2c5a55ac5ad1dd9 0x16b42944ac38b5a) (w 0x8362d6820c8a53 0xc7c005801f0539 0x7c6b445ad85aa 0x1a40358ace95a3)) (q (w 0xfcc401843d088a 0x1c840c14069875e 0x2b4e3dc84d080d7 0x21b64368a3b1131) (w 0x10f244cc1c7110d 0x6c42c64a3b8f4e 0x2b5e1d784d28b1b 0x67a573c021041d))) (q (q (w 0x7c3454af980de 0x106e2af841a8d17 0x1d92580c3a70875 0x17023b2c3f30476) (w 0x2a841128b4713f2 0x81467e832b157a 0x2c6603f843a962f 0x2c6e220853d0ad5)) (q (w 0xc9427082f70965 0x89476442f78df2 0x14004811a8967 0x2cae22685209653) (w 0x2d7e39687d10a41 0x8042fc833d180d 0x2de60038ec48bf3 0x15b217bc2f70dad)))) (q (q (q (w 0x2df627986cd134e 0x1b325bfc07f0341 0x2e2e0d08b878e3a 0x6425d5c3a709a1) (w 0x108c31040a18142 0x2fc64ef863c97bf 0x194413e827b0321 0x9c6004827084fb)) (q (w 0x1d7a53ac24f14e9 0x14c45d74bf38476 0xbd4406843c97eb 0xbd20cbc1971803) (w 0x300e26987b31412 0x18146014197832e 0xe5a601c3af0a46 0x1f144f287a71376))) (q (q (w 0xbd450580e909f2 0x3742918d6d10e2 0x5344434397913a 0x227402688c71afa) (w 0x238a4ddc523032e 0x27242798a0b8df2 0x236429f844f11ca 0xebc30283f31376)) (q (w 0x2144c488d89377 0x53444389f70a82 0x13446389bb10b2 0x18141f98197113a) (w 0x300c06e83af0a46 0x72477188d89377 0x65c44e81a7039a 0x300c06e85230c0a))))))))) (q (q (q (q (q (q (q (q (w 0x1ed42668b9b00ce 0xfcc4dd85270f86 0x13bc43849c9875e 0x113c46c8d6d072e) (w 0x13344e48859088a 0x321c3e180670f6a 0x3744dd85271736 0xfcc0cb889d1806)) (q (w 0xe5e29183af0c0a 0x5ec5cd809b086d 0x134c070812115b6 0x1f0c39587a70f6a) (w 0x13bc5fb87c90f8a 0x13e45ad80e189f2 0x13d46ae88e28243 0x4444fb417b89f6))) (q (q (w 0x13be41b8a70888b 0x11b427cce6d11c1 0x6e417e8afb1bda 0x87c43881e509ea) (w 0x2354192832b0272 0x111412583630856 0x235c0a688870a82 0x254c3e9472b82c6)) (q (w 0x37b429588e511c2 0x21c40f284f506fa 0xd9c09c8387043e 0x15041b283250656) (w 0x1bfc3e88ef88f8b 0xa9c5fb88e30f7e 0x1f1416b88e108ee 0x5344438541088a)))) (q (q (q (w 0xa9e395816311ae 0x6a40dd8f6d10b1 0x1cae6bd8b988377 0xa9c46a83471a32) (w 0x221c0dd815f02b6 0x2cea153c9f7029a 0x2fdc3e187b501c2 0x112c5ad47c588ee)) (q (w 0x1ea43dc8d23099a 0x3a8c2d885d10fde 0x2ea4470812105ae 0x235c46a8c8d0f8a) (w 0xd1c395412191b6 0x21c442c8ef30242 0x35b445881a9039a 0x841018a4b034e))) (q (q (w 0x58c0ad844503ce 0x27dc006814d110e 0x1f12225c2a711b2 0x1cae46a88db191a) (w 0x38623b80e11419 0x8ac1668701069d 0x3a445a8f6b0656 0xe9c015877d112e)) (q (w 0x76c3958a4b01c2 0x231c0d4800d023e 0x5ac0d281a3009a 0x11dc0ba8007000a) (w 0x26446b88d511c2 0x2364227856a81c3 0x6a407088710396 0x5d4003800502d6))))) (q (q (q (q (w 0x11dc5fb87bf0fa2 0x38646b88d511c2 0x1cae43884f51bd9 0x21640e681c911b2) (w 0x23540d488e101c2 0x1c002816b11ae 0xa9c45a40e182ea 0xfcc4ee88dd01d2)) (q (w 0x13d457d87f916b6 0x58c0e688d711b2 0x1f1602688c70352 0x1fbe73682fd1061) (w 0x18a42d884310c21 0x237c4728e4f152a 0x1c0c37e8233053e 0x1fec0cc829d0536))) (q (q (w 0x1eec3db89610e36 0x231c3f7846d099e 0x35dc46e877d009a 0x39c04382031af6) (w 0x2274511897703ae 0x6a4006811f0f8a 0x75e0ba804d118e 0x4e40e48d7b12ed)) (q (w 0x13446381d710e2 0x18463f78d7a83af 0x20a423689cb099d 0x178c2e086c71cda) (w 0x333446d8a1b0bc2 0x2c073832b004e 0x238c0b288d509f6 0xcec17e88df0a0e)))) (q (q (q (w 0x20c412682b31542 0xa74773829b1dd6 0x288c3ff8977113a 0x231c09c8871065a) (w 0x31c446b477d809a 0xcb466688de8f8b 0x227409c887101ce 0x21640d889d48fdf)) (q (w 0x238c3f7829b0566 0x288c46d89770676 0x227409c887101ce 0x288c02688c71062) (w 0x238c19d88308fdf 0x13446387ef09f6 0x4e443889771446 0x2c0658a8c8fdf))) (q (q (w 0x20de4bb8a230406 0x225e1d38a1b1919 0x237a4ddc80d0871 0x27e478282af1c22) (w 0x10ec1f988dd049e 0x288c02688c7087a 0x3b2c26949c992ee 0x11dc4e487a50f6a)) (q (w 0x288c0fc8c2b11c2 0x272602688c712ee 0x323444b82291d6d 0x23741f98196912f) (w 0x225c4e480670ffe 0x235423b8523113a 0x288c0fc8c2b11c2 0x65e02688c712ee)))))) (q (q (q (q (q (w 0x288c0fc83630645 0x225e02688c712ee 0x126c5118ad112ed 0x231c0cb88d70186) (w 0x7e41948897009a 0x1d320cbc9771446 0x134463824d03f2 0x45c00589771446)) (q (w 0x7e40cb8f7b0652 0x25dc511804d118e 0x6640378858832f 0x1f2446f89611726) (w 0x93444e8b7b1aa6 0x666511804d118e 0xd9c0cc8c2d11c9 0x1cd20ccc04d118e))) (q (q (w 0x237c42c806f08a2 0x2a8414a8cd10556 0x6ac0cc8365063e 0x22740278155110e) (w 0x231c126800912ee 0x66606e8a23009a 0x4240cc816711ad 0x134463819712ee)) (q (w 0x13c50e88da8937 0x59c46b8477072e 0x9344bb849b11aa 0x2384511804d118e) (w 0x1340aa88c68937 0x225e61683648e9b 0x29924e4c04d118e 0x126c46e804f1ac6)))) (q (q (q (w 0x134463824d12ee 0x31ec5bd449b9446 0x11dc7a888d493ab 0x2f2429749dd88da) (w 0x16cc1f989dd0cf6 0x15c46b862511ba 0x33f42df88db02ce 0x238424d8325057a)) (q (w 0x288c02688c7049a 0x1bfc471449b92ee 0x16f40848ea293bb 0x235c00486050332) (w 0x231c4bb82d702ce 0x113446c4199809a 0x237c2e6865b143e 0x1b842d88627053e))) (q (q (w 0x237431289fd04e2 0x254c3f488070332 0x239446d88d70a8e 0x8140b38057110e) (w 0xc943a689c903ce 0x15a416b8c2b06ce 0x134463824d0936 0x65e0cb89771446)) (q (w 0xe5a0cccd7b1779 0x235446e849b88ee 0x236c2df8f7b199e 0x231c10182050016) (w 0x65c4bb8a23009a 0x2b123f4c8e10a46 0x201e02688c71ef6 0x170424d85e111b5))))) (q (q (q (q (w 0x7c01387ff11ba 0x2384511804d118e 0x1fa440388d51c2a 0x25dc02688c70332) (w 0xc944bb4199832e 0x1fa4194449b8332 0x231c0cc849b05ae 0x25da0ccc977009a)) (q (w 0x28cc005449b8652 0x231c0cb849b0406 0x126e4bb8a23009a 0x2c3f4c36315a1) (w 0x231c511897702ca 0x2c1018323009a 0x66446b849b02ca 0x288c02688c7032e))) (q (q (w 0x284c46b419792ee 0x1bf40b2888711ca 0x227402688c702a2 0xcec471813910e2) (w 0x238446c819712ee 0xbf44718b0300e6 0x93c6aa85bd0676 0x80c0cb804d118e)) (q (w 0x25dc511820503f2 0x1adc1c3834e8333 0x65c09c804d118e 0x1ed464684d28937) (w 0x23540738bc70f86 0x22740cb813910e2 0x23843658e6c900f 0x32c46b880708ee)))) (q (q (q (w 0x238c0a8888702ca 0x6644e488e50936 0x7e441b800b11aa 0x231c1958203040a) (w 0x65c4bb8a23009a 0x377c0118a1a8333 0x312224dcb171062 0x1c0446f88d908a2)) (q (w 0x4e4438889d0dfe 0x273440446cb832e 0x13ec34984d1100f 0x238419686cb11c6) (w 0x134463897705ae 0x65c09c887101ce 0x333455846cb913a 0x21c4073832d09f6))) (q (q (w 0x282c0cb8139113a 0x323442c86cb11ca 0x126c46d87ef010e 0xc6416682d71446) (w 0x25dc0cc82d50016 0x4e4261804d118e 0xe5c46e46cb832e 0xe5c66788dc9013)) (q (w 0x134463852308ee 0x1a4c49788de906f 0xcb436386c50bca 0x1a4c47249cd832e) (w 0xb3418c8830941b 0x288c4bb81970332 0x65a509c04d118e 0x3aec46e46d38da6))))))) (q (q (q (q (q (q (w 0x89441489f91482 0x1b4c471834f139a 0x2eec5e584e908da 0x236c36588d51426) (w 0xc6400588e10936 0xaf416b82cd05aa 0x288c02688c70332 0x6660cb813912ee)) (q (w 0x16cc4ea449b809e 0x29cc46f896711c2 0x221c50e88db1982 0xc644e488e50e9a) (w 0x126c6b38977053a 0x231c0cc824d032e 0x792365ca23009a 0x235c36586d3870e))) (q (q (w 0x9340cb849b1ace 0x288c02688c70332 0x134463819902ce 0xc6470f81e48d97) (w 0x1b2c46e87ff070e 0x664126849b1ace 0x25dc511804d118e 0x9d40f24199832e)) (q (w 0xe1c1b28df5052e 0x288c02688c7049e 0x25dc0cc831b063a 0x30c6d04319832e) (w 0x2b4414e81990937 0x25dc0cc831d1446 0x30c0cc46cb832e 0x382434988068e9b)))) (q (q (q (w 0x9343a6800a900f 0x288c02688c70d96 0x12524e4c199003e 0xaec1d086110efa) (w 0x178433386030b82 0x1d3400580270bbe 0x20c43f782250676 0x141c46a89c90536)) (q (w 0xc643658243049a 0xc74511804d118e 0x65c4bb81990636 0x23642a38898832f) (w 0xacc46f41998a7e 0x231c0d18ce08633 0x231c2228197009a 0xc9218ec197009a))) (q (q (w 0x58c46b4445867e 0x18460cb804d118e 0x1144227883f11bd 0x1e8c504852e8d97) (w 0x1b2c30884770872 0x2fdc6be88868e9b 0x65c02688c7029a 0x1df6504861108ee)) (q (w 0x13446382a719c1 0xa9c46e47ef832e 0x134463861107e6 0xb2433c4831832e) (w 0x1c4452886950ede 0xb261fa804d15b6 0xb2407788311169 0xec44e5892d18e2))))) (q (q (q (q (w 0x281c3e887d50752 0x13cc3f781a912fe 0x130c0cb877d11b2 0xfcc46e84770a46) (w 0x295c3a686cb0c22 0x21c40748e088593 0x33844bf88d90396 0x65c02688c7116a)) (q (w 0x19e630885230986 0x177c09c82f11b3d 0x57c5258f6b0656 0xe9c646867902b6) (w 0x1f4c3d187b30876 0x13446386cb0592 0x1adc18e84c3032e 0x231c7b689f68593))) (q (q (w 0x178233cc197009a 0x37ac63546cb840a 0x7340e481c511b2 0x1d3630881970352) (w 0x231c3a6867919c1 0x144fb4679809a 0x231c46d85bf106e 0x19b43088197009a)) (q (w 0x1dbe10389f68e9b 0x17744bc86671be1 0x1dbc3ff829b0b82 0x19c77988b10e9a) (w 0x231c33c88590592 0x1adc3368197009a 0x4e40dd872a8593 0x27dc0a68f6b110e)))) (q (q (q (w 0x134463815b02be 0x27ec46c8611032e 0x236c15388088377 0x13446389fb0376) (w 0x23643088477032e 0x1dbc1a58ce08377 0xc74261874d01c2 0x27dc33686110a46)) (q (w 0x56c409814d110e 0x15040cb804d118e 0x134463814d110e 0x6ec46c8611032e) (w 0x6ee0cc88e481c3 0xb24471870101c1 0x48472881ba81c3 0x3442c8ef30b7a))) (q (q (w 0x221c0d481cd1d46 0x69c0ad89f71496 0x184429184c3029a 0x4e44388aa303ce) (w 0x13446382d7064a 0x13ba090c197063a 0x2a8c16b81971496 0x6ee02688c713f6)) (q (w 0x292c15385bd1d45 0x6ec09088d902b6 0xc94222833b03ca 0x22c44fd82d71546) (w 0x148c18e84c3032e 0x48602688c70c22 0x3c820ddcf751545 0x23743e88ccf0fce)))))) (q (q (q (q (q (w 0x216422789930ad6 0x534443854103ae 0x148c0cb804d118e 0x323400281a90c22) (w 0x79c3b789f711b6 0xc740dd8ce10986 0xb2602688c7032e 0x15044c981d710b1)) (q (w 0x3384308814d110e 0x23740cb831d0376 0x238409082c90ffe 0x27dc02688c701c2) (w 0x23640cb804d118e 0x65c02688c71a8e 0x1c0407088e10242 0x1a41e986c68243))) (q (q (w 0x1c943d388290252 0x13443dd87b71396 0x13ec30883af072e 0x25e41f3803e80d3) (w 0x1dbc4fb85df0056 0x361c21c83a700ce 0xc740cb804d118e 0x14b2094c61107e6)) (q (w 0x114409487a31412 0x1a446d870311be 0x22d44fd8b9501d2 0x21640d4861107e6) (w 0x65c0e58871039a 0x80c12b406991c6 0xd3c1c3815f13ee 0x2a8c1928abd043e)))) (q (q (q (w 0x134463819705ae 0x6ee0cc8aa48253 0xc740e5812900d2 0x1a630281970c22) (w 0x33840d38afd1545 0x75e0cb804d118e 0x184455181bb0895 0xc740eb804d118e)) (q (w 0x333434641bb832e 0x57c66785bb11b6 0x22d44fd8b9501d2 0x21c446e84fb0376) (w 0x65c0eb81cb00d2 0x231c3088523063a 0x1ffa034c8e3009a 0x69402688c70592))) (q (q (w 0x65a0ddc19713f6 0x75e02688c7054e 0x231c0eb81bb19c1 0x6ee03488d9009a) (w 0x231c0a687f9110d 0x4a20ebc197009a 0x231c16b83250272 0x6a40eb4129809a)) (q (w 0x23741f9812919c2 0x1a446c84f30376 0x134463812111c6 0x3844708611063a) (w 0x38610f81e480d3 0x27dc08985ab09c9 0x134463806911aa 0x2e641944121832e))))) (q (q (q (q (w 0x44c0ad8d7b0253 0x1f0c1858dc08273 0x58c46b82f50626 0x16cc02688c7032e) (w 0x1fac6c341bb91ba 0x238c3468451167e 0x16cc0dd846d16a2 0x22d40e6885911c2)) (q (w 0xef446d83bb074e 0x48401487ff11ba 0x27dc09c89fb034a 0x235c03488d5068e) (w 0x134463819702c6 0x238c5ca8a7c8377 0x21145a8868509d2 0x282449682f508da))) (q (q (w 0x11446c387a30f4a 0x235c0af870311be 0x73442c81cb02c6 0x16f446e83bb074e) (w 0x27ec0d280290ffe 0x4841de83470272 0x65c02688c713ee 0x4860dd806911aa)) (q (w 0x48409ccf7d19c1 0x231c0cb806911aa 0x11b476b4121809a 0x6ee0148a9d09ca) (w 0x3dec16b831d0251 0x235402688c7068e 0x3b6a094c19700d2 0x264c59c8859089a)))) (q (q (q (w 0x48446c81a907e6 0x4e40d2812913f6 0x221c1b1806911aa 0x65c0b188d7029a) (w 0x2a720ebc04d118e 0x333c3ff8a4b1c16 0x27ec0af81d711ba 0x6940b189f70252)) (q (w 0x231c03488d50272 0x2772094c197009a 0x1f4443888df0dea 0x2ce43df863b089a) (w 0x264c1f98aeb10b2 0x235409c81a50352 0x534443854100d2 0x231c0cb816311ae))) (q (q (w 0x75e09088d9009a 0x75c46e81bb0ffd 0x69444388d70a82 0x27dc0a681630346) (w 0x2364094842b13f6 0x235409c81a90242 0x134463819700d2 0x48623b84b680d3)) (q (w 0x10da094c3390649 0x1bc21c4139887e 0x68e23b852e832f 0x22c20d2c5b31225) (w 0xd0c0f241bb8516 0x3a445a41d7868a 0x24201421f90e2 0x23344b488b2854f)))))))) (q (q (q (q (q (q (q (w 0x11dc26942c99352 0x186c20c8b608617 0x19dc1a685fc8627 0xd1638d86ec863b) (w 0x133a1a3c3ad0b95 0x36521a5c4fb01ce 0x151c4a943978a8e 0xf4e1238ee4875b)) (q (w 0x1ea40d084cb0879 0x1116684863c8857 0x112e23b83f30fc1 0x14bc0d0843509a5) (w 0x18ee5f88a808c23 0x19e6043802d0161 0x2692363c9270dd9 0x14aa019c033020a))) (q (q (w 0xfcc2c746f58a7e 0x14fc1f982488b1f 0x1c965498c5c8493 0x1cae0f081e30571) (w 0x6723a6c0230781 0x1fec376476f80fe 0x18a45c88b208efb 0x1e96226894e8f47)) (q (w 0xa5a3d9cb010bbd 0x14b23dbc29915ce 0xf543a647c38a82 0x1f563d486cc8e9b) (w 0x1b1a3f0c02d0055 0x288417a46c787e6 0x1fae23b8e428fcf 0x22aa3f7c8b9117e)))) (q (q (q (w 0x1fae45088a70fd6 0x1e623fccb3f11b5 0x22f2404c4eb09e2 0x200a418c8c314d2) (w 0x110c3cc48038faa 0x154461a44438892 0x20de553829c8893 0xebc422cad30d99)) (q (w 0x22ce0468cfe9133 0x211a466c04d1095 0x2b3c26649278d26 0x5a60b4853692ef) (w 0x25fe1b983750e1d 0xaea4c9cd131439 0x269638b829d0106 0xc7c14e804f0b59))) (q (q (w 0x26a6034863c8b5b 0x272648a85471121 0x16ba3bec77d0c25 0x3d445a49cb95d2) (w 0x275679e88d8939b 0x1d7a4fdcb330b4d 0xac466d4a07858a 0x134c24f84829427)) (q (w 0x106420f448389a2 0x1ea458084e4883f 0x281650285209443 0x4fa511c1cf1b7d) (w 0x41475e4a33805a 0x292e0648ef69483 0x4f40a083e5153d 0x294676e861a87cb))))) (q (q (q (q (w 0x69a2cec44d0b39 0x29c0504a698352 0x29e03f843c8143 0x29c619c82cd0649) (w 0x227253ecce30bf9 0x1a403380dd0ade 0x2a3604580831a5e 0xb347828db5052d)) (q (w 0x2a363808a8c859b 0x133a18ec5b30639 0x2754451481b9036 0x28a447e4a939f06) (w 0x2a7e1ca88a29453 0x21ac45484f51509 0x23547c183951cc2 0x45c08280dd0dfe))) (q (q (w 0x2a7a553cf3b0222 0x44445189d501ba 0x2a7e5538f3b020a 0x3cec54f87e91161) (w 0xebc18547e98e02 0x1f163e288d48617 0x1b3254fc41917bd 0x57c3f44aa780d2)) (q (w 0x2b9e1ca889c95a7 0x2b9a57dcdcf1145 0x1f2a57ecad301ba 0x2c0644e806901ba) (w 0xa7258bc1551c5d 0x1fa418f824d151a 0x1fa458b8afc951b 0x2b4c54688b10e02)))) (q (q (q (w 0x2a3657388b08fd3 0x2b4e6558d2b1201 0x2bf60d480a91a5d 0x2c5e0b381551471) (w 0x22945138e251351 0x93c30e48ab9156 0xe3e5c3838e944f 0x10ea590c33f1e05)) (q (w 0x1bc42b4b3388a2 0x2ce61f58ae090af 0xf1e1e383cb0cad 0xf2e0c989751715) (w 0x13d44bac0e909a1 0x7940fc846a9677 0x2d463da85fc88d7 0xca22ebc5d70bfd))) (q (q (w 0x11b426645ff8fd2 0xa40138aa28fd3 0x2e4e0108f4e96f7 0x23544708c3711ad) (w 0x23825ccc8dd11b6 0xc7646e88db063a 0x32ca5cdc3611c65 0x13cc49f4ba983c6)) (q (w 0x2f7e1038c0a9793 0xc8a5f8c4f30a55 0xebc3f445ff8bfe 0x7fc19f85fe8fd3) (w 0x219603788649807 0x46e249848d0235 0x221c44e81ad10b1 0x31e00480c6835b)))))) (q (q (q (q (q (w 0x2b324eac11f13a9 0x1c48d4acd8672 0x17e615b85f89237 0x6724b1c39112c5) (w 0x151c4d84c05809a 0x301e1cf8cc29363 0x2b0a543c007150d 0xe4c3ba4ac3809a)) (q (w 0x6ce1d081b28eeb 0x16b23b2c04d0ec9 0x1a47c345ad86c6 0xe4e1c9819c981b) (w 0xb2a18ec0690639 0x1a4038404d809a 0xb2e034858080e3 0x1ca2c0c24f0531))) (q (q (w 0xe443b140738d6e 0x2de60878b788ec7 0x33b2609c06919b1 0x13cc2144c498a1e) (w 0x2b5e07a8ad68853 0x139c0ae83bd0015 0x3202626c48d02c2 0x33ca628cc31077a)) (q (w 0xfac09c4c6586de 0x31ae34885a48273 0x175a4ddc9bb0a59 0x18a442043d987b2) (w 0x3d242248f688baf 0x1f546c248419096 0x321e5c887d098f7 0x23f44818a2914f9)))) (q (q (q (w 0x212c70085729207 0x3276413868894fb 0x2d82655c71d154d 0x12c0c84cb38ca2) (w 0x16920b6c17302da 0x8a466d4cb78666 0x91c3db4cbb9992 0x330e53281729983)) (q (w 0x332624882db0d1d 0x5ca5a0c21d1681 0x14c2034ccd809e 0x1c004808e99a3) (w 0x2e1e5c3819c99af 0x1b1a66ccdf711f5 0x215647888ff10aa 0x237a66fc44f1869))) (q (q (w 0x236c47188710b3a 0x1c743b7459d91b2 0x2d7c0ce476f8d9a 0x338649a8e4a96bf) (w 0x30aa671c4ad10b1 0x27e60fc89f9044a 0x339e0348ce31139 0x297a679c50110e1)) (q (w 0xb6c74e4cf5840e 0x34261d784cc99ff 0x1892685c1c51ed9 0x2942693c61b1b66) (w 0x2292528c5af1b76 0x2362695c8bd01ea 0x2fd4342454f8a9e 0x233e22688ce97eb))))) (q (q (q (q (w 0x2cb42008bbd09c1 0x31f2698cf77091a 0x10343ce4d479c8a 0xebc695479d886e) (w 0x2692695c4cf099a 0x111c73d49a584a2 0x259a6a5c52b0a42 0x293a6a9c56904ae)) (q (w 0x355619880f701de 0xa726aec6fd1c5d 0xb462f4d61840e 0xc9a6b4c0871ac7) (w 0x29ac6914327858a 0x2dd44184d7d8bca 0x236c64488e29063 0x28ec3764b7591be))) (q (q (w 0x32261f984389477 0xbee0a282fb027d 0x3b72525ca4b06c9 0x21cc3f34d8580a6) (w 0x10ae38e842a8fcf 0x236a6c9c23b1079 0x10b26cac8df136e 0x31ec46d4d9f80a6)) (q (w 0x25646464da380de 0x353c55d4db3874e 0x23ca55dc8a9115a 0x23e447a88e71cca) (w 0x22b427d886a9a9f 0x2e0e1a08b8290d7 0x237c42c880f1405 0x36260038d889407)))) (q (q (q (w 0x36d611c80770ec5 0x182a6dfc0ef1cb9 0x1732209c40b0826 0x276210dc21b0426) (w 0x12e26e0c2d90186 0x375c6f84dc38b76 0x121c28484e09b8f 0x37446728c0a9b9f)) (q (w 0x2d9a6ebc5bb0772 0x2d9e2438b3d1972 0x212a5d6cbad117d 0x8ec4b14cb989e6) (w 0x37b64b0819a9bd7 0x1a4c6facea911c9 0x14846f688330f0e 0x16444ea850100d2))) (q (q (w 0x21c40348c8701ca 0x32924eac8b511c6 0x3e4c7388d4301f2 0x37b640888c6990f) (w 0x28ea6fbc7a90879 0x271251dc069191a 0x34e441f4dff810a 0x31ec36688df0f52)) (q (w 0x380603488b111aa 0x2347008ba511b5 0x19c4e280210046 0x27126ffcdff10b2) (w 0x37fe6ff848d1796 0x1a41f58ad9107d 0x6f46944e0991ae 0x25ec559887111b2))))))) (q (q (q (w 0x239470486210c7e 0x25a4119880f0df6 0x2e9446d80670ec6 0x23403488b10042) (w 0x13a46ff808510b2 0x11b4011801f09ca 0x38246304e0b9796 0x14347a588d89c13)) (q (w 0x382446f8d9511c6 0x3826274806911ae 0x23944978d951415 0x3464341832d1c12) (w 0x382c45a8aa309de 0x13945e584e908da 0x2e9400f800500d2 0x2346ff80210046))) (w 0x23404288591c02 0x8c5d288db00ce 0xa0b8042 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,282281158557949450902709796903),(1,220453289410566),(10,10847144907794660253719),(25,6752269527285920596103),(26,65289410570967669760229511),(33,4612122900030191558685),(38,710612040883729926098629550094),(52,63),(53,8486515705333084250312),(56,1080943082385825830),(57,1035928528602734689),(60,86871888371745),(72,64986515096331602600542342),(73,95668115996815),(74,9335146994218279608473),(80,66498631664601462463430801),(83,1504242962169978911),(91,133605495619799),(96,981871590655582346),(98,73450582442805770187129014),(99,134156727279763),(103,10183021592041931055122),(108,544757697290793403921059741836),(112,101716906573991),(140,9187311814154826997899),(141,73450324165839400142561414),(144,517964540790104126),(148,824258249557745814),(156,183632469254214),(161,7416487435122425118868),(180,66499000698567076326113426),(182,544759510679549847462653100178),(183,120407194747014),(189,5973401625),(190,1558298803491717149),(193,8486497689285307326664),(203,1504246260973166609),(204,725166959570427995),(205,1288063580436160534),(206,1288063580436160526),(207,10551816850933027094542),(208,1288063580368977934),(209,1558308699096408138),(210,9150638968851158327395),(213,86871888822305),(214,86871888756769),(217,126458670014677),(221,11142617080943813640206),(235,136901614207129),(236,9150666050926625734753),(238,222104838832168),(261,8523413684433464967302),(262,1117019163707097185),(269,1612345298024603689),(271,100065759387671),(290,85768416796697),(292,4612167956919937654801),(298,8707921672960638042284),(301,34759827421229969580310534),(309,128452353101016640017219596),(312,11812593803),(313,10671595610),(318,623994324093756131316914692244),(319,8892389092256384262289),(321,3288653839),(339,119860459298963),(356,747786514375157185341655736334),(357,73448995856122863337988127),(358,72844680538322124993282214),(367,8929070911221921120426),(370,481935193276923918),(372,921139219441970303187357958226),(374,13355960682153648021546),(377,1013397337870090382),(378,190231216865362),(379,616567288136468207895427080342),(381,7969808679346279465096),(389,12618090917005437362198),(393,1062978719844090065),(396,97318524297328),(398,1089999768120098866),(403,37783396492986988307603485),(410,2103172047373022330904),(418,3022910),(419,13208337187768711700553),(421,12618117929806504124441),(422,3449203),(426,118760544583766),(427,1414163272303001642),(428,172627352576050),(429,172627352576042),(430,172627285393450),(451,102816753819818),(453,941344690761965702),(454,414381198463688751),(455,3357586677029776121870),(457,1288059732145463310),(458,25840670990358),(459,1094443435035156509),(462,220457719136328),(470,126039482614154373561286685),(475,100957333674372041076719688),(483,1657386792527667271),(485,30238650318862),(489,1058442131310518414),(491,12766200828187407769630),(492,131957033328807),(494,1094495120404390089),(495,8597196169225585631392),(496,7895918098815776399390),(498,66800678634040638034854036),(508,8276050094276458852959615952977930),(510,1053963273782313099),(514,1053963273782313164),(519,819742003801809030),(521,1630361895557537869),(522,162181455118376),(525,8929264586899236511901),(526,129207784546474),(527,7564079388915934544008),(528,75264598429064819509657769),(532,36574286124867380379582496),(533,129660504260977259612200974),(539,183623811153990),(540,183623811153934),(541,183623811121166),(542,183623408467982),(545,224307956056145),(546,522480784197009458),(548,4612122911575868964893),(549,4243233072146943557663),(564,131956429430928),(565,70729023460508926341406892),(577,846853145309220564801958363154),(587,8929215044004330766538),(589,10134610054),(597,9335146978823103701131),(598,34087008198673),(601,8929061901823307538601),(603,50583642456126),(604,16309305491),(607,7626485627525184335897074103386156),(608,73752592536779443454320793),(614,1540279456911474758),(615,1540279456911474710),(616,1540279456911376406),(617,1540278906820018198),(619,1053962170175938590),(620,73752592532275843088703636),(631,8486326530506415587471),(636,1098993770350174322),(641,36271058496239748084465688),(643,7932924208295196278922),(648,968361891486351498),(652,75263491412736369298186390),(655,9150634522432981614804),(656,1585320401054597152),(659,1558296054712647754),(660,29319845736440270149992480),(661,1585320401323098144),(662,190221686366282),(663,190221619183690),(665,16242155731),(677,1837521980522823709),(679,123155772473377),(683,37480131907821365445066780),(685,1058469622188753101),(692,1094478076094898315),(693,1585320401323032608),(694,1585320401323098192),(695,279240771163570190),(697,436899747295903776),(698,972895731106177048),(699,12987016787981636993041),(700,4612231017210124419128),(701,6973693518111768363158),(702,4612208489316584243260),(703,871585959133831136440144814112),(704,1058448728581857422),(705,29319845686886377241960470),(706,1558308699163549783),(707,12765664863547799699462),(708,6937411062853300212682059015684176),(709,120409073729670),(710,217903743633626957107138011150),(711,12322906979730530115598),(717,1288061931168718870),(718,74962256289213459215089696),(719,279253966913945622),(720,4464503913093844582425),(721,6862977020473640075402),(722,544999332492329016),(723,3539006),(726,842273747646144663),(747,309519165923789306921090285597),(757,1080917243057602622),(761,36271648864101102147436584),(762,8338468814851498491950),(764,8892371075658583056529),(766,3440702),(767,1121499123901980838),(768,76171477315281164759916679),(776,7018560560291902968519432794791958),(795,14020088496555383291949),(796,7707625169460437423097580949741640),(797,4612194984015327379516),(798,3407934),(803,1058458625931321514),(805,76171182140358783877128334),(807,224308023345251),(823,1058442681200779430),(828,62870636662092568835793031),(837,1089990971020664967),(838,1843312),(850,12618009843415447429145),(851,1139547611231699122),(857,9150404784419448447030),(860,1139539913509134509),(867,486447589735514154),(869,1040455772025577647),(870,3506238),(872,1044962121572802695),(873,842274846687969448),(880,132506923163787),(884,9150688574425945243852),(886,3473470),(887,100957481266341228285886534),(888,1121523314097250473),(890,12987070831177367224352),(891,15090940898555117887506),(899,213856219643910),(900,13651153631026661179442),(901,216055242899462),(902,218254266155014),(903,213308745809960),(904,222652312666118),(905,224851335921670),(906,224853617901608),(907,96768768655499),(908,128658296430691),(909,3481969),(910,3514655),(911,3547451),(912,123709890977992),(914,9187573026233292767366),(916,972895727079022663),(917,131953543487662),(918,3383583),(919,1035946121862733958),(920,1292596872448065586),(922,32342123342418310018023438),(923,3579078221850168524829),(928,3318049),(929,216057524879400),(930,218256548134952),(931,220455571390504),(932,129206173704365),(933,3187043),(934,117661771554959),(935,11437526291494759424041),(937,3350823),(938,3186987),(939,32038452888361113923944458),(941,3350827),(942,3187015),(943,3959832618),(945,463901001343385614),(946,32342123342433154566053902),(947,279805883901564223847603159054),(948,1918682085339255078928),(950,1135043461982617785),(951,34088014839839),(952,3023159),(953,3449143),(954,2066283055127843823638),(955,3547447),(956,101167351980179),(958,481939041164967978),(959,4027015218),(960,544759813427198308464242081834),(961,3984978645767349035055),(963,13872496542762679066649),(964,1085496717980950733),(965,136355885244595),(966,3285347),(967,3099395317538511470598),(968,34458149440711615975153682),(969,222656742391880),(970,1288077325875019807),(971,11585118287070851620893),(972,224306009833544),(973,133056746512523),(974,826975986208353579167042306118),(976,8965941874773059690639),(977,4612208498113751007292),(978,4612194984015662923824),(979,3481935),(980,3514703),(981,3187027),(982,436897546527563793),(984,1612413468148555846),(985,12323470003356264169486),(986,3449175),(987,8486322025807343861928),(988,3514711),(990,132505379938449),(991,3383643),(992,846853145309220565352855535686),(993,1558298803491651613),(994,12618554848791562485782),(995,3514715),(997,34087008198678),(999,396364600662482975),(1002,2744382),(1003,119857237205085),(1004,614085967264501865862003212471),(1005,111225787617547597250273360),(1007,1824024375511933004),(1008,59847953079089831810809991),(1011,1089999767314554942),(1012,1540347077950373975),(1013,104581012674759269211103262),(1014,3481959),(1015,104580717454776701725368374),(1016,940939013525403965817992208413),(1017,36271648796553706417479720),(1018,118211593576471),(1019,3416427),(1020,13208904651218371756102),(1021,3481963),(1023,1058448728514674830),(1024,3911169165215450349574),(1025,3948067152569081397310),(1027,309521584070549423609117614102),(1028,1837521980254511180),(1029,824256600088977543),(1030,2842959),(1031,131951059410991),(1032,102813330579489),(1033,96217938935951),(1034,136351858450599),(1035,6494024117452704669832),(1036,183624683593798),(1037,35063091916325800731099158),(1041,1558304301452582941),(1043,102266997989527),(1045,120410952949911),(1046,1058442130840871051),(1047,3449191),(1048,7626800098753644282063944331755574),(1050,126455515504777),(1051,8486322025257252274310),(1053,4612231017210392854588),(1054,4027015210),(1055,1974368),(1056,623986463087249792682428973088),(1057,508960090381549630),(1058,396364600662540310),(1059,563013732344234046),(1060,3383355),(1061,436897547735777312),(1062,4243215057748501389374),(1063,73148498570861897797746822),(1064,1008893188151312417),(1066,623994323983093688965452513322),(1067,819734300642762767),(1074,1116971880478400527),(1075,1134993977180651535),(1077,9150296712869919252510),(1078,963870386419859479),(1079,93469629595694),(1081,2842686),(1082,1058470171944280203),(1084,4612194984016132833342),(1086,1117015863091470423),(1090,4243233078742872473638),(1093,522480785270915134),(1094,9150593952648576835612),(1099,1139513522008703144),(1100,463919145969762326),(1109,73148646198826344638726174),(1113,968370137890807943),(1115,4464634545523806371902),(1124,1080950778497736734),(1125,3579082722150455705617),(1126,436897547735752736),(1127,1080966171660525626),(1142,123155504037921),(1143,138548934877277),(1153,599233709661082646261868773414),(1155,1288059732078338073),(1165,1035948325248360595),(1166,9298275989428407902297),(1167,1094495120471548102),(1168,95667176218673),(1169,1504264404458881094),(1170,14832836817),(1171,4612231017211466842174),(1172,9150621011627119288416),(1173,9150666047626010296409),(1174,3449209),(1175,1974396),(1176,36574286196931021798768688),(1177,1094503917638443206),(1178,119311441690777),(1179,4612194984013112664081),(1180,100616522227758),(1181,3473467),(1182,65289853522512868277403784),(1183,13872496542763753201752),(1184,58830046847038),(1185,4612194984015730008106),(1186,940939006552453628518105317419),(1187,4685796227187585439156907138277398),(1188,481935743771099198),(1189,481918149437308975),(1190,1040455773166362759),(1191,4612194984014522073136),(1192,1751930493697449994),(1193,126039482614154373628649532),(1194,7708187196958688130282974519984208),(1195,990912328639283339),(1196,74962367014719950362837190),(1197,3023183),(1198,508963936658645009),(1199,1094475876802961555),(1200,3547423),(1201,11142297321521979711530),(1202,279249568330498086),(1203,1094478076094898346),(1204,463901001410535438),(1205,279240771163570193),(1206,87971601735822),(1207,108205613165563492789141574),(1208,106394622395774242019573792),(1209,76171477315281164759933111),(1210,12617969311017995788313),(1211,6936809416135599331503817682403334),(1212,128104850071694),(1213,968386083359498375),(1214,14630608971),(1215,1747465378990456861),(1216,11142315338119512449038),(1217,100616455315603),(1218,1044962120431952007),(1219,1094477525801844870),(1220,1013397337400287374),(1221,14020088512500382261301),(1222,4237642543515028428393852329292736487647207468),(1223,109962371203209),(1224,118211527385238),(1225,8523413676186657964167),(1226,63145794036037720617211347521329856569),(1227,88521223381088),(1228,121504357154906),(1229,1044962122311065775),(1230,63225945612343),(1231,1013428124329910414),(1232,1080963972637270070),(1233,65289669010057027776749704),(1234,72544219934816898037104779),(1235,3514721),(1236,416),(1237,120407060529286),(1238,14698127494),(1239,2515318406800869481697668424515616),(1240,4612167953619255377949),(1241,3416379),(1242,86320656105530),(1243,4464621029226359275576),(1244,12550643846),(1245,414381198866464782),(1246,87421711696006),(1247,10671595654),(1248,3099395317540793450536),(1249,3481903),(1250,14698143878),(1251,299607786669183913019509448718),(1252,9298212941231439978587),(1253,8302025739450220544153),(1254,100061396852759),(1255,623996742166819330510323900585),(1256,4612208498113751253054),(1257,3547439),(1258,9150404799262721056799),(1259,96218878451851),(1260,1040432131183337622),(1261,9150593984536427307062),(1262,1974392),(1263,3416445),(1264,4427475311459307946008),(1265,56831271429371022594851252093598662687),(1266,213310893555784),(1267,56826413437437686706446470),(1268,1013431426757615773),(1269,134156727574675),(1270,102815008637062),(1271,87421443252359),(1272,103366643826827),(1273,842269349062525062),(1274,986407080079843475),(1275,12550660230),(1276,8966176068551893704873),(1277,279253416822489110),(1278,1062978718233223343),(1279,1094504467595583658),(1280,65288783476248604570755208),(1281,13577884581334025592879),(1282,1508759207389298720),(1283,63225878470698),(1284,3416411),(1285,1094503912738775175),(1286,138546586230899),(1287,1094503917571162290),(1288,1896072624640409638),(1289,1085494515534741673),(1290,1085494517078286505),(1291,1013431425952071838),(1292,5111781311527983705351631355232316),(1293,1044962120432017583),(1294,1040432130981970062),(1295,15100354663),(1296,15828279310969874284558),(1297,65289410557456870878118033),(1298,13208413754460270542886),(1299,1062978719843836079),(1300,8634112177563386011744),(1301,65289927187904618030137497),(1302,972895731307503763),(1303,118211795427475),(1304,12987070831177165439005),(1305,65287897906426778783719559),(1306,8929264587446643253417),(1307,36573880323514957748928556),(1308,1135030266030686301),(1309,126458199097358),(1310,1135039063399211180),(1311,968361891486376071),(1312,100615582834826),(1313,109412398870107955571154991),(1314,544992735422562360),(1315,871585959134110364018242494496),(1316,118208171532426),(1317,65893393987035604224016527),(1318,17833685210871661313736710),(1319,1918659564040838266886),(1320,584378731273543600310540959904),(1321,13208332681419566800943),(1322,9298275992726473170974),(1323,3416435),(1324,91277847263391892178780174),(1325,1612380482732572742),(1326,57128534099272615930806408),(1327,8633913992245169733770),(1328,8633859946850014077069),(1329,4612122915973915475997),(1330,15772434571),(1331,129207784038539),(1332,87421241901089),(1333,1508768004556062768),(1334,1094503367077224661),(1335,896313094615187591),(1336,842273747780182166),(1337,103915594293390),(1338,1058448728514699406),(1339,1080983763846643793),(1340,309521584070576447957808676896),(1341,186372858675272),(1342,76168082668444313947979808),(1343,7416487435123968778406),(1344,14020088508102268911676),(1345,1094493471136538771),(1346,508960090112901152),(1347,1035928531287400595),(1348,73450766923757856256327884),(1349,1035946125889290374),(1350,95668115079190),(1351,10671407194),(1352,1135043461982617789),(1353,123155906756641),(1354,13577366650333239574576),(1355,1013431426891849943),(1356,85770296074299),(1357,96768768598155),(1358,118211594215559),(1359,129206643695786),(1360,842273747646120104),(1361,1094477526070509718),(1362,1843324),(1363,428),(1364,118211594494102),(1365,10671513690),(1366,119311374540934),(1367,1080963428250878096),(1368,2072688),(1369,123709622509772),(1370,4464621029225822404656),(1371,981900729727025290),(1372,1094495120471548054),(1373,886440030384621453999480692766),(1374,136351858401432),(1375,129755929460842),(1376,133605831188693),(1377,32437740757014),(1378,968374535333232778),(1379,118209782145162),(1380,1094498968359362743),(1381,124807925784691),(1382,100617461899411),(1383,27506272503542194532073478),(1384,824254950485975175),(1385,131956428898385),(1386,1035927980456927274),(1387,12618036865013211652127),(1388,4612122917624525439038),(1389,3357685765020355543046),(1390,1121520016703504534),(1391,65893947393870761792094364),(1392,13356005721448725102666),(1393,109412682498185),(1394,1099011915513651410),(1395,86864572973078),(1396,123709622419609),(1397,190222693007451),(1398,73448995856160252103032966),(1399,134702725243050),(1400,1013397337601589383),(1401,7933050323380293140618),(1402,515043509127709532471063355532),(1403,1558314197057232970),(1404,10551816850933027094545),(1405,9298167939323516395550),(1406,67706339863979995392180257),(1407,1139539913509396685),(1408,10604437536),(1409,1099011914909311159),(1410,13577312604388663763017),(1411,1585329197751697440),(1412,1657386792527921249),(1413,1085494518957400233),(1414,1585333595798052896),(1415,995413729243398294),(1416,1035925232752582790),(1417,9298276039463033012434),(1418,8966176068551625236614),(1419,1135030263950172253),(1420,1504246260704862239),(1421,1585320401255899168),(1422,100616656593031),(1423,4612122917624927993888),(1424,9187573050422951600297),(1425,7707895048851962056212470370631696),(1426,1035946675981140168),(1427,64987511270063823201181838),(1428,963857191877664907),(1429,1585329197751664672),(1430,118761685926023),(1431,103916131229846),(1432,1414199006430904349),(1433,1504264402646474766),(1434,109413756493959),(1435,8966171585845403492552),(1436,13356357008817132494946),(1437,12618009843414642122777),(1438,133605831123122),(1439,13208413754460270772294),(1440,100617193595030),(1441,116010826260627),(1442,129207784259659),(1443,1040455771153162409),(1444,1121523315976364201),(1445,1121529913046130869),(1446,8966176093294126874824),(1447,1044962122311319752),(1448,2809918),(1449,534855084408654759800486330503),(1450,61147003124512628533347499552801423432),(1451,96768433111086),(1452,8523368657782637453447),(1453,3357699280217485934598),(1454,11437373169657520209951),(1455,29319698112933787565547534),(1456,1062978719844090060),(1457,12322934004627232448586),(1458,98416425255046),(1459,8966135551550423122054),(1460,1288063580436160529),(1461,10551947470165694996502),(1462,4169297461117792280593),(1463,101716571013289),(1464,9298240005717674393659),(1465,3210111812980367835146),(1466,13577920662914648899632),(1467,100615985488010),(1468,1035946124077547667),(1469,1094484123408851079),(1470,4464548965584940433470),(1471,1288063581442793494),(1472,534854175943384603354314457224),(1473,1121523313090437255),(1474,195164521971718),(1475,34087008198670),(1476,127000640020519),(1477,34086941016078),(1478,119859250954375),(1479,4169297461117725122577),(1480,3383358),(1481,1094477526070321287),(1482,136351656902713),(1483,1040449725516931207),(1484,111834567592453645356679218),(1485,986392234793762991),(1486,842274846889312426),(1487,12766281934770598281308),(1488,1032518163946133988450207678524),(1489,13872496542763753201720),(1490,1094503917571063974),(1491,74961665934843113161072789),(1492,9335142475223409205418),(1493,1540340479873966102),(1494,8634112154473641828406),(1495,9298240006267967611082),(1496,76171292834334579537576138),(1497,14020088512500852293692),(1498,96768768688274),(1499,27506272508045244336586758),(1500,3357699280767241740306),(1501,118761685377159),(1502,10134569094),(1503,87971601694743),(1504,37783101318056363772248104),(1505,13577366650333239771216),(1506,1135036313881665675),(1507,12765709898993713274909),(1508,113643491678320666228826199),(1509,118211594018951),(1510,972895731106177177),(1511,139103053611165),(1512,13356005721448725102683),(1513,12618090910408166268998),(1514,113652604392412726822567977),(1515,114852565094406983399596124),(1516,8929206035155875692742),(1517,8966203116541158547657),(1518,1666456668710273139),(1519,1040455772226838663),(1520,8855491084563197567006),(1521,972895730300870809),(1522,76171477315286115515269330),(1523,1094504467595583690),(1524,931043344219167655751412547668),(1525,1139544311555875029),(1526,972895730301067417),(1527,1139544311555596466),(1528,12987052816778924843040),(1529,58827831918639),(1530,623995533241026763870011367643),(1531,190221686366290),(1532,120407060463750),(1533,986406530055225478),(1534,118207567044679),(1535,1630361895557636173),(1536,8634058056299780292622),(1537,1121499123834757255),(1538,1288061931168718862),(1539,118210990121095),(1540,129207784661131),(1541,127008761258150),(1542,1360173952038944806),(1543,1040450275608019079),(1544,972895730502393991),(1545,1116992773346967574),(1546,1139544311555645621),(1547,8929282601297611768013),(1548,101167351906451),(1549,1053939631262097546),(1550,225331384385906642155947089938),(1551,58830046847035),(1552,76171182131347189529133243),(1553,13577366650333038387277),(1554,1657393389933232205),(1555,8929264583050610270409),(1556,118761684885527),(1557,1094477526137757862),(1558,139100906021032),(1559,121510733349021),(1560,1040450275608092807),(1561,972895730300870791),(1562,436899746759032864),(1563,111829881547431942942285874),(1564,8560329705972183711912),(1565,8929061901822569136274),(1566,8929264565456209174663),(1567,12618090908207934595091),(1568,8670987640872774353070),(1569,1040428282691068039),(1570,12987070831177098764368),(1571,8966176092743431536844),(1572,8966131050149953347719),(1573,10551929453568162258958),(1574,8966158071747717619862),(1575,111229698818183583327068231),(1576,74962256293718162582790279),(1577,65288746528717261354746001),(1578,1058449279075877039),(1579,1094498968963309715),(1580,12617969311018801094687),(1581,13577366650333239771233),(1582,1121529911972421813),(1583,53199119357155448965939336),(1584,8670987639222433071242),(1585,118210788769875),(1586,14020088509751536082989),(1587,13208413748962376736809),(1588,1504264404458881038),(1589,1103448435065339960),(1590,36272091640008665385730100),(1591,127006881923177),(1592,12618090910408166268950),(1593,1094493471136735379),(1594,8965964399369407144070),(1595,1117015867454570701),(1596,1099011914909573335),(1597,4169428079252894523406),(1598,11437373169657520111647),(1599,1089990971155439762),(1600,9150666051479267909830),(1601,968374537145409671),(1602,968386083359547545),(1603,8892118861434395500689),(1604,1504261105521393678),(1605,532370438769445160685529145479),(1606,15436791879),(1607,824246703410585742),(1608,1135030266232520905),(1609,1657386792259428400),(1610,1117024664621359281),(1611,37783396502006285545832488),(1612,116009685147786),(1613,68613440138143526198296711),(1614,9003105598140916899991),(1615,87421711630470),(1616,1013428126947156118),(1617,648596970684858415),(1618,11476811910),(1619,1094503917571096746),(1620,14020088505352482938909),(1621,287),(1622,37783396483989687744757812),(1623,103916399558813),(1624,14020088496554242416693),(1625,76171182131347190468673708),(1626,123709890822301),(1627,4464634531777159290905),(1628,4464548962835691454496),(1629,1040455770481967273),(1630,1085463728873414798),(1631,1094503917571219669),(1632,71032878224385271357874344),(1633,8670987648018525962386),(1634,120960977551507),(1635,1085463728604979342),(1636,1094498968694907027),(1637,1630361895557619754),(1638,981886983952547983),(1639,8670987648018593210506),(1640,128657491845263),(1641,8117414157133615882380),(1642,1121529913046163637),(1643,86871284777103),(1644,1135035763588563019),(1645,1040428282691272873),(1646,103366643761299),(1647,436899745550827537),(1648,64987289796530653948436616),(1649,79168998211615),(1650,972895730300936330),(1651,10604380192),(1652,194075815280699),(1653,8966135548799832473746),(1654,1094495120471548039),(1655,8633913992245505474702),(1656,1053944579131490446),(1657,83571004678233),(1658,70730683680983608022089863),(1659,1094498968963571890),(1660,1094498968963571893),(1661,73450582456316567458594962),(1662,1040432681274695830),(1663,1099011914439549075),(1664,1040449725651321031),(1665,1666447868322136114),(1666,118761349890134),(1667,129204025663563),(1668,1540287703315832914),(1669,824246153520488583),(1670,11437499272096421175334),(1671,1035946125889290383),(1672,599232499111764944048062873743),(1673,127008760782983),(1674,1040450275608436886),(1675,1040455769877831815),(1676,828762947891486858),(1677,11585118260682304167978),(1678,9298140864396686942298),(1679,8633913987295756763182),(1680,86871082655759),(1681,1504258906229702670),(1682,1657386792259026961),(1683,1058470170803470504),(1684,9298140851200600817696),(1685,103371643899066700337438802),(1686,67707520536664406315245599),(1687,123155906691105),(1688,8966176086696251818199),(1689,1085496717980573866),(1690,14631403723),(1691,968389380887666823),(1692,12322888965331752443921),(1693,1139513522210095274),(1694,10603585551),(1695,17531121683048928624328710),(1696,788217906391597191),(1697,788217906391621767),(1698,127008760971335),(1699,12359710373342997692447),(1700,86871083442310),(1701,15054128499941815549984),(1702,846779546095444138),(1703,7261716727097430492021553269448794),(1704,15089576277628300705802),(1705,73450877464594764998754476),(1706,299607785746815195682787483658),(1707,9298276030114432434290),(1708,995415378779332754),(1709,1094503917638443174),(1710,139098825392161),(1711,1040455773099180166),(1712,1040427732599685255),(1713,435807185773817442327222927495),(1714,1139539913509036205),(1715,833262149740863630),(1716,435807790716356108556700885127),(1717,1008893736698773562),(1718,1013397337601654926),(1719,9298276039463032750258),(1720,1121493625538412688),(1721,73146875099735434166681735),(1722,73450914547254989904601288),(1723,8670811983992216232071),(1724,833266548525547670),(1725,1094477526137757831),(1726,36574175471421786637598734),(1727,96768768491654),(1728,6899911046515666509959),(1729,12483739711),(1730,121510666264719),(1731,1504261105521393734),(1732,1094501167717859475),(1733,134154512908402),(1734,1135028616763613340),(1735,6899906538516516028551),(1736,1044962118284271751),(1737,58827899101231),(1738,8855473049821239558200),(1739,124258908258418),(1740,2072672),(1741,7932924198398517723281),(1742,136901614297260),(1743,71334740861516985543000203),(1744,9799065734),(1745,8486011228497203421201),(1746,65289927304997658451706002),(1747,1040455770549117063),(1748,792729753027223687),(1749,96217066512527),(1750,6494042137350181625991),(1751,123709286916241),(1752,96768768532615),(1753,74962367014719949221986375),(1754,463903200903553035),(1755,132503232192687),(1756,13356577678601401155626),(1757,129758144512139),(1758,13577348635934797389872),(1759,93694961032858202682998803),(1760,1094501715326394515),(1761,133606435250323),(1762,11585037196439035723823),(1763,74962256293718160435363990),(1764,1117024664621359272),(1765,131957033476281),(1766,13355929156955920621615),(1767,1094492921246458006),(1768,1094503917571219657),(1769,1121523315976298665),(1770,614090803558139179633424580776),(1771,8966176092743297212554),(1772,8043744303020015943879),(1773,76171477315281164491440278),(1774,56221839824645732097507474),(1775,1121524412602171542),(1776,119861063278730),(1777,8892398125847945208020),(1778,981896331680530578),(1779,1058444880224018600),(1780,792729751819272330),(1781,91277847448039477437923375),(1782,73673789095969),(1783,13208337187767973240879),(1784,9150666051479267508390),(1785,131955691233424),(1786,8322293841),(1787,235850210787342),(1788,118761685434515),(1789,108203104088588605979025455),(1790,8929061902373466046630),(1791,1094503916765438095),(1793,1873559573903409184),(1794,8744810635517526139046),(1795,1040432130981437511),(1798,6789226074074862731402),(1799,73449032767654550889013386),(1801,1013406134097330321),(1803,1053967119656853683),(1804,114852565094406981922807837),(1805,76171182140359338062487722),(1806,101167351849095),(1808,11142315338119512449041),(1809,129753781329995),(1811,1058470169125691562),(1812,9298240006267967250602),(1814,1040432681274720431),(1815,123155906789409),(1816,13208413754460270772262),(1817,986391134543929514),(1818,62476251402708055010567876863376916520),(1819,11437499272096421175318),(1820,409868252719071246),(1821,846779546028318867),(1822,828762948898177171),(1823,1008926170479853643),(1824,118761685925911),(1825,190222692999250),(1827,1094502817254269129),(1829,65289927079803932852248712),(1830,1585333595798208585),(1833,1121529911972405426),(1834,1008893184392421391),(1835,73450914497709894297575559),(1836,1085496717511073962),(1837,1135036313881682090),(1839,118207768879242),(1842,108203325485551235583762519),(1843,1080965627274182828),(1844,109412398870107956040917039),(1845,594274089419844137426158207116),(1846,1099011913835569335),(1847,118761685672083),(1849,8744693534779314937998),(1850,1824026575072108616),(1852,98967926202513),(1853,1837537373954220104),(1855,6863017558368784269427),(1856,222109000056931),(1857,15089702393262884872232),(1858,74962256293718159898493070),(1859,1842038771873669164),(1860,123617277286611945135743031),(1861,9150666051479267631279),(1862,102814874419334),(1863,111225787617547597250011184),(1864,1058470169058599051),(1865,1040455773099180175),(1866,117581244339748101895807014),(1867,1914089222441812010),(1873,8966135553199758000274),(1876,16979337297),(1877,1040432681274564746),(1878,3911169165217732329512),(1879,1823983689688825871),(1881,8966176092743229816966),(1882,1062978718233125037),(1883,1040432681274704047),(1884,12987070839973862924320),(1887,65289410679054060817121425),(1888,1139544311555612853),(1892,8929061902373466005673),(1894,65288746582760457151651976),(1895,9298276025712023183453),(1896,106394622792077815088644128),(1897,12618523254323059023903),(1898,96768164479022),(1902,121510666264714),(1908,10551974491763392094230),(1911,132503232192657),(1912,16106922065),(1913,9664061455),(1914,9298140877039728304144),(1919,1053921483749416976),(1920,8043744286519219970071),(1922,1085468127255675049),(1923,119857371906183),(1924,134702188298408),(1925,119859250970759),(1926,321263112565330333312722423503567937839244),(1927,55617266144289887205113992),(1929,65288783476248604570755222),(1934,9150566911255912357917),(1935,1116994424628740273),(1937,8634098644228005576842),(1938,65289853400915678606860438),(1939,111829881506892948957519927),(1940,9298212975316300472413),(1942,98967926169768),(1944,931005871798913197877985361976),(1945,931005871798895159290219675704),(1946,65288156192370657376403591),(1948,837756396002205711),(1949,842273747645841542),(1951,1139514621117661341),(1960,8486470663287348846742),(1961,9298276039463033053394),(1962,9150593986187239162008),(1963,599232500034174211926862971030),(1964,12322934004627232448526),(1966,1103514962096447634),(1967,3874072990348069928984),(1968,111225640025575111036100625),(1970,1040455771018895529),(1971,34456636605016344422055954),(1974,824246703410520199),(1975,1094495120403849351),(1977,74962256293718160435437736),(1979,1094495670428688586),(1985,86871619936289),(1986,945838393240854617),(1993,788217356233130129),(1995,8929174493463661822102),(1997,15704219723)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2567410 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2e2a700c9610341 0xe5c4724b8b80d2 0x24c04c86fd0382 0x3b411c870d0e7a) (w 0x2a8c463838f01ce 0x345c580f5116a 0x282c44e8067003e 0x1a401088b111aa)) (q (w 0x9947b3470d91b2 0xa34144835d03d6 0x16644bb41eb86b6 0x28ec69183ed088e) (w 0x7ac11c870d191a 0x22d455188c7071e 0x1ee45c580f501da 0x1b344e9871f0f52))) (q (q (w 0x19b403388b10b4e 0x227400f800d00d2 0x236c46a88d71416 0x7ae0108023174a) (w 0x216403481b519c5 0x1a46d1868c8e1b 0x338e5a884d292ef 0x2164386897711b1)) (q (w 0x2e9446a81eb010e 0x282c44e80210046 0x21c407283ca83d7 0x48c3818d948e1b) (w 0x2a8c463838f1716 0x1a4033870d116a 0x13a446b8a0b113a 0x14344718ca110e2)))) (q (q (q (w 0x2e940f5801f09ca 0x2162091c0210046 0x227403480870f5a 0x7c27284e91416) (w 0x8c09188d903d6 0x34a47548b5e8e1b 0x13a4505889d00ce 0x48c46c801f09ca)) (q (w 0x1eb6034802303d6 0xc4c3b3829f1a59 0x237c778867d0bca 0xdfc32186fb0de6) (w 0x238c46c88db00d2 0x239429f84b68ecf 0x24d428a80610ece 0x7c43d68e2f1526))) (q (q (w 0x5c0338b93116a 0x139446b889d11b6 0x23645e5846d003e 0x840118ba50246) (w 0x282c04980691162 0x3c2c0f580b70e1a 0x19c5c340939416 0x282c091c89d00d2)) (q (w 0x1c363ea8d2283d7 0x34223b3ca051a45 0x258460247ad96a2 0x146c5c049778b4e) (w 0x15642af87210356 0x10fc3864a058352 0x1eea386c0690b5e 0x1eb25afc4d11c02))))) (q (q (q (q (w 0x21c4574855b08da 0x1c342748b5f01ce 0x22740348c8d140a 0x6a45d288db11aa) (w 0x28160348b508f5b 0x348c23685991a11 0x1b341f587a90a6e 0x236c46a80691476)) (q (w 0x24c7b787ad11b2 0x8400b8023174a 0x282c0338007003e 0x2d7e0348b5103d6) (w 0xad45c3c33903c9 0x3bc469683e50066 0x348c0c58187087e 0x235403486cd0f52))) (q (q (w 0x158c46c81a911b6 0x348c1968d46830f 0x13442748599028a 0x61c45a80f503e2) (w 0x32344588b5f140a 0x34bc7178a93010e 0x7ac0d487ad11b2 0x22740498f6f11aa)) (q (w 0x8c5d288db1416 0x1c00f8021002e 0x13c5fc418780ce 0xe4390418b830e) (w 0x231c034897683d7 0x1c340f5813e87cb 0x38bc0d5855b15d2 0x19c04783e50352)))) (q (q (q (w 0x59405f80c3113a 0x62c027800b0926 0x27ea05fcdff030e 0x357c15e80f503ce) (w 0x124c62b868f116a 0x236c2dd8a670016 0x61c03484c3017e 0x2a05fcdff113a)) (q (w 0x61c2dd8a671b86 0x2c0618d0e8317 0x23542468187009e 0xc5205fc18b017e) (w 0x1f947438a450992 0x1bb43f685cd0b72 0x34ba0c5c5a70eee 0x32020f5c54f029e))) (q (q (w 0xe921f2c5db0d9e 0x2df2347ccbf1ba2 0x3d457c470d8a7e 0x1a414d8205116a) (w 0x13cc29087dd12c2 0x22d43a68a1a8f5b 0x130c3d680671896 0x13cc29087dd12c2)) (q (w 0x13cc3b3474d887e 0x1d3403788db11c6 0x19a421f889d1a5e 0x238c38188d90cca) (w 0x2e423a6c8590dfe 0x1eb63e8876780d2 0x13cc21f89778a42 0x1c0c46c86ff11c6)))))) (q (q (q (q (q (w 0x299e6a1800a9417 0x2a6c4388b5f8292 0x23640d4854f037a 0x13cc4bb4bf990b2) (w 0x1d345fc8a0a997f 0x69a3a6c7030cd2 0x6a454d896d1bd2 0x1d3433480891416)) (q (w 0x12bc2bc8d8a9417 0x794196881505fa 0xefc09e802b027e 0x36a46d880871ad2) (w 0x238c0348c43005a 0x1c3446b43bf81ae 0x10fc0348153102b 0x23644718a0b1c5e))) (q (q (w 0x1bfc37d88e50e06 0x2c0ab88149a5b 0x38bc54983bf1a5a 0x19a421f80690352) (w 0x13cc26186fb11ca 0x1c0c46c86ff11c6 0x282c3a687bd08c2 0x1bfc47184f312ee)) (q (w 0xefe21f870311b2 0x10fc381897711b1 0x21c537897a8e9b 0x21c440aca2f1afe) (w 0x1ef422e874d0a02 0x238c38188d90cd2 0x1d361df88d50dfe 0x25ee034853f1869)))) (q (q (q (w 0x10ea505c66904e1 0x53c1d3889d00de 0x21c446b8e5f09ca 0x13a428088870a7e) (w 0x212c2248c350f52 0x239442c80690d9a 0x282c21f88d911c6 0x1bec37f87030e9a)) (q (w 0x34ba3a6c3bf11aa 0x2a6c2884a0b97f2 0x205454945118112 0x282c3de845d0a22) (w 0xefc46a874d0352 0x26ea1dfc6690e06 0x235c29f80551c46 0x28cc005445d82ae))) (q (q (w 0x1424517845d1cbe 0xb479a445d81ae 0x14dc25789ad0a23 0xe9c64683eb0bbe) (w 0x1bb43d38b190872 0x235438688d70ac2 0x38bc54980d708ba 0x10fc034889d1a7a)) (q (w 0x235222ec1a911b2 0x69c46b8a490e1a 0x52c0348085029e 0x2f322b0c14b193e) (w 0x23544708509090e 0x37b41b88b7d1076 0x23bc0dc887113de 0x1ef422e8561110e))))) (q (q (q (q (w 0x23643328661087e 0x239437f88e30e06 0x1a41df88b10df6 0x318c25b41b98352) (w 0x235c29f870d11aa 0x3fc0d3814f0046 0x21c40a4814b0016 0x2164697854f037a)) (q (w 0x10fc03481a90372 0x1bfc471870311b2 0x235a0dcc6fb11ca 0x13a429f84e1090a) (w 0x1176034884b186a 0x40c43885011095 0x28822b0c8e300d2 0x19864258aa709d2))) (q (q (w 0x236421f8ef30ac2 0xefc45886ff0e06 0x2352332c1b900d2 0x10fc3328669997e) (w 0x1bfc471870311b2 0x37433046658372 0xe5665f88d5072a 0x238c38188d9087e)) (q (w 0x216403681b90dfe 0x198603483bf1162 0x198633086651139 0x238c334856108b9) (w 0x34f41ca445d91ca 0x19843de845d113a 0x238c1df88b10372 0x1c0c37f86fb11b2)))) (q (q (q (w 0x212a0dcc43f00d2 0x221a0dec44f037a 0x203c54a43959a16 0xd1432e43bf91be) (w 0x1586257813e88bb 0x19ec33b84771a39 0x2a8419c83208cc3 0x1ee426743219e5a)) (q (w 0x19a60038d728ccb 0x237a3a6c3391e1d 0x15de46c88590aee 0x3a8a2b0c4b50ac1) (w 0x205616b8ac90196 0xa5a4d6c4a10901 0x26ee1018243055a 0x22c436687a91631))) (q (q (w 0x227400581e513ae 0xe945178561003a 0x1a421f845f08b6 0x6b46298ca1074e) (w 0x424515833909c2 0x6ac717850f0352 0x42429984e09417 0x6ac2878a0b0b5e)) (q (w 0x1c8405b8e2f0352 0x6ac2878a0b0b5e 0x2e02510ce2f0352 0xf6c6c683b91236) (w 0x138437e84b11442 0x424650850f0b5e 0x6ac71781a91416 0x28860f08aae9417))))))) (q (q (q (q (q (q (w 0x1772515cb2d11a9 0x81c689829b0cce 0x29be7a98b2c9467 0x3a1254ac0251a2d) (w 0x371a54dcd13040e 0x8b46f84aaf8412 0x8bc3014bf98bba 0x1f5421d422f87ce)) (q (w 0x13a42798a2a87cf 0x318e0468d8e9457 0x187268bc1050cd1 0x3abc7404d1d9c36) (w 0x258e11d898112c6 0x1d2c75787630b6d 0xa84151870f03ba 0x258e11d8e6912c6))) (q (q (w 0x34b610584db19d5 0x2daa6a3c6c915c9 0x20ac6264b6b81ca 0x327664e86d69057) (w 0x1f8c34c85b51115 0xfd41f9871115b6 0x35ce1688ea29ad3 0x16ec6e18a6502e1)) (q (w 0x19c14987b29aff 0x1ece4ad8d248527 0x259a4adc94111fd 0x38a462a4d8f86fe) (w 0xcaa62ac24f1a3a 0x4446314d1d96ee 0x28c62798a3098c7 0x14ba5d5cbab0bbd)))) (q (q (q (w 0x1b343e387cb0176 0xebc27984d09b2b 0x9400f87fe9b47 0x374619983149b8f) (w 0x25d26f4c44d0891 0xd0c181497589f6 0xd041924ded81aa 0x11e407686109bff)) (q (w 0x1134264843a8c23 0xbc44ec4e01950a 0x80c10280729c13 0x8a410e85de9c17) (w 0x38461038d76843b 0x120a70ac2751739 0x1b4c71644838f5e 0xa5c1668a13055a))) (q (q (w 0x38541b246d3840a 0x385610282971c5a 0x177c21c85e314d5 0xfac42c802308a2) (w 0x9d43a482ab13ce 0x1ffc03382251542 0x237c1028297053e 0x33f2369c24f0da6)) (q (w 0x93c70a86d30b5a 0xa4e2f182928b5b 0x2764369c49b1439 0x279c1288bbc93cf) (w 0x13ec52249e793b2 0x23542f18d9d11c6 0x320c2d185df10e2 0x14013801f020a))))) (q (q (q (q (w 0x2764716832d13ce 0x279e2d6820500d2 0x1d7a535c0691489 0x2c5688d9d8466) (w 0x231c1028c3b15a3 0x38562d689e7057a 0x385270dc0c913cd 0x64c70d8c3b1652)) (q (w 0x2ca608f85ad040a 0x237c70ac7d51665 0xf0442c83d50cd6 0x286c0338089074e) (w 0x8b45b786150536 0xbc41a78b471682 0x30f44168b651a32 0x1a435b8b29113a))) (q (q (w 0x47c2d689e7040a 0x1e9c149865c8c2b 0x114442486ed100a 0x237c149c859053e) (w 0xa5c6db8b298556 0xcfc0f282470b46 0x1a400482cf1bfa 0x16b44f388c7040a)) (q (w 0x2b425b7c61511c6 0x7840f186ff134a 0x238c5b782e11876 0xaf446382050c2a) (w 0xa4a30ac5ad13ce 0x79446f8a1d0556 0x1a41678db71e5a 0x16b425989e7118e)))) (q (q (q (w 0x94436942939162 0x8141498c3b0016 0x16b430a88711a2e 0xcf46f342939162) (w 0xa4c75b829705e2 0x279c102861510e2 0x8b457642939162 0x81475b82971b4e)) (q (w 0x79413c89fe8c2b 0xb4430a82291e5a 0x279c1028d5b0b76 0x14c32f861e8c2b) (w 0x794167800b134a 0x8144cd894d1c4e 0x16b430a84b313ce 0x1a4c398461f943a))) (q (q (w 0x6c447188e5033e 0x21c437f86fb10b2 0x2d9408489a50106 0x30ec70e889d01ba) (w 0x79416782f11026 0x279c15e820500d2 0x19c2d6861511c2 0x174c6e584e28da7)) (q (w 0x1b4c1568b288ba7 0x1a450e861f0b62 0x16b430a84b3118e 0xb3c5628c3a8c3f) (w 0x12cc30f82511e5a 0x18544f385ad040a 0x209c0648c3a859f 0x185414982cf1d6e)))))) (q (q (q (q (q (w 0x22c410285ad13ce 0x29142748e6e8527 0x81403488e31abe 0x1704689899b0bc6) (w 0x22c475b832d0526 0x10f44fa897c859f 0xa4c46e82051abe 0x1e9c45886cb074e)) (q (w 0x1a416786d50dda 0x170468980671336 0x2c4588eb70526 0x170414880511a26) (w 0x81467788b10526 0xa461b188b10526 0x2af2167c24d1779 0x12ce12c800b01f6))) (q (q (w 0x3cb438b85071abd 0x276401382050676 0xa447168b470d96 0x16b645882930b82) (w 0xb3c2d680550965 0xa444ec8e2d004e 0x22c414985c10d96 0x42438188508523)) (q (w 0x22c6af889d12d6 0x3744c98a1d00d2 0x32ec6f882b310b2 0xa4414b82930b82) (w 0x1632167c8b1040a 0x2354438889d09f6 0x2c08780fb0216 0x37c41598859059e)))) (q (q (q (w 0x1b2c1d3806911c6 0x264c65d8205052e 0x287403382930b82 0x357a167c8b10522) (w 0x2cca259c205021e 0x20c2c6c8590f66 0x1adc2fa84b30016 0x178c2e18305059e)) (q (w 0x264c36583a71336 0x287403382930b82 0x8141488297053e 0x163446f42cf9162) (w 0xbc40f28db70556 0xa7c1678cfd13b2 0x287414b8cbb00ce 0x1b2c2f183a70522))) (q (q (w 0x22c410285c11336 0x381c26842918526 0x12ce00f849a859f 0xbc46db8d9d052d) (w 0x2a8c4ec88c7057a 0x22c410282910966 0x3adc1688db68967 0x22c4259858d9c5a)) (q (w 0x2df446c44b38522 0x1be429c88e30dfa 0x23544a188e50de6 0x19fc34185d304de) (w 0x286c4638e0508d6 0x8c5c989d90b62 0x8cc0058db11b4e 0x81403482970e2e))))) (q (q (q (q (w 0xa4414988dd1162 0xd14692426f91be 0x216446f80690bc6 0x286c1d38e14868b) (w 0x22c4034829f068a 0xd1642c84b311be 0x2c0f18b9304b1 0xd1414b871704de)) (q (w 0xa443d08cd70526 0x237c22888b1040a 0x126a137c8590966 0x22c41378cfd1c3a) (w 0xe9c0348e1484df 0x237c15d82291436 0xa6c50e826d10b2 0xa5e458820504de))) (q (q (w 0x9bc1a2c0551439 0x11b44e3449b9162 0x141c736889d11aa 0x21c424d8a5f16ee) (w 0xbf419c89d911c6 0xac40f282d10dfe 0xa6c13682970b1a 0x814034826f143a)) (q (w 0x216414882931162 0xa5e037889c84df 0x19c52f8aa316ee 0x126e1128b868673) (w 0x12ce137829710b1 0x1ee43be843509a1 0x13ec6af86cd0b62 0x374259810110e2)))) (q (q (q (w 0x1411988dd00d2 0x81414888590672 0x22c41378067143a 0x2bb2259c8d50526) (w 0x287414889d91682 0x163645882050536 0x19fc3418aad1939 0x8a411286f11c5a)) (q (w 0x12cc4718d711eca 0xce4002824d0b1a 0x9b442c82910526 0x9bc033829b143a) (w 0xa5a114c8b1040a 0xa6c5a08297822a 0x276219cc20500ce 0xce40f282d1052e))) (q (q (w 0x287414d826d0452 0x81442c826f00ce 0xd12114c2911162 0xb444ec8ac70106) (w 0xaac15781e50522 0xb3a136c2291162 0x13ec3668a450f72 0x21c4471826d11aa)) (q (w 0x374196849b0676 0x79416889d91c5a 0x22c403482ab055e 0x2a136c2290522) (w 0x81438b82911b82 0x22c4114826d1886 0xa0402a82568453 0x8041168d5b03be)))))))) (q (q (q (q (q (q (q (w 0x1ee45d542578452 0x177a136c4fb154e 0x2e3c558426f89b6 0x259c0aa83f30712) (w 0x1a4182804d118e 0x77c0f0866d0b86 0x1ad214bc22900da 0xff4167c4bd0dd6)) (q (w 0x9bc344829711ae 0x21640d8806d033e 0x23740f080dd00d2 0x227411482011ab6) (w 0xb3c344406d822a 0x46e002811b07fa 0x1cd2026c04d0341 0x12c05681ab087e))) (q (q (w 0x134463804f02aa 0x8a42e18069060a 0x46c46b889d0cda 0x43c69e800b00da) (w 0x9b446a8115022e 0x8ac6ad88dd04ae 0x374114831b045a 0x238c10081e110e2)) (q (w 0x227406e8b8a809b 0x2372036c2291a7a 0x8a475988c717e6 0xaf408a81110402) (w 0x134615806d0646 0x250c46f404d8402 0x1be447285b10dfe 0x2d242dd88dd0476)))) (q (q (q (w 0x77c0268421118e 0x203c4c0404d8452 0x1a445b406d9de6 0x67e1b8883a8237) (w 0x361a12bc6930f45 0x1564544426d8faa 0x12646d2426f816e 0xb3e2d98bd0852f)) (q (w 0x311a18dc3710efd 0x238219cc5bb0f12 0x2d6c21b4345974a 0x226426984f10b32) (w 0x1b343dc87a9075e 0x10dc2cb852c8843 0x14ec29e89e48937 0x16360d48a3e8967))) (q (q (w 0x14f629e84410ad9 0xb1415f82c312c5 0x1bb45f989d30ff6 0x33dc47045ad8b4e) (w 0x17d63478d308ba7 0x185643d80e91181 0x187e39987a71631 0x365a072c0e510e1)) (q (w 0x19ce23685b10ce6 0xda61b482c106b1 0x1a0e05b8e470e41 0x184a365c46d0cc9) (w 0x8a211ec23d07ee 0x2a7414e46138502 0x252436d888a8da7 0x1a437687fb0c16))))) (q (q (q (q (w 0x362447046d587e6 0x237412b88de8db7 0x285c13746eb91ca 0xe9c59f816911b6) (w 0x247c24685b101fa 0xaf446b8cf71572 0x17f43bf8397105e 0x1c0438188e311be)) (q (w 0xdc41a880690a1e 0x38bc0d586fd11ca 0x14c43444169910e 0x189c34888dd0c42) (w 0x14e465486e51502 0x16c43fc426f86e2 0x122c59e8db3141e 0x237c6d7845f166e))) (q (q (w 0x1e8c46e453191c6 0x1c5e344855b0d22 0x8a4398cd9311b9 0x316445a8c8d1b66) (w 0x2ba438b846d099a 0x5a446a84e90a36 0xaf403485fd0f6a 0x23941b8889d0efe)) (q (w 0x237c44381ab0dfa 0x9bc2d7451b9c5e 0x5a40d4851b0a62 0x2e4441c85fd105e) (w 0x8cc3bf82bd00d2 0x1bf44728371107a 0x38bc46f8887035a 0x235a0b4ce2f0e02)))) (q (q (q (w 0x1bf44728169072e 0x38bc38188871c5e 0x9be3818e2e82d3 0x38d42d7843f17a9) (w 0x1b8c29c855315d2 0x1bac3498bb3182e 0x235c46a870111c6 0xb0445a87f11416)) (q (w 0x201441c89b31412 0x18f43bf899d125a 0x9bc46f85fd1722 0xdc40d4806911c2) (w 0x38bc0d586fd11ca 0x38ba0b4c169110e 0x8b40a3426f8e02 0x2b3a0a3c22f0c06))) (q (q (w 0xf2c1e38013008e 0x39b445a80f50f9e 0x8b623686910dba 0x8b44238cad0d81) (w 0x20142fe892d08de 0x18f4504852d1722 0x17bc74786c0845b 0x25fc38384750f32)) (q (w 0x3a1c19880110506 0x27c415e8311062e 0x37472f83cb0082 0x143c50584e1116a) (w 0x231c0d5822d11aa 0x17f43b9892d02d2 0xdcc1b38b91100a 0x28245e3846d06ea)))))) (q (q (q (q (q (w 0x239444380690c7a 0x236a116ce2f0dfa 0x23743488a1f15ca 0x18cc1f888470cae) (w 0x14b4236822d0816 0x38bc37e88e5178e 0x18f45048b91100a 0x11fa116c88700d2)) (q (w 0x1aec4bf8b5d0f56 0xaf461283f18be2 0x11b47368689116a 0x102e348839b0cda) (w 0x123472f855912ad 0x3c8a23acab91512 0x24cc2ed856913d6 0x31641d388b50bbe))) (q (q (w 0x1eac23a88d50f82 0x287c2f888db12fe 0x1a442058c250bc6 0xe6c3198ae9108e) (w 0x1ed43b9866d0812 0xd9c5c888050bfa 0x2a8c104858a8737 0x133c62c80dd116a)) (q (w 0x2b8421881a08817 0x237407a83f110f2 0x2b9445a85b1057a 0x1a7473686850d12) (w 0xfc6236866d0d22 0x2374656849d17c9 0xfc44e888470d82 0x24b4471840b08da)))) (q (q (q (w 0x1fec2fe87b50ee6 0xdcc366871d0dda 0xf1c3c943f191ca 0x85c19a81dd0f9e) (w 0x26dc34e86dd1b7a 0x59c1f84475916e 0x238c08f847511b6 0xdd41b98b91100a)) (q (w 0x59c72f437591ca 0x235428783f19572 0x8b446b839b06ea 0x9bc47181ab00d2) (w 0x231c71786fd11ca 0x8b644388df02d2 0x2c0c15e8b5d1169 0x1a4435e85b10d0e))) (q (q (w 0x1dcc31489d10c1a 0xdd637687fb0bfa 0x37407a8aa31169 0x34f460681a103ce) (w 0xdd446e824f1162 0x1c7437689c30466 0x2f021cdc0690d9a 0x1afc35e89950662)) (q (w 0x259c15e88b516ba 0x13b41cd847586ca 0x6ac1f888d509ee 0x231c71786fd11ca) (w 0x20142fe877302d2 0x13a40348b911072 0x11d627b84748737 0x23741278d3d1161))))) (q (q (q (q (w 0x68423a823306ea 0x20142fe8773098e 0x1b3438e8b911072 0x19721bac49f00d2) (w 0xcc41418bc1079a 0xc5c35f86bd132a 0x6844f882bd0622 0x138445a80dd1cbe)) (q (w 0x127c1ba88d51416 0xe6c46b8bc708da 0xd9c1b9822d09d2 0x239413788e30356) (w 0x5a44638e2f0dfa 0x20e440285fd0ee6 0x1c7431e8a091722 0x1a444388df0d9a))) (q (q (w 0x2cb458a8620845b 0x14b44a9846d07d6 0x143c1f888d7178e 0x28240b488c70356) (w 0x189c54088dd0c7a 0x2e4441c822d0dce 0x2394034888711be 0x22c21bace2f0dfa)) (q (w 0x18844fe823315aa 0x11b41f582d715ca 0x28245e3852d12a6 0x236c64687b08737) (w 0x2e021e6cae50d0a 0x134c01684e901ba 0x236c646800b1a12 0xfc646a81a902ce)))) (q (q (q (w 0x2f9c5fa83fb1395 0x122c6d783f10b76 0x235c67f83cd08da 0x189c65683750736) (w 0x1a4434e869f11ba 0x8b43728a810dce 0x238c0d581ad0352 0x38bc37e88e504de)) (q (w 0x1ed431e8169118e 0x2e4441c85fd105e 0x8b6034888711be 0x2c55182091919) (w 0x133c0b388b501ba 0x16bc2748c59099a 0x122c2468daf11aa 0xdd60b281a908da))) (q (q (w 0x117c21b8db314d9 0x102a1cdc43f1b5e 0x19c2ad85bd0856 0x145c5748b13083e) (w 0x23541cd85af09d2 0x59c005802d1892 0x5941ba853707d6 0x8b429c854711ae)) (q (w 0x1bb436687b50f4e 0x6b40d480690bfa 0x1bf4472826f0356 0x221c0b488c71c5e) (w 0x8b67178703113a 0x231a1bac45b1a69 0x2dc4463416982d2 0x9dc13a80d88737))))))) (q (q (q (q (q (q (w 0x11dc349888a879b 0x1514319884687e3 0x11d61fa852e8817 0x10e223fc7f911bd) (w 0x1abc572449f9772 0xab433744cd97ca 0xb1414289fa8a2f 0x2382142c391140e)) (q (w 0x1234470439193fe 0xb8633682e0891b 0x2382168c2d111c1 0x1aa447042d385a6) (w 0x14c635688e08a37 0x23822a9c68711c1 0x16ec47045598d0a 0x16ee33686b08b17))) (q (q (w 0x17022edc98711c1 0x19fc47045c18cda 0x17c633e88e08bdf 0x238224cc66d0931) (w 0x121c47046338d56 0x122e24588e0890f 0x2382249c49311c1 0x1a0447044918922)) (q (w 0xb5e16b88e08cdf 0x238216dc2db11c1 0x19b43cd42d985b2 0x16fe33685be8cfb) (w 0x238233fcac911c1 0x2a8c47046819626 0x1a1e5f288e08d0b 0x2382344c66d17b1)))) (q (q (q (w 0x2f6c47046a997d6 0x1ab649988e08d57 0x238204ac09511c1 0x2cf447046af9582) (w 0x1aee5f388e08d63 0x30f235ec66d184d 0x19b424b46bf8cda 0x1b9663988e0892f)) (q (w 0x238238bc66d182d 0x33ec470473392b2 0x1e6e67c88e08e6b 0x23823d0c66d1875) (w 0x335447047a39762 0x1ec63368d108f57 0x2382299c66d0a65 0x1a9c47047b393d6))) (q (q (w 0x1fe64b988e08d4f 0x2382413cd6f11c1 0x33b44704847969a 0x21ee63c88e090a3) (w 0x238245bcd7b11c1 0x259c470491f9606 0x24ce61588e0925b 0x23824a9c9cf11c1)) (q (w 0x3174470495997de 0x259e67588e092c7 0x23824b5ce5711c1 0xf7447049739572) (w 0x25f660a88e087bb 0x2382063c0c711c1 0x3b04470497f9696 0x264e75188e0930f))))) (q (q (q (q (w 0x23824cacca711c1 0x257c470499b9bb6 0xb2e16588e092bf 0x23824e3c66d1431) (w 0x19b47ab49cb95ca 0x279e70788e0939f 0x3b224f5cd7511c1 0x315c47049f18cda)) (q (w 0x1a2e336868a93f7 0x213a4fec66d1f2d 0x1804470484f8cda 0x12ae25588e08c03) (w 0x23824ffc66d1469 0x2dc47044b98972 0x31606288e0816f 0x2382505ca6d11c1))) (q (q (w 0x15a44704a179eee 0x286663a88e08ad3 0x238250dca8311c1 0x19b417b4397872e) (w 0xb7e33682de85ef 0x238251ace5311c1 0x283c47047258e4a 0x29166ad88e0941f)) (q (w 0x23823f5c66d0fd5 0x19b45cc4a5f9642 0xc76336831c94db 0x31fa1d6c3ad11c1) (w 0x19b44814a818cda 0x2a0e62688e09207 0x2382455c66d1155 0x2dec4704a899726)))) (q (q (q (w 0x2ab63368ba89547 0x23823f3c66d0fcd 0x354c4704ab99a62 0x2b1666488e09583) (w 0x2382564cdb311c1 0x363c47049f993f2 0x2b966eb88e095a3 0x2382576cd7311c1)) (q (w 0x1a3c4704b039b86 0x2c4e6bf88e08d1f 0x238205fc0bf11c1 0x34b447040938126) (w 0x19a63368668962b 0x2382590c66d1a2d 0x373c4704b2996ce 0x2cf63368f5c966f))) (q (q (w 0x2382537ca6f11c1 0x2054470482b9056 0x2d1e6a388e0902b 0x23820c3c18711c1) (w 0x19b420d4b4b9ede 0xa4633682908837 0xa5a026c04d11c1 0xce447042978cda)) (q (w 0x17d62fa88e08673 0x2382336c68311c1 0x1334470422d845a 0x6ee49081ba899b) (w 0x272228ec51d1d7d 0x11b425b468387e6 0x30d42748a7709c2 0x1a40d488550ae6)))))) (q (q (q (q (q (w 0x69c14e87ff0466 0x53451c86ff0226 0x58c04686f90e02 0x15cc25b88f091c3) (w 0x11b403481a91393 0x339454e8b4d89d2 0x1c0451c88e10052 0x58c0a680050df2)) (q (w 0x23860468113034e 0x16f4121897d03c9 0x27222c0c581176a 0x16ac5a649c980d2) (w 0x2a740468113034e 0x140148ce502c6 0x79413c86f2969b 0x225c1af82d30f16))) (q (q (w 0x14e451c8581051e 0x2a742d58a81169a 0x81c01481fb19ca 0x58c0a68007000a) (w 0x23840468113034e 0xa3e78e890483f7 0x28aa2c0c7d711b1 0x238c2b984b708da)) (q (w 0x325244bc8d911ae 0x160444b4b4d8cce 0x11b417a458180d2 0x1f1c2c085ab09c2) (w 0x1a40fd87ff0d9a 0x6a40b1814d11c2 0x7ee0468113034e 0x160646d82ed11ad)))) (q (q (q (w 0x2a722d5c7d715d5 0x1a44e348979502 0x1a42a3894091c3 0x57c0fd800a9283) (w 0x13a436b41fb82b6 0xdc44a2835a938f 0x2504443435b8a8e 0x23940b0814b11ae)) (q (w 0x204c67a494591ba 0x5244434b678016 0x1f1c5c8883906b6 0x231c31e89b30d9a) (w 0x25145b38aab03f6 0x7ec4728d8311ba 0x2b7437a88d88c7b 0x13a43c288e3134e))) (q (q (w 0xb142708b31064e 0x52458180cb110e 0x231c472815d11ae 0xfa193ca4903f6) (w 0xf8c10e81370146 0x69c14d802b0bbe 0x204c10383bd1862 0xfe52483270016)) (q (w 0x52c44383711339 0xfc47281fb118e 0x28c2c58bc48147 0x20da01fc63d007e) (w 0x22e002808b04a2 0x3a5a051c2c50b3d 0x221a09bc6ed0b66 0x3c02193c8dd1362))))) (q (q (q (q (w 0x11121f1c0dd13b2 0x1c7c1608dc505de 0x334c0b942ef8b4e 0x22d4162831c8c7b) (w 0x20de51f89bc8f0b 0x236c46e8dfb1169 0x26c61628bf2928b 0x682555cc6b1b15)) (q (w 0x39342c34add80f6 0x161e36687c7134e 0x67a5b3c39f1ea9 0x27bc4e24b6f8aa2) (w 0x14dc257849696f7 0x2e1e0e58b94895f 0x2aa5a8cb5118e1 0x1bec2324b8b8266))) (q (q (w 0x10141d28ab90a0a 0x285c1ee848d0832 0x2e3e6d785ae87bb 0xd225c9c2750709) (w 0x4cc5c74b9985f2 0x2e9601c8cb501ae 0x15625d4c2bd1b15 0xe9c1aa4bab88da)) (q (w 0x2ec662a8c3886ab 0x22525dcc58b18a9 0xa3e61a8cb9051e 0x1ede0ef82430f6d) (w 0xc3a5dec4530ad9 0x2ca00ac311002a 0x26da5e0c2b500be 0xa141e54bc789e6)))) (q (q (q (w 0x2f5604e8980850b 0x236241bc149106d 0x2a122c871048a 0xa044908bd993de) (w 0x171c2ef88da9243 0x1ea42f181bb1666 0x169c366845d13a6 0x22c4329880f00d2)) (q (w 0x8c033885908a2 0x6ee04288130042 0x10e43138609157d 0x20143d482890cb6) (w 0x169c5c886cd13a6 0x22c4329880f00d2 0x144040885908a2 0x204c0dd800b00a6))) (q (q (w 0x12e439a405180ce 0x66e034819a80a7 0x222a0ddc6911751 0xd1a254c4710952) (w 0x1a442a4347879e 0x23e41998578879f 0x171e0748b5111f6 0x3582304c5b11815)) (q (w 0x38440054735811a 0x2afe23b86a490ab 0x2a5c8cecf1209 0x11dc2224ba98e6a) (w 0x221c2a3883a97b7 0x238a5f2c8e511ae 0x11c6aa46eb8dd6 0x57c0ad8ba897cf))))))))) (q (q (q (q (q (q (q (q (w 0x58c3f34ba9849e 0x2ea65d4806911aa 0x2a644724beb9162 0x2fbe2a385849533) (w 0x267409086df0889 0x2a625fac2c508ee 0x4da60ac6d904e6 0x143c5e64c178c52)) (q (w 0x30ae7b6800a984f 0x764334c1170cd1 0x236465c88e29877 0x2a6654c88c6987b) (w 0x237c46385d711c9 0x175e44388d911ba 0x158c623c499016d 0xfec24b45638746))) (q (q (w 0x3a46e84c498746 0x18342d88552989b 0x127e24f843a98af 0x78c19d8d810bfd) (w 0xe9425e85f48677 0x162c355878910f6 0x1ae465d81e4897b 0x162c5dc824f12fa)) (q (w 0x19063208eb48beb 0x19063208f0503c9 0x792355c2b10535 0xcee19d86b99806) (w 0x33941d084950d0d 0x1c0c38083e50e66 0x1c00283450b16 0x100c3d143e58dfa)))) (q (q (q (w 0x1bf45e28603073e 0x1ab411187030e02 0xf942c5820b068a 0x1ccc1d0868687cb) (w 0x3c2469986450e02 0x88c2c585591b2e 0x15661c883450d5a 0x7943808d330e65)) (q (w 0x162c1d0848715da 0x15641a286ad0446 0x1ba42a9497d87ca 0x378c27285fb063e) (w 0x15644be8495074a 0x162c1c8841d0d1e 0x241f286ad068a 0x180c1cf87a28ab3))) (q (q (w 0x25fc4c386b11bc6 0x16435d8d2705a2 0x1ab4111858b0ab2 0x31822acc3e5068a) (w 0x33941cf88150806 0x88c2c58c810c06 0xd141f282050d5a 0x88e38087030ab2)) (q (w 0x125437e87010d0d 0xe941dc84030012 0x88c2c5841d132a 0x77c301884687cb) (w 0x141e045598ca2 0x10744ca84870806 0x162c1f283a10446 0xc7c5d889668dd3))))) (q (q (q (q (w 0x77c2708df10c06 0xe4438186510ab2 0x1ac41d0841d0d1e 0x1ba4380858b07ca) (w 0x162c20e8995054e 0x124400542a78dfa 0x1a1c6ec83bd063f 0x162c5b0839f0e02)) (q (w 0x1aec02c86fd0446 0xe8c5b04059854e 0x1e8a02cc58b00b2 0x1bf41d183e58e06) (w 0x1ba615380590c2e 0x162c0f082d11871 0x349c10082dc8f47 0x1e8e2c58a450f46))) (q (q (w 0x180c5fc81e11bb9 0x180e2c587a307b2 0x209c4cd81e11ba9 0x2c5e282530c06) (w 0x376426d83bd0922 0xe9431f87010d0e 0x185c37e82230b16 0x88e37482a700b2)) (q (w 0x185c37e839f07c9 0x16611182a700b2 0x672111c7130905 0x37c6a842a780ea) (w 0x120e0fe86aa87cb 0x19c77981c5034d 0x390c40680a68c07 0x180c600461787e6)))) (q (q (q (w 0x148c30b889d022a 0x181411d832707e6 0xb2e1658d968c07 0x181403487190ef9) (w 0xbd423682ca8c2f 0x1a444e8ad510e6 0x185c30285bd0a46 0x20da165c3f30476)) (q (w 0xe5410641c5838a 0x1bf437c88d90f86 0x274c314806d11ca 0x2a9c2d386c70f8e) (w 0xfcc11d806911be 0x342c4de406d8596 0x10f42e48a58872b 0x1bec03645c99de6))) (q (q (w 0xe560a4839480db 0x1df43d489d30b92 0x23941938aa70b4e 0x236c302806900da) (w 0x1b616583f30476 0x36fc2e4c219149d 0x346c0e288d51bde 0x36d41658605064e)) (q (w 0x1ddc3b1807d1de6 0x17f441785a70e3e 0x7c44b286c704ce 0x236c03688b50476) (w 0xa8c52642cb80d2 0x239437d8bf311be 0x259403e82670596 0x7c43b18db50d8e)))))) (q (q (q (q (q (w 0x1a446d806d116a 0x1f5c6cc406d8476 0x23941f98523071a 0xb2e302823b064e) (w 0xc9e57a82750571 0x32542ef81870b79 0x5c01188270166 0xd7c005868b0042)) (q (w 0x39ac0a8815902aa 0xc9c0f081df070a 0x1434030839f0502 0xc9e38186fd03a6) (w 0x3640f0872b15e9 0xa040e98703064e 0x36603083a3073e 0x68446a886b1131))) (q (q (w 0x236c3668d210e3a 0x1a1405480dd158e 0x89411588b10b16 0x2e743fc81ff067a) (w 0x2a2445b86b903ca 0x13434241d380d2 0x7fc19e82250b7a 0x1ae40f281d30ff2)) (q (w 0xddc1bd89b9116e 0x24b456881810312 0x2352026c14d02aa 0xaac6d641818fce) (w 0x172c394867a8313 0xc9e2bd836483a7 0x326457985f70bbd 0xd7e59683bd181e)))) (q (q (q (w 0x32821c6c55f0b5d 0x29d4107457b874e 0x301c1d246ab8ffe 0x15c42588b0e8d73) (w 0x15c60ef8cc08963 0x21c442c81b11139 0x1ba62c588268363 0x2aca394c41d0749)) (q (w 0x1e8e2468ab90ab6 0x1f9e1d2868f1a29 0xc7e2708c0f063d 0x235c294853f11c9) (w 0x69c697452991b2 0xfac29481a9083e 0x164399863f0d76 0x123436787330df6))) (q (q (w 0xd14273801b08da 0x2b94274868f0d5a 0x1460783bd1a26 0x150453b45298b16) (w 0x2a3fcc5731096 0x1aec1ff880d8972 0x162c35487e70c86 0x2ca434346a98a52)) (q (w 0x20de2c580090922 0x1a3c3f3848709c1 0x14a441b8ca48fcf 0x10762c587e7083a) (w 0x2d1a3f3c58b14c9 0x1f9c005831f0922 0xc7e3548529083a 0x107626685311395))))) (q (q (q (q (w 0x154a266c0690fa9 0x14ba298c2bd0d22 0x11dc27b84ed15b6 0x169e03485a68d53) (w 0x29e23eac4f50a41 0x12ca3f3c55106e2 0x111c41bc2a712a2 0x1b3442585730e3a)) (q (w 0xf24136484780d2 0x164e03485930966 0x34ea435ce3d1cfd 0xd12439c1e51542) (w 0x962948025077a 0x2c62294c06915b1 0x8ac0a044cd899a 0x34428781d11c96))) (q (q (w 0x2114219884a8457 0xc34269484580d2 0x2ca425c069110a 0x342245bc43f053e) (w 0x1ea424f497d8a4a 0x482366c0690d9a 0x43418f412180d2 0x1a9c4ac834e821b)) (q (w 0x1a40f88c4c930f 0x169603485a4937b 0x8ac01d83db1941 0xb646ff403b9c96) (w 0x1a441b49cb81f6 0x3f42704837961a 0xa2e034828a94f3 0xa1a144c0690511)))) (q (q (q (w 0x1a4146428780d2 0x676034819c851b 0xc420d0c0690341 0x1a418a431180d2) (w 0xc3e034830e862b 0x15ba18bc069062d 0x1a42b9456f80d2 0x15e603485788ae7)) (q (w 0x167a563c069163d 0x1a42d0459f80d2 0x210e03488428b43 0x1bb22fec0690bf9) (w 0x1a44a446ed80d2 0x1f2e03487ca9293 0x2da2568c06916d9 0x1a44264ad580d2))) (q (q (w 0x251e0348946909b 0x21e2172c06905c9 0x1a4442487980d2 0x222e034888a910b) (w 0x160a56cc0691869 0x1a441d458380d2 0x2b960348e389077 0x12b24a7c069129d)) (q (w 0x1a44b244ad80d2 0x15f6034857c92cb 0x26da4d7c069135d 0x1a44e849b780d2) (w 0x2576034895c93a3 0x2a12531c06914c5 0x1a455a4a8580d2 0x2bb60348d28956b))))))) (q (q (q (q (q (q (w 0x12da2f5c0690bd5 0x1a457c44b780d2 0x2be60348b7c95e7 0x2262493c069124d) (w 0x1a4225489980d2 0x1df6034877c8897 0x1122363c0690d8d 0x1a4401444980d2)) (q (w 0x210603488409007 0x29f2481c0691205 0x1a42224a7d80d2 0x2c3e0348c7a888b) (w 0x36fa58cc069196d 0x1a41c74b1f80d2 0x10ae034842a871f 0x1c324adc06912b5))) (q (q (w 0x1a422e470d80d2 0x2ca60348d6888bb 0x36520dec0690379 0x1a40c54b4780d2) (w 0x2da60348de88317 0x2dfa3b7c0690edd 0x1a42104b6d80d2 0x16b603485ac8843)) (q (w 0x102a3d2c0690f49 0x1a4136440b80d2 0xfc603483f084db 0x18425bec0691c01) (w 0x1a412b461180d2 0x2dfe0348be484af 0x30f2147c069051d 0x1a41f34bb180d2)))) (q (q (q (w 0x2dbe0348b6e87cf 0x337a5dcc069178d 0x1a460b4bc780d2 0x67e034819e97cb) (w 0x28a5fcc06919c5 0x1a456e40a380d2 0x161e034858695bb 0x4da31dc0690c75)) (q (w 0x1a4555413780d2 0x29660348a589557 0x1baa177c06905dd 0x1a400a46eb80d2) (w 0x171e03485c6802b 0x12a25fac06917e9 0x1a462644a980d2 0xa9e03482a69803))) (q (q (w 0x2d420c0c0690301 0x1a43fc4b5180d2 0x1a60348bda8ff3 0x167a5edca091351) (w 0x35620ddc5a50376 0x78c1e64c03988e 0x305e0fd8c8a879b 0x2ea201fc305007d)) (q (w 0x8243d04ba983f6 0x30f63818d2e986b 0x231c623c99d1169 0x31764e985a6989b) (w 0x228c4408449115d 0x31ae56280528893 0x10ea639c02d083d 0x2ff45124c7597fa))))) (q (q (q (q (w 0x98c69f4bfd936e 0x98e1f98ccb0c16 0x167c55386710cc9 0x3a619980e91632) (w 0x259440285c50cb1 0x2db445846658ece 0x31e66558b6c8ce3 0x61a63dc087198d)) (q (w 0x7c10180070f42 0xb3419381e498ff 0xb3610189bb1e0a 0x1bf462a86130b7d) (w 0x93c00f82cd1512 0x8940f242cd98fe 0x35e414d8329064f 0xca410180050b46))) (q (q (w 0xb3610182cd0ffe 0x236c438817b1131 0x37414088d50452 0x5ee1668117020a) (w 0xa72166c5b112dd 0x9445e285b114b6 0xb64166899a8b47 0x2eaa166c5a30016)) (q (w 0xb6649f8d090d22 0x259a309c0f91f25 0xe04050493f8b16 0x642050c0791cf2) (w 0x2a4b7c05f0706 0x2bc33c899b80b6 0x36ac03c8f830352 0x34bc3de85911a5e)))) (q (q (q (w 0x18a436340798b22 0x296e3bb85a68cf3 0x4825d5c9a70afd 0x3741854c7f8a72) (w 0x31c42ca81209917 0x143c08e4c71832a 0x47606a8a01027a 0x32661d78df7154d)) (q (w 0x22c2367c6cf1929 0x171433b4c9d99fa 0x32967048cfc8b8b 0x20de38e89a7106d) (w 0x22c206fc0df0e21 0xecc21e4ca787a6 0x1c1c2594cab80f6 0x32e629f8926996f))) (q (q (w 0x254442384fd13c9 0x3306553871d054e 0xbea663c2ab1a5d 0xe92664c107005a) (w 0xacc03c4cd581ae 0x2c663498b1880f3 0x362a66bc6910af9 0x92178c2fd05e2)) (q (w 0x2c6446942fd8d16 0x6dc44948d191a2 0x8e4526489390c6 0x1c7c1ac883d046a) (w 0x151c44343598b4e 0x162c61c48d39076 0xa1479c83ca9633 0x337e4a883ca850b)))))) (q (q (q (q (q (w 0x24f65c0893d09c1 0x1fd62bc87f51c6d 0x296e15e8a5b061d 0x19da671c0dd0629) (w 0x1c3a675c74f1d5a 0x8e411a81e919be 0x169c4e982890516 0x144c083803499bf)) (q (w 0xf9e69083e6806b 0x2a9c3e3809305e9 0x153c236814f0d16 0x2140898ca11796) (w 0x163c46e4ced8046 0x235c46c88590126 0x2a04273458f80ce 0x10d42974cef89ca))) (q (q (w 0x2c421280a899eb 0x6a467681a68163 0x29ac4714ced8226 0x177c28685e3172a) (w 0x29a4042802111da 0xef461884e919da 0x58c35f4a698226 0x44c0038cef14d2)) (q (w 0x1444494a69877a 0x23b40a688710e06 0x1c0d48a3f034e 0x1d92449cced0226) (w 0x237c46b88dd08a2 0x203c03388c710b2 0x23b404687031162 0x44c0d48a3f034e)))) (q (q (q (w 0xc7c449c89319da 0x44c1de84e7091a 0xfec3124a6994d2 0x203c14482330d16) (w 0x19c2d389d30e06 0x34da67bc8ed1566 0x19c08982c913fa 0x58c04688b10042)) (q (w 0x169c4e98703101e 0x23445885bf19ee 0x21447680231866 0x2163458a6919da) (w 0x6de42c81b7110d 0x44c0d48085034d 0x69c0498892810b 0x24e0d48113010a))) (q (q (w 0x143428285bd0d01 0x25cc2468a970f46 0x163447686fd0126 0x44c6768a69010a) (w 0x6c406c8d1e810b 0x142878ab30f46 0x56454e8b4b10a2 0x24e2468085045a)) (q (w 0x2a4c6978c731269 0x2140d48a170126 0x2a4a049cb4b10a2 0x24c4f48c2f0a26) (w 0x24e042822d10a2 0x2a4c7178c07185d 0x41c650458d810a 0x157c39081ab0776))))) (q (q (q (q (w 0x22c22c6c0850b1a 0x1c86055808701b2 0x6ac0d88ab300c2 0x6a42c685af0a1e) (w 0x281c46847a3810a 0x6427389fd116a 0xa74119815915c6 0x5c57a83cd0572)) (q (w 0x1843d1802f131e 0x142c55981ab0362 0x13a428788710a0a 0x1bf438187010b5e) (w 0x163404980850352 0xb242df8c408f47 0x2f2c3d085df0a6a 0x8c0108067000e))) (q (q (w 0x169c4e981071162 0xa7c04381590126 0x24d403080b30156 0x2a4c01681a91c5e) (w 0x24e04287a31a5e 0x10b4049865f1929 0x14542c68bcb0a6a 0x24d403080ab0166)) (q (w 0x2a4c01681a91c5e 0x24e04287a31a5e 0xe940f283bb1345 0x2aa02fc06100be) (w 0x35c02f858d9776 0x24c664813f028a 0x38bc6978107005a 0x2140d487a31526)))) (q (q (q (w 0x197e0d48b528127 0x34bc2d78c071969 0x197e04281a90cbe 0x16bc65a80310b19) (w 0x6a432f8a930362 0xa5c336458d810a 0x30441dd803107d2 0x6c42d78567196a)) (q (w 0x21400381a91526 0x63c01a40318126 0x17a01ac5af196a 0x33240a2813f01ae) (w 0x41c01a8d2f005a 0x2140d4858d0062 0x41c016893c8063 0x6a401881ab035a))) (q (q (w 0x236a018c085000e 0x22c414f806712d2 0xd60428d2f010e 0xd445a8a8902e5) (w 0x14540028b4d0bbe 0x24c34580230042 0xb405580b3000e 0x38bc49a80610352)) (q (w 0x214018850f1a5e 0x1844f487208043 0x2a4c0188ab30362 0x21401081ab0352) (w 0x101c325842c806b 0xf3415c8f0b0ffe 0xbc4c7801715ea 0x27a40308703006a)))))))) (q (q (q (q (q (q (w 0x1bf4282850b1566 0x8454981ab0362 0x140d480930062 0x32846974021810a) (w 0x6400e80850362 0x36bc28284e4805f 0x64017802d1526 0x660108085003a)) (q (w 0xbe55387c705e9 0x11b460785bf16c2 0x1c6436a4031965a 0x170454a88d711ba) (w 0x222c34988e2806b 0xc401a83130b62 0x121424384b504fa 0x1bf44728b2d08da))) (q (q (w 0x116c2318cb50a0a 0x6c4380845f1b5e 0x8404281a90356 0xd61f388b08063) (w 0xa6c14e82251e59 0xe9c014803500bf 0x51421f8ca11776 0x4fc06b8daf05f6)) (q (w 0x640d4850f020e 0x24f404280310042 0x6a401881070a1e 0xd22018c019000e) (w 0x1be42dd866f0656 0x253c46f40358de6 0x191c46e803511ca 0x8947338f2d04ea)))) (q (q (q (w 0x108c058805f053e 0xe942b1841f0052 0x301c5968bbb09ca 0x51409f80d70f7a) (w 0x10fc00381a91992 0x34bc71780190042 0x2140188a93020e 0xcf462683dc806b)) (q (w 0xbe41bf81e502e6 0x4d44b7819106ce 0x38bc00380050352 0x1c1449a8425124a) (w 0x8469785090f7a 0x21454980350a2a 0x6a452e40938062 0x237a09aca931c5e))) (q (q (w 0x17c464088db0236 0x4d437986910b76 0x1354049813d01aa 0x41c71780190352) (w 0x108c471892509d2 0x14243de8705126a 0xd428a80211a5e 0x24e01880851526)) (q (w 0x1bcc348893111bd 0x108c47184e9087e 0xa7c49285150e0a 0x24d400c8bcb0162) (w 0x139c1de88db0352 0x14243de81070126 0xc46978a93006a 0x25a209ac021010a))))) (q (q (q (q (w 0x79415788b11a7a 0x2cd409e88b501aa 0x34bc7178a930352 0xc9a0b9c8db053e) (w 0x4d41c1817305f2 0x2f2c27380b1077a 0x640d487050126 0x1ef428a81071c5e)) (q (w 0xd449a8d2f0a12 0x8404280311526 0x38ba010c9ab0033 0x38bc00c89ab02a6) (w 0xd61b386ea8063 0x29e2010c02102d1 0x54c24781ab0a1e 0x644e280310042))) (q (q (w 0xe9c6fa843a8043 0x1b6455387a909ce 0x32c081899d1532 0xa2a018c02102e2) (w 0x1ea44e9843b116e 0x18c042caa70b4e 0x80409d83a703ca 0x1de454387d903ce)) (q (w 0xc445a8acd1306 0x3e4c45888c70352 0x142428a80670206 0x32c5e68513126a) (w 0x9142a7802102e2 0x1ea47cd843c8063 0x2c0c27383a7154e 0x40c03380310db6)))) (q (q (q (w 0x235c0b880cb048a 0xb2c46e40318042 0x24e54c899c80c7 0x40c0d48031034d) (w 0x69a018c8d9048a 0x40c2a780310102 0x2a018c1a9048a 0xf2058cbcd0912)) (q (w 0xf605580af044e 0x327a083caa90749 0xc409ac14b0032 0x4ee0db88708063) (w 0x309c4cf804f156d 0xc401081350276 0x640588dae826b 0x14cc61340b18a1e))) (q (q (w 0x143c05885af016e 0x14cc27040b18352 0x6a42d780b71492 0x231c5078b708277) (w 0x5c406580c90db6 0x1c0c37e8ab301b2 0x292470988b1016e 0x2392058c0b10276)) (q (w 0x2a6446b88e311a6 0x239206cc6fd0292 0x231c44388e3033e 0x2c28680d882e7) (w 0x2c600c813b0162 0x646d78a2d0015 0xc401080b10b52 0x16459240b1826a)))))) (q (q (q (q (q (w 0x841cd8c4d090e 0x2a646d7845f08c6 0x6a40048d9b0296 0x2c422d8ab30dfa) (w 0x262206cc031026a 0x12c01e413b8206 0x63e04085af1b1a 0x142c559805d0079)) (q (w 0x1bf409d814b031e 0x3640d480810032 0x8401881350162 0x19f418986ea8063) (w 0x12d40b6827d06ce 0x840d48da5090e 0x17601881ab0012 0xd9c33e86230dd5))) (q (q (w 0x121c25a816d04fa 0x846f281ab0352 0x20602a80090062 0x22c444e861f16d9) (w 0x137406e8a1d074e 0x15404084e1164a 0x1c0402e8ccd0062 0x840d586fd0ace)) (q (w 0x117c231843f0062 0x116c5598daf0012 0x26d479c82e480bb 0x133445340819b26) (w 0xf0c50e88b10102 0x6408484e5074e 0x6a406b816d06ce 0x20601085670062)))) (q (q (q (w 0x50409f80371731 0x2674142889a8163 0x226c6c988a681b3 0x121c26e83a7099a) (w 0xbe408e40d981b2 0x275c1388385014a 0x133208ec6fd0012 0x3644584135874e)) (q (w 0x22d405880dd023a 0x13c02a86210102 0xdd40b6827d06ce 0x6a42b3870101ae) (w 0x10fc01880210032 0x36bc004845f08c6 0x17437e845b1566 0x138202ec03102d2))) (q (q (w 0x36bc55984890186 0x17400c845b0016 0x392c115838a80bb 0x143c00c81a901fa) (w 0x3742bd8b328103 0x1bc55383cb0f52 0x1c0c46f889d10b2 0x2c6018805d0362)) (q (w 0x231c114860311b9 0x126402c86fd11ca 0x13841d383c308da 0x22d4084899109ca) (w 0x2043818df30162 0x6c40d688d70a1e 0xc4010801900ba 0x2061c18f3e80bb))))) (q (q (q (q (w 0x1372058c26d11b9 0x46450040d9890e 0x2372052ce79014a 0xfcc10781198722) (w 0x108c02a852f052a 0x2a401b803908ca 0x2a4c0d48083014a 0x2966978e2f00b6)) (q (w 0x8a2054c0fd1bf1 0x2c208ecc4d099a 0xe9c1e1811d1606 0x8446b843f0032) (w 0x6441b38513113a 0x6a449a8425124a 0x1747178a9301a2 0x2a406584e70062))) (q (q (w 0xc402e8a9301fa 0x1bcc06a85ba823b 0x3134472836702da 0x2a0442187d90a7e) (w 0x236446b8e2f0352 0x145428984e90042 0x236a09dc0311526 0x34f455a87650232)) (q (w 0x2bf414f8e791162 0x3540998ccd00aa 0x231c54981a902da 0x34bc717805b11ae) (w 0xbe399802e8233 0x1c7412e8add1499 0x20f422e82170612 0x26dc45a8aa70efe)))) (q (q (w 0x238c46d81d90bca 0x23940508afc8267 0xf2c29f88b100ce 0x4c409688431b26) (w 0x1f6427388b501ba 0x1ccc01788dd08da 0x4ec08c83670266 0x236446b88c7087e)) (q (w 0x1ef446f889d0042 0x474005805b0082 0x13a46978e2f0032 0x145447189250a26) (w 0x17454989350846 0x2f8062 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,282281158557949450902709796903),(1,220453289410566),(10,767611684168065468537604784168),(12,14429511713),(16,120410953170977),(18,1058472920454586482),(23,65592158768923361091731489),(24,118209983537185),(25,6752269527285920596103),(26,9298276037814302253171),(29,37388918914287727404696021911299293318),(30,515043508537341656271311437958),(31,76170849999853829642182688),(33,4612122900030191558685),(38,842273747042017394),(40,87420973473905),(41,8338914727845095194738),(44,1058472921126355058),(46,1013428127685623841),(47,833264898855452814),(49,1053928080819052591),(52,522480784801194034),(53,8486515705333084250312),(54,1035886744274690095),(56,1080943082385825830),(57,1035928528602734689),(60,596751178461064942661185314849),(64,139100905865373),(66,396184641297983586949361090574),(69,8671005642625087955083),(72,64986515096331602600542342),(73,9297996768449929895991),(74,9335020892325443477618),(81,517946396499173398),(82,17376544148718819406509361010341427043035687724692346621280289),(83,1504242962169978911),(84,118761685459091),(88,128648968011846),(91,121510666362994),(95,129207314276466),(96,981871590655582346),(98,68312278770055771986509938),(99,134150553231474),(103,10183021592041931055122),(108,972895731307823218),(111,14942002325038624227334),(112,101716906573991),(114,83566574952471),(116,4464630028179209642009),(131,968390482211733654),(134,8671010164365583343730),(141,544999334170386520),(142,968388831333212193),(144,63228093358167),(145,10604372000),(148,824258249557745814),(154,109406776057887),(155,517973337956999210),(156,183632469254214),(161,7416487435122425118868),(163,614090803631881119930512515220),(180,102265185861665),(182,544759510679549847462653100178),(183,120407194747014),(185,9298276008122253205596),(189,1058469619772547207),(190,1558298803491717149),(192,128657491935347),(193,8486497689285307326664),(195,129202213937266),(196,6457139642003507781767),(197,20106885893416393068330141798646513702),(203,1504246260973166609),(204,725166959570427995),(205,157232310509590),(206,157232310509582),(208,157232243326990),(209,1558308699096408138),(210,9150638968851158327395),(213,86871888822305),(214,86871888756769),(216,86871620321313),(217,126458670014677),(220,1974481),(221,63473070155292609173970966),(222,53332219731985),(226,118208171581585),(233,61484056442545548688442607980019204146),(235,136901614207129),(236,9150666050926625734753),(238,222104838832168),(245,123160000331809),(253,118210050777247),(261,8523413684433464967302),(262,1117019163707097185),(269,1612345298024603689),(270,127006882013353),(271,100065759387671),(273,6936866361981869341754688584892422),(276,15503646766),(278,86871888511009),(279,136355549880457),(286,1630361895557357579),(290,123155772538913),(292,4612167956919937654801),(298,8707921672960638042284),(299,4612231017211802509372),(301,34759827421229969580310534),(305,7342497225312351914061631659786246),(309,128452353101016640017219596),(310,58829979648070),(311,136899802136609),(312,11812593803),(313,10671595610),(319,8892389092256384262289),(321,3288653839),(322,56220880301151745713889302),(323,1360113478899417126),(324,1360113478899417102),(325,1360113478899384334),(326,1360112928808026126),(327,614085967374930066595136536608),(328,127005874872366),(329,129208119910446),(339,157232310509579),(356,747786514375157185341655736334),(357,702620371849273391),(358,3992176436373672537034265272696121979025809478),(359,109412398879118454434881627),(360,100617462112370),(361,102816485367922),(363,102816619585650),(364,7627032830268672713277070407041111),(365,102816350888050),(367,6936818044912748806259),(368,837768498751094899),(372,921139219441970303187357958226),(374,13355960682153648021546),(375,4243233067197262110767),(376,115461137539186),(377,1013397337870090382),(378,190231216865362),(379,616564265231618840321659682931),(381,7969808679346279465096),(382,8671010166018608849031),(389,12618090917005437362198),(391,1396146674501828646),(392,1396146674501828630),(394,1396146674501730326),(395,1396146124410372118),(396,97318524297328),(397,68723436568605),(398,1053968764427460658),(399,1058472920454709362),(400,3793263735438554786575352534868118),(410,2103172047373022330904),(412,72846451641947976275509362),(413,1121499123834781831),(418,1058472919313989746),(419,13208332681419567013961),(421,12618117929806504124441),(422,3449203),(426,118757322833991),(427,1414163272303001642),(428,2213875031462885261318),(429,940939013525403961419945697309),(430,172627285393450),(431,596756922371597863262438375559),(436,1414193508872790045),(451,102816753819818),(454,8302021240248908120221),(455,409860003831472142),(456,1062978720179241074),(457,1288059732145463310),(458,100615985537169),(459,563012631691485213),(461,9298240005717674639516),(462,220457719136328),(470,126037084298727963754987549),(475,100957333674372041076719688),(479,111230030490288337657135151),(483,1657386792527667271),(485,30238650318862),(487,76171182126842491328790570),(489,1058442131310518414),(491,12766200828187407769630),(492,131957033328807),(495,8597196169225585631392),(496,7895918098815776399390),(497,571994192503022884788084400151),(498,1841989291702673418),(504,4612231017210795745367),(508,8276050094276458852959615952977930),(510,1053963273782313099),(514,1053963273782313164),(517,563013732679770189),(519,819742003801809030),(521,1630361895557537869),(522,162181455118376),(525,8523409193480435769459),(526,9150643533480057020530),(528,31133418933302397962993670),(532,36574286124867380379582496),(533,15827698274045075382286),(539,183623811153990),(540,183623811153934),(542,183623408467982),(545,224307956056145),(546,63779392602162),(548,76170591488721168286089246),(549,517972787127312415),(558,62129386946608),(564,131956429430928),(565,70729023460508926341406892),(570,190221619183627),(575,13208949747138566045766),(577,1085494515534733454),(579,118211795902578),(581,120410819158130),(582,120410953375858),(584,118211661160562),(585,120410684416114),(587,8117553798412569755763),(588,981901281160478835),(589,104584406258605858193195041),(591,100948663637102303664816142),(596,517967839459205205),(597,9334894775044410531954),(598,2147737617),(599,8117553800061971415155),(600,76170591772482038731997334),(601,1747449987975569480),(603,6174761042),(604,15167807602),(606,8892389116448727556210),(607,7626485627525184335897074103386156),(608,73752592536779443454320793),(614,43985163116575),(615,1540279456911474710),(616,1540279456911376406),(617,1540278906820018198),(619,1053962170175938590),(620,73752592532275843088703636),(631,8486326530506415587471),(636,1098993770350174322),(641,36271058496239748084465688),(643,7932924208295196278922),(648,65288156192370657376477319),(651,1085496714558021798),(652,75263491412736369298186390),(653,136905640812658),(654,75263048690874751508447377),(655,9150634522432981614804),(656,1585320401054597152),(659,1558296054712647754),(660,563003285842837578),(661,1585320401323098144),(662,190221686366282),(663,190221619183690),(664,124252666609715),(670,1585320401255989325),(677,1837521980522823709),(679,123155772473377),(681,134155586650226),(683,37480131907821365445066780),(684,41875712499089411993539923866178617458),(685,1058469622188753101),(688,7859263322892843270280),(692,846779546564911218),(693,1585320401323032608),(694,1585320401323098192),(695,17594266599438),(696,8671005642625155195053),(697,53332488683552),(698,972895731106177048),(699,12987588814957059964960),(700,563016481593032760),(702,563013731606028348),(703,871585959133831136440144814112),(704,13356478657134496407594),(705,3579082725447983947798),(706,1558308699163549783),(707,4464630033127347806214),(708,6937411062853300212682059015684176),(709,129208120270962),(711,100953571061030451168731250),(713,14315155339691296514137),(717,1288061931168718870),(718,74962256289213459215089696),(719,30790016974870),(720,544983387359035417),(721,886441239125725921118713077830),(722,66528238829624),(723,432),(725,12766128769494864896091),(726,37783101309035419481268255),(735,15436898419),(736,15705333875),(738,111829918476949987696984103),(739,623996741243946144036853047321),(740,31736221446968253834412038),(745,1017933926738837618),(747,623994323983093671377293148192),(749,842271545871089778),(757,131947905646680),(759,134705409581170),(760,134705409843314),(761,36271648864101102147436584),(762,8855495628299160641650),(764,8892371075658583056529),(766,420),(767,1121499123901980838),(768,76171477238698530349047922),(772,127007083249763),(776,104584702257691367991140371),(777,788217356233105553),(778,8855256894083166822423),(779,1035891143395065898),(793,139104664330354),(795,14020088496555383291949),(796,7707625169460437423097580949741640),(797,563012083009683516),(798,4462669911486872350414054800588938),(800,72846451511323793389117610),(805,76171182140358783877128334),(807,224308023345251),(816,916151799441142539984130727986),(818,34156139364758386114945066),(820,7932937721842857205875),(824,157241839968278),(825,97863179329587),(828,563012083009675306),(830,129757606928499),(831,1017928977057505394),(832,9298276030116244635762),(833,9298212941230567546955),(834,842273746773524594),(835,76171477279255118197964914),(836,8043753311868605218931),(837,981902925864427635),(838,1843312),(839,1058472920589369458),(850,12618009843415447429145),(851,1139547610090455154),(852,856691081434687506216122466310),(853,71032878246906568029356166),(854,1058473471284658290),(855,124259646742642),(856,124259109585010),(857,9150404784419448447030),(860,968390481808662663),(861,1062978720179503218),(862,8523377665534265466995),(863,8523233532200489115763),(867,59380809293866),(869,1932160244524965910),(870,3357699280767576850446),(871,131957033476273),(872,1044962121572802695),(873,7933045803835532099719),(877,1035946121862733938),(880,132506923163787),(882,972895729294139506),(884,76171477279255116050219122),(885,9298276037814301646908),(886,424),(887,100957481266341228285886534),(888,1121523314097250473),(890,12987070831177367224352),(891,15090940898555117887506),(899,213856219643910),(900,13651153631026661179442),(901,216055242899462),(902,4612231007314721300560),(903,213308745809960),(904,222652312666118),(905,224851335921670),(906,224853617901608),(907,8670983144970533838963),(908,128658296430691),(909,3481969),(910,3514655),(911,3547451),(914,9187320821352739422322),(916,1058470171474722986),(917,131953543487662),(918,3383583),(919,1035946121862733958),(920,128646887465007),(922,1040427732599824519),(923,3579078221850168524829),(928,3318049),(929,216057524879400),(930,218256548134952),(931,220455571390504),(932,129206173704365),(933,3187043),(934,55315034689386229911437448),(935,11437526291494759424041),(937,3350823),(938,3186987),(939,32038452888361113923944458),(941,3350827),(942,3187015),(943,3959832618),(945,463901001343385614),(946,32342123342433154566053902),(947,413),(948,1918682085339255078928),(950,1135043461982617785),(951,3154378783),(952,3023159),(953,3449143),(954,2066283055127843823638),(955,3547447),(956,101167351980179),(958,58830449360938),(959,4027015218),(960,544759813427198308464242081834),(961,3984978645767349035055),(962,8634112154473709068347),(963,13872496542762679066649),(964,1085496717980950733),(965,136355885244595),(966,3285347),(967,3099395317538511470598),(968,34458149440711615975153682),(969,222656742391880),(970,1288077325875019807),(971,11585118287070851620893),(972,224306009833544),(973,1017933926738862194),(974,826975986208353579167042306118),(976,6863013045421294633075),(978,563012083009724464),(979,3481935),(980,3514703),(981,1121520564580032626),(982,353),(984,569508639874179046496250486899),(985,134152969150578),(986,3449175),(987,8486344547104082747565),(988,3514711),(990,132505379938449),(991,3383643),(992,846853145309220565352855535686),(993,1558298803491651613),(994,12618554848791562485782),(995,3514715),(997,2147737622),(999,396364600662482975),(1002,12986944724889504055321),(1003,119857237205085),(1005,111225787617547597250273360),(1007,1824024375511933004),(1008,59847953079089831810809991),(1011,309521584070576445756839034909),(1012,1540347077950373975),(1013,104580717454763507585835038),(1014,3481959),(1015,104580717454776701725368374),(1016,940939013525403965817992208413),(1017,36271648796553706417479720),(1018,6288079354822128305727094372368439),(1019,3416427),(1020,8855418993431571333149),(1021,3481963),(1023,1058448728514674830),(1024,3911169165215450349574),(1025,481941791085092944),(1027,309521584070549423609117614102),(1028,1837521980254511180),(1029,824256600088977543),(1030,124254076059762),(1031,131951059410991),(1032,102813330579489),(1033,96217938935951),(1034,8338910223695779127410),(1035,6494024117452704669832),(1036,183624683593798),(1037,35063091916325800731099158),(1041,1558304301452582941),(1043,9298276030114096889970),(1045,1040451924875534450),(1046,1058442130840871051),(1047,3449191),(1048,7626800098753644282063944331755574),(1050,126455515504777),(1051,8701453330775956303810168661205015),(1053,563016481593065532),(1054,4027015210),(1055,1974368),(1056,76170222544830296958304288),(1057,62128917282904),(1058,3579064714897765089295),(1059,29319808829423178551123991),(1060,3383355),(1061,6936868843000473018281953585455155),(1062,517970588104065111),(1063,69521278376613707965841523),(1064,986407080079450226),(1066,71032915140390865211629706),(1067,819734300642762767),(1074,1116971880478400527),(1075,1134993977180651535),(1077,6863017558367844589683),(1078,963870386419859479),(1079,93469629595694),(1081,9334894775044209459368),(1082,1058470171944280203),(1084,563012083009781840),(1085,1099002568590942322),(1086,1117015863091470423),(1090,517972787932479526),(1093,63779392733266),(1094,9150593952648576835612),(1099,65894464024291018871464051),(1100,56630755123222),(1109,70730646661362233630933022),(1113,968370137890807943),(1124,1080950778497736734),(1125,3579082722150455705617),(1126,436897547735752736),(1127,1080966171660525626),(1136,623996741465770981068261556284),(1142,123155504037921),(1143,138548934877277),(1153,70730646958599258543751206),(1155,1288059732078338073),(1165,1035948325248360595),(1166,9298275989428407902297),(1167,1099002566443196530),(1168,48060446690969484299477039),(1169,1504264404458881094),(1170,14832836817),(1171,563016481593196636),(1172,9150621011627119288416),(1173,9150666047626010296409),(1174,846779546565165170),(1175,1974396),(1177,842274297670320242),(1178,119311441690777),(1179,4612194984013112664081),(1180,100616522227758),(1181,3473467),(1183,71032915243979706371031154),(1184,68726658129949),(1185,4612194984015730008106),(1186,108207494967663784778072111),(1187,571996609764109550677930729494),(1188,58830046847058),(1189,481918149437308975),(1190,1040455773166362759),(1191,563012083009585200),(1192,1751930493697449994),(1193,623996741834566266351730892914),(1194,7708187196958688130282974519984208),(1195,990912328639283339),(1196,1139534962686836850),(1197,1053965464550211675),(1198,62129386676241),(1199,828762947018973298),(1200,3547423),(1201,1121511768487010418),(1202,26391433527334),(1203,8338874179505261527154),(1204,463901001410535438),(1205,71032472544640484764606578),(1206,87971601735822),(1208,106394622395774242019573792),(1209,986407080079573106),(1210,12618117929805699014681),(1211,53332220182560),(1212,128104850071694),(1213,563003285842821152),(1214,103366958025214777635823691),(1215,1121520564311597170),(1216,11142315338119512449038),(1217,100616455315603),(1218,1044962120431952007),(1219,76472896852210410891444338),(1221,14020088512500382261301),(1222,4237642543515028428393852329292736487647207468),(1225,8338910223695174844530),(1226,1058472919582457970),(1227,88521223381088),(1228,121504357154906),(1229,707145415577936006),(1230,63225945612343),(1232,1080963972637270070),(1234,72544219934816898037104779),(1235,3514721),(1236,416),(1237,120407060529286),(1238,12470512455318239862802),(1239,307045703955184262902547415072),(1240,517972784979566639),(1241,3416379),(1243,544997684231733304),(1244,12550643846),(1245,8892172917275381571719),(1246,93696215596118192817561625),(1247,10671595654),(1248,3099395317540793450536),(1249,3481903),(1250,14698143878),(1251,1121530463204606041),(1252,8265123180324087021600),(1253,1121496922798055538),(1254,100061396852759),(1255,569516196250901509626647462003),(1256,563013732679901276),(1257,3547439),(1258,9150404799262721056799),(1259,96218878451851),(1260,1040432131183337622),(1261,9150593984536427307062),(1262,1974392),(1263,3416445),(1264,4427475311459307946008),(1265,56831271429371022594851252093598662687),(1266,213310893555784),(1267,55617339931267281823285362),(1268,1013431426757615773),(1269,71032878418063697519378546),(1270,102815008637062),(1271,87421443252359),(1272,6863017558368448749683),(1273,842269349062525062),(1274,986407080079843475),(1275,12550660230),(1276,8670811988390866919538),(1277,1017933924591100018),(1278,7785363769252576936051),(1279,8523413677836462268531),(1281,13577884581334025592879),(1282,343),(1283,63225878470698),(1284,3416411),(1285,1053963273782337650),(1286,138546586230899),(1288,1896072624640409638),(1289,1085494515534741673),(1290,1085494517078286505),(1291,990912328974811250),(1292,6936818045460960821362),(1293,972895727683526770),(1295,15100354663),(1296,131953543487632),(1297,65289410557456870878118033),(1298,13208413754460270542886),(1299,1062978719843836079),(1300,8634112177563386011744),(1301,945830146903646297),(1303,118211795427475),(1304,106390084357094681826557981),(1305,1085494518957334663),(1306,1121511768352768114),(1307,36573880323514957748928556),(1308,1135030266030686301),(1309,126458199097358),(1310,1135039063399211180),(1311,968361891486376071),(1312,100615582834826),(1313,109412398870107955571154991),(1314,1058473471284396146),(1315,871585959134110364018242494496),(1316,118208171532426),(1317,65893393987035604224016527),(1318,17833685210871661313736710),(1319,1918659564040838266886),(1320,584378731273543600310540959904),(1321,13208332681419566800943),(1322,9298275992726473170974),(1323,3416435),(1324,11142315338119445266446),(1325,98410049232934),(1326,57128534099272615930806408),(1327,9187518983037898793074),(1328,8633859946850014077069),(1329,563003285641101341),(1330,15772434571),(1331,6457081089160165605514),(1333,66527433523256),(1334,111834272426527470155358258),(1335,76171477238713925323776114),(1336,842273747780182166),(1337,103915594293390),(1338,1058448728514699406),(1339,1080983763846643793),(1341,186372858675272),(1342,9297861653862831292448),(1343,7416487435123968778406),(1345,8523382168580378509426),(1346,62128917250080),(1347,1035928531287400595),(1348,842273745229897842),(1349,1035946125889290374),(1350,95668115079190),(1351,10671407194),(1352,1135043461982617789),(1353,123155906756641),(1354,127008760848519),(1356,138550948626493),(1357,9150666051479267565703),(1358,118211594215559),(1359,129206643695786),(1360,842273747646120104),(1361,896319142465953906),(1362,1843324),(1363,428),(1364,118211594494102),(1365,7748434218219788238904),(1366,9334894774494520754291),(1367,74962256293718160435232903),(1368,2072688),(1369,123709622509772),(1372,8670960626972531286130),(1373,886440030384621453999480692766),(1374,136351858401432),(1375,103367400765086945107173401),(1376,70729097265501268822294642),(1377,32437740757014),(1378,1017931725836279922),(1379,563003285842886688),(1380,74962256311725963015503943),(1381,124807925784691),(1382,100617461899411),(1383,27506272503542194532073478),(1384,508947441970831377),(1385,131956428898385),(1386,157232310509585),(1387,12618036865013211652127),(1388,53332488618016),(1389,3357685765020355543046),(1390,157232243326983),(1391,65893947393870761792094364),(1392,13356005721448725102666),(1394,50032745693198),(1395,86864572973078),(1396,123709622419609),(1397,190222693007451),(1398,1135026959375073312),(1399,134702725243050),(1400,1013397337601589383),(1401,1288047087694561297),(1403,1558314197057232970),(1404,544988887400505424),(1405,9298167939323516395550),(1406,67706339863979995392180257),(1407,1139539913509396685),(1408,10604437536),(1409,129208119615602),(1410,13577312604388663763017),(1411,1585329197751697440),(1412,1657386792527921249),(1413,1085494518957400233),(1414,1585333595798052896),(1415,508963388580306958),(1416,1035925232752582790),(1417,8671010166016662798450),(1418,38386042735230309766337391595998986354),(1419,1135030263950172253),(1420,71032952232041246404968562),(1421,1585320401255899168),(1422,100616656593031),(1423,11437373171306787553299),(1424,6863013050369298194547),(1425,7707895048851962056212470370631696),(1426,1035946675981140168),(1427,64987511270063823201181838),(1428,2535585957496460517387498265133062),(1429,1585329197751664672),(1430,118761685926023),(1431,103916131229846),(1432,1414199006430904349),(1433,1504264402646474766),(1435,968391028141899890),(1436,13356357008817132494946),(1437,12618009843414642122777),(1438,1103484175300837491),(1439,13208413754460270772294),(1440,100617193595030),(1441,116010826260627),(1442,129207784259659),(1443,409868250168680467),(1444,1121523315976364201),(1445,986406525491798130),(1447,1044962122311319752),(1448,517963990832963606),(1450,61147003124512628533347499552801423432),(1451,96768433111086),(1452,8523368657782637453447),(1453,3357699280217485934598),(1454,11437373169657520209951),(1455,6457081089160434098314),(1456,1062978719844090060),(1457,12322934004627232448586),(1458,98416425255046),(1459,1117015867454496920),(1460,563012082338103325),(1461,86441553675610017862246425),(1462,157233317142550),(1463,4612231017210728374301),(1464,9298240005717674393659),(1465,3210111812980367835146),(1466,13577920662914648899632),(1467,100615985488010),(1468,1035946124077547667),(1469,120407194804369),(1470,100949475338879189205049358),(1471,9298140883638408863804),(1472,534854175943384603354314457224),(1473,1121523313090437255),(1474,195164521971718),(1475,9150598470542459920441),(1476,127000640020519),(1477,537328847096122236276697055372),(1478,119859250954375),(1479,8302025743848803926161),(1480,9298276029017134923869),(1481,1135011022429913265),(1482,136351656902713),(1483,1040449725516931207),(1485,986392234793762991),(1486,842274846889312426),(1487,12766281934770598281308),(1488,1032518163946133988450207678524),(1489,13872496542763753201720),(1490,68007981018575742270840969),(1491,74961665934843113161072789),(1492,1040434330005135475),(1493,1062228725183779698774609944608),(1494,8634112154473641828406),(1495,9298240006267967611082),(1496,1117015858729320480),(1497,14020088512500852293692),(1498,96768768688274),(1499,27506272508045244336586758),(1500,4464621029226963460152),(1501,118761685377159),(1502,12987016787981905887309),(1503,87971601694743),(1504,72845455256526777952116872),(1505,13577366650333239771216),(1506,1135036313881665675),(1507,53332488224785),(1508,113643491678320666228826199),(1509,118211594018951),(1511,139103053611165),(1512,13356005721448725102683),(1513,12618090910408166268998),(1514,747748125482682656079890096145),(1515,114852565094406983399596124),(1516,716156463190515850),(1517,347),(1518,1666456668710273139),(1519,1040455772226838663),(1520,8855491084563197567006),(1521,972895730300870809),(1522,4612203994514123972650),(1523,2454386986278150071790719528525839),(1524,931043344219167655751412547668),(1525,8523359635189078581294),(1526,972895730301067417),(1527,12765709912188457246749),(1528,12987052816778924843040),(1529,58827831918639),(1530,4612203982418153529399),(1531,190221686366290),(1532,47834259308566),(1533,986406530055225478),(1534,886430053425704782943010357286),(1535,1630361895557636173),(1536,11437526309087280939033),(1537,995415378645115026),(1538,1288061931168718862),(1540,129207784661131),(1541,127008761258150),(1542,1360173952038944806),(1543,1040450275608019079),(1545,1116992773346967574),(1546,716141066268942395),(1547,64986588923848540422348935),(1548,101167351906451),(1549,1053939631262097546),(1550,225331384385906642155947089938),(1551,58830046847035),(1552,76171182131347189529133243),(1553,13577366650333038387277),(1554,1657393389933232205),(1555,1013428127752511641),(1556,118761684885527),(1557,6752228994339048661130),(1558,139100906021032),(1559,121510733349021),(1560,1040450275608092807),(1562,69822329095781459772366963),(1563,111829881547431942942285874),(1564,8560329705972183711912),(1565,5030631862445638813233890301206625),(1566,132501755527201),(1567,12618090908207934595091),(1569,1040428282691068039),(1570,12987070831177098764368),(1571,100063276138555),(1572,8670960626972396986483),(1573,10551929453568162258958),(1574,102266796138556),(1575,111229698818183583327068231),(1576,74962256293718162582790279),(1577,65288746528717261354746001),(1578,9298240006267967332527),(1579,109416789487935323655462954),(1580,12617969311018801094687),(1581,13577366650333239771233),(1582,303),(1583,53199119357155448965939336),(1584,8670987639222433071242),(1585,842273747377578119),(1586,14020088509751536082989),(1587,13208413748962376736809),(1588,1504264404458881038),(1589,8338914727844826472562),(1590,36272091640008665385730100),(1591,127006881923177),(1592,846785747067592254316488155151),(1594,12323393397627210563598),(1595,1117015867454570701),(1596,3154370582),(1597,1085463728604979335),(1598,11437373169657520111647),(1599,121503753134167),(1600,9150666051479267909830),(1601,968374537145409671),(1602,968386083359547545),(1603,8892118861434395500689),(1604,1504261105521393678),(1605,12618253053189897805911),(1606,15436791879),(1607,824246703410585742),(1608,1135030266232520905),(1609,1657386792259428400),(1611,37783396502006285545832488),(1612,56630687907854),(1613,68613440138143526198296711),(1614,1040432681274490926),(1616,1013428126947156118),(1617,648596970684858415),(1618,1040432131384664214),(1619,1058441029919817774),(1620,14020088505352482938909),(1621,1504258905356886023),(1622,37783396483989687744757812),(1623,103916399558813),(1624,14020088496554242416693),(1625,76171182131347190468673708),(1626,123709890822301),(1627,29319882629919617180581894),(1628,4612231017211466883163),(1629,1040455770481967273),(1630,1085463728873414798),(1631,544988887064903712),(1632,2454411749915340110692377300295703),(1633,8670987648018525962386),(1634,120960977551507),(1635,8264938578374802260001),(1637,1630361895557619754),(1638,981886983952547983),(1639,8670987648018593210506),(1640,128657491845263),(1641,8117414157133615882380),(1642,918844285683703957),(1643,1103450634692812860),(1644,1135035763588563019),(1645,1040428282691272873),(1646,103366643761299),(1647,17833685215377460434296846),(1648,64987289796530653948436616),(1649,1396198901371297830),(1650,972895730300936330),(1651,10604380192),(1652,194075815280699),(1653,4126059831970073725397927969633190445918314540),(1655,8043748798918967836787),(1656,1053944579131490446),(1657,83571004678233),(1658,1558295504352763919),(1662,1040432681274695830),(1664,1040449725651321031),(1665,1666447868322136114),(1666,118761349890134),(1667,129204025663563),(1668,1540287703315832914),(1669,824246153520488583),(1670,11437499272096421175334),(1671,1035946125889290383),(1673,127008760782983),(1677,11585118260682304167978),(1678,824256599485046922),(1679,8633913987295756763182),(1681,1504258906229702670),(1682,1657386792259026961),(1683,1058470170803470504),(1685,103371643899066700337438802),(1687,123155906691105),(1692,12322888965331752443921),(1694,10603585551),(1695,17531121683048928624328710),(1696,788217906391597191),(1697,788217906391621767),(1698,127008760971335),(1700,86871083442310),(1701,15054128499941815549984),(1702,846779546095444138),(1703,7261716727097430492021553269448794),(1707,9298276030114432434290),(1710,139098825392161),(1711,1040455773099180166),(1713,435807185773817442327222927495),(1714,1139539913509036205),(1715,833262149740863630),(1717,1008893736698773562),(1718,1013397337601654926),(1723,8670811983992216232071),(1726,36574175471421786637598734),(1730,121510666264719),(1731,1504261105521393734),(1733,134154512908402),(1734,1135028616763613340),(1736,1044962118284271751),(1737,58827899101231),(1739,124258908258418),(1740,2072672),(1743,71334740861516985543000203),(1744,9799065734),(1745,12618117938603604238358),(1747,1040455770549117063),(1748,792729753027223687),(1749,96217066512527),(1751,123709286916241),(1752,96768768532615),(1754,463903200903553035),(1755,132503232192687),(1756,13356577678601401155626),(1757,129758144512139),(1758,13577348635934797389872),(1763,1058448728514551943),(1764,1117024664621359272),(1766,13355929156955920621615),(1769,1121523315976298665),(1775,1121524412602171542),(1776,119861063278730),(1781,91277847448039477437923375),(1782,75264635128894884081279129),(1783,13208337187767973240879),(1784,9150666051479267508390),(1793,1873559573903409184),(1797,824254950284402785),(1798,6789226074074862731402),(1800,8671010148973494280327),(1801,1013406134097330321),(1803,1053967119656853683),(1804,114852565094406981922807837),(1808,11142315338119512449041),(1809,129753781329995),(1814,1040432681274720431),(1815,123155906789409),(1816,13208413754460270772262),(1817,986391134543929514),(1819,11437499272096421175318),(1821,846779546028318867),(1823,1008926170479853643),(1824,118761685925911),(1825,190222692999250),(1830,1585333595798208585),(1834,1008893184392421391),(1836,1085496717511073962),(1837,1135036313881682090),(1839,118207768879242),(1842,108203325485551235583762519),(1844,109412398870107956040917039),(1845,594274089419844137426158207116),(1849,8744693534779314937998),(1850,1824026575072108616),(1852,98967926202513),(1853,1837537373954220104),(1857,15089702393262884872232),(1859,1842038771873669164),(1860,123617277286611945135743031),(1861,9150666051479267631279),(1862,102814874419334),(1864,1058470169058599051),(1865,1040455773099180175),(1866,117581244339748101895807014),(1877,1040432681274564746),(1883,1040432681274704047),(1884,12987070839973862924320),(1894,65288746582760457151651976),(1896,106394622792077815088644128),(1897,12618523254323059023903),(1898,96768164479022),(1902,121510666264714),(1908,10551974491763392094230),(1911,132503232192657),(1912,16106922065),(1913,9664061455),(1914,9298140877039728304144),(1919,1053921483749416976),(1920,8043744286519219970071),(1923,119857371906183),(1926,321263112565330333312722423503567937839244),(1929,65288783476248604570755222),(1935,1116994424628740273),(1937,8634098644228005576842),(1938,65289853400915678606860438),(1939,111829881506892948957519927),(1940,9298212975316300472413),(1944,931005871798913197877985361976),(1945,931005871798895159290219675704),(1949,842273747645841542),(1960,8486470663287348846742),(1964,12322934004627232448526),(1967,3874072990348069928984),(1968,111225640025575111036100625),(1974,824246703410520199),(1977,74962256293718160435437736),(1986,945838393240854617),(1993,788217356233130129)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2567410 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2a7a050c6bb0161 0x133446e88b104a2 0x24d401783a704da 0x8446b8a93087e) (w 0x17408e800b113a 0xc5a017c0190062 0xbac3bb87570426 0x28c12f85a704da)) (q (w 0x31341628285140e 0x138406e8109116a 0xc444e80210932 0xe9420c84230142) (w 0x10fc1d383d50786 0x8446b88c71526 0x17408e800b0082 0x10601780190062))) (q (q (w 0x22c42c582511689 0x1f1c69e82f50a5e 0x8446b8aa70796 0x6408e800b113a) (w 0x1745498bed116a 0x11b427280dd0062 0x286020802f09ba 0x189447185b108fd)) (q (w 0x9441f58435014a 0x34f417a852f1162 0x17f41e587c7105e 0x37423680a1154e) (w 0x8446b84e509ba 0x2c69787bd113a 0x2fb445a8019023a 0x174549802f0082)))) (q (q (q (w 0xbc02086890062 0x2b7456d402f8042 0x238c06e847d09fe 0x12c45fb852d0ada) (w 0x235c29c86fb0dfe 0x3132020c9a70e3a 0x2fdc23684e10212 0xadc57e40a19526)) (q (w 0x14fc4728081006e 0x5b41b38ccd0142 0x236446b8a930352 0x64005805b0042) (w 0x2860188d2f1c5e 0x23640508041154d 0x2f6c018889d0042 0x142424e83a3145e))) (q (q (w 0xc47178a9301ae 0x13041b38cd68083 0x121c517816d11ca 0x119402080b7012a) (w 0xe841d1850901ae 0x38bc46b88d9005e 0x840d4805d1526 0x236a017c43f0062)) (q (w 0x10634986c1143e 0x3cc429c8c1f11ad 0x13a409385af1e66 0x1a4c3b388290082) (w 0xf202ec7030352 0x1a040308491199a 0x16bc282850b1566 0x642de805d016e))))) (q (q (q (q (w 0x1bf443888e50042 0x6c40d581a9005e 0x17601888e31526 0x1b6c6698a91018d) (w 0x2acc030803d199a 0x2dc2d785050a16 0xbc37e80210032 0x2a4c0d881ab0352)) (q (w 0x189c49340958062 0x13a42d78a510a72 0x16fc3b388290082 0x2394471805d012a) (w 0x840d48a930dfa 0x39ca020c02f0062 0x29445d78cb31b0a 0x266c055405d8b5e))) (q (q (w 0xb246d588b0812b 0x19c4cd80b3053e 0x169c4e9805d012a 0x2ccc77f843c80bb) (w 0x21940378b22812b 0x22c204acb9f012a 0x2ebc5e283eb014e 0x237c44e800b012a)) (q (w 0x213c084805d11ae 0x1ea43e389df19c2 0x2a9c4d483a707b6 0x6cc1cf8d8d0d12) (w 0x1c0c37e853900d6 0x640d4850f0b5e 0x10401780310042 0x32e446c405d8b7e)))) (q (q (q (w 0xe8c1e1868880d7 0x16fc00c8b61073e 0x238c472806b0c4e 0x25602e802111ae) (w 0x19dc1a9857d11b1 0x1fdc46e85b305da 0x238c34989a914ae 0xacc15a82548143)) (q (w 0x1b042f187050cd6 0x16fc017809509d2 0x28431386931a5e 0x20a447288e300d6) (w 0x8446b88db0ece 0x256018805d118e 0x19dc34b86951381 0x2fb445a82c518ce))) (q (q (w 0x18b459f83a70756 0x17f441785b30c56 0xf0c06584de8143 0xffc1cf800b1cbe) (w 0x28e00c861b16c2 0x16cc1f980a10c15 0x189c58488d88143 0x179405088dd0146)) (q (w 0x201447188d70b7e 0x26a452b87f70ece 0x10402e88c711b6 0x2ba050c8df0042) (w 0x10b41c08cd11cf2 0x8ec31388b11e1a 0x16cc1f982ed0c16 0x235c46381a911ba)))))) (q (q (q (q (q (w 0x28e7178d2f00c2 0x36ec0058e5f0e5d 0x24d45e780a30c86 0x25437d80a10a26) (w 0x38bc46d89a90fee 0x8400c85bf00ba 0x176020802f0062 0x1c1204ac0fd0db5)) (q (w 0xffc21686430c7e 0x28472188dc8143 0x16c55387c7126a 0x333405540a19a5e) (w 0x13941e183db0147 0x6a4545846d0142 0x8446b80b7005e 0x10404a800b00b6))) (q (q (w 0x34bc02e822d0032 0x25a445840a18062 0x2ac14f8e7900ce 0x16c06a812b0166) (w 0x24a42188656814b 0xf2c313863f1202 0xe9457d842d0a7e 0x14bc25b83f311ba)) (q (w 0x1f1c46b846d090e 0x23943b38805154e 0x29c0988b24814f 0x2ac01b80390102) (w 0x2940c88057199a 0x28406e8109116a 0x34bc46d800b00b6 0x8b401780190352)))) (q (q (q (w 0x25401080b70062 0x16ba04ac04100ba 0x17405b80950a1e 0xbc01081a90082) (w 0x2e4c66680ae8083 0x28a02ec05b02da 0x84666409580b6 0x172052c0310143)) (q (w 0x83c095829d0e56 0x1541e18bed09ca 0xdc01c80a5015e 0x2a4c28a8021012a) (w 0x2c02d86f90dfe 0x1c046978e2f0032 0xc40d4802f0082 0x2946488182814b))) (q (q (w 0x1c0454985150042 0x29602086f90062 0x3442728a230785 0x34bc28a80a501fa) (w 0x1043808a931c5e 0x20a2020c0310032 0x19ac2f186c10ece 0x1a4c38282b309d2)) (q (w 0x3d7a052c8e311ca 0x227469e86c119be 0xa7c134836b1052 0x15e4493883b0ece) (w 0x2944588097015e 0x13a428a88e30d26 0x18421380b70152 0x2f3c1d288c711ca))))) (q (q (q (q (w 0x8400c81a9196a 0x2408f802f0062 0x288a053c539145e 0x12843c840b18a26) (w 0x1fdc296852f0c16 0x189c55389a90f8e 0x237420383f3085a 0x2d400485c31606)) (q (w 0x192473540c791ae 0x2764035809711ca 0x189c13d899d116a 0x4661b380190352) (w 0x1ea43e3849b1ca9 0x311a08ecaa715ca 0xfac08e88b113b2 0xe9c0638119085a))) (q (q (w 0x231c46b88e309ce 0x145406580c906ce 0x18405481910a1e 0x130c05883a5014e) (w 0xbc01880210352 0x10451780fd0012 0x143c01d40a781a2 0x640d480a71a5e)) (q (w 0xc40b480fd0062 0x2dc20d81688077 0xc401081a90b5e 0x1e82053c041005e) (w 0x2fb41a082f707b2 0xf4432b40b18212 0xfb471185030c4e 0x1f1c40284730a5a)))) (q (q (q (w 0x1d9c25b88430466 0x2c445a8a07154e 0x1c1446f8ef10d6e 0x14e446b88c7023e) (w 0x130c05b86bd179e 0x236401880211c5e 0x2c6020803b014e 0x1c742368e410341)) (q (w 0x161c55384b700f6 0x31e46c889d11c6 0x2dc06386ff0161 0x29c01088d70a72) (w 0x20402e40b18062 0x35c0a0816d05f2 0x42462984e10932 0x38bc01780210352))) (q (q (w 0xec053800b1a5e 0x17605880190062 0x31e0b683671339 0x138404ac12b0129) (w 0xbc0d480d70932 0x38bc00c803b0016 0x8401880a71a5e 0x6a402e88b5018e)) (q (w 0xc401d88c70042 0x136406c405d8162 0x32615988b0818f 0x189c32580d98f06) (w 0x50406383a5085a 0x7941f9830105f2 0xe413a88dd0102 0x2ac0578995006e))))))) (q (q (q (q (q (q (w 0x5b4666805506ce 0x231c01781a900ae 0x16c020802111ae 0x38bc00c803b0016) (w 0x2c401880a71a5e 0x6a404a405580ba 0xec0058021005e 0x38bc02a8d2f0032)) (q (w 0x51202ec031014e 0x25601b80b3044a 0x2e4c13d8d9f015d 0xe9404a808103ca) (w 0x6a402e84e50772 0x2c02d8041005e 0x2c469780190076 0x38bc02a80d701aa))) (q (q (w 0x3c3202ec031014e 0xe40f283a504f2 0x333405580af006e 0x15406a80d700ba) (w 0x34bc005805b0162 0x640d480a71c5e 0xec01780310042 0x6446668b8a80ab)) (q (w 0x1766978e2f0352 0x133422684470c71 0x277c239889d11b2 0x4744d484b707e6) (w 0x139c05283a71162 0x109c29c8d2f0262 0x23943498509074a 0x238c7178513179e)))) (q (q (q (w 0x300c051850f0a2a 0xbc0d4805d016e 0x16c01088d70a12 0x38bc00c803b0016) (w 0xc402a850f1a5e 0xc401d80a080bb 0x189c06c864c812b 0x15c46e842d07e6)) (q (w 0x16c46b80b7063e 0x1aa050cd2f1c5e 0x15c216406b8c4e 0x6346978e2f00b6) (w 0x20447280a100d6 0x2bc01b813104ea 0x1741b380950156 0x2c1d288e300b6))) (q (q (w 0x38bc69788c711ae 0x143c28485130a2a 0x640d4803b00aa 0x10401780310042) (w 0x1561148b948077 0x101c216827b0c99 0xa0402a857900b2 0xf4027863d012e)) (q (w 0x142c4f480610e06 0x2acc47288e309d2 0x6c438086fd014e 0x10401d8a930356) (w 0x6a40108031005e 0x644dc40218032 0x82017ce2f0042 0x143c054403182aa))))) (q (q (q (q (w 0xee01780190016 0x6401d8e8d0355 0xc6018803b8042 0x14b449386271c45) (w 0x1060b388d70a8e 0x2374375817713a1 0x2a9c3e3804104a6 0x1c0446f88e30d26)) (q (w 0xc411688870e06 0xec01086fd11ca 0x14446f402f805e 0x840af802e8063) (w 0x844f6802e8077 0x2a1200cc03b0032 0x6446c8ef118ea 0x17f2010caa70f52))) (q (q (w 0x1b9a017c18b1422 0x19640ee859704ca 0x308c64b87930cae 0x1f6c57c403b8d3a) (w 0xcbc360803b08ae 0x277c40288290662 0x13cc4d4876714d6 0x10607c81708077)) (q (w 0x1463e58c29096d 0x1c3c3ac874f0481 0x1141b689510e22 0x3ac503899d06d2) (w 0xb147748c0501e2 0x176236844480ab 0x1f445618b1b1981 0x33043e540618ece)))) (q (q (q (w 0xdbc31b839c80d7 0x20619b89e10ef6 0x20604082eb1961 0x11c434c84eb1035) (w 0x25e2798572812b 0xc5a050c48d14dd 0x132437b40a3858a 0xab445840a581da)) (q (w 0x2ae12188b0814f 0x22c2057c9bb1161 0x1bc445840b194ea 0x31e09088d68167) (w 0x294c18b82bd0ce5 0x21142b740d983e2 0x23644ea889c81fb 0x46654d88b08213))) (q (q (w 0x47655386cb0375 0xd1a093c89911b5 0x4ae5ad87130c9e 0xc52096c5f51161) (w 0x2134450413183ce 0x1f02099c89f114a 0x20642a4844714f6 0x15cc4bb87b50f4e)) (q (w 0x96a09dc5fd0dda 0x20642238d09054e 0x3cc4b087b50f4e 0x17f4376857312ee) (w 0x60e1d788990b4e 0x1d4438580750795 0x38dc18b833103ea 0x62e2d38777058a)))))) (q (q (q (q (q (w 0x1f120c6c3431e25 0x27fc7b9418f8f6a 0x28e07a80a2833f 0x11341d7881913c5) (w 0xab43db41ab960e 0x6de542890a8367 0xfdc691807b0f1d 0x11340d58819187e)) (q (w 0x6ee58383af16c6 0x22e2100c45712ed 0x16ba107c8bf0896 0x6a45e984e918fe) (w 0x1fba10bcaa70f72 0x17c67e42258f2a 0x8ae27989ae844f 0xea120c2ab0ae1))) (q (q (w 0xe7c1e0403b8bca 0x244c22688028487 0x9a647c8917121a 0x3ada13dc0f50f95) (w 0x2324224427d8682 0xa565c285b8850b 0x89a14bc2991161 0x14b2113c205194a)) (q (w 0x89a14ccad90862 0x1f2c0ce80dd00ce 0x2312113caa70e3a 0xa645c8853f106e) (w 0x2a9c38e819d0f96 0x1dbc458429b91b2 0x2824113829a853b 0xa6e14e86fb1352)))) (q (q (q (w 0x236457b84310e19 0x282445a80f50796 0x6446a88e31352 0xace119883c855b) (w 0xab614082290559 0x2bdc25b8e4d16b5 0x269c4d48a090a7e 0x236400c88d5154e)) (q (w 0xab44588b6d01e6 0x2a9c38e86fb11ca 0xa6c00c88d511c6 0x235214dc70311ae) (w 0xab606e80f5063e 0x89e3b782271161 0x211a15ac9510e1d 0x5b2030c06109fe))) (q (q (w 0x13840548499096a 0x1af454c8cb5039e 0x235446c86fd0a1e 0x3d4030836710e2) (w 0x37445a8c4d16d6 0x2b0c1138ce712c2 0x231c46b81930b4e 0x31c429d849e80c3)) (q (w 0x2a600c88d5089a 0x16d422884a9093d 0x1c4439f87e30382 0x1fc5b680f30006) (w 0x1844054847708ea 0x23543e385a712c2 0x2a9c3d487b90032 0x3d456e818a8007))))) (q (q (q (q (w 0xd2c0018291116a 0x25843dc87c70c22 0x18142d38aa7018e 0x11dc46385c30302) (w 0x5d446b801911aa 0x237c0c9806102d2 0x3a2a001c29b11c6 0x189c1c840618b16)) (q (w 0x1ebc4d640c78466 0x237438982f515d6 0x1d415680eb01ea 0xe3c56187c700f6) (w 0xc11388b5154e 0x51a0b6c8c711ae 0x162c5228c0b19aa 0x2dcc26841758d1e))) (q (q (w 0x14ec366819500ea 0x1134279853d0ada 0x1f1c30887670fa2 0x169c4b08aa70f72) (w 0x2f420e0c01911aa 0x1bf43f288e50b6e 0x10ac03d80750e26 0x16446e82f507e6)) (q (w 0x1fdc30881c111b2 0x26a44b087b90f8e 0xc2e185a7154e 0x238c14d88df11ae) (w 0xe0b6801911aa 0x5b6220854d0ad5 0x942e98a6516c9 0x13720e0c58b063e)))) (q (q (q (w 0x30bc28983b900ba 0x23943498043110e 0x231c45a82c50df6 0x396435c800a80bb) (w 0x1e04443823302ae 0x1bec47286930086 0x1746628537090a 0x22d416288e30006)) (q (w 0x3d407e4043918e 0x10c02ec8d509e6 0x1dbc14888b50212 0x10e46c88e30326) (w 0x397c1af8bfb09c1 0x22d4084805d126a 0xfec200876f0522 0x238c00181930086))) (q (q (w 0x273407e404391b2 0x2354279876f0452 0x238c0018043097a 0x4d45f6404391b2) (w 0x303c5fd40fd8522 0x221c0ab8e5f09c2 0x21c407e88b500aa 0x1c743b988d50e3e)) (q (w 0x2ec42d384e90a02 0xc5428aa70bfa 0x3bc447188c70c0a 0x15602188df11b2) (w 0x70407ecbb111a9 0x10c46c8ef10006 0x156381804380aa 0x37c42ac81df04a9)))))))) (q (q (q (q (q (q (q (w 0x2c1fd82091816 0x162c4fd81c118c2 0x1bf4604806180c2 0x162c001804300aa) (w 0x122c581893e80ab 0x266454c8bb28213 0x148c29c855f0aba 0x253400541358b22)) (q (w 0x16c42ad895702a6 0x2cc433b846d110e 0x1bf447286930e12 0x20e41a6871f026a) (w 0x10c42485fd0b4e 0x22d416288e30006 0x9ec46a41c1918e 0x22c414888b50382))) (q (q (w 0x15602a81c18ede 0x2b2443a8bdf0015 0x11b42498bf9151a 0xab446a86fd0d0e) (w 0x22d402981090e06 0x10c0e0858b00aa 0x1582021c1930006 0x2bfc0ba4055805a)) (q (w 0x5d62c580610412 0x54c00581051869 0x364409f41c182ae 0x51c005802d0a22) (w 0x117c6d780d702a6 0x157c0ab8ae90b5e 0x18637e8060827f 0x18e406e8471099d)))) (q (q (q (w 0x2be43a688390f72 0x17e40f28849154e 0x51e34984f31086 0x212457c88390c71) (w 0x3d416280950d26 0x11845e08147116a 0xf1401c88e511be 0x14e461785651086)) (q (w 0x64c6978a930352 0x6446a88d909e6 0x12bc1f5842a828f 0x35c2d881411116) (w 0x35e55383a5169e 0x1d340f284611781 0x31e406e80d70072 0x15e4360832d0bc6))) (q (q (w 0x212447288290d26 0xa442fc8d3d0df6 0x13cc6978a930352 0x51c62488d511b2) (w 0x231c471819302d2 0x10c00c80030c0a 0x11ec63c818a8073 0x13cc3e784450762)) (q (w 0x239434982c501ea 0x170c01c88b50df6 0x238c46c801911aa 0x2a01cc043118e) (w 0x125c662853700aa 0x31e421c80dd07d6 0x34bc54981a91a7a 0x6455387a90326))))) (q (q (q (q (w 0xec423d818a80ab 0x22d407a87cf18b2 0x2a9c3dc80550522 0x51c0ab80391de2) (w 0x231c00186050b86 0x235446c84f302d2 0x10c0c988e30032 0x3bbc62f81e48073)) (q (w 0x24fa02ac5f91d9a 0x1ee402a88b51da6 0x13cc0d48339154e 0x2fc471801911aa) (w 0x54c0ab800b005a 0xc01c816911b2 0x64c0218a931a5e 0x11b45028c5880ab))) (q (q (w 0x1540ba88b5127e 0xc0ab81530016 0x64c54981690352 0x6446a88d909e6) (w 0xe601c88e30086 0x31e407381c110e1 0x64c00181690522 0x156021801911aa)) (q (w 0x16bc33b860908cd 0x239409f8ae90d26 0x28c37e8c1303ce 0x15445a80f5058a) (w 0x6a42fe8773069a 0x1c0c46a88e3118e 0x1c5c0c981690abe 0xe400180430032)))) (q (q (q (w 0x1ab464083de80ab 0x11b45fc83a71592 0x6a403089cd127e 0x1c0c0ab801911aa) (w 0x157c02a81530b16 0x64c02181690072 0x2fc476840398006 0x105c62788188087)) (q (w 0x1e6427e8d4a80ab 0x52030c16d161a 0x3a1c3618d0d042a 0x31945f980610ea6) (w 0x22d449782c50d26 0x20e42fe8773044e 0x23743b387d11052 0x170c01c88c711c6))) (q (q (w 0x166c03a8950802b 0x15406bc9e5180a 0x237c5428b0709fa 0x2c3411388b5002a) (w 0x236447188c70b82 0x1c743b388050fa2 0x5601c8aa70f52 0x7462f874d03c9)) (q (w 0x17846af8e93020a 0x260452c829f03ce 0x17041488b0b1a7a 0x169c4e988dd118e) (w 0xec44d8818a80ab 0x3d462c87cf08f6 0x6446a8aa70f72 0x7dc1778414827f)))))) (q (q (q (q (q (w 0xfdc1d483b104b6 0x133415182a107de 0x3bc44c08c6914b2 0xa4402a8d3d11be) (w 0x34bc279813f116a 0x6446a8a931c5e 0x1ea44e980150352 0x237446c8aa70b4e)) (q (w 0x170c0c988c711c6 0xff400540158072 0x18c43488c5680ab 0x209fc23718ca) (w 0x364c5f9826505ce 0x274c144828d0422 0x170c0c98d3d0b4e 0x8a411d8305002a))) (q (q (w 0x601c88dd118e 0x1f2c07880eb0e25 0x13f45ff80d681e3 0x1bec46f8a85160e) (w 0x8f4078806111ca 0x237446380530b62 0x1fdc553871d116a 0x1d9c3e88b0d1352)) (q (w 0x10aa02ec8b500ba 0x14e42b6842f0866 0x1ee462c87670fa2 0x19c20a3c7cf154e) (w 0x51c505815300f2 0x3d46978e2f0e3a 0x23542798aa7116a 0x64c000805d0032)))) (q (q (q (w 0x23640018039002a 0x2b842ab407991c6 0x259c20483eb0b62 0x12840a984050a6e) (w 0x1e446f88430a72 0x31643e7846d0752 0x235471781af09e6 0x1ee43fb805d0032)) (q (w 0x542918aa71352 0x237447181930006 0x445a88d90072 0x37c200ac7030003) (w 0x237452c81e713fe 0x22c44e98d3d118e 0x1704381819f0b4e 0x17600080390326))) (q (q (w 0x20e441e836f1319 0x24ec3b3871b0ff6 0x8a446f88e50476 0x1bf446388e311ba) (w 0xe42e1805d0e06 0x143c4b9405d8002 0x21c40ea885880f3 0x221a0a3c90715aa)) (q (w 0xaa20a3c14703a2 0x155432d840d032e 0x1d143e684430ed6 0x34120a9c3311d0e) (w 0x15e45ae80dd09d2 0x128423681531c6e 0x2cc4384836b06de 0x1bac2d6862917ae))))) (q (q (q (q (w 0x148c16286fd11ca 0x231c00085910006 0x201445a88dd11c6 0x2a9c3d487671072) (w 0x1c7c2fe834d0ee6 0x237c02e80390b4e 0x3943e54015802a 0x1e446a4153916a)) (q (w 0x54c3e580dd01ea 0x400188b5002a 0x1bc1e5407980ba 0x1be07a8daf10b2) (w 0x320429b85b11671 0x1f3c62c83a708da 0x282c037415389d2 0x1fec3dc81530b5e))) (q (q (w 0x239446f893b154e 0x1c0c37e88c711ba 0x22d400a822d0abe 0x1e40d4801911aa) (w 0xc01c800100ba 0x256c47840018326 0x5633480728007 0x2d0c0f3832d17f9)) (q (w 0x19a4545884f13fa 0x13f427f8b5480bb 0x13f45aa406f900a 0x11345428b07161a) (w 0x13f427f863880f3 0x20e429f897b158e 0x18c430641538ece 0x2c1473d4157846e)))) (q (q (q (w 0x104c315865682eb 0x65e5e388588317 0x97c3e582b50669 0x86c30581370092) (w 0x67e17585fd105e 0x1f2c0ee80e301bd 0x4dc0cf804904be 0x17f4417821b0c16)) (q (w 0x1e446c404985d6 0x1f4446d88e311be 0x44978767100a 0x37e47286fd0c0a) (w 0x5427e80d71169 0x32345428b0d1162 0x1f4446381931a7a 0x20144d487f70316))) (q (q (w 0x237c2f2847f0ece 0x6742fe882f11b6 0x2a9c38e871911ba 0x239449780df1b32) (w 0x2fb200ac00111c6 0x84c45a85cf074e 0x39ec43881dd1d0e 0x13fc28088d51cea)) (q (w 0x1b0c36084e909e6 0x15342a4836f146e 0x231c49386e31316 0x1d9c41c88290d26) (w 0x1c4a06bc5fd105e 0x18403a80df858e 0x189c30e82330ebe 0x1f2c0ce800f01ae))))))) (q (q (q (q (q (q (w 0x5446d88c70b7e 0x1c743b387d111c6 0x38e41f8001154e 0x3a1c45a8c3b0539) (w 0x13fc46a86350f32 0x2f2406b8c2309fa 0x20a45d185e5100a 0x236c46f811b0ece)) (q (w 0x238c00a86930002 0x5145d28ce6826f 0x1fc444389970282 0x20e4463819311ae) (w 0x169c38f87c70ece 0x1f2c06e8aa711b2 0x794069800a8317 0xf4c01b802d1b5e))) (q (q (w 0x7540a081450b5e 0x2b54458885910ea 0x67403381931a7a 0x494438818b026a) (w 0x4dc46c87cb01ba 0x46c5d184e9065a 0x236c2df80e311be 0x20a447180150d26)) (q (w 0x2a9c38e87671072 0x152451b40378002 0x3747c2852b0d82 0x236c06b862f0f96) (w 0x1a4c63288290fa2 0x231c16087671072 0x222c46e883f08da 0x1a4c01b831d0e32)))) (q (q (q (w 0x34e00088e3002a 0x1bac5d186290091 0x1c6446e80d311be 0x26a441487f7006e) (w 0x1b6400088db0ece 0x5647180150d26 0x1ca01bce0b0651 0xb4402f4049822e)) (q (w 0x45c1018c830652 0xdc705805e81a7 0x17c168832a80bf 0xb44094405f9c16) (w 0xb342368cf481af 0x1f1c03380d31516 0x34e2fe882f154e 0x3d44274832d136d))) (q (q (w 0x2ae2071c48d12e6 0x2cac58384e90a72 0x368c595890a822f 0x21c458412589e6) (w 0x22c40bd82cc810f 0x17f4417876f075e 0x67403387cb01ba 0x142094caa70e3a)) (q (w 0x14fc563805189d2 0xde0248036826b 0xca416881f903c9 0x1f1c14c4137864a) (w 0x14fc0c5c38f154e 0x20fc46b88c7033f 0x1e447141af925e 0x1f4446f860511b6))))) (q (q (q (q (w 0x40d78767100a 0x237c46c8eb911b2 0x6bc3b387d111ae 0x4a406988d4835f) (w 0x2cdc05b8b8e81a7 0x39446a81470a1e 0x22c406988b501ea 0x236c0c98ce71a7a)) (q (w 0x235c56180dd071e 0x1bf4553871d118e 0x34e00a8001035e 0x1d458680bb196d) (w 0xe3c00782f50316 0x1d9c3e888d71586 0x231c4718aa70f8e 0x110c346414781a6))) (q (q (w 0x1c4c3d784811006 0x2bac03a80bb0942 0xe3c00788dd05ea 0x1f1c46388d71586) (w 0x34c0a388d9154e 0x34e00088db002a 0x1bec078806111c9 0x22c403a805f116a)) (q (w 0x1f2c3b7819d01ba 0x1d9c55387d10e3a 0x34c00a80bf11c6 0x1eb408b405f91b2) (w 0x2a140378ad8828f 0x13cc466406f8ece 0x62c0a388d48317 0x5402f88df1de2)))) (q (q (q (w 0x236406988e3118e 0x123455489ea80bf 0x235409489cc828f 0x1bf43e580dd028e) (w 0x34c00088db002a 0x26bc46f405f80be 0x1b644b984e90df6 0x23541158ab0835f)) (q (w 0x23520d7c6d9035e 0x22d4076820d0142 0x239403080f10e26 0x37403d8075035e) (w 0x236c47187cb033a 0x1f442de801501a6 0x17c553871d0ece 0x38c46f40a18002))) (q (q (w 0x14c3e580dd0e06 0x13b422141af91b6 0x239450f8bc305b2 0x1c0c38986fd11be) (w 0x3b4079819d00ea 0x236c0d788d50f96 0x1c743b38829100a 0x28446c8aa70f72)) (q (w 0x34c02f85bd11ba 0x56000801511c6 0x184418580f30d51 0x1f1c3dc871d109a) (w 0x341c373405f954e 0x13dc56740a18a5a 0x65403d80751132 0x6446a852f1932)))))) (q (q (q (q (q (w 0x2fe427b8c1c81a7 0x150c06985251a12 0x1c743dc86110a8a 0x23541d78aa70f8e) (w 0x1f7c5f440ed8032 0x12dc296846f07da 0x2a9c3e387671052 0x6be3c688210fc6)) (q (w 0x206406987df12f9 0x1ee43d487e3035e 0x23541d78aa70f8e 0x206406941af8032) (w 0x23541d78aeb07e6 0x10445aa40d38032 0x4451241c18732 0x13dc26281a1159e))) (q (q (w 0x4ac6914011898e 0x22641fa819501e6 0x2a9c3e387a901a6 0x235423c85fd105e) (w 0x6bc2dc412b8032 0x2a9c3e387a901a6 0xfd4008812a835f 0x201400c88d5184a)) (q (w 0x20bc2f2871d0ece 0x1f1c29684b70bfa 0x2f41114011954e 0x68456e84d300ea) (w 0x14da03ac7b90e3a 0x13a4236838d0272 0x2f62af84d109a6 0xe3429b84e90fd1)))) (q (q (q (w 0x348c64c843f07d6 0x6a41d780bd032a 0x1ee43d4801911aa 0x8c205ec55f154e) (w 0x7fc62984bb0a3e 0x79401982b7067a 0x3bc40168bc10e9a 0x22d4691820d087e)) (q (w 0x1f3c3d480dd032a 0x236c0d48aa71132 0x13cc0c98d2f1526 0x323446a88e311b2) (w 0x64c00081690032 0x3b40084033802a 0x237c23f85e5035e 0x17c2fe8703105e))) (q (q (w 0x236c47188d511ae 0x5400c8c8d0066 0x1c6423f40118002 0x4405e88da81db) (w 0x64c00a81690002 0x5637c80118066 0x11aa019c10f0db5 0x377a05ece7913ae)) (q (w 0x8245228345004e 0x25fc69384010016 0x9e2c58b4913f6 0x27c2087c8090305) (w 0x2df42b7412b867e 0x15209ccaa70f52 0x45c274853910a2 0x1562468a85160e))))) (q (q (q (q (w 0x5a628183e50f95 0x60e29086f514ed 0x138427284851a01 0x79c6378a6a832b) (w 0x65649a81948343 0x3920d7cc770d1d 0x2e2459941cf8a1e 0xe920fbc28b1a4a)) (q (w 0x80e2c581090f12 0x2932108c0f50795 0x243a10dc2a30542 0x2b62111c8f3026a) (w 0x2a2a0e0c4530382 0x14e450b86190da6 0x12344b984e90ae6 0x13fc100422780a6))) (q (q (w 0x6401d88d48403 0x8c62db81568077 0x7063b388050381 0x8de07b88011e4d) (w 0x9aa0a9c69302a5 0x26344c0836f0136 0x2c1c1d7879c8137 0x96e27884eb089a)) (q (w 0x281a132c4f31509 0x113c4bd426b8466 0xa6627987e68523 0xa6e4648afb15b1) (w 0x13cc0c18a851231 0x1fd20c1c0431722 0x23542da87e51d0e 0x1a433b836f08da)))) (q (q (q (w 0x170c349899d0e12 0xd342d38777058a 0x1d741db40698bfa 0x1c54030429d8b26) (w 0x45c12d88d48553 0x13f40e089e484b7 0x18520e0c201135e 0x2a1456980dd1f26)) (q (w 0x1ee42798cbf024a 0x1e3a15acaa7134e 0x3bc07b84a11b6a 0x6dc68488cf0882) (w 0x13cc65f8043024a 0x2a9c4d38b0d0f72 0x1eec3bb89bc8087 0x3dc06c8bf8824b))) (q (q (w 0x294c6da8b1f052a 0x1ddc30281f1075e 0x3662fe882f0b4e 0xa5654a8d13034d) (w 0xade029882b0b79 0x10e15a80431161 0xebc3f185b70ef9 0x2fc409d8e75085e)) (q (w 0x269c5868cbf09e6 0x25ec45c42b5954e 0x4ee563813a8573 0xb0631485511951) (w 0xb1e3ea805311a9 0xb2643f8abf11f5 0x21a4429888d0379 0x24742a88970859b))))))))) (q (q (q (q (q (q (q (q (w 0x1b0a166ca7d059a 0xb143498d0d0b8a 0x3a627d80e885a3 0x574458816114cd) (w 0x7e60fc88b085b3 0x22c2128c2511161 0x93c4584247848e 0x81e10388b0849f)) (q (w 0x22c2172c9851161 0xac4458408d811a 0x93612688b08563 0x22c2102c2051161) (w 0x20c45840898112 0x7f60fe88b08107 0x22c2157c2af1161 0x29cc45842ab8556))) (q (q (w 0xbae41688b085cf 0x22c2177c2811871 0x326c45842f5942a 0xc061408c6085ef) (w 0x1ec2105c2810415 0x336c45843138502 0xcd66a188b0864f 0x22c219bcd4d1161)) (q (w 0x204c4584339976a 0xd1e66788b08687 0x22c21a9c80b1161 0x305c458435f8ffe) (w 0xdb66b388b086d3 0x22c21bacc831161 0x32f445843819c1a 0xe166d888b08707)))) (q (q (q (w 0x22c21c5c9791161 0x25ac458438d9c26 0xe4671d88b0871f 0x22c21ccc2811cd5) (w 0x38cc458439d973a 0xeae74888b08743 0x22c212ac28104a9 0xa044e743b79aee)) (q (w 0xf161408a868777 0x22c2048c2810121 0x21d445843cd8dc2 0xf565e288b087a7) (w 0x20d21ecc2811621 0x374c45843db8502 0xf7e4a688b087bb 0x22c21f2cc431161))) (q (q (w 0xa0453043e796b2 0xfb636888b087d3 0x13ba1fbc5071161 0xa045bc43ff8502) (w 0x9c613888b08803 0x22c2202ca271161 0xa0460d44079aca 0x103650988b08813)) (q (w 0x22c2209cb9b1161 0x3e4c45844159c5a 0x10661408ac0882f 0x22c220dc9a51161) (w 0x36a4458441f9b6e 0x109665d88b08847 0x2c52213c9f91161 0x369c458442b8502))))) (q (q (q (q (w 0x10ce64388b0885f 0x22c221dcb211161 0x318c458443d98aa 0x111e51988b0888b) (w 0x22c2224cdc71161 0x12ac45844539c22 0x116e28b88b088af 0x22c222fce0b1161)) (q (w 0xf8c458446193e6 0x6ce0d988b087c7 0x22c2231c8551161 0x22c458403f807e) (w 0x119639a88b08117 0x22c20fdc1fb1161 0x33c445844679752 0x11be32088b088d7))) (q (q (w 0x22c2238c4831161 0x1aac45841898312 0x11f65af88b088f3 0x22c2240ccc71161) (w 0x31ec45844838b46 0x121e6a088b0890b 0x22c2140c2811631 0xc64458417b82f6)) (q (w 0x122630988b08633 0x22c213ec27d1161 0x30ec4584037806e 0x123e45988b08917) (w 0x22c2113c2271161 0x174458412b8256 0x4de09b88b080bb 0x22c2120c2411161)))) (q (q (q (w 0x2f445844918cd2 0x125e00c88d4817b 0x27604f809d0515 0x2c44c80ff10f9) (w 0x19c0d380dd0186 0x1ea424b81a91a46 0xcd4005428b954e 0x5de0bb877e8937)) (q (w 0x33ac11a836f06ad 0x1ddc38f834d065e 0xb142d385fd0af2 0x4fc15e894a893b) (w 0x27c5ea413f86de 0x128627a85c6813f 0x221a254c13f1319 0x90c20144ab829e))) (q (q (w 0x2352121c3010416 0xe9c0d044038b0a 0x2ee424b806e8343 0x12c6008889c895f) (w 0x2d8c6d18be71eb1 0x2c2424b832f04ce 0x12bc40287a90f72 0x2a9c2f2806f08ba)) (q (w 0x236446f8ef11092 0x1b6430288c711b6 0x3a52037c6fb11c6 0x17942fe81c1105e) (w 0x8d415082868383 0x17942d3802f13a6 0x3a24168402f83e2 0xd3473d8657022e)))))) (q (q (q (q (q (w 0x23543e888290eee 0x17f41008ad90e36 0x235c02187670b4e 0x23942f2897b1276) (w 0x236c46c88df1de2 0x1bc2588305118e 0x237c01d88e48087 0x1bc02188db11b2)) (q (w 0x9cc443403b91c6 0x194c3028b6f02a6 0x1bc47288d90076 0x33ca01dc4b1118e) (w 0x2bb40b880438386 0x1b6c1a18227034e 0x4ea08bc08b1492 0x4ee46a8c8d09e6))) (q (q (w 0x12c4182803b022e 0xee03788e511b2 0x173c3b185ed1d05 0xafc38983b3001e) (w 0x1ddc18783150172 0x7c42fe882f0b4e 0xb0c38941179b6a 0xdbc3b1835700fa)) (q (w 0x36d408b8e87046a 0x1f4438f80610076 0x236447287670b4e 0xee03788c711b6) (w 0x87c227841710b1 0x22c44c828b01ba 0x45e46d8497060a 0x255439d8455037d)))) (q (q (q (w 0x1b7436f8a370e86 0x3dc1ac836f06e2 0xc542f6869d0d3e 0x7c42798a6b0b4a) (w 0x26f43b388390fa2 0x5c624b85a70eee 0x31142a686df097d 0x1cec0df809d15f2)) (q (w 0x13cc1b783710e86 0x1d9c41487d1092e 0xd5a04ec5a713a6 0x3dc1848a4f046a) (w 0xcbc04e88991b6a 0x26f458f81710662 0x7c42d387770e3e 0x231c46d88e5022e))) (q (q (w 0x13cc03784b10022 0x153a01dc03b092e 0xec46c406f8292 0x45e37e803b91c6) (w 0xc3a113c1e710dd 0x2e8c68682358a62 0x169c3bb87671052 0x17940f885cd0b62)) (q (w 0x2a143c5fd105e 0x13ec46a848f1436 0x13a40e3847d10e2 0x151c15980a0838f) (w 0x1f1c3b3883911ae 0xb62050c887154e 0x29244b9428b8396 0xa2c43884fb11aa))))) (q (q (q (q (w 0x13a40e38a990142 0x1d9c41489b705a2 0x17f41a685a70eee 0x282159c8e5118e) (w 0x2e1c145847d1532 0x236c47282b3172a 0x12c4045803b118e 0x1c0c08b88df060a)) (q (w 0x138c46a428b8076 0x11b406e84cb09d2 0x1a4c38483170236 0xd342d38777058a) (w 0x17f44178a25074e 0x23540818ca08237 0xa1c5ca811b005e 0x23940f88a25074e))) (q (q (w 0x181418288c711b6 0x20bc08b84b10076 0xea017c28b0bfa 0x238c01788df0e06) (w 0x236a01dc6f9005f 0x34f206cc8c701b2 0x3d6418b8067177e 0x236446f82c503e2)) (q (w 0x169c3bb88c711b6 0xfe208bcaa70f52 0xa9c4bd854901e2 0x2274778816d160e) (w 0x236c46c88df11ca 0x1d9c3e8803b0c0a 0x2a9c3d485a712c2 0x25ec13988ee8237)))) (q (q (q (w 0x237c4728ef1160e 0xa2e3b387d111b2 0x235a08dc11b0076 0x239424b82b397ea) (w 0x2ebc2368536857f 0x248c07a83eb17f2 0x1ea446c88df113a 0xafc1d782c3954e)) (q (w 0xec46d88c7092e 0x102168c11b0b7e 0x21c40d3847d05b2 0x1ee47ac8b3b00ce) (w 0x237c6468aa70f52 0xc1404588db11b2 0x640d482d10083 0x45a168c11b092e))) (q (q (w 0xb4408d84970352 0x228a08bc02f0e02 0x25ec46b42d18536 0x2392187c8e51de2) (w 0x1c0408d40a18142 0x2042cf411b805e 0x13c42e8807503da 0x162407a85b10b2a)) (q (w 0x3bc444e82c3188a 0x1d9c41c87d111b2 0x20bc55387b90f52 0x2a4c08f88e50bfa) (w 0x1adc2918497075e 0x1ec210407591b6 0x237c44e8f5901ea 0x2a9c3d4849711b2))))))) (q (q (q (q (q (q (w 0x231c03a81ed91ae 0x46c08b803b11b6 0x53c122403b805e 0xea03ac1a905b2) (w 0x125c00c81a90082 0x45c06c403b8236 0x1c0401d811b092e 0x4d446b403b805e)) (q (w 0x36611c8a068083 0x20208bc27b1139 0x2542ca84f10426 0x3d43e780a316ba) (w 0x47c24b88d9113a 0x1ddc3b388391526 0x239204ac2c50b4e 0x65a08dc8d7033e))) (q (q (w 0x53c20b819f91de 0xd5e0e4843285b3 0xbe01786ff0075 0xee01780391139) (w 0x2341f686cf1da9 0x5840058c31040e 0x70c23e435982ba 0x21c41fcc14b06e3)) (q (w 0x1404219c8870843 0x3bc446b8a850e6e 0x115647188d911be 0xbc463803b06b2) (w 0x236413288de86b3 0x11f646a826591c6 0x1bf401f435986b2 0x123e1ac802f0076)))) (q (q (q (w 0x10e446b83f5046d 0x216403389c508a2 0x374077838d1ada 0x127a1fac1cb066a) (w 0x63c228806709da 0x57442c8d6d11ae 0x2c05a848901f2 0xfd418b81e705d6)) (q (w 0xd3443881cb066a 0x17f42d087770f52 0x170c30285a7154e 0x237c47182c511aa) (w 0xbc01d88c7016b 0x221a07cc48f06b2 0x2be4438817707f2 0x238c46c8ef10b42))) (q (q (w 0xec46382c5092e 0x2d4017418f81f2 0x63c01d80f90032 0xdc410f40b5918e) (w 0x235c3bb81611c6e 0x10a4362853f1066 0x239446a869309e6 0x3e618286fb007e)) (q (w 0xc1407c83f91729 0xa6446a40f991c6 0x221c37d803f11ca 0xbc47188d901f2) (w 0x3e601d88c7016a 0xc141fc821f1825 0xd5c122418f892e 0xb140c782998a9e))))) (q (q (q (q (w 0xec05a80f9118e 0xec38180b48077 0x21c408180208077 0x7142bb85011de6) (w 0x1f8205ac8df11b2 0x2c0338ef3077a 0x237c0ae81610042 0x235c778873681f3)) (q (w 0x14044bb418f910e 0x79c07c88711de2 0xb142cf8d0d01ba 0x2d40c785a70eee) (w 0xbc46c88490fa2 0xfec135862081f3 0x2e5408181950c86 0x2dbc472818f01f2))) (q (q (w 0x99446a80b5110e 0x238c46c88490fa2 0xe401d889d060a 0x9ca07cc8c7005e) (w 0x181437e88e500d2 0x231c47180f9113a 0x2392034c02f0072 0x3e416286fd0636)) (q (w 0x1a60348887118e 0x1f1407780d9046d 0x36624b801911ae 0x13cc44381770bd5) (w 0x1272077c49711b2 0x3ba07cc8e50d26 0x236427980d9029e 0x1ee416284970c0a)))) (q (q (q (w 0x3662fe834d154e 0x1f8c11c81ef0e21 0x131c2da8a07062e 0x1c2424e867708f6) (w 0x36437e88e50d26 0x169c2fe8777069a 0x181446388e3058a 0xe401d889d0b86)) (q (w 0x1a60348497005e 0x1e1c23684e90ae9 0x23943498709093a 0xbc2e186050df6) (w 0x231c4248829058a 0x3e206cc5fd069a 0x36446a84f30df6 0x1a401d85c30c0a))) (q (q (w 0xe444e88e3118e 0x1a201dc8d9005e 0x196201dc03b0e06 0x178c49583150ee2) (w 0x251c0f3829f0c4e 0xbac1d58dbb0d5a 0x24fc0058b9509b6 0xc7c08680dd0206)) (q (w 0x22742c58119060a 0x1a601780390076 0x33406cca650015 0x7f40f2841d12b2) (w 0x1bec08c84071abe 0x1a447140cd8b16 0xbc37e86fb019a 0x43421540698076)))))) (q (q (q (q (q (w 0x3362c58025063e 0x2354077c6fb04c9 0x227403480cd01f3 0xc14017803b0072) (w 0x13441d3820a8207 0x40a0cac0dd01fe 0x2c0c00541038dfa 0x7be2c58447038b)) (q (w 0xf540f781191019 0x12ac57641ef8b16 0x236447284f314c6 0x1ba2066c0cd11aa) (w 0x124c17781e105ba 0x42410186870bee 0x7ba0f0c1ef0b16 0xec01c889d019a))) (q (q (w 0x3360818305005e 0x2cc444381c31e49 0x238a101c6b1057a 0x14d418040cd819a) (w 0x164084868702c2 0x40c0f780cd0417 0xbc2c58039113a 0x8d2066c03b060a)) (q (w 0x40e2d385a50eee 0x29ac0f385e31489 0xbba081c58b0206 0x162c1178a450442) (w 0x2e540ca81448443 0x2a9c08187b9065a 0x227447188d909e6 0x88424b81a90072)))) (q (q (q (w 0x6bc034858b0df6 0xc1401780cd0032 0x1252034c6fd0076 0x80c443868701a2) (w 0x8840f088d7072e 0x2e540ca81450282 0x1c7c3dc8103065a 0x23942d38aa709e6)) (q (w 0x162c46388e311b2 0x1a40f784970352 0x640d78039113a 0xec182802f019a) (w 0x162c03481ef0416 0xc1401c803b113a 0x3bc43ea4039805e 0x1a627485728077))) (q (q (w 0xc5a066c6f90071 0xc3c46c4103844e 0xafa0cac0cd0283 0xacc47241af819a) (w 0x6be0d788c683c3 0x1e7c3cc83c90ddd 0x258415380f08407 0x53c44e420b8b4e)) (q (w 0x1ea42a682030416 0x2a9c56c8887094a 0x237c7788b69150a 0x148c30288d911ca) (w 0x1bfc0cac195019a 0x1d4c73d42038072 0xea410981f50102 0x47c0518b5d0762))))) (q (q (q (q (w 0x1d4549889d012a 0xb1447288d9092e 0x169c3bb87671072 0x227469e821080eb) (w 0x2061018497029e 0x1d40408a991899 0x3bc43b387d1188a 0xc1446388d911ca)) (q (w 0x33401c86b70b86 0x1bfc0178203092e 0x6bc10140758072 0x1d601c870100ea) (w 0x20601c87010329 0x2a066c65104a9 0xd145818195840e 0x1be41e982c3074e))) (q (q (w 0x125c01780750b16 0x2d6a0d7c0390102 0x2b7457b884309e2 0x6bc46b853f17ee) (w 0x169c55389610f8e 0x239424b88d911be 0xab401c80810df2 0x6be03a802f113a)) (q (w 0x6bc1ea82950389 0xbc01c858b0df2 0x1c0404081a900ea 0xab45b641af8072) (w 0x6bc2d38961113a 0x3320e2c02f00ea 0xe942fd828103be 0x4240b0830107f6)))) (q (q (q (w 0x32ca066c58b0df2 0x125416e83a303c6 0x4262c5893f1326 0x42400380090485) (w 0x3340e240098b16 0x20400c81af0012 0xc1401780390df2 0x2601c86ff00ea)) (q (w 0x2c1a017c6f90961 0x2374314820b02ea 0x236447288df113a 0x1d9c40287d111b6) (w 0x1d6004802f0073 0x28c5ae821313c1 0xb1424b85a70eee 0x1a4c0ab869b113a))) (q (q (w 0x16cc33b89a90fee 0x20616285fd069a 0x47c040802f11c9 0x237446d88c71526) (w 0x238a03ac00900ea 0x11b44e286f91456 0x3bc438c89770cf6 0x2062fe834d11b2)) (q (w 0x244448980791211 0x1d9c40287d111fe 0x231c162808080f3 0x1152040c00900ea) (w 0x231c03a80810df2 0x24e0a780928103 0x50404088c700ea 0x2f6412240818102)))))))) (q (q (q (q (q (w 0x5840ae81eb029e 0x17f41a68a6c819b 0x231c06682c50032 0x1bf400480750102) (w 0x110c2f3887880eb 0x1a641f780f10f32 0x1c643c28ae1047a 0x239446f889d11ba)) (q (w 0x26a43fb830511b6 0x24c03a88c70012 0x2372040c8c700ea 0x239446f88d7059e) (w 0x1fdc040810991b6 0x20600480751352 0x11ec10a81f3149d 0x19ec34d88850b96))) (q (q (w 0x1e146468157047a 0x236c47288dd0e32 0x26a43fb882f060a 0x231c2fe834d058a) (w 0x20400c849700ea 0x19546e640758012 0x237438c89451bd6 0x231c18288db11be)) (q (w 0x17f441785a713a6 0x1d400489a90fee 0x235462889c480eb 0x1bf444e826508aa) (w 0x231c03a85c10002 0x332040c6f90012 0x5dc09088d70dfa 0x168443883f9110e)))) (q (q (q (w 0xb1400088e3113a 0x20437c8497118e 0x1bc1a1408180ea 0xf4473d406f8112) (w 0x2cac58382a701e2 0x20143e888d91612 0x237c2d389610ece 0x227431480110e02)) (q (w 0x20447288df11ba 0x1f5443840cd8012 0xb044438ef107f2 0xfc46e88d911aa) (w 0x20403a88e511be 0x243b388390fa2 0x2a62078c8c7019a 0x238c37585a10842))) (q (q (w 0x235438080810012 0x3340408075007e 0x33607888c7058a 0x1adc0f38d450129) (w 0x170444e80110146 0x242d38777092e 0x231c040807511ca 0x444e4095819a)) (q (w 0x604a870100ea 0x125c463809303c1 0x604080cd0002 0x2403ac9b111b9) (w 0xefa000c001118e 0x20646f885908b2 0x24e59d8741037d 0x27442b984a70d41))))) (q (q (q (w 0x374098846a812b 0xfe40be88868147 0x31443888d708da 0x2354274850100a6) (w 0x2364471822b135e 0xc1444e86d911b6 0x2a9c3e385bd0002 0x31646f80090022)) (q (w 0x13a446a83a717c5 0x26bc1158a25172a 0x236447181f1050e 0x20bc36c830511b6) (w 0x227446380010bfa 0x31646f8011018a 0x69c066c0dd1b45 0x2364471889d00de))) (w 0x125c0d4801111b6 0x31455387b901e3 0x23f 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,131953878523959),(1,1053965472737525852),(4,15772106807),(8,16644522015),(10,16980066335),(12,1761313),(16,8855446079904683008014),(18,1058472920454586482),(19,9187537021628080119922),(23,16980066462),(24,131952066838671),(25,1035946124077326450),(26,9298276037814302253171),(27,69521167556555817523879982),(28,623994323983120713865912311840),(29,12987588745134245937177),(30,515043508537341656271311437958),(31,76170849999845026569764896),(32,8043748758783235719199),(33,5940567750395011276889),(36,8486470648441726771297),(38,842273747042017394),(40,7932514332894577295391),(41,8338914727845095194738),(42,871575984278289154396748783648),(44,1058472921126355058),(46,3992146486540372869494031026189837432487993390),(47,4464630036425815547935),(48,15054128499943426236448),(49,1053928080819052591),(52,119303521927200),(53,299610809315837415856003088415),(54,1035886744274690095),(55,1008893737302343713),(56,1080943082385825830),(57,1035928528602734689),(58,1053905538683166767),(60,614090803668837671664438034464),(64,111230030490288337657274415),(65,79724190720046),(66,396184641297983586949361090574),(67,79724190687278),(68,87420906364974),(69,8671005642624014049326),(70,87420772081710),(72,64986515033280657189027887),(73,67299104110882479277772500344410177552),(74,61811637402339112532626403767691411488),(75,544988887400505376),(77,1432403508107330042181900375915180327583513747116402656373032150712337),(78,11419330876944643449414968183578153070633911828504),(79,91277847348960285098778641),(80,9298217478919282982971),(81,767593553380252143276947595310),(82,123624987881505272054931479),(83,132503030833198),(84,56831271429373137993688161804890660882),(85,102815948431406),(87,8892172917275247042606),(88,1058448728111824942),(89,1121523314097201198),(90,7140002459412023686290973458292768),(91,121510666362994),(94,70729023460508924260737070),(95,129207314276466),(96,981871590655582346),(98,626472622134691632560453640224),(99,1058472913676378155),(100,132503030603822),(102,12618253056488432738391),(103,10183021592041931055122),(105,856755456956014979395078070303),(107,824258247879999602),(108,129207784063110),(111,15089954598690576482310),(112,101716906573991),(113,4665496491563606182292041658933351),(114,83566574952471),(116,544998782669348889),(118,108207716346633456483983430),(119,1139547060199677984),(120,103372308198062426455130145),(124,1139547060200718368),(126,1117015867252146208),(129,93698023552660209299472406),(131,968390482211733654),(132,109417084915129658791116915),(134,8671010164365583343730),(135,1010193832474650401088337084447),(139,86867257516064),(140,9150666051479267237934),(141,9298140851198654414879),(142,36574212297355938035589142),(143,626472622134691632560453640238),(144,63228093358167),(145,10604372000),(146,103669853607938883508887577),(147,126449743486998),(148,41875712486706382904238911376719085599),(149,9187316318854703898670),(150,8855495628299160141870),(153,69521278372114504304230430),(154,7932662954980949622815),(155,6789226072424991047726),(156,4169401057653117149198),(157,69521130397321206759694368),(159,940943842255763620476385353773),(160,1135039062526869536),(161,7416487435122425118868),(163,71032878418063697518968946),(169,309521584070644009649404862496),(180,67959215394035584199972730625738399754),(182,1585335794821341216),(183,120407194747014),(184,20771641860746319087125306837576196126),(185,9298276008122253205596),(189,1058469619772219438),(192,128657491935347),(193,7140032177227444083076540836536352),(195,129202213937266),(196,6383339152709354840110),(197,4464548962835691429920),(198,75263602079690012673384598),(199,8855419025867768553504),(202,1040423332942528558),(203,79171347513376),(204,725166959570427995),(205,157232310509590),(206,157232310509582),(207,1134992877668802592),(208,8522940745992001486887),(209,1558308699096408138),(210,9150638968851158327395),(213,3925396716716939097659451161463684616784445471),(214,86871888756769),(216,86871620321313),(217,8892366574258851520558),(219,8855473039376483287072),(220,1974481),(221,32156849903345165088018794460827794747627621580831),(222,53332219731985),(224,2515318406800869495211766445293600),(227,557121078272650007635781427246),(231,8302012232489628852247),(233,61484056442545548688442607980019204146),(235,136901614207129),(236,9150666050926625734753),(238,222104838832168),(246,72543814300094359459520545),(247,9298276035065321242670),(251,7464753769372479635635926917586958),(252,100616656707630),(253,118210050646062),(254,127004935774254),(256,544997683828957216),(258,127005875298350),(259,127004801294382),(261,224853819129887),(262,1117019163707097185),(263,70730204047590304023756831),(267,68009751716821545016410145),(269,279792282563706816537764642822),(270,127006882013353),(271,100065759387671),(273,623991301078208245865556213791),(274,7018421895296153251793295267594271),(276,15503646766),(278,86871888511009),(279,136355549880457),(280,896375582989850701324553248813),(286,1630361895557357579),(288,8671005642624953622574),(290,123155772538913),(291,129204227498030),(292,4612167956919937654801),(294,102815813951534),(295,129205167022126),(296,129204093018158),(299,4612231017211802509372),(301,3925385811234110552867061989478300982734168096),(305,7342497225312351914061631659786246),(306,1117024664016314400),(308,614090803668837668365634642007),(310,58829979648070),(311,136899802136609),(312,11812298798),(313,10671595610),(317,47832447057951),(318,9187518980838405644334),(319,8892389092256384262289),(321,3288653839),(322,623994323613861535831061430302),(323,36574175471406391864254511),(324,1360113478899417102),(325,1135039062526386208),(326,1360112928808026126),(327,614085967374930066595136536608),(328,563003285842427921),(329,129208119910446),(331,96768432914478),(332,8892339537266178637857),(333,623994323614131752908215287838),(334,454635022699863378487843325293418296983624),(339,157232310509579),(340,871547571053319614282514890784),(341,97318390079534),(343,97318121644078),(344,132503030800430),(346,2535600816404299764167285038989344),(347,70730241089736278185074802),(348,65893172346843405402685472),(352,114852565058373787259985949),(355,58490616181380682658020269913045991449),(356,6937208072120736654353789046415415),(357,702620371849273391),(358,7140032177226853480985126740172832),(360,76171182081803192493146142),(361,102816485367922),(363,102816619585650),(364,623987974355209308148980891680),(365,102816350888050),(367,6936818044912748806259),(368,837768498751094899),(370,1044962120431624238),(371,103915459821614),(372,921139219441970303187357958226),(374,13355960682153648021546),(376,115461137539186),(377,1013397337870090382),(378,1085494517078237230),(379,68613440138141325228826670),(381,7969808679346279465096),(382,8671010166018608849031),(384,8670987639222432776239),(389,12618090917005437362198),(391,1135039062123225120),(392,1396146674501828630),(393,569508639874070957905968783407),(395,1396146124410372118),(396,97316510761006),(398,1053968764427460658),(399,1058472920454709362),(400,3793263735438554786575352534868118),(403,1040428282355720238),(410,720663361822449710),(411,846779546095403054),(412,96768432947246),(413,1121499123834781831),(417,87420973473838),(419,8670987648018592907310),(421,12618117929806504124441),(422,3449203),(425,824256598612434990),(426,118757322833991),(427,1085454931639541806),(429,940939013525403961419945697309),(430,172627285393450),(431,1058448727910498350),(436,64986588923839743926525998),(438,833259400894464046),(442,968374537145081902),(448,6789226065277897228334),(449,1085460978416599086),(450,96767157788718),(451,102816753819818),(453,128104447197230),(454,1013397337400287278),(455,71032472544640482080079918),(456,846779545893888046),(457,1288059732145463310),(458,100615985537169),(459,563012631691485213),(460,594274089346003109689253003311),(461,9298240005717674639516),(462,842274846687969326),(464,986391134543888430),(470,126037084298727963754987549),(475,8670811979043004538926),(477,569516196250901509625036562479),(479,111230030490288337657135151),(482,1035928530280669231),(483,1657386792527667271),(485,30238650318862),(486,132506922868782),(487,76171182126842491328790570),(489,1058470171943985198),(491,12766200828187407769630),(492,1035925232282550319),(493,126455045496879),(494,1121523315976249390),(495,1040455773166034990),(496,7895918098815776399390),(497,571994192503022838055887429655),(498,1040428280677720110),(499,8523368657782637125678),(500,8633846428353745231919),(502,1044962121572474926),(504,4612231017210795745367),(507,7932924208294592069678),(508,87421711753262),(510,1053963273782313099),(511,8486326530504804917295),(512,1035946124077326383),(513,1558363126532636763),(514,1062978719843835950),(516,1053939631060500527),(517,563013732679770189),(518,1085494515199189038),(519,819742003801809030),(521,986392234793762862),(522,1040432681274720302),(523,716156463458951214),(524,70729097265501268687601711),(525,72544219921303899997298734),(527,132503232192558),(529,792726452881645614),(530,1040455770146414638),(531,8670811988390463815726),(535,1040455770548789294),(537,87414261645336),(539,183623811153990),(541,6863013038273462165550),(542,9298240006267967332398),(546,842273746303639598),(547,1085494518957006894),(548,1058448726903808046),(549,517972787127312415),(553,8671010148971480932398),(554,614090803299848711256228085792),(555,9334894775041994407982),(557,1085496714423746606),(558,62129386946608),(559,824250549150687278),(560,842267148361449518),(561,71032915140374922225860654),(562,1040424983082360878),(563,1040434328931033134),(564,131956429430928),(565,1053944578527313966),(567,72846451511323793389076526),(568,1085494515131858990),(570,190221619183627),(572,71032878246906565814698030),(574,1117024664017354784),(575,13208949747138566045766),(576,8264938577274283081761),(577,886441239125577300679326220334),(578,1085458779393286190),(579,720663361621123118),(581,5030631862445638813233886274527278),(582,120410953375858),(584,7932937721840172687406),(587,704545),(588,981901281160478835),(589,5903674260050246975534),(591,100948663637102303664816142),(592,623996741243946148984655372313),(596,517290349550174368700421426915617247027247),(598,2147737617),(600,16644522142),(601,1747449987975569480),(603,6174761042),(604,15167807602),(614,43985163116575),(615,1540279456911474710),(619,1053962170175938590),(636,1098993770350174322),(652,75263491412736369298186390),(653,136905640812658),(654,75263048690874751508447377),(659,1558296054712647754),(660,563003285842837578),(663,190221619183690),(677,1837521980522823709),(679,123155772473377),(681,134155586650226),(688,7859263322892843270280),(692,846779546564911218),(694,1585320401323098192),(695,17594266599438),(697,53332488683552),(703,871585959133831136440144814112),(704,13356478657134496407594),(705,3579082725447983947798),(706,1558308699163549783),(709,129208120270962),(711,100953571061030451168731250),(713,14315155339691296514137),(718,74962256289213459215089696),(723,432),(725,12766128769494864896091),(726,37783101309035419481268255),(735,15436898419),(736,15705333875),(740,31736221446968253834412038),(745,1017933926738837618),(747,623994323983093671377293148192),(749,842271545871089778),(757,131947905646680),(759,134705409581170),(760,134705409843314),(761,36271648864101102147436584),(764,8892371075658583056529),(766,420),(767,1121499123901980838),(768,76171477238698530349047922),(776,104584702257691367991140371),(779,1035891143395065898),(793,139104664330354),(797,563012083009683516),(816,916151799441142539984130727986),(818,34156139364758386114945066),(828,563012083009675306),(830,129757606928499),(831,1017928977057505394),(833,9298212941230567546955),(834,842273746773524594),(836,8043753311868605218931),(837,981902925864427635),(850,12618009843415447429145),(851,1139547610090455154),(855,124259646742642),(856,124259109585010),(857,9150404784419448447030),(863,8523233532200489115763),(867,59380809293866),(871,131957033476273),(877,1035946121862733938),(882,972895729294139506),(886,424),(891,15090940898555117887506),(899,213856219643910),(902,4612231007314721300560),(904,222652312666118),(905,224851335921670),(906,224853617901608),(907,8670983144970533838963),(908,128658296430691),(909,3481969),(910,3514655),(911,3547451),(914,9187320821352739422322),(916,1058470171474722986),(918,3383583),(920,128646887465007),(928,3318049),(930,218256548134952),(931,220455571390504),(932,129206173704365),(933,3187043),(935,11437526291494759424041),(938,3186987),(941,3350827),(945,463901001343385614),(946,32342123342433154566053902),(947,413),(948,1918682085339255078928),(950,1135043461982617785),(951,3154378783),(954,2066283055127843823638),(955,3547447),(956,101167351980179),(958,58830449360938),(964,1085496717980950733),(965,136355885244595),(966,3285347),(970,1288077325875019807),(971,11585118287070851620893),(972,224306009833544),(973,1017933926738862194),(976,6863013045421294633075),(978,563012083009724464),(979,3481935),(980,3514703),(981,1121520564580032626),(985,134152969150578),(986,3449175),(988,3514711),(991,3383643),(993,1558298803491651613),(995,3514715),(997,2147737622),(999,396364600662482975),(1003,119857237205085),(1007,1824024375511933004),(1008,59847953079089831810809991),(1013,104580717454763507585835038),(1014,3481959),(1016,940939013525403965817992208413),(1017,36271648796553706417479720),(1019,3416427),(1020,8855418993431571333149),(1021,3481963),(1025,481941791085092944),(1027,309521584070549423609117614102),(1030,124254076059762),(1031,131951059410991),(1032,102813330579489),(1034,8338910223695779127410),(1035,6494024117452704669832),(1041,1558304301452582941),(1043,9298276030114096889970),(1047,3449191),(1048,7626800098753644282063944331755574),(1055,1974368),(1056,76170222544830296958304288),(1060,3383355),(1061,6936868843000473018281953585455155),(1062,517970588104065111),(1063,69521278376613707965841523),(1064,986407080079450226),(1067,819734300642762767),(1075,1134993977180651535),(1077,6863017558367844589683),(1078,963870386419859479),(1079,93469629595694),(1081,9334894775044209459368),(1084,563012083009781840),(1085,1099002568590942322),(1090,517972787932479526),(1099,65894464024291018871464051),(1100,56630755123222),(1109,70730646661362233630933022),(1125,3579082722150455705617),(1126,436897547735752736),(1136,623996741465770981068261556284),(1142,123155504037921),(1143,138548934877277),(1153,70730646958599258543751206),(1155,1288059732078338073),(1165,1035948325248360595),(1167,1099002566443196530),(1168,48060446690969484299477039),(1170,14832836817),(1171,563016481593196636),(1172,9150621011627119288416),(1174,846779546565165170),(1177,842274297670320242),(1179,4612194984013112664081),(1180,100616522227758),(1181,3473467),(1184,68726658129949),(1185,4612194984015730008106),(1188,58830046847058),(1189,481918149437308975),(1191,563012083009585200),(1192,1751930493697449994),(1193,623996741834566266351730892914),(1198,62129386676241),(1199,828762947018973298),(1200,3547423),(1201,1121511768487010418),(1202,26391433527334),(1204,463901001410535438),(1206,87971601735822),(1209,986407080079573106),(1210,12618117929805699014681),(1211,53332220182560),(1213,563003285842821152),(1215,1121520564311597170),(1217,100616455315603),(1219,76472896852210410891444338),(1225,8338910223695174844530),(1232,1080963972637270070),(1235,3514721),(1236,416),(1237,120407060529286),(1241,3416379),(1243,544997684231733304),(1244,12550643846),(1246,93696215596118192817561625),(1247,10671595654),(1249,3481903),(1250,14698143878),(1251,1121530463204606041),(1252,8265123180324087021600),(1253,1121496922798055538),(1254,100061396852759),(1256,563013732679901276),(1257,3547439),(1261,9150593984536427307062),(1262,1974392),(1263,3416445),(1266,213310893555784),(1267,55617339931267281823285362),(1271,87421443252359),(1274,986407080079843475),(1275,12550660230),(1277,1017933924591100018),(1281,13577884581334025592879),(1282,343),(1284,3416411),(1286,138546586230899),(1292,6936818045460960821362),(1296,131953543487632),(1300,8634112177563386011744),(1304,106390084357094681826557981),(1306,1121511768352768114),(1308,1135030266030686301),(1309,126458199097358),(1310,1135039063399211180),(1311,968361891486376071),(1312,100615582834826),(1313,109412398870107955571154991),(1315,871585959134110364018242494496),(1317,65893393987035604224016527),(1319,1918659564040838266886),(1322,9298275992726473170974),(1323,3416435),(1324,11142315338119445266446),(1325,98410049232934),(1326,57128534099272615930806408),(1327,9187518983037898793074),(1330,15772434571),(1333,66527433523256),(1335,76171477238713925323776114),(1336,842273747780182166),(1339,1080983763846643793),(1342,9297861653862831292448),(1343,7416487435123968778406),(1345,8523382168580378509426),(1346,62128917250080),(1348,842273745229897842),(1349,1035946125889290374),(1351,10671407194),(1352,1135043461982617789),(1353,123155906756641),(1354,127008760848519),(1356,138550948626493),(1358,118211594215559),(1360,842273747646120104),(1361,896319142465953906),(1362,1843324),(1363,428),(1365,7748434218219788238904),(1366,9334894774494520754291),(1367,74962256293718160435232903),(1373,886440030384621453999480692766),(1374,136351858401432),(1378,1017931725836279922),(1379,563003285842886688),(1381,124807925784691),(1382,100617461899411),(1384,508947441970831377),(1385,131956428898385),(1386,157232310509585),(1387,12618036865013211652127),(1388,53332488618016),(1391,65893947393870761792094364),(1394,50032745693198),(1395,86864572973078),(1397,190222693007451),(1398,1135026959375073312),(1399,134702725243050),(1400,1013397337601589383),(1401,1288047087694561297),(1406,67706339863979995392180257),(1408,10604437536),(1409,129208119615602),(1410,13577312604388663763017),(1411,1585329197751697440),(1414,1585333595798052896),(1415,508963388580306958),(1417,8671010166016662798450),(1419,1135030263950172253),(1421,1585320401255899168),(1422,100616656593031),(1423,11437373171306787553299),(1427,64987511270063823201181838),(1428,2535585957496460517387498265133062),(1429,1585329197751664672),(1430,118761685926023),(1431,103916131229846),(1435,968391028141899890),(1437,12618009843414642122777),(1438,1103484175300837491),(1439,13208413754460270772294),(1440,100617193595030),(1443,409868250168680467),(1444,1121523315976364201),(1445,986406525491798130),(1448,517963990832963606),(1451,96768433111086),(1459,1117015867454496920),(1460,563012082338103325),(1462,157233317142550),(1464,9298240005717674393659),(1465,3210111812980367835146),(1466,13577920662914648899632),(1467,100615985488010),(1469,120407194804369),(1471,9298140883638408863804),(1472,534854175943384603354314457224),(1473,1121523313090437255),(1478,119859250954375),(1482,136351656902713),(1483,1040449725516931207),(1487,12766281934770598281308),(1488,1032518163946133988450207678524),(1491,74961665934843113161072789),(1493,1062228725183779698774609944608),(1494,8634112154473641828406),(1496,1117015858729320480),(1499,27506272508045244336586758),(1501,118761685377159),(1502,12987016787981905887309),(1507,53332488224785),(1508,113643491678320666228826199),(1509,118211594018951),(1512,13356005721448725102683),(1518,1666456668710273139),(1520,8855491084563197567006),(1522,4612203994514123972650),(1525,8523359635189078581294),(1527,12765709912188457246749),(1528,12987052816778924843040),(1529,58827831918639),(1532,47834259308566),(1535,1630361895557636173),(1536,11437526309087280939033),(1542,1360173952038944806),(1546,716141066268942395),(1548,101167351906451),(1552,76171182131347189529133243),(1555,1013428127752511641),(1557,6752228994339048661130),(1558,139100906021032),(1560,1040450275608092807),(1562,69822329095781459772366963),(1563,111829881547431942942285874),(1566,132501755527201),(1570,12987070831177098764368),(1573,10551929453568162258958),(1581,13577366650333239771233),(1582,303),(1586,14020088509751536082989),(1589,8338914727844826472562),(1590,36272091640008665385730100),(1596,3154370582),(1598,11437373169657520111647),(1602,968386083359547545),(1604,1504261105521393678),(1605,12618253053189897805911),(1606,15436791879),(1607,824246703410585742),(1609,1657386792259428400),(1614,1040432681274490926),(1616,1013428126947156118),(1617,648596970684858415),(1619,1058441029919817774),(1621,1504258905356886023),(1622,37783396483989687744757812),(1623,103916399558813),(1631,544988887064903712),(1632,2454411749915340110692377300295703),(1633,8670987648018525962386),(1637,1630361895557619754),(1644,1135035763588563019),(1646,103366643761299),(1649,1396198901371297830),(1650,972895730300936330),(1652,194075815280699),(1655,8043748798918967836787),(1665,1666447868322136114),(1669,824246153520488583),(1671,1035946125889290383),(1677,11585118260682304167978),(1678,824256599485046922),(1679,8633913987295756763182),(1683,1058470170803470504),(1685,103371643899066700337438802),(1687,123155906691105),(1692,12322888965331752443921),(1694,10603585551),(1695,17531121683048928624328710),(1700,86871083442310),(1703,7261716727097430492021553269448794),(1707,9298276030114432434290),(1710,139098825392161),(1711,1040455773099180166),(1713,435807185773817442327222927495),(1717,1008893736698773562),(1718,1013397337601654926),(1726,36574175471421786637598734),(1731,1504261105521393734),(1733,134154512908402),(1739,124258908258418),(1740,2072672),(1744,9799065734),(1745,12618117938603604238358),(1754,463903200903553035),(1756,13356577678601401155626),(1758,13577348635934797389872),(1764,1117024664621359272),(1766,13355929156955920621615),(1776,119861063278730),(1781,91277847448039477437923375),(1782,75264635128894884081279129),(1783,13208337187767973240879),(1793,1873559573903409184),(1803,1053967119656853683),(1804,114852565094406981922807837),(1808,11142315338119512449041),(1815,123155906789409),(1816,13208413754460270772262),(1823,1008926170479853643),(1837,1135036313881682090),(1842,108203325485551235583762519),(1844,109412398870107956040917039),(1850,1824026575072108616),(1853,1837537373954220104),(1859,1842038771873669164),(1877,1040432681274564746),(1898,96768164479022),(1902,121510666264714),(1912,16106922065),(1913,9664061455),(1914,9298140877039728304144),(1920,8043744286519219970071),(1923,119857371906183),(1935,1116994424628740273),(1937,8634098644228005576842),(1940,9298212975316300472413),(1949,842273747645841542),(1960,8486470663287348846742),(1968,111225640025575111036100625),(1974,824246703410520199),(1986,945838393240854617)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2567410 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a8c18484a3099d 0xa84743882517e6 0x2f246f584f3065e 0x236c46c88e3050e) (w 0x274c3b388290db2 0x455387b90b4e 0x2374463811f092e 0x31646f8009018a)) (q (w 0x231c18282b708a9 0x12c423e80090002 0x2d415b818e823f 0x12c44638001060a) (w 0x2408f8aa7134e 0x2d623e88e311b2 0x235c2a084f30bd5 0x52c46c888711c6))) (q (q (w 0x11ac10389c50016 0x31444e806f12da 0x2405a84970352 0xa9471040c58022) (w 0x373432a86c0823f 0xc1c2d8869112ca 0x20a45558d971b16 0x8ec4d487f70ece)) (q (w 0x1dc10d4131857a 0x3dc1868a5912ca 0x2fcc098846d099e 0x274c24b88d909e6) (w 0x8ec55387b90b4e 0x231c06288e311ba 0x237c00480b50002 0x28c0d340778df2)))) (q (q (q (w 0x28e0d4800900de 0x10205ac0770e09 0x64c01c404180a6 0xb1a01cc00900ee) (w 0xfe443881411de2 0xb044438039113a 0x16f43b387d11072 0x237c4638001060a)) (q (w 0x1dc472800911ba 0xf443cc403991b2 0x316c0b6820b0a92 0x237446f8a85160e) (w 0x20143e888d911ca 0x31600480770ece 0xfc438803b11a9 0x221c062889d07f2))) (q (q (w 0x1d9c3e888390582 0x2446e88df118e 0xe446c807711ca 0xdac1b787688073) (w 0x21e44a7863b0bd2 0x1f3a01dc5990b2a 0x231c0da803b191a 0x236447288dd11be)) (q (w 0x1dc01c8019092e 0x49a01dc8db0012 0xfe4438821f09ea 0x221c24b803b113a) (w 0xe43b388390582 0x2446e88c7060a 0x237c03b88e511b2 0xdac1b785f28077))))) (q (q (q (q (w 0x125c2ca84f10c76 0x15b42a687f2818b 0x311410c80c50f9e 0x231c77887a518b6) (w 0x237446f80b50d6e 0x1f4424b88d911ca 0x1dc01c8767100a 0x31601d85c30012)) (q (w 0x69c68f80c30329 0x31444e806f0296 0x20e416088870076 0x231c01c81a90ece) (w 0x239400488dd11be 0x25201cc8d900ee 0x7743a38e751042 0x2c1468d82a30542))) (q (q (w 0x250c402871f0cca 0x446d87670b4e 0x18a446c80b50d6e 0x8ec46f807711ca) (w 0x2446e88c70072 0x25429f82728077 0x346c3c688871042 0x1c7c44e85b70582)) (q (w 0x169c2d689431072 0xec2e1823b0ece 0x2d435b88c70002 0x239400488dd11be) (w 0xee01c88d900ee 0x293c0ee83b50125 0x2c7c02382a30542 0x125c0f887630cca)))) (q (q (q (w 0x2a9c3dc85a70eee 0x2ef42518c6c808f 0x2cec1e38e7513a2 0x1d040df84f50d4a) (w 0x26402385b70fc6 0x2041608d1b0c1e 0x20e438f87b90fee 0x16b44a187d1100a)) (q (w 0x1d9c2d38aa71352 0xe411d803b092e 0x237447288d90c52 0x1dc463800111be) (w 0xe605a86b70012 0x27145b8403b8dfa 0x240e583f9066a 0x71a023c039118e))) (q (q (w 0x235c1ad88870296 0x26dc27d88d500a6 0x236c0238871172a 0xe446380010b7a) (w 0x238c47288dd11be 0x1d9c41c8011113a 0x2a9c3e385a70e3e 0x2a3a023c009060a)) (q (w 0xfe419a888706b6 0x1de44e88dd0396 0x13ec040c1a112e9 0x1dc4388b951802) (w 0x11c01f88d500ef 0x1ddc38f87b90f8e 0x1d9c2d38aa71072 0xc1400888e3113a)))))) (q (q (q (q (q (w 0x23940048039118e 0x24e01c87010076 0x12c404ac7010071 0x22742d688e48133) (w 0x26a05ac8df11ba 0x203c42c83bf1b7a 0x5ba04dc6290476 0x12a2062c4b913de)) (q (w 0x235c0628b95050e 0x16c404dc09b1486 0x447188e51cd2 0x20e440286ed0132) (w 0x26a43fb85a713a6 0xec3b388dd11be 0x24c46383050012 0x1c042584093812a))) (q (q (w 0x1ddc38f8076812b 0x169c3dc87c71072 0x11c4718aa70ece 0xe4463830511ca) (w 0x2401d8093092e 0xe438080990326 0xc1404d88e2808f 0x1d9c41c88050dda)) (q (w 0x39a42d885a713a6 0x1c044d487f711be 0x237401d88e5016a 0x11c01c88c70002) (w 0xd5c2a740018012 0xee37d80008073 0x11e4718a0d0639 0x2401d88c7058a)))) (q (q (q (w 0x2049c0010dfe 0x45c46a40998dfe 0x2364472889d0082 0xec04985bd060a) (w 0x10600087030012 0x235c280835b0865 0x4ea04dc8e515da 0x16f4182809b00a6)) (q (w 0x1c7c3b388390126 0x231c55387c70b4e 0x239400488dd0082 0x446c89dd0076) (w 0x1722020c0010e06 0x2c7c6da8def00fa 0xc14029813f11aa 0x1ddc3b388390b7a))) (q (q (w 0x26a43fb85fd105e 0x346c0f889d31bd6 0x1d8c47285a70e3e 0x236c46388dd0476) (w 0x24c02080090076 0x14c03688d680a7 0x2402088c711ba 0x252c1848da28083)) (q (w 0x26f468d8331013a 0x238c11d81f102e2 0x1c7c3bb801101e2 0x125c55387b90b4e) (w 0x231c020800911ba 0x236401d88e511b6 0x10600087030132 0x2fc4029c14f11dd))))) (q (q (q (q (w 0x20e43e888d90136 0x1f1c2d3871f0ece 0x235403b88e3154e 0x239444e88e3007e) (w 0x20e40088041118e 0x1ee42d3871f0eee 0x1d9c46e8aa70f8e 0xfe18280090076)) (q (w 0x1a4c3a78c650551 0x1d9c41c87d1058a 0x1c7c11d8d1b0eee 0xec47288c70b4e) (w 0x2a0c0f48ce280db 0x4fc46a87151d0e 0x1ddc41c8523056a 0x8ec68d89a90fee))) (q (q (w 0x1f4403085a70e3e 0x14fc575407d8ece 0x104036807d11ae 0x23944638aa70f8e) (w 0x2274471883f0076 0x2400088dd0022 0xfe401c403f807e 0x418280a3172a)) (q (w 0x238c03b8011113a 0x10418288c711ca 0x1ddc3b388390022 0x1f1c3dc85a70e3e) (w 0x125c004803b154e 0x2403a8039807e 0x8644b2406d918e 0x1d619881e914d6)))) (q (q (q (w 0x1cf43a582310e89 0x1c7c3cb40778e72 0x204600407d8b4e 0x1ee42d387770666) (w 0x1c341394081954e 0x221c04081bf013e 0x1b403a807700fa 0x1042e188d909e6)) (q (w 0x125c4d487f713a6 0x238c008889d007e 0xe446e823b1a36 0x231c00485a70e3e) (w 0x4381803b11ca 0x231a000c0010dfe 0x2e32004c8d90236 0x76442c80399a16))) (q (q (w 0x236c47188d91ec2 0x445a403b91be 0x27d4248800a807f 0x1ee40d584e911aa) (w 0x148c3e889770f52 0x241e98849154e 0x236477885bf11b6 0x231c14988df113a)) (q (w 0x10601f802f0c0a 0x2a143d387d104b5 0x148c302893b0ece 0x236c46c88df118e) (w 0xc3c020803f0526 0xd52017c02f11b2 0x133409c80dd09d2 0x34f444e8ae7150a))))))) (q (q (q (q (q (q (w 0x237c46c8ef10083 0x39ea017c02f00db 0x25ec58281bb02d2 0xa9c00a88e50c52) (w 0x1ee43fb8bff094a 0x26a456c871d0f52 0x2a9c4bb87d1100a 0x8a446d87191092)) (q (w 0x1adc77888dd11be 0x3bc4020889d0022 0x231c01f88df11b2 0x2943e54015805e) (w 0xf4402a8e7b11aa 0x21e43d489a713f6 0x2a9c5428ad90012 0x236477888dd11be))) (q (q (w 0xfc01788e50b7a 0x4411486f9002a 0x26036889d007e 0x3bc45d8848b11a9) (w 0x4600088b50452 0x5637c80530281 0x3bc456c80110012 0xbe15c88c48023)) (q (w 0x213a020c101082d 0x4543d08205138a 0x4446c40538922 0x69c0e488708023) (w 0x2a140338ef30a02 0x454008802111c6 0x23ba036c03f0012 0x2c1c77983950df2)))) (q (q (q (w 0xfc00481150042 0x440368aa7134e 0x24dc1ca88588023 0x5456c40218bae) (w 0x247788265002b 0x236446f801111aa 0xcb41b4859c8023 0x8a447181d9006e)) (q (w 0xde0048001116a 0x5677880150011 0xb640a04037806e 0x238c43886f90202) (w 0x235446684f309ea 0x231c45a8ef1006e 0xdb201bc0090002 0x1b655e834f04b2))) (q (q (w 0x1d9c07188050075 0xfc08a88db11c6 0xee01b80090022 0x30541958ce91655) (w 0x23945458a9d09d2 0x148c37c848d12e6 0x50203ac8c7022a 0xfc00480750df2)) (q (w 0x238a01dc03b0022 0x23544638ef10316 0xb2a00ac0150076 0x21c446b80910386) (w 0x140437289731862 0x45418f88dd09d2 0x12345cb89c48077 0x203c779876480eb))))) (q (q (q (q (w 0x235c03bc2cb072a 0x45418f88dd00ea 0x446388b51de2 0x4400a80370012) (w 0x239203ecef101fa 0x9c46e86f90042 0x5401b80110012 0x3bc400088b5118e)) (q (w 0x1dc463402180fa 0x221a03bc001116a 0x21643df83950f86 0xfac58388cb0fa2) (w 0x25fc4728d270a7e 0x23742c586f91692 0x5401b801100ee 0x2400088b51de2))) (q (q (w 0x8446b400980fa 0x2646c88df0012 0x173a008c91b00a5 0x20143f6865d0506) (w 0x1bb42f28451161e 0x238c42c8c8d1092 0x5646a88c711b6 0x8601f84b10022)) (q (w 0xe34088810b02dd 0xfc0048021006f 0x17447140218962 0x12c401f811511b6) (w 0x14e01086ed0fda 0x5446b8c8b0719 0x235455387b911b6 0x12c4004802100a6)))) (q (q (q (w 0x86004870111be 0x22029c0950011 0xbc4036405d8e02 0x3d44687814702c2) (w 0x22d42468115184e 0x5ec4e2406d8002 0x10dc3038b3e80ef 0x1c6c3d387ed0cae)) (q (w 0x114403b88dd0dda 0x32342f2803710b2 0xfc03688db11c6 0x237c01080530012) (w 0x26fa010c0090e02 0x284463403782f6 0x2437e80371532 0x2c08882f2806f))) (q (q (w 0x1b60a4814b0686 0x1b403bc6fd0735 0x1f6088848680db 0x8401f803700d9) (w 0x30aa010c00900a6 0xde0e6815d02c2 0x179401b895d10b1 0x24646f88db11c6)) (q (w 0xfc02980210012 0x2a92049c0090e02 0x2a9204ac8c70fe2 0xe544438095072e) (w 0x1f1c4d989df10b2 0x179455389a912ba 0x237c46d88e311ae 0xa43d04095918e)))))) (q (q (q (q (q (w 0x4542008cef109e 0x8404a80088133 0x1740498053007e 0x14e01f82290043) (w 0x221c46b8e191549 0x238c4638395006e 0x216477981f680bb 0x2402e880f0127)) (q (w 0x1ea401084b1007e 0x1bb44e1871b154e 0x26e02989a913be 0xdc46b805900c5) (w 0x31c46e4063872a 0x114408f82890cb6 0x18c40788591de6 0x1bb438d89c30136))) (q (q (w 0x14c258803f0012 0x1c0446f88c70042 0x76446c40098012 0x22d425881a91eda) (w 0x35f2010c0010012 0x52c033806f1242 0x236c5698149191e 0x6a42a788ed11c6)) (q (w 0x400488b5092e 0xf2010c4b10042 0x1bf43288a3d073e 0x15c128804b0c42) (w 0xe347b68ca716ee 0x264a01ec0890082 0xdc036404b857a 0x6a42588021007a)))) (q (q (q (w 0xf60008009116a 0x445a80910129 0x862588021007a 0x2401080190029) (w 0x1044df8244802b 0x482010c1a91eda 0x57446c88d70fae 0x323c027800b0292)) (q (w 0x125c00088b50352 0x317452c403d8012 0x79c01e8b1311ba 0x13c005898302ba) (w 0x841228c8f00ce 0x6a47b689bf118e 0x2445a84b1002a 0x277c02e40218002))) (q (q (w 0x8401b80591352 0x445a84b1002a 0x3db44df8076807b 0x12c401080370352) (w 0xf40008009116a 0x270c3d380928043 0x8a440786ed0e36 0x8400088b5002a)) (q (w 0x20c241401591be 0x125c46d83af0043 0x91c394403d8df2 0x2b340f285190a3a) (w 0xf400580fb01a2 0x1fb41a08e2f0352 0x10ec09585bf0dda 0x2a4c00088b5002a))))) (q (q (q (q (w 0x271c44c403d8012 0x21ac2f180dd167a 0x79c2e583290646 0xf446e88850b66) (w 0x1fb41d78a930682 0x5424b88db0dda 0xf60008009116a 0x10608289390651)) (q (w 0x1be44e580210015 0x8654983410082 0x104005897f0179 0x842de8a930682) (w 0x125c1d786ed0fda 0x2400088b511b6 0x2a4c1a0803d12be 0x540008009116a))) (q (q (w 0xf6c1ec8afc8043 0xf40338084807b 0xebc0d481e707b6 0x133201ec49711b6) (w 0x8444e88d91de2 0x2424b88db075e 0x34ba010c0150e02 0x14e00480150e02)) (q (w 0x2c0f2841b1c2d 0x357c24082af01f6 0x9f464e84150082 0x14c0108019040a) (w 0x2445a8a930682 0xe62020c0150002 0x6340c88925009e 0xb840f18b2f01aa)))) (q (q (q (w 0x22d41a081a9064a 0x16c00a80010012 0x3745b6889c80af 0x1c74717800b00ae) (w 0x22d45498b83154e 0x5402980210002 0x306202bc0090082 0x2a4c1a0805701f6)) (q (w 0x540008009116a 0x162c4e58cc280af 0x845498057004e 0x400488b500a6) (w 0x1c7c1ae4027802a 0x8ec2d88dcd0ffa 0x357c15e88c711ba 0x1041a080190646))) (q (q (w 0x9c46e86291706 0x237c01086f911ca 0x445a8a9300a6 0x26aa02dc009002a) (w 0x290c2d888d713f6 0x30343b087f71cd2 0x237411d805b03ce 0x1044638b83004e)) (q (w 0x38bc02b86f911ca 0x2a4c02988df0042 0x2400a8001116a 0x3682010c0150e02) (w 0x9e1a08c8f0ef2 0x3db401383950489 0x3aac18940278352 0x404647838113ce)))))))) (q (q (q (q (q (q (q (w 0x23b40a4814b0682 0x22d40d480270a9e 0x5401087010002 0x117c24240098012) (w 0x8637d8008802b 0x1ca013c7030011 0x8a445a4015802a 0x1bfc25840418002)) (q (w 0x24e44e240538012 0x2404480c91daa 0x834470405780a6 0x844df8a9900ae) (w 0x32476a803f1272 0x15e00480530112 0x1f4402dc57f11b1 0x53c46a805d8ece))) (q (q (w 0x832008c03f0022 0x17447088d50922 0xfc00883f91532 0x1f4452388d880c7) (w 0x18c008876700db 0x4602980570042 0x218402bc44f197d 0x23bc2b940639226)) (q (w 0x342c18085351f0a 0x1bec03980050222 0x1be47185bf0012 0x13a464283bb09c1) (w 0x53c02e8a7d11aa 0x236403787890202 0xfc2df80090df6 0xb3202ec0530022)))) (q (q (q (w 0x2364037805d029e 0x2437d8aa7134e 0x1760298011007e 0x2374030823d01bd) (w 0x231c4728719008e 0x8400686ed0ff6 0x269c46c88e300e6 0x17601f805d154e)) (q (w 0x1cc5f88d0b1471 0x2437d88d511c6 0xfc55389a70132 0x70c1898c8e80c3) (w 0x1b42bf81010292 0x26446a80090df6 0x2a9c4d38767007e 0x4402e88d900c2))) (q (q (w 0x23bc0b9401180a6 0x1afc4df805d91b2 0x4401f80530df6 0x1bec02e40118012) (w 0x9c008405d8012 0x22d403e89be8023 0x1860d480530002 0x18402982990011)) (q (w 0x44004870300c3 0x1be0a7805280db 0x236c61a814b1945 0x23b469c8101191e) (w 0x52424b81a911b2 0x445a839510b2 0x2455387a90e06 0x174008806d00a6))))) (q (q (q (q (w 0x4600486ff004e 0x2d0403281b90159 0xd3c0ed8b67157a 0xbc400e81a7164e) (w 0x3d4454584e71a1e 0x4544b9848d02c2 0x44029803f0012 0x28c4472402780de)) (q (w 0x17644388e311b2 0x1d9c3e8802711aa 0x1f5a010c06f0042 0x2f1c0d389770086) (w 0xe442c858f089e 0x8447188d900e6 0x4401f86ed0f4e 0xfc08a802180a6))) (q (q (w 0x334010402780a6 0x1ee447188d911b6 0x8601388d5154e 0x9e0298039137d) (w 0x8600487030041 0x23bc04b40418082 0x1bc021c8e311b2 0x4437d807511aa)) (q (w 0x14c01f80090042 0x2394148885880cb 0x1bec01388d911ae 0x1b601f80650012) (w 0x2bb4021803b11a9 0x1bec46388e311b2 0xfc00480210022 0x104036806500a6)))) (q (q (q (w 0x912010c0090e06 0x14c037854f16f6 0xee00487030042 0x52c3d4858f0015) (w 0x5244768c8f154e 0x14c01d81a9004e 0x8400088b50022 0x2c4c54c8730804f)) (q (w 0x13c00583c50df6 0x9144638039191e 0x2403080270a9e 0x44029803b0352) (w 0x1c0c0008021116a 0x600486ff0012 0x36f4471400986a2 0x93c1d0829f11be))) (q (q (w 0x42df84050c4e 0x463b3880511b6 0x21bc0f381c111b5 0x238c46c80bf1c5e) (w 0x181436c815911be 0x236a010c001049e 0x2fc43781e71c62 0x10f42d888df11c6)) (q (w 0x93c37687ed0042 0x10f2008c0010022 0x400885bf0df2 0x235407a85828043) (w 0x5641c78e2f11de 0x227446c8479089a 0x405f88b511be 0x8601080110df2)))))) (q (q (q (q (q (w 0x104c13a833b0015 0x10f42df892d02ca 0x4401086f902ce 0xe4a008c001049e) (w 0x1c6430b847f086a 0x258447188b5113a 0x8637687ed0b4e 0x38bc013c1590001)) (q (w 0x99c3ad823e8073 0x2c1c5ba86570a96 0x221c15382010bca 0x236446d8ef10042) (w 0x1f4447188df113a 0x169c4b08767100a 0x38bc03c80091c5e 0x400886d902b2))) (q (q (w 0x2da444740218e0a 0x254440f403b97ca 0x14dc23687cb05d2 0x14e4252877d07d6) (w 0x2a1458382a70b66 0x1d9c3e888c5121e 0x17f41a685a712c2 0x2f94457403b8076)) (q (w 0x1061698000807f 0x2021c3790001 0x92c000405386ee 0x196129800080c3) (w 0x2036c24f0001 0x59c000406f8bb6 0x1de0b2800080eb 0x2041c1630001)))) (q (q (q (w 0xd8c000408582be 0x2460aa80008113 0x2049c14d0001 0x544000409582b6) (w 0x2661b28000812f 0x8fa04dc37f0001 0xb5c000409d8012 0x2860558000813f)) (q (w 0x2051c24d0001 0xb5400040a585b6 0x2b61be80008157 0x205ac37b0001) (w 0x27dc00040bd86c2 0x31e33f8000818b 0x2066c6850001 0xbdc00040d195de))) (q (q (w 0x38e66e800081bf 0x2078cc210001 0x2469f40f78f56 0x3f60048d6a81f7) (w 0x2080c3370001 0x1ecc0004105868e 0x46e1af80008217 0x208fc3870001)) (q (w 0x247c00041279542 0x4c656f80008257 0x209cc92d0001 0x254c000413b9266) (w 0x51e27c8000827f 0x20a4c9630001 0xe44000414b871e 0x53e1ce8000829b))))) (q (q (q (q (w 0x20a8c3a10001 0x9fc0004155876e 0x5664dc800082af 0x20adccaf0001) (w 0x2044000415d8c02 0x5862b4800082bf 0x20b1ca190001 0x1c94000416585be)) (q (w 0x5a6202800082cf 0x2058c0b10001 0x297c000416f985a 0x5ce209800082e3) (w 0x20bac5ff0001 0x29c40004177962e 0x62e544800082fb 0x20c6caa30001))) (q (q (w 0x1064000418f955a 0x64e52580008323 0x20cacac50001 0x10f400041a1884e) (w 0x6be19080008357 0x20dac4450001 0x2bc00041b9902a 0x6ee2248000815f)) (q (w 0x20dfc4530001 0x118400041c188ae 0x6ce0d980008387 0x20e2c4630001) (w 0x119c00041c783f6 0x7765f580008393 0x2096c12d0001 0xcec00041e19e76)))) (q (q (q (w 0x136026800083c7 0x20f4c4790001 0x24131400190e6 0xee013803a8013) (w 0x18b412e8ef10cb5 0x19ea0f5c767100a 0x3ac05c80bb175a 0x2ee0f580fa8173)) (q (w 0x2da444840eb808a 0x3ac01d41eb922a 0x1be435b88d903d6 0x25840ce800f004e) (w 0xd343e580b90b4e 0xa14451403b8bfa 0x1be401388df0076 0x8601c80110042))) (q (q (w 0x22d201dc0890ba5 0x108a075c8d5022e 0x29bc0054117855e 0x23620f5c48d18d6) (w 0x31ac3b387d100aa 0x4407585bd11be 0x1abc1fe40558042 0x21ec24681eb0d6a)) (q (w 0x9c11641eb8f36 0x86010805503e7 0x24e40448b010655 0x2241fb405583b2) (w 0x240c73281e711d2 0x1fb447f88fd0146 0xd2c43b41f58dda 0xec1a9846d11d2))))))) (q (q (q (q (q (q (w 0x27c4fd80c70016 0x24a455387b903ea 0x16f402a88a3120a 0x28c01088df0022) (w 0x605680008023 0x24e401dc12310dd 0x4446c81d900ab 0x7e40ba40118042)) (q (w 0x1dc0e140ad867e 0x8400880a103c6 0x62456988408247 0x24e41ba83530002) (w 0x1dc056800b03c6 0x48c013809900ea 0x782000c0210022 0x4091807500aa))) (q (q (w 0x24e40c440018042 0x12b4005885d03c6 0x4451807500ee 0xe401080110246) (w 0x22b456b890c8003 0x235469589db09e6 0x86064819e8023 0x2eb446286b30ce9)) (q (w 0x2b637d800080ab 0x1df40ce843115b1 0x1c6446e889d11de 0x8cc05685a712c2) (w 0x48e46c806d004e 0x11b446c8a050021 0x16f409185d31b2e 0x694486401180da)))) (q (q (q (w 0x4604480108247 0x5420c4c02111b1 0x42df81690cc6 0x1e5444e41698022) (w 0x16a0cfc961116a 0x52c46a819f0fba 0x324158816f0016 0x1d4013807702e6)) (q (w 0x107c19c405b8132 0x16c052c041014a 0x16e008800102d2 0x2364010804303c9) (w 0x54415880270366 0x11a010c0010022 0x8404c82bd0df6 0x8602d80110002))) (q (q (w 0x2942de85d301d5 0x4008805b0042 0x1bfc00040118072 0xe1419540118022) (w 0xce404481c31272 0x622008c01100ee 0x9c7178011015a 0x225c67240018002)) (q (w 0x1a2c76a80118052 0x160446e4021800e 0x22f45f288c4808f 0x1bb43fd810880b7) (w 0x2b63eb8b06814b 0x235c44e8b1b00d5 0x8043b387d1116a 0x2684017406b91be))))) (q (q (q (q (w 0x8cc03683ce805f 0x416532810482d3 0x213c43780050021 0x67446a80dd00ce) (w 0x169c4b082250f96 0x238a008caa70f8e 0x2272035c00100d6 0x236c27983af0f9e)) (q (w 0x23da0b9c49711c6 0x5cc45a41899a9e 0x47c09e406b80d6 0x23620b9c06d0376) (w 0x27342b7406b80d6 0x1ae37c806a834b 0x6ce06081bb02b1 0x220fac0290235))) (q (q (w 0x1d5404e41f7968e 0x1524582825d13ca 0xa9c5f286290f4a 0x23cc47a816d160e) (w 0x1f442d3896111ee 0x139204ec767100a 0x5020b6cbbb03ea 0x236a035c00100d6)) (q (w 0x1ac45a800103da 0x7b62df810480d7 0x25842208cc10335 0x2bb42d3897b09fe) (w 0x239446b88e30df6 0x1ac44e88b50df6 0x1ac37f88d90002 0xe0c04381588337)))) (q (q (q (w 0x66c0face2f1a5e 0x7da0fcc06b00da 0x243c48a8cd90b66 0x258415386ed0ff6) (w 0x34c48241fb8b4e 0x1ea43e385990dfe 0x22741d78aa70f9e 0x237446d88d71006)) (q (w 0x7e40cd8497116a 0x7b2035c00100d6 0x378423740d38002 0xc940a382f90eda) (w 0xf3400580c10196 0x134783816f0e0a 0x34c04f81a10272 0x306035800100da))) (q (q (w 0xdd427482bd03a5 0x2a142d985e50092 0x1fb447c88f31a9e 0x237c2fe834d0dda) (w 0x2d1c05d404983b2 0x25841f982ed054e 0x237c37687fb0b4e 0xa7205dc1d9001a)) (q (w 0xfcc583844d09e6 0x1f4410080bb036e 0x1d9c46f8aa70f52 0xfcc15381f68177) (w 0x169c4b080bb0246 0x76400686ed0ff6 0x1e444e80498092 0x3ca458340798db2)))))) (q (q (q (q (q (w 0x1e414d80490177 0x12646f87670fa2 0x237446d8e6511c5 0x1fb446f8049092e) (w 0x18c47540498dda 0x216c02b88e680c7 0x12cc239894880af 0x2d1c38987070f32)) (q (w 0xfcc58d82a7161a 0x169c4b0806300ae 0x49a02bc7670fa2 0x141ba80210562) (w 0xf840994021815e 0x54006802100ae 0x238c00a8d2f00e6 0x30403580010092))) (q (q (w 0x1ec1d98ae4801b 0x125c5a382a70012 0x24145148e3f00be 0x228c47e88f111fe) (w 0x1bb44b087fb001a 0x3600080c10b4e 0x2c0b081c11521 0x4ac35883750066)) (q (w 0x16f4006809f0372 0x3603580010182 0x5637c86ff0355 0x8605081e30385) (w 0xc2c08786110ded 0x23ac2268b1b075e 0x169c4b0890911ea 0x1f1c3dc87a90fa2)))) (q (q (q (w 0x23ea024c767154e 0xecc0fd4057813a 0x16cc2268bd104da 0x2ec02b86ed0ff6) (w 0xa6c11187670fa2 0x2d1c009870680c7 0xa9c5838c890b26 0x113454283f304da)) (q (w 0x15c4b087d10f52 0x1d9c55380630092 0x237c37c829b0b4e 0x342df80150002) (w 0x16cc65580088027 0x1bfc009400987e6 0x112c44e4013801a 0x12624b88dd11ae))) (q (q (w 0x1ea43fd82a70011 0x2a9c5a386ed0e3a 0x23f447888ff1c7e 0x5402480131146) (w 0x2600680010b7e 0x2c1c3e983ad11ad 0x239444383671472 0x1b437c8139009a)) (q (w 0x4e37f88df013e 0xd9c51c8ba11c05 0x11b40108139009a 0x1a9c0dc80c70066) (w 0x27c00080130b7a 0x3400486ff11be 0x562000c8d900d6 0x45498e2f06a6))))) (q (q (q (q (w 0x60358009013e 0x2004c1c701f1 0x1504090400d8106 0x244c0a989148027) (w 0x28e41fc82c8802b 0x541f989490a52 0x194c46b847700aa 0x1ed446a80090306)) (q (w 0x17f41a687670fa2 0x212a004c1c703da 0x561d78c3708ee 0x22ec47e88f111fe) (w 0x17f43da834d0012 0x71c00681ed11aa 0x13cc42640098002 0x1bec13488db11ae))) (q (q (w 0xce042800a8043 0x128443883350189 0x71c0d488d5116a 0x7b400488d50042) (w 0x26000800d038e 0x2447e801511e1 0x22d42fe87b5069a 0x235400681ed11ba)) (q (w 0x1bca004c001038e 0x79432287491dba 0x5bc04c80410bde 0x1fb42e8890c802b) (w 0x12dc37684f3098a 0x236446b88e5158e 0x2c40f380151472 0x16c4005808d0236)))) (q (q (q (w 0x24c04a8339020a 0x71c46a806d0116 0x2600680090002 0x1d9c3e887d717e1) (w 0x244c4118894802b 0x1f1c049801511f2 0x340e388d5154e 0x2646c80010012)) (q (w 0x91419a815f01f9 0x2400ac1a90126 0x208c44440098002 0x6ba010c8eb11ce) (w 0x21bc76a81db0562 0x113446f80af090a 0x2a9c3e38021051e 0x23449c807d0236))) (q (q (w 0x21404a800b0222 0x3f2010c1c70126 0x40068021036a 0x1f4062400d8012) (w 0x4004800d0352 0x1be437f828a8013 0x400a80010012 0x2654885528003)) (q (w 0x229a006c6fd0001 0x2352010c8a5007e 0x2f84363403f834a 0x12645388af1142) (w 0x15645f805b1181 0x217a010c0211151 0x219c431886117ca 0x2e042b08b2c80af))))))))) (q (q (q (q (q (q (q (q (w 0x143c02b802d03aa 0x1f2c56a80dd01ca 0x2354553871d033a 0x1bf402a80210f2a) (w 0x1c0c02acaa70e3a 0x401380770386 0x11a02bc06d0466 0x1b402b86ed0ff6)) (q (w 0x3472d40578466 0x230202dc5bf02a2 0x230c45f88c504ae 0x5e448380ce80c7) (w 0x97c130806302fe 0x11438380fb0e46 0x594171800b00aa 0x1f2c05c800f006a))) (q (q (w 0x1dc03a8001033a 0x2a9c38e87670e4e 0x15c02d85fd069a 0x2274013800d110e) (w 0x4201ac0010e06 0x89446a84e10196 0x37455387c70e3a 0x39428781ed0f96)) (q (w 0x89445a87cb11aa 0x1f1c38e80570002 0x227401a81ed154e 0xd651083888023) (w 0x21b45ca87751169 0x1140ea8172808b 0xbfc0aa81e70036 0x11613a83891442)))) (q (q (q (w 0x15612082af03c9 0x2c202bcad110b1 0x18e02081e5017e 0x1ae0ce879510ad) (w 0x18c3a483eb00ad 0x11404c804100aa 0x22740a588df00da 0x1dc0a8800d0016)) (q (w 0x44000802700ea 0x6cc36d404580da 0x15603682710672 0x13c0d986db02d5) (w 0x46a02bc1e902b2 0x3943ba81e7030e 0x22d4287889d172a 0x402b81bb02da))) (q (q (w 0x11607580450022 0x6e00b801b0235 0x11600087030089 0x1f2a02bc6fd03d5) (w 0x15c031c8d5139a 0x400880450b7a 0xbec4134057913a 0x32840e8801d0dfa)) (q (w 0x1f2c06e80e50a1e 0x228426b852e803b 0x70c23688b5003a 0x1f1c0ca8d9702d6) (w 0x7604480a3154e 0x18c11986fd0091 0x15c00885bd003a 0x43818001008a))))) (q (q (q (q (w 0x260048098803b 0xa60ac802910dd 0xf0c0a18f1f052d 0x1040148f0701b6) (w 0x3946508b370012 0x37403386fd116a 0x1c7400087cb033a 0x65402b801d154e)) (q (w 0x227400880450b7a 0x1b402d401181d6 0x760f6801103e6 0x262014c2af0361) (w 0xaf41968b9514ba 0x46c0f3831718fa 0x169c1e5877700ce 0xa2022c0f500da))) (q (q (w 0x2d40a781e5027a 0xa60d48053030a 0x22d424b81a90089 0x56400d81bb113a) (w 0x76008801d045a 0x1164718c8d01d9 0x1fb438180578032 0x7400880010dda)) (q (w 0x70c08b81e480b7 0x22408140738142 0xf2c0338993057a 0x169c3bb889d01ea) (w 0x16c1168027012e 0x125c45a801d0b7a 0x438080110032 0x29200ec0830023)))) (q (q (q (w 0x740f687030dfa 0x296c04c405b8002 0x2c403682bb05ce 0x2e54381811b03ce) (w 0x2340dd838d1ada 0x22d404a800b0672 0x44000806d0116 0x1ee41888c080f3)) (q (w 0x21c44718c8d12e9 0x40e5849a80fb 0x22e0088095010a 0x235410f804b0621) (w 0x2e5403d85a70eee 0x71c04587671052 0x1e42de801d00b6 0x43818011012a))) (q (q (w 0x2008c0010e02 0x1a0c0d1401d8e02 0x2504472404b8242 0x16e46e88d7110e) (w 0x1e603b80750015 0x1ee008800102f6 0xeb455d812911e5 0x27c37689a90fda)) (q (w 0x4e41b388d511ca 0x53c58081368117 0x221c045805504ea 0x4e4380822d0dfa) (w 0x4142d885bf02b2 0x44000817b00f6 0x156000870300da 0x1f2a03dc9390015)))))) (q (q (q (q (q (w 0x2a9c38e819d001e 0x1f2c06e832a801f 0x1dc0e1893900ae 0x8cc00680210112) (w 0x15400886ed0fda 0x8cc37687fb008e 0x574406402180aa 0x16f4008800d0042)) (q (w 0x438180a300aa 0x1141ba800a8043 0x15400886ed0fda 0x34084807500ee) (w 0x11e02a86ed0ff6 0x1c740ce806710dd 0x2954455408b954e 0x28e49c808a813b))) (q (q (w 0x7ec025894111d5 0x244443884f0312 0x37405181e100ea 0x1f1c01087cb001e) (w 0x2ac37687ed154e 0x3402382bd013a 0x1fb402b801100aa 0x22007c0550dda)) (q (w 0x3c04f80098d62 0x1542de8011001a 0x7400087030042 0x1ec0448d1c8003) (w 0x440008085012a 0x314046886e801b 0x21404a807b001a 0x2372000c0010022)))) (q (q (q (w 0x4640e1400d9b72 0x239433c88d6801f 0xfc44e401191ba 0x23643e88a30803b) (w 0x312c39688e5110e 0x22e44a088828043 0x70a01fc8bf118a 0x92446c4047888e)) (q (w 0x2374472885911ae 0x11c401182f48097 0x22bc2a3812080ab 0x1dc00740579142) (w 0x3e03685c10002 0x1240b481cf0f95 0x13a445a87f91b32 0x25c065888709c2))) (q (q (w 0x41ef81c30186 0x3c03685c10466 0x235411287ea80f7 0x1c743e3800f00f6) (w 0x357203dc06d154e 0x640c0808d804e 0x640078180813b 0x11a007c06d00f6)) (q (w 0x3c03685c100ee 0x4c45d40478002 0x1f2c07a83e31106 0x1bec007401391aa) (w 0x1384034800280f7 0x30c04b80cb1472 0x438183df0386 0x11c007806d0b82))))) (q (q (q (q (w 0x9ec107406980f6 0x11c03488d5113a 0xf940e1404780da 0x38bc69780970192) (w 0x400780470e06 0xfb41c58dc8801f 0x11f4023c8511696 0x437e80770386)) (q (w 0x19c0154069801e 0x1f2c38e80dd033a 0xef4117889d154e 0x3662015c20707da) (w 0x221c27084e90ff2 0x70c0ac80c30196 0x3ac03480010056 0x1dc02381c28057))) (q (q (w 0x8cc46f80110002 0x3ac015800f00da 0xfb433380de8023 0x70c07584471696) (w 0x4007801100ee 0xc0c1968a6a8057 0x2e9c4718bcb0be2 0x199c1f380df09d2)) (q (w 0xfb40f285e30bee 0x2840ac844700aa 0x443818089017a 0x1b402d8001001e) (w 0x3ac01580110df6 0x332c2d889928023 0x8b446e88d7012e 0x8cc37687fb0032)))) (q (q (q (w 0x3c00881f30112 0x87415d400f80da 0x8c0df8151031e 0x4007820710de) (w 0x9d401a401180f2 0xac51081648057 0x54403c81bf0022 0x460078001004e)) (q (w 0xc9c1578d490161 0x295c68184e68057 0xd63e589a901ba 0xd446a87951169) (w 0x2b2c553871d113a 0x2640c982bd0236 0x4142d8816f006b 0x3c01581590022))) (q (q (w 0x32c273402b8002 0x143c20740478186 0xe8c24c868909ce 0x5ac13a867d0ca2) (w 0x22c56580470672 0x564082889d0e0a 0x18c0158011001e 0x3c0ac8035113a)) (q (w 0xae00881050b62 0x21bc03382fd0039 0x4008802b040e 0x4640054011801e) (w 0x1704000807700ea 0x208c46b401d8022 0x221c55387c711b2 0x2374071800b0122))))))) (q (q (q (q (q (q (w 0x1bf421281e50086 0x170411288d507be 0x455387c70e3a 0x74007889d031e) (w 0x56c02d402b8022 0xf7c0ac805a806b 0x1704000822511aa 0x2a9c3e3871d003a)) (q (w 0x220202ac02b0022 0x23544a083df02b2 0x229c45087eb115e 0x2a9c3e3802b00aa) (w 0x400885c1003a 0x8c33382e48023 0x2c103801d90de 0x4403b807502a2))) (q (q (w 0x23a015c001001e 0x2b2c4378b570192 0x5641e6816b008e 0x28e42c24055820a) (w 0x67c3e4406991ae 0x15446a870300d2 0x4437d802b02b2 0x1ac44e4055801e)) (q (w 0xaf4330881d12c2 0x79446a80530132 0x21bc22d88e305fa 0x1540df82071e0e) (w 0xac08285b10df6 0x40078011081a 0x4637d801080ab 0x24400583df0301)))) (q (q (q (w 0xac008805b012e 0x4600080550b82 0x6c510802902c9 0x56419c81c50366) (w 0x401380970122 0xa603c88d68037 0x239447185b107e2 0x6b437e81bf0356)) (q (w 0x3c000801b1c5e 0xa200dc011092e 0x56444388e517de 0x2a9c3e3809d092e) (w 0x400d85c10232 0x1c0c0fa401b8022 0x4600780110036 0x176444e804700c5))) (q (q (w 0x3c5ab83390972 0xd200dc0010022 0x79402080990086 0x3c00d82af0556) (w 0x4008812d00f2 0xee428984dc8053 0x18cc08383a5081e 0x2dc21686f30f16)) (q (w 0x9dc37e847d08d2 0xb9c098809904f2 0x288443781fd03ca 0x5640148d490036) (w 0x3c008800100f2 0x4b40ac807900b6 0xea00dc0110002 0x3c00d8029840e))))) (q (q (q (q (w 0x1b3c0a2401b8002 0x288410e85df0692 0x7c01180170362 0xce4103886f010e) (w 0x6a4116809702b2 0x3c00880010036 0x162c72d8338802f 0x22d200dc0011606)) (q (w 0x139c44e88d50042 0x12e406180cb0bb2 0xce40ac806711c6 0x1bec3818b57052e) (w 0x3c0088001002e 0x2c03a804a803f 0x34444e8d8b0196 0x32405381e50082))) (q (q (w 0x6c381840d003e 0x4400080170df6 0x7419c401b801e 0x760008007040e) (w 0x7400d81590459 0x8a40078011002e 0x14453b400f8002 0x1240b48ad90ff2)) (q (w 0x2b4a008c06d0466 0x244447b8d870632 0x5a43d488051926 0x1b414f8aa70ece) (w 0x70c1ef80ea802f 0x403685c100ee 0x178c1d380168037 0x81c21785dd0bc2)))) (q (q (q (w 0x5e03685c10df2 0x4446a801300ad 0x5c0ac88871472 0x1c0404486f90036) (w 0x4f2008c00f0002 0x75c01680d5152a 0x38bc5498d2f02b2 0x79438080110352)) (q (w 0x1b405085c107ba 0x672008c00f0002 0x1c740f282e700ce 0x3c37c82d1154e) (w 0x22042a383d68027 0x33ba00bc8af1142 0x19c08d8acb008e 0x1f2c38e80dd033a))) (q (q (w 0x100c780401b954e 0x26a43e5801b1412 0x1c0451c81ab05a2 0x4d453b401b8df2) (w 0x28e45cf800315b2 0x23543808aa70f8e 0x1c743e380170f2a 0x56400d803f154e)) (q (w 0x5e00786f900f2 0xaec510827502c9 0x2d5c04380230166 0x9ba00dc20710de) (w 0x4400d801702b2 0x2272008c001001e 0x2bcc77a40178096 0xbc56c871d01ea)))))) (q (q (q (q (q (w 0x2b4c44e83cf154e 0x6c1578a7e8037 0x1b2427088d50782 0x32c0858077146a) (w 0x1c0437c81c30186 0x2cc0448233025a 0x4400081fd001e 0x6c1de80ea8037)) (q (w 0x3c05081e50166 0x7f4437401b8002 0x26403781e5009e 0x5a00ec0010712) (w 0x9d40a6800b00ea 0x5e00786f90556 0x5c0a880130201 0x1be40ac801d03be))) (q (q (w 0x4096800f0e02 0x6c01480110036 0x1cc43740138002 0x40038207010e) (w 0x4c1168d2f02b2 0x4e008800f0e02 0x1bb43fd800d11bd 0x1b5c27489c8801b)) (q (w 0x5dc08f886f0baa 0x59c0e18079009e 0x3dc00087010df2 0x524065846d0a36) (w 0x1c040138140802f 0x3aa00dc00f0df2 0x1400d816b091a 0x4c0a480cb002e)))) (q (q (q (w 0x37b2002c011001e 0x141168a9300a6 0x1c0400980410a36 0x3c37f800f0022) (w 0x32002c0010452 0x1194005400f8b62 0x1bf400a82648023 0x16c00281c711aa)) (q (w 0x20c04981c9025a 0x2009c0050002 0x5600281c703ba 0xf742d882330019) (w 0x4b400986f903ca 0x360508001002a 0x8cc006800f01ed 0x5409680130df2))) (q (q (w 0x21404a80110002 0x2a9a006c0050002 0x1214001854f1756 0xcc3818a39040e) (w 0x7bc0418093012a 0x3400a86fb0dfe 0x140e3800111aa 0x1bb44e182888003)) (q (w 0x163b780008007 0xfac078400d913a 0x469e83ca801f 0x22d4006849701ea) (w 0x4e046800c8023 0x2edc24f84110a4d 0xcaa00ac3b116e6 0x2c1048aaf17ba))))) (q (q (q (q (w 0x2db406e807700ea 0x438088e30d26 0x17f41a68aa70e3a 0x3401c801311ca) (w 0x2a42c2400b8022 0x2d4200bc8df092e 0x1f8c38887df01e6 0x1a4c1f885b50816)) (q (w 0x238c37e88e50896 0x11d400b88d90e02 0x237c46b84770c22 0x1ee43d4871d0b86) (w 0x2c24b8aa70f8e 0xd040ba400b801a 0x2ca42528526802f 0x2fe41e483b1002a))) (q (q (w 0x2a9c3e387a916a2 0x1c0c01c401588ee 0x55c0be81e48037 0x112c00a88dd01ba) (w 0x38bc54988e50bf2 0x11dc23a86fb0b86 0x1f1c46b871d0c22 0x6c24b8aa70f72)) (q (w 0x2c03f8703187a 0x2e008800d0002 0x11451d8717001d 0x16fc00c870100fe) (w 0x4c01c85fd105e 0x3e000800b001a 0xd0400b83db0289 0x213447180dd09d2)))) (q (q (q (w 0x2a4c46b805f0616 0x2a9c3dc81a911b6 0x17c4714013892e 0x4c38088d711b6) (w 0x44005800f092e 0x3400d8001001a 0x10fc10b8012801f 0xebc00788d7099a)) (q (w 0x4008800b11b6 0x2e44e800d092e 0x33ba007c0ad11b1 0x3c46f4013877a) (w 0x564f780c4801f 0x5e049854f048a 0x24c55389a7001d 0x2c00b800b0106))) (q (q (w 0x235c0a988e4801f 0x4a00dc8d911c6 0x6a009c0950106 0x20c32986ff0df6) (w 0x3e302800b001e 0x2372009c1130025 0x1f1c46c88d70b56 0x20c049800f154e)) (q (w 0x5c005400f8016 0x5e37e800f801e 0x6e43880e911c5 0x238a00ec7030061) (w 0x239410f88d7100e 0x3a00fcb9510e2 0x6c45a40218e02 0x8e062800a8037)))))))) (q (q (q (q (q (w 0x28fc46a8017003d 0x73404180231eda 0x7e010800b001e 0x25a446a801311b5) (w 0x203c45a801b1de6 0x11cc65640138e06 0x12dc493837308ba 0x69c0cc8b7f08a2)) (q (w 0x2394471885911be 0x221c407803111ae 0x4440498083012a 0x8400b80130e06) (w 0x3c000801f0046 0x746b640138016 0x4c04a802301fe 0x1f2005c00f0016))) (q (q (w 0x3e43888db024a 0x183c2d882330011 0x261f9862917a2 0x4e44e80190009) (w 0x21c446a80e718f1 0x4e0098001113a 0x162c086802501b1 0x64041830e802f)) (q (w 0x167200dc6ff0df2 0x20c57686fb002e 0x140400580190026 0x5e43888d911c6) (w 0x140400c8a8511bd 0x7643888d911c6 0x6400fc08315d9 0x238c280801d0df6)))) (q (q (q (w 0x236443880130036 0x13d437c801e8037 0x4c438801b11aa 0x24c122401d91b2) (w 0x3a00ec013003a 0x13d400e88e30102 0x446c801b11aa 0x1c0400dc8b510e2)) (q (w 0x73451f80c4803f 0x7c42f280710043 0x4041805911b6 0x162011c8df0016) (w 0x8c46a800f0106 0x22d4009800b0002 0x1c0c00f88e30036 0x84501400f8036))) (q (q (w 0x1bf44728767100a 0x472010c8dd0002 0x8446a821f09f6 0x22d443880130016) (w 0x7c4718b950036 0x3e00d8703001e 0x454192832d002d 0x2c007809f0026)) (q (w 0x1bec5764017803a 0x24c19682450b3a 0x6e42c58b77064a 0x4c0428083002e) (w 0x1404005800f013e 0x21c446c801d11c6 0x3c8c4c38d56802f 0x334192800703fe))))) (q (q (w 0x27c0428115018a 0x914077805c800f 0x6f44d38859072a 0x5c00388d5154e) (w 0x236400e88e30a02 0x2c00788710026 0x79c0e68070800f 0x2ddc06683ff034e)) (w 0x20c02c88db0bca 0x4381808511be 0x1c04471800b013e 0x2f)))))
set_option maxRecDepth 65536 in
private def delta4 : List (Nat × Nat) := [(0,46),(1,26391433527310),(2,262175),(3,1835160),(4,7342856273261672945137336724578395),(5,115),(6,1294368),(7,1491096),(8,12215107615),(9,1294488),(10,10671562897),(11,129207717257375),(12,1761313),(24,131952066838671),(27,1013430324963827857),(30,4665508856455966841008003641368609),(38,100616723734642),(48,15772000427),(50,15771984011),(65,1794207),(73,1302685),(74,1302675),(75,1286291),(77,16980091037),(79,12282388594),(98,1302662),(102,100616455241842),(107,824258247879999602),(112,101716906573991),(157,101167352037490),(159,76171477274725678100848754),(173,12684951709),(176,103366375071858),(177,846777345796784242),(184,1121523313090568306),(197,100614911615090),(198,109413688991858),(200,8633923003842873409583),(203,79171347513376),(249,120407127375905),(278,86871888511009),(326,1360112928808026126),(500,8633846428353745231919),(516,1053939631060500527),(679,123155772473377),(886,424),(947,413),(1003,119857237205085),(1008,59847953079089831810809991),(1019,3416427),(1031,131951059410991),(1035,6494024117452704669832),(1225,8338910223695174844530),(1236,416),(1249,3481903),(1281,13577884581334025592879),(1312,100615582834826),(1400,1013397337601589383),(1422,100616656593031),(1687,123155906691105),(1713,435807185773817442327222927495),(1937,8634098644228005576842)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : fits4 (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).1 delta4 = true := by rfl
set_option maxRecDepth 65536 in
private def bank4 : Store4 := carry4 6 s2567410 delta4
set_option maxRecDepth 65536 in
private def prog5 : Prog := (q (q (q (q (w 0x235a00dc6fd000d 0x23945018009006e 0x237404f88df0036 0x26a43fb8767100a) (w 0x1c00b87010016 0x1c0c000800f0026 0x7cc0064007800e 0x4444e40098016)) (q (w 0x465208006801f 0x33419280d701c1 0x13403280610022 0x3c003800b013e) (w 0x4e005800d045a 0x440c5818d0fc1 0x5840b189931e46 0x1c04d80970012))) (q (q (w 0x27c69780190026 0x2c006822d001e 0x4bc40b80108013 0x79c14f80cd0276) (w 0x2c000828d0006 0x1bb44e18233000e 0x5c419e813e8023 0x358a00bc0070016)) (q (w 0x5840c881630812 0x2c02680070002 0x5c01e813a8033 0xfa40038b1d067a) (w 0x4c000800f009a 0x34697800b045a 0x56c00c40098012 0x134004801100ce)))) (q (q (q (w 0x6a41168d2f001e 0x26009800b001a 0x3c008880f0005 0x1c0c02682330002) (w 0x1fc00281a9045a 0x24007800b0002 0x540034001913a 0x16049854e8007)) (q (w 0x2362001c0030001 0x20c3eb4009832e 0x400188d90012 0xc00280010126) (w 0xc457840038002 0xc0038095018a 0x187030002 0x0))) (w 0x0 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready5 : (runProg 6 (evenMask 217) (bank4,get4 bank4 0) prog5).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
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
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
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
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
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
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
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
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2071 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2085 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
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
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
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
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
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
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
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
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h32 h39 h55 h59 h61 h77 h95 h96 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u13 := (R u77 Z618 77)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3987 u32 32) u96 96)
  have u81 := (R (R Z3988 u32 32) u96 96)
  have u33 := (R (R Z4065 u32 32) u96 96)
  have u97 := (R (R Z4066 u32 32) u96 96)
  have u50 := (R (R Z4071 u32 32) u96 96)
  have u114 := (R (R Z4072 u32 32) u96 96)
  have good : Claims4 f s2567410 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3816,(R u1 Z9 1),(R u1 Z9 1)⟩,Z952,Z1898,(R Z2697 u114 114)⟩,⟨⟨Z328,Z3940,Z328,Z328⟩,Z1129,(R Z2088 u33 33),Z2948⟩,⟨⟨Z544,Z4137,Z544,Z544⟩,(R u82 Z1332 82),Z2242,(R u128 (R u127 Z3296 127) 128)⟩,⟨(R u77 Z700 77),Z1545,(R u63 (R u39 Z2390 39) 63),Z3593⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3847,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z999 82),(R u98 Z1942 98),(R (R Z2750 u119 119) u125 125)⟩,⟨⟨Z395,Z3971,Z395,Z395⟩,Z1186,(R u34 Z2122 34),(R Z2989 u50 50)⟩,⟨Z569,(R Z1388 u95 95),Z2275,Z3341⟩,⟨(R Z750 u13 13),(R u98 Z1736 98),(R Z2460 u64 64),Z3680⟩⟩,⟨⟨⟨Z194,Z3878,Z194,Z194⟩,(R Z1046 u17 17),(R u39 Z2013 39),Z2783⟩,⟨⟨(R u65 Z440 65),Z4046,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1242,Z2166,(R (R Z3092 u59 59) u64 64)⟩,⟨Z614,Z1430,Z2333,Z3473⟩,⟨(R Z803 u32 32),(R (R Z1794 u97 97) u103 103),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3735⟩⟩,⟨⟨⟨Z288,Z3913,Z288,Z288⟩,(R u18 Z1082 18),Z2056,(R u128 Z2899 128)⟩,⟨⟨Z516,(R (R Z4076 u32 32) u96 96),Z516,Z516⟩,(R Z1286 u81 81),(R (R Z2219 u111 111) u123 123),(R (R Z3198 u61 61) u64 64)⟩,⟨(R u77 Z659 77),(R u77 Z1481 77),Z2362,Z3538⟩,⟨(R u82 Z907 82),(R u98 Z1838 98),(R (R Z2646 u119 119) u123 123),Z3771⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3828,(R u65 Z28 65),(R u65 Z28 65)⟩,Z963,Z1905,Z2710⟩,⟨⟨Z334,Z3950,Z334,Z334⟩,(R Z1153 u55 55),Z2094,(R (R Z2961 u123 123) u125 125)⟩,⟨⟨Z548,Z4153,Z548,Z548⟩,Z1344,Z2253,Z3318⟩,⟨(R u77 Z705 77),(R Z1552 u96 96),(R u63 Z2398 63),Z3606⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3858,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z1009 82),(R u98 Z1949 98),Z2755⟩,⟨⟨Z400,Z3977,Z400,Z400⟩,(R Z1203 u32 32),(R u34 Z2134 34),Z2995⟩,⟨Z590,(R (R Z1392 u95 95) u123 123),(R Z2298 u13 13),Z3456⟩,⟨Z777,(R u39 Z1751 39),(R u128 Z2478 128),Z3686⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3883,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1057,(R u39 Z2017 39),Z2793⟩,⟨⟨(R u77 (R u65 Z449 65) 77),Z4055,(R u77 (R u65 Z449 65) 77),(R u77 (R u65 Z449 65) 77)⟩,(R Z1256 u17 17),Z2179,(R u128 Z3109 128)⟩,⟨(R u77 Z645 77),(R Z1442 u96 96),Z2341,Z3493⟩,⟨Z808,(R u34 Z1801 34),Z2610,Z3741⟩⟩,⟨⟨⟨(R u39 Z304 39),Z3918,(R u39 Z304 39),(R u39 Z304 39)⟩,(R u18 Z1094 18),(R Z2061 u103 103),(R u128 Z2905 128)⟩,⟨⟨Z522,Z4115,Z522,Z522⟩,(R u18 Z1297 18),Z2223,(R u128 Z3214 128)⟩,⟨(R u77 Z665 77),Z1506,Z2370,Z3546⟩,⟨Z922,Z1850,Z2654,Z3786⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3832,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u18 Z971 18),(R u34 Z1916 34),(R Z2725 u61 61)⟩,⟨⟨(R Z349 u103 103),Z3956,(R Z349 u103 103),(R Z349 u103 103)⟩,Z1158,Z2106,Z2965⟩,⟨⟨Z555,Z4158,Z555,Z555⟩,(R Z1364 u59 59),Z2257,Z3325⟩,⟨Z723,(R u63 Z1571 63),Z2435,Z3633⟩⟩,⟨⟨⟨Z174,Z3863,Z174,Z174⟩,Z1021,(R u39 Z1962 39),Z2762⟩,⟨⟨Z404,(R (R Z4019 u32 32) u96 96),Z404,Z404⟩,Z1215,(R u98 Z2148 98),(R Z3015 u114 114)⟩,⟨Z600,Z1403,Z2307,Z3463⟩,⟨Z782,(R u39 Z1764 39),Z2488,Z3716⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3895,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1065,(R u39 Z2021 39),(R Z2805 u114 114)⟩,⟨⟨Z486,Z4063,Z486,Z486⟩,Z1265,(R Z2195 u59 59),(R u128 Z3115 128)⟩,⟨(R u77 Z650 77),Z1447,Z2345,Z3500⟩,⟨Z816,(R u34 Z1813 34),(R (R Z2620 u55 55) u59 59),Z3758⟩⟩,⟨⟨⟨(R u39 Z310 39),(R (R Z3925 u32 32) u96 96),(R u39 Z310 39),(R u39 Z310 39)⟩,(R u82 Z1108 82),Z2067,Z2922⟩,⟨⟨Z529,Z4124,Z529,Z529⟩,(R u82 Z1316 82),Z2228,Z3222⟩,⟨(R u77 Z669 77),Z1510,Z2376,Z3572⟩,⟨Z935,Z1860,Z2665,Z3792⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z3839,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u18 Z983 18),(R u98 Z1932 98),Z2745⟩,⟨⟨Z353,Z3964,Z353,Z353⟩,(R (R Z1179 u95 95) u119 119),(R Z2115 u97 97),Z2971⟩,⟨⟨Z559,Z4164,Z559,Z559⟩,Z1369,Z2265,Z3333⟩,⟨(R Z746 u13 13),(R u34 Z1719 34),Z2453,Z3641⟩⟩,⟨⟨⟨Z185,Z3873,Z185,Z185⟩,Z1037,(R (R u39 Z1982 39) u55 55),(R Z2776 u50 50)⟩,⟨⟨(R u1 Z420 1),Z4040,(R u1 Z420 1),(R u1 Z420 1)⟩,(R Z1230 u96 96),(R u98 Z2157 98),Z3085⟩,⟨Z610,Z1423,Z2329,Z3469⟩,⟨Z790,Z1780,(R (R (R Z2513 u17 17) u33 33) u50 50),Z3722⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R Z3903 u32 32) u96 96),(R u65 Z239 65),(R u65 Z239 65)⟩,(R Z1074 u81 81),Z2031,(R (R Z2881 u55 55) u64 64)⟩,⟨⟨(R Z509 u66 66),(R (R Z4070 u32 32) u96 96),(R Z509 u66 66),(R Z509 u66 66)⟩,Z1277,Z2205,Z3177⟩,⟨(R u77 Z654 77),(R (R Z1470 u13 13) u61 61),Z2356,Z3524⟩,⟨(R Z827 u96 96),(R u98 Z1828 98),Z2636,Z3762⟩⟩,⟨⟨⟨Z317,Z3935,Z317,Z317⟩,(R u82 Z1115 82),Z2077,(R (R Z2935 u59 59) u61 61)⟩,⟨⟨Z539,Z4131,Z539,Z539⟩,(R u82 Z1325 82),Z2232,(R u128 (R u127 Z3291 127) 128)⟩,⟨(R Z692 u13 13),Z1533,Z2380,Z3582⟩,⟨Z948,(R Z1877 u33 33),Z2680,Z3805⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z3823,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,Z960,(R (R Z1900 u97 97) u103 103),(R Z2699 u114 114)⟩,⟨⟨Z329,Z3944,Z329,Z329⟩,Z1135,(R Z2089 u33 33),Z2958⟩,⟨⟨Z545,Z4138,Z545,Z545⟩,Z1337,Z2247,(R u128 (R u127 Z3298 127) 128)⟩,⟨(R u77 Z701 77),Z1546,(R u63 Z2392 63),Z3594⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3848,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z1000 82),(R u98 Z1943 98),(R Z2751 u125 125)⟩,⟨⟨Z396,Z3972,Z396,Z396⟩,Z1189,(R u34 Z2125 34),(R Z2990 u50 50)⟩,⟨Z571,(R (R Z1389 u95 95) u123 123),Z2276,Z3412⟩,⟨(R u77 Z751 77),(R u98 Z1739 98),(R Z2461 u64 64),Z3682⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3880,(R u1 Z195 1),(R u1 Z195 1)⟩,Z1051,(R u39 Z2014 39),Z2787⟩,⟨⟨(R u77 (R u65 Z443 65) 77),Z4048,(R u77 (R u65 Z443 65) 77),(R u77 (R u65 Z443 65) 77)⟩,Z1247,Z2170,(R (R Z3093 u59 59) u64 64)⟩,⟨Z615,Z1436,Z2335,Z3488⟩,⟨Z804,(R (R Z1795 u97 97) u103 103),Z2594,Z3737⟩⟩,⟨⟨⟨Z289,Z3914,Z289,Z289⟩,(R u18 Z1083 18),Z2057,(R u128 Z2900 128)⟩,⟨⟨Z517,(R (R Z4077 u32 32) u96 96),Z517,Z517⟩,Z1288,(R Z2220 u123 123),(R (R Z3199 u61 61) u64 64)⟩,⟨(R u77 Z660 77),(R u77 Z1490 77),Z2364,Z3540⟩,⟨(R u82 Z910 82),(R u98 Z1839 98),Z2647,Z3773⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z3829,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,(R Z964 u81 81),(R u34 Z1906 34),(R (R Z2721 u55 55) u61 61)⟩,⟨⟨Z340,Z3951,Z340,Z340⟩,(R Z1154 u55 55),Z2096,(R Z2962 u123 123)⟩,⟨⟨Z550,Z4154,Z550,Z550⟩,Z1352,Z2254,Z3319⟩,⟨(R u77 Z706 77),(R u63 Z1566 63),(R u63 (R u39 Z2399 39) 63),Z3613⟩⟩,⟨⟨⟨Z139,Z3859,Z139,Z139⟩,(R u82 Z1010 82),(R u98 Z1950 98),Z2756⟩,⟨⟨Z401,Z3978,Z401,Z401⟩,Z1211,(R u34 Z2135 34),Z2997⟩,⟨Z593,(R (R Z1393 u95 95) u123 123),(R (R Z2299 u13 13) u61 61),Z3458⟩,⟨Z778,(R u39 Z1752 39),(R u128 Z2480 128),Z3697⟩⟩,⟨⟨⟨(R u77 (R u65 Z225 65) 77),Z3884,(R u77 (R u65 Z225 65) 77),(R u77 (R u65 Z225 65) 77)⟩,Z1058,(R u39 Z2018 39),(R Z2800 u114 114)⟩,⟨⟨(R u77 (R u65 Z450 65) 77),Z4056,(R u77 (R u65 Z450 65) 77),(R u77 (R u65 Z450 65) 77)⟩,(R Z1259 u17 17),Z2185,(R u128 Z3110 128)⟩,⟨(R u77 Z646 77),(R Z1443 u96 96),Z2342,Z3495⟩,⟨Z810,(R u34 Z1802 34),(R (R Z2615 u55 55) u59 59),Z3745⟩⟩,⟨⟨⟨(R u39 Z307 39),Z3919,(R u39 Z307 39),(R u39 Z307 39)⟩,Z1100,(R Z2062 u103 103),(R Z2908 u119 119)⟩,⟨⟨Z524,Z4119,Z524,Z524⟩,(R u18 Z1299 18),Z2224,(R u128 Z3215 128)⟩,⟨(R u77 Z666 77),Z1507,Z2371,Z3547⟩,⟨Z924,Z1852,Z2655,Z3787⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3833,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u18 Z972 18),(R u34 Z1917 34),(R (R Z2726 u55 55) u61 61)⟩,⟨⟨(R Z350 u103 103),Z3957,(R Z350 u103 103),(R Z350 u103 103)⟩,Z1161,Z2109,Z2966⟩,⟨⟨Z556,Z4160,Z556,Z556⟩,(R Z1365 u59 59),Z2258,Z3327⟩,⟨Z724,(R u63 Z1572 63),Z2446,Z3635⟩⟩,⟨⟨⟨Z175,Z3864,Z175,Z175⟩,Z1023,(R u39 Z1965 39),Z2767⟩,⟨⟨Z405,Z4034,Z405,Z405⟩,Z1218,(R u98 Z2151 98),(R Z3016 u114 114)⟩,⟨Z606,Z1404,(R u77 Z2309 77),Z3464⟩,⟨Z784,(R u39 Z1765 39),Z2499,Z3718⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3896,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1069,Z2025,Z2859⟩,⟨⟨Z495,Z4064,Z495,Z495⟩,Z1268,(R Z2196 u59 59),(R u128 Z3116 128)⟩,⟨(R u77 Z651 77),Z1452,Z2348,Z3506⟩,⟨Z818,(R u34 Z1815 34),Z2623,Z3759⟩⟩,⟨⟨⟨Z314,Z3929,Z314,Z314⟩,(R u82 Z1109 82),Z2070,Z2932⟩,⟨⟨Z530,Z4127,Z530,Z530⟩,(R u82 Z1319 82),Z2229,(R Z3228 u125 125)⟩,⟨(R u77 Z670 77),Z1519,Z2377,Z3575⟩,⟨Z937,(R u39 Z1866 39),(R Z2671 u50 50),Z3799⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z3840,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u18 Z985 18),(R u98 Z1936 98),(R (R Z2747 u119 119) u125 125)⟩,⟨⟨Z357,Z3965,Z357,Z357⟩,(R (R Z1180 u95 95) u119 119),(R Z2116 u97 97),Z2972⟩,⟨⟨Z560,Z4166,Z560,Z560⟩,Z1370,Z2267,Z3335⟩,⟨(R Z747 u13 13),(R u34 Z1723 34),(R Z2456 u64 64),Z3642⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3874,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1038,(R (R u39 Z1983 39) u55 55),(R Z2778 u50 50)⟩,⟨⟨(R u1 Z421 1),Z4041,(R u1 Z421 1),(R u1 Z421 1)⟩,(R Z1234 u96 96),(R u98 Z2158 98),Z3086⟩,⟨Z611,Z1424,Z2330,Z3470⟩,⟨Z792,Z1781,Z2525,Z3724⟩⟩,⟨⟨⟨Z275,Z3908,Z275,Z275⟩,Z1076,Z2052,(R (R Z2883 u55 55) u64 64)⟩,⟨⟨(R Z510 u66 66),(R (R Z4073 u32 32) u96 96),(R Z510 u66 66),(R Z510 u66 66)⟩,Z1280,Z2211,Z3194⟩,⟨(R u77 Z656 77),(R (R Z1471 u13 13) u61 61),Z2357,Z3525⟩,⟨(R Z829 u96 96),(R u98 Z1829 98),(R (R Z2641 u119 119) u123 123),Z3763⟩⟩,⟨⟨⟨(R u39 Z318 39),Z3936,(R u39 Z318 39),(R u39 Z318 39)⟩,(R u82 Z1120 82),Z2080,(R (R Z2938 u59 59) u61 61)⟩,⟨⟨Z541,Z4132,Z541,Z541⟩,(R u82 Z1328 82),Z2233,(R u128 (R u127 Z3292 127) 128)⟩,⟨(R Z693 u13 13),Z1534,Z2381,Z3585⟩,⟨Z949,Z1886,Z2681,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3826,(R u65 Z24 65),(R u65 Z24 65)⟩,Z961,(R (R Z1901 u97 97) u103 103),Z2700⟩,⟨⟨Z331,Z3945,Z331,Z331⟩,Z1141,Z2091,(R (R Z2959 u123 123) u125 125)⟩,⟨⟨Z546,Z4139,Z546,Z546⟩,Z1341,Z2250,(R u128 (R Z3316 u96 96) 128)⟩,⟨(R u77 Z703 77),(R Z1548 u96 96),(R u63 Z2394 63),Z3595⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3849,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z1007 82),(R u98 Z1944 98),(R (R Z2752 u119 119) u125 125)⟩,⟨⟨Z398,Z3975,Z398,Z398⟩,Z1192,(R u34 Z2128 34),(R Z2991 u50 50)⟩,⟨Z575,(R (R Z1390 u95 95) u123 123),Z2281,Z3439⟩,⟨(R u77 Z752 77),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R u128 Z2473 128),Z3683⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3881,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1052,(R u39 Z2015 39),Z2788⟩,⟨⟨(R u65 Z446 65),Z4049,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1248,Z2172,(R (R Z3094 u59 59) u64 64)⟩,⟨Z616,Z1440,Z2337,Z3489⟩,⟨Z805,Z1799,Z2598,Z3738⟩⟩,⟨⟨⟨(R Z298 u66 66),Z3916,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u18 Z1087 18),(R Z2058 u103 103),(R u128 Z2902 128)⟩,⟨⟨Z518,(R (R Z4078 u32 32) u96 96),Z518,Z518⟩,(R u18 Z1290 18),(R (R Z2221 u111 111) u123 123),(R (R Z3200 u61 61) u64 64)⟩,⟨(R u77 Z663 77),(R (R Z1495 u95 95) u125 125),Z2365,Z3542⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u98 Z1840 98),Z2652,Z3774⟩⟩⟩,⟨⟨⟨⟨Z88,Z3830,Z88,Z88⟩,(R Z966 u81 81),(R u34 Z1910 34),(R (R Z2722 u55 55) u61 61)⟩,⟨⟨Z343,Z3952,Z343,Z343⟩,(R Z1155 u55 55),Z2102,(R Z2963 u125 125)⟩,⟨⟨Z551,Z4156,Z551,Z551⟩,Z1355,Z2255,Z3321⟩,⟨(R u77 Z707 77),(R u63 Z1568 63),(R u63 Z2401 63),Z3620⟩⟩,⟨⟨⟨Z172,Z3860,Z172,Z172⟩,(R u82 Z1011 82),Z1955,Z2757⟩,⟨⟨Z402,Z3979,Z402,Z402⟩,Z1212,(R u34 Z2137 34),Z2998⟩,⟨Z595,Z1394,(R (R Z2300 u13 13) u61 61),Z3460⟩,⟨Z779,Z1754,(R u128 Z2481 128),Z3704⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3885,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1063,(R u39 Z2019 39),(R Z2801 u114 114)⟩,⟨⟨(R u65 Z452 65),Z4059,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1262,(R Z2191 u59 59),Z3113⟩,⟨(R u77 Z647 77),(R Z1445 u96 96),Z2343,Z3496⟩,⟨Z812,(R u34 Z1810 34),(R (R Z2616 u55 55) u59 59),Z3749⟩⟩,⟨⟨⟨Z308,Z3923,Z308,Z308⟩,(R u82 Z1103 82),Z2064,Z2912⟩,⟨⟨Z525,Z4121,Z525,Z525⟩,(R u18 Z1303 18),Z2226,(R u128 Z3217 128)⟩,⟨(R u77 Z667 77),Z1508,Z2374,Z3553⟩,⟨Z926,(R u39 Z1854 39),Z2656,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3835,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u18 Z974 18),(R u34 Z1918 34),Z2733⟩,⟨⟨(R Z351 u103 103),Z3959,(R Z351 u103 103),(R Z351 u103 103)⟩,(R Z1176 u95 95),(R Z2112 u97 97),Z2968⟩,⟨⟨Z557,Z4161,Z557,Z557⟩,(R Z1366 u59 59),Z2259,Z3328⟩,⟨Z729,(R u63 Z1573 63),Z2448,Z3637⟩⟩,⟨⟨⟨Z176,Z3866,Z176,Z176⟩,Z1025,(R u39 Z1971 39),Z2768⟩,⟨⟨Z406,(R (R Z4035 u32 32) u96 96),Z406,Z406⟩,Z1224,(R u98 Z2152 98),(R Z3017 u114 114)⟩,⟨Z607,(R Z1415 u32 32),(R u77 Z2320 77),Z3465⟩,⟨Z786,Z1766,(R (R (R Z2511 u17 17) u33 33) u50 50),Z3719⟩⟩,⟨⟨⟨(R u77 (R u65 Z237 65) 77),Z3897,(R u77 (R u65 Z237 65) 77),(R u77 (R u65 Z237 65) 77)⟩,(R Z1070 u81 81),Z2026,Z2872⟩,⟨⟨Z497,(R (R Z4068 u32 32) u96 96),Z497,Z497⟩,Z1273,Z2198,Z3117⟩,⟨(R u77 Z652 77),Z1458,Z2351,Z3517⟩,⟨Z821,(R u98 Z1826 98),Z2624,Z3760⟩⟩,⟨⟨⟨(R u39 Z315 39),Z3930,(R u39 Z315 39),(R u39 Z315 39)⟩,(R u82 Z1113 82),Z2071,(R (R Z2933 u59 59) u61 61)⟩,⟨⟨Z531,Z4128,Z531,Z531⟩,(R u82 Z1322 82),Z2230,(R u63 Z3246 63)⟩,⟨Z671,Z1520,Z2378,Z3578⟩,⟨(R Z940 u17 17),(R u39 Z1867 39),Z2678,Z3800⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z3841,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 Z997 82),(R u98 Z1937 98),(R (R Z2748 u119 119) u125 125)⟩,⟨⟨Z362,(R (R Z3966 u32 32) u96 96),Z362,Z362⟩,(R (R Z1181 u95 95) u119 119),Z2117,Z2977⟩,⟨⟨Z564,Z4167,Z564,Z564⟩,Z1375,Z2269,Z3337⟩,⟨(R Z748 u13 13),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R Z2458 u64 64),Z3661⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3875,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1043,(R (R u39 Z1984 39) u55 55),Z2781⟩,⟨⟨(R u1 Z426 1),Z4044,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1235,(R u98 Z2160 98),Z3087⟩,⟨Z612,Z1428,Z2331,Z3471⟩,⟨Z795,Z1792,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3726⟩⟩,⟨⟨⟨Z277,Z3909,Z277,Z277⟩,(R u18 Z1077 18),Z2053,(R (R Z2884 u55 55) u64 64)⟩,⟨⟨Z512,(R (R Z4074 u32 32) u96 96),Z512,Z512⟩,(R Z1282 u81 81),(R (R Z2217 u111 111) u123 123),Z3195⟩,⟨(R u77 Z657 77),(R (R Z1473 u13 13) u61 61),Z2358,Z3531⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u98 Z1836 98),(R (R Z2642 u119 119) u123 123),Z3764⟩⟩,⟨⟨⟨(R u39 Z319 39),Z3938,(R u39 Z319 39),(R u39 Z319 39)⟩,(R u82 Z1121 82),Z2083,Z2946⟩,⟨⟨Z542,Z4135,Z542,Z542⟩,(R u82 Z1329 82),Z2235,(R u128 (R u127 Z3293 127) 128)⟩,⟨(R Z694 u13 13),Z1535,(R u63 Z2385 63),Z3589⟩,⟨Z950,Z1887,Z2682,Z3809⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3827,(R u65 Z25 65),(R u65 Z25 65)⟩,Z962,(R (R Z1904 u97 97) u103 103),Z2706⟩,⟨⟨Z332,(R (R Z3946 u32 32) u96 96),Z332,Z332⟩,(R Z1151 u55 55),Z2093,(R (R Z2960 u123 123) u125 125)⟩,⟨⟨Z547,Z4140,Z547,Z547⟩,Z1343,Z2252,Z3317⟩,⟨(R u77 Z704 77),(R Z1549 u96 96),(R u63 (R u39 Z2396 39) 63),Z3596⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3854,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z1008 82),(R u98 Z1948 98),Z2753⟩,⟨⟨Z399,Z3976,Z399,Z399⟩,Z1201,(R u34 Z2131 34),Z2992⟩,⟨Z584,(R Z1391 u123 123),(R Z2297 u61 61),Z3451⟩,⟨(R (R Z775 u95 95) u111 111),Z1746,(R u128 Z2477 128),Z3684⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3882,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1053,(R u39 Z2016 39),Z2789⟩,⟨⟨(R u65 Z447 65),(R (R Z4050 u32 32) u96 96),(R u65 Z447 65),(R u65 Z447 65)⟩,Z1254,Z2174,(R (R Z3096 u59 59) u64 64)⟩,⟨Z617,(R Z1441 u96 96),Z2339,Z3491⟩,⟨Z807,(R u34 Z1800 34),Z2604,Z3739⟩⟩,⟨⟨⟨Z300,Z3917,Z300,Z300⟩,(R u18 Z1089 18),(R Z2060 u103 103),(R u128 Z2903 128)⟩,⟨⟨Z519,Z4114,Z519,Z519⟩,(R u18 Z1293 18),(R (R Z2222 u111 111) u123 123),(R (R Z3201 u61 61) u64 64)⟩,⟨(R u77 Z664 77),Z1500,Z2368,Z3543⟩,⟨Z917,(R u98 Z1841 98),Z2653,Z3784⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3831,(R u1 Z99 1),(R u1 Z99 1)⟩,(R Z967 u81 81),(R u34 Z1911 34),(R (R Z2724 u55 55) u61 61)⟩,⟨⟨(R Z348 u103 103),Z3955,(R Z348 u103 103),(R Z348 u103 103)⟩,Z1156,Z2103,(R (R Z2964 u123 123) u125 125)⟩,⟨⟨Z554,Z4157,Z554,Z554⟩,(R Z1363 u59 59),Z2256,Z3323⟩,⟨Z715,(R u63 Z1569 63),(R u63 (R u39 Z2402 39) 63),Z3632⟩⟩,⟨⟨⟨Z173,Z3861,Z173,Z173⟩,(R u82 Z1012 82),(R u39 Z1959 39),Z2761⟩,⟨⟨Z403,Z3980,Z403,Z403⟩,Z1214,(R u98 Z2145 98),Z3001⟩,⟨Z599,Z1398,(R (R Z2302 u13 13) u61 61),Z3462⟩,⟨Z781,(R u39 Z1763 39),(R Z2483 u111 111),Z3706⟩⟩,⟨⟨⟨(R u77 (R u65 Z231 65) 77),Z3886,(R u77 (R u65 Z231 65) 77),(R u77 (R u65 Z231 65) 77)⟩,Z1064,(R u39 Z2020 39),(R Z2804 u114 114)⟩,⟨⟨(R Z483 u2 2),Z4061,(R Z483 u2 2),(R Z483 u2 2)⟩,Z1264,(R Z2193 u59 59),(R u128 Z3114 128)⟩,⟨(R u77 Z648 77),(R Z1446 u96 96),Z2344,Z3498⟩,⟨Z814,(R u34 Z1811 34),(R (R Z2619 u55 55) u59 59),Z3756⟩⟩,⟨⟨⟨(R u39 Z309 39),Z3924,(R u39 Z309 39),(R u39 Z309 39)⟩,(R u82 Z1107 82),Z2065,Z2920⟩,⟨⟨Z528,Z4123,Z528,Z528⟩,(R u18 Z1306 18),Z2227,(R u128 Z3219 128)⟩,⟨(R u77 Z668 77),Z1509,Z2375,Z3560⟩,⟨Z934,(R u39 Z1855 39),Z2664,Z3791⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3837,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u18 Z981 18),(R u34 Z1922 34),Z2736⟩,⟨⟨(R Z352 u103 103),Z3960,(R Z352 u103 103),(R Z352 u103 103)⟩,(R (R Z1177 u95 95) u119 119),(R Z2114 u97 97),Z2969⟩,⟨⟨Z558,Z4163,Z558,Z558⟩,(R Z1367 u59 59),Z2262,Z3331⟩,⟨Z741,(R Z1574 u32 32),Z2450,Z3639⟩⟩,⟨⟨⟨Z184,Z3868,Z184,Z184⟩,Z1032,(R (R u39 Z1979 39) u55 55),Z2773⟩,⟨⟨(R u1 Z408 1),Z4039,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1227,(R u98 Z2154 98),Z3071⟩,⟨Z609,(R Z1420 u32 32),(R (R Z2323 u111 111) u125 125),Z3467⟩,⟨Z788,(R Z1770 u33 33),(R (R (R Z2512 u17 17) u33 33) u50 50),Z3721⟩⟩,⟨⟨⟨(R u77 (R u65 Z238 65) 77),Z3901,(R u77 (R u65 Z238 65) 77),(R u77 (R u65 Z238 65) 77)⟩,(R Z1072 u81 81),Z2028,(R (R Z2880 u55 55) u64 64)⟩,⟨⟨Z498,(R (R Z4069 u32 32) u96 96),Z498,Z498⟩,Z1274,Z2200,(R Z3121 u123 123)⟩,⟨(R u77 Z653 77),(R Z1469 u61 61),Z2354,Z3521⟩,⟨(R Z826 u96 96),(R u98 Z1827 98),Z2630,Z3761⟩⟩,⟨⟨⟨(R u39 Z316 39),Z3931,(R u39 Z316 39),(R u39 Z316 39)⟩,(R u82 Z1114 82),Z2076,(R (R Z2934 u59 59) u61 61)⟩,⟨⟨Z532,Z4129,Z532,Z532⟩,(R u82 Z1323 82),Z2231,(R (R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63) u64 64)⟩,⟨Z687,Z1532,Z2379,Z3579⟩,⟨(R Z941 u17 17),(R u39 Z1868 39),Z2679,Z3803⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),Z3842,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z998 82),(R u98 Z1938 98),(R Z2749 u119 119)⟩,⟨⟨Z373,Z3970,Z373,Z373⟩,Z1182,(R u34 Z2119 34),Z2978⟩,⟨Z565,Z1381,Z2270,Z3339⟩,⟨Z749,(R u98 Z1735 98),(R Z2459 u64 64),Z3670⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3876,(R Z193 u66 66),(R Z193 u66 66)⟩,(R Z1044 u17 17),Z2011,Z2782⟩,⟨⟨(R u77 (R u65 Z437 65) 77),Z4045,(R u77 (R u65 Z437 65) 77),(R u77 (R u65 Z437 65) 77)⟩,Z1236,(R u98 Z2163 98),Z3091⟩,⟨Z613,Z1429,Z2332,Z3472⟩,⟨(R Z798 u32 32),(R (R Z1793 u97 97) u103 103),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3733⟩⟩,⟨⟨⟨Z287,Z3912,Z287,Z287⟩,(R u18 Z1081 18),Z2055,Z2898⟩,⟨⟨Z513,(R (R Z4075 u32 32) u96 96),Z513,Z513⟩,(R Z1285 u81 81),(R Z2218 u111 111),Z3196⟩,⟨(R u77 Z658 77),(R u77 Z1479 77),Z2359,Z3536⟩,⟨(R u82 Z906 82),(R u98 Z1837 98),(R (R Z2645 u119 119) u123 123),Z3765⟩⟩,⟨⟨⟨(R u39 Z320 39),Z3939,(R u39 Z320 39),(R u39 Z320 39)⟩,Z1126,(R Z2085 u33 33),Z2947⟩,⟨⟨Z543,Z4136,Z543,Z543⟩,(R u82 Z1331 82),Z2240,(R u128 (R u127 Z3295 127) 128)⟩,⟨(R Z695 u13 13),Z1536,(R u63 Z2388 63),Z3591⟩,⟨Z951,Z1888,(R Z2696 u114 114),Z3813⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  have checked4 : Good4 f bank4 := spliceBase (depth:=6) (n:=217) (p:=prog4) (a:=delta4) baseGood checked3 ready4
  exact refute (finish_target 6 217 checked4 prog5 ready5)
