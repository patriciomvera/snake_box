import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2577073 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 16443187381) (lf 128108608430249) (lf 133052584837166)) (node (lf 100615582834835) (lf 21475369016) (lf 136905574121656) (lf 126457662455886)) (node (lf 122606218076311) (lf 50033618214931) (lf 3375425) (lf 122606218076311)) (node (lf 1044936280432255142) (lf 1810525) (lf 10940022812) (lf 1044936280432255142))) (node (node (lf 13355901063) (lf 100617260679318) (lf 16175194319) (lf 138550679928886)) (node (lf 7895918115861830975622) (lf 1679561) (lf 16980541676) (lf 15033172058)) (node (lf 123708011454617) (lf 14832803989) (lf 3359063) (lf 123708011454617)) (node (lf 166029410254886) (lf 139103053652125) (lf 10940039198) (lf 166029410254886))) (node (node (lf 96217938911367) (lf 136902151184567) (lf 134706483716307) (lf 12885639232)) (node (lf 1269787) (lf 127008023044231) (lf 3383707) (lf 15436914790)) (node (lf 1417385) (lf 972895731106496662) (lf 3539313) (lf 1417385)) (node (lf 106114751783085) (lf 123709958095064) (lf 136350046027806) (lf 106114751783085))) (node (node (lf 14161240211) (lf 102816351084699) (lf 139104933028021) (lf 15033983072)) (node (lf 121506840682651) (lf 122609439662223) (lf 3359023) (lf 16912449642)) (node (lf 100617059360903) (lf 136903762043081) (lf 102264782405656) (lf 100617059360903)) (node (lf 102816485367955) (lf 131407143526599) (lf 15436374118) (lf 102816485367955)))) (node (node (node (lf 1597575) (lf 31339772698647) (lf 136904835670185) (lf 13087719478)) (node (lf 118208171548823) (lf 12953452704) (lf 1024107) (lf 136353267253326)) (node (lf 999887088878043286) (lf 1089987672217763986) (lf 3522881) (lf 999887088878043286)) (node (lf 102816082665643) (lf 53332555816989) (lf 10469531676) (lf 102816082665643))) (node (node (lf 1138699) (lf 35737953558553) (lf 16040714415) (lf 12482986042)) (node (lf 7896026205551422750854) (lf 1876181) (lf 1958111) (lf 868442)) (node (lf 319523) (lf 1540279456911474710) (lf 3244381) (lf 319523)) (node (lf 97318524510375) (lf 15101321423) (lf 105563719991326) (lf 97318524510375))) (node (node (lf 927828394254614662) (lf 106115288703129) (lf 134156727894226) (lf 126456722931776)) (node (lf 50029859676187) (lf 14564270279) (lf 3522841) (lf 16242221170)) (node (lf 1876141) (lf 53332287348821) (lf 3375481) (lf 1876141)) (node (lf 132504104607919) (lf 1089996469384528034) (lf 12215148598) (lf 132504104607919))) (node (node (lf 954862087250813074) (lf 102816283967642) (lf 9298276040562678857908) (lf 868419)) (node (lf 990879889489035404) (lf 1071970524325265550) (lf 3522863) (lf 136355683172466)) (node (lf 6715398561535624495238) (lf 123709622493337) (lf 117657945423896) (lf 6715398561535624495238)) (node (lf 133602945163411) (lf 1071984270166999238) (lf 16241680498) (lf 133602945163411)))) (node (node (node (lf 1335443) (lf 1396146124410372118) (lf 9150666052578913616040) (lf 123157516910646)) (node (lf 100615985488019) (lf 1630403) (lf 942171) (lf 14362124374)) (node (lf 88521357631641) (lf 7852433429) (lf 3227973) (lf 88521357631641)) (node (lf 783720904639398026) (lf 68725987057741) (lf 10469720092) (lf 783720904639398026))) (node (node (lf 13624270987) (lf 66524816023593) (lf 132507057856689) (lf 131953878499386)) (node (lf 119307817394327) (lf 12027736546106338197510) (lf 3227907) (lf 16912449626)) (node (lf 1400995) (lf 119311441748119) (lf 3490145) (lf 1400995)) (node (lf 96218744414351) (lf 14966972575) (lf 10603937822) (lf 96218744414351))) (node (node (lf 10134659219) (lf 136902151184553) (lf 133605831098546) (lf 136352327729216)) (node (lf 50031738740763) (lf 58829979639883) (lf 3490079) (lf 16913309820)) (node (lf 30239724199943) (lf 66526963769429) (lf 3187075) (lf 30239724199943)) (node (lf 1080961229026328744) (lf 1941733) (lf 13825761358) (lf 1080961229026328744))) (node (node (lf 47830836387863) (lf 68723839311925) (lf 1693419988130136120) (lf 16643981379)) (node (lf 157232243359766) (lf 7584096335) (lf 3473719) (lf 157232243359766)) (node (lf 3825541159) (lf 136903761928345) (lf 126454038577176) (lf 3825541159)) (node (lf 8929061900174174208146) (lf 1071983720075411622) (lf 13087653934) (lf 8929061900174174208146)))) (node (node (node (lf 10134610055) (lf 828762948696850582) (lf 132507057627309) (lf 12214681654)) (node (lf 118208171532423) (lf 1459221260487196738) (lf 745531) (lf 131955757547606)) (node (lf 123708011454623) (lf 14832836821) (lf 3211591) (lf 123708011454623)) (node (lf 15906218155) (lf 139103322218709) (lf 131951865233436) (lf 15906218155))) (node (node (lf 112161729912970) (lf 101717107974297) (lf 132507124957360) (lf 12885450816)) (node (lf 7969822190145161576596) (lf 118210990497927) (lf 3449251) (lf 131956428636256)) (node (lf 10773348927599370633250) (lf 118211661586583) (lf 3285391) (lf 10773348927599370633250)) (node (lf 1071953480082866342) (lf 123710025212121) (lf 126454441230366) (lf 1071953480082866342))) (node (node (lf 10403111059) (lf 9150449853405433594024) (lf 136905641320629) (lf 14362001475)) (node (lf 102815008776339) (lf 15906480331) (lf 3260709) (lf 136354877866086)) (node (lf 127005338443943) (lf 119311441764505) (lf 86871619387416) (lf 127005338443943)) (node (lf 63225878470707) (lf 1612345848116068390) (lf 1335386) (lf 63225878470707))) (node (node (lf 30238650327047) (lf 95509714816837451367415836) (lf 136905641238713) (lf 13825163342)) (node (lf 88521357615247) (lf 925793) (lf 3309881) (lf 88521357615247)) (node (lf 15637749927) (lf 9150593986187708924056) (lf 136349643374616) (lf 15637749927)) (node (lf 12416622771) (lf 132506789404873) (lf 123156980039726) (lf 12416622771))))) (node (node (node (node (lf 1138823) (lf 16443154581) (lf 136905372803273) (lf 136351119769646)) (node (lf 118207768879251) (lf 106115288670369) (lf 136905573990584) (lf 13825294414)) (node (lf 122606218076303) (lf 133605092925651) (lf 3440961) (lf 122606218076303)) (node (lf 1400875) (lf 53332555817045) (lf 95667980976156) (lf 1400875))) (node (node (lf 13356032135) (lf 1515577) (lf 16175194287) (lf 13087752250)) (node (lf 7896026205551489900690) (lf 1745097) (lf 16980541660) (lf 827482)) (node (lf 1008894837821505688) (lf 16443416725) (lf 3424599) (lf 1008894837821505688)) (node (lf 20267261994) (lf 1008927826794610844) (lf 95668115193886) (lf 20267261994))) (node (node (lf 113810124955783) (lf 101717107875993) (lf 134706483716275) (lf 123158187999296)) (node (lf 17044376608787) (lf 8486466157489772093634) (lf 3211529) (lf 1876074)) (node (lf 1482921) (lf 999917878962077846) (lf 3309941) (lf 1482921)) (node (lf 132503030849709) (lf 123709958095008) (lf 138549069316126) (lf 132503030849709))) (node (node (lf 14161436819) (lf 12550815914) (lf 9298276040563618513076) (lf 1597541)) (node (lf 121506572230805) (lf 131405532684431) (lf 3440943) (lf 133057014022256)) (node (lf 127005875364007) (lf 119311441666201) (lf 105563317338136) (lf 127005875364007)) (node (lf 133603213615283) (lf 131407143526567) (lf 1335402) (lf 133603213615283)))) (node (node (node (lf 1204363) (lf 1396146674501828646) (lf 9150666052579048063176) (lf 113261912113206)) (node (lf 100615582834823) (lf 106115221553312) (lf 1024091) (lf 138552290541646)) (node (lf 999887088878043278) (lf 5973385299) (lf 3547567) (lf 999887088878043278)) (node (lf 96218878664843) (lf 68725718605853) (lf 13087506460) (lf 96218878664843))) (node (node (lf 10403029131) (lf 66524816023607) (lf 1080995317645164718) (lf 123157785346106)) (node (lf 1253401) (lf 1026937276964864194) (lf 1949918) (lf 16107044954)) (node (lf 352291) (lf 1540279456911376406) (lf 3318163) (lf 352291)) (node (lf 97318524510351) (lf 15101321375) (lf 13087522846) (lf 97318524510351))) (node (node (lf 927837190347636870) (lf 136902151184565) (lf 134156727894194) (lf 12885770304)) (node (lf 50031738724379) (lf 15638012103) (lf 3359007) (lf 16643981413)) (node (lf 1876149) (lf 66526963769431) (lf 3424633) (lf 1876149)) (node (lf 132504104607917) (lf 958565) (lf 12483584058) (lf 132504104607917))) (node (node (lf 954862087519248530) (lf 102816283967642) (lf 2039929) (lf 1597546)) (node (lf 1302559) (lf 1071978770998050958) (lf 3326259) (lf 138554706460786)) (node (lf 8486285992611741450374) (lf 136903762026649) (lf 10201284632) (lf 8486285992611741450374)) (node (lf 133603213598867) (lf 1071984270166999206) (lf 16643981347) (lf 133603213598867)))) (node (node (node (lf 1597587) (lf 101717107957927) (lf 1941613) (lf 12214640694)) (node (lf 118208171532435) (lf 1663171) (lf 942139) (lf 15369683030)) (node (lf 106113677910173) (lf 14564368595) (lf 3293509) (lf 106113677910173)) (node (lf 4094009387) (lf 53332555702301) (lf 123155772080156) (lf 4094009387))) (node (node (lf 11476885643) (lf 66524816023577) (lf 132507124990184) (lf 133053390143546)) (node (lf 119309428072601) (lf 118211393167559) (lf 3293443) (lf 15369764960)) (node (lf 1466531) (lf 122610110881991) (lf 3514795) (lf 1466531)) (node (lf 131403384971431) (lf 1008928926440472734) (lf 123155906297886) (lf 131403384971431))) (node (node (lf 10403094675) (lf 136902151184537) (lf 2007157) (lf 138551351017536)) (node (lf 102815008792731) (lf 112163810721930) (lf 3522847) (lf 15435907174)) (node (lf 56628540203047) (lf 66526963769369) (lf 3219847) (lf 56628540203047)) (node (lf 1080969475564880044) (lf 2007269) (lf 14362001443) (lf 1080969475564880044))) (node (node (lf 47832447000599) (lf 35738221912093) (lf 13872496542763149099064) (lf 16644595832)) (node (lf 19193389082) (lf 794703) (lf 3506487) (lf 19193389082)) (node (lf 466985) (lf 9150593986187843240136) (lf 10201415704) (lf 466985)) (node (lf 3557187605) (lf 1908841) (lf 113261375242286) (lf 3557187605)))) (node (node (node (lf 11208351879) (lf 101167352135846) (lf 139104127393965) (lf 131953610063926)) (node (lf 118209782210711) (lf 1646787) (lf 2072701) (lf 133055269191766)) (node (lf 106113677893785) (lf 16443449557) (lf 3227975) (lf 106113677893785)) (node (lf 15906250925) (lf 139103322218701) (lf 133051376877596) (lf 15906250925))) (node (node (lf 96217938911371) (lf 136901614297269) (lf 132506990739632) (lf 13087801408)) (node (lf 972878684850667668) (lf 127008023109831) (lf 3482023) (lf 133055940280416)) (node (lf 1384611) (lf 122609976533143) (lf 3441009) (lf 1384611)) (node (lf 1071953480082866318) (lf 123710025212065) (lf 10604068894) (lf 1071953480082866318))) (node (node (lf 12013723795) (lf 9150418326558640242840) (lf 139104664576213) (lf 14362894422)) (node (lf 102815008776331) (lf 15906611405) (lf 3309861) (lf 16107044970)) (node (lf 100616656707719) (lf 123709622509769) (lf 10939990040) (lf 100616656707719)) (node (lf 92487031319405306755432466) (lf 131407277777123) (lf 15033720928) (lf 92487031319405306755432466))) (node (node (lf 47830836371463) (lf 1581121) (lf 136905641107641) (lf 123159127523406)) (node (lf 122606352326811) (lf 1728595) (lf 3277117) (lf 122606352326811)) (node (lf 12416589993) (lf 6241869907) (lf 138548666662936) (lf 12416589993)) (node (lf 12148170901) (lf 132506789404841) (lf 15369355310) (lf 12148170901))))) (node (node (node (node (lf 1204359) (lf 1499191) (lf 136905372803241) (lf 105565330604086)) (node (lf 87421443301511) (lf 12953518256) (lf 136904768684216) (lf 131955220676686)) (node (lf 122606218043535) (lf 133605092909203) (lf 3473729) (lf 122606218043535)) (node (lf 58827831894059) (lf 53332555817037) (lf 100066027552796) (lf 58827831894059))) (node (node (lf 891803995751956615) (lf 35737953558581) (lf 16040911055) (lf 113262180548666)) (node (lf 7896026202252887867526) (lf 1745101) (lf 16980476124) (lf 1876058)) (node (lf 1008911880453079196) (lf 1761367) (lf 3490135) (lf 1008911880453079196)) (node (lf 20267261990) (lf 1135028616360984732) (lf 100066161770526) (lf 20267261990))) (node (node (lf 113811198697607) (lf 136901614297257) (lf 134706483585203) (lf 12885729344)) (node (lf 17044376608779) (lf 8486430125394151096454) (lf 3178773) (lf 16108003440)) (node (lf 1876137) (lf 999917328870719638) (lf 3342709) (lf 1876137)) (node (lf 106114751783081) (lf 123709958062240) (lf 11678277678) (lf 106114751783081))) (node (node (lf 10182981059645553156114) (lf 12550815898) (lf 9150688575524852891828) (lf 1876163)) (node (lf 990879889489084564) (lf 1071978770998051014) (lf 3457327) (lf 136355548954736)) (node (lf 127005338427527) (lf 136903762043033) (lf 13087473688) (lf 127005338427527)) (node (lf 102816619585683) (lf 127008828350631) (lf 16107462768) (lf 102816619585683)))) (node (node (node (lf 1335435) (lf 1396146674501828630) (lf 8855486620552901755048) (lf 117659958689846)) (node (lf 118207768879239) (lf 581699) (lf 1024059) (lf 14362034262)) (node (lf 999887088878010510) (lf 6241820755) (lf 3178821) (lf 999887088878010510)) (node (lf 102815948431499) (lf 68725987057749) (lf 113260167282716) (lf 102815948431499))) (node (node (lf 10403045515) (lf 66524279136281) (lf 202317723697256) (lf 15369453626)) (node (lf 10330573028832560988180) (lf 1630279) (lf 3162371) (lf 16241279066)) (node (lf 417827) (lf 1540278906820018198) (lf 3375457) (lf 417827)) (node (lf 131403519221931) (lf 14967038159) (lf 113260301500446) (lf 131403519221931))) (node (node (lf 3422724115) (lf 136901614280857) (lf 134156727763122) (lf 131954281152576)) (node (lf 50029859659795) (lf 15638143177) (lf 3440927) (lf 16644874360)) (node (lf 1026919682631073954) (lf 53332287348761) (lf 3449251) (lf 1026919682631073954)) (node (lf 132504104607913) (lf 1876195) (lf 1597603) (lf 132504104607913))) (node (node (lf 1237015) (lf 35738222026781) (lf 1693419988130267224) (lf 16107724912)) (node (lf 157232243359766) (lf 1071978770998018190) (lf 3359031) (lf 138555109113976)) (node (lf 8486322021408760414342) (lf 136904298930377) (lf 123155503644696) (lf 8486322021408760414342)) (node (lf 6863008549520194945170) (lf 1044962122311188646) (lf 16644333688) (lf 6863008549520194945170)))) (node (node (node (lf 873787397950750854) (lf 101717107957911) (lf 139104396091597) (lf 15369420854)) (node (lf 118209782145171) (lf 1728707) (lf 876635) (lf 126458199326806)) (node (lf 106113677910169) (lf 14832804051) (lf 3342661) (lf 106113677910169)) (node (lf 11879686315) (lf 68725987057693) (lf 10469810204) (lf 11879686315))) (node (node (lf 13624369291) (lf 94300641405253634983526424) (lf 1085498367919587504) (lf 136351925076026)) (node (lf 828750302635278484) (lf 113812943986823) (lf 3326211) (lf 126458870415456)) (node (lf 1859747) (lf 122609976631495) (lf 3539297) (lf 1859747)) (node (lf 131403384971407) (lf 1843297) (lf 10604027934) (lf 131403384971407))) (node (node (lf 12013707411) (lf 136901614182553) (lf 112434676543674628493180980) (lf 13825065027)) (node (lf 102814874558611) (lf 761933) (lf 3178789) (lf 131956831289446)) (node (lf 100617059377319) (lf 123709622509781) (lf 3383707) (lf 100617059377319)) (node (lf 1080969475564880040) (lf 1892455) (lf 14362632278) (lf 1080969475564880040))) (node (node (lf 30238650327059) (lf 68723839311917) (lf 1693419987324829752) (lf 16913031292)) (node (lf 19193389078) (lf 925775) (lf 3522871) (lf 19193389078)) (node (lf 11879653543) (lf 8265118743802991411352) (lf 131951596797976) (lf 11879653543)) (node (lf 7852171315) (lf 66528037642343) (lf 117659421818926) (lf 7852171315)))) (node (node (node (lf 13355835527) (lf 101167352135830) (lf 1080994217999302828) (lf 133053121708086)) (node (lf 118209782145159) (lf 1679555) (lf 139104664527069) (lf 136353804124246)) (node (lf 123705863938201) (lf 14564368533) (lf 3440975) (lf 123705863938201)) (node (lf 1433647) (lf 139103322218653) (lf 136349911810076) (lf 1433647))) (node (node (lf 113810124955787) (lf 106115288719529) (lf 1990771) (lf 113262583201856)) (node (lf 972878685320454294) (lf 118211393151111) (lf 3514795) (lf 136354475212896)) (node (lf 1417379) (lf 999917878962176198) (lf 3457393) (lf 1417379)) (node (lf 1071953480082833550) (lf 123710025179297) (lf 131951999451166) (lf 1071953480082833550))) (node (node (lf 14161207443) (lf 9150449853405299277976) (lf 139104664576181) (lf 737347)) (node (lf 711654513434574986) (lf 1695823) (lf 3326245) (lf 16241279082)) (node (lf 127005875314855) (lf 136904298930391) (lf 95667712540696) (lf 127005875314855)) (node (lf 102816619602099) (lf 128108608643271) (lf 1335397) (lf 102816619602099))) (node (node (lf 47832447049751) (lf 175926223011896) (lf 136904835801273) (lf 13825253454)) (node (lf 122606352326807) (lf 50033618231379) (lf 3309885) (lf 122606352326807)) (node (lf 15637815465) (lf 6241869851) (lf 86871887822876) (lf 15637815465)) (node (lf 16443154611) (lf 136904835915977) (lf 11677810734) (lf 16443154611))))) (node (node (node (node (lf 1335431) (lf 31339772796967) (lf 132506789159081) (lf 12214362166)) (node (lf 100615985504407) (lf 12953518240) (lf 1024115) (lf 133054732320846)) (node (lf 720663361889681550) (lf 963886882651390098) (lf 3506497) (lf 720663361889681550)) (node (lf 90068884532266470469812234) (lf 68725987057755) (lf 102265050841116) (lf 90068884532266470469812234))) (node (node (lf 145138219417606) (lf 35737953558569) (lf 16040911023) (lf 117660227125306)) (node (lf 7896026205551489900678) (lf 1876173) (lf 139104597410012) (lf 15435874394)) (node (lf 1008911880453079192) (lf 1540279456911474758) (lf 3539287) (lf 1008911880453079192)) (node (lf 166029410254886) (lf 15101321431) (lf 102265185058846) (lf 166029410254886))) (node (node (lf 113811198828687) (lf 136901614297241) (lf 133605898215603) (lf 15369502784)) (node (lf 32437673631771) (lf 8486466154191170060422) (lf 3424537) (lf 16241279077)) (node (lf 1482925) (lf 1777753) (lf 3252619) (lf 1482925)) (node (lf 132503030849705) (lf 1035953273856082082) (lf 12214255651) (lf 132503030849705))) (node (node (lf 99516071190675) (lf 12550750362) (lf 9298262528114529304756) (lf 15436636262)) (node (lf 990878240020267148) (lf 999912930287337614) (lf 3506479) (lf 138554572243056)) (node (lf 127005875298439) (lf 136904298930389) (lf 113259898847256) (lf 127005875298439)) (node (lf 133603213631667) (lf 131407143297191) (lf 16241279011) (lf 133603213631667)))) (node (node (node (lf 1597579) (lf 1396146674501730326) (lf 9150634525732254580904) (lf 12214550582)) (node (lf 118209782161559) (lf 680003) (lf 942187) (lf 123159664394326)) (node (lf 999886538786652302) (lf 5704933397) (lf 3195205) (lf 999886538786652302)) (node (lf 102816082649227) (lf 53332555767837) (lf 117658213859356) (lf 102816082649227))) (node (node (lf 11476787339) (lf 66524816023605) (lf 132507192107185) (lf 12483117114)) (node (lf 101715631349911) (lf 56630687948871) (lf 3195139) (lf 16643981402)) (node (lf 1368227) (lf 122610110882003) (lf 3440993) (lf 1368227)) (node (lf 97318524477583) (lf 14967038111) (lf 117658348077086) (lf 97318524477583))) (node (node (lf 5570453523) (lf 106115288604825) (lf 1099011914909499570) (lf 133053792796736)) (node (lf 50029859659787) (lf 127557845983430) (lf 3473695) (lf 16912449637)) (node (lf 1368103) (lf 66526426882073) (lf 3539321) (lf 1368103)) (node (lf 864788446912544936) (lf 1908965) (lf 13825064995) (lf 864788446912544936))) (node (node (lf 30238650343447) (lf 35738221977629) (lf 1693419988130267192) (lf 16241942642)) (node (lf 157232243359766) (lf 7583948877) (lf 3424567) (lf 157232243359766)) (node (lf 1384489) (lf 123709622395033) (lf 15369175064) (lf 1384489)) (node (lf 8929043885775664726162) (lf 1071984270166769830) (lf 16912769148) (lf 8929043885775664726162)))) (node (node (node (lf 581639) (lf 101717107859607) (lf 139104396091565) (lf 126456051843126)) (node (lf 100615985488007) (lf 1859779) (lf 876603) (lf 14362165334)) (node (lf 123705863954585) (lf 16443416787) (lf 3162439) (lf 123705863954585)) (node (lf 11611234445) (lf 105181121517887267174711324) (lf 10469851164) (lf 11611234445))) (node (node (lf 13624500363) (lf 106115288719541) (lf 132507124990128) (lf 138550948364346)) (node (lf 972865490711134356) (lf 127008023060679) (lf 3350935) (lf 15033253984)) (node (lf 368681) (lf 122609976631447) (lf 3457383) (lf 368681)) (node (lf 792729753094504590) (lf 193520556802136) (lf 15369224222) (lf 792729753094504590))) (node (node (lf 14161191059) (lf 7084382990303170461848) (lf 139104933028083) (lf 13826023502)) (node (lf 102814874558603) (lf 14832738507) (lf 3195173) (lf 133056342933606)) (node (lf 96218610196615) (lf 136903762043093) (lf 85772107743256) (lf 96218610196615)) (node (lf 1466419) (lf 57731273252903) (lf 737315) (lf 1466419))) (node (node (lf 47830836371475) (lf 68723839311901) (lf 136905641238745) (lf 117661569302606)) (node (lf 88521357615255) (lf 794701) (lf 3211577) (lf 88521357615255)) (node (lf 12416524455) (lf 9150562459341049888920) (lf 133051108442136) (lf 12416524455)) (node (lf 4094107701) (lf 136905372803303) (lf 11677679662) (lf 4094107701)))) (node (node (node (lf 11208417415) (lf 101167352037526) (lf 16175194343) (lf 136351656640566)) (node (lf 6715326495144419672198) (lf 1745091) (lf 139104597410012) (lf 138552827412566)) (node (lf 123708011454621) (lf 16443482325) (lf 3457359) (lf 123708011454621)) (node (lf 166029410254886) (lf 139103053717661) (lf 138548935098396) (lf 166029410254886))) (node (node (lf 113811198697611) (lf 106115288719513) (lf 64329148424243) (lf 117660629778496)) (node (lf 972878685320454292) (lf 127007486173319) (lf 3547567) (lf 138553498501216)) (node (lf 1482915) (lf 999917878962176150) (lf 3482023) (lf 1482915)) (node (lf 1071952929991475342) (lf 123709890961569) (lf 133051511095326) (lf 1071952929991475342))) (node (node (lf 12013756563) (lf 1531963) (lf 139104933028053) (lf 1597530)) (node (lf 1286173) (lf 183623744045126) (lf 3244331) (lf 16643981418)) (node (lf 127004935774343) (lf 123709622509721) (lf 100065759117336) (lf 127004935774343)) (node (lf 133602945179827) (lf 131407277777063) (lf 1876131) (lf 133602945179827))) (node (node (lf 87421443301523) (lf 21475369020) (lf 136905574121688) (lf 15369617486)) (node (lf 122606352326799) (lf 63228026216531) (lf 3350935) (lf 122606352326799)) (node (lf 15637881001) (lf 6107586587) (lf 10469269532) (lf 15637881001)) (node (lf 12416622741) (lf 136904835915945) (lf 131953073193006) (lf 12416622741))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1404377c5550995 0x138e2a684e28de3 0x9fa379c5550a01 0xd4c2ba46f58de2) (w 0x3c237bc6e50d72 0x12fc28446f981a2 0x141a37dc2810a13 0x1bf62688281097a)) (q (w 0x152a37fc0c104c9 0x1c0e28187018a9a 0x14ea382c28108de 0xaaa29dc54b0a9a) (w 0x1554270436386c6 0x1c2637785488e0f 0x14be2a5854d0a5d 0x14b2385c3f508d9))) (q (q (w 0x1c3e07a870d8dde 0x14b2388c5550a91 0xbe436a47138aaa 0x1c5e17c85bc8e2b) (w 0x152c25c85030501 0x14da38cc4710a97 0x5dc10e45378976 0x1bcc270471b8442)) (q (w 0x1c4638884ec8de7 0x104238ec2bb05c9 0xb4175471f82f2 0x1c8e25f84d28e43) (w 0x304392c18304cd 0x132c27080f30346 0xbe435544cb8982 0x1c9e060826689c3)))) (q (q (q (w 0x1662394c1e704c5 0x133a395c6ab0712 0x18c2396c4e50a7e 0x2341a1472f85f2) (w 0x125424b86288e63 0x1cd606880f28e67 0x1cde09981eb0029 0x82a39cc09b021d)) (q (w 0x804234473b8456 0x1cfe39680f28e7b 0x1bfc0794741834e 0x1d0e27284bb099e) (w 0x7b23a2c06f01e9 0x66425041ed83f2 0x1d2622b844c8e8f 0x1bc613f86f101e9))) (q (q (w 0xf123a5c2490299 0x224086474d86de 0x196c2ea80148e9f 0x14c629985308ea3) (w 0x14fc28f47538a0e 0x14fe0e6828a8a3f 0x18da25cc4b909dd 0x5231bc6290916)) (q (w 0x35c2ecc65f0bb2 0x523aac62901aa 0x522edc5db0cc2 0x14522e5c6230b96) (w 0x188e26e8299096e 0x1d5e1cd83990555 0x1d66252819b0511 0xd8a3a5c24f0e95))))) (q (q (q (q (w 0x12ec272435986b2 0x139628281a506c7 0xf44282c3d30941 0x177e2ef80148eb7) (w 0x11c23aec55509d9 0x1d74280475f8e06 0x83c25e84f28ec3 0xf4c24f476389a2)) (q (w 0x1534291476587a2 0xcac3b4c4cd0ecf 0x1db62aa85208ed7 0x12e4266476f8a92) (w 0x1dce25f85268ee3 0x172630485c90029 0xa2225fc4bf09d1 0x8ac34e44e98382))) (q (q (w 0x187a3bac63f0c1a 0x1dde308860d0696 0x5323bcc4bd09a1 0x8ac35e477b82f2) (w 0x135a3bec6110c86 0x135e09c84f70aa6 0x139a27bc76b01dd 0x12f626881a5097a)) (q (w 0x134634985d50299 0x1756098813304c5 0x17562ea875b0e95 0x17be36885ef0299) (w 0x1d2e124824f0baa 0x12de09c84b709b9 0xcaa26ec02d037d 0x115c241477f8a42)))) (q (q (q (w 0x1e0e1d384aa8f03 0x1e16142819504c5 0x12141e984590ef5 0x112a3bdc12f0906) (w 0x1e261e6878787a6 0x1e2e132803304c5 0x176a3a9c75304fd 0x8823c6c5f9031e)) (q (w 0x17623c7c12f0266 0xd123c8c0db01b2 0x43a3c9c291052a 0x12aa3cac0470762) (w 0x72414247978852 0x1e6e22b844a8f33 0x3b23cec3a90955 0x115c23f40ed8ee2))) (q (q (w 0x5641fd83ee8f3f 0x13d43b9832a8f43 0x138e27184ee8ee7 0xa1a277c1cb0511) (w 0x1e9611f87a38242 0x3d2163c291058d 0x1264354476b8ed6 0xfba399c7330c5e)) (q (w 0xfc23d3c163084e 0xf623d4c291052e 0x1bf407a43d987ea 0x135e26b82348f57) (w 0x12a40c784dd04cd 0x17142f8801489bb 0x1e4c3c780148b8b 0xc84071806a8be3)))))) (q (q (q (q (q (w 0x174400a405380a6 0x7ec03543218cae 0x164c06486a08ba3 0xf341e984488f1f) (w 0x69439680f48f5b 0x5ae097816a8f5f 0x98a3d8c1790871 0xf4c24047b383ba)) (q (w 0x79410e47b5879e 0xb3421c47b78102 0x12ee25d853c8f73 0x164c35f838b0d41) (w 0x5040a3825a8717 0x130428082808a7b 0x183c0a986a68f77 0x1efe17c86988f7b))) (q (q (w 0x9923e0c02105d9 0x138c0d347c383f2 0x12b62a884ac8f8b 0x135609c800109aa) (w 0x69a3e3c35308e1 0xc7403547c9830a 0x68c379827e8f97 0x1304276820c8f9b)) (q (w 0x1f3e01182ec8983 0x1c46107871108e9 0x13b23e7c7cf037d 0x1f4610687bb8f76) (w 0x1f4e114822b0af1 0x11c23eac1cd0509 0x8b43e347d7845a 0x1f6617a86b88f8f)))) (q (q (q (w 0x1a123edc22b0501 0x114c251468585f2 0x1f7e17c85748fbb 0x18ee31d822b0ce5) (w 0x11923f0c6850cf5 0x1d8410647e38636 0x1bc076820c8ec3 0xe043ee40ed845a)) (q (w 0x1f9e0ba81ba8fcb 0x1b8a3f4c23d0509 0xc7c25247eb85f2 0x1fbe039856c8fdb) (w 0x19423f8c3f308e9 0xbd432647f3845a 0x1c76212871c8feb 0x1fde00f80230689))) (q (q (w 0xb9a3fcc3190555 0x103a3fdc01b0046 0x1ff6219843702fa 0x1ffe1aa835b0555) (w 0xaaa400c4210955 0x50412e480386da 0x201e1a78470900b 0x74e0ea814103a5)) (q (w 0x10320eac1f904ad 0x202623f848302fe 0x68a405c17d0909 0x5dc0b5480d86c6) (w 0x2046110880f843a 0x156e2b2855b0029 0x50c0a381d10511 0x4256850c9027))))) (q (q (q (q (w 0x109c1e344ad8532 0x4ee09d80148a1b 0xa24143817b04b5 0x205e17a86aa902b) (w 0x9aa40cc1e70441 0x8f4143481b83ce 0x188e3118138903b 0xf1a3e2c7c50421)) (q (w 0x1d4c1db43c7879a 0x1cc61ac87308ea7 0x120a40fc31f0891 0xca2410c47f02fe) (w 0xeda411c0f10ed2 0x209e07888258e1a 0x1142414c07101e1 0x1dc407a482b83ce))) (q (q (w 0x1114232482d841a 0x1d7c13e482f83fa 0x1d7e1fb843884fb 0xaaa418c11b050d) (w 0x200a1b4c36f06d2 0x7f4131436f86ce 0x20ce06380f09007 0x20d61d682bb0689)) (q (w 0x10a43f3c7e7037d 0x1c8601a8720906f 0x17e241cc1e70895 0x147416f483b85e2) (w 0x83228ec5230a9a 0x1dc4106452383ae 0x3c41bf83288ee3 0x142c2aa84d30a42)))) (q (q (q (w 0x3d21bfc5350a5a 0x13da269c3290ed2 0x145414c452180fa 0xba625482e88a2b) (w 0x87a2aac5550efd 0x13b23bfc15b0486 0x1492276c3b70e26 0x142c27a45258a66)) (q (w 0xcf4010833e89eb 0x1c4e04280b68a67 0xcf241ec4f50421 0x3ca41fc533058a) (w 0x7c0b548418e1a 0x3c2421c21b043a 0xb6c1e0484580fa 0x144c2958542908f))) (q (q (w 0xca22a1c29908aa 0x8f410d48498ece 0xfac0bb84849097 0x144414c484d87fe) (w 0xfa438f83f08a23 0x213e22b849e8e3f 0x17fa428c1790819 0xde22f9c5f31076)) (q (w 0x17fe19e8345011e 0x11a2289c5130531 0x20ee224845103fa 0x832429c4570941) (w 0x34c132485580fa 0x21660bf828490af 0xa0242dc2bb0679 0x7c10d485d8452))))))) (q (q (q (q (q (q (w 0x904241485f843a 0x174602a85d090c3 0x7c21e3c135078d 0x4bc0b441f18266) (w 0xc1e14a830682d3 0x119a232c3d308c9 0x4d41e4446787a6 0xb0e14882c28793)) (q (w 0xc220f7c13303dd 0x4c40c84309852a 0x5b6097816c8323 0x118a162c2910589) (w 0xf4c39e446387a6 0x11a61e984688e7b 0x1072149c29305a5 0xf3c20542d387a2))) (q (q (w 0x10361e7840c8817 0x103a208c3cf0821 0x4cc0f6440f879e 0x10761d6871c83db) (w 0x143238ec3d30fc5 0xf4c417450d826a 0xf2e1e584548fc7 0x76a095c12b030d)) (q (w 0xa34158412d825a 0x76e045877e830f 0x2158c3a90789 0x12d400044558966) (w 0x12be25780008967 0x4e2000c4b10001 0x136c09c44b189b2 0xa6628782988273)))) (q (q (q (w 0x132225ac54d098d 0x154428b44c78a16 0x12be2a984ae8993 0x146a14cc5530531) (w 0x151c00044d98a8e 0x136e2a385108003 0x1152258c5390961 0x14ac28944558a56)) (q (w 0x13ae27f84ea8a17 0x52259c4ff0965 0x4fc00a412f825e 0x4d609a8014827f) (w 0x52098c1310029 0x4f400a41338266 0x13fe2ee8014827b 0x52287c5a10029))) (q (q (w 0x17a400a45118bc2 0x145e2f280148a27 0x5228dc5810029 0x178c00a452b8bda) (w 0x1e003814c802b 0x532006c00d0299 0x17340a640118022 0x14e633285de829b)) (q (w 0xf222a3c297078d 0xf3428643c9879a 0x153618b87e28a1b 0x13fa09ac2970269) (w 0x19940a644ff8cc6 0x143e2d5850e829b 0x144a288c6670a21 0x19b428b45138cde))))) (q (q (q (q (w 0x146e2c5851a8a2f 0x52295c6730a55 0x18c22540158cd6 0x3400381328aa3) (w 0x11242a883068aa7 0x160616d84368aa3 0x6422c5c06f1059 0x17440845a18066)) (q (w 0xcc06e45cd800a 0x177e06e82648bbb 0x21122f0c07101e9 0x10543fe45e38192) (w 0x17a618a881e8bcb 0x17b6225831708a1 0xa4a332c07d1059 0xc617682e50062))) (q (q (w 0x12aa172c4250955 0x1dc259466f87c2 0xc1a03bc0f500f6 0xbc0c8477f80ba) (w 0x140437780f28fc7 0xa0438184748ffb 0x207e20f84aa8e07 0x3400880070b89)) (q (w 0x17f624a85fc905f 0x206410e815d04b9 0x7a4048821c90c7 0x13341a7884890cb) (w 0x219e03e87aa9093 0x9922fec5fd0bed 0x1c4411486983ce 0x21b6182834490d7)))) (q (q (q (w 0x2122437c76901dd 0x1cc194484980e2 0x21ce00d812e90e3 0x134e1a7807109a5) (w 0x21d62a487dd08e1 0x128a27bc2af09ed 0x8f40e8487788be 0x173603185cc90f3)) (q (w 0x20ba43dc01d0689 0x22419f45fb8bf6 0xe84155482f875e 0xfe41f4439f873e) (w 0x112243ec2b7083e 0x112a43fc45b0606 0x14a41cb488188ba 0xadc19e439789b6))) (q (q (w 0xfc416583ea89b7 0x220e38783b68a53 0xd0a442c07d01e9 0x35c13348878582) (w 0x222e02f821c9113 0xb3a193c2af064d 0x86a446c3f9056e 0x144035488f83ce)) (q (w 0x221a028c0bd017e 0xae41a148918132 0x225612082849127 0xfac1f4802302d1) (w 0x87c0fc81f0912f 0x88c14048998442 0x227620182aa9137 0xd5e1b083570555)))))) (q (q (q (q (q (w 0xaaa44fc09d110d 0xa2a450c37106d6 0x94c24248a384a6 0x229e23084a2914b) (w 0x98c133805f03dd 0x22ae0f282209153 0xfa2456c1dd04c9 0xbfc19343338666)) (q (w 0x1bee37d8534864f 0xeda457c06f01e1 0x78c22646fb8df6 0x105c25048b188b2) (w 0x22d60f388429167 0x103245bc1f904c5 0xaec1f448b982fa 0xd3443848bb884a))) (q (q (w 0x21de43b82aa90e3 0x1de07980c500ed 0xeda420c841076d 0xa6428c48bd8a5e) (w 0x146615183a28533 0xcfa45fc241050d 0xcfa460c305012a 0xa941b948c3860a)) (q (w 0xacc01848c58542 0xc4c18448c78542 0xffc12a84849193 0x233615282d29197) (w 0xca2467c7090f8d 0x1cdc13242ff85fe 0x234e048810891a3 0xf141e1836d0ead)))) (q (q (q (w 0x235622e84a286db 0x119a46bc19b0941 0x742233c4810636 0x4ba46cc143028e) (w 0xf1a46dc01f00ba 0x182a1e3c1bd02ca 0xaf41a148dd85e6 0x238624a861891bf)) (q (w 0x68a471c2f50c35 0x8cc30f48e58306 0x239e01981308467 0x3ca379c6f30345) (w 0x33c22a46f58dea 0x342e44455819a 0x23a600386150022 0x23ae18d83130891))) (q (q (w 0x6fa476c1c30375 0x12aa41bc83702da 0x1c43b548ef875a 0x23c60ac83ea8ed7) (w 0x1dfa479c04705d9 0x147419343138626 0x78c1314327855e 0x185630a88e88a3b)) (q (w 0x992474c249050d 0xfd438148f583d6 0x23de0cd84a48e07 0x98a47cc1590371) (w 0x68a47dc26700be 0x32407948fd897e 0xbb621482ec91ff 0x24062de82f90b65))))) (q (q (q (q (w 0x1c82481c14f0349 0x236c1a149058852 0x70c21b4907867a 0x242e0c188fc9213) (w 0xd0a486c4bf034d 0x16c09948c99192 0xb1616482c4921f 0x19ea488c345067e)) (q (w 0x12aa489c6b905ea 0x4bc0df49158846 0x5e40b449178262 0xfc20b4c3e907e2) (w 0x7c410e42bb8576 0x22640b5814302ee 0x246e16d83a29233 0x1b3248ec4a30942))) (q (q (w 0x22ec360491f8f6a 0xa12360c3cd079e 0xb2c1a148bb8396 0x741624921859a) (w 0x2262162c345067e 0x145a44cc9190036 0x2443a8491985f2 0x2c0524923812e)) (q (w 0x54c35a40a58006 0x1fc04285d8924b 0x24a620d84a4924f 0x10ca495c4571071) (w 0xbd4312492d8806 0x24c62458678925f 0x24ce373848b0d55 0x1afe35f848b0d41)))) (q (q (q (w 0x184249ac2f10c99 0x1f41944925924a 0x194c2458640926f 0x193417c86429273) (w 0x170c24585b08c9b 0x1c5638a86b49277 0x24f634c82f10ced 0x144a49fc6650b65)) (q (w 0x144e364800d000e 0x25060e281c1000d 0x18b400680070b95 0x214020810c8b97) (w 0x6dc213816c9287 0x4bc0dc49458376 0x53400680070262 0xc841788516928f))) (q (q (w 0x6e401688728a2f 0x442e548738376 0x252647d88728b97 0x99a4a3c011128d) (w 0x252e0c489499292 0x25362d585b7128e 0xc224a7c2f50b59 0x342874309862a)) (q (w 0x16dc00885b7000e 0x128418f846492a3 0x253c2de4953894a 0x5840458220929f) (w 0x2426211890892ab 0x1cf622585ed0e79 0x4c24abc4230371 0x108c0de818b0082)))))))) (q (q (q (q (q (q (q (w 0x18f20c5c1c312ae 0x2566321895785e6 0x11c2059c0b30219 0x84c12c48bd917a) (w 0x18fa4adc17703f2 0x6e24aec649055e 0xc1a4afc17b02ee 0x258e2268961862a)) (q (w 0x11924b2c3af0946 0x108c16947ed8fda 0x128c250819105b6 0x108c0c849678e8e) (w 0xc7c252819905a6 0x8824b4c967054a 0xbe4362496b80be 0x25b6179868a8d8b))) (q (q (w 0x18aa484c4171211 0x624133496f85e6 0x23761d888dc92e3 0x1a12231c7ed08c5) (w 0xe242cf468585e6 0x45c08647ed870e 0x2cc48349738756 0x4c411080230036)) (q (w 0x1e4c01980d904c2 0x1aaa059c087075e 0x2484207497585e2 0x18c6497863092ef) (w 0x10e2497c4270955 0x8c46449798842 0x10408747f78fee 0x25ee17986b69193)))) (q (q (q (w 0x19824bec2f30d41 0x25fe32b811905e6 0x1a0b0c1610441 0x1f624c0c24b04a2) (w 0x10ea3f0c7e10d0a 0x12c087498388f2 0x634133404b921e 0xd4c1788566930b)) (q (w 0x261c1798688930f 0xe561ca86b0930f 0x16424c3c9870ded 0x12921cac7ed072a) (w 0xbc13347ed8332 0x151a085c0db0216 0x1f2c05a4989883e 0x262e04287cb817a))) (q (q (w 0x128c25082db05a5 0x36403f8106931b 0x26461d88684931f 0xe924c9c2f50db5) (w 0xe2a1d2c2a10546 0x944145438b872a 0x26561708048872b 0x265e47a80610899)) (q (w 0x14ce19f8533013d 0x266600c801f0379 0xb34428499b8952 0x992428c4810906) (w 0x26760fe88030066 0x12a40cc819b0371 0x26861fa842c933f 0x268e2df84910b61))))) (q (q (q (q (w 0x10dc21d841f081d 0x269624a85ba881f 0x123c2df49a78b62 0x26ae17985ac9353) (w 0x11f40bf82cd0821 0x26b624c85a688fb 0x169e2d384990b61 0xb9a4d7c2a10821)) (q (w 0x12142e042e785d2 0x86a174c3470696 0xd3c2b049b18482 0xd3c2af46358c6a) (w 0xd3c29549b38c3e 0x90424249b58ab6 0xd2c1a7856c936f 0x15e41a686bc9373))) (q (q (w 0xd4c2b449b99372 0x25ac46949bb8d1e 0x26ec34e496b8122 0x17c43a849b99372) (w 0x26f60e082849377 0x26fe0de802f0371 0x25424e0c3690789 0x26ea4e1c1cd0396)) (q (w 0x26c39c80db01b2 0xec421488f2938b 0xa8414982ea91e7 0x34008801485d7) (w 0x94412586c31302 0x3a401580389303 0xa5c1e4402b81ca 0x39614b850c8073)))) (q (q (q (w 0xc4a074c29511b5 0x18418443138662 0xf2604d89228613 0x23a2286c3af0e71) (w 0xeb442d47398236 0x1e8620f87a090b7 0x23e22a9c0110aa5 0x109415d48db884e)) (q (w 0x58604e81608577 0x20ea398c0090e61 0x10a441b483b8f5a 0x231e1d688c6906f) (w 0x262a428c7b510a1 0x3941e348e98286 0x28c00280a6878f 0x29e0a685528147))) (q (q (w 0x23a22a9c1eb132d 0xebc4e248e9800a 0xf1e00483c691f3 0xa12491c19905a5) (w 0xd4149498b8a7a 0x172e31685ca932f 0x11a62f684690895 0xa12316c01910f5)) (q (w 0x27164a3887b846e 0x271e11e82370bf5 0x10d23f8c7010fe1 0x8824e4c3cf07a2) (w 0x10424e5c09103d2 0x1a22294c3eb0a52 0x222c46949cd85ea 0x17a42a8488b8122)))))) (q (q (q (q (q (w 0x273e089828691a7 0x2746022803f0a1d 0x1f0621480450f81 0x25040068011122d) (w 0x245e0e081c5029a 0x1d441e483af0f25 0x105c21b43c98012 0x274e18b833e9283)) (q (w 0x48a4eac05901b9 0x72c44a49d781c2 0x276e02c826493b3 0x1ecc4eec5a104c9) (w 0x5ac10c49df828e 0x1fa24f0c00500b2 0x23c10e49e3839a 0x279e0f3873c93cb))) (q (q (w 0x151a4f4c4170949 0x223c4f5c46902ba 0x101c21c49ed83ce 0x105c23188b2880f) (w 0x27be0cc826288c7 0x27c645a8175111d 0x98a0d5c1ab122d 0x4d24f9c1b70426)) (q (w 0xf34003800d0022 0x27de0ee80a693eb 0x344fcc011025d 0x6a414249fb829a) (w 0x12c427d49fd8f66 0x13ee0e282848963 0xfd423749ff84a2 0x2806214879c88df)))) (q (q (q (w 0x1c2a501c0450f9d 0x7c10e452f8a5e 0x872502c1e7111e 0x281e00f815b13ee) (w 0x15362a683090945 0xd143c982c90ff1 0xbbc28a4793867e 0x1fe61a782fe85df)) (q (w 0x26344a988cd08c9 0x39416083ee919b 0x38406e4a098a8e 0x283609182869417) (w 0x283e00d8019043d 0x87215ac2b505cd 0x66c4a94a1180b2 0x25410e4a13919a))) (q (q (w 0x285e0b1821a942b 0x26da198c3311055 0x87a233c40508ce 0xabc2d64a19813a) (w 0xd3c03987109437 0x10943ce4711845a 0x66421381908f3b 0x287e12b8482943b)) (q (w 0x15bc00680110ab5 0x522b7c56f000e 0x1b0c008800d000e 0x90c0aa821e9443) (w 0x28960c488fa9447 0x289e00880070261 0x90411e89f508d1 0x28ae1d686789453))))) (q (q (q (q (w 0x4400680070641 0x10c424043218cfe 0x31c2c8467f8942 0x28be0798735145b) (w 0x28c62e584971441 0x288233fc67f0509 0x442898a33891e 0x19fc1e9845708c2)) (q (w 0x19fe14281cb0faa 0x1a8251ac4570901 0x28b2168c67b05a2 0x107c44b4a2d81a2) (w 0x125c13185ca946f 0x440038a210262 0x105c0a6800d014e 0x19fc128824b07a2))) (q (q (w 0x13c41b187c89473 0x26040a981d90416 0x1e6c28982630b96 0x88c09981310a22) (w 0x5344fa82410c2a 0x144633f824b04a2 0x92c2888505000d 0x144651c867f04a2)) (q (w 0x28e428885050019 0x144633f824b04a2 0x28e428885050021 0x141633f82510496) (w 0x67428283f7146d 0x92c12889f50482 0x27244a345058cfe 0x14142fd81c90846)))) (q (q (q (w 0x141633f82510496 0x124e249848f0c5d 0x144603e806f0ad1 0x72c33f89830941) (w 0x1762282ca390a0a 0x1c28d85db0712 0x176a2b4c00d0022 0x172e0068011000e)) (q (w 0x32e06580d10af9 0x1832068c0c90b0d 0x1446288855f00e2 0x144a2bec6b30b95) (w 0x54c3d745138022 0x187c0a986d88b97 0x18560f188808bf7 0x20e041808d0261))) (q (q (w 0x7c4ce89db025d 0x7f4100821b043a 0x1f263d785b28c5f 0x1512406c80d099d) (w 0xf3c23f44eb89d6 0x84c0dc454587a6 0xa7c41d498184c6 0x1ca24c1c297052a)) (q (w 0x79c226499d831a 0x8a43b0885c946f 0x28e602d833e8ec3 0x1d3251dc0e50321) (w 0x51c4024a3d822e 0x5be0b78622900b 0x267a311c6fd1051 0x55c0de46fd82c6))))))) (q (q (q (q (q (q (w 0x1040428106947f 0xe441c68514820f 0x67e0a7819e871b 0xe4622885ed060d) (w 0x1bd2520c17502d9 0xaaa136c0c704da 0x290e20a86f5880e 0x128a522c4030871)) (q (w 0x9243d14a4788ae 0x292e39180f29493 0x16ba104c20901e9 0x1cf410e4a4d8a22) (w 0x1b4481821e8e7b 0x106444e490381ea 0x128220cc4370872 0xc543bf489d8402))) (q (q (w 0x77c22e844d043a 0x28d416688b88eff 0xb341cf48b98f02 0x293e3c08a35148e) (w 0x210a528c1df1101 0x294e12083f70392 0x295636f84890dd9 0x295e24584890d51)) (q (w 0x1ab249ac9350c79 0x296e2458a59890e 0x296c35884910dd5 0x296e39188848dd7) (w 0x33c066807b09a9 0xa0407980f50462 0x9d413885090e46 0xe1c1db87530a6a)))) (q (q (q (w 0x87c0c1819e819b 0x3d4060806d04ce 0x67e25f872301e6 0x99a138c18f1111) (w 0x73e0e78275832a 0x88226ac1891301 0x44003800d025e 0x39a3a9c9f7029a)) (q (w 0x39e0608267032e 0x1cb40d3419781e6 0x66413341a781ea 0x222602281bc8e5b) (w 0xcb23fec7fd0501 0x1aaa146c28d051e 0x2034442428f885a 0xd2417b85149303))) (q (q (w 0xe361c683b694bb 0x297e03e87711089 0x61a258c4b104f1 0xdec41142998532) (w 0x1ac424a86e086f7 0x203407a46e194ae 0x208e0eb8664901b 0x25b246ec8dd0b49)) (q (w 0x255a52bc5c30762 0x1140df4a618762 0x35c04585da94c7 0x29963db8265043a) (w 0x178a533c9c30e2d 0x1b942cc834b104a 0xedc38688fe94d3 0x1ddc2c2860f0e1b))))) (q (q (q (q (w 0x1a0617986808eef 0x209a535c2750509 0x77453348278192 0xbe41a586e494cf) (w 0xbdc25646e5876e 0xedc1a586ae94db 0x29c6070826494df 0x1ba2539c5090fb5)) (q (w 0x121c2df4a75890e 0xc64166837494ef 0x1b6a166c4830902 0x8cc2af437585e2) (w 0x1fcc2b142338fa6 0x1cc2ac44818fa6 0x1c3a3e9c3250a22 0xbcc498470f80e2))) (q (q (w 0x29e624385768fe7 0x289e0a6800d144d 0x3844538a4703dd 0x26043074a7b81aa) (w 0x1b7253ec5fd0b62 0x187253fc74708ae 0x232c3c086d70b96 0x125453f80a704aa)) (q (w 0x120a2e5c5fd0922 0x492126c461049a 0x187637083b114f6 0x9342e5807d11c1) (w 0x66400581908b97 0x1b5e52384a503de 0xba612a840905d1 0x29c0ca89410e2d)))) (q (q (q (w 0x172c2d5839f05d2 0x99c0c18a7d0dae 0xd1c12684a90eb6 0x124424a8a7e85d3) (w 0xec453d82e89197 0xba637083b1024a 0x24dc1db830d072d 0x1bbc3b3852d05ee)) (q (w 0x1a8c32e8885099a 0x1d6c2e54a7d8c1e 0x115c2a845cb84ce 0xa5c00981ef14ff) (w 0x7be1d686d7073e 0x229c1cf800f0321 0xdc41b581ef028e 0x1d6c1338a7d0b96))) (q (q (w 0x214a2e5c49b01be 0x151a48dca471236 0x2a062a88a7d87fe 0x187437085cb0249) (w 0x29a2e5c3b105d2 0x88c24284091196 0xedc29a85090502 0x93436b8381073e)) (q (w 0x229c0f7440984ce 0x10241b8836b073e 0x16c42d585b704ce 0x18742e581250762) (w 0x7be17486e10762 0xedc3278381148d 0x1bbc3b3852d05fe 0xbfe03e8885099a)))))) (q (q (q (q (q (w 0xdc62f183891049 0x16a430282ff0c81 0x1b841d882e903de 0x99c0c1898083df) (w 0x49430886e114f6 0xec42fe81ef0b66 0x12940cc819083df 0xba653882630f16)) (q (w 0xbfe008800d01b9 0x102624884950db9 0x4922dbc4910b7d 0xec40f782e985d2) (w 0x105c14741ef8dc2 0x1aaa147c4a50826 0x12740e782f9086e 0x12a40a0828f01c2))) (q (q (w 0x27dc20284e0839f 0x17f40cf8541039e 0x12141f984830f6a 0xa3e24886e2839f) (w 0x73c202c1e70811 0xd1c4d181cf848e 0x1aea24ec3b103ce 0x172e35085418922)) (q (w 0x7bc0f386e1093a 0x27dc0ba8978893b 0x1294251841708ee 0xedc17c83810d56) (w 0x10243da819f0a6a 0x17f40e780b1043e 0x172a0e7c1e7048e 0x1b8424e81cf03ce)))) (q (q (q (w 0xec40f389a303de 0x5e40a641cf83de 0x129409884850332 0x98c3c580b1114e) (w 0x87410d885f14e2 0x91c3db86e1039e 0x73e1d8812503de 0x1a6a0f7c48b0d3d)) (q (w 0xdac48d449d8922 0x124434d85e38f02 0x1a3230ec3ad0d1a 0x125434b464f83de) (w 0x73c1d686d78d1a 0x19041158664839f 0x1b762d886af0c1e 0x297c106837d09d9))) (q (q (w 0x1b8e03e834b0456 0x12c41b181930345 0x22141138225099e 0x1b2c2f586f10cca) (w 0x1864371c07d0dc6 0x126c2fe825f092a 0xa62412c0df03ae 0x5440a982fd05ee)) (q (w 0x1d9c10883290656 0x1f444284cd0972 0x18e432886050696 0x17f416e88250c8a) (w 0x1f941db429983ae 0x1c0429882fd88e2 0x8ac3ed85030a0e 0x16942e086398696))))) (q (q (q (q (w 0x1b7437082990b52 0xa661d881cf03ae 0x8c411782730271 0x492117c28104fe) (w 0x67a14cc3b10532 0x1aa20cfc5091136 0x1ba2247c6ad091e 0x76c00346458922)) (q (w 0x1b76204848e8d53 0xa6614c86e983ce 0x1f9627084910fd5 0x166430d838914d1) (w 0x1b841d882e88b33 0x8e43a942998532 0x18bc25042e98486 0xba6174821c8fd7))) (q (q (w 0x165a412c389104d 0x209e1a58825092a 0x146e412878b0a35 0x20428d878b0a1d) (w 0x27bc174806d0116 0x143e1a583b107a2 0x129422983811179 0x1254510451b8942)) (q (w 0x246e111851a9197 0xd2c413806d043a 0x25e624a86b6904f 0x190c308877d10cd) (w 0x15060f385408efb 0x66412182390af9 0x29c41318a65094a 0x1de447f45418a82)))) (q (q (q (w 0x1df42a0812494cb 0x1b8414c85b30d42 0x29b214cc1cf0762 0x3cc1db80cf06a2) (w 0x1e403a86ef0a62 0x1f6c3d585010a0e 0x1df647282628a83 0x1bbc07980cf0959)) (q (w 0xe141c1807900ea 0x1f6c2a087ab0a02 0x1a3c2e986910cb2 0x18343ba85af0c7e) (w 0x73c14c868d0d3a 0x1aa203ac3ad0762 0x3543a889ef0c5e 0x9943c584a50946))) (q (q (w 0x124434d81e714e2 0x7bc32d8693024a 0xeb41d882990d1a 0x1da4442407580ea) (w 0x33e4ee826280f3 0x2a020e7c6c90a25 0x9544108a3506d6 0xf4422b81e3014e)) (q (w 0xa6621b868483df 0x10de33c84950d05 0x1a82256c8530db9 0x4bc10d451392f2) (w 0x18be003800d0c1b 0x29c0f3872d12a5 0x1d92349c75b04ca 0xa9e15382a90746))))))))) (q (q (q (q (q (q (q (q (w 0x18f2354c1410d25 0xe1c35547698fea 0x12a414c46e78dce 0x1fd619185d08533) (w 0x692472c02d01b9 0x12fc39182810412 0x8ac2a042098a12 0x1d417984368a13)) (q (w 0xe5e351839680eb 0x140203ac0750a25 0x125436d44cb8996 0xa3c35545418d56) (w 0x289c17f826a851f 0x132e265828092f3 0x27761c9838f0a29 0xba2534c0c110d1))) (q (q (w 0x126431542e993ee 0x12343584a6d8d42 0x1cca246c6370932 0xec449d407580ea) (w 0x1abc11587aa8c6f 0x14561a4851494f7 0x9bc139817109ad 0x141c13f8281034a)) (q (w 0xa5c2a844d789ce 0x1e0422b8a4f06d6 0x126435645078f6a 0x3361a580cc9503) (w 0x87c4ee806d1105 0x88c118814f096e 0xa040d2826f04e6 0x1cfc0d1423184fe)))) (q (q (q (w 0x10d60ba84348e7f 0x28141c8878b0269 0x14541c6488383ce 0x197425b84b105ee) (w 0x9fc296868d0d46 0x1b1a1c6c6ef0a02 0x12c433186cf149e 0x1ed41c6848b0922)) (q (w 0x5c40c9822303ee 0x68c140827f0252 0x1bbc1b18501034a 0x183a0b8c0df099e) (w 0x9e21c6c68d00fa 0x7dc11a81370916 0x1f3209bc25f0996 0x13e427e81370e4a))) (q (q (w 0x1ec2e3860708aa 0x4de06080df00fa 0x124434f85070d35 0x3cc23581370916) (w 0x97c0b880f5071a 0x88c26541378156 0x123a09bc5fd026e 0x102412387b71106)) (q (w 0x4dc12387b71106 0x183c1c68a7a826f 0x1ebc10386e282e3 0x97c26588e100fa) (w 0x132a0fbc48b01be 0x7de0b881f70eea 0x88c3db88830db9 0x4dc2fe81f70996))))) (q (q (q (q (w 0x120c22f8050826f 0x1bbc47f41f7849a 0xa0403e85010b0a 0xd241db42078f56) (w 0x4e417b89dd0a16 0x9bc1398227096e 0x1bc43d585350273 0x1644307838d0412)) (q (w 0x8d635185d70cba 0x418081870659 0xa409584df09b2 0x64c13388fb01ba) (w 0xd8c14681a30306 0x4a40a98151092a 0x1bc43d784cf0a4e 0x3ac03e88850412))) (q (q (w 0x299426b400184be 0x184c2e385850257 0x17f405582350002 0x1a7a000c46b026e) (w 0x9fc11182770c3a 0x23fc37785010502 0x4dc000868d0b1e 0x1eac29681388003)) (q (w 0x221403e86ef0de2 0x173c33e858d0c16 0x1dda09cc6770caa 0x29720c9c5850712) (w 0x16741398371096e 0x1bc433886cb0bd6 0x1f41158227044a 0xe242844207840e)))) (q (q (q (w 0x1a442e9869d0b1e 0x5c40c982070cb2 0x609b81390002 0x12bc2618173004d) (w 0x132c06180c500f6 0x135c3bc80f301ea 0x1a8c2eb865d0b22 0x11ac2fe82050156)) (q (w 0x166c363812a804f 0x9c44184910bce 0x11ac2fe82050156 0x1a7a013c2470f6e) (w 0xedc245834703ee 0x9c346858f0712 0x17f40cf8535048e 0xd8c2808230804f))) (q (q (w 0x277403b84cf0dde 0x16443578a6f0696 0x17f435185d70cba 0x167c287882680ef) (w 0x16742cd80cd03ce 0x12442c485950afe 0x1b2c2f584d680f7 0x23fc1db87790696)) (q (w 0x2ac03b807b0712 0x17f40cf8535040a 0x1404285822e80ef 0xedc377835105ee) (w 0x1a742c7838911fe 0x196434885d30d1a 0x67c29a802700ee 0x4dc00083b30bfa)))))) (q (q (q (q (q (w 0x289a000c0eb00ea 0xfa2013c26313de 0xdea03bc2970522 0x78c067407b86fa) (w 0xdfc03d83b68187 0x281409a839080f7 0x27dc42140c583ce 0xc00280dc819b)) (q (w 0x4ae24e868c81d7 0x209bc0a712f1 0x7f4053400185e6 0x600087328273) (w 0x18320b8c0a70c5d 0x12a44a041738266 0x4e609c84a28327 0x10e20cfc3ad086d))) (q (q (w 0xbcc0cf41f787f6 0x77c4f240018002 0xd8c3be419f8472 0x81e41684cf03ae) (w 0x4c2104c07d110a 0x896131878b10be 0x16c2000c0010a25 0x8be33c82278762)) (q (w 0x295c245800105e6 0x105c4ba42318002 0x115c429896503de 0x934410802703d6) (w 0x214c52382db1142 0x197c3ad86dd08ae 0x8d431c86ae846b 0x8bc30785b10d1a)))) (q (q (q (w 0x22cc342422f8002 0x1d44c7896503de 0x1d642984570762 0x40c132872d03dd) (w 0x2694204885300ea 0x1b7a03ac001045e 0x8bc24a86970c72 0x1ccc00088dd00ea)) (q (w 0x59c09e40758462 0x1e2c067854701b2 0x260c40c873d04ca 0x59c09a410383ce) (w 0x3641c881ef8a8e 0x79c40c82650f16 0x44d380870dba 0x269a03ac0750e66))) (q (q (w 0x403a8087875e 0x1d6470860e8003 0x1282000c0010a25 0x2f2117c2630886) (w 0xd2c03d42318486 0x192c24a8640846b 0x842000c001048f 0x9e6131827783ae)) (q (w 0x289a13fc4950c95 0x73434242f7832a 0x124c54086328693 0x18a451785b086a3) (w 0x23340e680a686e3 0x3cc4d5437b8eb6 0x125c341437d8182 0x26321bfc2f30c4a))))) (q (q (q (q (w 0x12543574409828e 0x29c06744558dbe 0x30c247c1cd0396 0x25043a544938396) (w 0x126c2548493050a 0x125435344af8eb6 0x12bc34244b18da6 0x12be000837f0dba)) (q (w 0x2e225bc0a70721 0xdc205cc337065e 0x52c249437191fe 0x1b82261c249050a) (w 0x125c31544af895e 0x12be2578512892f 0x5c60a6801102e1 0x132e22e877f0945))) (q (q (w 0x33a26bc175043d 0x1d6c0e5848f03ba 0xdc42c3448f850a 0x7343f04371945e) (w 0x126439744d9850a 0x20c427785d489bf 0x269411344f98236 0x105c48d44fd8762)) (q (w 0x130c2498137050a 0x1d6c22a86dd0696 0x12bc1d884f90a0a 0xeb436b80010e66) (w 0x1502249c513095e 0x11744c644c385f2 0x130a283c14709f3 0x1b84249c5130926)))) (q (q (q (w 0x142e1d887168a13 0x89e1d885b7044d 0x143e41885e30fc9 0x1efc28582f90b31) (w 0xa140e6850f09c2 0x14241278831075a 0x143e28984af0002 0x24ca28ac24f0fa9)) (q (w 0x142428a857f85f2 0x143c35f850f0002 0x9943c580dc8a13 0x73411f82848a1f) (w 0x145600084930a12 0x87a26fc4df09c1 0x5d44db85898162 0x8fc142828702fa))) (q (q (w 0x191403682348b2b 0x220c0ba84e1043e 0x165426f87b7050a 0x124c11f83ad0a16) (w 0x12bc28a80010a12 0x12bc1d685150f7e 0x1aec447862a846b 0x6940a784910932)) (q (w 0x1a8447f84cf06c6 0x8fc41885930b66 0x8d42fc80010a12 0x637084af0762) (w 0x8d62b584990ac1 0x124e3ad89e90271 0x12be22b82cd148d 0x14262b584910aed))))))) (q (q (q (q (q (q (w 0xcce25483331099 0x1ee038834d00f5 0x19042d485630c7e 0xeb41da819d0002) (w 0x4ac03d84e08a17 0x41d684af075a 0x12bc28483b5033a 0x67400082410cfe)) (q (w 0x1342270c3ad076a 0x128c20b845d13c6 0xbe41c08699094a 0x29a43134515876e) (w 0x14d4391873501e6 0x27d425b45158a2a 0xc341cb44b78022 0x1bbc29683b705aa))) (q (q (w 0x197403884d301ea 0x3400385d885ab 0xb54357430d8022 0x1a3216ac0df00f6) (w 0xb54346849d0a2a 0x67400089b90936 0x12542b942d5876a 0x67400083978ad6)) (q (w 0xeb427082d5076a 0xa1426589c285ab 0x270c4a08950893b 0x1c5c24e8237047a) (w 0x89c16a83ad0952 0x20942ce422785aa 0xe2438642d58d5e 0x1b740f38026893b)))) (q (q (q (w 0xed415382d50a36 0xe5c03886d685ab 0x88c11b823d05aa 0xed44dc8733141a) (w 0x13861208a0c85ab 0xeb40ce800105aa 0x89e27e83b5044e 0x142a16ac75b02e1)) (q (w 0x72c0c94227844e 0x13f61da83b28327 0x14d40c1814f1219 0x1b41db87291032) (w 0x124441283890d0e 0x1502285c58d1456 0x142e285851585e2 0x1a2228dc12309dd))) (q (q (w 0x142a2b0c56706a6 0x409b851b130e 0xed427e82a7033a 0x28aa285c23d046e) (w 0x1caa24ec58d093a 0x1bbc29683b705e2 0x15a224ec49d06e2 0x14b41db838113d2)) (q (w 0xa9c24e83710dde 0xbcc2b04371876a 0x42858371093b 0x8dc27e83b5033a) (w 0x12542ec4371847a 0x450644fd802a 0x13841b883b5033a 0x269c1da819d0002))))) (q (q (q (q (w 0x9c249868486e3 0x14b41db8381094a 0x3043ad80f30dde 0x38427740278d26) (w 0x289c131449393d2 0x124c285c0a709c3 0x9c2b082f10dee 0x674000875b0d26)) (q (w 0x8f41208237076a 0xc36352830c804f 0x124e34281931461 0x124a0c9c1930d09) (w 0xdc411b823d004e 0x12fc3918902804f 0x124e24e83b686e3 0x128c22e848f06a1))) (q (q (w 0x141416a84930702 0xed40ce800103a2 0xd2414285350326 0x26ac013828506e2) (w 0xc32013c22712ae 0x64e1d881931196 0x3f410e81dd06a1 0x64c11b84cb050e)) (q (w 0x27dc2704193875e 0x3f426b42278eb6 0xb5611e8287050a 0xa2c07e87b1043d) (w 0x8f42548991039a 0x9e0138a610326 0x3f61d788651105 0x64e19083ad09a1)))) (q (q (q (w 0xd262bd83530dd9 0x123e1798a2b0ced 0x12761db838712d9 0x72c52981fd02e1) (w 0x132e43089b70f6a 0x134624e83470d0a 0x135e1db82f90dcd 0xeca15ac2930569)) (q (w 0x123e1da848f064a 0xd2624983870691 0x674000849d09a2 0x124e142848f076a) (w 0x27dc45680d50449 0x135c0e5830d044b 0x15ac3468a0d069a 0xa141da86a50cbe))) (q (q (w 0x19d411285ee89a3 0x132c4dc42258da2 0x8941c383b7068e 0x89614283b50396) (w 0x122c2bd834d0d3d 0xa1c091822509ae 0x123424983ad09a2 0x8961da819d0002)) (q (w 0x424783490939 0x89412083b5033a 0x72c3f884388693 0x1c407a84d7099a) (w 0x15ac18686af0d1a 0x67400089b90952 0x1ec34f448f876a 0xedc24783870af6)))))) (q (q (q (q (q (w 0xd241d686371372 0x89411182370482 0x8961da819d0002 0x270a1a4c90b0f65) (w 0x2864099448f86e2 0x79406b85ab029e 0x1e145358371034a 0xecc1a4848f03a2)) (q (w 0x12fc0ce80010246 0x2821a4c285050e 0x77406a821d10be 0x17842b74371915a) (w 0x64e0e581931386 0x29ac06080f314cd 0xdc40c981d10f0a 0xed40ce80010246))) (q (q (w 0xa141a482dd075a 0x64e39183b5050e 0xd2606080f30b61 0x1ac21b8c4890ae5) (w 0xd2413281e714b2 0x123411285350e46 0x124436487528693 0x27d407a89e700da)) (q (w 0x65414c448f92a2 0x123c1be82670e5a 0x90411b87230692 0x123411285350326) (w 0x15ac387868c8327 0x30420282648533 0xeb431b829901e6 0x89429a87230326)))) (q (q (q (w 0x12341da819d0002 0x5d444786ea8327 0x12340c9823d050a 0x20e424386c88327) (w 0x8962f789f507a6 0x123214cc23d0a7d 0x3f60c986eb01fa 0xc36186848b0bdd)) (q (w 0x13bc0f380fb04c9 0x3f411b830d091a 0x74207ec1930dd6 0xa1c44a80fb14d6) (w 0x64c0ce8241091a 0x40408140fd81fa 0x1bac24681e704ca 0xb540c9819d01fa))) (q (q (w 0x9e01389390326 0x1e6a07ec1cb0d09 0x1644344103814e 0x79c502821d0142) (w 0xb560a384628327 0x12ac45a898913cd 0x6440c430d903e 0x28ec1c087ec8693)) (q (w 0xbec296882b076e 0xcc414886b0dde 0x12ac39482650182 0x21ea1bec34d03ce) (w 0x277c513440583a2 0x141416a89f704c6 0xdf436e44638eb6 0x9ec01387330dc2))))) (q (q (q (q (w 0x123e1f1845086fb 0xf9c1a244939362 0x123e247821a87cf 0x26c418983df136d) (w 0x101224ec241043a 0x86c1f18469028e 0x29c5144405883e 0x27ac42544bf846e)) (q (w 0x8dc51444cb8286 0x210c24e849289a3 0x124e25581e70482 0x16409a809d1279) (w 0x11a44fa899d04ca 0x79c4ef8493061a 0x135e1f18546893b 0x87440c824113ce))) (q (q (w 0xb942a3451b83ce 0x146c249849d08d2 0x124e0f389df0956 0x127604a809d0269) (w 0x151c4db83131055 0x5740bc89ed043a 0x277c249823d1096 0x9c0ce848d03ce)) (q (w 0x3321bec37d04f6 0x33612087b513b2 0x277a1bec37d0dd5 0x11f41f641dd83ba) (w 0x6344dd82c1110e 0x99413381e50426 0x8f40a18466831b 0x105c0e5843a8427)))) (q (q (q (w 0x29c003881088cf 0x2624528846708fb 0x12ac20f850512ee 0x124e07080ea88cf) (w 0x6442778417094a 0xa542e680330262 0x79c415826304ca 0x12ac20f89890e66)) (q (w 0x14fe13d8027033a 0x340a6800713f1 0xdf429f8350829b 0x118e4f184628ac3) (w 0xdf40ce853f0ac2 0x87c18984488a7f 0x28d43c083df07b6 0x21fc1bc431388ae))) (q (q (w 0xcfc1a282c907c2 0x158646b898c87bf 0xcfc1a282c906f1 0x15be22b88508ad3) (w 0xde415082930ff5 0x15de00182bd120e 0x119638e89d308c9 0x287425283811081)) (q (w 0x30413d80270956 0x1ca40f382650066 0x230444f852a8b1b 0x214c1a383531372) (w 0x6742158a1d0b1a 0x9c25580ab076a 0x79c132803304f6 0x124c09843538e52)))))))) (q (q (q (q (q (q (q (w 0x1734249c4a50512 0x20ac0cc8195052a 0xd4c21285470322 0x79c39482650066) (w 0x9ec013819d0956 0xd4e1be87330a7e 0xdf623287930945 0x87410f817513ed)) (q (w 0x11f229fc75b050a 0xd4c36e447d847a 0x16360e681f686a7 0x169a2c9c81f0e2d) (w 0x164473459586a6 0x28141328263043a 0x16b22ccc5ab03ce 0x166e2de82f105ca))) (q (q (w 0x3322cec59914ed 0x16742ca40cd8426 0x166a2cec3530b86 0x67424385bf061a) (w 0x9c2e18241047a 0xd4c2ce859504f6 0x16fc2a389e6861b 0x1674120830d090e)) (q (w 0xc362ca83530b86 0xc342cc84630e2d 0x121e1a9819d0b2a 0x6540cc80610925) (w 0x2674394882b04ca 0x151c4d4849383ce 0x8f44a885bb0b26 0x16541868487046e)))) (q (q (q (w 0x9ec01383530b56 0xc3440f87de861b 0x7421a9c27b004e 0x162445144878336) (w 0x8fc3c088b90ade 0xdac1b285508b13 0x1e0422b858907b6 0x16421b5c23f146a)) (q (w 0x12aa2c4c8330df2 0xdae11f867f06d6 0x64c2a383310ef5 0x79c4478785043a) (w 0x15e41a98a790482 0xcc6399830d0af6 0x774247800d01d1 0x87448f84ab0f0a))) (q (q (w 0x576447815d03ce 0x1ccc198823f0dd6 0xd4e0ce827b004e 0xa2c05889b70995) (w 0x22d44f8821d02f2 0xd4c0ce81e7111e 0xcc63998331047e 0x1ccc0ce80cd0fc9)) (q (w 0x33453a86ec819b 0x1012066c3530662 0xcc60f384ab0996 0xc341a9c3710af5) (w 0x8fc19886ea86e3 0x674066846b06e2 0x101613d80270e66 0x4bc234899d13e9))))) (q (q (q (q (w 0x223c4c184cb13be 0x132c45a448f83ce 0x334235819d03ce 0x1ccc1b8823f080a) (w 0x60c060873e819b 0x334375437184ca 0x22043c28a26819b 0x223c39489f107c6)) (q (w 0xa143ad84ab03ce 0x12940708266880b 0x118c0e88487032a 0xa1c0918285080a) (w 0x7440e687de83a3 0x9ec01383b5033a 0x1ccc0668285061a 0x9944f085dc83a3))) (q (q (w 0x1d6c45d89f704c6 0x67420286dc8af3 0x1ccc066827b004e 0x2c44db8a12880b) (w 0x5040a182870a7e 0x7440ba888f02fa 0x1ccc1428405039a 0xdc439440b1819a)) (q (w 0x118c3ef41d183ce 0x334399819d03a2 0x2c618680b1047e 0xa1440f81cd0af1) (w 0x8fc06688310e2e 0xc3439980b10ab2 0x2c613d8027033a 0x336002816b12d5)))) (q (q (q (w 0x9044c1813d097d 0x4320b5c539047a 0x74604d80cd1132 0x274216bc2d7132d) (w 0x8143e9430d808e 0x35e06b8984840b 0x23e21b8c00f0791 0xeac51e43c9864a)) (q (w 0x118e2148a62880b 0x276a199c3ff0665 0x93c3d1405b80b6 0x14e60a386a8897f) (w 0x128a109c5050425 0x52420c45798732 0x7461d781d08833 0x15ee08a83af0e9d))) (q (q (w 0x15e21b8c01306e1 0x8dc4fe457988b6 0x99407b851a8b27 0x4c22cac1e70956) (w 0x1baa048c0970122 0x9c058848d0b2a 0x2814247459584f6 0x27c4145448f90ca)) (q (w 0x1bac247846b02ba 0x2c413d8027033a 0xa220aec595091a 0x79c2688729032a) (w 0x12342ca815d0dd6 0x3e43fb83c882bb 0x10c215428b8136 0xbc0f2818d0be2)))))) (q (q (q (q (q (w 0x99c25582650fc6 0x636286809b064a 0x284a1e4c199144d 0x236443d448f91b2) (w 0x88426b83908b2b 0x79c13280f701b2 0x9c25584df0b33 0x166e05886dd04f6)) (q (w 0x12ac2cc880106fd 0x2c436e827b004e 0x6540c8437f8b36 0x1ca4144810b0b37) (w 0x1b741bf84df0b3b 0x67413d80270162 0x167e11b828689bf 0x137c27782991461))) (q (q (w 0x1b741bf859d0b3e 0x67413d80270162 0x634184879286ff 0xe4251828505b6) (w 0x26c232848f12a6 0x10aa0c6c75b0b2a 0x3642f881670aee 0x1ca4132803312d2)) (q (w 0x12ac0c681e71032 0x45419283710136 0xed40588733031b 0xdfc13d8027033a) (w 0x11f429f430982ba 0x119c16a44658eb6 0x77440f84650282 0xc2439984658eb6)))) (q (q (q (w 0x5741bf80b10136 0xc260ce827b004e 0x14fc0f2828b14d5 0xa2e04d821f043a) (w 0x12c1a282e30955 0x2c02f80630a1a 0xdc414581f1000a 0x26c120821d064a)) (q (w 0x15ba025c5050b2a 0x87c02584ab0626 0x67418482410a0a 0x26c0ae827b004e) (w 0x21e2025c0b106fe 0x254c14382890336 0x283c2f840638b3e 0x424086802d1116))) (q (q (w 0x121c14441f18136 0x6c11084450942 0x43401685f10c5a 0x7c411e809b0212) (w 0xc141ef80cc8213 0x26c03184ab0212 0x18e0f8823f047a 0x7c411e881f03a1)) (q (w 0x3343ad8466819b 0x8f404d806308ca 0x12c0f8824103e2 0x9c058815d06fe) (w 0x9e13d819d076a 0x18e08c804b8b96 0x19ec35082d1064d 0x12ac2cc8a6c819b))))) (q (q (q (q (w 0x18e013811900c6 0x16e2086c0270d7d 0x18c4d1415d9436 0x201c47e854e83a3) (w 0x64422987850446 0x9940c1803312ce 0x169c0ce81e70e52 0x4842ac85c10b5e)) (q (w 0x74425580270b66 0x1fa20e8c6e100c6 0x9941e4819906f6 0x7c64a9875b04ce) (w 0x15b423887091051 0x1e14111823f1372 0x259c060819108a6 0x79c39482650066))) (q (q (w 0x1adc24b868f0d7a 0x1b7425581d1033a 0x8820e8c0270dc2 0x4c02c849309ae) (w 0x994019819101ba 0x1ccc13dc1e70e52 0x74408f84ab033a 0x18e37080630dba)) (q (w 0x12c086836b095d 0x268a025c0630482 0x3ac13341d18232 0x68c0f281830142) (w 0x53c1b189b1043e 0x1c407a87af099e 0x47c09582410a12 0x12c0e881190f4a)))) (q (q (q (w 0x64a095c35100c6 0xa5422441938482 0x4ac0c9873283a3 0x12c08c80630f4a) (w 0x18e31a86268097 0x4ae2cf8a130511 0x73a0c9c6eb0096 0x167c14c84ef1466)) (q (w 0x12c45f804b0326 0x87e025881c8327 0x79c394819509a1 0x12c1448287091a) (w 0xa3432c428b8326 0x1a5c1a78572851b 0xa240ca822685c7 0x1ccc184c59f0e52))) (q (q (w 0xa2c0c9804b043e 0xf4c15485508097 0x268429d870a8327 0x1adc06686b4843f) (w 0x21ba066c68f0d76 0x109c294428b8192 0x16410c42a982c6 0x9940d4818f01ba)) (q (w 0x12c2fe431384c6 0x11a42c9888e864f 0x79c2fe80e513ce 0x1bac025848d0956) (w 0x151c0ee846886a3 0x17fa1b5c6eb03ce 0x1a0a14fc291053e 0x1ecc234437185ea))))))) (q (q (q (q (q (q (w 0x12ac0f3888f0366 0xdac2a386eb13ce 0x47c38a436b891a 0x27d44ce816a86f7) (w 0xcc404e809508d2 0x109c28d84cb03ba 0x1bac24684ab03ce 0xaaa0b5c35106d6)) (q (w 0x23fc2c3433189b6 0x15341be43518c52 0x106c1e48263042a 0x254c5098141050a) (w 0x1d6c0ee81f1119a 0xdf60b5832706d7 0x124c08c818d0b31 0x20ac0a082950612))) (q (q (w 0x99401985470322 0xdf425581e70e52 0x774113437d82d6 0x16621bfc9e305aa) (w 0x4c4249809708ca 0xcc0c882950b9a 0xc242a3826508a2 0xdfc25581e70e52)) (q (w 0xdf60b5837d13c6 0xdfe50981ad0f65 0x7c41e480f913e5 0xa1443d823d12a6) (w 0x3dc10c43b58eb6 0x284c4fb82650b26 0xed414181c1038a 0x87c4e643b58eb6)))) (q (q (q (w 0x104c3e0837b051e 0x26e409180e1094a 0x1642b084530142 0x22c48c878c8143) (w 0x63c1da819d0142 0x164c10c80590f66 0x27dc50982650506 0x1d6c1be81c50382)) (q (w 0x47c189405982d6 0x7040e289f700b2 0xdf41da875b0506 0x1a14066405982d6) (w 0x47c06e40a19372 0xb421480a1019b 0xf2451289f30956 0x8f44a9822703e2))) (q (q (w 0x164142887b047e 0xdf40b5875b076a 0x8542a682c4805b 0x7c41e4826313e6) (w 0xa1443d823d12a6 0x1d6c255842906fe 0x164016812a80b3 0x2712016c16b06fa)) (q (w 0x278c0e484231212 0x624425822680b3 0x1ca42a388810366 0x16401684ab03ce) (w 0x1ccc0b5875b06fa 0x1661ce83c2805b 0x1fe2050c413043d 0x12c2f9419d8516))))) (q (q (q (q (w 0xb40b582e506d6 0x1274220834483e3 0x9c330849307c2 0x259c193818d0bfa) (w 0x1ca413280330322 0xb425581f103ce 0x9c24b418d82d6 0x17f401386b70bfa)) (q (w 0xc220c6c18d03e3 0xa241438a13047a 0x6340f882198b3e 0x1c40ce418d82d6) (w 0x160c2ae85a30bee 0x12c2fa86030c02 0x5ac255827b06d6 0x634090811f0232))) (q (q (w 0x67608c894e80e3 0x6740f8ca2d0e7d 0x1b6a0cec11f030a 0x18c40ce821f86e2) (w 0xb403885fd0f3a 0x5ac0958071831a 0xc141f3896a8257 0x18c204dc09b0212)) (q (w 0x7c44a741098f3a 0x26c084821f030a 0x8642fe804b0956 0x634016879d00e2) (w 0x1c402c816b0256 0xb4497816b031a 0x2852016c02d103e 0x6a4131404b83ca)))) (q (q (q (w 0x62451340718436 0xa6c14a829e8137 0x1c64fb80708213 0x2852095c155137d) (w 0xc6c2b4416b83d2 0x23040f48095089a 0x203c40c4185860a 0x23c4dd418d83ce)) (q (w 0x6a60198728833b 0x11320f2c5470721 0x6742ad41f18606 0x4fc055825c833b) (w 0x4240ce81730276 0x36c29540ab864a 0x49405b410981b2 0x5ce2f282aa827f))) (q (q (w 0x71c095419d918e 0x71c0aa81b88257 0x71c203421f8846 0xb2405d42278556) (w 0xa0e4ae863c84f7 0xaa145c0ab0ea1 0x184228402b824e 0x114c050412780be)) (q (w 0x16608f80588143 0x6f40df817b0135 0xa3e01e82e68137 0x11420f8c45b03e1) (w 0x7a60f4829f860a 0xb1614a82910679 0xe409a849d10d9 0x8161028a4c8073)))))) (q (q (q (q (q (w 0xd6c36686730555 0x72c51342c986ba 0xc4e15987568607 0xe92158c7ff0561) (w 0x2be08e80af0f02 0x112a049c0931185 0x476241882103aa 0x75618a831f089d)) (q (w 0x1aa18dc18f106d 0xc9e05b80bd03fe 0x15ca1a2c4810c09 0x1eb4198436b845a) (w 0xdc61ba86b68663 0x20221bac1210789 0xebc448437b8a8a 0x11fc1ee844886fb))) (q (q (w 0x944405839486ff 0xe961bf833c872b 0x1cc21dac9750d41 0x97c39943df8572) (w 0x5141e7889687cf 0x1bf42504441879a 0xaa44fa82210886 0x67c0478a2302c6)) (q (w 0x3c2047c3a70002 0xcd41f4419f8ec6 0x12a41e683cf0f5a 0xf3e15085188553) (w 0x472227c09d1125 0xdb4057844b042a 0x1d5c1fe89210a8e 0x115c23f85450f02)))) (q (q (q (w 0x4761bf8340815f 0xdb620788590875 0x1b0a1adc35b0ead 0x1254335437f892a) (w 0x78c0c480a6881f 0x119651c85328877 0x23420fbc41f03ed 0xe9c48a446784e2)) (q (w 0x99c21d826488fb 0x59c04e88188877 0xcc06a8130891b 0xfc2247c72910d2) (w 0x124e21382c102ca 0x1cdc06a813104c5 0x3206ac27108ce 0x63c09840d781ae))) (q (q (w 0xc5418c883e88cf 0xc5418f8a36892f 0x1b540a9861a893b 0x22c44108a1e895f) (w 0x223218fc315063e 0x107c220875706b6 0xdfe1bf86a48883 0x1f6a265c4950da5)) (q (w 0x36c13244d18a06 0xd0c15c8495002a 0x1cec10781d700da 0x132c0a984d10972) (w 0x1f6a049c27f0126 0xae6353815309ca 0x120422a80930c82 0xd6c3ab83a7080a))))) (q (q (q (q (w 0x692049c6e106fe 0x1cec0eb89a70e86 0x132c26881530972 0x3d2240c47d0bfa) (w 0x120415c44d18ec6 0x91c22a847d0bfa 0x11f422085fd0126 0x24e03a86e10e66)) (q (w 0xae64c98495102d 0xae2220c46508a1 0x25ea049c4370126 0x119621b8093092a) (w 0x25f2240c9bf0e6d 0x24e049843708ca 0xdc61da849506e1 0xdc21dac06f09a1))) (q (q (w 0x8ba1b8c437103e 0x141c0038189133e 0x124c50483f90802 0x8be3ad80d502ca) (w 0x1b4c2b981530769 0x3ac09843b58b76 0x11141318265031e 0x24543f043f9860a)) (q (w 0x1b843ad875708cb 0x26342b0898a89b7 0x1d6c3ab837089bf 0x72c28543718dc2) (w 0xe8c16d836d039a 0x151c24b842b0c2a 0x1b843ad87570956 0x1ccc04984db06e2)))) (q (q (q (w 0xdb640988148397 0x9921b8c119080a 0x137c04f844501d6 0xd0c182837106ea) (w 0xadc497881f0662 0x1d6c15087ff0546 0x46420288148663 0x18641b583b486e3)) (q (w 0x13421b5c455092a 0x15ac0a9806f045a 0xdac30786af0d4e 0xf142fe8121134e) (w 0xdc415087ff08fa 0x1d6c19885470c2a 0x137c1fc844086d7 0x13a417f843a86eb))) (q (q (w 0x10ac1ba8121097e 0x151c30a837106d6 0xa841e787ff0662 0x1ccc255875b0396) (w 0x143a0e5c6e10126 0x144a17fc305088a 0xdae21b833185e6 0x72e37081cb073a)) (q (w 0xa2440a81c90185 0xe9c506853d0246 0x48c40a4371875e 0x1ccc04983710a0e) (w 0x72c1d783a70dc2 0xdd64a585d486e3 0x4da1dac7990392 0xa121e2c1c1038a)))))))))) (q (q (q (q (w 0xed428383c506ea 0x24c3ad83710002 0xe9c25486e10e66 0x251a1b8c1cb075e) (w 0x151c4848615080e 0x72c254822f0392 0x24c3ad8371073e 0x30a117c6e10e66)) (q (w 0xc0a061c81509de 0x101c12d4303839a 0x99c0f18303050a 0x8bc06180e114e2) (w 0xdc41cf81cb0952 0x1b8439980930eb6 0x30e0e583a70fc2 0x20c400084e90ba9))) (q (q (w 0x1ccc1b880c30236 0x72c1d386e10126 0x2be1ae80ae8127 0x30e48e8319063d) (w 0x24c05784570e66 0x125c48e41cb8dc2 0xf3c370809308ae 0x40e4fa8102845f)) (q (w 0x8bc1d283151239 0x115c05781cb06ca 0x30a057c6e10126 0x2522061c3a708ae) (w 0x4dc0c488530336 0xd9412680011042 0xe9c1d782a70186 0x115c39980af0952)))) (q (q (q (w 0x2482057c6e10126 0x4643ab80eb013e 0x3ac04f40c3874e 0xc541d2811d075e) (w 0x30c1e7891d06f6 0x158413388fb0512 0x208412582530792 0xb6c1ab878108fe)) (q (w 0x2bc28284a10eb6 0x1b8404984570e66 0x100c1ce87e0815f 0x115c1d0835708fe) (w 0x24c057875b073e 0x113c47340938dc2 0x1d5c1ad88690e52 0x2be0f4883907a6))) (w 0xd6c15b83db059d 0x2bc1e685470eae 0x1ccc04984ab0dc2 0x15f))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,123160269013145),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,80273610948714),(19,106115153797167),(21,4543804506497560867061540144218260),(22,136354341593271),(24,1071978770998067398),(28,68614731585881716523352198),(37,968376736571383955),(40,65289816507438526505386137),(41,121508115734677),(44,1139534415682609309),(45,12550594707),(49,9150548933144977547322),(56,564557181985426464443366473896),(58,1490998),(59,130857454854339),(60,188572083085343),(61,436899197472727065),(65,7932973744041330139274),(67,14967037982),(71,5132063721434457185073231388139673),(72,7158160953350030549130),(73,8966113033551816966326),(77,589328374371474593181169139854),(80,9039972015757404725336),(81,963870386419859607),(82,963870386017198219),(83,1026919683100868776),(85,5030592245946530068857430998073478),(87,73450545576342519402840258),(88,869295344000442415),(89,532370741000900062143799582873),(92,67405547493827958780666004),(98,73450139590326567721648266),(101,711654509138894875),(102,68009198521701754792460426),(103,102816284000428),(104,6862891406993494630427),(106,8965991420966634496134),(107,8412557569709195894923),(114,16040878255),(115,8117409660680814100507),(116,116009685147786),(117,86871888846983),(118,4464359791307088150553),(126,927847637990088801),(129,76473745663674068514472104),(131,6457081089160232771719),(132,9150427321111833264248),(133,999901932352168075),(134,1135030264353185839),(147,133605830647955),(149,8892402600856377434251),(150,11289920815357093109778),(151,873790146729820294),(152,873792345753075846),(153,873796743799586950),(154,124804368777350),(155,68915671611059932532818076),(156,9335079442970366541992),(157,873791246241448070),(158,873793445264703622),(159,554662426678370931948009996436),(166,1026919682631073959),(174,8486430102296889712670),(176,968374537145409671),(180,71939609680754869359984774),(181,1094492919300546707),(182,1035927981128999046),(183,418453959523344212887530209314),(184,8412544060560386654376),(185,5132063720829920483788770913091778),(194,614091709994231467421266542739),(195,1468229558850871302),(197,72844938756707060769087634),(198,73450729886136376067539078),(200,95669055742090),(201,133606032556246),(203,86446313512106666805592095),(206,42041866001038708603197612970120700098),(207,2066283055127776673814),(211,211692274780987414),(212,1094477526070419595),(213,71939498851661743459262635),(231,1089970077414260850),(232,134156727894211),(233,131954281685166),(234,1094498969097773234),(237,100616656593031),(238,102816619602094),(242,1094501167650979986),(244,1094498968694874259),(246,837771247731761298),(247,1022417731935420554),(248,1139544310817661106),(251,132506654736553),(258,7896026205551489114135),(259,86747326891865029514354710),(260,6899474127524970487839),(265,9187568552321285021865),(268,76473708756655881229623456),(271,1085468127255675049),(274,76170776086781144694358184),(275,596759038434490535833037562025),(280,7969817691493806317718),(281,1116992773347090489),(282,12483493912),(291,1572928),(310,35738087579677),(312,102816082534539),(314,102816216883354),(315,1396214294466838550),(316,11437823592292419944470),(317,7416487435122425118868),(318,4464634531777360658488),(319,12885647424),(321,8486466157489234174016),(325,5030592245945681478077302210347094),(326,188030850195478),(327,932356186828955787),(329,13691871370),(332,1085473625350676640),(335,1094498968694833299),(339,139103590678684),(340,1094501718413795543),(344,68917073721254765286408352),(346,7637870891350187131015),(348,1966159),(349,1040455773166624934),(353,1035945575865450695),(354,122060287959235),(355,1035945575462789254),(356,8302012232500166361208),(358,75264635291046463315312792),(360,1008919573410086987),(361,131957301805228),(362,1139547061408899245),(363,14832722075),(369,963853891262038105),(370,15503966415),(371,113813011087502),(372,68915671624570731414888598),(373,8781650092015966339210),(374,999912930018713742),(375,15053052125886106165314),(379,1026919682966642856),(382,113652014691080266635214904),(383,74055672537405790704877724),(385,8892357570357997478059),(387,117661972979858),(388,76473524077542662844252320),(390,932341339932188702),(393,626466576952150699860255367362),(397,569514986882342018429739950214),(400,927840490828922958),(403,65289816399338940839149714),(408,1835087),(409,9187519004481060266153),(418,9150449851754151936057),(420,8965959893569615552647),(424,1288131758478802975),(425,16912678936),(427,9187505488733838868674),(428,8412692696941886718105),(429,76472970819354333613318338),(433,3481903),(436,8412728726838417309849),(437,1835214),(438,74962256122557184735445144),(439,9187505493132019597506),(446,1040450275608092807),(447,229),(453,138553498763357),(454,963870381855465495),(456,1094498968627724434),(458,1121515067424448672),(459,1245208),(463,9335079443521531822237),(483,1022413884181561479),(484,1067478468093370536),(485,13724936101522781667380),(487,123160135016604),(492,13208413754460270542886),(495,68916963040788673559994503),(499,59),(516,139104597442741),(517,1117024664621465800),(518,1080992019110232232),(519,1597531),(520,1117024664621220008),(524,75264524673627466696622253),(526,127008023109834),(538,8892402629997260775591),(539,1687630),(541,8966144543353965183130),(554,2031736),(561,932341341542989959),(562,123160202166447),(563,7158178969948368552070),(564,9298276039463032750258),(567,13872496542763753201720),(576,4929214851785857893864218459160710),(579,1080994214576505000),(582,8966158069546815512711),(583,8965991420967171367046),(585,1040455773166362759),(590,1094496219781619895),(598,16980582636),(599,8855473083357954695207),(600,1884262),(601,15089733908562725388294),(602,3449113),(603,8966144558197707735208),(604,3449143),(605,3481969),(606,19260629030),(608,1860017436120989718),(609,1966177),(611,3547417),(612,3187015),(613,15435874395),(617,544983389170819097),(618,71937986182620551457398957),(619,16040878247),(620,1008919579182170281),(622,1004405532986228875),(623,76473708774696118665003160),(624,8412557569709867106472),(625,2548015),(629,3055923),(630,170980568432728),(631,132504104575136),(634,3547447),(635,31133086873890274500886550),(636,1139544312495120556),(637,106115221545129),(638,9799024774),(639,80273610948709),(642,139104932995265),(645,1026923531458674856),(647,842270997457633426),(648,963870386016215063),(649,1835104),(650,16106922063),(651,8855364977177434046561),(654,133603213615274),(655,3481935),(656,3247018808627060531226),(657,1396214294534086678),(658,3514711),(661,1116972981198831736),(663,13023946315373113827416),(664,3514721),(667,3481959),(668,9335169496821240537242),(670,1116994424628682904),(672,1966192),(673,307044495029306091031446962228),(674,16711983320),(675,1884387),(677,25300574264),(680,1099011914909532372),(681,134156727574675),(682,1860035030454681622),(688,139104597442737),(700,139104530211029),(701,968380033428299918),(702,1008905284121591904),(703,16913399905),(704,1085498366912733360),(708,1288115259294605334),(709,252231819058208793),(710,1085498367583723689),(717,97318457401482),(720,95669055742107),(723,12483543070),(738,783706608773414958),(740,819735405792378934),(741,16242180192),(744,116560246309013),(746,9334921798841869369497),(748,80273610948698),(749,1008886590141939808),(751,6899884011172933025930),(756,133605831188693),(758,133605831123122),(765,9150620988537844391975),(766,1425454),(778,1139544311555645621),(785,3210026233589647228953),(797,1116999922856960055),(806,131956429291584),(807,16913186902),(818,391843957598208031),(823,127008828539079),(832,126457662455905),(834,16107815009),(863,16913268832),(864,125908511481958),(866,16108003425),(875,1753174),(878,242),(880,252),(882,12987624852547017867351),(884,12550856883),(887,3383583),(889,21542330410),(890,596759038434490535833037570217),(892,1288079525166702614),(893,436899747295928376),(895,12550815771),(896,3449209),(897,4464621029226359300152),(898,544999333566095416),(899,3383599),(901,13872496542763753201752),(904,4464580488031405129753),(905,7969714103204348854407),(907,131951999328286),(908,544999332492353592),(909,100617260703894),(911,614090803816416130059610947782),(912,1071978770997665931),(913,3547423),(915,12550750235),(916,133603213631658),(917,1080949679992873053),(918,130304678666394),(920,68916963040788673358667911),(921,186),(923,8965991420966902775942),(924,106115020071065),(925,11437526296992653131814),(928,211692274780987418),(930,157233854013465),(931,139104596893867),(932,1139547611231568050),(933,7121285487298574753916),(934,1013431975439237273),(938,707150362641645626),(939,9335079445721964413122),(940,1139531664957218976),(941,2072805),(942,3383607),(943,1121528814340202672),(944,292764215704494102),(946,16980418780),(947,3449175),(948,131955221332032),(949,396364600662286361),(950,3383639),(951,3088727),(952,1292563883072307222),(953,1400667868462891030),(956,3514655),(957,9187573042176412975271),(960,1139547611231617208),(961,15973753047),(962,869297544769192109),(963,133606032556210),(964,16309330098),(965,12550815883),(967,1008892084880662555),(968,842260551895662682),(970,932341340804694166),(971,14899863727),(972,132504104665263),(973,1139547611231699122),(974,15503990991),(975,1139547611231748312),(976,1085494517078286505),(979,1044962120432017583),(980,130857387450534),(981,35737886253078),(983,25841073643542),(986,16711983288),(988,1085498366644265136),(989,20871389240),(990,1035927975893524519),(993,102816753819802),(994,2029367053930761338902),(995,13872496542762679066649),(996,8264852966542716223510),(997,55617229250801190030196882),(999,71939277553780504478728327),(1000,292764765796057110),(1003,13872496542762075086873),(1004,131956428505167),(1005,175929981149239),(1006,16980344949),(1008,16107962574),(1009,95669055742095),(1011,1071952929991499918),(1013,9335115457474271305909),(1015,8264825944947636494359),(1017,13825450081),(1018,134702188167317),(1022,35737886253082),(1023,8412728726839155589314),(1024,16175055055),(1025,134702725243050),(1026,1116998273120706712),(1027,13872496542762007986201),(1030,25841342078998),(1033,1080970025589129376),(1034,9150454355355659141272),(1036,1094477526070509718),(1037,1094477526070542490),(1039,16175128798),(1040,136905573990569),(1041,806192165813674015),(1045,1094498968359362743),(1046,252231819058208790),(1047,972895731106177177),(1048,106115221397657),(1050,1040449725517127830),(1051,69520872399639044158505094),(1052,1099011914909311159),(1053,9298276039463033012434),(1054,1950088878576943126),(1055,569519521424225367597751271618),(1058,1288077325875011610),(1059,1067476821644869837),(1060,10588976081698453446681),(1063,1139547611231781084),(1065,139104933011692),(1066,11437373169657520209951),(1067,102816283877533),(1069,1040450275608510671),(1070,175926222970905),(1071,101167352135815),(1073,41210997066852412905024768521708699798),(1075,391848905467682847),(1076,133603213631642),(1077,3247018815222519644185),(1080,12618009843415447429145),(1081,71938244396500788295458962),(1082,15201256648396795215928),(1083,76473745596115677668245698),(1086,1085494518957662409),(1087,1139544311555875029),(1088,1139544311555596466),(1092,8781582520977380917383),(1095,1094477526137757862),(1098,136902151168176),(1101,21476352065),(1102,139104060121269),(1104,9187505488733100589209),(1106,1121523865061171353),(1107,139104932823221),(1108,1089973926376145066),(1109,842273746773524627),(1111,1288059732078313497),(1113,139104597450925),(1115,102816753819818),(1116,76473745663680668939780273),(1117,132504104665261),(1118,4464634536726975152184),(1119,136902151168160),(1122,1117015867454570701),(1124,8191142586083341156487),(1126,9335169527061635563692),(1127,10588976097642378879001),(1128,8965991420965225054342),(1129,1099011914909589718),(1130,139104530170037),(1132,131953543487662),(1133,1040428282691272873),(1135,8191327264457945694343),(1137,131953609793590),(1138,711654513434574991),(1140,55616823422433217888854151),(1141,133605831155925),(1142,8892402596458196713614),(1143,15973671119),(1144,8781695141208057569449),(1145,113812742463647),(1146,133603213394067),(1147,139102986313901),(1149,12550750355),(1150,29058523178),(1151,157236269932573),(1152,131956429013022),(1154,999912928475046027),(1159,873796744135131270),(1160,69521425950599287017750662),(1161,131956429406304),(1162,16175055023),(1163,71939498851661743459262606),(1166,1139544861177446556),(1168,1049460773398061206),(1169,131957301805227),(1170,8486511180284925698087),(1171,716156463526002778),(1172,139102986543277),(1173,9335174031210079281335),(1174,1121528814340243657),(1175,15503966383),(1176,13825450062),(1178,1080977173152276544),(1179,12617969311018801094687),(1180,16913006656),(1181,16912728094),(1183,67705675501939922743779378),(1185,8191142586633432539271),(1186,55012618834602977764950150),(1187,71939498793112749145948328),(1188,8781523980229606236330),(1189,8781523980229606236333),(1190,589315982623528591054299447326),(1192,810742502202261534),(1194,824256600088977543),(1196,123159128309824),(1197,1116998273120755879),(1199,1071958427885191337),(1200,121510397894802),(1201,9003105604190109843602),(1203,1139544862183743626),(1206,138552290541665),(1207,123157785206842),(1208,102816082665626),(1209,1013397337601654926),(1215,927848738575360159),(1216,391843407305457695),(1217,138555110088899),(1220,16175194339),(1221,9150454355355390812312),(1222,139104597442732),(1226,8228144160071323041926),(1228,1071953480082710663),(1229,1004399485672153223),(1235,1294366),(1238,102265185329182),(1239,1117024664621260968),(1240,1121502422369714342),(1241,9150404799260976144438),(1242,74959009283906837427200087),(1244,1117015867252736089),(1246,106115221545133),(1248,68917073752778312739192985),(1251,7121276478999942758446),(1252,132507124932784),(1253,1094475325906346131),(1255,106115221414045),(1258,711654513434615946),(1259,8265136729060818509976),(1260,1121528811319910573),(1268,139104395952301),(1271,130304678707373),(1272,73450729886136926427553966),(1274,124806650757288),(1277,8412526040113757872262),(1279,136902151102633),(1280,15101190319),(1281,8781650092014221738119),(1282,1094477526137757831),(1283,68915671629080378624761991),(1285,8154186046991450128522),(1288,828762948696760467),(1291,1040432681274720431),(1294,1076490618572988554),(1296,98967590600810),(1297,824254950418882710),(1298,102816082665619),(1299,1026919682631098536),(1303,157240632238111),(1306,1139547611231748280),(1307,1099011913835569335),(1309,1076485117055426698),(1311,8781442908838773768327),(1312,1035927981732978822),(1313,5132046388762639221249806469300393),(1314,1121528814339956912),(1315,139104933011676),(1316,123708011618457),(1317,29058392090),(1322,16913465464),(1325,238050106335263),(1327,3209985700644520189978),(1336,995398333932773533),(1337,238052388118583),(1342,136904835883177),(1343,9335174031210079502548)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577073,get4 s2577073 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577073 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x37450280b31009 0x1ca401980ab0322 0x24544c481e910d2 0x6a443440ab8956) (w 0x123408ec28b0187 0x24c39980af064a 0x10ac0b0811c8353 0x12ac0f383250352)) (q (w 0x24c39980af0156 0xe41f089108157 0x614182808103d2 0x2bc05580050016) (w 0x4da01cc0930956 0x2ae0e18a17113a 0x1e2c12e816b0279 0x2ac00087eb026e))) (q (q (w 0x5cc219848d07f6 0x12a424e81e70b02 0x2ae16d83af074e 0x372057c1e710c5) (w 0x30c46880af012a 0xebc246808f0fd6 0x12741d383a305b6 0x21a406180dc811f)) (q (w 0x2ac047854703d2 0xebc15383cf0746 0x12743708039074e 0xf7a01cc0930e66) (w 0xaac0c888050002 0x1d6c0618161140a 0xe841ce848f0e52 0x1ccc0f3849d0072)))) (q (q (q (w 0x25ba01cc0930dc2 0xe4312802d074e 0x24a047c3e70126 0xd02055c039005a) (w 0x151c1f280af86f2 0x2540f488ab047e 0xf3c28782ff0096 0x12e24e81e7123a)) (q (w 0x29c410c82990611 0x2ac1d383af0096 0x23c0f386e10072 0x30c09a40398126) (w 0x28dc182892b091a 0x12e495854708ae 0x1cca047c2db10a5 0x1b8404980390096))) (q (q (w 0x12e207865e8073 0x25409840398072 0x742049c22102c2 0x10541558095852e) (w 0x2ae3b2884f08ae 0x47628882050b49 0x121422c817b096d 0x24b4201819b08fe)) (q (w 0x1d5c1b78545148a 0xe6c2a883cd1312 0x58622b80950732 0x151423f84030ead) (w 0x115c04a816106ba 0x182c33285ac82c3 0x199430b416b8cee 0x157a0c2c6950b72))))) (q (q (q (q (w 0x5b20d4c5590cca 0x92c4a3416d8036 0x1be406841cb84a2 0x1de407a40d181e2) (w 0xeb404e88de83a3 0x816490840c83d3 0x1d7a10cc42311d9 0x13ac096422f883e)) (q (w 0x80404d412d8796 0x9364158a3701ca 0x4ce231803f0265 0x211a128c5550a91) (w 0x109c1f8428b86ee 0x25c43f3800c8533 0xb5c173400d831e 0x7640638a5e854f))) (q (q (w 0xab43b9820c818f 0xb5e45b88a883b3 0xbfe1fb841f00ed 0xc262b180730c09) (w 0x196a18fc2330689 0x1d5c48e4345858a 0x3443144371873e 0x70c4a540d18b12)) (q (w 0x6f21bbc42306eb 0x10da1bdc4a9122e 0x2844062439f8752 0x8f427d40c583ce) (w 0xe940388284874b 0xe960a58071937a 0x11fa1c3c387076d 0x7044a443b587ba)))) (q (q (q (w 0x48400043c58312 0xf6e03083068797 0x78c13284510bda 0x6ec0b681b887bb) (w 0x6e6450878082db 0x6540cd885305ad 0xb5e0b284628377 0x26321efc4130941)) (q (w 0x12821f2c14708c2 0x16843e143e79006 0x154c4b043f9916e 0x1174201c4a3089a) (w 0x258a203c1e3080b 0x82a206c55303c6 0x49c183440f8f76 0x10ce132841388a2))) (q (q (w 0x153a1edc31507b5 0xe34078444194e6 0x5ec17b444f8b62 0x21aa22cc289050e) (w 0x151c415446185f6 0x63c447816301d2 0x11c421f832881d3 0x22bc26687010ece)) (q (w 0x10fe1a7806f14be 0x13521d2c2370749 0x11f625489bd0382 0x44c4e787c308b1) (w 0x1cea23fc0d304ce 0x99a24bc22b0f76 0x38405a449d81a6 0x17e02f88e481c3)))))) (q (q (q (q (q (w 0x116225fc74b1061 0x1d82268c28703f2 0x1db443844d580e6 0x139614982e689b7) (w 0x5c2274c39b1251 0x17120b8c3a502aa 0x1e2c02d85db004e 0x5c4374885f043a)) (q (w 0x5c6374821b0f0a 0x1e140a2814b0449 0x5c41e983d10942 0x7244e441718dd2) (w 0x9c4e386c50952 0x8960b881490d66 0x8f411b847d09c1 0x15f401389c6874b))) (q (q (w 0x1afa11ec23d046e 0x99422c80fb0162 0x1ba41128263046e 0x29c409140b182e2) (w 0x3ec11f8199094a 0x98c11b826508b2 0x1ba411283a5047a 0xe942fe80b102e2)) (q (w 0x2c63748171044a 0x5c625488ef0071 0x1702112c0b10e65 0x1f0c513423781e2) (w 0x1cc195423d82ee 0x12aa1a6c34d047f 0x89425543a58762 0xc8223ec4291402)))) (q (q (q (w 0xc8612089bd07ca 0x8921f2c2a10525 0x27fc1904225873e 0x1ccc058847d005a) (w 0xb944f885ca8643 0x9c12088950cf6 0x17f439980b1005a 0x4342fe43218642)) (q (w 0x9043da80710642 0x43639980b1005a 0xb412087b500e1 0x1c6086839f0e66) (w 0x436086839f0059 0x1cca190c6e91361 0x1e14067447d8dd2 0x434120807108fa))) (q (q (w 0x24c434540718e66 0x43603885050842 0x43425583bd0161 0xc8445f82410ef6) (w 0x2c6399807113b2 0x84c4fd879903b9 0xc844ec8a070162 0x1c439982410f6a)) (q (w 0x1c4112802c80e3 0x12ac210843680e3 0x8c01088188163 0x6e00d8348821b) (w 0x20aa0eec9f50f0d 0x84e0988135052a 0x632112c72900b6 0x21a409380e507c6))))) (q (q (q (q (w 0x79c002805b0442 0x88426b84aa831b 0x79c1c8424183ce 0x12941d080ea8643) (w 0x97423487310166 0x10ac19081e908f6 0x4340b387290792 0x5dc43484ab031a)) (q (w 0x112c10083d30442 0x4ba0f4c1e7043a 0x2c403881e90186 0xa5411084ab031a) (w 0x2c60f382411056 0x88405881b30e51 0x792058c4ab03ce 0x2740c681e7084a))) (q (q (w 0x159c3118676825f 0x88c097863d0b5a 0x2814045809d012e 0x21a406180c1044a) (w 0x1c603884ab0162 0x22a2058c1c703ed 0x4be49182d3028e 0x86a0c6c34b076d)) (q (w 0x56e0ad82450dd2 0x125a0d9c7bb10a9 0x103425141e583ae 0x151c09a848d0dc2) (w 0x30c10088390aa6 0x3a410e41e98dba 0x1ca406781e901d3 0x9320f4c1470dba)))) (q (q (q (w 0xb8c2dd801b08c2 0x15cc04882250d2e 0x90c40c80930dbe 0x3a45108155048a) (w 0x7a433586c30312 0x21a406087290186 0x214c37040938dba 0x1ada074c6dd04ba)) (q (w 0x3a40138459019a 0x16c04882250116 0x30c434866b0d86 0x1d02013c6dd0e52) (w 0x21a406080918306 0x6640138819029e 0x17f406781410e52 0x33636e81e90126))) (q (q (w 0x2cc1d7802d04b9 0x214c0b385470722 0x16ec06c86e10426 0x7a40138819019a) (w 0x5042fe80c310d2 0x1ca404980cf0332 0x89410e40278dba 0x1b740618027140a)) (q (w 0x24e0618224804f 0x33636e8a05043a 0xb4a074c7290db9 0x1e9c2538431135e) (w 0x6442a3840d078e 0x51c22e88810476 0x43400180cd0286 0x26a086c6dd0036))))))) (q (q (q (q (q (q (w 0x59e0d6817b03ba 0x266c21182b900e1 0x85c0c88167037a 0x1b7400d8003019a) (w 0x3a404e86e1021a 0x116450584a48037 0x6c0a48199100a 0x22c0028003019a)) (q (w 0x274370810d012e 0xf441e4401b81d2 0x6c0ad88530117 0x3a436e86e1021a) (w 0x6e36e8869013a 0x24a04bc1dd144d 0x97200dc6dd0036 0x2202049c6150f36))) (q (q (w 0x6240b180970a8e 0x1b7400d881902ee 0x17f204ec6e1019a 0x16c4394809d0122) (w 0x20640a78027092a 0x1b7400d88690182 0xebc0168092804f 0x7bc1c8879b0166)) (q (w 0x9c06d80d90e52 0x206443481770dc2 0x6e36e80cd0036 0x1cca013c4530e31) (w 0xd54164401b8036 0x246211812a805b 0x234a049c4570891 0x107c2c6409d82e2)))) (q (q (q (w 0x33621388f08167 0xdda086c3cd0325 0xb1441f412b85fe 0x64e0a383f882b7) (w 0x10ca006c0db0019 0xec00641ad83aa 0x93c1248006801b 0x10a40228a3e800f)) (q (w 0x75604288c88077 0x12aa0eec2a10815 0xe420f4c79b1476 0xec41b541ef81ca) (w 0x13409641f78756 0x2b410681f50622 0xd3c039822d0fae 0x152429384f5098e))) (q (q (w 0x5f404b404d8eda 0x5941f7845d037a 0x54369844d0082 0x12da096c6e10dba) (w 0x11341e3817d08ba 0x5941f883ef0082 0x125435286a70f22 0x23cc21b82af025a)) (q (w 0xcac19482ad05f6 0x7a422a834f009a 0x1b8424d843d0312 0x3640f780db04be) (w 0x1d403986dd064a 0x125400a412d8036 0x7dc096826283df 0x11c2096c265072e))))) (q (q (q (q (w 0xbec22684530882 0x1341428329048e 0x115429e834f045a 0x166c0c8819910a6) (w 0x97c24d86dd087a 0x6c03a8073025a 0x98c37080db072e 0x7bc3c8412d84ca)) (q (w 0xe2437d41f781b2 0x1d411584950b2e 0x128a109c4550036 0x1b8436e844d07b6) (w 0xe3c1c9816e842f 0x22f4513827304de 0x85c229845d04fa 0x175c32e86a30b22))) (q (q (w 0xd2c11582130d4a 0x25cc08a8513048e 0x9940fb80411286 0x1d40968857064a) (w 0x63c0f484550036 0x5be36e86e10312 0x1fc493808503dd 0x1fe096818f02de)) (q (w 0x62404b816711d1 0x117410b40978082 0x1b8442b80fb012e 0x5941318041078e) (w 0x1b7400283910a8e 0x98c03f812d04ca 0x7dc132407f864a 0x1fe131818f00fe)))) (q (q (q (w 0x6c03a86f30fb5 0x214c22a807f0bfa 0xa2204bc6e10dba 0x66404b8247022a) (w 0x60c03f812d019e 0x1fc0ca80ce812f 0x1fe3998263012e 0x25e0a983f50e21)) (q (w 0x102203cc079126d 0x1164067845d0392 0x98c3ad8289032a 0x4b637086dd0e66) (w 0x144c0b3c34b1179 0xe041dd816f88aa 0x14f4090816e83d3 0x88c0f4892f019e))) (q (q (w 0x114c096801b050a 0x100c1c0854708ae 0x4b637086dd064a 0x6542cd8a3b0355) (w 0xfbc00e899482df 0x5dc0bf84ab06f6 0x6640458a1d019e 0x5bc142812d094a)) (q (w 0xcc3ad807f0a8e 0x100c22e826304ca 0x104c37086dd064a 0xc94201845b04ca) (w 0x22e39986dd0dc2 0xf6c16d892304d1 0x151c1fb84a310a6 0x1b743cd84570f3e)))))) (q (q (q (q (q (w 0x115439983250dc2 0x49405f412d868e 0x170403c861e8357 0x4b417d807f0036) (w 0xaac04784a280f3 0x992047c45707fa 0x115c19284a307b6 0x1e436e86e10e66)) (q (w 0x1e43a4845480f3 0x269a03cc6e10dba 0x1d4115807f10ce 0x1e404582470036) (w 0x1fe210819c80f3 0x22e00d822b00e9 0x12ac21282f5086d 0xebc2a3881f0a82))) (q (q (w 0x6761788436825b 0x7a603c812d0dad 0x33a0f7c3f50e09 0xe437084a5082e) (w 0x7bc2a0891500fe 0x1b743c486e103e2 0x1b5c1d7808b08d6 0x12c439989a700f2)) (q (w 0x4c40fb826a80ff 0x53c19c83ec83df 0x60c01781a1021e 0xdf40f780db04d6) (w 0x1c1c3808471068e 0xa041f985010a06 0x1fc49785fd0e0a 0x11442298295060a)))) (q (q (q (w 0x269c1d781e90896 0x1e436b87fd0e66 0x23ba017c08b0dba 0x233c457407f8852) (w 0x1d2c3c183970a26 0xa142528199143a 0x117441a816f0072 0x49c226854708a6)) (q (w 0x17644d389d5060a 0x1e2424d87910eaa 0x1d436e80790dae 0x994019825f0036) (w 0x91c370873304c6 0x20042a0408b805e 0x144c17982f9086e 0x259c22e84590232))) (q (q (w 0x43e36e83af0956 0x16422987c70a25 0x1f1a0d0c4a912ce 0x12ac28981710fba) (w 0x133438081a10f06 0x269c075806f01e2 0xcc36e8397021e 0x1ce408d8458821f)) (q (w 0x116427788128237 0x15ec08a80410fc6 0x43c08d850f0343 0x1b5c3c4808b000a) (w 0x6c03a86dd00f2 0xbc123826504c6 0x3aa045c7330dc2 0x1d2a087c11b0342))))) (q (q (q (q (w 0xe414284a50332 0x151c22e883502de 0x541828127089a 0x1e2424d8083021e) (w 0xcc36e80790dae 0x1b84399826304ca 0x1e0c28940838cd6 0x1c0425287c7143a)) (q (w 0x114c41a84cd0072 0x1bc226854701e2 0x269c182805b024e 0x1e436b81f7002a) (w 0xcc00d80750dba 0x1b84399826304ca 0x22c24a8083072e 0xcc200ac02f048e))) (q (q (w 0x1192019c0eb023e 0x10dc01983af0232 0x9940cc80cf00fe 0x1ccc1318459002a) (w 0x1b5c3c4802f048e 0x1e1200ac6dd00f2 0x117400a40338a7a 0x1fc01c84a3094a)) (q (w 0x12540418033019e 0x1b7439982470116 0x6c03c86d70dc2 0x247200ac02f08d6) (w 0xd5c1ae8a470742 0xa5c2a3808f0f3e 0x5422a879b08ae 0x1b5c3c486e103e2)))) (q (q (q (w 0x1ccc37f86dd00f2 0x26f448a82d2802b 0x1b2401c849e805f 0x1cca019c3d307a2) (w 0x1b7400dc01b03ce 0x22e3ad850a8107 0x12a426e8a411291 0x21fc370410f831e)) (q (w 0x5f43d484808237 0xfaa0b7c159019a 0x105405383fb086a 0x1a120d0c4a913d2) (w 0x68415541e9875a 0x46c0b881e910fa 0x2ba0d0c6e10552 0x68414d82950522))) (q (q (w 0x79c04f811b074e 0xd02057c3af03d6 0x1dc04a81a188ee 0x7a625482950522) (w 0x120a0d0c1a10891 0x95c0d0832f088a 0x12a41f48169078a 0x7a41548333014e)) (q (w 0xebc0f581e7013e 0xcd404986e08343 0x4fa057c0af0342 0x1cdc19d80d70fea) (w 0xebc03b83e9114a 0xccc1b284a9074e 0x1fd40d541a18552 0x29c00089bd01ae)))))))) (q (q (q (q (q (q (q (w 0x11240d084790a2e 0xd940f583af075a 0xaa419980a70256 0x6861d380af0002) (w 0xf1406b85d1027d 0x68414a83370e6e 0x12a41998365014e 0x4154811b075e)) (q (w 0x252a09fc3a7015e 0x2e441d84a50336 0xf142e8812512b6 0x12a400780d709ba) (w 0x408d8171075e 0x1c7a05cc0a7074e 0xa6c148898313d2 0x12a405380b90e6e))) (q (q (w 0x4fc05782a902e2 0x12a4057800102de 0x5f446d40af874e 0x4ac3ec40cd819a) (w 0x63c06680a70172 0xeb433d82a90002 0x7ac1d380af0bb6 0xf1442e86428173)) (q (w 0xb4435b40cd8cc2 0x3340b482ad05be 0x133c377851f0a02 0x29c06b878f01e2) (w 0xeb433d82a90952 0x15b403781eb0bb6 0x16cc0f386110172 0x3361d383af015e)))) (q (q (q (w 0xccc35e822d1059 0x2e42b6806f019a 0xebc05785b30c22 0x2be0f381d7074e) (w 0x9dc27987790e89 0x12a41f8814f00de 0x3cc07385848173 0x2e430784bd11fe)) (q (w 0xfc40a781e702e2 0x23fc2ab40b98952 0x2e42b584bd032e 0x7ac08d806902e2) (w 0x53c154815f014e 0x17f425482c107e2 0xe9c05784930002 0x27bc2524087810e))) (q (q (w 0x5e40a686e1015f 0x114419a83e907e2 0xaa40b884a9010e 0x28bc1a840878e66) (w 0xc140f584508173 0xeb41d387e0819b 0x14005804881cf 0x1a402a829e8093)) (q (w 0xa1407e891280ab 0x1b840b88a4680d3 0x1b840b884a281fb 0x4ac22280148257) (w 0x50420a802a8257 0x12a421c80e68057 0x13f2073c17b02fe 0x43a09fc733019a))))) (q (q (q (q (w 0x23409f810f801e 0x20ac04383a70002 0xb4a046c7330256 0x99c4ea802b03ba) (w 0x60425281410322 0xe9c2548285037a 0x21c07e86e102e2 0xc08d805501ce)) (q (w 0x23404f8019003e 0x1ccc066812b1056 0x5cc0e9402b875e 0xcc08d84a9059e) (w 0x21c07e83ad087a 0x1a1449240558dc2 0x1540e689010f5e 0x1b404383ad074e))) (q (q (w 0x23404f80090676 0x5f439980cd1056 0xebc09585fd0056 0x1540e387e080ab) (w 0xae1d683a70056 0x1561488415044d 0xe5c03a858b134d 0xeb426c808d863e)) (q (w 0x11440eb83a7075e 0x39c07e87331056 0x1543f0409f8256 0x42548171094a) (w 0xac1a083a7013e 0x10f437080330256 0x43a015c11b075a 0x1f8202ac0dd01d6)))) (q (q (q (w 0x4fc0048359082a 0x10f401983a7013f 0xeb40b886e1094a 0x20ac02a8267031e) (w 0x21c066802b065e 0x13ea02ac733075e 0x27a066c1410e96 0xcc1d3805504e2)) (q (w 0x1b84252802b087a 0x1561d6873302e2 0xa8416981c70f71 0xe9c254805506f2) (w 0xac0a080fd0236 0x1560b886e1094a 0x50425487b905a5 0xa840b886e1094a))) (q (q (w 0x46c02a800106f2 0x27e01583a701fa 0x232073c14105a5 0xa8404f80e7039a) (w 0x129402a800106f2 0xcbc228882b03ae 0x5c41d383af0056 0x3f439986e10236)) (q (w 0x15617b82628057 0x15602a88f7014d 0x79c12d82850119 0x402a801503ae) (w 0x12940cd816c80ab 0x142c057818903ce 0x1ccc07e802b00aa 0x10f404386e10066)))))) (q (q (q (q (q (w 0xe9c1d783ad0952 0x128c370402b82e2 0x15609287ca8067 0x21e2518443019d) (w 0x1b8400a84430945 0x1afa015c02b02e2 0xac0b888d5074e 0xeb4251896c811b)) (q (w 0x25b204fc08d02e2 0xac1d6809f08ba 0xeb43f9409f811a 0x1c0a046c09f011a) (w 0x137c3608647045a 0xd7c3ff802d072e 0x1d414a834706ba 0xb6370839b0a82))) (q (q (w 0x53c0a982bb0961 0x88c2418454813f 0x75c123840f092e 0x17c15340e7802a) (w 0xac413382b30232 0x12843ad89230eae 0x111c016809f01ce 0xe6c01c8295088a)) (q (w 0x1d43998015073a 0xc4c19e401b8036 0x1f5a016c325068a 0x1d437085490fba) (w 0x1ccc36e801503ce 0x54222803281cf 0x9c22440eb8dba 0x464123812d01d6)))) (q (q (q (w 0x1d74106806f134e 0x8b41a381d701ce 0x79c03a835f072e 0x115439986dd002a) (w 0x12c370835b06ba 0xac025835b0786 0x1b7400a86e103c6 0x108400d40278e66)) (q (w 0xb415985fd0062 0xe41cd875700fe 0x540f1802b0096 0x9c37086dd0e66) (w 0xac01383c106fe 0x1b74399801503c6 0x132c3de401b86fe 0x1114251402782a6))) (q (q (w 0x20bc07a89a6805b 0x1de42a487c7072e 0x79c03a84f30eba 0xadc2a3844908a6) (w 0xcf4165879f08aa 0x1b84015833f00da 0x1b74399801503c6 0x10aa018c01b0a26)) (q (w 0x12ac0178285085e 0x1d4111822b048e 0x1ccc36e801503ce 0xbc018820c805f) (w 0xb2c3cf8455094a 0x1d40eb82b70566 0xcf419f806d03ce 0x78c370802b01d6))))) (q (q (q (q (w 0x3f636e8733002a 0xaac43f866f0a8d 0x12c075833d01fa 0x540f186e10056) (w 0x3ae1bf86dd0e66 0x17f207ec4250339 0x79c03a842b013e 0x43e39986dd002a)) (q (w 0x13c429b83d90961 0x1fc2fe809f0422 0x79c03a81d702b6 0xcf4156833f00da) (w 0x1ccc00a81e30056 0x10740ce407f8dba 0xb6420a854100fe 0x129422a84450886))) (q (q (w 0x3ac1508a470946 0x144c36e80150dc2 0x111c42d40eb8036 0x4cc0df411b8a8e) (w 0x11415e82ec8257 0x12c095818f0e6e 0x540f1802b03d6 0x12aa096c6dd0e66)) (q (w 0x1ccc00a81e30056 0xdc209fc6dd0267 0xcfc1a184450566 0x75c025821100da) (w 0x79c03a81e30056 0x46c43f837f0e66 0x1b8400a80eb0072 0x1fc22a414d8dba)))) (q (q (q (w 0xb6c2508853088a 0x109400a811b0542 0x3ac01c84210a82 0x1c9a03fc6e10dba) (w 0x1b425080f11246 0x11fc1a18445134e 0xaac1d182b30062 0x78c015804b00fe)) (q (w 0x21fc00d837f0e66 0x108437080150236 0x1b740758039027e 0xc60a684f30ef2) (w 0x8ac111878108a9 0x1b840188247081e 0x540f3807503ae 0x4b2018c6dd0e66))) (q (q (w 0x53c04f85fd0852 0x3ac01c811b0062 0x1b7400a81e700ea 0x67428940318e66) (w 0x108c28a407f8036 0x27e21b801b0a26 0x540f3802700e9 0x1502013c7330dba)) (q (w 0x17f4013881f00fe 0x540f1802b013e 0x1fe09f86dd0e66 0x10a42108547021d) (w 0x1fe09f807f084a 0x129425180a108a9 0x27e36e86e1148e 0x75c11184ed0415))))))) (q (q (q (q (q (q (w 0x1b7400a81e700ea 0x150404f83810e66 0x114c29783b68143 0xa1445c856108aa) (w 0x1b8404f83810142 0x27e25885410dba 0x8a422a8365072d 0x75c123840f0456)) (q (w 0x1b7400a81e700ea 0x28603f80310e66 0x27a075c4290bf9 0x144c2a080a101fa) (w 0x1fc01883470036 0x82c3ae80e6813f 0x10541ac802f072e 0x12c28284a508aa))) (q (q (w 0xdfc0f3807503ae 0x107c03f8031068e 0xac04f84210072 0x1ccc00a81e30dc2) (w 0x1d7443a402f8dba 0x2aa050c73b0456 0x91c050845506c2 0x108443f8039005e)) (q (w 0x1b840eb809f1312 0x1b7400a81e700ea 0x1fc01883470e66 0x540f1802b0956) (w 0x92015c6dd0e66 0x1ca2017c0850082 0x123a018c0c30322 0x6d4133407f940a)))) (q (q (q (w 0x93c1b48050813f 0xe641ce8143028a 0x66c25640a18736 0x183c06385b08157) (w 0x39e0908758818f 0xba416a80ab0831 0xe34060823110d2 0x2e407a80f300da)) (q (w 0xeec1cc839d0952 0xe9c1d585b10772 0x143a05cc65f0d4a 0x14405f85d100ce) (w 0xa04314822300a3 0x16c42c8864104da 0x1aac05c86ef0a02 0xee41dd839905ea))) (q (q (w 0xeac1ce83a90cf2 0x2f40ff80b680cf 0x16e02d850e8173 0x161c3e182f704cd) (w 0x5ec06080c90196 0x99c02f82628193 0x1744029826480bf 0x169205bc0b70172)) (q (w 0x16c0eb82150fa2 0x88c2d480b700da 0xeec1cc85a700a2 0x2de1ce83ab0772) (w 0x161205cc44d0db9 0x1f406086dd10d2 0x23fc07a80f30b1e 0x9fc44d85010dde))))) (q (q (q (q (w 0xee4028839d074e 0xeac1ce83990776 0x14603380b70e66 0x5240868491039d) (w 0xc9a033c3a70296 0x20c00880070152 0x4615c839e800f 0xeac143800709de)) (q (w 0xee41cc839d074e 0xeec02880a11492 0x1c03386a4800f 0x12c02883bb0142) (w 0xa240558814800f 0x2052028c083028e 0x20c4a88067872a 0x1b7420189ac8143))) (q (q (w 0x28414381f90402 0x18c43540a18b62 0x100c17d8499046a 0x1b5c06486dd089a) (w 0xee400380510142 0xa240a583ab073a 0xa1c125820103f2 0x342031c3a70776)) (q (w 0x113420182fb1092 0x30421f40ab8dae 0x1ab4063862904ca 0x183c357856b0156) (w 0x7e410080630b22 0x1b5c14382230496 0x1440508083023a 0xe741dd83b9000e)))) (q (q (q (w 0x12da031c3ab074e 0x18c041810d00ce 0xeec1dc800700a2 0x269a028c6dd074e) (w 0x13419540638756 0x4742ac85af069e 0x201c1cb404d8b4a 0x1d422a8a5b0a9e)) (q (w 0x6b453f845303ce 0x1c36e80630aa2 0x162a033c3a70732 0x5403a839703ae) (w 0x14e406180c48143 0x28612e80a10157 0x151c05083fd0f3d 0x12c3ab83b900ce))) (q (q (w 0x1c0288063096e 0x19e1d386dd021a 0x88c3c080ab063d 0x28403386d68143) (w 0x12dc02880070772 0x19e36e83a7021a 0x1cca050c3fd0ead 0x115c410406780ce)) (q (w 0x2de0eb80148157 0x47418f87ab048d 0x16c0aa82208187 0x1ccc06181e70062) (w 0x1c1ce83a70756 0x2ac0a0806300a2 0x1e1dc86dd00ce 0xe9c36e845d0819)))))) (q (q (q (q (q (w 0x1b72003c733000e 0x66c4c54051887a 0x1c252808301ce 0x291c041881480c7) (w 0x19e00388d5023e 0x1382061c0ab0205 0x1b72062c7650272 0x1c45387650186)) (q (w 0x1c23d84a28187 0x28d40478546818f 0xe9c22b8a7f012a 0xd9c36e80070eca) (w 0x177a047c0c3018e 0xdec26e81d70092 0xa141118177105a 0x126c06681c500ce))) (q (q (w 0x117406287650752 0x1c39986dd0946 0xe9c36b807d0756 0xfac01387ae8093) (w 0x1f4254817d02ea 0x20b2033c3a70dae 0x75c03382850446 0x12404380cf0bfa)) (q (w 0x1b74251845d018a 0x1b5c03e80070e66 0x73437a4049874e 0x1244d34067882a) (w 0x19c47140498756 0x1d9425480490c12 0x314041845b094a 0x1ccc36e84a308ba)))) (q (q (q (w 0x1c6a024c39f000e 0x83202dc1e700b6 0x8ac03e81a309c6 0x19e36f85bb0c32) (w 0xe34227822b0ee1 0x269c24a86af0c1e 0x18641158a5e810f 0x1b5c04386df0b76)) (q (w 0x99c0eb80c1010f 0x23c024824704c6 0x30e1d583a70e66 0x1292063c1c70021) (w 0x314025845b1486 0x1c3b284a308ba 0x32639986dd0952 0x31406780c70022))) (q (q (w 0x1ccc36e84a308ba 0x30c3998261000e 0x16c41c681d0818f 0x19c0d1849509ce) (w 0x71c06440678dae 0x1b74251845d018a 0x17f400880070e66 0x31c13281d700ce)) (q (w 0x12412380c30306 0xeac1d38733011e 0x123c0bd89988023 0x1c6c018805b00fe) (w 0x314025801103ce 0x12a436e84a308ba 0x4639980070756 0x1ccc00886e9015d))))) (q (q (q (q (w 0x21c1234031800e 0xeac0978a4700c6 0x75c4f484e9074e 0x129439680c1015e) (w 0xc43998011000e 0x61c26484c4800f 0x2b418781f300ca 0x134c266804f096a)) (q (w 0x162c00b834f01ea 0x1162008c22d00de 0x5e132826703c6 0xc636e81e30029) (w 0x1b5c03a8a5f134d 0x184452f85b28093 0x99c0608048809f 0x12611181d703da))) (q (q (w 0x6fc41b802305d9 0x1b7202dc3b1008e 0xdbc1664063811a 0x19622b81b90f02) (w 0x21a2033c0710db9 0x79c415839100c2 0xc01f831a80c3 0x1c61da833c80df)) (q (w 0x1fe15185d104f5 0x18442b687110d79 0xfe01f852a810f 0x8fa047c22d041d) (w 0x4844e040ad869e 0x291c050879e815f 0x3e402088d08143 0xb4c150828a8187)))) (q (q (q (w 0x25241308014818b 0x32604188e2818f 0x1e843b582af0309 0x72c2c589b30192) (w 0x1b5c0eb81a90eb6 0x20c14282230266 0xcac1f7815c8193 0xd3c10684f30a4a)) (q (w 0x6a406485c10b4a 0x5fc444801d02d6 0x99421d81d70e6e 0x63c11181b1018e) (w 0xf140e586d71292 0x20c08e82850eb6 0x1014045401d8266 0x1d6c11e817704c2))) (q (q (w 0x6f4061801c818f 0x2524099818f018e 0x761448285078a 0xabc026c04d0b81) (w 0x26cc27b40c38dae 0x6140b580c30b16 0x3e40eb811d0352 0x6d404f82630182)) (q (w 0x10a421e825f0dae 0xa84161409f884e 0x4ec252802505a6 0x22c1308127035a) (w 0x26cc3b540c38c2a 0x20c36b81a90b16 0x1cdc01282ad009a 0x28c061826503ae))))))))) (q (q (q (q (q (q (q (q (w 0x20c111843d04be 0x263422b849b0e96 0xa1430a808b02ee 0x13408c87e0809b) (w 0x5dc04f81b7031e 0x1d2c4c6808b08ae 0xa2414282230936 0x39430a84230852)) (q (w 0x24a026c083084e 0xb204fca4707b6 0x454024402d87b6 0x99c131809f0a7a) (w 0x3940268189144a 0x12614482850106 0x1241e2874b0039 0x11ca00ec2850936))) (q (q (w 0x67c26683d70e02 0x114c2d580ef0a42 0xa6420180f90cce 0x88c0638261037a) (w 0x26d433982910512 0xa540498009001e 0x15940398013052e 0x1b5c142849b0e96)) (q (w 0x304041801d0c12 0x257c28e80a68093 0xc344bf404d84c6 0x9940eb858b0b56) (w 0x1340638049037a 0x1d6c24d874b0aca 0x4c14482850446 0x12600e80830c12)))) (q (q (q (w 0x3040eb8a5f0b55 0x14f421d8263022a 0x182411181410312 0x944385404d8106) (w 0x195c3368453055e 0x108c03980950cce 0x15944da84270852 0x19cc026874b0092)) (q (w 0x3c00986090126 0x7414b8009052a 0x20c36b82850512 0x22a00ec75b0936) (w 0x7240e281c109f2 0x16c200ec6dd003a 0x115c4c54049901a 0x1360418747032a))) (q (q (w 0x1d44d380ed08a9 0x27e22b8095872e 0x137c04980a10a8d 0x20c3ad83bf013e) (w 0xc1c13181d70182 0x16406e800f0af2 0x13413388fb000e 0x6ec40a40598dba)) (q (w 0x51c04182870512 0x291c243898a813f 0x2860a08083094a 0x7436e809f00b2) (w 0x37400780ae80b3 0x1d6422c839d11f6 0x51c3ad8121002e 0x28e27480070dba))))) (q (q (q (q (w 0x164282853d1175 0x7da02cc0830146 0x5c04f80af0012 0x13a402c81190216) (w 0x2636e875b000e 0xe8c14e87130e6d 0x12841e7845b06e6 0x94c0cd805304c6)) (q (w 0xa24085801708b2 0x45423f8759050e 0x436e81470eb6 0x170200bc009003a) (w 0x13c0b3861f14be 0x1c5c525854e80a7 0xd2c1c0847113d2 0x1b5c05b804f00a6))) (q (q (w 0x94c11180170012 0x24fc30840538106 0x75c252838102ce 0x30413382650332) (w 0x5c00486d700a6 0x1c5a029c0830446 0x63429a872301e6 0x75c13380c1009e)) (q (w 0x22cc20187470702 0x1b5c02984530946 0x5c04180090dba 0x81c07a404f8446) (w 0x187c10485c080a7 0x1b5c1118253009e 0x5c00e80830bfa 0x16637286bc809f)))) (q (q (q (w 0x844492842500d1 0x1640c6861100fa 0x133437784b90a5a 0x24042fe80f30106) (w 0x214c06083810956 0x6540cd8267094a 0x1e1414288bb03ae 0x1b5c0008017009e)) (q (w 0x5e00486dd003a 0x59c1cb822d00e9 0x13e22984550a26 0x28425088530702) (w 0x1b5c14288bb0336 0x5c004801d0106 0xf8c01240598dba 0x3dc255813507c2))) (q (q (w 0x23ec07d80db01f2 0x24c2a389d704ce 0x51c12d8a47005a 0x16400482670282) (w 0x5c0268263013e 0x2632004c0830dba 0x5e282800908ae 0x236414240258dba)) (q (w 0x136041836c805b 0x17ec0a9822d0ae1 0x16e2029c7af00a6 0x16942de85c1012e) (w 0x20c02980598ab2 0x10b422983de80a7 0x133c38084bb08da 0x185c07a83f5099a)))))) (q (q (q (q (q (w 0x14c4d9861f0c36 0x14e2fe811d00b2 0x7436b804d0232 0x182a026c083004a) (w 0x185c3b582af1002 0x9436b89b30abe 0x136041804d000e 0x60c02cc4b904f1)) (q (w 0x54c07a81a7099a 0x25e0eb80ce80d3 0x1b642b8822d0b16 0x94004804d00d2) (w 0x46408e801d0bfa 0x13608c89a70106 0x13414381931029 0x136012801d0106))) (q (q (w 0x8040fc84030db9 0x20c1438815013f 0x27c01640a1804a 0x74029402d803a) (w 0x14e04186d7004a 0x1ad435c83f5010d 0x183a043c6bd124a 0xf4468409f80f6)) (q (w 0xb64173804301f2 0x129446682d3053a 0x13c4c6403d8012 0xb4004803d0702) (w 0x20c36b8025009a 0xeda016c0530142 0x1db429682f90e56 0x26e401682ad0656)))) (q (q (q (w 0x13400e85fd010e 0x11fc04186d7004a 0x186a016c0530eb6 0xb417c857500e6) (w 0x13400e85fd010e 0x1f8404186d7004a 0x10841d2402d809a 0x10e1798567007b)) (q (w 0x13e041811d005a 0x14e179803d0c15 0xb402780730106 0x13e041811d0dae) (w 0x1b5c02787ef0c21 0x16ca027c04d0106 0xabc33d803d00d2 0x83c27985250656))) (q (q (w 0x1ad4308856d045a 0xb42fe86bd124a 0x1b5c02680251372 0x21e027801d0106) (w 0x1daa051c069134d 0x28c2dc86d90022 0x2842fe812301be 0x1b5c02680251372)) (q (w 0x20b2008c04f003a 0x16e436c822d012e 0x1c8c3a289a6812f 0x25c157832b0a4e) (w 0x944dc80090022 0x13c00e86d7009a 0x8b401e86888023 0xf417e8688812f))))) (q (q (q (q (w 0x13cc3ae85310a92 0x54c1798097041e 0x944dc802d0bfa 0x21c027801d009a) (w 0xf4340404d8022 0x21c0168011009a 0x4402180868023 0x1a42ac403d805a)) (q (w 0x17f40088571007a 0x1692008c04f003a 0x21c36b855f013e 0x4402980110106) (w 0x46041802d010e 0xb600884250749 0xe040598139019d 0x14b417c83b70c36))) (q (q (w 0xb42d280f50dde 0x44004801d0eb6 0x20c30586d71366 0x7f44c6402d804a) (w 0x4201ec0cf119a 0x182c01686110f3a 0xe9408e402d8106 0x443058425005a)) (q (w 0x207c30d402d8106 0xbcc30882f5000e 0xb601680830022 0x22a021c4070db9) (w 0x4400480430166 0x16f417785ac809b 0xc04259880d0b6a 0xab4195832d0616)))) (q (q (q (w 0x1d5c146840107da 0x53c09481510a4e 0x23f4024800f0052 0x1b5c0c181910f8a) (w 0x1e7408e802d0eb6 0x20c2fe81190022 0x263422d80c5094a 0x1c026801d007a)) (q (w 0x252007c0250012 0x22c00782670182 0x263401e81fd0886 0x46402680250012) (w 0x33c0eb8083003a 0x144a007c009003a 0x284026800f0986 0xa1c1e584aa801f))) (q (q (w 0x3c00e80090baa 0x249403e87c88023 0xbe425740258c22 0x3cc2678363034a) (w 0x17f40418901004a 0x9421287e0804b 0x30408a81210dae 0x175400e82870022)) (q (w 0xf9a012c009001e 0x10bc04580cf04c2 0xa140088025039a 0x3c00e80090baa) (w 0xbe44c0861a8023 0x99c0c185fd0106 0x944c08610804b 0x60c2fe80831202))))))) (q (q (q (q (q (q (w 0xc6405d402584ce 0x166c00183a30152 0x7840fd84a1082a 0x734181813903fa) (w 0x441338265004a 0xa141438121022a 0x2400784bf0baa 0x20c36b875b003a)) (q (w 0x29f404940098936 0x114436e400f946a 0x7603b86668023 0x14aa012c7490db9) (w 0x14aa014c2d7120a 0xb621487211406 0x1f3a01ec0590999 0x170418681090762))) (q (q (w 0x21cc0d782ec8093 0x8c339842911f6 0xf411b402384ce 0x8c41b403d8762) (w 0x53c0d7803d0052 0x21cc06080830c3e 0x19cc214826711f6 0x118c01f81be8047)) (q (w 0x8e21488fb0046 0xb403e83ad0d39 0x187a011c8fb0046 0x124133802301d2) (w 0x8e47d842904ce 0x1400a87370db9 0x1c370400b8016 0x115c04e8a468053)))) (q (q (q (w 0x412b402d8dc2 0x66c20d894b00ca 0x12a44fa84a30942 0x23400b83cd052e) (w 0x1cc0ec4017800e 0x88c0bb839707de 0x3c1ff8255068e 0x1d437080170156)) (q (w 0x12a401684470886 0x79c36b81d70062 0x3e04680150e66 0x3e00785470059) (w 0x1b7200bc1df0db9 0x115c36e402d8892 0xfe0f586dc807b 0x1b72024c5e90db9))) (q (q (w 0x23d436e404d91d6 0x14e3cd86dc809f 0x1b7202cc9830db9 0xe4436e4065948e) (w 0xe601c86dc80d3 0x1b7203bc0d50db9 0x206c36e407d8876 0x22e25b86dc810f)) (q (w 0x1b72046c0930db9 0x58436e40938f3e 0x25e1ee86dc812b 0x1b7204ec0ab0db9) (w 0x272c36e406180c2 0x3e00786dc813f 0x13e027846704cd 0x192050c0090c41))))) (q (q (q (q (w 0x15c0084095812a 0xc8c10187f500d6 0xa6c208801c8023 0x8bc1b9401d8952) (w 0x1ae3cb85fc80af 0x1392051c76f08e9 0x2a400c80210006 0x17418382a50106)) (q (w 0xa9418340038056 0x17405282930033 0x1cca052c02b0106 0xdc01a80a784ce) (w 0x29404480190526 0x1b5a00cc05d0006 0x1b41568339065a 0x8ac123403585f6))) (q (q (w 0x21dc004820d08aa 0x1d4370873303ae 0x258414a806d002a 0x17418382a3054a) (w 0xd429384f50672 0x5201ac37f0106 0xa3a01bc295121e 0x660018019006a)) (q (w 0x258418383170065 0x17400c80370132 0xdfc15540038006 0xce1bf87568033) (w 0x4da01ac37f1141 0xdfc04d403786fe 0x1b61bf807c80bb 0x22a03ec37f01ad)))) (q (q (q (w 0xdfc006408986fe 0x22e1bf84d0801b 0x1972047c073011d 0x6f204cc669092a) (w 0x26e2138159038e 0xeca01cc03900c9 0x151c03040a580c6 0xe0c2a140a980c6)) (q (w 0x26e204cc099070a 0x58c04f40ab801e 0x23e0a9808e813f 0xedc1c381f50131) (w 0x1bbc380852d08e2 0x2664228a5f099a 0x4aa04bc063012d 0x22c13340af8852))) (q (q (w 0x812045c0d310ae 0x4c204ec093013a 0x5f41f740b38096 0x2437040b782ea) (w 0x2e205dc02b0e66 0x14d422984f50a46 0x17f205cc3b702ce 0x18c05540c38312)) (q (w 0x1c031864e8157 0xd3c52a40c58156 0x3c0558007018a 0x1e055800706a6) (w 0x2e429682fb09b5 0x130443a40ab876e 0x1cc055838103ae 0x11543708075002a)))))) (q (q (q (q (q (w 0x8cc03186d7000e 0x2449d40b98106 0x2437640c58b52 0x31e35786510916) (w 0x91a050c0a10c09 0x44c04540098012 0x2ac00489390716 0x3140508073045a)) (q (w 0x2e4063807b0916 0x1c04186d70e66 0x2ec320400780c6 0x1e28980b9000e) (w 0x1a004c0bb048d 0x1e00783970052 0x58c11c80170435 0x2040594017800e))) (q (q (w 0x288c0ed8091043e 0xb843d04073800e 0x62c044407b8136 0x5c039809f0f52) (w 0x5e03184a902c6 0x2512021c0630085 0x6240e182d700be 0x1ec0418043006e)) (q (w 0xc601887328087 0x1640188375006d 0x4254807b0086 0x130c0528733000e) (w 0x30431d8098806f 0x13fc2ec85c90696 0x1b41bb8a25129a 0x6240e182d70046)))) (q (q (q (w 0x1ec018807d0112 0x29404186d70952 0x1c000873300a2 0xb9a011c03700c6) (w 0x5941f7841107ca 0x9c403b82bf008a 0xf542548143003a 0x62416b80768087)) (q (w 0xf54031801d0112 0x2dc01d401d8086 0x1ea403b84a9057e 0xdc011801d02b2) (w 0x1c00084a9014a 0xc7402b401d8e66 0x41405e80b50f72 0x6240e1821901fe))) (q (q (w 0x18c25482590112 0x1c00080170e66 0x1c00080310162 0x741d887e1003a) (w 0x151c04b4017801e 0x8e0c480e8803b 0x5b413a8a2501b9 0x2240c4802300de)) (q (w 0xc600e80630952 0xdca01bc04b0275 0x2fc462804d056a 0x154001802d0022) (w 0xec022817b024a 0x405280630276 0x151c025800b000e 0x7401880a900de))))) (q (q (q (q (w 0x1ccc0038001014a 0x36409a4011802e 0x1843748955010e 0x1f2a016c00700c6) (w 0x9d406c810101f6 0x624016825902da 0x3400380630112 0xda016c4a9003a)) (q (w 0xb4254801d001a 0x1c0008733002e 0x4c00540318022 0x1fc16140438e66) (w 0x1040ab805d005e 0x10c0348031010a 0xec400e802d0a8e 0x403184a90022))) (q (q (w 0x3c00b8733000e 0x129407180e08023 0x2bc00f86e1000e 0x1b412c804b027a) (w 0x66c03e8a2504c6 0x12a4052802302da 0x7403180890312 0x439980170022)) (q (w 0x1c2a00fc00f000e 0x11541a5822b0a96 0x12c42a080750012 0x18c36b856108a6) (w 0xdc01d81c70dc2 0x7c054806f001e 0x43998017014a 0x4c03b400f800e)))) (q (q (q (w 0x4400780050027 0x1600380010e66 0x1272007c107000d 0x3400780130166) (w 0x74002811101a6 0x425480170022 0x2ec2898733000e 0x1640f80018052)) (q (w 0x158a003c00105c9 0x4255400d815a 0x17f4000892e801f 0x4e00082ec8023) (w 0x245200bc45f0031 0x4038401d8002 0x8e00083c2803f 0xa629384f5011d))) (q (q (w 0x1f82016c00100d5 0x44004007800e 0xc60008942805f 0x1d3201bc00105d5) (w 0x4033403b8002 0x10e00081d48083 0x8a000c0010139 0x11c2fe40238066)) (q (w 0x11607285fc8067 0x17f2023c8f30bf9 0x1e542fe40318062 0x7600e85fc809b) (w 0x17f2009c0130bf9 0x16c2fe40438086 0x15603785fc80a3 0x120a027c04f0bf9)))))))) (q (q (q (q (q (w 0x3200bc3fd002e 0xd3c051400d8506 0xc202bc2af015a 0x5c2424031822e) (w 0xc0004017806a 0x4c01b82c68003 0x2584032400381d6 0x1cca01bc08d0027)) (q (w 0x984399405981b6 0x176061873280b7 0x1cca01fc03f0e65 0x7dc39940418082) (w 0x15602a873280bf 0x1cca005c00b0e65 0x297c36b404f809e 0x269c01581d70456))) (q (q (w 0x115400a800900ea 0xac005803680c3 0x7401687e08017 0x16e02d8014805b) (w 0xa021c043009d 0x15402680470042 0x1b82001c02b0066 0x862a3800b8016)) (q (w 0x1d74229854908dd 0x75c1158855131a 0x12c42a080750dae 0x269c22a80150012) (w 0x1b8402e802d0036 0x194a019c0a7003a 0x30403040478912 0x11400540338066)))) (q (q (q (w 0x142005c033001e 0x2c075800300b6 0x10c02b83968007 0x150403a822b07ea) (w 0x115400484b1086e 0xc005802b0dae 0xc41cb400f803a 0x1d411583f500ae)) (q (w 0x12c421b805f0a82 0x1b5c01684550012 0x3c02c80030056 0x3432840038016) (w 0x8400e80028017 0x2a001c0110106 0x2e2b186490052 0x1e429381d71079))) (q (q (w 0x19241418153069a 0x18140018935000a 0x190c01586d70612 0x254023400d8ac6) (w 0x3e006864b0ed2 0x1400d800b0dad 0x3400786510ed2 0x2e04180030c0a)) (q (w 0x1e41cb81d709a9 0xac36b8075001b 0x4a005c0830016 0x3e029808d007e) (w 0x24015800d0dad 0xb740208074801b 0x2e05d800b001a 0x7c01288230dad))))) (q (q (q (w 0xff400c8049062a 0xd400b80930446 0xf403284ad05b6 0xe2006c6e10016) (w 0xfc01b83650002 0x60058053011a 0x3603a800d0041 0x269a000c5470001)) (q (w 0x75c0d9400d801a 0xac00a822b0dae 0x1d4006800908aa 0x1afa004c083134e) (w 0x14003400d8afe 0x1d2000c001000b 0x5422a802703ca 0xc000864d000f))) (q (q (w 0x3a000c00d000a 0x142a386e10072 0x340038958801b 0x40178003000a) (w 0x45c01d80228003 0x1b8400580090002 0x2580bb0106 0x0)) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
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
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2295 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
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
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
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
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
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
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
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
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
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
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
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
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h6 h7 h8 h16 h24 h59 h61 h94 h95 h109 h117 h123 h125 h128 h136
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u7 := negOk (f:=f) (i:=7) (fun eq => h7 ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u136 := negOk (f:=f) (i:=136) (fun eq => h136 ((endpointIff z 7 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u4 := (R (R (R (R u8 (R (R Z374 u6 6) u7 7) 8) u16 16) u24 24) u136 136)
  have u40 := (R (R (R (R u8 (R (R Z377 u6 6) u7 7) 8) u16 16) u24 24) u136 136)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u36 := (R u40 (R u34 (R u4 Z1812 4) 34) 40)
  have u104 := (R u40 Z2011 40)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u55 := (R u63 (R u61 Z3238 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u68 := (R u4 Z141 4)
  have good : Claims4 f s2577073 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u82 Z1329 82),Z2683,Z4031⟩,⟨Z541,(R (R (R (R Z1631 u16 16) u24 24) u31 31) u64 64),(R (R Z3119 u123 123) u128 128),Z4108⟩,⟨Z763,Z2077,Z3614,Z763⟩,⟨(R Z1021 u68 68),Z2329,Z3942,(R Z1021 u68 68)⟩⟩,⟨⟨(R u65 Z129 65),(R (R Z1393 u95 95) u123 123),(R u127 Z2840 127),Z4049⟩,⟨Z560,(R u98 Z1735 98),(R (R (R Z3225 u94 94) u125 125) u128 128),(R Z4124 u109 109)⟩,⟨Z822,(R u98 Z2161 98),Z3716,Z822⟩,⟨(R (R (R Z1151 u24 24) u31 31) u55 55),Z2375,Z3962,(R (R (R Z1151 u24 24) u31 31) u55 55)⟩⟩,⟨⟨Z343,Z1427,Z2946,(R Z4069 u109 109)⟩,⟨Z618,Z1792,Z3341,Z4142⟩,⟨(R u82 Z906 82),(R Z2220 u123 123),Z3832,(R u82 Z906 82)⟩,⟨Z1210,(R (R Z2482 u104 104) u128 128),Z3979,Z1210⟩⟩,⟨⟨(R u65 Z450 65),Z1490,Z3004,Z4086⟩,⟨Z701,Z2002,Z3536,(R Z4161 u117 117)⟩,⟨Z960,Z2257,Z3924,Z960⟩,⟨Z1267,Z2632,Z4006,Z1267⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1349,Z2693,Z4037⟩,⟨Z545,(R (R (R Z1656 u94 94) u95 95) u128 128),(R u63 (R u61 Z3126 61) 63),Z4112⟩,⟨(R Z773 u95 95),(R Z2115 u109 109),Z3619,(R Z773 u95 95)⟩,⟨Z1051,Z2333,Z3947,Z1051⟩⟩,⟨⟨Z194,Z1400,(R u127 Z2852 127),(R Z4055 u109 109)⟩,⟨Z564,(R u98 Z1742 98),(R u127 Z3260 127),(R (R Z4128 u109 109) u117 117)⟩,⟨(R u18 (R u1 Z833 1) 18),(R (R Z2193 u47 47) u59 59),Z3745,(R u18 (R u1 Z833 1) 18)⟩,⟨Z1156,(R u127 Z2416 127),Z3966,Z1156⟩⟩,⟨⟨(R Z348 u72 72),Z1432,(R (R Z2959 u123 123) u125 125),Z4073⟩,⟨Z622,(R u98 Z1827 98),Z3439,Z4148⟩,⟨(R u82 Z912 82),Z2224,Z3858,(R u82 Z912 82)⟩,⟨Z1217,(R Z2539 u117 117),Z3984,Z1217⟩⟩,⟨⟨(R Z509 u66 66),(R (R Z1498 u94 94) u125 125),Z3017,(R Z4093 u117 117)⟩,⟨(R Z723 u94 94),(R Z2007 u104 104),Z3543,Z4165⟩,⟨Z964,Z2262,Z3929,Z964⟩,⟨Z1277,(R Z2641 u123 123),Z4012,Z1277⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z1367 u31 31) u59 59),Z2699,Z4041⟩,⟨Z550,(R u98 (R u65 Z1689 65) 98),(R u63 (R u61 Z3136 61) 63),Z4116⟩,⟨Z804,(R u34 Z2137 34),Z3635,Z804⟩,⟨(R Z1072 u117 117),Z2343,(R Z3951 u109 109),(R Z1072 u117 117)⟩⟩,⟨⟨(R u65 Z233 65),Z1412,Z2898,Z4061⟩,⟨Z598,(R Z1769 u36 36),Z3321,(R Z4132 u109 109)⟩,⟨(R u82 (R u65 Z862 65) 82),Z2200,Z3762,(R u82 (R u65 Z862 65) 82)⟩,⟨Z1167,(R u127 Z2428 127),(R Z3971 u109 109),Z1167⟩⟩,⟨⟨(R u65 Z434 65),Z1438,(R (R Z2964 u123 123) u125 125),Z4077⟩,⟨Z634,Z1866,Z3465,Z4152⟩,⟨Z934,Z2235,Z3866,Z934⟩,⟨(R Z1231 u72 72),(R u98 (R u82 Z2586 82) 98),Z3994,(R Z1231 u72 72)⟩⟩,⟨⟨Z519,Z1513,(R (R Z3094 u59 59) u64 64),Z4099⟩,⟨(R (R (R Z747 u16 16) u31 31) u47 47),(R u40 Z2019 40),Z3577,(R (R (R Z747 u16 16) u31 31) u47 47)⟩,⟨(R u18 Z972 18),Z2269,Z3934,(R u18 Z972 18)⟩,⟨Z1286,(R Z2646 u123 123),Z4021,Z1286⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z1388 u95 95),Z2795,(R Z4045 u117 117)⟩,⟨Z556,(R (R u34 (R Z1729 u2 2) 34) u36 36),(R u63 (R u61 Z3140 61) 63),Z4120⟩,⟨Z813,(R u98 Z2154 98),Z3644,Z813⟩,⟨(R u82 Z1109 82),Z2367,Z3957,(R u82 Z1109 82)⟩⟩,⟨⟨(R (R Z296 u66 66) u72 72),Z1423,(R (R Z2910 u104 104) u128 128),Z4065⟩,⟨Z614,Z1781,Z3333,Z4137⟩,⟨(R u18 (R Z900 u2 2) 18),Z2211,Z3823,(R u18 (R Z900 u2 2) 18)⟩,⟨(R Z1177 u95 95),Z2462,Z3975,(R Z1177 u95 95)⟩⟩,⟨⟨(R u65 Z443 65),Z1442,Z2995,Z4081⟩,⟨Z656,(R u98 Z1937 98),Z3493,Z4156⟩,⟨Z950,Z2253,Z3919,Z950⟩,⟨Z1248,(R (R Z2619 u55 55) u59 59),(R Z3998 u109 109),Z1248⟩⟩,⟨⟨Z529,Z1525,Z3112,(R Z4104 u109 109)⟩,⟨Z752,(R u40 (R u8 Z2031 8) 40),Z3586,Z752⟩,⟨(R u82 Z1000 82),Z2275,Z3938,(R u82 Z1000 82)⟩,⟨(R u82 Z1316 82),Z2679,Z4025,(R u82 Z1316 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u82 Z1334 82),Z2690,Z4032⟩,⟨Z542,Z1649,(R (R Z3120 u123 123) u128 128),(R Z4109 u117 117)⟩,⟨Z765,Z2093,Z3616,Z765⟩,⟨Z1023,Z2330,Z3943,Z1023⟩⟩,⟨⟨(R u65 Z130 65),Z1394,(R u127 Z2841 127),Z4052⟩,⟨Z561,(R u98 Z1736 98),(R (R (R Z3226 u94 94) u125 125) u128 128),(R Z4125 u109 109)⟩,⟨(R Z825 u72 72),(R u98 Z2163 98),Z3719,(R Z825 u72 72)⟩,⟨(R (R (R (R Z1153 u7 7) u24 24) u31 31) u55 55),(R Z2377 u109 109),Z3963,(R (R (R (R Z1153 u7 7) u24 24) u31 31) u55 55)⟩⟩,⟨⟨Z344,Z1428,Z2947,Z4070⟩,⟨Z619,Z1793,Z3352,(R Z4144 u117 117)⟩,⟨(R u82 Z907 82),(R Z2221 u123 123),Z3848,(R u82 Z907 82)⟩,⟨Z1212,(R (R Z2485 u104 104) u128 128),Z3980,Z1212⟩⟩,⟨⟨(R u65 Z452 65),(R (R (R Z1495 u94 94) u95 95) u125 125),Z3013,Z4089⟩,⟨Z704,Z2003,Z3539,Z4162⟩,⟨Z961,Z2258,Z3925,Z961⟩,⟨Z1268,Z2633,(R Z4008 u117 117),Z1268⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z1363 u31 31) u59 59),Z2694,Z4038⟩,⟨Z546,(R (R Z1657 u95 95) u128 128),(R u63 (R u61 Z3127 61) 63),Z4113⟩,⟨(R Z774 u95 95),(R u34 Z2119 34),Z3620,(R Z774 u95 95)⟩,⟨Z1052,Z2339,Z3948,Z1052⟩⟩,⟨⟨(R u65 Z225 65),Z1401,(R Z2855 u117 117),Z4056⟩,⟨Z565,(R u98 (R Z1745 u66 66) 98),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),(R Z4129 u109 109)⟩,⟨(R u18 (R u1 Z836 1) 18),(R (R Z2195 u47 47) u59 59),Z3756,(R u18 (R u1 Z836 1) 18)⟩,⟨Z1158,(R u127 Z2418 127),Z3968,Z1158⟩⟩,⟨⟨(R Z349 u72 72),Z1433,(R (R Z2960 u123 123) u125 125),(R Z4074 u117 117)⟩,⟨Z628,(R u98 Z1828 98),Z3460,Z4149⟩,⟨(R u82 Z914 82),Z2229,Z3860,(R u82 Z914 82)⟩,⟨Z1223,(R u34 (R u18 Z2561 18) 34),Z3986,Z1223⟩⟩,⟨⟨(R Z510 u66 66),(R (R Z1499 u95 95) u125 125),Z3071,(R Z4094 u117 117)⟩,⟨Z724,(R Z2008 u104 104),Z3561,Z4166⟩,⟨Z966,Z2265,(R Z3930 u109 109),Z966⟩,⟨Z1280,(R Z2642 u123 123),Z4013,Z1280⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1369,Z2753,Z4042⟩,⟨Z551,(R u98 (R u65 Z1692 65) 98),(R u63 (R u61 Z3137 61) 63),Z4117⟩,⟨Z806,(R u98 Z2145 98),Z3639,Z806⟩,⟨(R u18 Z1081 18),Z2344,Z3952,(R u18 Z1081 18)⟩⟩,⟨⟨(R u65 Z237 65),Z1413,(R (R Z2906 u104 104) u128 128),Z4062⟩,⟨Z610,Z1777,Z3325,Z4134⟩,⟨(R u82 (R u65 Z864 65) 82),Z2201,Z3763,(R u82 (R u65 Z864 65) 82)⟩,⟨Z1168,(R Z2430 u109 109),Z3972,Z1168⟩⟩,⟨⟨(R u65 Z437 65),Z1439,Z2965,Z4078⟩,⟨Z647,(R (R Z1903 u109 109) u117 117),Z3467,(R Z4153 u117 117)⟩,⟨Z935,Z2242,Z3868,Z935⟩,⟨(R Z1232 u72 72),(R u98 (R u82 Z2587 82) 98),Z3995,(R Z1232 u72 72)⟩⟩,⟨⟨Z522,Z1514,(R Z3095 u59 59),Z4100⟩,⟨(R (R (R (R Z748 u7 7) u16 16) u31 31) u47 47),(R u40 (R u8 Z2020 8) 40),Z3578,(R (R (R (R Z748 u7 7) u16 16) u31 31) u47 47)⟩,⟨(R u18 (R u4 Z984 4) 18),Z2270,(R Z3935 u117 117),(R u18 (R u4 Z984 4) 18)⟩,⟨(R u18 Z1296 18),Z2647,Z4022,(R u18 Z1296 18)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z1389 u95 95) u123 123),Z2799,Z4046⟩,⟨Z557,(R u98 Z1730 98),Z3177,Z4121⟩,⟨Z815,(R u98 Z2157 98),Z3645,Z815⟩,⟨(R u82 Z1115 82),Z2369,Z3958,(R u82 Z1115 82)⟩⟩,⟨⟨Z340,Z1424,(R (R Z2911 u104 104) u128 128),Z4066⟩,⟨(R Z615 u68 68),Z1789,Z3335,Z4138⟩,⟨(R u82 Z901 82),Z2214,Z3828,(R u82 Z901 82)⟩,⟨(R Z1179 u95 95),Z2465,(R Z3976 u117 117),(R Z1179 u95 95)⟩⟩,⟨⟨(R u65 Z446 65),Z1444,Z2997,Z4082⟩,⟨Z658,(R u98 Z1948 98),Z3495,(R Z4158 u117 117)⟩,⟨Z951,Z2254,Z3921,Z951⟩,⟨Z1260,Z2621,Z4000,Z1260⟩⟩,⟨⟨Z530,Z1606,Z3113,Z4105⟩,⟨Z754,Z2064,Z3602,Z754⟩,⟨(R u82 Z1007 82),(R u61 Z2282 61),Z3939,(R u82 Z1007 82)⟩,⟨(R u82 Z1322 82),Z2680,Z4027,(R u82 Z1322 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1341,Z2691,Z4035⟩,⟨Z543,(R (R (R Z1654 u94 94) u95 95) u128 128),(R (R Z3122 u123 123) u128 128),Z4110⟩,⟨Z768,Z2106,Z3617,Z768⟩,⟨Z1038,Z2331,Z3944,Z1038⟩⟩,⟨⟨(R Z139 u68 68),Z1395,(R u127 Z2849 127),Z4053⟩,⟨Z562,(R u98 Z1739 98),(R (R (R Z3227 u94 94) u125 125) u128 128),(R Z4126 u109 109)⟩,⟨(R Z827 u72 72),Z2170,Z3722,(R Z827 u72 72)⟩,⟨(R (R (R (R Z1154 u7 7) u24 24) u31 31) u55 55),(R Z2380 u109 109),Z3964,(R (R (R (R Z1154 u7 7) u24 24) u31 31) u55 55)⟩⟩,⟨⟨Z345,Z1429,Z2948,Z4071⟩,⟨Z620,Z1795,Z3412,Z4146⟩,⟨(R u82 Z909 82),(R Z2222 u123 123),Z3849,(R u82 Z909 82)⟩,⟨Z1213,(R (R Z2486 u104 104) u128 128),Z3982,Z1213⟩⟩,⟨⟨(R Z484 u2 2),(R (R (R Z1496 u94 94) u95 95) u125 125),Z3015,Z4090⟩,⟨(R Z720 u94 94),(R Z2005 u104 104),Z3540,Z4163⟩,⟨Z962,Z2259,Z3927,Z962⟩,⟨Z1273,Z2636,Z4010,Z1273⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z1364 u31 31) u59 59),Z2696,Z4039⟩,⟨Z547,(R u34 (R u1 Z1663 1) 34),(R u63 (R u61 Z3128 61) 63),(R Z4114 u109 109)⟩,⟨(R Z775 u95 95),(R u34 Z2122 34),Z3632,(R Z775 u95 95)⟩,⟨Z1057,Z2341,Z3949,Z1057⟩⟩,⟨⟨(R u65 Z231 65),Z1404,(R (R (R Z2881 u24 24) u55 55) u64 64),Z4058⟩,⟨(R Z588 u16 16),Z1746,Z3317,(R Z4130 u109 109)⟩,⟨(R u18 (R u1 Z838 1) 18),(R (R Z2196 u47 47) u59 59),Z3758,(R u18 (R u1 Z838 1) 18)⟩,⟨Z1159,(R u127 Z2425 127),Z3969,Z1159⟩⟩,⟨⟨(R u1 Z414 1),Z1436,(R (R Z2961 u123 123) u125 125),Z4075⟩,⟨Z631,(R u98 Z1839 98),Z3463,Z4150⟩,⟨(R u82 (R Z916 u66 66) 82),Z2230,Z3861,(R u82 (R Z916 u66 66) 82)⟩,⟨Z1226,(R u98 (R u82 Z2577 82) 98),Z3992,Z1226⟩⟩,⟨⟨Z512,Z1503,(R (R Z3092 u59 59) u64 64),Z4096⟩,⟨(R (R (R Z745 u7 7) u16 16) u31 31),(R Z2009 u104 104),Z3572,Z4167⟩,⟨Z967,Z2266,Z3931,Z967⟩,⟨Z1282,(R Z2644 u123 123),Z4014,Z1282⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z1370,Z2793,Z4043⟩,⟨Z554,(R u98 (R u65 Z1694 65) 98),(R u63 (R u61 Z3138 61) 63),Z4118⟩,⟨Z809,(R u98 Z2148 98),Z3641,Z809⟩,⟨(R u82 Z1103 82),Z2345,Z3953,(R u82 Z1103 82)⟩⟩,⟨⟨(R u65 Z238 65),Z1418,(R Z2907 u128 128),Z4063⟩,⟨(R Z612 u68 68),Z1779,Z3327,Z4135⟩,⟨(R u82 (R u65 Z866 65) 82),Z2207,Z3764,(R u82 (R u65 Z866 65) 82)⟩,⟨Z1171,Z2435,Z3973,Z1171⟩⟩,⟨⟨(R u65 Z440 65),Z1440,Z2990,Z4079⟩,⟨Z650,(R u40 (R u34 Z1916 34) 40),Z3488,Z4154⟩,⟨Z948,Z2250,Z3881,Z948⟩,⟨(R Z1233 u72 72),Z2594,Z3996,(R Z1233 u72 72)⟩⟩,⟨⟨Z524,Z1515,(R (R Z3096 u59 59) u64 64),Z4102⟩,⟨(R (R (R (R Z749 u7 7) u16 16) u31 31) u47 47),(R u40 (R u8 Z2021 8) 40),Z3579,(R (R (R (R Z749 u7 7) u16 16) u31 31) u47 47)⟩,⟨(R u82 Z997 82),Z2271,Z3936,(R u82 Z997 82)⟩,⟨(R u18 Z1297 18),Z2652,Z4023,(R u18 Z1297 18)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z1390 u95 95) u123 123),(R Z2802 u117 117),Z4047⟩,⟨Z558,(R u98 Z1731 98),Z3220,Z4122⟩,⟨Z816,(R u98 Z2158 98),Z3683,Z816⟩,⟨Z1129,Z2371,Z3959,Z1129⟩⟩,⟨⟨Z341,Z1425,Z2912,Z4067⟩,⟨(R Z616 u68 68),Z1790,Z3337,Z4139⟩,⟨(R u82 Z902 82),(R Z2217 u123 123),Z3829,(R u82 Z902 82)⟩,⟨(R Z1180 u95 95),Z2468,Z3977,(R Z1180 u95 95)⟩⟩,⟨⟨(R u65 Z447 65),Z1446,Z2998,(R Z4083 u109 109)⟩,⟨(R Z666 u109 109),Z1958,Z3496,(R Z4159 u117 117)⟩,⟨Z952,Z2255,Z3922,Z952⟩,⟨Z1262,Z2623,Z4003,Z1262⟩⟩,⟨⟨Z531,(R (R (R Z1629 u16 16) u31 31) u64 64),Z3117,Z4106⟩,⟨Z757,Z2065,Z3603,Z757⟩,⟨(R u82 Z1009 82),(R u61 Z2286 61),Z3940,(R u82 Z1009 82)⟩,⟨(R u82 Z1323 82),Z2681,(R Z4029 u117 117),(R u82 Z1323 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1343,Z2692,Z4036⟩,⟨Z544,(R (R (R Z1655 u94 94) u95 95) u128 128),(R u63 (R u61 Z3125 61) 63),Z4111⟩,⟨(R Z771 u95 95),(R Z2112 u109 109),Z3618,(R Z771 u95 95)⟩,⟨Z1048,Z2332,Z3945,Z1048⟩⟩,⟨⟨(R (R u4 (R Z165 u2 2) 4) u36 36),Z1399,(R u127 Z2850 127),Z4054⟩,⟨Z563,(R u98 Z1740 98),(R (R Z3228 u94 94) u125 125),(R Z4127 u109 109)⟩,⟨(R Z828 u72 72),(R (R Z2191 u47 47) u59 59),Z3724,(R Z828 u72 72)⟩,⟨(R (R (R Z1155 u7 7) u31 31) u55 55),(R u127 Z2414 127),Z3965,(R (R (R Z1155 u7 7) u31 31) u55 55)⟩⟩,⟨⟨Z346,Z1430,Z2958,Z4072⟩,⟨Z621,Z1796,Z3434,Z4147⟩,⟨(R u82 Z910 82),Z2223,Z3854,(R u82 Z910 82)⟩,⟨Z1215,(R Z2537 u117 117),Z3983,Z1215⟩⟩,⟨⟨Z488,(R (R (R Z1497 u94 94) u95 95) u125 125),Z3016,Z4092⟩,⟨(R Z722 u94 94),(R Z2006 u104 104),Z3542,Z4164⟩,⟨Z963,Z2261,Z3928,Z963⟩,⟨Z1274,Z2639,Z4011,Z1274⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z1366 u31 31) u59 59),Z2697,(R Z4040 u109 109)⟩,⟨Z548,(R u34 (R u1 Z1668 1) 34),(R u63 (R u61 Z3135 61) 63),Z4115⟩,⟨(R Z776 u95 95),(R u34 Z2126 34),Z3633,(R Z776 u95 95)⟩,⟨Z1063,Z2342,Z3950,Z1063⟩⟩,⟨⟨(R u65 Z232 65),Z1407,Z2889,(R Z4060 u117 117)⟩,⟨Z597,Z1763,Z3319,(R Z4131 u109 109)⟩,⟨(R u82 (R u65 Z859 65) 82),Z2197,Z3760,(R u82 (R u65 Z859 65) 82)⟩,⟨Z1161,(R u127 Z2427 127),Z3970,Z1161⟩⟩,⟨⟨(R u1 Z426 1),Z1437,(R Z2962 u123 123),Z4076⟩,⟨Z633,(R (R Z1850 u68 68) u104 104),Z3464,Z4151⟩,⟨Z917,Z2233,Z3864,Z917⟩,⟨(R Z1229 u72 72),(R u98 (R u82 Z2583 82) 98),Z3993,(R Z1229 u72 72)⟩⟩,⟨⟨Z518,Z1512,(R (R Z3093 u59 59) u64 64),Z4098⟩,⟨(R (R (R Z746 u7 7) u16 16) u47 47),(R u40 Z2014 40),Z3575,(R (R (R Z746 u7 7) u16 16) u47 47)⟩,⟨Z970,Z2267,Z3933,Z970⟩,⟨Z1285,(R Z2645 u123 123),Z4016,Z1285⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z1375,Z2794,Z4044⟩,⟨Z555,(R u98 (R u65 Z1695 65) 98),(R u63 (R u61 Z3139 61) 63),(R Z4119 u117 117)⟩,⟨Z810,(R u98 Z2151 98),Z3642,Z810⟩,⟨(R u82 Z1108 82),Z2354,(R Z3956 u117 117),(R u82 Z1108 82)⟩⟩,⟨⟨(R u65 Z239 65),Z1421,(R (R Z2909 u104 104) u128 128),Z4064⟩,⟨(R Z613 u68 68),Z1780,Z3328,(R Z4136 u117 117)⟩,⟨(R u18 Z890 18),Z2209,Z3789,(R u18 Z890 18)⟩,⟨(R Z1176 u95 95),(R (R (R Z2458 u16 16) u47 47) u64 64),Z3974,(R Z1176 u95 95)⟩⟩,⟨⟨(R u65 Z441 65),Z1441,Z2992,Z4080⟩,⟨Z652,(R u98 Z1936 98),Z3489,Z4155⟩,⟨Z949,Z2252,Z3918,Z949⟩,⟨Z1235,Z2604,(R Z3997 u109 109),Z1235⟩⟩,⟨⟨Z525,Z1516,Z3111,Z4103⟩,⟨Z751,(R u40 (R u8 Z2026 8) 40),Z3582,Z751⟩,⟨(R u82 Z998 82),Z2273,Z3937,(R u82 Z998 82)⟩,⟨(R u18 Z1299 18),Z2678,(R Z4024 u109 109),(R u18 Z1299 18)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z1392 u95 95) u123 123),(R u127 Z2837 127),Z4048⟩,⟨Z559,(R u98 Z1732 98),(R (R Z3224 u125 125) u128 128),Z4123⟩,⟨Z819,(R u98 Z2160 98),Z3684,Z819⟩,⟨(R (R (R Z1150 u7 7) u24 24) u31 31),Z2374,Z3960,(R (R (R Z1150 u7 7) u24 24) u31 31)⟩⟩,⟨⟨Z342,Z1426,Z2922,Z4068⟩,⟨(R Z617 u68 68),Z1791,Z3339,Z4140⟩,⟨(R u82 Z903 82),(R Z2219 u123 123),Z3830,(R u82 Z903 82)⟩,⟨(R Z1181 u95 95),Z2474,Z3978,(R Z1181 u95 95)⟩⟩,⟨⟨(R u65 Z449 65),Z1447,Z3003,(R Z4084 u109 109)⟩,⟨Z671,(R (R (R Z1984 u7 7) u47 47) u55 55),Z3521,(R Z4160 u117 117)⟩,⟨Z953,Z2256,Z3923,Z953⟩,⟨Z1265,Z2627,Z4004,Z1265⟩⟩,⟨⟨Z539,(R (R (R (R Z1630 u16 16) u24 24) u31 31) u64 64),(R (R Z3118 u123 123) u128 128),Z4107⟩,⟨Z759,Z2076,Z3613,Z759⟩,⟨(R u82 Z1011 82),(R u61 Z2295 61),Z3941,(R u82 Z1011 82)⟩,⟨(R u82 Z1328 82),Z2682,Z4030,(R u82 Z1328 82)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
