import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s2561561 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 524318) (lf 90119) (lf 90119)) (lf 7315365933) (lf 131955422757064) (lf 13872528070710125068344)) (node (node (lf 7674638247921714299016) (lf 14362001472) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 12685058227) (lf 136903762043033) (lf 3490077)) (node (lf 7969822190145161576596) (lf 846779546229620890) (lf 127558852821158) (lf 3490127)) (node (lf 1859747) (lf 1646665) (lf 62129722695761) (lf 3449251))) (node (node (node (lf 13355786375) (lf 524323) (lf 13355786375) (lf 13355786375)) (lf 4362477613) (lf 1089988771796639890) (lf 14020102025498824900700)) (node (node (lf 14161240211) (lf 14362001486) (lf 14161240211) (lf 14161240211)) (lf 1396146674501730326) (lf 6241820701) (lf 3162411)) (node (lf 12550643867) (lf 103916399665309) (lf 132506789404873) (lf 3342685)) (node (lf 3691307015) (lf 14564270217) (lf 1085497268139327664) (lf 100065222246416))) (node (node (node (lf 1138699) (lf 16241680498) (lf 1138699) (lf 1138699)) (lf 1466419) (lf 1761367) (lf 8658034801)) (node (node (lf 30238247673863) (lf 138552827412566) (lf 30238247673863) (lf 30238247673863)) (lf 66524279136281) (lf 12987084340327048937504) (lf 3522871)) (node (lf 18144022454295) (lf 11806492703664571351072) (lf 1630362445917274154) (lf 3506535)) (node (lf 7046897705) (lf 6241787981) (lf 1099011914909499570) (lf 10201071640))) (node (node (node (lf 95118293082253) (lf 136351656640566) (lf 95118293082253) (lf 95118293082253)) (lf 133603213598867) (lf 5973401685) (lf 3482023)) (node (node (lf 118209782161559) (lf 136354877866086) (lf 118209782161559) (lf 118209782161559)) (lf 1116994424628740264) (lf 1876195) (lf 3522881)) (node (lf 2214830105) (lf 125358554317000) (lf 110016382146554406048989228) (lf 3375473)) (node (lf 7181000715) (lf 1504253957890457670) (lf 139104664576181) (lf 10469507100)))) (node (node (node (node (lf 1204359) (lf 827422) (lf 1204359) (lf 1204359)) (lf 15906218155) (lf 63227757748243) (lf 136905641107641)) (node (node (lf 1812127763) (lf 15704342592) (lf 1812127763) (lf 1812127763)) (lf 12416622741) (lf 977398781112287384) (lf 3473695)) (node (lf 1269787) (lf 35738222026781) (lf 1908841) (lf 3277139)) (node (lf 1482915) (lf 5973352521) (lf 13577380161132188991568) (lf 3375485))) (node (node (node (lf 11208417415) (lf 1335374) (lf 11208417415) (lf 11208417415)) (lf 4362477585) (lf 7852433491) (lf 139104664527037)) (node (node (lf 86321931657363) (lf 15704342606) (lf 86321931657363) (lf 86321931657363)) (lf 12416639143) (lf 12839492372788570325020) (lf 3457327)) (node (lf 1286173) (lf 139100906021021) (lf 136905372803273) (lf 3440993)) (node (lf 100616656707719) (lf 58829174317131) (lf 63228563054643) (lf 117657408552976))) (node (node (node (lf 10403029131) (lf 16912769148) (lf 10403029131) (lf 10403029131)) (lf 63225878470707) (lf 12617996333166656897046) (lf 8657969217)) (node (node (lf 47832446984211) (lf 15705350250) (lf 47832446984211) (lf 47832446984211)) (lf 66524816023593) (lf 106993846205060452603936802) (lf 3359035)) (node (lf 1288081172555055126) (lf 614467) (lf 130307900137643) (lf 3309929)) (node (lf 15637749927) (lf 7315496973) (lf 66528306159701) (lf 10201374744))) (node (node (node (lf 918828891648401546) (lf 12482887738) (lf 918828891648401546) (lf 918828891648401546)) (lf 8929061900174174208146) (lf 5973401625) (lf 3326217)) (node (node (lf 963870385950048390) (lf 136355146301546) (lf 963870385950048390) (lf 963870385950048390)) (lf 32439015923739) (lf 1892455) (lf 3227973)) (node (lf 4362346513) (lf 56630687899719) (lf 132507057873101) (lf 3539313)) (node (lf 129205167038635) (lf 5436465225) (lf 136905641074869) (lf 10469810204)))) (node (node (node (node (lf 1335443) (lf 16107044894) (lf 1335443) (lf 1335443)) (lf 15906218125) (lf 133605092925651) (lf 136905573990584)) (node (node (lf 5570256915) (lf 16912449600) (lf 5570256915) (lf 5570256915)) (lf 9002857885867424759956) (lf 14161633435) (lf 3195173)) (node (lf 32437539397651) (lf 68723570860061) (lf 66527500755017) (lf 3424599)) (node (lf 1482925) (lf 14027399367) (lf 132507057856721) (lf 3383707))) (node (node (node (lf 9740205152083657170950) (lf 1335397) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 62126769446957) (lf 7852499029) (lf 16980476092)) (node (node (lf 954862087250813074) (lf 16912449614) (lf 954862087250813074) (lf 954862087250813074)) (lf 828762948696850582) (lf 6376054863) (lf 3162419)) (node (lf 85837127663781805736280076) (lf 1135011022027194524) (lf 8855486620552901755048) (lf 3539297)) (node (lf 819747502366670982) (lf 13758980235) (lf 1666395090623021106) (lf 133050571571216))) (node (node (node (lf 11476787339) (lf 12214452278) (lf 11476787339) (lf 11476787339)) (lf 92487031301390908245950482) (lf 119311441748119) (lf 3195139)) (node (node (lf 47832446984199) (lf 16242221170) (lf 47832446984199) (lf 47832446984199)) (lf 101717107974297) (lf 1053968771944571042) (lf 3277117)) (node (lf 35736342749213) (lf 696397) (lf 129758144315562) (lf 3441003)) (node (lf 15637881001) (lf 15906513101) (lf 68727597867061) (lf 133051108442136))) (node (node (node (lf 10035389090458612408328) (lf 126456320278586) (lf 10035389090458612408328) (lf 10035389090458612408328)) (lf 4094074931) (lf 8120901705) (lf 3211543)) (node (node (lf 101715094462613) (lf 138554572243056) (lf 101715094462613) (lf 101715094462613)) (lf 1414162721943142426) (lf 1612345848116297798) (lf 3342663)) (node (lf 1335331) (lf 56630687883271) (lf 139104396091597) (lf 3473779)) (node (lf 1053936882281627786) (lf 7583965261) (lf 9298262528114529304756) (lf 131951865233436)))) (node (node (node (node (lf 2617434119) (lf 12214255651) (lf 2617434119) (lf 2617434119)) (lf 20267270186) (lf 16309215443) (lf 68727329366109)) (node (node (lf 10403111059) (lf 15435874371) (lf 10403111059) (lf 10403111059)) (lf 31339772698647) (lf 1654938) (lf 3326245)) (node (lf 102814874558611) (lf 68723839311901) (lf 108807456308923179341512744) (lf 3178845)) (node (lf 1368103) (lf 14564335817) (lf 132506990739632) (lf 3506559))) (node (node (node (lf 92919001391241) (lf 15704809578) (lf 92919001391241) (lf 92919001391241)) (lf 132503030833297) (lf 14295916693) (lf 8658067577)) (node (node (lf 30238247673875) (lf 128657222615126) (lf 30238247673875) (lf 30238247673875)) (lf 35737953558569) (lf 6241853473) (lf 3359031)) (node (lf 846764701413228692) (lf 35738222010401) (lf 59930565173291) (lf 3342691)) (node (lf 3825541159) (lf 1679437) (lf 133605898215603) (lf 10200834072))) (node (node (node (lf 13624500363) (lf 126456051843126) (lf 13624500363) (lf 13624500363)) (lf 102816485367955) (lf 972895731106496662) (lf 3293443)) (node (node (lf 100615582834835) (lf 16913309820) (lf 100615582834835) (lf 100615582834835)) (lf 136901614297241) (lf 827491) (lf 3408193)) (node (lf 35736342749201) (lf 1745097) (lf 68726792478797) (lf 3244397)) (node (lf 7181017131) (lf 44535523139655) (lf 139104933028083) (lf 10469269532))) (node (node (node (lf 114910844559501) (lf 136351925076026) (lf 114910844559501) (lf 114910844559501)) (lf 7852204085) (lf 136903762043093) (lf 3424537)) (node (lf 119307280490633) (lf 103916399648923) (lf 128108608643271) (lf 3342667)) (node (lf 811043) (lf 127007083520135) (lf 8855504637150434525356) (lf 3342709)) (node (lf 7315234859) (lf 7583965201) (lf 66528305946681) (lf 286750))))) (node (node (node (node (node (lf 155655) (lf 548894) (lf 155655) (lf 155655)) (lf 11879686315) (lf 114912656949392) (lf 13872528070709319761976)) (node (node (lf 7674638256168252850316) (lf 827456) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 12148170901) (lf 136903762026649) (lf 3359007)) (node (lf 7969822186296669536392) (lf 1548349) (lf 1044962122311188646) (lf 3539279)) (node (lf 10773348927599370633250) (lf 5436416071) (lf 62129722695729) (lf 3539321))) (node (node (node (lf 10134610055) (lf 1335360) (lf 10134610055) (lf 10134610055)) (lf 7583703085) (lf 1744981) (lf 14020102025498824900668)) (node (node (lf 14161436819) (lf 827470) (lf 14161436819) (lf 14161436819)) (lf 1396146124410372118) (lf 8389369933) (lf 3309867)) (node (lf 12550627475) (lf 139100906021045) (lf 132506789404841) (lf 3318163)) (node (lf 6912663591) (lf 15638012041) (lf 1990771) (lf 102264245534736))) (node (node (node (lf 1812045835) (lf 16643981347) (lf 1812045835) (lf 1812045835)) (lf 32439284441139) (lf 48934106488855) (lf 1056889)) (node (node (lf 47832447000599) (lf 15435874405) (lf 47832447000599) (lf 47832447000599)) (lf 35737953542169) (lf 12987084340326780502048) (lf 3211577)) (node (lf 10551960966121102983190) (lf 11806492703664571285536) (lf 1630361895557480490) (lf 3539303)) (node (lf 11879653543) (lf 7315529805) (lf 133605831098546) (lf 10201096216))) (node (node (node (lf 112710479126669) (lf 138550679928886) (lf 112710479126669) (lf 112710479126669)) (lf 6863008549520194945170) (lf 66526426882133) (lf 3514795)) (node (node (lf 118209782145171) (lf 138553901154406) (lf 118209782145171) (lf 118209782145171)) (lf 1531963) (lf 1908965) (lf 3547567)) (node (lf 35736342732817) (lf 1630279) (lf 110016824868412175078228012) (lf 3457393)) (node (lf 58827831861259) (lf 1712209) (lf 134706483601589) (lf 10469531676)))) (node (node (node (node (lf 1335431) (lf 1875998) (lf 1335431) (lf 1335431)) (lf 12685025453) (lf 12470386349580669698066) (lf 136904835801273)) (node (node (lf 3422740499) (lf 16107044928) (lf 3422740499) (lf 3422740499)) (lf 16443187381) (lf 1117012018962530456) (lf 3490079)) (node (lf 17044376608787) (lf 68723839311931) (lf 66528037642343) (lf 3293523)) (node (lf 1417385) (lf 7047094345) (lf 13577380161132188991536) (lf 3391869))) (node (node (node (lf 13355901063) (lf 14362001443) (lf 13355901063) (lf 13355901063)) (lf 7583834161) (lf 6241853525) (lf 16980541676)) (node (node (lf 117108257235091) (lf 16107044942) (lf 117108257235091) (lf 117108257235091)) (lf 101717107859607) (lf 778327) (lf 3506479)) (node (lf 51131384569883) (lf 139100905971869) (lf 136905372803241) (lf 3473761)) (node (lf 127005875314855) (lf 58829174300683) (lf 1666395641519816786) (lf 9664503824))) (node (node (node (lf 11476770955) (lf 102266795671606) (lf 11476770955) (lf 11476770955)) (lf 63225610002451) (lf 12617996333166656798742) (lf 1056833)) (node (node (lf 30238650327047) (lf 16107044965) (lf 30238650327047) (lf 30238650327047)) (lf 66524816023577) (lf 106994141352965631956762658) (lf 3391803)) (node (lf 1318945) (lf 680003) (lf 129758144512202) (lf 3342697)) (node (lf 12416589993) (lf 14027432139) (lf 66528306159669) (lf 126454038577176))) (node (node (node (lf 9597698182) (lf 117660227125306) (lf 9597698182) (lf 9597698182)) (lf 8929061901273685835922) (lf 8120901717) (lf 3178765)) (node (node (lf 1253401) (lf 138554169589866) (lf 1253401) (lf 1253401)) (lf 1414163272303001642) (lf 57731273482311) (lf 3260741)) (node (lf 88521223381137) (lf 56630687948871) (lf 132507057873069) (lf 3359091)) (node (lf 129204227498123) (lf 7583965263) (lf 139104664330421) (lf 15369207836)))) (node (node (node (node (lf 89070240874630) (lf 16241279006) (lf 89070240874630) (lf 89070240874630)) (lf 8707709976289488486540) (lf 118211795902611) (lf 1121530463204868280)) (node (node (lf 5570453523) (lf 639043) (lf 5570453523) (lf 5570453523)) (lf 1499191) (lf 1720522) (lf 3227941)) (node (lf 32437673615379) (lf 35738221977629) (lf 66527500754985) (lf 3473751)) (node (lf 1876141) (lf 14564270279) (lf 132507057856689) (lf 3408255))) (node (node (node (lf 84122371432583) (lf 15435874339) (lf 84122371432583) (lf 84122371432583)) (lf 35737416572945) (lf 6241820693) (lf 139104597409980)) (node (node (lf 954862087519248530) (lf 14362124374) (lf 954862087519248530) (lf 954862087519248530)) (lf 1515577) (lf 6376054815) (lf 3277107)) (node (lf 85837127663781805736230924) (lf 1532087) (lf 9150634525732254580904) (lf 3162467)) (node (lf 1035920284480454790) (lf 129206375243915) (lf 134706483716307) (lf 136349106503696))) (node (node (node (lf 13624270987) (lf 117659958689846) (lf 13624270987) (lf 13624270987)) (lf 92487031319405306755432466) (lf 118211661586583) (lf 3227907)) (node (node (lf 84022336846697872777953286) (lf 16643981413) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 136901614297269) (lf 1089997568963535010) (lf 3326269)) (node (lf 2214846493) (lf 827477) (lf 129207784521898) (lf 3457387)) (node (lf 15637749897) (lf 14027432077) (lf 112434528969722038816768052) (lf 136349643374616))) (node (node (node (lf 114908697059469) (lf 128655343566906) (lf 114908697059469) (lf 114908697059469)) (lf 7852171315) (lf 5973286937) (lf 3277079)) (node (node (lf 119307817394327) (lf 136355683172466) (lf 119307817394327) (lf 119307817394327)) (lf 12685107379) (lf 1612345848116297766) (lf 3162443)) (node (lf 319523) (lf 98531217821732469624815622) (lf 139104396091565) (lf 3539315)) (node (lf 1417261) (lf 5436448785) (lf 9298276040562678857908) (lf 133051376877596)))) (node (node (node (node (lf 4764917767) (lf 12215148598) (lf 4764917767) (lf 4764917767)) (lf 20267270182) (lf 14430134419) (lf 68727329366077)) (node (node (lf 12013723795) (lf 16107044931) (lf 12013723795) (lf 12013723795)) (lf 30239992635415) (lf 14094516378) (lf 3162407)) (node (lf 10537361555) (lf 68723570810909) (lf 108807751456828358694338600) (lf 3244381)) (node (lf 3691323431) (lf 15638077641) (lf 1085497268139327664) (lf 3539327))) (node (node (node (lf 110511187435657) (lf 16107044899) (lf 110511187435657) (lf 110511187435657)) (lf 132503030800529) (lf 16443449557) (lf 8658067569)) (node (node (lf 17044108140551) (lf 131955757547606) (lf 17044108140551) (lf 17044108140551)) (lf 35737953558553) (lf 5973352481) (lf 3424567)) (node (lf 846764701413228684) (lf 35738221944865) (lf 58830516477995) (lf 3359079)) (node (lf 7046766631) (lf 5436448843) (lf 134156727894226) (lf 10939990040))) (node (node (node (lf 9887797121270329483274) (lf 128655075131446) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 133603213615283) (lf 118761685827734) (lf 3326211)) (node (node (lf 118207768879251) (lf 128658296356966) (lf 118207768879251) (lf 118207768879251)) (lf 136901614280857) (lf 860261) (lf 3440961)) (node (lf 2214846481) (lf 1876169) (lf 68726792478765) (lf 3309933)) (node (lf 58827831877675) (lf 12322848423588720623686) (lf 136905641320661) (lf 10940022812))) (node (node (node (lf 114910844690577) (lf 138550948364346) (lf 114910844690577) (lf 114910844690577)) (lf 4094074901) (lf 119311441764505) (lf 3244315)) (node (lf 119309428007061) (lf 12550824107) (lf 128108608643239) (lf 3359055)) (node (lf 1368227) (lf 127008023044231) (lf 9298226494919463764140) (lf 3252619)) (node (lf 4094042157) (lf 101553901283135817486237712) (lf 66527500640313) (lf 1335326))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 639006) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 12684992683) (lf 1728595) (lf 136905641238745)) (node (node (lf 7674638256168252850312) (lf 1876032) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 16443154611) (lf 136903761928345) (lf 3408159)) (node (lf 7969822190145161576584) (lf 35738222026805) (lf 127558852591782) (lf 3260753)) (node (lf 1384611) (lf 5973286983) (lf 62129722499121) (lf 3187075))) (node (node (node (lf 11208351879) (lf 1335363) (lf 11208351879) (lf 11208351879)) (lf 4362477609) (lf 5973385299) (lf 14020102025498824769596)) (node (node (lf 7748434236364146507923) (lf 1876046) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12416639155) (lf 6241755165) (lf 3359023)) (node (lf 12550627467) (lf 103916399599773) (lf 136904835915977) (lf 3375457)) (node (lf 6912532487) (lf 8560262142083443769480) (lf 64329148555347) (lf 9664200720))) (node (node (node (lf 2885902347) (lf 16644333688) (lf 2885902347) (lf 2885902347)) (lf 63225610018867) (lf 47834326425623) (lf 8658034753)) (node (node (lf 30238650327059) (lf 15436914790) (lf 30238650327059) (lf 30238650327059)) (lf 66524816023605) (lf 1859683) (lf 3309881)) (node (lf 1288081172622204954) (lf 11806492703664302850080) (lf 130307900334283) (lf 3178857)) (node (lf 12416524455) (lf 5436448781) (lf 2007157) (lf 10201186328))) (node (node (node (lf 112711552868493) (lf 12482773050) (lf 112711552868493) (lf 112711552868493)) (lf 8929061901273753084066) (lf 5973401673) (lf 3547567)) (node (node (lf 118209782145159) (lf 131957099724906) (lf 118209782145159) (lf 118209782145159)) (lf 33539064487979) (lf 1941733) (lf 3178821)) (node (lf 4362346525) (lf 47834058006599) (lf 110016824881924623227781164) (lf 3482023)) (node (lf 90068884532266470469812234) (lf 5436465229) (lf 139104933028053) (lf 10469621788)))) (node (node (node (node (lf 1204363) (lf 15435874334) (lf 1204363) (lf 1204363)) (lf 15906250925) (lf 12470512450370236071954) (lf 136905574121688)) (node (node (lf 5570224147) (lf 16241279040) (lf 5570224147) (lf 5570224147)) (lf 16443220149) (lf 1117012018962432152) (lf 3522847)) (node (lf 17044376608779) (lf 68723570860085) (lf 62129454243913) (lf 3342675)) (node (lf 1482921) (lf 7047159881) (lf 13577380161132188794928) (lf 3416479))) (node (node (node (lf 13356032135) (lf 14362632278) (lf 13356032135) (lf 13356032135)) (lf 7583703057) (lf 7852466261) (lf 139104597409980)) (node (node (lf 99516339658901) (lf 16241279054) (lf 99516339658901) (lf 99516339658901)) (lf 12282388631) (lf 778319) (lf 3522863)) (node (lf 51131384569877) (lf 139100905906333) (lf 132506789159081) (lf 3490145)) (node (lf 127004935774343) (lf 12175328511995280900106) (lf 1666395641519816754) (lf 126453501706256))) (node (node (node (lf 13624254603) (lf 12214337590) (lf 13624254603) (lf 13624254603)) (lf 63225878437907) (lf 12617996332616565440534) (lf 3162371)) (node (node (lf 47830836371463) (lf 16108003440) (lf 47830836371463) (lf 47830836371463)) (lf 94298575369917379513745432) (lf 106994141370980030466244642) (lf 3473723)) (node (lf 18144022470681) (lf 811075) (lf 129758144512170) (lf 3359083)) (node (lf 11879653513) (lf 15906480331) (lf 68727329415221) (lf 128653061865496))) (node (node (node (lf 1187857) (lf 12483076154) (lf 1187857) (lf 1187857)) (lf 1482805) (lf 5973385241) (lf 3375377)) (node (node (lf 84628054252200188107210772) (lf 133057014022256) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 1414163272303001626) (lf 57731273482279) (lf 3293509)) (node (lf 10805805208) (lf 47834057990151) (lf 139104127639757) (lf 3391859)) (node (lf 129205167022219) (lf 5436465169) (lf 9298276040563618513076) (lf 126454307012636)))) (node (node (node (node (lf 1105927) (lf 16643981342) (lf 1105927) (lf 1105927)) (lf 3288686631) (lf 16309199059) (lf 136904768684216)) (node (node (lf 12013707411) (lf 14362001475) (lf 12013707411) (lf 12013707411)) (lf 31339772796967) (lf 14094516378) (lf 3260709)) (node (lf 32437673615371) (lf 68723839311925) (lf 66528037642313) (lf 3490135)) (node (lf 1876149) (lf 15638012103) (lf 132507057660081) (lf 3441023))) (node (node (node (lf 92918464454791) (lf 15436374118) (lf 92918464454791) (lf 92918464454791)) (lf 62126769446953) (lf 14564368595) (lf 139104597409980)) (node (node (lf 1237015) (lf 15369683030) (lf 1237015) (lf 1237015)) (lf 35737953558581) (lf 6375989279) (lf 3309875)) (node (lf 6936696433977169445004) (lf 1523894) (lf 9150666052578913616040) (lf 3260771)) (node (lf 1384489) (lf 15772246155) (lf 134706483716275) (lf 138548129792016))) (node (node (node (lf 11476885643) (lf 12214640694) (lf 11476885643) (lf 11476885643)) (lf 100617462112403) (lf 118761685926086) (lf 3260675)) (node (node (lf 84023517438318590189256710) (lf 16644874360) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 101717107875993) (lf 1089999767986790562) (lf 3350935)) (node (lf 35736342749209) (lf 11953940565911115726914) (lf 1941613) (lf 3539307)) (node (lf 8560118009301034123400) (lf 15906480269) (lf 112434676543674628493180980) (lf 138548666662936))) (node (node (node (lf 97316510998665) (lf 131953878499386) (lf 97316510998665) (lf 97316510998665)) (lf 4094107701) (lf 8120901657) (lf 3293463)) (node (node (lf 119307280507017) (lf 138554706460786) (lf 119307280507017) (lf 119307280507017)) (lf 12685107371) (lf 1612345848116068390) (lf 3244363)) (node (lf 352291) (lf 127008023060679) (lf 132507057627309) (lf 3277173)) (node (lf 3288703019) (lf 7583965257) (lf 2039929) (lf 136349911810076)))) (node (node (node (node (lf 9597689991) (lf 12482723875) (lf 9597689991) (lf 9597689991)) (lf 20267221030) (lf 133605092909203) (lf 68727329235005)) (node (node (lf 14161207443) (lf 16241279043) (lf 14161207443) (lf 14161207443)) (lf 1396146674501828646) (lf 14094516378) (lf 3211559)) (node (lf 102814874558603) (lf 95507501207548606221221916) (lf 108807751488355205353373736) (lf 3277149)) (node (lf 6912548903) (lf 14027399305) (lf 132506990543024) (lf 85771570872336))) (node (node (node (lf 110512261177481) (lf 16107462768) (lf 110512261177481) (lf 110512261177481)) (lf 97318323159184) (lf 14564368533) (lf 1056893)) (node (node (lf 30238650343447) (lf 133055269191766) (lf 30238650343447) (lf 30238650343447)) (lf 66524816023607) (lf 12987084340327049003088) (lf 3473719)) (node (lf 846763051944411276) (lf 35737953509409) (lf 1630362445917470794) (lf 3424615)) (node (lf 3825606697) (lf 6241755211) (lf 134156727894194) (lf 100065759117336))) (node (node (node (lf 86321394720907) (lf 131953610063926) (lf 86321394720907) (lf 86321394720907)) (lf 133603213631667) (lf 118211594469526) (lf 3350935)) (node (node (lf 100615582834823) (lf 131956831289446) (lf 100615582834823) (lf 100615582834823)) (lf 136901614182553) (lf 893029) (lf 3473729)) (node (lf 4362346527) (lf 1745101) (lf 68727060930637) (lf 3342701)) (node (lf 3959775243) (lf 1504253957957607498) (lf 136905641320629) (lf 100066027552796))) (node (node (node (lf 6493974569610265067656) (lf 548928) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 7852236853) (lf 136903762043081) (lf 3326235)) (node (lf 6789122479188201341064) (lf 12550824091) (lf 128108608413863) (lf 3440975)) (node (lf 1400995) (lf 117661167575174) (lf 9298240007367613317292) (lf 3375481)) (node (lf 3288702989) (lf 132505178579089) (lf 13872528070710125199448) (lf 12214255646))))) (node (node (node (node (node (lf 1138823) (lf 14362001438) (lf 1138823) (lf 1138823)) (lf 11611234445) (lf 63227757764691) (lf 136905641238713)) (node (node (lf 7674638256168252833928) (lf 15435874368) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12685090997) (lf 1117012018962530504) (lf 3440927)) (node (lf 7969822190145161560200) (lf 35738222026797) (lf 127008761233574) (lf 3162451)) (node (lf 1417379) (lf 7047028807) (lf 62129454063665) (lf 3219847))) (node (node (node (lf 13355835527) (lf 639011) (lf 13355835527) (lf 13355835527)) (lf 7583703081) (lf 6241820755) (lf 14020102025498287898684)) (node (node (lf 46732801187861) (lf 15435874382) (lf 46732801187861) (lf 46732801187861)) (lf 101717107957911) (lf 8389369885) (lf 3440943)) (node (lf 837755303000948874) (lf 139100906021037) (lf 136904835915945) (lf 3408225)) (node (lf 88859811120682653817520134) (lf 1663051) (lf 64329148555315) (lf 9664315408))) (node (node (node (lf 5033385995) (lf 16912449571) (lf 5033385995) (lf 5033385995)) (lf 63225878454323) (lf 12617996333166656897094) (lf 1056881)) (node (node (lf 47830836371475) (lf 15704342629) (lf 47830836371475) (lf 47830836371475)) (lf 35737953443865) (lf 63229100089443) (lf 3326265)) (node (lf 1288081172622204950) (lf 581699) (lf 130307900334251) (lf 3211625)) (node (lf 11342766217) (lf 7315628109) (lf 68727597867123) (lf 117657945423896))) (node (node (node (lf 112711552966797) (lf 12482797626) (lf 112711552966797) (lf 112711552966797)) (lf 8929043885775664726162) (lf 8120901719) (lf 3383707)) (node (node (lf 819738705199775878) (lf 133056611369066) (lf 819738705199775878) (lf 819738705199775878)) (lf 33539064422427) (lf 2007269) (lf 3195205)) (node (lf 4362346521) (lf 56630151028807) (lf 139104396091627) (lf 3506545)) (node (lf 102815948431499) (lf 62127843434573) (lf 139104933028021) (lf 117658213859356)))) (node (node (node (node (lf 1335435) (lf 15704342558) (lf 1335435) (lf 1335435)) (lf 15906349229) (lf 14430150867) (lf 136905574121656)) (node (node (lf 3422773267) (lf 16643981376) (lf 3422773267) (lf 3422773267)) (lf 16443154581) (lf 1117012018828214424) (lf 3178789)) (node (lf 32437673631771) (lf 68723570860077) (lf 62129454243881) (lf 3359063)) (node (lf 1876137) (lf 5973286921) (lf 13577380161131920359472) (lf 3359103))) (node (node (node (lf 7305658333200028598407) (lf 1876003) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 35737416605713) (lf 5973385237) (lf 16980541628)) (node (node (lf 117108525703317) (lf 16643981390) (lf 117108525703317) (lf 117108525703317)) (lf 12282290327) (lf 778271) (lf 3244337)) (node (lf 85837127663781805736280084) (lf 851282596235411612) (lf 136904835670185) (lf 3514795)) (node (lf 127005875298439) (lf 15772262603) (lf 1666395641519685682) (lf 131951059927056))) (node (node (node (lf 10403045515) (lf 12214362166) (lf 10403045515) (lf 10403045515)) (lf 92484965266054652776169490) (lf 119311441748167) (lf 3187075)) (node (node (lf 47832447049751) (lf 16241279077) (lf 47832447049751) (lf 47832447049751)) (lf 94300641405253634983526424) (lf 133606435250403) (lf 3522875)) (node (lf 18144022470673) (lf 630857) (lf 1062978719843958954) (lf 3391851)) (node (lf 15637815465) (lf 13758980237) (lf 68727597867093) (lf 131951596797976))) (node (node (node (lf 10035389090458612408332) (lf 15369453626) (lf 10035389090458612408332) (lf 10035389090458612408332)) (lf 3825639475) (lf 66526426865689) (lf 3457297)) (node (node (lf 84122774184073) (lf 136355548954736) (lf 84122774184073) (lf 84122774184073)) (lf 1414163272302936090) (lf 56631493189671) (lf 3342661)) (node (lf 10805805200) (lf 56630151012359) (lf 139104127639725) (lf 3424627)) (node (lf 837764100167843978) (lf 62127843434513) (lf 9150688575524852891828) (lf 128653330300956)))) (node (node (node (node (lf 4764803079) (lf 16912449566) (lf 4764803079) (lf 4764803079)) (lf 166029477363750) (lf 14295916691) (lf 2072701)) (node (node (lf 14161191059) (lf 1876035) (lf 14161191059) (lf 14161191059)) (lf 31339772796951) (lf 1720474) (lf 3309861)) (node (lf 10404224881745549475850) (lf 68723839311917) (lf 66528037642281) (lf 3539287)) (node (lf 1026919682631073954) (lf 13490512009) (lf 132506990739664) (lf 3473791))) (node (node (node (lf 92919001325703) (lf 15704342563) (lf 92919001325703) (lf 92919001325703)) (lf 91882494649641645356941328) (lf 16443416787) (lf 25636634718)) (node (node (lf 17044108140563) (lf 126458199326806) (lf 17044108140563) (lf 17044108140563)) (lf 66524279136309) (lf 6241853521) (lf 3326259)) (node (lf 720662262378037388) (lf 35738222010417) (lf 1925227) (lf 3309923)) (node (lf 3288670247) (lf 128656552321162) (lf 134706483585203) (lf 10200793112))) (node (node (node (lf 13624369291) (lf 15369420854) (lf 13624369291) (lf 13624369291)) (lf 133602945179827) (lf 118761685926038) (lf 3285391)) (node (node (lf 84023517546404981246148614) (lf 16912449637) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 136901614297257) (lf 1876069) (lf 3375425)) (node (lf 2214846489) (lf 1679561) (lf 68727060930667) (lf 3178861)) (node (lf 1400875) (lf 1062963875027697804) (lf 112434676557187076642734132) (lf 10469228572))) (node (node (node (lf 114908697043081) (lf 133053390143546) (lf 114908697043081) (lf 114908697043081)) (lf 3825639445) (lf 66526426767385) (lf 3375385)) (node (node (lf 119307817394325) (lf 138555109113976) (lf 119307817394325) (lf 119307817394325)) (lf 12685107355) (lf 1612345298024710182) (lf 3293515)) (node (lf 417827) (lf 118210990497927) (lf 139104127393965) (lf 3309941)) (node (lf 4094009387) (lf 5436416017) (lf 66528306077753) (lf 138548935098396)))) (node (node (node (node (lf 11208302727) (lf 12483584058) (lf 11208302727) (lf 11208302727)) (lf 1450033) (lf 16309182611) (lf 68726792364093)) (node (node (lf 12013756563) (lf 16912449603) (lf 12013756563) (lf 12013756563)) (lf 1396146674501828630) (lf 8389369941) (lf 3309863)) (node (lf 10537361547) (lf 95509714816837451367415836) (lf 136905372803303) (lf 3293533)) (node (lf 56628540153895) (lf 15638143177) (lf 132506722107568) (lf 9663922192))) (node (node (node (lf 900812294652502150) (lf 16241279011) (lf 900812294652502150) (lf 900812294652502150)) (lf 131953275011240) (lf 16443416725) (lf 8658067521)) (node (node (lf 47830836387863) (lf 136353804124246) (lf 47830836387863) (lf 47830836387863)) (lf 66524279136297) (lf 12987084340327049003040) (lf 3506487)) (node (lf 846764701413179532) (lf 11806492703664571351088) (lf 1630362445917470762) (lf 3457383)) (node (lf 7046832169) (lf 7315497035) (lf 134156727763122) (lf 102264782405656))) (node (node (node (lf 112709673787531) (lf 133053121708086) (lf 112709673787531) (lf 112709673787531)) (lf 133602945163411) (lf 1777753) (lf 3449251)) (node (node (lf 118207768879239) (lf 133056342933606) (lf 118207768879239) (lf 118207768879239)) (lf 833265998702641304) (lf 958565) (lf 3506497)) (node (lf 35736342732825) (lf 1876181) (lf 68727060930605) (lf 3285391)) (node (lf 7181131819) (lf 1504253957957607494) (lf 139104664576213) (lf 102265050841116))) (node (node (node (lf 7674566190327676371080) (lf 639040) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 12416622771) (lf 119311441666201) (lf 3391773)) (node (lf 7969714099905612644488) (lf 12550758555) (lf 127558852821190) (lf 3457359)) (node (lf 1466531) (lf 126457260597382) (lf 1974385) (lf 3424633)) (node (lf 7315267629) (lf 132505178546321) (lf 13872528070710125199416) (lf 12482723870))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1e9247cc4dd0ac5 0xf6a47dc22d0456 0x23fe1f588fd895a 0x24061a3834d09e1) (w 0x240e0b9817909e5 0x1cea482c39906c1 0x241e36b873b8f22 0x1b5c484c7910d05)) (q (w 0x1a9a486c1431217 0x11d43e546a78f02 0x1b5a488c50b121f 0x11d43e749138f22) (w 0x1994370491591de 0x1a1a48bc3450dc3 0x238248cc73d0f02 0x198c36f490f921e))) (q (q (w 0x1dfa48dc68b068a 0x247e36d891d8f02 0x248e1a289218bfe 0xd82492c4cf09fd) (w 0x1e44352447f88fe 0x1dfc3c08728924f 0x24a630084c30eff 0x24ae0ae84af0985)) (q (w 0x1c92496c50b0bf9 0x24c60a3892f9212 0x24ce333878f0c6d 0x1e3a49ac7910e49) (w 0x18dc39289378f22 0x1b2249dc4c31273 0x24f639286c98f22 0x24fe46e83f90f59)))) (q (q (q (w 0x13dc39fc6610e7d 0x24de49b877c9283 0x1a924a1c77d0bfd 0x72429a46a59226) (w 0x24161e58904928b 0x1e3c4a3c7910ec1 0x252e332868c9293 0x1a4c4a6c77b0eb1)) (q (w 0x2534374494f8ac6 0x85a2b1c3550ac6 0x249c3b0494d8346 0x254e115834492a3) (w 0x1e6a4aac7990c6d 0x1a3634686370cca 0x255e35487650d11 0x8624acc0df08b5))) (q (q (w 0x25763ff895b83be 0x130c4afc5fb0b1d 0x1b5c3928761068a 0x5fc130801292c3) (w 0x1ac63c286b092c7 0x25960c182510d1e 0x162a4b3c2bd0539 0xdfa4b4c2270a2e)) (q (w 0x255c0a2496b8722 0x55c05e814692db 0x25c613f826292df 0x25ce10282090c59) (w 0xbac4bac6c90dad 0x159c2cb49778682 0x25ee240861492f3 0x51a4bec5670a95))))) (q (q (q (q (w 0x18324bfc3431216 0x20b400949818a52 0x199e33387889307 0x1cb24c2c2d501f9) (w 0x262636f89878e5e 0x200237fc7650dfd 0x1cbc380498b8c96 0x1aea4c6c6ab0e03)) (q (w 0x199c341465f8cbe 0x1e2c3c686d88ccf 0x46c08f80128d07 0x1b2e3c686ca8db3) (w 0x192c432498f8d0a 0x48440f86d89323 0x264e42480128db3 0x4a411c8230025))) (q (q (w 0x1974377481f903e 0x18da4cac69906aa 0x11ec23f47958f2a 0x265e20c845488ff) (w 0x1aa24ccc9890685 0x1b7410d899b8cc2 0x201425988a0933b 0x1e4435c499f895a)) (q (w 0xbb24d0c6d70d73 0x198c35f49a38482 0x269e34582a1134b 0x26a627284e70c55) (w 0x1a1c388c7810e21 0x1c3a4d6c44b1357 0x197c343470f8f22 0x163c3328768935f)))) (q (q (q (w 0x1a2c4d282a29363 0x206e40d8012934b 0x18dc35487650f2d 0x199435646a98436) (w 0x1bf24dac21b1367 0xaf445f49b78e22 0x21824dcc88110a6 0x1c924ddc85308ce)) (q (w 0x1e343c549bd8e1e 0x2706331868a937f 0x60c36187870d21 0x198c39684c08d87) (w 0x94c32b86b28cc7 0x20b40cb46578d2a 0x1b941aa482d916a 0x1394273862c9387))) (q (q (w 0x23644248196938b 0x60c32e86989093 0xd5413b86ef0cbb 0x1a662ec861084ef) (w 0x271e27084e70b79 0x60a4e4c41b08ad 0x17642de494f929e 0x2736267854c9397)) (q (w 0x1bea4cec99d0685 0x274639289cf8f22 0x274e471851f11e1 0x1a224eac5d90c19) (w 0x147c45b49d78dfe 0x15c42ce49d99176 0x192c321888e93b7 0x1a9e35386ba93bb)))))) (q (q (q (q (q (w 0x1bf235dc9ad028d 0xc243fb49df8f02 0x244c3c749e18616 0xc64489c6370686) (w 0x21c418487ec93c7 0x279e28584f493cb 0xb3a48dc91b028d 0x4a167c8d30d86)) (q (w 0x131c40746c39052 0x16ea4f4c8131053 0x51a4f5c4e109ce 0x167a4f6c21b12ae) (w 0xcb409e49ef92d6 0x11ec209845693e3 0x6ce0bd81b293e7 0x27d60e181c90b3d))) (q (q (w 0x16742cc839b0a65 0x1e66397879893ef 0x1a340a3468b8d16 0x138c273860e93f3) (w 0xe641cf859e93f7 0x27fe330876293fb 0x280602b855109a9 0x280e102820f0aa1)) (q (w 0x281627283d10af9 0xbba3a6c7910e99 0xd12503c31103be 0x25442c54a098452) (w 0x28363c0876e9417 0x27da3b5c7910ed5 0x12b4402479183a2 0x6441704a0f895e)))) (q (q (q (w 0x72c11e42e18316 0x284e34183409423 0xe9250ac40f06c1 0x1df43014a1783a2) (w 0x15ee272857a9433 0x1932353c6a70439 0x143478a1b8f0a 0x7640f08a1d8306)) (q (w 0x288628485fe943f 0x1802511c5c90c01 0x171c40a4a2588ea 0x1db63c6876c944f) (w 0x2222514c1df0439 0x205a515c8e9057a 0x1a941a14a27944e 0x8a41858a2d8432))) (q (q (w 0x193c3268004945f 0x193e2e385ae8c9b 0x1f4a518c3030681 0xbba519c2bb057a) (w 0x77c43c497592ea 0x199633286ce946b 0x13da367c2c11449 0x13842694a258346)) (q (w 0x15c2a944d38302 0x14c2a94a3780aa 0xaf41a2405180a2 0x28ee2b3854c9473) (w 0x1bea51ec5c50b59 0x198436e46fb928e 0x251e2e2862a8cc3 0x18ba330c6610ec5))))) (q (q (q (q (w 0x18aa3b1c5c50606 0xaf44004a3f8ace 0x290e21d85ee9483 0x60c38387850d1d) (w 0x16ac2aa8946948b 0x291e0918496928f 0x18aa3a9c7650ea5 0xbb2524c631051a)) (q (w 0x1e343a74a4b8492 0x293621b84208e9f 0x18c2527c4c70a85 0x1e043a84a518aaa) (w 0x1d462d5853d0ede 0x165a3b7c66505d5 0x254410c4a538a42 0x295610f859e92a3))) (q (q (w 0x13c2383c7850e0d 0x1e143794a578a12 0x29662e388b08de7 0x1eba52dc5e50c5d) (w 0x189a52ec22b0452 0xb044474a5f8aae 0x298e20c849c94c3 0x1cf2532c5570b19)) (q (w 0x282c10d4a678f02 0x29a618887e09417 0x29ae014802d08b9 0x165c2ce81cf0a65) (w 0x29be21d836094db 0xd82538c057076d 0x154c4444a738726 0x185414585f094eb)))) (q (q (q (w 0x131c4444a778c1a 0x251c29e4a79910e 0x29f613f82de94f7 0x183430881d10a61) (w 0x2a061da849c94ff 0x1ab24a8c9510b19 0x1eec00946ad9362 0x1450d86e48f77)) (q (w 0x61400946e586aa 0x18342738a76830b 0x286e1cd83609363 0x60a541c4c50b79) (w 0x10ec3154995932a 0x134627084d0950b 0xf60c7803d06c1 0x2a1e31e864b1121))) (q (q (w 0x1d9a544c999097d 0x106422b47678e5e 0x2a361d784989517 0x125a547c47f12b1) (w 0x7443084a91882a 0xe4c22b4a938c1a 0x195c0c14a9588ba 0x18dc49b86008caf)) (q (w 0x12fa54bc5c7126f 0xe4428249399272 0x133c2dd4a998736 0x125c53884929537) (w 0xa7c4d7814694e3 0x18fc18c8340935f 0xa142db85ee953b 0x150c17485b0953f))))))) (q (q (q (q (q (q (w 0x14242e285fc9543 0x2a962ab853c9547 0x130a553c51f0b3d 0x167a4dec44b137a) (w 0x180c10f8aa98a12 0xd82555c2cb068a 0x2ab64fe85990aea 0xfb40a2892f0985)) (q (w 0x2abe0878142925f 0x21c041801d007d 0x18dc3458144803b 0x2ac62b6854a8d17) (w 0x16f2396c7670e59 0xfd42c4476784ba 0xed42a9450d8a1a 0x130c4e883da9567))) (q (q (w 0x2ade1f58588956b 0x26b606789ad0285 0x6ac55cc5230a01 0x2af61f484c29577) (w 0x1c5255fc1c30365 0x112c3ccc6370f32 0x2b0e3c986369583 0x1e4a562c4a71271)) (q (w 0x1e2e31b878b0f1a 0x1bbc1aa47938c42 0x2b1e3c486228ddf 0x65c2be81ad1571) (w 0x2b2634186269573 0x1e3e3c789350979 0x2b0238ac72f0e29 0x7b44b14935819e)))) (q (q (q (w 0x2b06332879a92c7 0x1152565c63705e2 0x1b8454e4acd86fe 0x1b8c3604acf8e62) (w 0x18dc14f879b0d83 0x115401584568dc7 0x2b4e0b3893895a3 0xfac47f86fb0b11)) (q (w 0x2b5636082a28df7 0x1632566cad11599 0xf342494ad787d6 0x2b6e067814295b3) (w 0xd824a4c9490c6d 0x142c2784add882a 0x14040e2861495bf 0x6ac2804ae18a4e))) (q (q (w 0x95c2de4ae38a4e 0x1ba41aa4ae58bba 0x1404016837c8dd3 0x141a574c4ff15cf) (w 0x18324a2c4ff128a 0x17643154aeb8a3e 0x2bbe0e4853095db 0x16fa578c5c50c49)) (q (w 0x123a579c5dd04ae 0x2bd622a845d01c2 0x17ca376c6ed06a9 0x2bde2dd85c3050a) (w 0x17f257cc1ff0ac5 0x6ec28e477f8efe 0x18da0ddc4f109ee 0x120c308478f8f1e))))) (q (q (q (q (w 0x2bf623c8acc95f7 0xa7a560cac10c6d 0x2b3c25f4aff819e 0x2b0656082ec959f) (w 0x23fa39ec9df0e79 0xebc1b049df86d6 0x2c0e28f85969603 0x1342582c2bb0689)) (q (w 0x5fc13444d18302 0x6c60bd81b084d3 0x17c22f7c4e70bdd 0x60426a45f189ce) (w 0x99e0bf826689ab 0x7c20f7c17d03dd 0x5fc13541f182fa 0x17b627385ec84d7))) (q (q (w 0x98a132c17f04c9 0x139c2f9426382fe 0x15e627285788be7 0x14d2298c4e30a61) (w 0x13942be453589c6 0x14ce27185328afb 0x290a4b8c17f12e1 0x139c54f4a4389ce)) (q (w 0x24b6320892c953f 0x175228cc4db0a31 0x192c49545d589be 0xdce1a383729257) (w 0x7921d6c3490759 0x136c28d41e582ea 0x147626d851c8a37 0x174a2ebc4df0bad)))) (q (q (q (w 0x5dc12945d389be 0x9460bb825084a7 0x1592127c177049d 0x13742b0456589ba) (w 0x10361a5840c8ac3 0x69a205c34b0815 0x5e426541a782e6 0x13260bc84c88997)) (q (w 0x25ba266c1790999 0x36c4f9496f895e 0x27c603389f093e7 0x25a2367c6430d9d) (w 0x5dc4b249698c82 0xb3e42182ce92cb 0x280237dc6470df5 0x5d450f4a018302))) (q (q (w 0x26f625589bc943f 0x2ad2544c64b1511 0x12d44974ab5895a 0x278e31f89e2925f) (w 0x2ae24b0c64512c1 0x19640024ab98016 0x196e32d80048cb3 0x12328c6510009)) (q (w 0x195400246538ca6 0x19563478182800b 0x60a347c6910305 0x1a540c146918d26) (w 0x60e34b81828d27 0xd5234ac6e706a9 0x1e6c31b43558dd6 0x18de3cb86368d2f)))))) (q (q (q (q (q (w 0x19e233fc78d0cfd 0x1d9433746798f02 0x1a0639786808cdf 0x1a6a373c7850e65) (w 0x1e14350469b8f0a 0x19463c386508d43 0x1a52347c7870d1d 0x1dec32946958f0e)) (q (w 0x1a463bd86908ca7 0x1cd2374c77b0dd1 0x1d7c38246eb8ebe 0x163af80048e0b) (w 0xd52349c75f0d25 0x1c8c33a43558ebe 0x1bde39186f68ceb 0x1c7a385c7230e15))) (q (q (w 0x1c8c32c471f8e46 0x1bb639186ec8cb3 0x19f2334c6d50cd1 0x1b5435b467d8daa) (w 0x1b1e36a86c68d6f 0x196a369c6d50da5 0x5ec009465b8daa 0x6260c4801282f7)) (q (w 0x4a0c0c1810025 0x5f4009417182e2 0x5fe0bf801282fb 0x4a0c3c1870025) (w 0x20c400946d5904a 0x1cbe3fd80128e47 0x4a399c8350025 0x20f400947359082)))) (q (q (q (w 0x1d963ed80128ebf 0x4a3bdc8450025 0x2c0cb40139072 0x3e00781968017) (w 0x132a008c011032d 0xd342644197869a 0x132e1a684cc8993 0x13220cbc4d9032d)) (q (w 0x136426544c989b2 0x133627084d48997 0x2b6a26ac437153d 0x15450047818966) (w 0x1e1e0ad892e8f0b 0x2ae23c6c4b31269 0x6bc131479789ca 0x62c299859e8f37))) (q (q (w 0x25c23edc57b041a 0x7c0d942a7854e 0x3c005817e803f 0x20961c489948ff7) (w 0x20c628885131329 0x163241ac9330dad 0x19842c648399292 0x21061d88498907b)) (q (w 0x21162de84370b85 0x24be1f089d70289 0x165c2cf820d0af5 0x18bc1078578926b) (w 0x334063865a8af3 0xc5c32e4a01828e 0x2ae62ed8aea953f 0x2b6e1b683650dc9))))) (q (q (q (q (w 0x2c1e18586610685 0xd0a564cac90685 0x6fc32e483d907a 0x2c2e41a83449613) (w 0x2c361a2891f0c05 0x16742cb821f0a12 0x2a0e1208a82961f 0x167c2aa821f1591)) (q (w 0x20e2564c51f0b2e 0x101424b48398aae 0x2c4e22481091623 0x50a58ac37b08b9) (w 0xd0258bc9551382 0x20d41a04b198dc2 0x2c76194862e9637 0x2c7e2a982090af9))) (q (q (w 0x1d22590c0b508b5 0x1bb43ad4b238dda 0x2c9e1008b258ac2 0x2ca634787470a31) (w 0x2cae2af855d1329 0x18aa596c5570b11 0x2cbe2f285798af2 0xe9c598c1090931)) (q (w 0x2cd62f2862a9667 0x2cde20283a70925 0x115a59cc51f15d1 0x19842c74b3b880a) (w 0xa343184b3d868a 0x2d0614685ee967f 0x18c25a1c02708b9 0x1e3a5a0c62b1682)))) (q (q (q (w 0x70428c478f87d6 0x2d1e32e875c968b 0x18825a4c1670681 0x1d642b04b4b8aae) (w 0x2d3629084fe8ac3 0xdd427f4b4f86ea 0xe541c8859696a3 0x16741cd859896a7)) (q (w 0x2d5e385873696ab 0x2bda4acc37b12b1 0x133c2a54b59899e 0x180c13c85d496b7) (w 0x2d7e20885ba96bb 0x2d7a5b0c1ab0a09 0x2d742fe4b5f8bbe 0x2d8e070845a96bb))) (q (q (w 0x29c25b2c5e10b79 0xf6a5b3c5670ae2 0x13fa5b4c3c1077a 0x2342064b6b86c6) (w 0x12625b6c4470896 0x2dc608f8b6f876a 0x18025b9c20b0b31 0x93a5a2c5fd168a)) (q (w 0x1c6c2544b75852e 0x24c205471b8dd2 0x152a5bbc5ad0b56 0x2dee2b48b79875e) (w 0x1fa5bec0df08b9 0x39458a4b7f879e 0x163c1e38af8962b 0x14f257cc50b0b12)))))))) (q (q (q (q (q (q (q (w 0x1d2a5c0c3c7077a 0xabc2824b838cba 0x2e161ba8521152a 0x2a2a5a5c5c71695) (w 0x4945b74b8781c2 0x2e2e01c81d49713 0x2e3628383950a01 0x7c25c7c2f70c61)) (q (w 0xf8c2cb4b9180b2 0x2e561bd845a9727 0x25e25cbc37708b5 0xd125ccc399073e) (w 0x2842104b9b8dae 0x4244d14b9d8932 0x244a4d1c4970b7e 0x10142234b9f8616))) (q (q (w 0x2e8e2fc86249743 0x2cac1648235067d 0x189c31285d10b9e 0x2e9e2ae8588974b) (w 0x2ea61ab85211269 0x126259dc0b51675 0xedc24c4bab874e 0x108400680a1175b)) (q (w 0x14844bc4baf94e2 0x24dc3b183409763 0x2ece15983408ec7 0x189415985c50c1d) (w 0x1c9c37089bf0682 0x2b241f184c10e62 0x198c4aa47278a3e 0x2b26591851a8cc7)))) (q (q (q (w 0x6c25dac6190a79 0x15c43154bb7805a 0x10141d38a7a9773 0x13fa53dc4970932) (w 0x116a5dbc501176e 0x18425ddc37508fa 0x24e41598bbd88be 0xaa45db4bbf8682)) (q (w 0xaa62808ae10c2a 0x165a5e0c2b30c1d 0xd825e1c56907fa 0x11e41b04bc58a52) (w 0x14945a84bc788fa 0x2f260728b9496a3 0x2f2e24f84610979 0x2f3627f839315d1))) (q (q (w 0x2f3e242848306c1 0x29de1ac852914ed 0x18c25cecb9d0925 0xd825e8c56f1406) (w 0xc2c1a04bd38ada 0x2f5e08d849697ab 0x2dda5ecc30b0685 0x6ec1b583d9176a)) (q (w 0x2f6e28f82a8976b 0xa40e282ab0361 0xac2281c45b0a06 0x2f7e1598bdd8482) (w 0x2f862f382d30c1d 0x140e1ba85030c29 0x18c2558c3af1561 0x18ba5f1c56f064e))))) (q (q (q (q (w 0x2e3a5f2c5e70646 0xf7a5f3ca8d0ada 0x28342d54be986d6 0x142427f4beb8f2a) (w 0x2fbe169861097db 0x15bc5f8c32d0c61 0x2fd616b861497e7 0x72c30a4bf78a4e)) (q (w 0x159c5fcc52b0b32 0x2ff601c810497f7 0x1532583cb070b1d 0xf8c2cf4bff898a) (w 0x300e50687949803 0x18925f7c5dd17dd 0x2b845db4c059426 0x302620f85c2980f))) (q (q (w 0x1c9a605c4cf0551 0xe645d44c0d8616 0x303e107862e9753 0x2f1a608c0bd0285) (w 0x1842609c41915b2 0xfac5964c1585b2 0x304e6098aec965b 0x165a3ccc799088d)) (q (w 0x18403e4c178796 0x306e2b9862c9833 0x30761b0857115d9 0x22432c4c1f882a) (w 0x308e2678b509843 0xd82612c6e70ca9 0x8240f74c278ad2 0xd642f28a7e9853)))) (q (q (q (w 0x2cbe597836094ff 0x280259acb3506c1 0x16b2615c145021a 0x121a616c5cd048a) (w 0x30be2b38b99150a 0x1892055c0ab0149 0x8d432e4c318b8e 0x67c2794c338462)) (q (w 0x33c0a3419f8a26 0x30de1378964986b 0x30e637687770ba5 0x30e261dc09f092d) (w 0x115a61ec27d085a 0x16ea61fc41d01c6 0x30f43104c418bb6 0xf342cb4c3d8c4e))) (q (q (w 0x302e28f8c0a9887 0xd82622c4150b75 0x2e662b38b99150a 0x167a48bc9170e61) (w 0xd742434c478396 0x15542cd4c4986ae 0x312e1cf84868b37 0x24d23edc3cd0fb5)) (q (w 0x1f6c5364c439886 0x3136359824e8fb7 0x130a3bbc6ed0eed 0x78c2a1472d8e5a) (w 0x313e0d7850483c7 0x2512628c41f17ad 0x17f24a2c4ff073e 0x1dfc2614c538efa)))))) (q (q (q (q (q (w 0xd742b88b408eff 0x149c16e861498ab 0x149c16b860e98af 0x180c2c3834498b3) (w 0x261c48e86d70986 0x316e4aa87951266 0xbba62ec5e70c21 0x10d45384c5f8cca)) (q (w 0x18142cb4c6186c2 0x31962b8862b18c7 0x14d2633c43b0be1 0x2caa634c39f039e) (w 0x5ea635c5d10b9e 0x218a636c029013a 0x130a637c7dd094e 0x9da48bc2cb122e))) (q (q (w 0x6f40fe83c5085e 0x1ff2097c131025e 0x129c56741fd82ba 0xc642538a8884ef) (w 0x10be1658860878b 0x2a2628a85171655 0x2b3e08981150cb5 0x31c616283150681)) (q (w 0xc541a082790c49 0x884112865498e7 0x31de1e1856498eb 0x31e618282c30681) (w 0x60a4edc3fd13b5 0x206a63dc221044a 0x31f642b8011001e 0x31f263fc2c90cb9)))) (q (q (q (w 0x10d42dd4c7d8016 0x320e2678c818876 0x124a642c2810c5d 0x1aea643c4990142) (w 0xd6424646bb817e 0x1ddc5ae448b8916 0x1dde42b8c7c891b 0x2d7619481190271)) (q (w 0x2c3263ec64b12a9 0x72586c22b0a16 0x322604381d30746 0x322e105820d0c61) (w 0x2c7a646c3eb10a1 0xd8258fcb5b099e 0x320c5e68c8f873e 0x17742de4c91899e))) (q (q (w 0x82c2ce4c9384b6 0x325e18887d6992b 0x100a356c6ad0435 0x25d41a14c998796) (w 0x326e04d817e92eb 0x16ec64ec28504c5 0x156c3114c9f8b86 0x328e1c9837e9943)) (q (w 0x106c652c45d08ae 0x32a620c85c2994f 0x10642dd82850b85 0x32b60fb8a1c9957) (w 0x106465582630b85 0x141c0e481b0995f 0x77c10b4cb189fe 0x154c614854a9967))))) (q (q (q (q (w 0x32d61ba83609853 0x32de0d2819d1439 0x235265cc4c70b55 0x1db42d74cbb93f6) (w 0x32fe4d98216997b 0x2c12660c2490539 0x1a9410b4b058456 0xd3426c8a1c8d4b)) (q (w 0xe7c1ca845a943b 0x115c0138ca29987 0x9c2834ca388ba 0x171c2ff4cc5804a) (w 0x33261ba845a998f 0xd82665ccc306c1 0x147c2804ccd9522 0x2aa61f18aa8999f))) (q (q (w 0x90e121830d05d5 0x1832668c9fd184d 0x17643b34cd394ae 0x15342b787fa99ab) (w 0x25c413f84e305f6 0x335e3088a930c1a 0x17642de82f30c5d 0x654647860e99b3)) (q (w 0x3364647c26312e2 0x16f42dd80a319ae 0x15b43154cd78bb2 0x15bc193862c99b3) (w 0x25c413f84e30ff6 0x336e3088a930c1a 0x336466d8c8119ad 0x17642de85bb0146)))) (q (q (q (w 0x72c2cf857c99af 0xe7c30782df0316 0x13945e78361120a 0xbec649854d0aa6) (w 0x16ec0518cd7191e 0x154a647cc810b7a 0xdf266cc54d079a 0x7bc0038cb1089e)) (q (w 0x6341ab85690a62 0x336417d82630322 0x25c43078b790146 0x28c6478cd905f6) (w 0x163a5bcc5bd0b76 0x33c2244c8f87de 0x20040ad87a499b7 0x201408787e499bb))) (q (q (w 0x43c3f84cdf90d2 0x12fa670c8751022 0x15ac2a64ce3894e 0x7a466c8adc99cb) (w 0x184413f87fb12e2 0x2de430684e31526 0x2b762de85bb0146 0x201437dc36b0df5)) (q (w 0x339e4038811101a 0x52c043815d19b9 0x217461a88ba99d3 0x1b7448489ff0b16) (w 0x26ba675c3450dae 0x8ac42e88bb019e 0x267c1598a8719d6 0x1bec4404ce999d2))))))) (q (q (q (q (q (q (w 0x33a4445888710fe 0xe9c2de824119ce 0xe8c1cd84190aaa 0x8441068add0a4a) (w 0x142466b85530a9a 0x1fec4b881e919ca 0x138c549861104fe 0x16ec0518b790c1a)) (q (w 0x10642dd46fb8b7a 0x2de61f583dc95bb 0x2374673c36b07c1 0x8ac43f4ce99156) (w 0x16242c583eb19d7 0x2ade3238ab699db 0x1a5a677c4910aa5 0x33c6185876f8ede))) (q (q (w 0x2344007800b0e69 0x3c005881e99e7 0x202c0074cf590de 0x33e6405800a99ef) (w 0x33de67c8cf70e5d 0x33da67ac01119e9 0x208a67bc80b0022 0x2214005800f0022)) (q (w 0x15ee1e8857a99f3 0xdf267dc5990b3e 0x133c2834cfd971a 0x221c1b5888099ff) (w 0x340e26785009a03 0x18aa39dc73b09e5 0x341626a8c0f981e 0x22aa2f6c6310bd9)))) (q (q (q (w 0x14ca1fcc3ed07f2 0x159c2cc45339986 0x197439c81969a0f 0x342e20e8ca49a13) (w 0x18b252cca591159 0xdac4284d0d8bb2 0x344626388589a1f 0x344e1ad84e315d1)) (q (w 0x39a68ac557101d 0x33da073c45715a2 0xe7c5774d178412 0x185268cc60f0c22) (w 0x17c421d835915de 0xf044124d199a32 0x16240fd81bd04ea 0x18ec2c586230c42))) (q (q (w 0x346e08f8498904b 0x34761ac835d0805 0x130268fc36b0375 0x142c2c54d2187d6) (w 0x27d2692c22b1a47 0x14b428084ff0722 0x8e411d8cf69a4f 0x34ae01d80fe9a53)) (q (w 0x34b622389b707b5 0x2dd6137808b16e9 0x167c2b981c319ed 0x5c0184d2f8b2e) (w 0x1c426183df071e 0x2cfc51f401787da 0x147c2cc40318ace 0xe3e2b98c9480e3))))) (q (q (q (q (w 0x2d5259fc5730c61 0x32562b98b3f0416 0x28b40ef8bd1101d 0x1ffc1818c990c96) (w 0xcb43eb8163064e 0x18c4400879f0452 0x49a698c573192a 0x34ce249849700ae)) (q (w 0x11d440387b713e6 0x1664284877f08ce 0x18ac21b85c5102a 0xd840b2864b166a) (w 0x200469883fd141e 0xc9c196820b0fae 0x202c1f18c950c62 0xc8c31649f38ae6))) (q (q (w 0x192c5694c958bce 0x130a698ca0f15a7 0xd0436f89871802 0x20043db864b02ce) (w 0xacc16e81cb0606 0x117c295860f0c5e 0xf044ca4c01941e 0x12fc0fd843304f6)) (q (w 0xd041a280ed0986 0x24cc36b86770e4a 0xe0415d80c302ce 0x2f3c1b088070f6e) (w 0x1fe44058571178e 0x283c22f88091006 0x130a13dc7fd0c96 0x283c36f89871726)))) (q (q (q (w 0xd0c10f85988867 0xca43eb81650866 0x117c13d86310606 0x300c2d6427b8c96) (w 0x6d4199827a8867 0x200460085e50a56 0x101422a880684f7 0x27a41c8846917d6)) (q (w 0xf8c40683611276 0x16642cf85010ae2 0x1edc507864b02ce 0x72c40984cd1002) (w 0x17642f281c505ba 0x2fec54986150b8a 0x2f9467b852b04f6 0x27a4219427b9016))) (q (q (w 0x14043fe880d0492 0x185426681c505ae 0x204c2e2852b17f6 0x262c13d87ff0bb2) (w 0x18ba219ca93141e 0x18442f38677850e 0x10ce2198cf70bce 0x76c16383691329)) (q (w 0x1cfc29f834109e2 0x24e41e0874f0dae 0x24ec56189330c6e 0x1f5c400815f0c96) (w 0x3204181832b13d2 0x201c3db84230c5e 0x15c45e38bcf06c2 0x1fe4405862b0aaa)))))) (q (q (q (q (q (w 0x142422f88091006 0x13442948a0f04da 0x20343028a3f101e 0x1ffc2958cf70a3e) (w 0x183a0afc43304f6 0x1d3c29f4b93988e 0x27a432581df1586 0x15544068a0f1002)) (q (w 0x13342cb8d2f0a02 0x25e44078b930bb2 0x266426149e98ffe 0xc0c50781690c96) (w 0x20041f1845f0c62 0x87c69485950f3e 0x2f041a0499993d2 0x59c26187310dc2))) (q (q (w 0x18bc18188010c96 0xd843db8a0f0bca 0x26642cc8571179e 0xe641f1845f1016) (w 0x10cc13d8cf713d2 0x179c315427b82be 0x18bc143860e8867 0x57e0af827b0bce)) (q (w 0x125a13dc3ff06c1 0x1cf427849998242 0x27a6195862e8e7b 0x1b5c5c9c9270431) (w 0x14fa5e0c1df067e 0xe4c4924c0183be 0x346144c03873e 0x33dc697c1ab04c6)))) (q (q (q (w 0x16ec2e185dd12c6 0x34bc2804d35899e 0x8244b18cf70a46 0x133c5ad8553163e) (w 0x34de02c81ee9a5f 0x7ba69cc0a31875 0x4f464b4d3b8316 0x2b2c365810905d6)) (q (w 0x33dc10382051586 0x177c40b86391a76 0x10542dd85e3087e 0xde44cf83af06c2) (w 0x1ffc69c872f06f6 0x75c40a84cf1016 0xbee17d824100b2 0x325e1bd841d0e5d))) (q (q (w 0x2c041bc841f0e5d 0x16417d85c3108a 0x1cba17dc4cf1016 0x86a69dc41f076a) (w 0x23ec1f08d3d931a 0xe9c028804d0102 0x34fc61d872e9a7f 0x15bc4088cf70386)) (q (w 0x170c57b82850ace 0x267c0cc8d3b0b76 0xdd41bc8397171a 0xd8c40583590722) (w 0x133c17d854d100a 0x62c67285349a7f 0x1cbc1bd879715d2 0x16ec2f185df1876))))) (q (q (q (q (w 0x21142a683b5082a 0xbec66c8d3f06c2 0x34ba17dc4cf1016 0x10445af85bb0bc6) (w 0x30ee267835d108a 0x325c61d8bd315ed 0x2d6c267880b06f6 0x177c3cb4bd385f6)) (q (w 0xd7420a85bb0bc6 0x1d844e783de8f2f 0x2043cf83ef0b12 0x204429a8641039e) (w 0xd845bd83d507a2 0x142466280210f2e 0x202c4cf8ae906fa 0x155440a880506c6))) (q (q (w 0xbec2a98b5b0412 0x1545e94797899e 0xbec2a9879714c6 0xfb41ef4797899e) (w 0x30ee040879f17a7 0x178440b86390c6d 0x33dc5db82570b7a 0x266c3808c3b0386)) (q (w 0x144025821d0d56 0x82440a880506c6 0xbec2a981d716b6 0x267c1cb83950722) (w 0x1e5c5c6819906ea 0x27c24d46ab899e 0x1aac397841f0b86 0x133c17d879706f2)))) (q (q (q (w 0x1aae5708cf685f7 0x34ec5ad85530412 0x1774267839306f2 0x149c68b479785f6) (w 0x2c045748cd916b6 0x202c64b879706c2 0xbec2ee85db099e 0x14040168d348f2f)) (q (w 0x2d6c1048cf70a4e 0x1cba4cfc2fb099e 0x14045db802d04be 0x33641d7899e992f) (w 0x17742ed880b06c2 0x325a4cfc4cf05f6 0x149435584cf0316 0x1e5c2e1899f0726))) (q (q (w 0x1aae17d84cf0bba 0x1e5e2de82570df5 0x320c580499f899e 0x98c15286111852) (w 0x133c2dd85bd0146 0x325c12e86fa992f 0x28c3978379133e 0x202c35585bb0b7a)) (q (w 0x2732355c2fb099e 0x2b8c67b856f12e6 0x176466b85bd04ae 0x7ac5594973899e) (w 0x2b8c67b84cf0d56 0x267e26782fb04ae 0xd841c98525180d 0x1774131896319b2))))))))) (q (q (q (q (q (q (q (q (w 0x1c267880b0bb6 0x267c17d86ab001a 0xbec267899f0df6 0x30ec4c6821c92c7) (w 0x33dc50281c3038e 0x20140eb82090096 0x34ec2a9404b8332 0x258c2e186ab000e)) (q (w 0x283c025499f899e 0x1645ad805106c6 0x7ac67b85270a02 0x17744b986ab133e) (w 0x133c17d89630b7a 0xd844fe8ae08097 0x14040e1804b0ad2 0x7ac5ad8cf70a4e))) (q (q (w 0x21142ee899f00b2 0xbec35589630b7a 0xd82025c4cf1016 0x2c7a17dc5690a42) (w 0x178417d853506ae 0x16f442285dd0d57 0x2d6c6588cf704ae 0x202c003805903d6)) (q (w 0x249426785070392 0x324c0f741eb8096 0x16f412d81ee92c7 0x267c2f186aa933f) (w 0x8242a48cf712c6 0x133c28381c91016 0x15260f5804b124a 0x85a355c33303dd)))) (q (q (q (w 0x22c12986b118ea 0x26cc36082a1053a 0x200415e85ff0f06 0x7bc17188090ff2) (w 0x66449285090b46 0x18e42e2826d03ae 0x1aac3fe8815102e 0x6444b1899f0bc2)) (q (w 0x133c025850703d6 0x1e6e3cd872e8d57 0x149458049638146 0x258c2de88450be6) (w 0x15245ad81eb1016 0x1aac67b861703d2 0x249426785070392 0x97c65849638096))) (q (q (w 0x1e6e283879b0012 0x33dc0f481eb1812 0x133c28381c90d56 0x16724cfc04b124a) (w 0x323c4024a0593e6 0x8b410b89270ec2 0x1cbc66280810f3e 0x267c320839b0746)) (q (w 0x205450288110a6a 0x170c4b188170bb2 0x81c0f4879b0b7a 0x15243558cf70406) (w 0x66428481d703d6 0x249426785070392 0x1de42ea41eb8096 0x17fc111865d08de))))) (q (q (q (q (w 0x1df42c589690c06 0xa7435e86b913fe 0xa408187b70582 0x66440487f91962) (w 0xa0c3fe86410a0e 0x16f4120825704fe 0x33dc1d1826d0bc2 0x20544088535128a)) (q (w 0x185c4b985670ade 0x72428485a31016 0x155402589250a0e 0x81e26781eb0a9a) (w 0x2043cf822d1415 0x14243cd80510103 0x12c2838199124a 0x133c0f5854d0aaa))) (q (q (w 0x32c46628080845b 0x17cc2de822d04ba 0x14d41ac839b0746 0x141c0e481990a12) (w 0x18ec2aa804b124a 0x8340c888171022 0x81c66c857d0422 0x20626781eb0a9a)) (q (w 0x14941b085db1889 0x12c492880b0102 0x20626781eb19b2 0xbec67b85e31889) (w 0x724405808119ca 0x153402589250a0e 0x116a025c4cf03d6 0x185440a4081855e)))) (q (q (q (w 0x81e196863483d7 0x59c32582bb1615 0x131c4a08636845b 0x119c23487d284bb) (w 0xb0623a87c684ff 0x9a217dc4750f6d 0x11be14285b70146 0x9fe13f82c1117d)) (q (w 0x2b322a4c7610b11 0x201a2c4c455072a 0xf5403445e381c2 0x26c1568c9c80d3) (w 0x320420884570b76 0x12c40942ad908a 0x1e6e0b48a2e8d57 0x33ec307843b19a1))) (q (q (w 0x14ac67d49418c2a 0x5360a68c1092c7 0x136c1a383651591 0x5740b4879e92d3) (w 0x24b4499877c92e7 0x282e2f089e8933f 0x18c2517c3ed10a1 0xebc2a84ab38ada)) (q (w 0x323442e4ac98ad2 0x2c7e05681069603 0xd82603c10f0289 0xf445374c118bd6) (w 0x29be1cc86310c5e 0xf54031832f0c61 0xd5c1ae848887ab 0x2bbe2718aee9877)))))) (q (q (q (q (q (w 0xb024b9c97319b9 0x177c31542c188ce 0x2f6631f8bd8988b 0x1fea532c63b14c9) (w 0x18e461847fb8022 0x297e31d8a5e9863 0x1e12646c4b319b5 0x12ac5e5478589c2)) (q (w 0x29de1ad8a769797 0x30d2638c63918e1 0x12bc63e4c358966 0x28760bc8a1c98fb) (w 0x3492647c6471a41 0x192c5a44c978c82 0x27ae4f58af69693 0x30e253fc35f14fd))) (q (q (w 0x191c5964af789be 0xf160b283c4965b 0x25a24b1c18b12c5 0x19044cf496986d6) (w 0x2a5e31c8a96933f 0x1e3a556c1931559 0x18fc602478f8c8e 0x2c1e31d8b06980b)) (q (w 0x2a22595c4dd1655 0x18fc6394a8989b6 0x31ae26e8c6a9873 0x32da639c64719d9) (w 0x136c4184c9d82e6 0x1aee25986ba9063 0x1dfa65bc4b11a59 0x12cc500477f8c86)))) (q (q (q (w 0x19603283d49403 0x2aaa1eac645161d 0x12d45f44aab8c8a 0x5e2568016961f) (w 0x2f2a286c6470a19 0x12b45bc4bcb8c7a 0x323e2568c8e96f3 0x2c125a5c6411695)) (q (w 0x12b43c74b058c92 0x2e7e31f8b9e8f1f 0x2c32668c63f19e1 0x12c44994b0d8c92) (w 0x2be63208af899b7 0x1c9a606c64b1819 0xc2448947278c96 0x12ac1b58bd299bb))) (q (q (w 0x2f4e4378cf48957 0x17ce42285f30b79 0x30125a1c0231685 0x133c5734c058632) (w 0x8044ca4ae7924a 0x33c6285885c99db 0x1ed267ac4c709e5 0x13d268bc8b107da)) (q (w 0x13942cc4d2186d6 0xdac4714d2589c6 0xdac4024d2d9162 0x14045c685349a5f) (w 0x34ee1f583de9a6b 0x23da69fc3eb1009 0x33326a0c8e30a16 0x34dc2a54d439082))))) (q (q (q (q (w 0x80c0f74d378a9a 0x2d6e4e68b5b00b2 0x183a28dcb830a35 0x33642be4d45851a) (w 0x142c4794d478a9a 0x142c47448df91be 0xcbc3174d4991b6 0x3c008877a9a97)) (q (w 0x141a6a6c8d50016 0x171c4604cfd99fa 0x15cc5024d4f917a 0x354621b8456940b) (w 0x306a2f1c5e30f6d 0x23626a9c5730bda 0x355646a88d10b8e 0x1dec4c985c719e5))) (q (q (w 0x3554005800f0022 0x3c00881809aab 0x5ea6abc4e10016 0x10dc2f84d598022) (w 0x23c42e388ec9ab7 0x1b4634986d09abb 0x17fa6afc5c710c1 0x10645684d618a16)) (q (w 0x434085865a9ac7 0x359e05d865a9acb 0x34a6b4c1210931 0x4ca6b5c6510ce2) (w 0x30cc377405b80b6 0x17b62f6862c8267 0x123a6b6c4d50c5d 0xfbc5324d6f8726)))) (q (q (q (w 0xe6c1cc861487df 0x35ce07087b69ae3 0x1e2e31c878b1861 0x203a6bacb110b5d) (w 0x1852025c8130096 0x35e63078d7798ce 0x35ee16982d71aad 0x298e02a805914c5)) (q (w 0x35f6008800b02f9 0x44007800b0d85 0x68c4284d7f914a 0x15c43184d81914e) (w 0x361628f8bb69b07 0x14726c3c5d90c1d 0xff41b04b239646 0x33c05e87c69b13))) (q (q (w 0x363632186629b17 0x21aa6c7c6431275 0x36463df87ff017e 0x362c3de80bf10a5) (w 0x68c05e87ca9b17 0x4400587329b27 0x33ca462c8c5001e 0x26341ee4cf38022)) (q (w 0x32fc34b498d8432 0x21840d188e0997f 0x365e20c84969b2b 0x36661c88399132d) (w 0x24ba6cdc931191d 0x18ec31b492f896a 0x367e06782a09b3b 0x259c27985c51505))))))) (q (q (q (q (q (q (w 0x247432f8a670bfe 0x96e12d8b649507 0xd026d0c22b0685 0x27726d1c2bb02aa) (w 0x246a6d2ca870bce 0x18bc4604da78452 0x2ef62e28bbc9b53 0x36ae27384e30c19)) (q (w 0x23ee52e88fb1115 0x256c42d81a311b5 0x155c6004a5d8436 0x1fc0e6823e9b5b) (w 0xaf45854daf8106 0xb6c16e8d7e9b63 0x22fc13f89169b67 0x245e3e3864b141e))) (q (q (w 0x22826daca0f1265 0x36e62c68db787d6 0x201a6ddc6c112cd 0x127c3764dbd82ba) (w 0x37061658b489b7f 0x2a7a6e1c4b90c49 0xfc45d34a9f862a 0x37166198778974f)) (q (w 0x371e251849f0ddd 0x174e13c8dc50ba5 0x36fa55ec4711579 0x17446844dbf8946) (w 0x7e447c4d098b8e 0xc1c1828c7e91f3 0x31fe115834312a6 0x37161d38b791141)))) (q (q (q (w 0x36e26e4c05d0269 0x26cc10c4db98aaa 0x77c6e6c6971b97 0x1d6c47c82189b9f) (w 0x145423583c70dda 0x163c2c684c30982 0x1b7436f89ff130e 0x374620f8a4691f3)) (q (w 0xdf22b1c3c70ac5 0x374e5c68507198a 0x2caa6eac7530a7d 0x102a6ebc46b08e2) (w 0x70c5db4a45948a 0x1e245d189389bb3 0x2af432e8dc71266 0x24cc3928c710682))) (q (q (w 0x150a6edc9330dae 0x1d346eec2ef1666 0x4543264ddf8d92 0x378e28f860e9bc3) (w 0x15826f2c3e31275 0x82467d45618d22 0x317c34b4de780e2 0x12bc0ae8b1a98bf)) (q (w 0x33465078cd0895f 0x37a6185863f095d 0x37ae5608297162d 0x283c45f827f1b1d) (w 0x37be065864c9bdb 0x37c6195832d1059 0x28826f9c5231a0d 0x2a40744df58b8a))))) (q (q (q (q (w 0x4ce1f881329bef 0x175a6fcc64b1225 0x1a6c32a45d78852 0x37f608782ec9bf7) (w 0x4f431a816b00d1 0x2540c882850272 0x9ac132800d013e 0x5ac108806884cb)) (q (w 0x27c04a8139027a 0x16d42378c9f001a 0x1a6132862f0c62 0x18ba108c43d027d) (w 0x32c0a342658bb2 0x270408981150c9a 0x244c63e8deb18ea 0x2c0a135c15d095e))) (q (q (w 0xad42574deb87c6 0x10ec556426b84d6 0x1c46f189410c2a 0x22dc45a88bb13b2) (w 0x38061158b9e9bff 0x22cc44a8a0f04d5 0xc2c31f88531056 0x21ac40388c11102)) (q (w 0x1a5c3708bbe9c07 0x13dc1c3851c977f 0x24745104e0589e6 0xafc0cd829c9443) (w 0x37860898de09c0f 0x6840cd8e098caa 0xbac121821d061e 0x1a5c33289b31596)))) (q (q (q (w 0x37be0628dee8487 0x1ce43a584cb1c09 0x1dbe0ef876e9c17 0x2254403864b04d5) (w 0x2204507882b1166 0xd82135c86b10a6 0x175c2d84e0d8ae2 0x1de426485d78b5a)) (q (w 0xad432a865d0dce 0xb9410e4e0f8572 0x26cc3608e1192ce 0x384e32581a30d2e) (w 0x133c2de8df50a01 0x3856115895a9beb 0x150c29f83bf0aca 0x9041728df51172))) (q (q (w 0xc1c459865d0eba 0x9fa70bc3051056 0x1404284860300d2 0xc0c32584cf1bea) (w 0x21ac13583090fce 0x380c4dc88bf1102 0x2b2c0238c2080d3 0x1a445c81df0a86)) (q (w 0x1b9c0cb8e170dc6 0x6840cd81830caa 0x1b0448e8e110332 0x1a5c3ca874f1366) (w 0xc1c32585a31586 0x26e470988b7060a 0x283c440826b117e 0x21ac4298e030c2e)))))) (q (q (q (q (q (w 0x1a644a88b31056 0x16c42e4808d0815 0x1c2c561876d0b5a 0x2c1463b8540832f) (w 0x3ac0b380471bda 0x378404480d50cb2 0x65c26481df1596 0x197433a86e70eba)) (q (w 0x381c0d081830caa 0x1d3c37086c11982 0x92456186970dc6 0x22547098069117a) (w 0x185c429882b1166 0xc1c3258a0f1c06 0x2204435826b060a 0x36a2034c9b9117e))) (q (q (w 0x86a06ac5af0b8a 0x99445e8cc1066e 0x68c34b89b30d82 0x65e181864b141e) (w 0xa7419b8cb31c1d 0x150233ac249060e 0x352528c04714a2 0x2b2c52886590122)) (q (w 0x1de42eb84c903be 0x60c32a865d0dce 0x1b0433a81a10336 0x1a5c3a7876d1366) (w 0x99445e82491586 0x20ac4598895032e 0xc0c3258a0f0c2e 0x1a42fa8305060e)))) (q (q (q (w 0x214c435888104d6 0x43c40340699c06 0x172c2d640d58fce 0x65e39b81830992) (w 0x2912135cc451b11 0x26cc10e46758852 0x86a528c697148b 0x177c3174b058346)) (q (w 0x133c5c68ab106c2 0x32ce0de821a9843 0x201a6c4c5670b39 0x131451e4da99b16) (w 0x22e42b38a3b0c5a 0x1db417881d703be 0x255c10c4a3d8d96 0x37d632584ae9bdb))) (q (q (w 0x201c4608de910d5 0x2e7c1108dda9bd3 0x31ea6edc30b0c96 0x376c4504e039b7e) (w 0xb2441588b3112a 0x201c0ae8a0f1bd2 0x376e460886b117e 0x37a616982d71059)) (q (w 0xd84416841515e5 0x15ac2b4852b0a52 0x383e45a859d0b3e 0x38462ed8c810c21) (w 0x2304403815d173d 0x268a709c86b141e 0x184422f84c3127a 0x176c20a85bf054a))))) (q (q (q (q (w 0xf8c1fe83ff06c2 0x87c1148e0f0f52 0x201c0ae88b51c26 0x192c460830b1bb6) (w 0x24f64358069141e 0xc2c40382b3095d 0x12be435864b1182 0x16742cf85751789)) (q (w 0x9ee1fe827a9347 0x20b47088bc59346 0x37fc27484d115ca 0x376c45a8963095e) (w 0x28b410f857f00d2 0x1e6c3d4815d0616 0x230449e88b903be 0x12be403886b0c96))) (q (q (w 0x273c0a28dc51661 0x8ac1a186d71212 0x57425788bb0f37 0x192c460830b100e) (w 0xbaa257c86b141e 0x8e4416493d83be 0x87c5164dc58476 0xbac0478c369c1f)) (q (w 0x2bc45df4c3785de 0xfa41ed4af18c96 0x1be437783ad06ce 0x283c10f891287b7) (w 0x21ac460830b0c96 0xacc58d4bbf9102 0x2304185864b141e 0xdbc1f04e1190d6)))) (q (q (q (w 0x2cc41ed83a7159e 0x127c4508145022a 0x252c3808af10946 0x24cc34b89550f12) (w 0x22545df8e111bfe 0x192c507882b1166 0x376c43588c10616 0x1e6c29b88071102)) (q (w 0x2304185864b141e 0xf6e403888110d6 0x37723cdca0f173d 0x1a5c56186650e9e) (w 0x1e6c10f8dff098e 0xc2c3258a0f1c22 0x12bc45e8ddb1182 0x380443588b903be))) (q (q (w 0x2304507886b07b6 0xf6e4408dbd1102 0x12be14582870c59 0x1f1c13f8de51555) (w 0x24cc3be86d7117e 0x2cd2578ca0f0c96 0x27f460f4bbf96f6 0x22d42ec86990b76)) (q (w 0x260e06c89829bb7 0x348c1f882c9129d 0x25841838305068a 0x24cc48986d70ec2) (w 0x87c585494f8c96 0x341a585c2b30c96 0x159c45a8b0b0f22 0x20b41058d528f23)))))))) (q (q (q (q (q (q (q (w 0x12bc0e58b5b1617 0x171451f4ddd8ace 0x1b6c48e85ff1bcb 0x142431883030682) (w 0x159c3c88ddd1a0e 0x1e4615988bf0c96 0x1e4445d883512a5 0x1e463258a0f0566)) (q (w 0xf6a6eec03b0205 0xef41ee4dff8062 0x11c4235871b1142 0x273c4c384c10986) (w 0xd0c09486d70dbe 0x22cc44a8303065e 0x185c440864b141e 0x18c4708c3e307b6))) (q (q (w 0x159c41681cf12f2 0x18c2709c21f07b6 0xf6c2b38e130416 0x1ea41148e109c27) (w 0x28fc2ef836107fa 0x27dc5aa818b0c62 0x22fc45a8e131b12 0x37fc1ed85671102)) (q (w 0x7bc1028d529c23 0x134c51d854b00b2 0xf6c2b38dff1c22 0x2d9612b8b649c23) (w 0xffc5294e13899e 0x385e102863094a7 0x2d6c4e68df3105a 0x2d40814b5b8ace)))) (q (q (q (w 0x2d04181897f087e 0x245c3188807147e 0x148c0e6897907c6 0x159c3c8864b141e) (w 0x2c2c10f8b5b185e 0x43c345479196b6 0x18c46f887e7100e 0x38446ff87911be6)) (q (w 0x192c507886b0ace 0x253a345c88107b6 0x20ac30b85370456 0x22fc45b886b1166) (w 0x220450783db1176 0x36dc47c47918d16 0x22cc44a86d7124e 0xc0c61048f98a6e))) (q (q (w 0x20b40d588f90686 0x8ac30b864b116a 0x273247cc0691c26 0x22fc47c856f1c2e) (w 0x109c25f48f99176 0x13242e4846b17d6 0xfc41fa87390dde 0x1b5c392896118fe)) (q (w 0x13a447c88bd1266 0x1a2c45d822b0f22 0x20ac45988950a6e 0x22043258a0f10d6) (w 0x373a345c8bf07b6 0x23e643587918c96 0x175248bcc370681 0x17562ff8603085a))))) (q (q (q (q (w 0x363c1d4846b0951 0x167c1f188a11b1a 0x15542a085d50a12 0x1974318871f0ef2) (w 0xc24182833718f6 0x87c11089170606 0x22cc41681b511f2 0x185c03482931056)) (q (w 0x24cc3be86d703be 0x2b0c3a786970cca 0x17562d1886b0c96 0x15cc4fb821f12b5) (w 0x1a5c4d988b50316 0x2d942ea48f990d6 0x2d1c2b245d580d2 0xc1c18282c9129f))) (q (q (w 0x24cc36b8913068a 0x108c1b386e89617 0xd843ac84f11142 0x1ea42b2850907fa) (w 0x8842cc859d16aa 0xefc585821f0452 0x131c60085430aaa 0x15fc47c85d5117a)) (q (w 0x20ac45a88b3112a 0x22dc0ef88bf0c2e 0x1e545338ac30e9e 0x1756325886b141e) (w 0x1ba645d822b1b9d 0x192c50784d10baa 0x15922eac8b910d6 0x30042a18759877e)))) (q (q (q (w 0x3732585c74f11f3 0x21ac0ef864b141e 0xbbc0888964968f 0x1d4c47c411185d6) (w 0x1f9c3ae81110d9a 0x2d94195865d098a 0xa4c41588b304da 0x21ac0ef861700d2)) (q (w 0x1b845d941118b46 0x300401a875503aa 0x155454c837d098a 0x16642cf85010a0a) (w 0x167a01ac5230356 0x18ba366c52107fe 0xd441685e10222 0x4462bf806910d6))) (q (q (w 0x18bc2b885df06c1 0x23e645a83030c62 0x4442b9826b0b39 0x44636688b511f2) (w 0x4e206ac0d510d5 0x37c40b5826b815a 0xbbc416810901aa 0x21ac0ef8069006a)) (q (w 0x9042f5829091f3 0x4240318a3d06c2 0xb440568139027e 0x5ac45a806910d6) (w 0x37c406a82ee8523 0x4ea2f5c86b0606 0x2d6e0308a3d82d6 0xbbc47c810901aa)))))) (q (q (q (q (q (w 0x17ba06ac86b03be 0x184103813f087e 0x5ac148882d0ae6 0x17ac06a83090fce) (w 0x2b0c57886651576 0x44445e84cd0d2e 0x89411087a90d9a 0x1a45a3821f0452)) (q (w 0x22e40ef864b141e 0x1e4206ac5d510d6 0x22e406a88bb0456 0x283c440886b0d16) (w 0x159c57640d587b6 0xc0c59f81ee8223 0x28ec2a5891300b2 0x159c325811109a6))) (q (q (w 0x7be1fe8b348223 0x8a46c48b550f52 0x22d42b38111043e 0xefc0ce894e8223) (w 0x266c6008543042e 0x131c56186370e9e 0xc1c1828265117a 0x20ac45989130606)) (q (w 0x21ac0ef857f0c2e 0x90415989768523 0x175643589cb1bb6 0x19741df875d0ac9) (w 0x1d3c1238c010a86 0x22f42638ac30ede 0x185c41588b30baa 0x87c43581df0afe)))) (q (q (q (w 0x17561488221044a 0x22f42638b0b1585 0xc1432e82650eba 0x89411085d50606) (w 0x22e426881df0522 0x20ac45988b70222 0x15fc30b864b10d6 0x185448285508223)) (q (w 0x82c7078de903ae 0x179431888b50606 0x159c4bc8d070c56 0x1a4088851f0c96) (w 0x15cc01a882c8523 0x87c11480710f52 0x147c5f0886b1226 0x2ba201ac8b900d2))) (q (q (w 0x13fc416857316a6 0xc0c13284cd15c6 0x147c5f08291006a 0x1a43258a0f0222) (w 0x4466da86d6806b 0x192c18182918686 0xd445d85d58456 0x17ae06a888107b6)) (q (w 0x24cc3b08db91a6d 0x192c507826509a6 0x1e464cd82188d17 0x134c2a6863703ae) (w 0x283c345856f1a1a 0xd445d822b0c96 0x12241c985048d17 0x20b42f28bcf0356))))) (q (q (q (q (w 0x22d45f0860f0c2a 0x296c1b048f99bd2 0x18c42b688f90a4a 0x18c247cc069116a) (w 0x17ac34588f90ade 0x17ae44083db01aa 0x37e2345c6e91171 0x17ac34546e98456)) (q (w 0x283c43580d5006a 0xd61ed88810c96 0xb6429284850c29 0x2b0c3a7854281ab) (w 0x36f401a43db898e 0x1d2c70240359102 0x1672345c65d0bd7 0x97c60448f9984e))) (q (q (w 0x2bc61688b1e92ef 0x1fda4a0c9410b31 0x1f72585c7f30b8e 0x8a451c4b1f857a) (w 0x24c649884c2968f 0x45a604c3630a09 0x189a33dc6530cf6 0xad463d86ed0786)) (q (w 0x51c4ab821c9843 0x309e2028c8c92af 0x30be3bb852b10b9 0xd12517ca2f0f41) (w 0x31fe15c82338466 0x1f9218fc6d1063d 0xdac51246d18632 0x37362a280709b73)))) (q (q (q (w 0x373e2db85b90df5 0x376e1b0852f0c29 0x37a6107820b00e1 0xd9423283e91379) (w 0x37e64fc88009be3 0x1eba4bfc22912fd 0xfe61fc87a707d6 0x1ef26ffc06306c1)) (q (w 0x1f02217ca33085e 0x3022530ca3314c2 0x30c3db4c098332 0x3392707c4411b16) (w 0x2fc0a34e1183d2 0x35f60078d7c9c33 0x179c70dc2db0c21 0x387e067885c9c3b))) (q (q (w 0x1aa24a4c9490b1d 0x8ec3fd46a98346 0xdac12e4e218472 0x23446794e238346) (w 0x38961148a2c99e7 0x389e3d982bd0f41 0x37ca714c22b15ad 0xc644784e2b8476)) (q (w 0x26244a94e2d8fe2 0x12843774e2f991e 0xc4c32e4e31894a 0x38d632588809c67) (w 0x34f60d18d3d17d1 0x17f271bc38316d9 0x2c6a71cc4df09b6 0x2c6e40a87fd057a))))))) (q (q (q (q (q (q (w 0x2c9a71dc51f0c29 0x2c9e31086250786 0x4ea4d0c9a11b3d 0x11433d4e3d80c2) (w 0x2bc4fe84869c7f 0x390e54f8dc69c83 0x4da722c32d1c79 0x2b407e4e47815e)) (q (w 0x47c08d86c29c93 0x28d651a88e89c97 0x2ff2726c5230b3d 0x19c406b4bfd85aa) (w 0x15bc1968d0c81af 0x393e05681008ce3 0x36c2728c26f059d 0x31ea729c6450456))) (q (q (w 0x1a9c1514e5584da 0x395e13c86228d4f 0x1840f4856b0425 0x396e1248ac09cb3) (w 0x397606e80d90e5d 0x397e16d85dd0c21 0x180a690c1a31a41 0x398632582bd08ce)) (q (w 0x31d2731c36b09ed 0xc844164e658dce 0x2c7e58f87f49ccf 0x39a642882bd115d) (w 0x39ae3bb82bd1a99 0x39b616e85270c1d 0x39be24180af0201 0x39c623283e91275)))) (q (q (q (w 0x3c00580110ebd 0x39d60b287e49ce7 0x3376325816519b9 0x20ec465889b1329) (w 0x7e0e3801e9cef 0x3d45e7805f00f9 0xd8c5f68ab681eb 0x29fe53f8dda97db)) (q (w 0x1b926edc4050935 0x2346b54e79880e 0x1f826b5c44b088e 0xea44b44e7b82a6) (w 0x39f62b88b0292d3 0x33d273fc2031af9 0x119c49b4e818346 0x20540878a069d07))) (q (q (w 0x281e43c88f70fea 0x3a1643a81df11c9 0x3a1e7188669002d 0x1f41e5803b0801) (w 0x15544a84e898106 0x131c600495183ae 0x5740ab87c09d17 0x5740b387b69d1b)) (q (w 0x3a461958cf89d1f 0x2372739c8cd1ce5 0x11d44574e9386d6 0xfac6c74e958f8a) (w 0x3a5e40a88051022 0x317274cc47510f1 0x11d447b4c5d85a6 0x3a643df4e9b8faa))))) (q (q (q (q (w 0x1f9425388b09d33 0x23c425387f09d3b 0x2c5c3888b129d3f 0x272a589c0bf0f2a) (w 0x14bc2444ea18ff6 0x3a8e6c386991902 0x2c4e23481571625 0x34da246c4310919)) (q (w 0x32044f54ea58ace 0x3a9e1f5893a9903 0x123a754c3cd0b39 0x281c474448f86ba) (w 0x23c454b88ec940f 0x21ec0ef88ea9d57 0x3abe18181389d5b 0x13fa498c3eb1261))) (q (q (w 0x3aac4774eb189c6 0x3c0058d589d57 0x28664998a189ab3 0x35be22b8d6f08b9) (w 0x17ba759c50b1431 0x2bd26a8ca431aa2 0x18642a44af586c6 0x142c4cf878f1266)) (q (w 0x34fc408454987d6 0xfc41fa848c8c33 0x363c49c899f0efa 0x1c92246c50b1266) (w 0x1e3e1f584c319b6 0x2522016c02d0365 0x77c62f49498a16 0x131c53d4cdb8622)))) (q (q (q (w 0x34fe2ab879294f7 0x2e724b6c96d0431 0x21aa75ac35d075e 0x267a75bc7bf08d2) (w 0xe7401f4eb98b8e 0x383a01fc07d0106 0x12c45f4439d8526 0x339e2588ce697d3)) (q (w 0x254a707c4b513d9 0x18ec5d349538c92 0x2af62568abc974f 0x3962691c6411a45) (w 0x34944fb4e598472 0x146e26d851a93ef 0x2c926a9c1911aa5 0x5e46844b2589ba))) (q (q (w 0x158626e85609a13 0x38622b1c4dd0ac5 0x12cc4d64e198962 0x25fe0ac897e935b) (w 0x253a6d3c1591b4d 0x190c494494f89ba 0x12b62568d9a9253 0x2f124d1c1931345)) (q (w 0x192c7174bc58326 0x9de31e82769b37 0x388a25ac4b513f1 0x27ec68c44b18962) (w 0x388e31e89389a33 0x2502259c4b31855 0x19245d249419a4a 0x2af63218abc974b)))))) (q (q (q (q (q (w 0x3422615c3251cb1 0x19247144d0989be 0x2d1e3228b469c53 0x20e26d8c6451b61) (w 0x8e45e248398c76 0x9de0b28276978b 0x3082079c0f301e9 0xfb41ee40f58c7e)) (q (w 0x10841ae8bac9843 0x8246be4bad892e 0x18bc62a8c108413 0x80c0f84e2f832a) (w 0x101c12388308407 0x2fac2d685590ab6 0x1d4c2e384c71802 0x39663ca8a0d0c6e))) (q (q (w 0x2aba75dcd2f1019 0x2a5c6a04aaf817e 0x83c6a34ebd9432 0x440bd8cfc9d7f) (w 0x21aa760c00b001e 0x14626486b88ce 0x286475e88de989b 0x188c2538b0a9d7b)) (q (w 0x3af47554b0b8c4e 0x1fd455788149d57 0x2abe45f87d310f2 0x3af643d8ac50fbd) (w 0x238a761c4671181 0xd8c590448d891a 0x3b162768cbe9643 0x124a412cb2b1049)))) (q (q (q (w 0x301c40b4ec78832 0x69a603c87b0fee 0x1a3c4b2869d0006 0x119c6a6400382ee) (w 0x119c45d4ec9905a 0x1a345574ecb91de 0x21ae43588788d1b 0x21d44388eb910ed)) (q (w 0x142c6634aaf90f6 0x3a6c48a877d0fa2 0x3aac4998475121e 0x3b360be8d46998f) (w 0x38c2df843b1add 0x97e20e8c3f04be 0x2fa261fc0e31391 0xb2c5864d6f87d6))) (q (q (w 0x1ccc411875f0f76 0x208c16587ba9d9f 0x3a3474788009da3 0x224475c888c9d1f) (w 0x1f5470087c09da7 0x3b4c4454ed58f9e 0x3ae43e84ed3910e 0xb2c3e787d50f96)) (q (w 0x123276bceab1da6 0x1744418448d913e 0x8846c783c1093e 0x2e7c56989371432) (w 0x237443a87cf0596 0x222c41d889b11e2 0x3a5c58987c495a7 0x2b4c01a827f1d4e))))) (q (q (q (q (w 0x2b4e747827f0666 0x1f0476a830b1b85 0x3a6474d87890bf2 0x3b5c4998cc708ea) (w 0x124c02b8ece9627 0x2c4c20c825f092e 0x97e747833315a6 0x12e45cf8c711865)) (q (w 0x1e245d38ba50dde 0xc2c49989ff0dae 0x1ee43e187c11b3a 0x3a6c48a89110f92) (w 0x11d423584711d32 0x21fa12fc33304be 0x17451e47c99a02 0x245644f89949223))) (q (q (w 0x20344098eb9102d 0x574408499582ba 0x2a7c63d8912947b 0x2b4e49c8dc71b7e) (w 0x2c4e2fe8511147a 0x1bba48ac8471229 0x1e2c4198899153e 0x142c6a085170aba)) (q (w 0x163c2c684db11be 0x12e625c84bb0456 0x60c4cf85c90dd9 0x23d41f883f5060e) (w 0x1ba4423889f11c6 0x22664ca8e011b1e 0x23c446e8d5d1625 0xb1444c883b1136)))) (q (q (q (w 0x3b4c7558e390592 0xccc499877d155e 0x227e15982b09133 0x16bc2ff819917bd) (w 0x223428589e70b8e 0x2caa46fc8871122 0x24541858867103a 0x162c1f884dd0402)) (q (w 0x17ec16482c512c2 0x1d8436b89530dd2 0x8ac238846b1266 0x1df43b088df0972) (w 0x299c561876d1266 0x12e6238846b0f2a 0xd0c61882471c05 0x204418585af02ba))) (q (q (w 0x23c443a8d5d11da 0x222c41d889b1196 0x115c1b184050972 0x11c401a80e108b6) (w 0x1db444c845f08ce 0x24cc56186d70f12 0x21da25cc33304be 0x17e42e383410616)) (q (w 0x22442a4887e90cf 0x325c4384899910e 0x38e42468e010c3e 0x1ba449c87610efa) (w 0x123644c85a31266 0x348c2c783f518d5 0x142c4808903133e 0x1e5453389330ec2)))))))))) (q (q (q (q (q (w 0x163c16483eb1162 0x142c49987611d66 0x8ac246815d101a 0x123619984b91132) (w 0x30dc3af8b711d09 0x1fc4112822118a2 0x168c5628b9f0682 0x24cc36b830b1196)) (q (w 0x28f443a86970cca 0x123444588f10526 0xd2246c4b90666 0x123422f8467170e) (w 0x97e12f83330972 0x21fa246c3eb10fd 0x1e3c43f44b99d4e 0x258448481468f1f))) (q (q (w 0x1f1444cc22b07d6 0x2d458682cb0f6e 0x203444c88a691bf 0x155431948df91be) (w 0x3a5248acc970c67 0x2d423a87b71132 0x1d842e289149133 0x24561818933133e)) (q (w 0xd0a4c1c0e11305 0x48c3af46a58d4a 0x24c443f4995824a 0x2d43e0880108ea) (w 0x24c444c88de9263 0x119c3c74899816a 0x237e48a86e88f1f 0x3a9c453491588ce)))) (q (q (q (w 0xd4233878f122a 0xccc12f889901c2 0x1cb6396858e8f1f 0xb2416284dd19d9) (w 0x325c1f889011206 0x1d844b08a6712a6 0x24cc3ca86e90dae 0x258244cc50b0456)) (q (w 0x34ea480c22b1266 0xd8c4aa887f0e02 0x117c233803508b6 0x11c444c49038972) (w 0x240244cc8df08d6 0x240c44c88a707d6 0x1e3e199825f0f1e 0x3a241f5821f1291))) (q (q (w 0x17424c887f00a6 0x25cc40081530fc2 0x237e0a588871d1e 0x203440283eb1291) (w 0x1e3c46f822b02ba 0x240607089c891bf 0x119c23a80350f82 0x208c25c890388be)) (q (w 0x39147488138922b 0xcb409a49318072 0xb4416a801100c2 0x1f84054893101fa) (w 0x25cc40080d902a6 0x208c48a814b1d1e 0x237c199825f110a 0x2a40b580fc922b))))) (q (q (q (q (w 0xb2c0b587ca9263 0x279449f89530272 0x1ba46c786d70606 0x24fe24b80971266) (w 0x119c48789010069 0x2264399893f08be 0x245446f833304be 0x4e419580109133)) (q (w 0x24c405480391c8a 0x25cc40587d701b2 0x2864159872f1d1e 0x252425d850b0296) (w 0x22640b2815d101a 0x97c46f89150456 0x22342638a7484bf 0xd8c27884c50832))) (q (q (w 0x1f04070845b08ae 0x117c2338475006a 0x142c3ca8a670972 0x226602b8055110e) (w 0x117c23384570069 0x26405084b911bf 0x1f8225cc8991046 0x12e44008153023e)) (q (w 0x240673d88009133 0x12e444c88230236 0x2644c187ba8973 0x59408f87d68f77) (w 0x97c25c878f02ba 0x46c3eb48998666 0x5740b288990e5e 0xccc12f84b90f1e)))) (q (w 0x12e6224803484bf 0x150c10e84ef07c1 0xed44728e851156 0x26cc3a78499074e) (w 0x255434b8ac30e02 0x1e3e12f88dd0666 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,2312447264809442618846977190068263),(2,14794586003383372562438),(5,1026919682631073927),(7,1026919682631073931),(8,1026919682631073939),(9,1053922586415644778),(11,479173073410974460016663246734049627275281),(14,515043509127709532471063355532),(15,15436406921),(22,126457193234599),(24,139104396075189),(26,14362820694),(30,954875282531164297),(31,435805674616520401644369838214),(37,127001244287006),(40,129207784038539),(45,386605299826214757733571640212996262854666),(50,9334975841487306236045),(52,117660227911766),(56,1121528814205984944),(64,972895730301067431),(85,64383048328715367900954771),(106,1121523314298642585),(107,118477903405421912725274630),(115,7969961829223346929810),(121,5050884557557899726109563908374667),(122,284361177655804617240852458975203838012993990346285090),(136,2629760),(151,212523165492200682788326650029407069528578917757329434),(153,18777373889420711876228171802628988962),(166,86441664338046867269173273),(175,1139547611097038878),(184,80273610948643),(189,91819019944070),(190,94018043199622),(191,98416089710726),(192,124804368777350),(193,14905419600110310195234),(194,92918531571846),(195,95117554827398),(196,99515601338502),(203,549957784193497929607120731413282958934050),(207,13208413748962376736809),(211,10847144912192706764806),(216,100066833784966),(217,126455112851590),(221,7302553858654636807934968194465862),(241,13355924648406880313355),(242,10994736881380184383498),(245,1044953873154768926),(247,626472924403067048163498590353),(248,128654404575370),(254,100059920646177),(257,128654740119690),(259,1139544861982433437),(260,1067478468093370536),(264,8006846298075407032460),(278,423374102792110105),(281,96718788228417968478093329),(289,174245343079428345645767602044337593270303),(295,11289668611578937106450),(296,11289920813158069854226),(297,11289920815357093109778),(301,1139544311555645621),(302,38689869460746878073749542),(303,5030631862444457987395752072978526),(305,837769598330101906),(306,139104933011644),(307,1089971177462849682),(308,1089973376486105234),(309,6936791011218813042841),(315,4612109405175234887709),(317,1085492868750647441),(319,136353804386393),(328,576496490458251296),(339,837771247530205330),(340,1121523866068074712),(342,1094498968695120058),(352,117657945710681),(359,614054529363309102598229131288),(368,136351858475181),(381,83571004612638),(399,2515266397298923014271456770277404),(426,14794739153262386675778),(441,12027736550504451858438),(455,1139543210836074669),(462,83568722632727),(470,1486246156249423882),(482,4612109405175234822173),(490,596758433233301074223644999712),(493,38689869460746878073782314),(503,111225787599529898527817745),(508,16107307089),(517,1522263958689046546),(518,1522279351851835410),(535,1116992773347090489),(537,139104932954293),(567,134704335896755),(575,1026940026482163865),(581,136354006220952),(582,7583965248),(583,1117012018358452376),(597,1504258906229694481),(598,4169378535256933785622),(599,139104060121269),(600,38689869460746877604061239),(601,1012721393541574235948188950557),(602,576504185160458262),(604,103371053621235555769139222),(612,194620672491619),(613,194621209395299),(614,16242262243),(616,15705358563),(617,16242229475),(618,136355885244595),(641,75264192600716640591208649),(646,1657386792527913033),(652,13282160193960348811304),(653,297137347494716228791800496162),(654,13282196226605859799080),(664,1080992019110232232),(665,9150634525731381903510),(666,1117024664621220008),(676,316950433453541336762647511119),(688,277331515939561726010775109666),(689,307042076882487431396084695084),(690,13429788193594314162220),(700,1139544862251368652),(701,1135037413930442924),(702,1135039063399170220),(708,1049465171511795922),(717,1085495067505197165),(745,19940793260981850140194676532354359330),(746,103911432658976),(747,921139219441970303187357696050),(753,824241750708305944),(757,1010267275345448851108805279782),(758,9335169527061367193780),(759,1117027414004367540),(760,1135041812513849524),(761,9298276039463032750258),(780,16106790942),(793,139104597016685),(795,28455207006),(806,14351864145614343323654),(807,13651153631026661179442),(808,14499438098204019736582),(809,14647012050793696149510),(810,14315123789751604543522),(811,2312442300355490579888528234397714),(812,14942159955973048975366),(813,15089733908562725388294),(814,15089887040847405711394),(815,3449143),(816,3023169),(817,576512435524599840),(818,3547451),(819,3121439),(820,3350793),(823,3481873),(824,9335174031210683146397),(826,2373289537630070031098943830769682),(827,139104596992181),(828,3449113),(829,163425615864559321056148537350),(830,3350811),(831,3416349),(832,3514653),(833,3121473),(837,487304290122605574901487157182466651111458),(838,5030567476263235088745349306368032),(839,14499591230488700059682),(840,14647165183078376472610),(841,14794739135668052885538),(842,14499591248083033849922),(843,28992077918),(844,1139547611231617208),(845,3186983),(848,3186987),(850,38688024574640084572487712),(851,247725470114955286),(852,576517383460937776),(853,129208119345182),(854,4722875446807511826470),(856,3186995),(859,3350835),(860,3383607),(861,3247018808625517027353),(864,3547447),(865,80273610948686),(867,3350841),(868,3383611),(869,3416379),(870,1085494517279621265),(871,1693419988129865753),(872,702630266581557309),(873,3350845),(874,80273610948675),(876,86322065752122),(880,3547457),(881,4722789852024635015190),(882,2028448957264014187361744988487686),(883,3187043),(884,508958439301939232),(885,3285347),(886,14942313105852063088706),(887,15052993570294320398402),(889,3187019),(891,3318091),(893,9187577560622870315190),(895,3481935),(896,3514703),(898,3285329),(899,3187027),(901,3318099),(903,3383639),(904,3449175),(906,3514711),(909,307039356319737415769300418588),(911,3318109),(913,80273610948709),(915,5050916748228279681007576045551648),(918,316946806048807617728801538080),(919,80273610948638),(921,1035908187906162790),(922,1089951383434608754),(925,1860043827621675046),(926,1508763056686776390),(927,3481959),(934,3383659),(935,3416427),(936,35063092006408789468790858),(937,3481963),(940,13429788193594314154028),(943,1080944184179867760),(945,6490997509518503701202938517454880),(946,702641815480746012),(947,1099011914909311159),(949,3383667),(950,3416435),(951,4722848419710847377458),(955,819754099772031030),(957,1116972981198831736),(959,36574286156393677350109216),(960,10551929453568162258970),(962,1090000867430719627),(963,4722762843069643702289),(965,4612231017210527318076),(966,4722762847470307696671),(967,41210936217145000570665310673955659870),(968,28521660458),(969,4722929496601989464156),(970,28186771550),(971,9187577560622870315189),(972,4722789869618968805446),(973,562985691509030944),(989,55314075418151553732362264),(996,126458199072832),(1005,5111781311226121239412233716981960),(1021,1026919683100868776),(1037,819735405792378934),(1039,837749804301860922),(1041,80273610948672),(1042,2329668603827925542803029412029136331589442111276283396130),(1044,1053905541636317214),(1046,963869287847886934),(1048,2454431560583041301546289728946210),(1050,21542994014),(1052,4612194984015461744688),(1054,316946806196318507277968867360),(1056,13758578827),(1058,133605831123122),(1060,1135006073687965820),(1075,53174028635073103473015026351792988192),(1077,1117010367815032890),(1103,824256599484973113),(1122,1035926881885814886),(1135,945858186396508249),(1148,72846451628433328498606256),(1149,16107307057),(1150,1504246261309063238),(1151,1504264403250921542),(1152,10469507105),(1153,6863013034973987545152),(1154,1026940026280878283),(1155,2941249),(1156,3383583),(1157,2629919),(1158,11843233051280771596310),(1160,6936682921528952758411),(1161,4722789856972772868128),(1163,29233534137857743062769256812869539510718724112416),(1164,2941215),(1165,316941062212147251711582658582),(1166,3449209),(1167,3088705),(1168,11843386222602074521656),(1169,316949224343213728106459562016),(1170,1094503917638443206),(1171,3383599),(1172,36574286111354382004453408),(1173,1585315452715278367),(1174,13872496542763753201752),(1175,2914918868503589281818),(1176,55616380669045303061651592),(1177,27717009502),(1178,9298244509318241714380),(1179,4722911482202540408888),(1180,576512435524665376),(1181,576512435256164384),(1182,1414189110893436978),(1184,76171514199765411257778348),(1185,15200693644017212915768),(1186,74962256293719262833090758),(1187,13651730088480027197522),(1188,38690090848697360352673840),(1189,3547423),(1190,1360143716006101034),(1191,307042983687456028022492430370),(1192,8744526876850935955504),(1193,1441214007528063008),(1194,28723642462),(1195,3468177057934613930006),(1196,1040450275608043655),(1197,166033436926000),(1198,1360189349228314654),(1199,911162559004888571988586995760),(1200,1020099166546584232057572294688),(1201,9298280541963685331113),(1202,282280554095039643588122443794),(1203,11437526296992653131814),(1204,2434154103344120398951144307089448),(1205,126457864577158),(1206,3468204081731401408538),(1207,157233854013465),(1208,837771247731761298),(1209,1179681),(1210,316932297315501115712523730970),(1211,133605830877331),(1212,1139543212648366288),(1213,1121523864993988761),(1214,1139543212648317130),(1215,38689094508320954194771985),(1216,1121530463808848073),(1218,55314591967526261657600136),(1219,3514721),(1220,2892097),(1221,1056798),(1222,3468348217263261089834),(1223,2580767),(1224,12483305530),(1225,1134987379708313724),(1226,1080966725309087856),(1227,133605160050886),(1228,14094393501),(1229,3481903),(1230,4722659249833994666016),(1231,4464634545523806421080),(1232,11843201539279130247199),(1233,9187564032779745624237),(1234,1292563332980850710),(1235,1292563883072208918),(1236,2072805),(1237,2810143),(1238,26599578080272879938953242),(1239,28411823044005510519185430),(1240,9298280542513307254996),(1241,3547439),(1242,29058531366),(1243,2810191),(1244,1117010367546572857),(1245,1117010367546597430),(1246,38688873246482259215908886),(1247,3416445),(1248,3514655),(1249,14315123807345938333762),(1250,16980418748),(1251,16309330098),(1252,118761685434515),(1253,1139547611231699122),(1254,1094504467595583658),(1255,3383631),(1256,2892111),(1257,9298280537558256320614),(1258,1139547611231748312),(1259,2744607),(1260,9187528005075795230806),(1261,1139543210634641553),(1262,2031745),(1263,12322934004626561294410),(1264,1134992872366907451),(1265,4612109392529710120989),(1267,13208413754460270542886),(1268,139104596959389),(1269,9298276039463033012434),(1270,3468204079532378152982),(1271,8892375605098747134086),(1272,9334975834338937225364),(1273,1139543210903052318),(1274,132505111175335),(1275,9150670557827942449320),(1276,576512431497666582),(1277,16711983288),(1278,132505715417264),(1279,3481969),(1280,1012721393541574235948188950538),(1281,129206173802669),(1282,1139543208688459806),(1283,94909975115782902760308856),(1284,11806492703664302718993),(1285,139104529850525),(1286,3449203),(1287,95),(1288,101716705247376),(1289,14056995480657136648224),(1290,1026938926702100680),(1291,65289669010057027776749704),(1292,4722911475605470642232),(1293,1049464071731683532),(1294,29922832695026112912244742),(1295,264949393987766173110248816646),(1296,15533207919153485086776),(1297,113643749955256794804297784),(1298,1612345298024710199),(1299,1135043453391888414),(1300,166033436925990),(1301,1117021357562339383),(1302,4722659249833994698784),(1303,100065222467638),(1304,11806767457876792770592),(1305,1116976274834137143),(1306,1117021362931564587),(1307,129207784136843),(1308,96718788480624496352821280),(1309,1139543212648317098),(1310,131948912058401),(1311,139104597450987),(1312,66524279136286),(1313,1117027414004408500),(1314,29058482214),(1315,14094393491),(1316,16980476085),(1317,11585073225236054728730),(1318,1103514963975757970),(1319,13355960682153647882282),(1320,70375052754982),(1321,1085497268072161425),(1322,132506722107441),(1323,1612416766616289350),(1324,1135040155125456974),(1325,139104932765884),(1326,11142887389289425362992),(1327,14020088508102268911676),(1328,136349642858551),(1329,133605092581515),(1330,13577366650333239574576),(1331,3449191),(1332,702630265642000443),(1333,118211594215559),(1334,74962293209726508034818248),(1335,1139536064614637756),(1336,15705194700),(1337,1026940026280837319),(1339,9298280542513911234761),(1340,1053968764360220736),(1341,111838994896557940214161511),(1342,833265998635532440),(1343,5132066196407472442726687203328169),(1344,129206710386827),(1345,69955552220664109067963232467118645286),(1346,139104060383445),(1347,2064513),(1348,2535600816102142132265419658395682),(1349,133605160050838),(1350,15772262554),(1351,8412683683694915035271),(1352,16309199002),(1353,136905573990569),(1354,118211594494102),(1355,4612231017210527285304),(1356,127007620407462),(1357,1099011915513651410),(1358,11806479192865420607517),(1359,123617277192009961460531234),(1360,7505387856700126030729720984199195),(1361,13873055053439984148568),(1362,13356005721448725102666),(1363,1121528813870252208),(1364,132502963167313),(1365,7626978365443625745080110658355225),(1366,8892375597952793968813),(1368,139103993348301),(1369,139103993176252),(1370,38688873214956512337248288),(1371,1657386792527921231),(1372,9187573055923462799573),(1373,1085494518957400233),(1374,1585333594590093344),(1375,126455716831366),(1376,4722789854223926706202),(1377,27918336094),(1378,4722929484506018873373),(1379,15200693646216236204092),(1380,132506923409578),(1381,4722789853673566847002),(1382,1035946675981140168),(1383,123615100291544634567647238),(1384,118761685926023),(1385,1427417850506677062003419339313622318431092768),(1386,1950088878576943126),(1387,13577380161132188786736),(1388,15906521293),(1389,16617114724944771795730637837180223498),(1390,134156727894231),(1391,13208413754460270772294),(1392,1121523315976634537),(1393,1121523315976364201),(1394,1121529913046130869),(1395,8966176093294126874824),(1396,1044962122311319752),(1397,1121530463808970968),(1398,139104933011692),(1399,1080992019110232231),(1400,65288746582760457151651976),(1401,1121529911972389045),(1402,74961333870937287085711431),(1403,297140974714950986839901093940),(1404,4103505916690493054526937070523963172245274690),(1405,1121530461929537689),(1406,9187514494833447813320),(1407,11437373169657520209951),(1408,131953609809974),(1409,1121528814205984976),(1410,166033168457776),(1411,309519165813032273038830600224),(1412,123616539322239865447612450),(1413,7707939644313202640124046998339644),(1415,12322888959833724805151),(1416,1261651),(1418,1040449725516931207),(1419,4722789838828884672534),(1420,15975456864322930016288),(1421,614073270333130938950187483166),(1422,139104597008541),(1423,9150404801458388541468),(1424,118761684787223),(1425,2434166482744992868098160277864488),(1426,277331515939597768003812868140),(1427,4237315833064222388369022851401518292576829506),(1428,2271889873848535090615370251567138),(1430,13577366650333239771215),(1431,76473745650166571388731592),(1432,1654811),(1433,614427),(1434,9335174027361922941128),(1435,680011),(1436,9187564043226314358984),(1437,118761684885527),(1438,316946806048744554688024018976),(1439,139104395690157),(1440,1139547061408858324),(1441,118211594018951),(1442,7627077366491404415415201427030088),(1443,11806461178466844016657),(1444,1441187618913452057),(1445,114852565094406983399596124),(1446,1085494518957547718),(1447,1085494518957662409),(1448,1121523315976626377),(1449,132506990485703),(1450,132506990485680),(1451,2908499),(1452,623996742166823858302160109778),(1453,6936754980772325302417),(1454,9334894762398818926739),(1455,1139544311555875029),(1456,1044962120432017577),(1457,972895730301067417),(1458,1139544311555612853),(1459,139104396091602),(1460,12322848430735546228806),(1461,127558852821063),(1462,846853145309238579751365017670),(1463,15771844747),(1464,15771869323),(1465,1085497268139172013),(1466,1378133375638200343),(1467,111838108835827811588161620),(1468,183626025787466),(1469,132506923581645),(1470,968389381894381703),(1471,62871706699349633019265160),(1472,1630361895557636173),(1473,13318999609771288756258),(1474,8892371093253520957623),(1476,15772115083),(1477,70124486732194071539032209),(1478,127008761258150),(1479,139104060137627),(1480,128656484958379),(1481,27716354090),(1482,1040450275608019079),(1483,972895730502123655),(1484,9335137998015148269772),(1485,15200693613226860347424),(1486,133055269994698),(1487,4612109392530448449568),(1488,12618523257621661278278),(1489,940873120095347681622732800057),(1492,9298244509318174679241),(1493,1261643),(1494,8929278091646307811466),(1495,1089999767047143628),(1496,9335137998015349522633),(1497,11806749443478283321376),(1498,1247046469598402444111371694857565554346160134192789567779444947017800),(1499,1044962122311057576),(1500,139104597450957),(1501,1121523315238314134),(1502,136901546647641),(1503,626472924403067052013064569032),(1504,38689574123666872522440752),(1505,1085496718383489169),(1506,1121528812594897041),(1507,1121521666105204940),(1508,1040450275608289415),(1509,1585335794150318160),(1510,1044962122311344342),(1511,1121521666105114777),(1512,139103993151661),(1513,837768498281513018),(1514,96718788498638895130804256),(1515,14094147731),(1516,11806479192865622065184),(1517,1121528813870399704),(1518,828762947891413043),(1520,1139547610493149365),(1521,139103993028781),(1522,139104932552885),(1523,139103993176251),(1524,1504258906229702735),(1525,4722888963654916227154),(1526,111229698818183583326920775),(1527,1121529912375042229),(1528,139104060022941),(1529,139103992914077),(1530,1121523865061089449),(1531,1121523315305275561),(1532,1121528814205862057),(1533,9335174030111171870889),(1534,65288746528717261354746001),(1535,129758144053347),(1536,1630362445917470779),(1537,1094503917571219657),(1538,37783211921949165929889821),(1539,86447494099214436525654048),(1540,127558851551271),(1541,9187573055923731357912),(1542,5050916748228279681007576045543456),(1543,16980541613),(1544,9335156008563756302517),(1545,9335174031210213744855),(1546,1121530462130856089),(1547,1085497268139303115),(1548,53199119357155448965939336),(1549,1139544862318100653),(1550,76473745663681218561605832),(1551,76473745663681218561597640),(1552,1504253957890457617),(1553,9187573052624927908041),(1554,13097638680886774136866),(1555,12618523254323059023903),(1556,1058470170803519626),(1557,8892389092256384262289),(1558,13651153627726985224245),(1559,75264229273503114548084790),(1560,14020088512500852293692),(1561,123616834470152191827386402),(1562,1288077325875019807),(1563,52174511276858908223245567086349860904),(1564,114859759342597481028821024),(1565,119311374590104),(1566,4237315833064303522959802078134545244209348674),(1567,118761685704851),(1568,1121529913046376658),(1569,9298244509318241714379),(1570,139104530301141),(1571,1085495067505270953),(1572,136354006221005),(1573,1117020815256895700),(1574,1338782651207984607975840436797446),(1575,1044962120432017543),(1576,16308740243),(1577,15200693644017212915800),(1578,1139547061408899277),(1579,1121523315305160857),(1580,1121530463137489065),(1581,316949224232488240312916312096),(1582,1139547609419407541),(1583,4722789854223926640666),(1584,1053967671694557384),(1585,9187582063123053093072),(1586,9335174030109963845837),(1587,1135041812513890484),(1588,1117024664621359281),(1590,116009685147786),(1591,1135007172125237302),(1592,11806479223652350337056),(1593,202317723697256),(1594,14315123796898967068706),(1595,13429788193594314203180),(1596,96718788228419618550841369),(1597,14905419607257672720418),(1598,28723126303),(1599,96718788228417418722279441),(1600,9298276039463033053394),(1601,1094503917571219669),(1602,139104596959411),(1603,1654931),(1604,70427603630808318149271692),(1605,16979992749),(1606,12617969311018801094687),(1607,1585329197416046624),(1608,73450914551760238665187532),(1609,1121529913046163637),(1610,1139547610761617589),(1612,114912589840528),(1613,98416425255046),(1614,255045873673483131460744527882),(1615,8966135548799832473746),(1616,114852675792886373519163437),(1617,1035946125889290383),(1618,1035946125889290374),(1619,1035946121862733958),(1620,133605831139506),(1621,133605831139509),(1622,16616688737389691836617105506075492358),(1623,8966135551548611543186),(1624,1040455772025569414),(1625,166030081335334),(1626,8523422700980582056135),(1627,26599578134329822517215302),(1628,13651113095330943262802),(1629,15369437304),(1630,1878064824006098994),(1631,576512432571498534),(1632,11437499272096421175334),(1633,128107534688406),(1634,127008760782983),(1636,1040450275608436886),(1637,8597209677275420262550),(1638,1094500067468443802),(1639,1121528813870399654),(1640,562985691509047338),(1641,108208048433055081740124230),(1642,9335174031210079281335),(1643,9335174031210683580598),(1644,129207784546474),(1645,38690238395623402113310746),(1646,423374103060545565),(1647,102265051004955),(1648,1080966175620202523),(1649,106390195055571873393016861),(1650,1085496717980573866),(1651,1504258906229694538),(1652,100954161410866409928056906),(1653,7583940657),(1655,1058470171407368347),(1656,8855256877040266960950),(1657,1089970077414260850),(1658,13208386729564038815782),(1659,98967590600734),(1660,98967590600768),(1661,9298244509318241452204),(1662,1040455773099180166),(1663,1094503917571063974),(1664,1035945567341568064),(1665,1094503917638443174),(1666,1139547059328016557),(1667,1139543212648366256),(1668,37783396502000237560561704),(1669,8966153565944704819334),(1670,1139547611231781052),(1671,819711762869313590),(1672,8486321992267675230262),(1673,127008962789590),(1674,1053911039865626654),(1675,138548129792081),(1676,623997044361407791257462669479),(1677,13557276811),(1678,14295900304),(1679,59822521210098784730603259450071048264),(1680,13208337187767973437495),(1682,16175112368),(1683,1085494518957547689),(1684,1085466478122246174),(1685,65289410570967669760229521),(1686,1135033558256771143),(1687,56630687883294),(1688,50583440990233),(1689,115461204443282),(1690,9150666051479267508390),(1691,1062978719843827884),(1692,1466515),(1694,31133308234819711992782896),(1695,38690238436166247341867100),(1696,9298276032309361516649),(1697,1094500067199631499),(1698,1121523863249158325),(1699,9298240006267967209642),(1700,9150639029324163661929),(1701,9335151481872773906588),(1702,1116991675178483832),(1703,9298249001915302977622),(1704,9150688575523980214422),(1705,9335169527061702738093),(1706,76171477310752275358351477),(1707,124806650757288),(1708,1026919682631073959),(1709,1135041812513841332),(1711,9150404784419448447030),(1712,113643749955257346237980728),(1713,133605160050823),(1714,123615100178952994481725446),(1715,1012654900665982928595003260938),(1716,13557522589),(1717,3813555389741971526666017119122403945823158278),(1718,1139547059328090291),(1719,1504264404861640783),(1720,136903225057464),(1721,968374535332282392),(1722,1666416532307992626),(1723,76171514217785310546690228),(1724,9298280542513306992820),(1725,1121521114201645228),(1726,1026919682631098536),(1727,98967590600782),(1728,126456051646503),(1729,139104395829436),(1730,9187564043226314096808),(1731,1139547611231748280),(1732,1139543212648169648),(1733,963870386016215063),(1734,544987238133006368),(1735,544987237864570912),(1736,963872585039691799),(1737,8486186851288941322263),(1738,1117019163639873575),(1739,16309215386),(1740,133605092892873),(1741,4169378535259148582944),(1743,11437373169657520111647),(1744,11806492730053185994784),(1745,96718788228420168440864793),(1746,16443154561),(1747,38689094508318755171516433),(1748,963870386016665623),(1749,16711983320),(1750,13356005721448725102651),(1751,72543223797119520225738892),(1752,4464535439940503601184),(1753,1121498023584800846),(1754,3383424),(1755,117655328178257),(1756,13208332681419566997559),(1757,15975425339125202829350),(1758,117653516066849),(1759,14942425704639981224002),(1760,1441218405574606873),(1762,8892294512816187121750),(1763,15053106169082238533698),(1764,56825417187140972093513867),(1765,29058531370),(1766,75264524660127115389788336),(1767,9187573052623585460403),(1768,16308986003),(1769,1040455773099180175),(1770,1914089222441812010),(1771,2535600816102142060197929076195362),(1772,8560329705972183736487),(1773,13557252179),(1774,65289410679054060817121425),(1775,15237492543924315054122),(1776,117570471193471488694116358),(1777,1121530463808970936),(1778,139104396075125),(1779,623997044324487282614945054891),(1780,1121528813870096557),(1781,1121528814205984849),(1782,19260637226),(1783,117570471175457090184601610),(1784,4722758339472834953238),(1785,9335137998015349260457),(1786,35738154893343),(1787,64684246671374755394920582),(1788,576512433645158422),(1789,10884029392041627942946),(1790,11584825526706189361181),(1791,8412670170694258139277),(1792,4612194976866689835040),(1793,2535548816574497813508441747365922),(1794,891425031574052344718489354278),(1795,1396182408629731369),(1796,16616688732437931716369072554770653190),(1797,8276109519629990815796426610901030),(1798,9335137999114659856584),(1799,2914801757321091604502),(1800,1085496717980688557),(1801,9335147005214604058805),(1802,1360149217054040123),(1803,139104060022955),(1804,10551929466762301792281),(1805,1121530462130839705),(1806,1139547609419391129),(1807,8855256872091256086551),(1808,8892357563211104788625),(1809,563001636642553888),(1810,4722659249833591963665),(1811,9150404794861318774800),(1812,1657386792527716417),(1813,9335137998015349203089),(1814,9298239962829606625341),(1815,76473708765689469635887285),(1816,15052993575241854238749),(1817,1012665177679282903948303024157),(1818,14362353750),(1819,6937420966373282445323182224842825),(1820,1693423836756484184),(1821,1121528813870317752),(1822,6936754982421794078865),(1823,163425616196627736531044548614),(1824,614091105273031192835504939157),(1825,2535548816574497813508442351271970),(1827,7859033637662647066764),(1828,55617266144289887205113992),(1829,86322065752142),(1830,1085494517749383337),(1831,65288783476248604570755222),(1832,614054529363309102048473317400),(1833,4464621024277013389344),(1834,14905784418069815631906),(1835,114852675792881972318511157),(1836,1427417853996326528592196686810974967701135394),(1837,38689869402176441069002778),(1838,824242854582894622),(1839,1121529912375025817),(1840,13872496536164938293303),(1841,13208332681419566997542),(1842,13097638688034136662050),(1843,64684505060910222651138134),(1844,1116992768381034553),(1845,74960116241692341310070841),(1846,1121530463137374361),(1847,75263491412736369298186390),(1848,4722789869068676046880),(1849,1080962878159519856),(1850,85767141990433),(1851,594245071879327059109264850984),(1852,156546505898354161178027518096747805097990),(1854,9335174030110903369933),(1855,1026919682966642856),(1856,13208386729564038815799),(1857,4722911482202540400696),(1858,1080992565912535083),(1859,2158003674858123414061245005622235954366570050272152977425),(1861,13355960682703672369211),(1862,10200817695),(1863,1245217),(1865,8855473044873370263623),(1868,1116994972370542650),(1869,1135043455740772441),(1870,138548934844494),(1871,1135039057962598493),(1872,626472924476817994559859818664),(1873,626472924476808980763803721880),(1874,9335137998015013798060),(1875,4722875441310490812448),(1876,1085481873164558512),(1878,1135035761441079339),(1879,720662262378037309),(1880,127008962789574),(1882,133056679297229),(1883,963872585039945786),(1885,126449676247070),(1886,623978000606404402238418534432),(1887,76171182140359338062487722),(1888,69823878815973622005727400),(1889,1135024762164027481),(1890,38689500507848806349799466),(1891,16309215434),(1892,9150548929847785488473),(1893,1117024663345430617),(1894,623994324019996159026714984582),(1896,5608467799828595679289)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2561561,get4 s2561561 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2561561 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x25544e081451021 0x97c3c788998212 0xd467388aa8f1f 0x126424b83a70836) (w 0x22643af89550e02 0x97c46e83330f1e 0x97e12f888b147a 0x1f343e884c71541)) (q (w 0xe9c1da84050832 0x3a6458b8499092e 0x1d3c05a80e10f6e 0x178a3c7cac30eda) (w 0x4d22f1c0b5162e 0x5743eb489982d6 0x1cba480c90102ca 0x3724480490f82ba))) (q (q (w 0x9a414082830296 0x21fc0ae8804922b 0x221c0ae880c927f 0x243e48788229307) (w 0x2eca4f2c11f0236 0x13bc65f4a758606 0x23a451a88ff0a86 0x12641d383b5115e)) (q (w 0x255456187010e9e 0x238444788ef0456 0x22ba47fc25f0666 0xe9c20d88bf13be) (w 0x25543808c87092e 0x238447788ff0ef6 0x395c1a048ff84be 0x2c36183865c955f)))) (q (q (q (w 0x3942589c12511fd 0x23ba118c231046a 0x47c3fa83090dd2 0x97c4478b1310f2) (w 0x48c3bd423591fe 0x2c4e47f825f046a 0x37d456080eb0461 0xc2440a868d19ba)) (q (w 0x46c65288790fea 0x1dec04c80a11626 0x223c4778293046a 0x8c647f810904be) (w 0x8c411ac15d1029 0x2822118c25f111e 0x5e42d8425f906a 0x974444468d82ee))) (q (q (w 0x2b4a3bdc887111a 0x31c42fe82c90a22 0x1e5448e85c7152e 0x8ca41ac9330dae) (w 0x2b2c40e42338592 0x25e247fc17502ee 0x24741f18a3f1546 0x354a551c7951b1e)) (q (w 0x2c4e7528a3b040a 0x6240bf8a3b0be5 0x20c20c4c18102fa 0x31c42fe862303fe) (w 0x127c2e3830b173e 0x24cc3c4877d0dae 0x2cae49d89390782 0x31c43c584711c05))))) (q (q (q (q (w 0x1b5c1858835173e 0x1c2c71b4b879266 0x31c41128c7b15a6 0x24ec49c8b9f093e) (w 0x1c5449986d708ce 0xcdc7624ad392aa 0x155474185fd1802 0xc0c31786310b8a)) (q (w 0x1d3c499877d08ce 0x1d8a5d2c1df1586 0x18923b1c9330dae 0xd0463d85f91b7e) (w 0x1b5c1858b9f18e2 0x17e623889330f12 0x2e7e51d82051d49 0x188c2cdc5090b35))) (q (q (w 0x20d439a4ba78bfa 0x1c8c39981710daa 0x2f7e53d88889767 0x2b0c5518a0d0e9e) (w 0x31ae443888d0f2a 0xed401a841b1da1 0xb34444844701d6 0x2fac12384c709d6)) (q (w 0x1bbc20286c70c9e 0xe2c28984970932 0x24ec2fe84a3093e 0x220c43e8a971272) (w 0x2194499877d0b8e 0x1e5450689550e2a 0x131c5b7888889d7 0x38446f840517d6)))) (q (q (q (w 0x240c01a87c11046 0xa4c275846708ea 0x221c44688910b8e 0xd641af87da89d7) (w 0x1b1e49d83e30842 0x24dc4fc861d102d 0x1b5c49c82cb1b82 0x1ee45c347db9266)) (q (w 0x1f543e587d10f86 0x2d407087db0f7e 0x1ee6499877d1c72 0x1ee449a84e31995) (w 0x341d886c7081e 0x24ec1f1823109d6 0x5dc41a46c78666 0xf6c47547b98c9e))) (q (q (w 0x380a3e1c7b91d5a 0x21c44718bd918e2 0x20fc56947db9066 0x1f6c3e1887711ea) (w 0xd422383470706 0x1c5436b893b1272 0x38e43ca8a0d12aa 0x264a3e1c9330efa)) (q (w 0x1f0c20d88359766 0x126420283a70d8e 0x1b1e19984eb092e 0x1f6c1b587b91159) (w 0x111c69683470706 0x283471c8497080a 0x24ec36b877d0e2a 0x24cc4aa87951272)))))) (q (q (q (q (q (w 0xed441a47b9806a 0x1ee424b84990836 0x1b1e19984eb0d8e 0x21c443b8cb910e5) (w 0x1ee643386250616 0x13642638b8710e5 0x193c2d58177069a 0x227441f85f88f87)) (q (w 0x1f6a2fcc877119e 0x16ac3e1834d09b2 0x11c443387b90bf2 0x283449987890dae) (w 0x293c475434d8f2a 0x17e647188f51d5a 0xe9c2fc8b110699 0x17e6561874f0932))) (q (q (w 0x5c436a8b870e69 0x1ccc40f89930e46 0xd461f85f916de 0x13ac363845f08ce) (w 0xfb43d144eb8666 0x1f4453d87cc8bf3 0x38425c46c78f96 0x27d40d944b9816a)) (q (w 0xa161428c848f73 0x1ee415880a304d2 0xacc16586c70972 0xf8c24b8763080a) (w 0x255438a8c6b1276 0x2b0c3a78795141a 0x8c427584d31626 0x15545a944b98666)))) (q (q (q (w 0x131c22d8c0106fe 0x223444488230f1e 0x2b0c3a7888710ca 0x30fc11884d31626) (w 0x11d4233803508be 0x1e3e19984eb0972 0x18bc081828f1aa1 0xd0c1a283030566)) (q (w 0x116c4f78397043e 0x1b1c1b080e11986 0x125c2078c551352 0x119c23a80350f1e) (w 0x28343a784b908be 0x24cc3ca8ac30dae 0xccc26982311626 0x2f7c446439789d6))) (q (q (w 0x1f6c68044b9910e 0x13ae1a3803506d6 0x21fc4138ad310d1 0xe0c27583471a5a) (w 0x1df438a8e39088e 0x255449c893b0dae 0xccc01a84671266 0x168c24b84050832)) (q (w 0x87c5ec46c7872e 0x244c2968a548f1f 0x18bc2b98303001e 0x1ee415884d50c56) (w 0x350c3e487630566 0x112405a84471352 0x10644aa8715006a 0x2d9424b84050666))))) (q (q (q (q (w 0x227c3b147c389a2 0x1f0c411817b02fe 0x112455183e3016a 0x255423387151276) (w 0x101420f8419006a 0xe5c3638333092e 0xf41d243978462 0x129c3c5403d8a5a)) (q (w 0x1cd44c988230632 0x48409181250eca 0x224425387e08d8f 0x3ab456287ee8ecb) (w 0x1d944f08c5f03be 0x47c3e1cebd1272 0x5c459547cd8212 0x264c41186d50e66))) (q (q (w 0x1f0a0b8c81f0e6a 0x4243e681710236 0x336c3f047c38d8e 0x1f6e43288911112) (w 0x21ec75689e118bd 0x237c20287db069a 0x119c23a81090bc6 0xacc6fa434d823e)) (q (w 0x208c39782b10616 0x5fc0bd881f1326 0xd461f834d0f76 0x1f0c22f846708ea) (w 0x25921a6c3970d8e 0x2c2c60346c783ea 0x7d413782c90ac2 0x317c4898ac10682)))) (q (q (q (w 0x27043b283c113c2 0x24ec75e86d70f12 0x23fc49989551272 0x4240b8811b0a6e) (w 0x33ba0b8c4d3146e 0x1eec61f88df02fa 0x117c2338475006a 0xd341998a3702e2)) (q (w 0x134c1cb82310afe 0x77c5d28c5e82e3 0x4c40f88230e66 0x1bb472a89128027) (w 0xe0c2b98303065e 0x18ac31783470f92 0x10145268423088e 0x15c08f8493173a))) (q (q (w 0x42447f80350026 0x24ec1e089550e2a 0x24cc3be8e391272 0xccc0b88231072e) (w 0x1cce3dc82b0869b 0xd340508c5514e1 0xd360b88231072e 0x178c6fc82cb0ec5)) (q (w 0x3a2c44647bb816a 0xac23e1c88710ca 0x1f6e15983031ada 0x22223f7c7631226) (w 0x87c3f787c38f86 0x1eec66187b90b3e 0x2b0c3a784410212 0x103c5a083610aaa))))))) (q (q (q (q (q (q (w 0xf8c4d48c5514e2 0xd3419983971276 0xd121a6c23102e2 0x87c3e189130fb6) (w 0x15543dc8cc30b3e 0x26a45a0896b06c2 0x1b5c3a7840f18aa 0x24cc561845708b6)) (q (w 0x119c23a80350bc6 0xe5c084834d08be 0x2c4c0b883330462 0x8c426981710666) (w 0x1c8c36a8ad282e3 0x23fc4c9881f1046 0xd3623381090f9a 0x135626a8d051a95))) (q (q (w 0xac22f1c4050925 0x1f243b182b309aa 0x10142248447016a 0x4c02b811f0926) (w 0x24ec38883e30f72 0x2d9423381090f2a 0xccc01a834d09a2 0x8c41cb81710b46)) (q (w 0x27c05085c28027 0x5fc02b8492869b 0xd3400984191952 0x4e1cb817109a2) (w 0x24dc1f182b30e65 0x13ac5d044d59276 0x3a7471c84931ce2 0x24e448e87110dc2)))) (q (q (q (w 0xd423387950d2e 0x47c2a885671d8e 0xccc0c4805700aa 0x5c40098231072e) (w 0x237c2e284d48027 0x26405081230b7e 0xe5c1188013013e 0x57467c401382e2)) (q (w 0x11fa02ac9731a52 0x108424b40a19082 0xb4411c805482e3 0x6cc29982b10b3e) (w 0x28422d8bfd12d6 0x8c4442817101c2 0x52c747805d1c8e 0x243c19989151202))) (q (q (w 0x180202ac01312e6 0x86c27b833d0b4a 0x34bc2238d6b034a 0x1fe4401804108ce) (w 0xb44694417182ba 0x6cc29982b10b3e 0x28422d8bfd12d6 0x26cc0b8803501c2)) (q (w 0x1a5c3be871114ce 0x202c40989330f2a 0xccc48a805502ba 0x52c1188293121e) (w 0x260c74780eb12e6 0x2c4c25c40558026 0x1d45d340a189a6 0x4e409b830300ee))))) (q (q (q (q (w 0x171c54b82b31262 0x28343a780a11122 0x1e54561877d0f12 0x52c44689031266) (w 0x3a3c05480d912e6 0x4c02a83331202 0x7cc69b40758462 0x127c2518555164a)) (q (w 0x39643c58623101e 0x205c2fe830b0a22 0x1fe4401857f144e 0x1ffc49987890efa) (w 0x29ec407407788ce 0xd2050c8131626 0x1d3c0508077194e 0x204c3ca8ac3141a))) (q (q (w 0x364199807502ba 0x3a3c11884d300aa 0x111a02ac0131306 0xd43ca87110f92) (w 0x574697879880eb 0x106401a846700ea 0xccc4c18497080a 0x24044f2801300aa)) (q (w 0x57444240138026 0x102473c40559016 0x1de1d8849280eb 0x2861ae83cd1739) (w 0x5c61d881250931 0x291a0d9ceb11289 0x1dc53842318836 0x206040850480ef)))) (q (q (q (w 0x188a1cbc3b50925 0x2e3c24c44099426 0x13561ce8da88973 0x13ae1ae841514e1) (w 0x34d20c3c1871d99 0x61a299c17b030a 0x32d44cb41878302 0x2a4c53e85bc8b4b)) (q (w 0xb7c4fd46d58c22 0x2f32391c195031e 0x70c4b147338a3e 0x1e666c2851f0a02) (w 0x2c23ddc8cd06c1 0x298442647c3812e 0x9c011845a8f9b 0x5640a8879c8fb7))) (q (q (w 0x1e760ae888882a3 0x5a643f81690f4d 0x86a3cec79d101d 0x2f448647ef9812) (w 0x2baa401ca0f1b46 0x26fc5d1480b8bba 0x283c56189391bea 0x283c0d18a50906b)) (q (w 0x14ac2b58cf690cf 0x2fd2442c59f0b3a 0x26c153489f8a56 0x183427c85ba8137) (w 0x23fe68a8810854f 0x3fa481c377151d 0x2d52486c0a901b6 0xb1432a49138ace)))))) (q (q (q (q (q (w 0x24ce0728b96922b 0x2516323864b1115 0x22c24b5ce7510fd 0x1a0c6d046d18da2) (w 0x1eb40d187a08d07 0x221c433884c932f 0x8e411d8bd293cb 0x17403081f093df)) (q (w 0x1a0e3418a5e83e3 0x2032509c2bd1505 0x2172527c1a31b26 0x2172528c8dd0346) (w 0x51a530c8dd10ce 0x1e7a4d3ca0f134e 0x284a0b1c7d702c6 0x5943f84a138346))) (q (q (w 0x29ee2b3863082cb 0x165a53ecd571d41 0x5440b14a838a56 0x58e52c88ae82a3) (w 0x51a0a1ca0f0285 0x283c2234147941e 0x130e50784c2888f 0x51225fca0f097d)) (q (w 0x283c0a44145941e 0x130650784c08293 0x112a25eca0f0979 0x283c226444b941e) (w 0x11265078448889b 0xf724b0ca0f12c1 0x283c1ef43dd941e 0xf8650783e087bf)))) (q (q (q (w 0x27b24fcca0f13f1 0x283c48d49ed941e 0x278e50789e29237 0x24e24d7ca0f135d) (w 0x283c54b4939941e 0x1b8e50786e294b3 0x1a5a49bca0f126d 0x283c3ca4697941e)) (q (w 0x2a5e5078ac28f2b 0x18da4aaca0f12a9 0x283c5654637941e 0x2b0e5078b6c9547) (w 0x2da2565ca0f162d 0x283c6064ad3941e 0x1c9e50787269617 0x24ea58bca0f19d1))) (q (q (w 0x283c1e2493b941e 0x976507825c878b 0x1dfa595ca0f17d5 0x283c494477f941e) (w 0x8b6507822c9253 0x267a331ca0f0cc5 0x283c0a6499f941e 0x2636507898c829b)) (q (w 0x1e2a3c9ca0f0f25 0x283c560478b941e 0x2da65078db09583 0x36325b6ca0f1b1d) (w 0x283c3b74b87941e 0x20e650788388edf 0x90a5c7ca0f1c01 0x283c1ed4243941e))))) (q (q (q (q (w 0x2e5e5078e2287b7 0x2c6a5d0ca0f197d 0x283c3544b1b941e 0x2e8e5078d3c8d53) (w 0x37e213bca0f04ed 0x283c62f4ba5941e 0x25fe507897e974f 0x394a5d9ca0f1b4d)) (q (w 0x283c3744bdf941e 0x2fae5078e5a8dd3 0x34fa4b6ca0f12d9 0x283c2a44bf5941e) (w 0x255e50789568a93 0x338a603ca0f1841 0x283c50c4c09941e 0x2b165078ac49433))) (q (q (w 0x4a396ca0f0e59 0x283c12f4013941e 0x1dee507877a84bf 0x316a606ca0f1d4d) (w 0x283c4a44c21941e 0x1d8e50787629293 0x378c28f85731aed 0x26a460e4a0f80e2)) (q (w 0x316e38a844a983b 0x13566c584d50ff9 0x3072152c2a512e1 0xf824b8c5d91302) (w 0x113239ec36b0e7a 0x2c841ef49819356 0x38ec1458d5a9643 0x17409b4c5f95d6)))) (q (q (q (w 0x11b423986ee98d7 0x11ce36b8bd888db 0x51a642c90b0289 0xccc2374b219642) (w 0x1002237c6110562 0x275c5bc4c978796 0x3296087814493af 0x196a653c0b70cb5)) (q (w 0x13041ee8dc7008e 0x32fe0ae8812996b 0x130a661cded028d 0xfac663c9090e4a) (w 0x2443724ccb828e 0x6e46564091884e 0x86404480450032 0x26cc0a381450436))) (q (q (w 0x2aba372c2751296 0x2abe6e3865d153e 0x22400c80450cb5 0x51c0a2821b0432) (w 0x2e2a656c909124e 0x2e2e0d5852305aa 0x301266dc5e515d5 0x8345534c05894e)) (q (w 0x15ac0384cdd9606 0x146e0e0851a99c7 0x1b841a286e50685 0xe54577846e8dcb) (w 0xb6422d84570c2a 0x261c25e43958902 0x2bbe321846712aa 0x1a5a65fccbf1119)))))))) (q (q (q (q (q (q (q (w 0x33b60a48ce99296 0x2a5a677c3d10aa1 0x3e40434d05937e 0x348e0318d15826e) (w 0xa3c2f784850161 0x34b64a58146851f 0xf7a551c1df1545 0xfac26189d193a2)) (q (w 0x38a418186329a5f 0x1cac37089ff0686 0x8ac32484c30e62 0xe0c561463387d6) (w 0x34f618c8da09a77 0x34fe343865f1b3d 0xf826a1c1fb0cb9 0x4c44749b7936e))) (q (q (w 0x35764c081489a97 0x20520f7c3ff03dd 0x131c4744d6b82be 0x1c0c4a581449adb) (w 0x36363258cf89aef 0x363e0ca818f0326 0x325431683271b19 0x3256295862d950e)) (q (w 0x35f26c9c64b110d 0x22226cec2dd05b6 0xa1c6c64da38c96 0x21326d3ca87071e) (w 0xe3c6c64da98c96 0x36c654386311492 0x262a6e0c64b1119 0x21fa6e1c973028a)))) (q (q (q (w 0x1d5c2b24dc98c96 0xa941cf860e9bdb 0x272c2dd8c1f0146 0x319463042a58bb2) (w 0xd6423e8bae98c3 0x13441528c6106ae 0x363c4a289dd150e 0x31945cc42a585c6)) (q (w 0x277454382a51bf3 0x18b2152cd8f128a 0x159c4bc8a830c0a 0x18b64a289dd150e) (w 0x27742cb86051929 0x369c3174c95928a 0x27743078da78396 0x2eba700ca87128a))) (q (q (w 0xe7c7008e038bb2 0x2f1c630835913fa 0x26443168c950ae2 0x25144ee8a87054a) (w 0x369c6c342a59b1e 0x2f1c5e684cd0bb2 0x2a9c58189790ae2 0x277454382a50a3e)) (q (w 0x2642152cd8f128a 0xbcc318462d8666 0x318469c826898c3 0x2a1c2ca843315da) (w 0x318615289dd128a 0x75c0ef85511b45 0x70c15880b51986 0x18244c589731b1a))))) (q (q (q (q (w 0x87c318862b0416 0x251454385950866 0x318415283991932 0x12e2304c62d13ba) (w 0x32644a28a870b2a 0x182419a82a50732 0x8ec11c8d8c8973 0x2a1c2ca84330972)) (q (w 0x12e6152894513ba 0xff421a8b9914e1 0xa944a28a8704f6 0x252c6e145959b1e) (w 0x171426385ab0ee6 0x18ac6d184050212 0x32645bd84930932 0x30746e0840307a2))) (q (q (w 0x277454389451a3a 0x1c46c984d30c13 0x34742018c1d07a2 0x277454384b90b2a) (w 0xa961528399128a 0x80610081f905dd 0x183225cc42f0f99 0x18b657585958b12)) (q (w 0x364c2e284c70ea1 0xd642108b4f0c1a 0x13346e08da30aaa 0xe9c4ee82a513aa) (w 0x159c2b883b7001a 0x2dcc3184751950e 0x35dc1ee47cd950e 0x124c24b83a70212)))) (q (q (q (w 0x2514294859896e7 0x322c4894c6193ba 0x25c45f08baf1b1a 0x2a1c1ab83590a52) (w 0x251415289dd113e 0x36342b987cc92e3 0x277444f8a8717c2 0x18223e6c945054a)) (q (w 0x16446c984d303de 0x2dcc60f87cd0a3e 0x26a44ee894512e2 0x7be1f1898b150e) (w 0x124c57585d91499 0x2fa41d38d93190e 0x30d434486ff07ba 0xa941f181ef1b52))) (q (q (w 0x262c54389dd128a 0x15c470141ef8882 0x336c28f8b0312f2 0x2cdc1f0459195d6) (w 0x1a2438886ff089a 0x293661a80cf0d0e 0x125c1d38109125d 0x159c5df4b378926)) (q (w 0x32560848144977f 0xe9c3a184991296 0x368c263873d09e2 0x307c6e084d3177e) (w 0x25c43e68509166e 0x364c1b58a4d1b52 0xa9422081ef0b22 0x2a1c4d489dd128a)))))) (q (q (q (q (q (w 0x18246d841ef9316 0x29246c6820b13b6 0xd8426985710c62 0x16246c9840f183e) (w 0x227c4d487cd0a3e 0x2a1c4ee8945054a 0x18c41058c608b23 0x14a45f08d8d0ae6)) (q (w 0x2514152889f0b22 0x7bc71a8a8713ba 0x18261d383e08b23 0x116c39ec49906c6) (w 0x51405a81090f9b 0x1dc44a586ff028e 0x2a4c6c647718ee6 0x1dce1528a87181e))) (q (q (w 0x364c263897d1b45 0x2a1c2d584c517b6 0x25c64ee8945054a 0x18bc30882870ee5) (w 0x368a3b9c2a5150e 0x36346c98bfb098e 0xa94543832717b6 0x25f626289dd128a)) (q (w 0x26bc526cb3b0b5d 0x101452380e69677 0x25f46c685ab05ba 0x2cec1248991064e) (w 0x1dc42c88da90566 0x179c2e282a51316 0x38d43b985d91b82 0x39e4ee8a8703de)))) (q (q (q (w 0x2efc2028cb91b45 0x14a42c48d9309a6 0x26a44a286151c76 0x1714152898b0ee2) (w 0x38d43b985d91b82 0x16264ee8a8703de 0xd84202875112e1 0x39c318857116ce)) (q (w 0x17646e085890c0e 0x1dc43b985c50bca 0x251415281ef1c6a 0x262c54389a913ba) (w 0x7be2b98bf081cf 0x41c08280291bed 0xb7401c897b03aa 0x1626295889f0476))) (q (q (w 0x16246c68da513d1 0x25cc48081ef1d1e 0x251415280e70296 0x1332073ca8713ba) (w 0x14ac4ea8ae117f6 0x39e0738dc8854b 0x35fc2b98de90c61 0x164657585e7054a)) (q (w 0x212a303cdb51735 0x1d4652e88710d52 0x18aa3b8c98f05dd 0x227c62e8d7f0ae6) (w 0x8940ce8ba08ee7 0x30042a183bf129e 0x91c54b874f03be 0x385c51d419d8b5a))))) (q (q (q (q (w 0x28340ce49458ae6 0x131c41388690f2a 0x28343ca419d915a 0xccc0ce49718b5a) (w 0x15fc30b89451152 0x31746bf81f3114e 0x176426985c5113e 0x39c2c8887f0ee6)) (q (w 0x111422c88a0833b 0x13c43718363016a 0x183430885090566 0x1714202879514ce) (w 0x229c12485ad0b62 0x6744288795141a 0x35fa3b9c0e70b22 0x2d9c318832717f2))) (q (q (w 0x10142f3877310d2 0x22b407385c51656 0x14246c084f28ee7 0x299c45387730c1a) (w 0x39c2c8819d0f2a 0x306c19382628ee7 0x16f470e8db30146 0x1a642ec86d50b76)) (q (w 0x131c3b9419d833a 0x14dc268819d115a 0x22a20cec591114e 0xa42131c19d147e) (w 0x341c13d821f02d2 0x8146bf852b1506 0x179c2f286310606 0x21fc4528a3b04c6)))) (q (q (q (w 0x674454856701ce 0x355c103896a82d3 0xacc25783030682 0x2fec34c85d91a1a) (w 0x22a42b3816909a6 0x21fc6da86d7033a 0x200a0b4c0e70b22 0x8ac59e419d82aa)) (q (w 0x2ba41c884fe84c7 0x16464ff8636895f 0x257a36ace6910fd 0x1dce31b860713fe) (w 0xf82401c7150899 0x11163808149088a 0x1a5a4a2ccbd152d 0x39c504495f9632))) (q (q (w 0x25f60a2880692d7 0x26124c5cdbd1101 0xd201bc03701ba 0xc9473349858242) (w 0x26460908068931f 0xd02039c073026d 0x242436b89dd9d5e 0x3fc15980b5028e)) (q (w 0x39c504c98b020e 0x35a2523c8071102 0x2a4034818500a6 0x5ac01c8991148e) (w 0x21c1d28dfe94bb 0x5140628e3e950f 0x249c10c8909028e 0x9ec45d822b12c2))))))) (q (q (q (q (q (q (w 0x74445f8a8707c6 0x9c08282dd0396 0x2bc52e80150046 0x22d444a882b148e) (w 0x4a417188531316 0x1a4440803902d6 0x1bba011c8071322 0x180436b8431195a)) (q (w 0x2f3c45f89b9068a 0xf9445d8dc51a46 0x12fc1f183e907d6 0x1b9439887830986) (w 0x22d444a882b1166 0x39c0c6816b1316 0x291e22f89911102 0xe7c07e80af090d))) (q (q (w 0xff4043439f83a2 0x2bc13d4a5d80c6 0x1e0a039c16b00e6 0xe7c30180b51a5a) (w 0x26e4039859f0a12 0x22d452e8bcf117e 0x39c01c816b1316 0x201c011845f1322)) (q (w 0x26e44c58c2080e7 0x22d40318bcf117e 0x8c22f888101ce 0x36821cfc0731176) (w 0x4ec39883030dc2 0xe7c04383e31256 0x5ac4c580731176 0x264444080e70072)))) (q (q (q (w 0x1ce403802308be 0x22821cfc0a9026d 0x8c039821f148e 0x36dc2614023900e) (w 0x1cc2039c0e71316 0x20ac45980730dca 0x2204073898b112a 0x26e2039c21f100e)) (q (w 0x22044c589530c2a 0x163c1598509148f 0x39c4c5822b12a6 0x27fc39886e11102) (w 0x22041f1892b0e56 0x26e405789dc8e57 0x1cac1cc8bcf06c2 0x18c49587310dc2))) (q (q (w 0x1cc042807d07c6 0xe40b5898b116a 0x201c4c8888101ce 0x26e451840738046) (w 0x262c45a8bcf0272 0x51a1ccc88101ce 0x252c1cc80ff016a 0x24ac05787310dc2)) (q (w 0x297404283e304f6 0x22d403988bb1b8a 0xe40c6816b1316 0x8c40389911102) (w 0x1b5c484814680e7 0xe40b58a088733 0x201c4c8888101ce 0xba395c07308be))))) (q (q (q (q (w 0x18c0c283610722 0x72c0e2807d00ba 0x2bc01c816b01e2 0x18c50d402f8152) (w 0x291a078c07d03aa 0xa407881cf0732 0xbc08280b501d2 0x262c45a827b1176)) (q (w 0x8c403803902d6 0x2a4057807308be 0xac1d2402f8e56 0x18c082818506c2) (w 0x1fc0e581cf00ba 0x2bc054802f010a 0x8c039845f0e56 0x8e01c816b116a))) (q (q (w 0x38f2017c2b31b35 0x26140348023131e 0x9ac416407382d6 0x1a4011898f00e6) (w 0x2552011c16b130a 0xa1c6a24073930e 0x61601187c681e3 0x18da135cbcd15c1)) (q (w 0x36d456343998ea6 0x1a621d2c5570c76 0xaec0c2472b979e 0x278c30381858fce) (w 0x246a4c2c8531316 0x262c3e384d50576 0x99a4c8c80710a6 0x1b9434b49dd8146)))) (q (q (q (w 0x39c44089e38456 0x225441588b3100e 0x13544d34a099316 0x286e429898b100e) (w 0x195a518c08b0cad 0xfac2614a4784e2 0x2b1e2f3862e950f 0x2a72570c1bf1651)) (q (w 0x262c44089b91242 0x250a490c6390bea 0x250e2fa89b91b6a 0x255258cc2951c09) (w 0xac0814b298e02 0x2e644c8843f06fa 0x2a6428283cb06c2 0x7340e58979043e))) (q (q (w 0x22d42918df30386 0xae50488bb147e 0x18c2081cbe30999 0x159c081882d0646) (w 0x14244914103899a 0xac081443f843e 0x134c2a880e71102 0x22ec266856700d2)) (q (w 0x10fc2cb402b9412 0x29ec45d41038b3a 0x10fe03482f51412 0xaa491ca7b0999) (w 0x25f2015c4cd087e 0x353c204443f8212 0x1026460898b057a 0x10d424dc1210935)))))) (q (q (q (q (q (w 0x72c16e89fd0912 0x188c2e28de315d6 0xcc420488bf1a0a 0x15542a2856b105a) (w 0x39c46084d3099a 0x38ea198c3031102 0x2844204cde318ce 0x22fc0388de91b8a)) (q (w 0x2cf615e895e9677 0x262c18183311676 0xcc644080e709a6 0x25f403780430cf5) (w 0x242433780cb018a 0x201c36b86dd1766 0x8c3d48229168e 0x225441589290582))) (q (q (w 0x39c03482e31316 0x353c4408853057a 0xf8c60287e70056 0x214c15e88c11316) (w 0x10e0158d4f1102 0x20b4726821f16d1 0x353c02181030ad6 0x1334269898b057a)) (q (w 0x22ec015888101ce 0xc02037c8531412 0xb064c58069087e 0x7a42a38a1100e1) (w 0x1dac2d682410582 0x1ea44b586d71212 0x133426288bd1316 0x1a442983311102)))) (q (q (q (w 0xac03788bf0812 0xb0650488bb09a6 0x1c42a285e31655 0x131445e82c11b8a) (w 0x22ec07384cd09a6 0xb0603788bf1412 0x371455383e31275 0x97c3d443319316)) (q (w 0x1714575845f0662 0x22fc20482b30582 0x282445d898b00de 0x2204073802b09a6) (w 0x250416d899080df 0x134c50488bb0a3e 0x63411e80e70056 0x1ea4114806f0322))) (q (q (w 0x288436d42c19102 0x353c0218b470b3e 0x8f416088bf1372 0x22ec429898b0f52) (w 0x2204073802b1412 0x6360378191031a 0xb0607385091285 0xb042cf821f1309)) (q (w 0x22ec45f8d4f0086 0x39c01588c11412 0x612021c18d1102 0x262c1a183450632) (w 0x2614460418590a6 0x63444080e70056 0x2bac22f893a831b 0x167c4a083e30516))))) (q (q (q (q (w 0x10c28f818d043e 0xac073806f0322 0x282445d898b09a6 0x11b454f8b488057) (w 0x1f9c01187c70576 0x20ac45984a3094e 0x1842021c853112a 0x1be2f2862f14ea)) (q (w 0x8c3f38e331c61 0x26e413f8abd0682 0x10c460806f117e 0x20ac45982250442) (w 0x22d413d898b112a 0x10e22f8a091176 0x2da4460806f117d 0x1b5c4298043130a))) (q (q (w 0x22d413d8db50e4a 0x22ec49d845f0cc6 0x22041f1898b1412 0x31fc11680168087) (w 0x1bbc44086690452 0x24ec21583bd070a 0x1ea41ee83df0cc6 0x19b439287010086)) (q (w 0x22846da89550dae 0x214c4c588951166 0x262c21f401787c6 0x1be10f82188087) (w 0x22ec51d8d8903ae 0x250a0c6c02b1412 0x219c4ec427f9a9e 0x214c284827f117e)))) (q (q (q (w 0x1bc2cf42c19412 0x282445d81d70582 0x5c34b89b3031a 0x169c19b829c8583) (w 0x1bb41e087930c4e 0x36d43c48c7b07ba 0x255438086970d82 0x13cc21183670d52)) (q (w 0x68c1b0826d09ea 0x14ac4ec8529105a 0x22cc284827f117e 0x22d442988951056) (w 0x1cfc45e8a091176 0xcc644088c10c6e 0x167c10f86e5100d 0x22cc44083310813))) (q (q (w 0x6344c588951056 0x5c45086971366 0x336450488bb19ca 0x15342aa8553074e) (w 0x14020c6c02b0582 0x1aa40cc88b713b2 0x87c5b488bf0436 0xb0634b89b31316)) (q (w 0x148441683231c5d 0x3a0445b89d91c9a 0x167c2ce85090ae6 0x22ec42980690582) (w 0x5c01588bd1412 0x63431b873f1172 0x276445f402b9102 0x214c284827f1d02))))))))) (q (q (q (q (q (q (q (q (w 0x18dc39f88bd1412 0x1a5c440802b0812 0x20ac459818d1172 0x282445d898b112a) (w 0x3a1a00bc0e7002e 0x2af411484c10d9e 0x19bc4c388a10f52 0xf8c13d89cf123a)) (q (w 0x1b5c36d86dd0dbe 0x18a41a087e70206 0x225445983030652 0xae2e288b51316) (w 0x87c081c27b0b3d 0x262c5a383450f52 0x14ac6c3418d916a 0x282445d82b31372))) (q (q (w 0xc9c59f427f802e 0x1a450488bb0583 0x16dc17e84968663 0xc045c884988813) (w 0x1b5c48484090086 0x159c1b0852d031a 0x22fc4dc86310ae2 0x17842ec85df105a)) (q (w 0x282445d88b510a6 0x1a444080e7002e 0x3832021c62f0662 0x72c21a859913fa) (w 0x14ac6c389d50b7e 0x2a64666418d8bb2 0x16642cf84d10ae2 0x22d40e281cb1a0e)))) (q (q (q (w 0x1ea460388a0887f 0x333424c86cd074e 0x341c2cc84d10ae2 0x3f2296c9cf116a) (w 0x107c20a80b302de 0x1ea45d98991016a 0x14b410f8dc5039a 0x22ec2de85bf087e)) (q (w 0xbdc40380171412 0xd0436b832905e6 0x1a4191882d04fe 0x10c18180e70662) (w 0xaa059c8811316 0x284c45b402b8bbe 0xac05985090a46 0xd0436d818d117e))) (q (q (w 0xbcc41681b504fe 0xcc402183030646 0x214c4c580e71102 0x5c50488bb116a) (w 0x26e44af402b80d2 0x230431e898b0a56 0x220450488bb0056 0x132c37586b28087)) (q (w 0xa84279808b04a6 0x2a72059c1a3053a 0x230431e898b0222 0x263c3f3888102df) (w 0x184422f8ac4831b 0x1f9c0c682b31372 0x18f44c58043131e 0xc0c034802b1182))))) (q (q (q (q (w 0x17fc2e880b28087 0x63648e865f14ce 0x26e4308845f1811 0xac460863d1316) (w 0x13cc29c8866839b 0x9fe31b873f0346 0x9fc4ec8943117d 0x214c6da87890c46)) (q (w 0x282401588c10c7a 0x10c2e283030a12 0x263c49087e684ff 0x22dc4ec8523117e) (w 0x230450488bb00d2 0x10c2e285090056 0xd040c686da85e7 0x214c4c588811372))) (q (q (w 0x18f400b85a305c6 0x22fc034802b1182 0x63617983030a12 0x82c50183cb1345) (w 0x14a42ed882d06c2 0x22d445c818d0a56 0xa3400b8a091176 0x5ba021c27f0086)) (q (w 0x2d1a0b7c8810056 0x1f9c01187a90222 0x18f4429898b02de 0x446440802b1182) (w 0x27e208bc08f022d 0x262c403811109aa 0x22fc01588c10c7a 0x31d41a241119372)))) (q (q (q (w 0x94c3a186b10dc2 0xa8414e808b0166 0x131439d40b38346 0xd040f48ce50dae) (w 0x262c1368315105a 0x3994265416f8c7a 0x1cfc36b84f3068a 0x5bc05986bd0d72)) (q (w 0xb8c4c5882b1166 0x2ce29b81a30c7a 0x1f9c0b7c3af1ad1 0x22d430881cd179e) (w 0x13cc3a0898700d2 0x1f1c0d186fb098a 0x276405982b30576 0x230428481110a56))) (q (q (w 0x22ec00b85a30056 0x2ce03488531412 0x15ac4d183d30425 0x176c416836103d2) (w 0x22020c6c8b50bba 0x1a400b818d0166 0x22ec294852b0086 0x4ea059ca090222)) (q (w 0x484033813d01ee 0xaec3f383610f8e 0x184444081cd086a 0x16ec120829d0566) (w 0x10c45a88530b7a 0x1a4649882d0a52 0x282445d852b002e 0x8a45e287a88087)))))) (q (q (q (q (q (w 0x14ac41688530d52 0x22ec01588c10c7a 0x176c4408a0913b2 0x1a5c39286c10086) (w 0x2cc2688db51926 0x18f400b88530346 0x147c034802b1182 0x282408889d91176)) (q (w 0x214c35489d88087 0x87c01588c10c7a 0x10e0888a090086 0x24e426183f71b7d) (w 0xc5c30a818308be 0x22fc15982b9056a 0x2da430382910f52 0x225441588b3030a))) (q (q (w 0x87c02188531316 0x18f46da87250dae 0x19e440802b1182 0x8c3e382bb1435) (w 0x230431e86968047 0x8c42940b38056 0x1ea4114821a8047 0x26cc42981a30046)) (q (w 0x1ea42ed81028047 0xacc4dc82290c1e 0x1f9c18c8a9d0686 0x22d44c588810046) (w 0xac460863d002e 0x19c0218a091176 0x1b92011c0b30dc2 0x201c44080b38452)))) (q (q (q (w 0x262c44a882b1166 0xac460863d0d2e 0xe9c20a849a81ef 0x1d4c253853d0fce) (w 0x131445c86370cc6 0x1b3413d84af15ce 0x15541f180f70f52 0x8c45b85990b3e)) (q (w 0x18f400b88b51316 0x282445d802b1182 0x5e033804300d2 0x1bba011cd050c4d) (w 0x2aaa015c46108ca 0x198a021c6d70efa 0x2552033c63d094e 0x8a034c36b18b6))) (q (q (w 0x171c3c940238616 0xc8c1938e7281ef 0xb4416a8e728207 0x38c072875e8223) (w 0x6160738a96827b 0x21920c6c3990a85 0x30d20e6c879057a 0x84e42f8813197e)) (q (w 0x27da13fcad50d2d 0x85a179c18b0ae6 0x2e640b442178456 0xe6613d88f88663) (w 0x153221fc6611c51 0x2b5a24dc631040a 0x1d8418186310aaa 0x1e6c6da829111ea))))) (q (q (q (q (w 0x39c43b8cbf115a 0xc1448b452d8456 0x89400c8de118ea 0x27e410e81450442) (w 0x36d436b81df12b6 0x1a5c332894b1366 0x51229cc29301ce 0xad415c83071c12)) (q (w 0x181c148894b0196 0x15ae073869713f2 0x23d42aa8aaf0045 0x22741c0891316aa) (w 0x1b5c65f883f119e 0x8e0738db50f12 0xd9450083e50ddd 0x28541ee83e1117a))) (q (q (w 0xd742118497074e 0x1ec401183990932 0x8941148109022a 0x1c040a2821f0442) (w 0x1a5c4aa894b0dca 0x234441f88cf113a 0x23b40738813197e 0x14e419a4023915a)) (q (w 0x12641e58ea88703 0x8c1c088e68733 0x20fc467889d0a5a 0x223443b8813197e) (w 0xe0664283428047 0x3682296c3cb16fd 0x5ac695443f887e 0x36240e789788a73)))) (q (q (q (w 0x178e1ab89028b6f 0x4d2330c21f1be5 0x29cc30a46698232 0x30d2336c60f0bca) (w 0x25c2337c0cf1302 0xfac41c46db898e 0x1c4458884488dd7 0x8ac532473b8f2a)) (q (w 0x1e4e1e58cee8ed7 0xd0a3d4c0e712a9 0x22423e3c88b1c5a 0x22aa3f3c8f10456) (w 0xecc2a8482b99d6 0x25cc08e8c6a8767 0x325a416c14b1202 0x1f44b9439b8736))) (q (q (w 0x329440b48538296 0xb7a3fbc87b0fee 0x176c55c8de30906 0xb7e0c58191178a) (w 0x378a43bc38b0a35 0x122244ac2d30bba 0x378c71d843b13fa 0x5f604f817c9143)) (q (w 0x222444386db1119 0x119c49646db81ce 0x22d623384be9167 0x125a259c4b31c61) (w 0x2f1c49948b7881e 0x139410448bf86c2 0x23061e686308413 0x239e2ef84150b7d))))))) (q (q (q (q (q (q (w 0x1f84400814f0f49 0x17642dd414f82a2 0x23d60758e8e82a3 0x2f5247cc63d1811) (w 0x19246d0463f8c7e 0x245e11d8b8a9207 0x2a1a147c43d051d 0x190c00949218c8e)) (q (w 0x24a63248d3c8027 0x1cb2119c6450465 0x18ec341472d8c8e 0x24b60738d4a8d07) (w 0x10fa499c4db15c1 0x18ec5fa443f8c96 0x250e31e8ac48c77 0xf24a4c6411291))) (q (q (w 0x5ac2c4403d86b2 0x25ae3238cca8b13 0x348a048c34b0121 0xd2c03a497182d6) (w 0xd2e07387c680eb 0x30822a4c6470a91 0x192413147c78c96 0x1926325883484c7)) (q (w 0x3d2322c6450ec5 0x18f465a40f5866e 0x18f60738342866f 0x192e0a389090dae) (w 0x178a009c5f50025 0x39c3bd435b86b6 0x1d8e0c88a0e8bc7 0x3da3bdc6471a5d)))) (q (q (q (w 0x191c60640f78c72 0xf61ff803c8c73 0x2792323c0e71749 0x3841ca483581ce) (w 0xe061148380872b 0x15ea4bec4811ac5 0xb7e0388aa705be 0x355a2bdc52709a1)) (q (w 0x51a4c0c3270646 0x29043fe498593ae 0x26461108932931f 0xf724d1c9810c5d) (w 0xbdc24b49b99756 0x27662d9845493af 0x8da187c30f1941 0x16fa11bc6910d5e))) (q (q (w 0x176c153409b8136 0x1a4614287fa854f 0x1abe3df82cb10f1 0x98620e82610b85) (w 0x56e0ad83ed0cc5 0x994576820f0ff5 0x4ec480441d9396 0x8d444749e58296)) (q (w 0x27f64c7881493ef 0x23ba0e6c1cd1095 0x280e42e888b057a 0x28264068d611029) (w 0x15c413d83910805 0x23ba507c5990b3e 0x23ec4b64a138c72 0x9941078aec92db))))) (q (q (q (q (w 0x286e15e863e841f 0x2432510ccc70289 0x39c039490d88fe 0x1f7c18c887a80e7) (w 0xdac22349e193c2 0x2996031813a9483 0x8262a582090aa5 0x2032539ce931155)) (q (w 0x1f2a53ac859019e 0x290422488590186 0x1236246888a8187 0x1e5a541c5691505) (w 0x6042e147978bba 0x115c24b8c9b0132 0x3b1c20c8ad1076a 0x1e5e3cb8208950f))) (q (q (w 0x111c6468d0f14e9 0x2a5e2238ebb0892 0x12fc26183e91b8d 0x1edc16588149533) (w 0x4be1c4812e9557 0x19a2557cd090a7d 0x13f423746698152 0x38416c845b08ae)) (q (w 0x216c51c88e889fb 0x1bfc1f04a399112 0xa2407f4ac58c6e 0x17645494289820a) (w 0x1f94184887e95ab 0x11164e0844495af 0x26b2570c1df174d 0xd8c1ef49ad94e6)))) (q (q (q (w 0x2b5453e4b3b8a0a 0x1ebc0ac86e4967f 0x232c44d80e711f6 0x16320acc88b1076) (w 0x23ec1f7489b8456 0x19da1f7c88b0f4a 0x284c45746778516 0x130409784be9427)) (q (w 0x1b5c39283430682 0xc2434289090cfe 0xd0e0048d0a825f 0x14f253bc5a314ed) (w 0x13ca1e1c3bb0786 0x126a5a4c1c10372 0xf44553449b8ade 0xa1c53e4b7f80e2))) (q (q (w 0x99434c8ad51b56 0x1a66267834c850f 0x2e2e208847b08ad 0x10645358b850361) (w 0xdd4290850513ea 0x27145378d8306c2 0x99466a832e8363 0x21c24e2cb65041e)) (q (w 0x216a4fac873098e 0x119c49d4a6b9a22 0x2e6e62a8b989723 0x142444889790919) (w 0x1e0c36786030b8e 0x1b3e1f1847501ce 0x130c367894b12dd 0x1cc47a847501ce)))))) (q (q (q (q (q (w 0x12e4426888f0f82 0x36c06f88228d9f 0x25be3a5851c91eb 0x1e5429d8a671b71) (w 0xdac59483e110ce 0x39c6808ac4974b 0x1a8e35181e4958b 0x1ea25dfc4191685)) (q (w 0x20045eac1451382 0xeb44db8a4097e3 0x2fa24dbc6f90056 0x4544db83e51652) (w 0x21341998865159e 0x21f444180e70cde 0x2fc40848b111042 0x220440080150a6e))) (q (q (w 0x2efc3e4887f110e 0x26de012802719fe 0x2902594c71512a9 0x124c5f484050976) (w 0x2b144aa83a70e02 0x21fc443888101ce 0x940138cff177e 0x26de0738b29136e)) (q (w 0x2ca6027811b1045 0x12741d38ac510fd 0x2ca64db8b29158b 0xf9425d8a010055) (w 0x1c0438a8be91482 0x21fc34b89551296 0x208443e888301ce 0x107c41180411002)))) (q (q (q (w 0x11044db8b29080a 0xeec5f444bb89d2 0x24bc34483ad0dfe 0x1be4480810f194a) (w 0x357406380cd0cb6 0x2004410887d021e 0x240433746f98fc2 0x1be44328333109a)) (q (w 0x1274202887f0f92 0x200429b804100a6 0x127625d84e90882 0x1274411841f1589) (w 0x12762748441136e 0x1be60738ce91949 0x1f84400890110ca 0x127402788230246))) (q (q (w 0x9fa24ec9b70976 0x33f412080cf0332 0x107c4bb85c3109a 0x221c26780511046) (w 0x26dc0738441093a 0x1a646cb427f9002 0x26dc26780511046 0x220224ec27f1102)) (q (w 0x328a25dc27f1b2e 0x12ec02788230132 0x9fc4408419136e 0x83c143427f893a) (w 0x1c40e18d84850f 0x142c74041c3999e 0x152c4a88552893b 0x320c60183608977))))) (q (q (q (q (w 0x16462c8858e8a97 0x1fb234cc43501fd 0x1a4243ec8e30632 0x289c50446919352) (w 0x8ac4a489829103 0x2e8211aca3d046a 0x4d24a4c1d7043e 0x1a5a03cc07b00f2)) (q (w 0xb44724407b8166 0x1a6621c869892a3 0xcba396c22b0e59 0x116a197c62f181e) (w 0x8ac303402d805a 0x8ac3b98b6c936f 0x28266408ad08ee7 0x74e1d181d30a69))) (q (q (w 0x173c49b842b0c41 0x1b5c19f8a9f0dde 0x162c28a8db50f12 0x20921d1cdb50ec2) (w 0x188616282c90bf6 0x20964a989891241 0x3da562c4050c9d 0x36d439284bd0b02)) (q (w 0x2b4654f87e0897b 0x1f643f485810c46 0x9d46a145818382 0x65a594c6230b1a) (w 0x155c2af8a8904de 0x371c6df85811652 0x267c2fe81c10a2a 0x171c3f187d90fd2)))) (q (q (q (w 0x1e243be8761093e 0x19043ca8a0d1b6a 0x11c431087e08a2b 0x36d43b087890a2a) (w 0x19043f187d90fd2 0x1f8228ac49f0b8e 0x1fd22c0c61713c2 0x2b441d24b2994b2)) (q (w 0x1e545068b770992 0x1df42ff8d610a2e 0x270c39b87071b6a 0x119c2388dc71b7e) (w 0x127c25185151652 0x19043f187d90fd2 0x65a28ac7f50b8e 0x358428b8a8904e2))) (q (q (w 0x157c2e386410bfe 0x1604171831c9513 0x1b4c544862104ea 0x157c2ae86ef0dda) (w 0x3dc3b08789141a 0x1fa46da87950f16 0x18ec32087e30fb2 0x11c46da877d0b8e)) (q (w 0x14543fa864108d6 0x36d425e8c52863b 0x171c3208515063a 0x3afc2a6431d8fea) (w 0xe444ec8b4e897b 0xd84611893506c2 0x2f1c55c8aeb13aa 0x145628f8d2516fe)))))))) (q (q (q (q (q (q (q (w 0x15766ac8d57199d 0x18422afcdd90a01 0x10442ed84570136 0x14ac62386148137) (w 0x11e42088acc8b03 0x375c3bf464186b2 0x38222c1c5830b0a 0x2f425a458598f2)) (q (w 0xccc409885f115a 0x22340b380e70046 0xb1c30340238fa2 0x2eac5bc4167844a) (w 0x227441f89e28da7 0x223465f80e7119e 0x1f46181895e8eff 0xb540ea80af1895))) (q (q (w 0x25440308cf3006e 0x5ac0198025010e 0x5ac68a47d98046 0x1cd43ec80848fc7) (w 0x8c0b580a901f2 0x1bb4211836081f3 0xb1407e8c7b0076 0x4e41818df50566)) (q (w 0x84c3f1805d01f2 0x11fc5e788bd11e6 0x12d405a88d112e2 0x1a5c44e86e5043e) (w 0x51408488cf107e 0xf8c011816b1382 0x22b449d83e907ca 0x223465f80e712aa)))) (q (q (q (w 0x4e415987d081f3 0xf467942138202 0x21c1b0802700c2 0x23440198a5d010a) (w 0x15d41eb47d182d6 0xec01c836119e6 0x174041808700a6 0x2b42bac7d10e6a)) (q (w 0x3e410980a9015e 0x23b4468893b07c6 0x87c25a80b50efe 0x20fc34b889d0dca) (w 0x22b40a28109119e 0x25544e0888d197e 0x3e6011816b01ce 0x2bc056827b0ae9))) (q (q (w 0x84c0b588d10152 0x8c0b580f908be 0x12d405a877f11da 0x1a5c44e86e5043e) (w 0x51408488cf107e 0x27044468cbf115a 0x16a011c0e712aa 0x31ec33580a70626)) (q (w 0x196432686ef1c62 0xe0c00d83e51aca 0x22411083e107ba 0x8c3f98bab021a) (w 0x12d437281450212 0x1a044e08701115a 0x227441f89550d2e 0x223465f80e7119e))))) (q (q (q (q (w 0x119c225402380da 0x20fc03d405b86d6 0x32fc07388cf113a 0x8e01187b1111a) (w 0x7041c685fb1645 0x8e0118812814f 0x18e41f5844307bd 0x84e257859e81f3)) (q (w 0x15d666e851f095d 0x257a2fdcca708d9 0x30cc54f83a504f2 0x19ae28f8de684f3) (w 0x24e2340ca9f1679 0x60c6df86ed08d6 0x8cc11783f707e6 0x8be6da86d718e2))) (q (q (w 0x8ce07385f712bd 0x101424c83a71541 0x1a5a1f9c109092e 0x171c1d243f7948a) (w 0x133c5bd8c908e6b 0x1ec667f80228eff 0x26e5e3809b06c1 0x90a3e8ccd70045)) (q (w 0x106c24b424383be 0x1f8e65480228fb3 0x20123f9c54b150d 0x2db440a48139442) (w 0x190e32184c2907f 0x197c0cd8cb31b3d 0x217e344899b0d0e 0x16a42e1c5c30045)))) (q (q (q (w 0x18aa2d4c405098a 0x29fa446c56d0c0a 0x8a44ec9fb178e 0x1cd444543438686) (w 0x1572456c8911112 0x41a45eccdd1016 0x7460e9853503a2 0x15822c8c0e70b21)) (q (w 0x5cc35348cf83fe 0x2392353c17502ee 0x273401148d19a92 0xbee17d881491db) (w 0x9a220cc4190045 0x95c01142698b46 0x17762ee802284af 0x8a2f0c5e10045))) (q (q (w 0x16ec01145bd8b7a 0x16fe2df80228b77 0x8a2e0c5c10045 0x168c2f744cf899e) (w 0x17c62d185f08bdf 0x8a266c5a30999 0x16e401145b58b6a 0x16ce2d980228b73)) (q (w 0xcfa1a2c0e70689 0x168c133433f81ce 0x130e07384c284cf 0x8a25fc0e7097d) (w 0x177c01145d98bb2 0x180607386008bbf 0x17f2301c0e70c05 0x39c2ff45fd81ce)))))) (q (q (q (q (q (w 0x104620880228bff 0x108220ac4150045 0x107c01144218b46 0x1636073858c883f) (w 0x162a313c0e70c4d 0x39c311458b81ce 0x130607384c08c47 0x8a312c0e70c49)) (q (w 0x39c1a045db8bb6 0x163e073858e8683 0x246a479c0e713f1 0x168c3c2491b81ce) (w 0x134e2d184d28f0b 0x288a49ac5a31485 0x39c4de495581ce 0x26c62d189b092e3))) (q (q (w 0x8a49cc0e71271 0x27ac01149bd9522 0x27660738ab4939b 0x1b8a3c3c0e70f0d) (w 0x2bb401146e381ce 0x27ae579802293c7 0x8a3c6c0e70f19 0x168c5a049f996b2)) (q (w 0x288e55c80229443 0x8a521cb5f0045 0x39c6da4925924a 0x24de0738936948b) (w 0x1a5a53fc0e71689 0x39c3ca469781ce 0x18de07386368f2b 0x8a422c8450045)))) (q (q (q (w 0x39c5654a89988a 0x2a8660580229523 0x2eba55ac0e71879 0x304c0114ab98b46) (w 0x2b362d18b9c9597 0x8a568cc1f0045 0x168c62a4aed97de 0x2c8e0738c7895e7)) (q (w 0x28b2594cc510045 0x32bc0114a2d81ce 0x2d066558022967b 0x24ea37dc6fb0045) (w 0x324c011493b81ce 0x2d666668022968b 0x346212ec0e704b9 0x39c5954b5f8b46))) (q (q (w 0x272e4e580229657 0x8a5b6c0e71781 0x2b9c01145f38be6 0x2e766b1802295cf) (w 0x198a56ecadd0045 0x168c6a9466381ce 0x2f062d18d54975f 0x8a3b3c7670045)) (q (w 0xab40114bef9a1a 0x17b62d185ec855b 0x8a5f8cd870045 0x298c0114bf5993e) (w 0x2b060738ac094c7 0x8a5fccd970045 0x96c0114c039b32 0x30162d18c6684b7))))) (q (q (q (q (w 0xa423b7c0e70edd 0x994011429181ce 0x3026709802284cb 0x8a5b2cb650045) (w 0x37440114ae595ca 0xf6e07383da9817 0x2c6a5d0c0e71741 0x39c71c4b1b81ce)) (q (w 0x1aa607386a8981b 0x12d2593c0e7164d 0x39c5d344b581ce 0x304e0738e24974f) (w 0x25fa60dc0e71be1 0x39c5d9497f81ce 0x12c607384b09767 0x2faa4cec0e71339))) (q (q (w 0x168c6a84beb81ce 0x2a6e54d8022983f 0x8a610c5a31c5d 0x39c50c4c239d46) (w 0x30ce2d18eb49433 0x178a12fc0e704bd 0x25dc01145e38b46 0x1a9607386a492ef)) (q (w 0x282589c5a31625 0x62401140a18b46 0xd361a680228313 0x219a0cec0e70339) (w 0x13ac011486781ce 0x30f6763802289d7 0x8a338c6710045 0x1694011480b9016)))) (q (q (q (w 0x29860738a608b4b 0x58a622cdcf0045 0x39c35641638b46 0x311e2d18c5e8d5b) (w 0x1b923b1c5a30ec5 0x168c5d646e581ce 0xa3e2d1828e975b 0x1d42303c0e70c0d)) (q (w 0x544011475181ce 0x27564ea802282a3 0x356a60ecc1d0045 0x1cac0114c518b46) (w 0x314e68180228e57 0x632034c0e700d1 0x1024011418d81ce 0x248e2d189228813))) (q (q (w 0x1cea45ac0e71169 0x39c676473b81ce 0x225644a802298ab 0x35e216fc2df0045) (w 0x168c36d4c5b8b46 0x25f64be80228db7 0x8a4a2c0e71289 0x39c1c048e791ce)) (q (w 0x271e4e380228703 0x8a187c0e7061d 0x310401142a7854e 0x83e10780229883) (w 0x8a53eca7d0045 0x2a1c0114b3f967e 0x282e5058022950f 0x257a20ec41d0045))))))) (q (q (q (q (q (w 0x39c41e495f81ce 0x2a8e0738aa2907b 0x2a6256acad50045 0x9840114a9981ce) (w 0x4be073812e84c3 0x8a51cc0e71471 0x6c401147978f2e 0x59e07381668363)) (q (w 0x2b8203dc0e700f5 0x152c0114ae181ce 0x9fe13f80228a97 0x56a4dbc0e7136d) (w 0x39c5d2415b81ce 0x1dce0738772974b 0x22024a4c0e71291 0xa1c011488181ce))) (q (q (w 0x2a2e5458022850f 0x12ea5c5cb8b0045 0x39c05944bb81ce 0x226e073889a8167) (w 0x16121d1c0e70745 0x168c4ee458581ce 0x145628a802293bb 0x8a504ca090045)) (q (w 0x190401149c5938a 0x168e2d18b9a8c83 0x25d25cdcbbf0045 0x39c13c497581ce) (w 0x1a06073868084f3 0x2e42117c0e7045d 0x39c1fb4b9181ce 0x1dfe3bf802287ef)))) (q (q (q (w 0x90a04dc09b0045 0x1fcc011424381ce 0x39e07388128fe7 0x8a409c8bd0045) (w 0x389c3d240239cbe 0x2efe2428ddc917b 0x25ea62fc16b026d 0xb641ca848109fa)) (q (w 0x31862e385fe89fb 0x3042633c2bb12bd 0x654318862f0ae2 0x18dc2638dd49823) (w 0x31e66dd869698d7 0x203440788291801 0x24f413e894498ff 0x320634b8665048e))) (q (q (w 0x21de2c688770b15 0x81a099c3f50265 0x3a0442642078aee 0x2762641c8871112) (w 0x9245514c8587d6 0x324e0a987fc9923 0x250c4314c979272 0x328631c8850993f)) (q (w 0x18c42b88ca390ba 0x329e42b8bc708be 0x18a442e863310a1 0x87c2d04ca98ae2) (w 0x1ba414883e310ba 0x32a431586051276 0x117c4268ca70606 0x1ef40b08857178e))))) (q (q (w 0x58464f87dd0902 0x117c3ee84810f7a 0x327e22f893882c3 0x11fc3de80431099) (w 0xf8c650885d15e6 0x129c4318a451276 0x1f7422f8857193e 0x1f74649816110c2)) (w 0x58649088508087 0x12ca247c357091d 0x21543fe8851157a 0x259c84f1032))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,2312447264809442618846977190068263),(2,14794586003383372562438),(5,1026919682631073927),(7,1026919682631073931),(8,1026919682631073939),(9,126456119214201),(11,14362787926),(14,515043509127709532471063355532),(15,15436406921),(17,1121515066619011186),(21,15052993573043837698114),(22,8486475169634681413782),(23,6825804264613263974432),(24,139104396075189),(26,14362820694),(27,6752269527285920596103),(30,72845750544066088493457553),(31,435805674616520401644369838214),(33,8006855301975858110518),(37,127001244287006),(40,129207784038539),(42,1876001),(45,12618117938602933084182),(50,9334975841487306236045),(51,68724845707293),(52,463919145969901590),(55,20268326954),(56,1121528814205984944),(57,353),(58,2332724718724998253256490438705158),(59,15705194635),(60,63173310847859545213141137),(61,30225580753336128652959761),(64,8560329700476840362167),(72,2028471242300489109506482273075206),(77,75264044954694361174982770),(80,130306490867827),(83,277330306792439746886575341625),(85,64383048328715367900954771),(89,1072086299601892654191294537745),(97,846820506821127387566534443087),(106,1121523314298642585),(107,118477903405421912725274630),(115,396360752908468250),(120,136904768463029),(121,5050884557557899726109563908374667),(122,34712057819312087065533747433496562255796153753634),(123,563016481593196636),(124,12322933995829931016215),(129,9335133469124001595504),(136,8855270421928506237040),(139,10404224894390000377866),(151,47688082817545139010342545629609435162),(153,2292159898610926715681485860773922),(158,8855405529915917942896),(161,1288047087694594070),(162,157232310509594),(163,157232310509590),(164,157232243359766),(166,10551785325185745502233),(167,10470162465),(168,1139547610090717298),(172,1950190589711351839),(173,50582836731921),(175,1139547611097038878),(176,12987327545152018759712),(177,1135043453391888462),(178,1080949679992610849),(179,35736879628313),(180,1139547611097399374),(183,129206375112861),(184,13758849163),(189,91819019944070),(190,806238351946498182),(191,98416089710726),(192,124804368777350),(193,14905419600110310195234),(194,416),(195,9298240006262598221958),(196,74962293205176722878677106),(198,58830449360938),(203,549957784193497929607120731413282958934050),(206,2398346975798534291481),(207,13208413748962376736809),(211,10847144912192706764806),(216,626470506182407361891413753970),(217,9150666051479267909830),(221,7302553858654636807934968194465862),(225,9187564045975429071030),(230,1116994974383554617),(232,614090803631881119930512515220),(233,136355549880457),(241,13355924648406880313355),(242,10994736881380184383498),(245,1044953873154768926),(247,139104395567261),(248,1053936331586150541),(254,100059920646177),(256,1414190210337841178),(257,128654740119690),(259,1139544859902058653),(260,1058470170803470504),(263,139104932438130),(264,8006846298075407032460),(265,8892375605650315198640),(267,1360149214235279398),(278,35737819283481),(279,20771641853313843406429512800655376401),(280,14429937811),(281,4464639044722836865056),(282,9150666050919712956449),(283,2271877482961575959455378239143952),(289,2535566149850446600698311792148511),(295,11289668611578937106450),(296,11289920813158069854226),(297,11289920815357093109778),(299,100617462112370),(301,1139534963089514610),(302,517972787932479526),(303,35737886261265),(304,1017931725836279922),(305,4169432579004432842784),(306,139104932561010),(307,819754100241612915),(308,837768498751094899),(309,9187523510829668024489),(315,562998336295469085),(316,67959316865511071794822338479277752352),(317,1085492868750647441),(319,129202213765184),(322,16980025523),(323,139104932790386),(324,7969808679346279465096),(327,9039881987747738697843),(328,35738154827808),(338,9335174030110903435433),(339,75264155639667351533183090),(340,1121523866068074712),(342,1017931727581429874),(352,139104395681965),(359,614054529363309102598229131288),(367,5111783787106199814651092227203186),(368,136351858475181),(377,9335169526511208628397),(381,136349643120670),(391,14020088509751536082989),(398,9150287690829002579996),(399,2515266397298923014271456770277404),(407,1139544858627047580),(408,76473745654670720771915854),(411,32156760415885819247750630546248960433189923471366),(415,1441187618913452080),(416,1441187618913452064),(417,1035946121862733938),(418,1441187618644951072),(421,96723363809133163582980128),(422,124255217016946),(426,14794739153262386675778),(429,118210990121095),(441,12027736550504451858438),(448,2398346963154150572049),(455,1139543210836074669),(458,9187559539076192723097),(459,15772303499),(460,132504909906074),(461,131957033410763),(462,83568722632727),(463,5903665253401217884300),(465,1393961290351289868872409633434296028668166178),(466,563013732679901244),(470,1486246156249423882),(473,1062978718434410635),(481,1630361895557537869),(482,562998336295403549),(490,596758433233301074223644999712),(493,517972787932512298),(494,183623811194954),(495,183623811194950),(496,183623744045126),(503,111230030490288337657126976),(505,111838994275035351972536347),(507,344102),(508,16107307089),(516,134702725226610),(517,1522263958689046546),(518,1522279351851835410),(520,118211795902578),(522,14295916658),(524,14430134386),(526,76473745596118974592254066),(527,14161174642),(528,963886882650996851),(535,1116992773347090489),(537,139104932954293),(543,4169450592853186543648),(546,129660504260980009196576794),(547,1540279456911474758),(548,1540279456911474710),(549,1540279456911376406),(550,1540278906820018198),(566,15052993573043099418649),(567,75263602214811197378969750),(569,15200680102428179562528),(575,1026940026482163865),(581,136354006220952),(582,16106790976),(583,136354006147224),(589,139103993348269),(590,108203325485551235583762487),(597,1504258906229694481),(598,4169378535256933785622),(599,1044962122311319761),(600,4243233078744013463607),(601,7140116337198448550160737637761053),(602,43432857034774),(604,136351656902713),(605,8670987639217533354032),(606,9298240006267967348906),(607,193520221224992),(608,193520221159456),(609,193519952724000),(612,194620672491619),(613,194621209395299),(614,15705333875),(615,129208120270962),(616,15705358563),(617,15436898419),(618,117659959230487),(629,15705219186),(638,1121528263040491673),(641,75264192600716640591208649),(646,1657386792527913033),(650,9187564043225575850098),(652,13282160193960348811304),(653,297137347494716231541116469282),(654,13282196226605859799080),(662,7564079388915934544008),(664,1080992019110232232),(665,74962256293718157952106630),(666,1117024664621220008),(668,65289410557456870878118033),(676,4612231016111619637327),(677,8671010171516301705330),(686,75264524642111064458494120),(687,1044962122311057585),(688,277331515939561726010775109666),(689,307042076882487431396084695084),(690,13429788193594314162220),(693,2028404388097574244853803695472671),(698,9187564043226314358957),(700,1139544862251368652),(701,1121524965713928361),(702,1135039063399170220),(704,1121528812863619241),(705,170161290386944800002401027848175211528224),(706,29231147873723330936595397665455919958160799113222),(708,75264524574524632911257745),(709,1657386792527921200),(710,1657386792527724592),(711,1657386792259289136),(712,62129386946608),(714,9187577553474769576146),(717,1085481871217631337),(721,76473708761182573352919155),(722,69823878770938177635582066),(724,97863179329587),(729,134705409843314),(730,134705409581170),(731,1139543212648169641),(732,124808731189362),(733,134155586912370),(734,134155586650226),(735,134154512908402),(736,1099002567986659442),(737,124258908258418),(745,19940793260981850140194676532354359330),(746,103911432658976),(747,921139219441970303187357696050),(748,139104933027954),(749,136905641074802),(750,136905640812658),(751,139104664330354),(752,139104664068210),(753,8634112117636982112294),(757,1010267275345448851108805279782),(758,9335169523759611019379),(759,1117027411990839411),(760,1135041810500321395),(761,9298276030114096889970),(764,837748700964577338),(765,16617155269953007911884985071055224838),(766,1693419988130267224),(767,1693419988130267192),(768,1693419988130136120),(769,1693419987324829752),(771,35737886392352),(772,183632065585222),(780,16106790942),(784,284383374490720373382679385148133515967118628992000034),(785,1711436585663037500),(786,1711436585662906428),(787,1711436585126035516),(790,9187577559522083528914),(793,76473560610688407267975200),(795,424),(796,62128313196576),(797,563013732679901276),(798,1441187618913386528),(799,11806479192865622130720),(800,1121522765482598514),(801,1585333595194130464),(802,9334597485234819104800),(803,4295229462),(804,37783396389389903293841439),(805,2398346971950310744086),(806,14351864145614343323654),(807,13651153631026661179442),(808,14499438098204019736582),(809,14647012050793696149510),(810,14315123789751604543522),(811,2312442300355490579888528234397714),(812,14942159955973048975366),(813,15089733908562725388294),(814,15089887040847405711394),(815,3449143),(816,9335137998015349202993),(817,6174670880),(818,3547451),(819,3121439),(820,56826413324833400894414988),(821,76171514199766513923522731),(822,76473745614134474224230584),(823,3210102802481504583711),(824,9335174026808475754610),(826,2373289537630070031098943830769682),(827,16980058293),(828,3449113),(829,163425615864559321056148537350),(830,3350811),(831,3416349),(832,8295815049477050233384640035700768),(833,37783101309053562094321696),(837,487304290122605574901487157182466651111458),(838,203417369329699),(839,14499591230488700059682),(840,139100234809512),(841,14794739135668052885538),(842,14499591248083033849922),(843,432),(844,7859263322892843270280),(845,3186983),(848,3186987),(849,14905446625006609326090),(850,2398346971950981890080),(851,3691274262),(852,6912663600),(853,129208119345182),(854,508963937866612774),(855,9150422813657874776121),(856,3186995),(859,3350835),(860,3383607),(861,3247018808625517027353),(864,3547447),(865,80273610948686),(867,2312442299146564760276648040136722),(868,3383611),(869,3416379),(870,1085494517279621265),(871,74962071605560355104227359),(872,1134992873239355453),(873,183628777529423),(874,136351656296505),(876,86322065752122),(877,8634112118189757825074),(880,3547457),(881,30790016974870),(882,1072086299601892661888010158111),(883,3187043),(884,62126769537056),(885,563012083009577008),(886,14942313105852063088706),(887,15052993570294320398402),(889,3187019),(891,3318091),(892,32437740757021),(893,9187577556224219463794),(895,3481935),(896,3514703),(898,3285329),(899,3187027),(901,3318099),(903,3383639),(904,3449175),(906,3514711),(909,307039356319737415769300418588),(911,3318109),(913,136904567079064),(915,616566985867709920896671514656),(917,76473745596106880232661106),(918,4169432583403486060576),(919,80273610948638),(921,9187564043226314383574),(922,4612231017211802509372),(925,84668301631510),(926,183631797764175),(927,3481959),(934,3383659),(935,3416427),(936,11142887389289694806064),(937,3481963),(940,13429788193594314154028),(943,1080944184179867760),(945,75264524642086874934255731),(946,138548934844480),(947,1099002566443196530),(949,13577366650333239574593),(950,3416435),(951,58827899101234),(952,1292566082363932698),(953,544997682688040992),(955,819754099772031030),(957,508955141706661920),(959,72846451641952924077834354),(960,10551929453568162258970),(962,1062974317032202355),(963,396360199998488593),(965,563016481593065532),(966,396364600662482975),(967,11806713413031996907552),(968,28521660458),(969,129206643695786),(970,420),(971,9187537018878160076914),(972,76171514199766513923932342),(973,562985691509030944),(974,15704342561),(980,428),(984,1058472919313989746),(988,1085493967993495686),(989,1080980472493310064),(993,954879131560116373),(995,4464621020978478514208),(996,126458199072832),(998,12323397936965328486479),(1000,9335174026812032729202),(1004,14429667475),(1005,118761685377159),(1009,124259243802738),(1011,138554572242993),(1015,1360214646317441072),(1017,8671010171516167487602),(1019,10552672619533012271136),(1021,1026919683100868776),(1025,1932092074401251350),(1029,9187564043225642999922),(1033,616566985868173859837609050226),(1037,819735405792378934),(1039,837749804301860922),(1041,80273610948672),(1042,4169360520860639100960),(1044,1053905541636317214),(1045,16106766385),(1046,102814270447649),(1048,2454431560583041301546289728946210),(1050,126456051531818),(1052,563012083009585200),(1054,34156139261156903793066016),(1055,1116941091468476446),(1056,13758578827),(1058,124259109585010),(1060,1135006073687965820),(1065,792711609139134497),(1071,1292580925502464031),(1075,6912663594),(1077,1117010367815032890),(1083,61146921975065661993044060364001869858),(1086,9298194926832661831741),(1088,931007081019862640065883078686),(1090,75264524660114467851730974),(1094,9335174026812502778061),(1098,9187564043223428407410),(1100,56825306493165181198278796),(1101,1657386792527724609),(1102,626472924366146531271154008233),(1103,1121528812863414441),(1104,75264524642103368145567896),(1110,76171182126785859567484988),(1113,13872496542763753201751),(1114,1585333595462623264),(1115,14430150810),(1118,1116992772810154000),(1119,75264044954698759489904775),(1120,139101979893948),(1122,1035926881885814886),(1127,277331515939561726011110653986),(1128,9150666053128802877545),(1135,945858186396508249),(1139,139102516559986),(1142,1062978720179241074),(1145,2147737622),(1146,968358042658750528),(1148,1585335794216992797),(1149,16107307057),(1150,1504246261309063238),(1151,1080992561818869790),(1152,1277985),(1153,1441214007528095776),(1154,1026940026280878283),(1155,2941249),(1156,3383583),(1157,2629919),(1158,564565645203929936007949082760),(1159,80273610948641),(1160,6936682921528952758411),(1161,1139543212648112304),(1162,960678044181140015910979174434),(1163,8892371075658583056529),(1164,2941215),(1165,2398328957551801262102),(1166,3449209),(1167,3088705),(1168,1585329197147611168),(1169,1139543212111134835),(1170,1058473471284658290),(1171,3383599),(1172,11806479219254303653917),(1173,1585315452715278367),(1174,1117019163707097152),(1175,2914918868503589281818),(1176,55616380669045303061651592),(1177,277330306866150144393750085666),(1178,1117027412326383731),(1179,66528238829624),(1180,6174736416),(1181,5906235424),(1182,1414189110893436978),(1183,639009),(1184,76171514199765411257778348),(1185,68725382578205),(1186,63779392602162),(1187,13651730088480027197522),(1188,11879669798),(1189,3547423),(1190,1360143716006101034),(1191,307042983687456028022492430370),(1192,55315034689386229911437448),(1193,1441214007528063008),(1194,13872496542212319518776),(1195,189172077218226198),(1196,1040450275608043655),(1197,166033436926000),(1198,1360189349228314654),(1199,35738154893344),(1200,124523824041323385426673696),(1201,9298280541963685331113),(1202,282280554095039643588122443794),(1203,11437526296992653131814),(1204,2434154103344120398951144307089448),(1205,4169360520858424303638),(1206,8855085696818818048026),(1207,15053083657681976754216),(1208,3247018814125625311254),(1209,1179681),(1210,19647258443765338347929626),(1211,124257096065138),(1212,1139543212648366288),(1213,1121523864993988761),(1214,1121514514984001650),(1215,292766963208470545),(1216,1139535512979595432),(1217,15435874337),(1218,4169319985712998899734),(1219,3514721),(1220,2892097),(1221,14362001441),(1222,360331405865386026),(1223,100063678767134),(1224,277330306866150151540777033762),(1225,1134987379708313724),(1226,1080966725309087856),(1227,1035927979517337616),(1228,14094393501),(1229,3481903),(1230,292766964349452320),(1231,544999334170386520),(1232,11843201539279130247199),(1233,1139544861378568360),(1234,1292563332980850710),(1235,2066283055127843823638),(1236,2072805),(1237,2810143),(1238,4868347791147642144683789977378842),(1239,2066283061724913590294),(1240,9298280537014675341427),(1241,3547439),(1242,29058531366),(1243,62126769504288),(1244,183628777259087),(1245,1117010367546597430),(1246,14295449714),(1247,3416445),(1248,3514655),(1249,14315123807345938333762),(1250,9335174021861344510066),(1251,15369388146),(1252,118761685434515),(1253,1139547610090455154),(1254,9298276030116244635762),(1255,3383631),(1256,194069171658822),(1257,9298280537558256320614),(1258,1139547610493419634),(1259,14094409915),(1260,3246987288378746650656),(1261,1139543210634641553),(1262,950359589014364275),(1263,12322934004626561294410),(1264,1135009371148263485),(1265,139104932954226),(1266,103364428922913),(1267,13208413754460270542886),(1268,139104596959389),(1269,1121511768218574962),(1270,216193674982449174),(1271,8892168412026620747834),(1272,9334975834338937225364),(1273,1139543210903052318),(1274,8634112156672665083962),(1275,16643981345),(1276,623996741871657937073956601970),(1277,16711983288),(1278,136351656124446),(1279,3481969),(1280,1012721393541574235948188950538),(1281,1117024661197946937),(1282,1139543208688459806),(1283,94909975115782902760308856),(1284,76171477238713925323776114),(1285,139100368904306),(1286,3449203),(1287,76473450466229295408275632),(1288,101716705247376),(1289,1117024657037000736),(1290,1026938926702100680),(1291,65289669010057027776749704),(1292,66527433523256),(1293,96718677800160054364004384),(1294,29922832695026112912244742),(1295,264949393987766173110248816646),(1296,1139547061006008435),(1297,9187564043225643262066),(1298,1612345298024710199),(1299,1135043453391888414),(1300,166033436925990),(1301,1117021357562339383),(1302,292766964349485088),(1303,100065222467638),(1304,2312442300355490579888528234397719),(1305,1116976274834137143),(1306,1117021362931564587),(1307,129207784136843),(1308,96723216208173269390852128),(1309,1139543212648317098),(1310,131948912058401),(1311,139104597450987),(1312,12618036865563303231567),(1313,1139534964968824946),(1314,413),(1315,2312442301262406305528384630046738),(1316,16980476085),(1317,11585073225236054728730),(1318,111833608276130740463616023),(1319,1035911480870232087),(1320,1080990366620844071),(1321,1085497268072161425),(1322,132506722107441),(1323,1612416766616289350),(1324,563016481593032760),(1325,139104932765884),(1326,72845344589573134576918664),(1327,14020088508102268911676),(1328,1080990366620844074),(1329,118208976740466),(1330,7564011834922329391249),(1331,3449191),(1332,702630265642000443),(1333,8634112154473641828406),(1334,74962293209726508034818248),(1335,1139536064614637756),(1336,15705194700),(1337,1080990361923018823),(1338,1035927976699158551),(1339,9298280541962477576307),(1340,1053968764360220736),(1341,139104396075196),(1342,76473745596093685287944306),(1343,931039717331005828323848421448),(1344,129206710386827),(1345,9187564045424129581225),(1346,139104060383445),(1347,129207113539698),(1348,139104060350578),(1349,118761685434482),(1350,15772262554),(1351,8412683683694915035271),(1352,17594266632214),(1353,136905573990569),(1354,118211594494102),(1355,12618608874393092939858),(1356,1010265462141132818458998226976),(1357,1099007517198532722),(1358,11806479192865420607517),(1359,123617277192009961460531234),(1360,9187564045425673175154),(1361,58827831918618),(1362,13356005721448725102666),(1363,1121528813870252208),(1364,132502963167313),(1365,1116976274834137118),(1366,8892375597952793968813),(1367,60150102410084754279964678472482504744),(1368,139103993348301),(1369,139103993176252),(1370,517249969341432039186687935647780430217282),(1371,1657386792527921231),(1372,1053959974777618547),(1373,1085494518957400233),(1374,1585333594590093344),(1375,126455716831366),(1376,32989308665882),(1377,103375628089503363965288518),(1378,13651540942794041221170),(1379,139104932561077),(1380,132506923409578),(1381,9335174022963138322546),(1382,117661972906099),(1383,123615100291544634567647238),(1384,76473745654666871340335218),(1385,1504253408134668358),(1386,1139547609419292786),(1387,85767141957691),(1388,15906521293),(1389,16617114724944771795730637837180223498),(1390,134155586953330),(1391,13208413754460270772294),(1392,58827899101210),(1393,1121523315976364201),(1394,1121520564311597170),(1395,8671014676764995158130),(1396,1044962122311319752),(1397,1121530463808970968),(1398,1121515066753458290),(1399,66526628208720),(1400,65288746582760457151651976),(1401,1139547061341495411),(1402,74961333870937287085711431),(1403,297140974714950986839901093940),(1404,4103505916690493054526937070523963172245274690),(1405,1121530461929537689),(1406,9187514494833447813320),(1407,11437373169657520209951),(1408,131953609809974),(1409,1121528814205984976),(1410,166033168457776),(1411,309519165813032273038830600224),(1412,123616539322239865447612450),(1413,616566985867709920896671506464),(1414,1012665177679282912195445588002),(1415,12322888959833724805151),(1416,1261651),(1417,76473708761182573218447475),(1418,1040449725516931207),(1419,12323506031599903498314),(1420,59822521210098784730594229708680224808),(1421,9150404751430273728542),(1422,139104597008541),(1423,9150404801458388541468),(1424,827030392408698227366784401439),(1425,11806208973589042167833),(1426,277331515939597768003812868140),(1427,517249969260297448407461202620828797698114),(1428,10537295986),(1429,63779392733266),(1430,13577366650333239771215),(1431,76473745650166571388731592),(1432,1654811),(1433,614427),(1434,9335174027361922941128),(1435,945799357154983967),(1436,9187564043226314358984),(1437,12323470003356264169551),(1438,8338896697503398379634),(1439,76473745596113477034147954),(1440,124259243827314),(1441,118211594018951),(1442,1121520564580032626),(1443,11806461178466844016657),(1444,1612345298024603689),(1445,114852565094406983399596124),(1446,1085494518957547718),(1447,1085494518957662409),(1448,1121523315976626377),(1449,132506990485703),(1450,132506990485680),(1451,2908499),(1452,1026932878649540722),(1453,6936754980772325302417),(1454,9334894762398818926739),(1455,623997044287575753677314777203),(1456,1044962120432017577),(1457,972895730301067417),(1458,1139534962821079154),(1459,139104396091602),(1460,544971292731113504),(1461,127558852821063),(1462,3947895998738931843120),(1463,15771844747),(1464,15771869323),(1465,945799907514777631),(1466,1378133375638200343),(1467,111838108835827811588161620),(1468,183626025787466),(1469,132506923581645),(1470,968389381894381703),(1471,1121528813870227632),(1472,1630361895557636173),(1473,13318999609771288756258),(1474,8892371093253520957623),(1475,66526628151328),(1476,15772115083),(1477,968391028141899890),(1478,127008761258150),(1479,563012080190840864),(1480,66526292607008),(1481,27716354090),(1482,1040450275608019079),(1483,68725651472416),(1484,9335137998015148269772),(1485,118207097659506),(1486,118761685311602),(1487,9335137998015013822650),(1488,3221569574),(1489,3800421136337516027952),(1490,481941790816591927),(1491,32989308600346),(1492,9298244509318174679241),(1493,1261643),(1494,8634040081488521805939),(1495,9335169526508390031475),(1496,9335137998015349522633),(1497,292764764185214993),(1498,1247046469598402444111371694857565554346160134192789567779444947017800),(1499,1044962122311057576),(1500,139104597450957),(1501,1121523315238314134),(1502,136901546647641),(1503,75263048690874751508447377),(1504,76171477031524700146016371),(1505,1085496718383489169),(1506,1121528812594897041),(1507,1121521666105204940),(1508,1040450275608289415),(1509,1585335794150318160),(1510,1044962122311344342),(1511,1121521666105114777),(1512,139103993151661),(1513,837768498281513018),(1514,2147737626),(1515,14094147731),(1516,11806479192865622065184),(1517,1121528813870399704),(1518,828762947891413043),(1519,544997681681326112),(1520,1139547610493149365),(1521,139103993028781),(1522,139104932552885),(1523,139103993176251),(1524,1504258906229702735),(1525,517946946456313882),(1526,111229698818183583326920775),(1527,1139547610761625714),(1528,1139547610493157490),(1529,139103992914077),(1530,8338874179505261527154),(1531,1121523315305275561),(1532,14429667442),(1533,9335174030111171870889),(1534,65288746528717261354746001),(1535,129758144053347),(1536,1630362445917470779),(1537,118211527385202),(1538,1135041810835865715),(1539,183623744045073),(1540,9335110974215340597362),(1541,12550561906),(1542,206716307021912),(1543,16980541613),(1544,1139543210299195573),(1545,292766963946749969),(1546,1121530462130856089),(1547,1085497268139303115),(1548,53199119357155448965939336),(1549,391856603189739542),(1550,9335174030109628235890),(1551,9150688560678224183411),(1552,76473708761163329214783603),(1553,626472923849565622568469332082),(1554,13097638680886774136866),(1555,12618523254323059023903),(1556,1058470170803519626),(1557,8892389092256384262289),(1558,13651153627726985224245),(1559,75264229273503114548084790),(1560,14020088512500852293692),(1561,129206979240051),(1562,1288077325875019807),(1563,52174511276858908223245567086349860904),(1564,114859759342597481028821024),(1565,119311374590104),(1566,14430060658),(1567,118761685704851),(1568,1121520566325100658),(1569,9298244509318241714379),(1570,9187537010630480781426),(1571,76171514199764863649734771),(1572,136354006221005),(1573,1117020815256895700),(1574,1338782651207984607975840436797446),(1575,1044962120432017543),(1576,1135041810433212531),(1577,1058473471284396146),(1578,2080587798),(1579,1121523315305160857),(1580,1121530463137489065),(1581,9298280537012527595635),(1582,1139547609419407541),(1583,5792971277609987088524),(1584,13872514559911175979064),(1585,9187582063123053093072),(1586,9335174030109963845837),(1587,292766964819165209),(1588,1117024664621359281),(1589,517973337956999210),(1590,116009685147786),(1591,1135007172125237302),(1592,11806479223652350337056),(1593,202317723697256),(1594,14315123796898967068706),(1595,13429788193594314203180),(1596,544971292731129894),(1597,14905419607257672720418),(1598,28723126303),(1599,109416420787241579843117086),(1600,517972786523103285),(1601,108207494967663784778072128),(1602,4169360520861243195424),(1603,1654931),(1604,70427603630808318149271692),(1605,16979992749),(1606,12617969311018801094687),(1607,1585329197416046624),(1608,517972784979566618),(1609,100059182276637),(1610,157240564908063),(1611,819705715622330397),(1612,114912589840528),(1613,98416425255046),(1614,255045873673483131460744527882),(1616,819717260494422048),(1617,1080963972033069088),(1618,1288061931168718877),(1624,1040455772025569414),(1627,26599578134329822517215302),(1629,15369437304),(1632,11437499272096421175334),(1633,216195874005704726),(1634,127008760782983),(1636,1040450275608436886),(1639,1121528813870399654),(1640,562985691509047338),(1641,108208048433055081740124230),(1644,129207784546474),(1645,9335174030110903435477),(1646,1121528813870252205),(1647,102265051004955),(1648,1080966175620202523),(1649,9187564045425672847533),(1650,1085496717980573866),(1651,1504258906229694538),(1656,8855256877040266960950),(1658,13208386729564038815782),(1659,98967590600734),(1660,98967590600768),(1661,9298244509318241452204),(1662,1040455773099180166),(1667,1139543212648366256),(1673,127008962789590),(1675,138548129792081),(1677,13557276811),(1679,59822521210098784730603259450071048264),(1680,13208337187767973437495),(1682,16175112368),(1683,1085494518957547689),(1684,1085466478122246174),(1686,238046415151126),(1688,50583440990233),(1689,115461204443282),(1690,9150666051479267508390),(1691,1062978719843827884),(1693,846853145309211557603643629641),(1695,10588822942266880737311),(1696,9298276032309361516649),(1699,9298240006267967209642),(1702,1116991675178483832),(1707,124806650757288),(1708,1026919682631073959),(1711,9150404784419448447030),(1714,123615100178952994481725446),(1715,1012654900665982928595003260938),(1716,13557522589),(1717,1139543208419590174),(1718,9150638968851158327395),(1719,1504264404861640783),(1720,136903225057464),(1721,968374535332282392),(1722,1666416532307992626),(1725,1121521114201645228),(1726,1026919682631098536),(1727,98967590600782),(1728,126456051646503),(1729,139104395829436),(1730,9187564043226314096808),(1732,1139543212648169648),(1733,963870386016215063),(1736,963872585039691799),(1738,1117019163639873575),(1742,9187505471138766872729),(1743,11437373169657520111647),(1750,13356005721448725102651),(1751,72543223797119520225738892),(1756,13208332681419566997559),(1759,14942425704639981224002),(1763,15053106169082238533698),(1765,29058531370),(1766,75264524660127115389788336),(1769,1040455773099180175),(1773,13557252179),(1775,15237492543924315054122),(1776,117570471193471488694116358),(1777,1121530463808970936),(1778,139104396075125),(1780,1121528813870096557),(1781,1121528814205984849),(1782,14315231909132372639788),(1783,117570471175457090184601610),(1785,9335137998015349260457),(1786,35738154893343),(1788,76473745654670720772022480),(1789,10884029392041627942946),(1790,11584825526706189361181),(1794,891425031574052344718489354278),(1795,1396182408629731369),(1797,8276109519629990815796426610901030),(1799,2914801757321091604502),(1800,1085496717980688557),(1802,1360149217054040123),(1804,10551929466762301792281),(1805,1121530462130839705),(1806,1139547609419391129),(1807,8855256872091256086551),(1808,8892357563211104788625),(1812,1657386792527716417),(1813,9335137998015349203089),(1814,9298239962829606625341),(1816,15052993575241854238749),(1821,1121528813870317752),(1824,614091105273031192835504939157),(1825,2535548816574497813508442351271970),(1829,86322065752142),(1830,1085494517749383337),(1831,65288783476248604570755222),(1838,824242854582894622),(1840,13872496536164938293303),(1841,13208332681419566997542),(1842,13097638688034136662050),(1845,74960116241692341310070841),(1846,1121530463137374361),(1847,75263491412736369298186390),(1849,1080962878159519856),(1851,594245071879327059109264850984),(1854,9335174030110903369933),(1855,1026919682966642856),(1856,13208386729564038815799),(1858,1080992565912535083),(1862,10200817695),(1863,1245217),(1869,1135043455740772441),(1870,138548934844494),(1871,1135039057962598493),(1878,1135035761441079339),(1883,963872585039945786),(1885,126449676247070),(1888,69823878815973622005727400),(1889,1135024762164027481),(1892,9150548929847785488473),(1893,1117024663345430617)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2561561 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x327e53884351571 0x218434b894b0965 0x12ce3ee8043002e 0x2c0c42c8a6b1a3d) (w 0x327c3ca80a114ce 0x2174021801710aa 0x1bb43a488510bea 0x213c42a885107d2)) (q (w 0x12cc6fc84a1094a 0x117c26183e310ba 0x1a2021c8570fba 0x10a252c85909aa) (w 0x324c039845f02c2 0x117c64b40438fba 0x2b32021c0430fba 0x250a039c493086a))) (q (q (w 0x218c3ee845f1926 0x1c443ca40438086 0x12e452c886282c3 0x2c45e3886113d2) (w 0x25c1b0828f0842 0x215c09d8139079e 0x10d4021812108be 0x218425c8a58812f)) (q (w 0x362c39d40b188be 0xf3c5e3428f802e 0x218c3e181370162 0x10d404b83290642) (w 0x48442b8d691332 0x48422f828f0086 0x14242d040978086 0xa442fe885d043e)))) (q (q (q (w 0x21346af873502ba 0x1df4181832910c6 0xf3c522885b0276 0x21841e583af079a) (w 0x215c23f84810932 0x25c021812108be 0x218c1598a58851f 0x2a41d08b5d01fa)) (q (w 0x266421a8421090e 0x48422f873b016a 0x25c43080170086 0xf3c1cf40fd851e) (w 0x120c24b84990842 0x25c14780fd179e 0x1ff402188570242 0x3f622f8ca2812f))) (q (q (w 0x4cc3778b0d0c79 0x169c1f9413387ea 0x76c1838ba705d6 0x1a4c38e84a8851f) (w 0x217451f885b051e 0x17242e388630266 0x17f416282c90b8a 0x213c40c88550c06)) (q (w 0x218442580430252 0x1e54506877d0dae 0x18dc3a986970cca 0x117c49589390782) (w 0x1ff40ae8a450e4a 0xc1c58486068267 0x172c11985f70dde 0x25e453542338b92))))) (q (q (q (q (w 0x109c43184e91656 0x1d1c3778dc714fe 0x206442a868f0cba 0x29143be845f109e) (w 0x295431e428f8afe 0xb2407e828f060e 0xe2c1198937058a 0xf8c1e081330a12)) (q (w 0x21340ae892b1272 0x218452286d70e4a 0x117c427881910aa 0x25e04b884b0ffa) (w 0x11a448487250985 0x2e6420040fd9c32 0x10641e58a71150e 0x2132099cc3d1806))) (q (q (w 0xacc30341fd83fa 0xa3e0e08e428467 0x16821d0ca450dad 0x28121e7c8fd07c6) (w 0x53c24c81090f02 0x326461e801703de 0x64c149838f04f6 0x2a24318820b16aa)) (q (w 0x100634b894b0ae6 0x33d44af82950b59 0x21c4432887313ea 0x121e3ca8a0d14ce) (w 0x2fac2d781091bb5 0x53c24344b38492 0xe3c5e283cb0966 0x1e5450685c503de)))) (q (q (q (w 0x28ec2948b350a12 0xc0c6f4820509a6 0x100416085730c62 0x166460781930bca) (w 0x53e2b986310416 0x53c5d783270669 0x2d320a7c4010526 0x2c642eb420596a6)) (q (w 0x1a4c32e87750e96 0x1a2a1c7c2b50572 0x247c1a04401844a 0x1302243c2bd0bfe) (w 0x21a259c6df130e 0x162a11cc23900c2 0x240c11586dd13fe 0x2cf41a68bf88b33))) (q (q (w 0x1f8c2048adc869b 0x29b442e4409869a 0x2f1c4ec83e307d6 0x214426883af0a8a) (w 0x11741b1837706f6 0x102420c885703fa 0x2e7422f8c3d074e 0x7f454887fc8b43)) (q (w 0x125c08485a1016a 0x321442e45a18832 0x21441bf84f90b2e 0x10ec482836115b2) (w 0x16fc1b1839308be 0x26404f845d1516 0xe9c02b85a11036 0x215c0fe8c3d092e)))))) (q (q (q (q (q (w 0xf7a04cc4090832 0xfac1bfc7a90e02 0x102637f86368727 0x15d471d81c50eed) (w 0x51221dc80b199e 0x2b3c3838ac31356 0x168606686ef1386 0x127c1b08bb110c5)) (q (w 0xf041f185a10846 0x215445a8abd0986 0x215c0fe884f1032 0x133c5bd8099002e) (w 0x2a2410283608987 0x8162678b7b0ace 0x2734284835915cd 0x2a6c2e282050bfa))) (q (q (w 0x1c3c48e8447080a 0x26ec26187250e52 0x133c3bf843b10c2 0x10ee04c801710ae) (w 0x2e4455e83e50b41 0x206442a88611376 0x26400b81fd109e 0x334a261c7a9130e)) (q (w 0x31042ed85a1898a 0x108c20a84c30906 0x1e54533809909aa 0x165c1f183de8907) (w 0x15a426284f10a12 0x109c52045bf96f6 0x21844dd84c3116a 0x1c5404c801703fa)))) (q (q (q (w 0x18fa261c7a9130e 0x7f430a884d0566 0x130c2948857179e 0x299c24185bf06c2) (w 0x1a5c3ca87010dc2 0x135442b88630f52 0xe4c42e843b10b2 0x278a241c84b0132)) (q (w 0x120c26185bf8ace 0xe4c42e843b10b2 0x7f431c443b9096 0x26400b844310ba) (w 0x2465844838876 0x14841b0841517ea 0x133c492848316f6 0x10ec1b1836b10b2))) (q (q (w 0x10ee04c801710ae 0x1bb4241c74914fd 0x127c48e85fd0716 0x24e43ca893b0782) (w 0x13a43cc88611abe 0x117c0fe884f10aa 0x130e266885d0c2e 0x117c0fe83e31275)) (q (w 0x18f40b38e428bef 0x2154553821f109a 0x1b5c0fe884f1032 0xfa442e84a5148a) (w 0x24e42fb885107d6 0x5c22f81fd1276 0x215c5e787bd178e 0x30c203871a894b))))) (q (q (q (q (w 0x1334399884f10aa 0xfac1f4885d1732 0xf04021812908be 0x215c5e38017179e) (w 0x24e4252885110c6 0x1c4422f81fd1276 0x9d416640c38f2a 0x1d2453f87351c86)) (q (w 0xe2c0e086ed0d8a 0x127c6af8a590bfa 0x117c427881910aa 0x2bca0e0c8610782) (w 0x130c43142cd98ca 0x217449d83e3059a 0xb3622f81fd0c72 0x21546df8d5f0905))) (q (q (w 0x327a241c861109e 0x1c6c2118361169e 0x133416680c30906 0x215c427885509d2) (w 0x1e5448e80430252 0x18e442e89390782 0xb3622f81fd1276 0x255450c838b0e35)) (q (w 0x213c42a80b10972 0x1e5448e80430252 0x117c49c893b0782 0x215c23f886103fa) (w 0x30c04b40b18186 0x25c0b58a2e812f 0x24ec02180b10916 0x25e061845f03fa)))) (q (q (q (w 0x2ac453582cd10a1 0x10c421385ab098a 0x4a442788550e36 0x218c04b80430772) (w 0x28340fe845f1272 0xfa442840b18f2a 0x7f422f893b0162 0x3ac26381c08163)) (q (w 0xd543848b77091e 0x218448e85fd0716 0x213c1dc88551276 0x24e424f8795141a) (w 0x11040fe845f1abe 0x33c2061c0971892 0x30c42d84c916f6 0x1cdc3848b77098a))) (q (q (w 0x17f41c58dbf06aa 0x24ec24f891d141a 0x357c22089390f2a 0x215422f88611892) (w 0x25c1dc81fd109e 0x7f465040c38162 0x130c53541c188be 0x2c404b84c516f6)) (q (w 0x2162166c1c110ba 0x17d442d84c3176a 0x1e545068a670186 0x1d2416681850e9e) (w 0xfa41aa87091b7e 0x215449d81c110a2 0x7f422f8939093e 0x213c04b83b90162))))))) (q (q (q (q (q (q (w 0xebc2b483d68163 0xfb43d080630162 0xf8c0e0885d10a2 0x10c0fe845f1276) (w 0x1fbc1ef4043812e 0x344a058c9cf012f 0x35ec76040c389c2 0x30e06182d705a6)) (q (w 0xcfa0e0c2bd0681 0x223a166c6970dc2 0x1ccc53b42d3915a 0x29a444843559672) (w 0x26fc0c2448393c2 0x31aa247ca5f0917 0x144c2ff44a58aae 0x23140d18c788973))) (q (q (w 0x33e427184e1176e 0x215c0c98195031e 0x87c1198cba8987 0x33e469280550986) (w 0x9040c98195031e 0x13842738767138e 0xe9c1e788a48467 0x23242a682091292)) (q (w 0x2d422d836304ba 0x1bfc22f8ec90542 0x18dc52c81a30cbe 0x39ac5db88c50f2a) (w 0x139427184e111aa 0x8cc199885719f2 0x6540c9818f1092 0x1e418182cc879f)))) (q (q (q (w 0x6540c78cf9047a 0x1fac090821f0326 0x117c07d82b304ee 0x1c8c4fd85971a4a) (w 0x8cc19983cf1362 0x33e427284e306be 0x6540c9818f1092 0x33e402a879a80f3)) (q (w 0x6540c9818f1092 0x1e44378d25043e 0x119c3e340799352 0xb644bd40fb857a) (w 0x261c64788a48467 0x63c67c8cf718fa 0x1e44668193032a 0xfd4147423d80aa))) (q (q (w 0x135c30f889b0b16 0x1ba41158897105e 0x6540c78cf9136e 0x29143b080550326) (w 0x8f611e8079119a 0xc0c11e863511b1 0x139427380550dd2 0x64c0ca818f19f2)) (q (w 0x4da02ac079119a 0x1ea2026c04d00ae 0x3b0c47b40579006 0x4de5c8888e80f3) (w 0x63e24189e110c9 0x1360a5804d1201 0x204440089fd136d 0x65658d88008327))))) (q (q (q (q (w 0x1e211ec52b12f5 0x9de2ff86030b8e 0x2412147c05506c1 0x15423f435f80aa) (w 0xf3e02a8a8e86c3 0x27e223fc0551429 0x154008448380aa 0x3e02a800e8023)) (q (w 0x2cd2005c0550015 0x1545e344c380aa 0x138602a8b2e89af 0x2b42271c0551595) (w 0x1545e744e580aa 0x165e02a87fa89cf 0x29ba2fbc05516b1 0x1546be461f80aa))) (q (q (w 0x3ce02a80f28d1f 0x1692349c0551c41 0x1546ce45a580aa 0x9ee02a827a8d8b) (w 0x39fa387c0550e55 0x154198471d80aa 0x1c8e02a8d588663 0x22fa336c0550cd9)) (q (w 0x15453e472980aa 0x1d9e02a8b3e8e57 0x283a20ec0550839 0x1542a5477580aa) (w 0x157602a855c8a97 0x1fca2d1c0550b45 0x15404d478180aa 0x1ef602a88128137)))) (q (q (q (w 0x4ca3bfc0550efd 0x154486413380aa 0x15602a82048f87 0x257c14884310ba5) (w 0x5a102c3a5091e 0xa6430343a58832 0x1fae1818a7a8ba7 0x10241f047ef8382)) (q (w 0xd241a388930813 0x133c5bd8780868f 0x1e0639f86368693 0x2a823f9c4151881) (w 0xc246fe47fb8efe 0xebc23f84969007 0x62c29a8ae69017 0x2dc6b345358afa))) (q (q (w 0x29e40c6457d868e 0x9ec2ce48138a6e 0x74105823e905f 0x50c4858340803b) (w 0x18f41818630909f 0x18042e5893290af 0x17a414746038c06 0x21be1f284c08bd3)) (q (w 0x5560aa82bb134d 0x224e11082250cb9 0x49a44bc3af051d 0x2aa093c499190e) (w 0x1dc40a140ab8826 0x308c2bd8bf08827 0x8ac112894e8af7 0x133c2f9477183fe)))))) (q (q (q (q (q (w 0xa3c2a58cc89137 0xdec20c845c914b 0x22942088456915b 0x5f43f144118a96) (w 0x104466c8a6317f2 0x257a0bec4cf115a 0x291436b89031406 0x22ac36a89b68823)) (q (w 0x174c42a86e4914b 0x1a5c25a821b02e6 0x22fe1a386371336 0x22944db822b13fa) (w 0x2f540228dee9193 0x87440888cd868e 0xa745b4827118ea 0x29444778a030542))) (q (q (w 0x2324465883b10ba 0x18dc4cd87950cbe 0x33c47944118822 0x13c41c285fc91ab) (w 0x398c41945118a22 0x13ca0bcc17302f2 0x119c32148d98f02 0x33843c387ae8c87)) (q (w 0x1ebe5c888ae8f0f 0x272247ec34715b5 0x1ec2482c0db0902 0x2f40aa490b86f6) (w 0x22b4014890a82ab 0x51433386268053 0x23c440881651c5a 0x30e41e485608c4f)))) (q (q (q (w 0x38b441d86270262 0x6f434289bf0cfe 0xd2c3f888f1153a 0x20440a289090dae) (w 0x1b5c1a5862703fe 0x4c640881451212 0x54e3f881531021 0x20421e4c3a7125d)) (q (w 0x1fc4313c8750df2 0x189a0b2c88b02ca 0x46c0a987f10246 0xd040de8c368247) (w 0x54e37086650c7a 0x125a313ca3d1115 0x23cc40846678246 0x146233fc811019e))) (q (q (w 0x18c44c46f98e96 0x1f3c05f88f29133 0x199a456c15d1176 0x266c51440a38146) (w 0x28f433f490b8c6e 0x22ec445833310ba 0x239233fc1230fb2 0x22b444547d9898e)) (q (w 0x57444548ad9022 0x22ec06788ab096a 0x105c14748bb9022 0x442486c4971866) (w 0xec498821f1832 0x1ac0ac86e502d6 0x232c41d800d0012 0xd1c44580d91022))))) (q (q (q (q (w 0x5640318c5e8223 0x29420b8111051e 0x57434b81650152 0x22ec42e80d91116) (w 0x204433f8123115a 0x106c33340a38146 0x13ec5f840a38146 0x36c22b40a59396)) (q (w 0x48e1a38a1e8223 0x120acc3470ca5 0xd1c32c4005868e 0x19661a3865a8ca7) (w 0x2be232dc3471401 0xd1c38d4667868e 0x1bb61a386ec8cff 0x1bba38dc3471385))) (q (q (w 0xd1c34a46ef868e 0x19361a3864c8d2b 0x2ad2328c3470ca1 0xd1c57b48bb868e) (w 0x24be1a38ace923f 0x20c24a4c3471939 0xd1c6b24831868e 0x25ee1a38b2492ab)) (q (w 0x371a4d4c3471b7d 0xd1c6f749ab868e 0x270e1a38de09363 0x38c22b1c3470ac5) (w 0xd1c07a49c7868e 0x19ee1a3867a81eb 0x1b924e4c347164d 0xd1c23646e5868e)))) (q (q (q (w 0xcde1a3833688db 0xaa2b5c3470ad5 0xd1c54c402b868e 0x4be1a3812e9397) (w 0x188203dc34700f5 0xd1c0534621868e 0x2ce1a380b2814f 0x16121d1c3470745)) (q (w 0xd1c2c14585868e 0x273e1a38c4c8b07 0x390a117c347045d 0xd1c2fd49d9868e) (w 0x90e1a382428bf7 0xd1e34b86c10541 0x1d7a4f0c85d14a2 0x26545fc49e98146))) (q (q (w 0x3b409684be932b 0x1a1c48486790e4a 0xaec05e819d029a 0xd8c59b40ed82ba) (w 0x1f3c06f845d1156 0x42409087f101da 0x117c445815d17f2 0x1064199885d173a)) (q (w 0x29a076c9951022 0x55c07e40a789b6 0x18f4173821881fb 0x1b844d98145025b) (w 0x5363d486971382 0x200440b89290fad 0x21cc50d88e882af 0x676475885b1112)))))))) (q (q (q (q (q (q (q (w 0x2b4c23284610cfd 0x18dc37f86631256 0x24ca33cca450e4a 0x181c1f4827d03f6) (w 0x2e4449b8a191bea 0x193438d427d82ba 0x986130834c9253 0x22424cac0330a59)) (q (w 0x24aa4fcc81702ba 0x1ed468b80b30e62 0x313a059c84711ae 0x238c4e987b586f6) (w 0x2b6460b849293f7 0x13a432087290832 0x16ea500c57f13f6 0x39420c84570c0a))) (q (q (w 0x27ec27484d11402 0x2a0c42445bb8afe 0x117c05983fd178a 0x27e420c845713d6) (w 0x1ca40728891102e 0x15fc4fd84e90c82 0x1e0467a40b38b76 0xc5c164865481cb)) (q (w 0x1b5c63882910c0e 0xeac0f145bb948a 0x2a4019875e83c7 0x18160b58101020a) (w 0xa5e56082971521 0x2fd2394c64d0ca9 0x5743ff4781899e 0x355c10449fb90ca)))) (q (q (q (w 0x28161f58b729403 0x11a61b584690d75 0x205a204c36b0811 0x14240f546bb94b2) (w 0x16444b082b308be 0x7ae52286070c72 0x248413a838d0a35 0x1b5c392863d068a)) (q (w 0x2dfc26b8aea868b 0x147c3b189408a37 0x2dfc26b8e3a8ec7 0x2504145851a9283) (w 0x258601887769283 0x3042507c9330bfd 0x14ac6bf4a158656 0xf741de86628a57))) (q (q (w 0x287e3d4870107ca 0xd02517c23b1c99 0x28f612782c304e2 0x35a52ac0470cb1) (w 0x15a414740d78ca2 0x6bc1bd850694c7 0x29b605e84b494d3 0x29be06f80330511)) (q (w 0xa8253ec0af051d 0x137c32a4a8f8346 0x2a6e2678bb69533 0x90a55ac2491289) (w 0x4245fc42438492 0x2b3e2408e1c9597 0x17ca568c375051d 0x1f22f9c18102fe))))) (q (q (q (q (w 0xd8256dc08507a6 0x30f47478973132a 0x26565cd8b9d0296 0xf5c2aa83eb0b19) (w 0x2a2c6cb430922 0x30a411d875112a2 0x14142c684d30c4e 0x9c01280df000e)) (q (w 0xf5c1068a450ec2 0x1a5c4d98b430922 0x87c0908995127e 0xd84031808700fe) (w 0x3a3c019814b1202 0x164c634420d92e6 0x2d0c24883d7041a 0x18c03f80870902))) (q (q (w 0xcc0a5890106c2 0x189a106c9731d1e 0x1c0424c83a716f2 0x82c005823b0f52) (w 0x83462f813b015a 0xd840318087127e 0x25cc01989010296 0xddc50b420d9d1e)) (q (w 0x18c030828f0016 0xddc3ed807e86ef 0x29bc07f8105015e 0x25cc06f8033041a) (w 0x8360a58e8f1202 0xdde4b980331d1d 0x27e441c87930f39 0x87c1e883e30c62)))) (q (q (q (w 0x72c005820b0e3a 0xa3c56d8a6f020a 0x9ec31387db06b6 0xddc06f80ff015e) (w 0x25cc10689011d1e 0x113c24940ff8296 0x3a3c07f847b06be 0x2df4747435b841a)) (q (w 0x117c2a489f886ef 0x189c49f848113ee 0x3a3c07f847b04f6 0x6ca248c20d12e6) (w 0x30f42e38b2b098a 0x18ac4fc84911306 0x27dc1ad8377080a 0xd841e8835f0902))) (q (q (w 0x3a3c07f847b04f6 0x30f20d9c20d12e6 0x12040d9828d0bde 0x3a3c07f847b06be) (w 0xd7c6b441b3841a 0x3fc480820d08f6 0x2ad40e6428d9d1e 0xddc0d7840503fa)) (q (w 0x260c284837b0a0a 0x29642e385490bfa 0x18d452289f90efa 0x2b41468c3d126a) (w 0x24fc31381b3027e 0x9ec1af83d307a2 0x120423d836113ee 0x24044b980ff08be)))))) (q (q (q (q (q (w 0x3fe0a5820d1d1e 0x1e7409d83030e69 0x52c02e8b71023e 0x12520d9c9731202) (w 0x243a08dc41b0236 0x240407f811b1a36 0x240420d8bd68237 0x87c0ef898c841b)) (q (w 0xec03f807d07c6 0x2bc49f879d051e 0x1341da80530762 0x52c106890f00ba) (w 0x25cc4808e8f01fe 0x13608d83a713f6 0x1bba029ca95051d 0x36c1a1407d8cba))) (q (q (w 0x21c10f86a880ff 0x412077c05d01de 0x21e01c80870396 0x134480812117f1) (w 0x2b419081348397 0xa361338300841b 0x4740f3835b8666 0x1841928669121e)) (q (w 0x13407f814b0322 0x72c4b989011d1e 0x134106835a83cf 0x8ec52e435b8296) (w 0x474420836086bf 0xdde480804d1d1e 0xecc2aa848b0c45 0xf4e2e387350f3a)))) (q (q (q (w 0x72c1e98a9313ed 0x3a3c01c835f0c4e 0x24044b981e7001e 0x3845fe435f8296) (w 0xd742f8835e87a7 0x20b21aec1cb13f2 0xca474785f1015e 0x3bc4c1435f9202)) (q (w 0x7f41c88375010e 0xf4c41680af051e 0xc0c194837706ba 0x340f3800f06b6) (w 0x47410689730396 0x52c0268e8f1202 0x189c0d981ca810f 0xb74297861281df))) (q (q (w 0x21c01e80ef13ee 0xd7c41680af051e 0xca44fc837706ba 0x72c4b9835b0606) (w 0x474106800f001a 0x52c0268e8f1202 0x16408d400f83ce 0x4641cf400f801e)) (q (w 0x3fc0a5800f121e 0x3e4808e8f009a 0xa3c00882590155 0x36c05485390072) (w 0x243c1b087c30232 0x79c007805d00c6 0x52c747890112e6 0x278a007c04d01fe))))) (q (q (q (q (w 0xa0409a40118ada 0x165c04f89f0807b 0x1360bf809504aa 0x8ac02cc6e50d2d) (w 0x25620c8b72810f 0x2ae0ac86f50759 0x36e49d8aa91431 0x23aa077c3030381)) (q (w 0x3fe2e285c70c5e 0x2ddc66084ed0991 0x1c2c39c89c7063e 0xa7a08cc1830cba) (w 0x276408c8245149a 0x20dc07f85ff037e 0x1db4522877d118e 0x117c34b86c1030a))) (q (q (w 0x22e4444846b08e2 0x4660fd830308ce 0x14242c3859f11c9 0x3fc1f1821f0bfe) (w 0x257c18181190cc6 0x1b5c14988891472 0x3fe2fa8a450efa 0x46602280470319)) (q (w 0x46e71d828b15d5 0x16a208ec4c514ad 0x68c6dc82a30482 0x5663678800826b) (w 0x18f20d9c3e307a9 0x18644b841cb860e 0x26442fe41e79d76 0x2b0c383871a841b)))) (q (q (q (w 0x1bfc569849f07d2 0x18dc49c893b0e22 0x84451142598f2a 0x1860308bc51bd2) (w 0x8464028ebb04b1 0x1d40a280470811 0x1bfc56983e91482 0x24ec066894b0e22)) (q (w 0x1a5c3ca86371272 0x1a7a140c36b00d2 0xb6c727428b8ca6 0x23841f58b0e853f) (w 0x18e41adc4671d96 0xa021aec7a90e02 0xd741ad88dd1196 0x299c3d4870102f2))) (q (q (w 0x5e4140435b8f2a 0x1d121aec79514ce 0x5cc10e435f8c9a 0x14242fe437582ea) (w 0x816185820486ef 0xe46067843b10a1 0x9621cfc01109cd 0x30d21e9c85110aa)) (q (w 0x8840a943d59a7e 0x122e60688d28877 0xcb431e86611a99 0x124653d83030656) (w 0x12560f78a491aad 0x1bba297c317141d 0x121c0d3453988d6 0x1a7428c85c9060a))))))) (q (q (q (q (q (q (w 0x19443a586ef18ea 0x89400c86590c9a 0xeb400d83e0890f 0xba40cb86f70ca6) (w 0x26a463d4197843a 0xc5c23b89328a93 0x257c3038a590bfe 0x1df440e87bf0d5e)) (q (w 0x11de43c85c7148a 0x218447b830b1495 0x2740744587911e 0x27608381010066) (w 0x22bc4288a1b1161 0x21ea074c87f10d2 0x163643c81cd14b2 0x164e3178a15183d))) (q (q (w 0x2d82073c3e301cd 0x282c5e945a98a46 0x10ec3cd45ef83de 0x125458945f18d2e) (w 0x26c432a44958ace 0xfac1a2858e8c27 0x18d632986b4868b 0x198626d84dd0b15)) (q (w 0x314c5c68a7d03a1 0x23b20e8c54b099e 0x85c39181d70ade 0x6ae60481990356) (w 0x1e8c5ea8b33180d 0x19a63d4870110d2 0x4540898487032d 0xdd447987a90e02)))) (q (q (q (w 0x88411286971366 0x65e55e8a1f17aa 0x8a43d387b30f56 0x1c943b68669029a) (w 0x14dc2748a45030a 0x128c260469f8afe 0x11b44e546af87ca 0x1abc161865d08db)) (q (w 0x69c63d899c8d9f 0x272a161c2c70586 0x1b7c4c386af0bf6 0x194c34e82c30c7e) (w 0xc2c05d857d0ca2 0xb1e36782ce8587 0xa3c51f8437092d 0x1e2a2becaf31226))) (q (q (w 0x21ec3ef818f094e 0x15844d480f68deb 0x15f443d8c7118f6 0x287c10f82250442) (w 0x2f5455e81090dca 0x21b440e886910f2 0x1a5c370857f0a6e 0x35d237bca450e4a)) (q (w 0xb0c16785cd048e 0x23dc11282210c7e 0x1fd424884b5029a 0x42408781150226) (w 0x234c42188af17aa 0x1a5c370829309d2 0x125a248c1850eda 0xa3c51f8437192a))))) (q (q (q (q (w 0x252c579856714a6 0x235c0cb474b8d2e 0x65e52287251162 0x1e2c31184a30ac1) (w 0x65c18585c718e2 0xdd409682250442 0x1e2434b89b30dc2 0x1d2c0a28197948a)) (q (w 0x252c3b686f70922 0x13a434f8697030a 0x21aa248c57f0a6e 0xcd234fc45f187e) (w 0x2da443144918922 0x117c59046f78f36 0x1ea449d894b0e02 0x1db40cb474b8d2e))) (q (q (w 0x14ba0cbcbd5030a 0x257c3be8471062a 0x73440e8a450b1a 0x14be43c887b0b8e) (w 0x21e23a8c80b0931 0x21d443483eb0ee6 0xd123e1c4910f57 0xc1c52283458ec2)) (q (w 0x1f6e477884309d2 0x158c33f810f0401 0x24841c6842b078e 0x27fc4c3858f191e) (w 0x1b5c36e86df0d92 0x14dc3ed8903107a 0x23bc1f588d30c2e 0x1f0a2b1c8ef0456)))) (q (q (q (w 0x172c59546c9829a 0x194c39c84c918f6 0x10143af8015125e 0x44c670849716e2) (w 0x14dc2748109022a 0x2f5405188cb1076 0x1b263e184910d92 0x1b2436ec3eb0ee5)) (q (w 0x158e3e184910ac6 0x1b264518827010d 0x12442b186df9156 0x1c0c0cc8b3a8ac7) (w 0x2c1c372899d0a12 0x23dc1f5822b0616 0x1f6e469884311de 0x13a43ed86dd032d))) (q (q (w 0x158c3e184910a6e 0x1522248c4910dbe 0x24e41f486e5058a 0x13a45c8869704fa) (w 0x21e440e886d0ac7 0xd4435887b0afe 0x1f0e248834900aa 0x1b941d3870316f1)) (q (w 0x21b425dc22b0976 0x1f0c43a83eb103a 0x6223e1c491099e 0xa3c5c681af16de) (w 0x133c4bb8b7b137a 0x202e0848bd48fb7 0x270c48a47db8fb6 0x26cc245837504fa)))))) (q (q (q (q (q (w 0x33411282210efa 0x2f540a68a450d2e 0x1f6a13ec46711e6 0xe4447947db8922) (w 0x12441a480350fb6 0x23bc1f584ba8723 0x169225dc8d31086 0x18e413e47db9486)) (q (w 0x20b601a827d88ce 0x13a4558854b0fb6 0xab424147db899e 0x1f6c41684cf0832) (w 0x124426784e90976 0xd12156c3910f86 0x26a20e5c6d70396 0x31d463d87071a76))) (q (q (w 0x19241628715093e 0x2e446fa8c7d0f36 0x22c41c8c4670616 0x228c41388af0977) (w 0x21a402a8349006a 0x326c51b8bf88f87 0x133c0be80290fc6 0x5ac0d581d08053)) (q (w 0x2b5c4d98ab10f8a 0xa4434b88b10596 0x1dcc1fc83910c0e 0x22bc41388a3099e) (w 0xa401a88ab0456 0x124415687c310d2 0xd3407d803482fb 0x1f0c455817d10a2)))) (q (q (q (w 0x124426782ad115e 0x5f65988bd481f7 0xdcc2e484071655 0x1ce437886ef0992) (w 0x2af41f0801b125e 0x29143d487250e02 0x20845ea84b5143e 0x208a0d5c87f1106)) (q (w 0xe9c0d542ad8836 0x219429b84e902fa 0x23f20d5c0fb111e 0x96408a8113093e) (w 0x20845ea8a1f1272 0x119c165c87f1106 0x1541a48891006a 0x3ec44788650356))) (q (q (w 0x115c5ca82ac8357 0x32943f08b7111ea 0x11d44e080350f82 0x18e43d4813708be) (w 0x222c246888f10ca 0x3ee07d887f0356 0x34da0d5c1990439 0x2e3469a85350316)) (q (w 0x30a40c383af035e 0x62e26789770052 0x15c224846311f9 0x4540898497080a) (w 0x1c544e081490212 0xf9c4dc42ad8f52 0x27040a482ad0212 0x3ea1a4c7a90e02))))) (q (q (q (q (w 0xcc34c437382ba 0x6bc55881d087cf 0x27220c5c4cf0316 0x171c5228aef0f12) (w 0x7461a783510946 0x2cac03983a70889 0x2ba405784c50202 0x8e2039c7a9051e)) (q (w 0xec4a88cf907fe 0xab405a814100e6 0x17f4159850903a2 0x22443be85c714b2) (w 0x52c48b8495148a 0x25cc74788831042 0x30cc43f898b08ce 0xdcc432888f1202))) (q (q (w 0x15fc07d800f0a6e 0x7bc7158cf880e7 0x74415640af8062 0x7f40578891019e) (w 0x3c4c5857f00e6 0x21fc4b988831042 0xdcc432888f1202 0x243a039c53701f6)) (q (w 0x2b34643849307ce 0xd241ee80b5074e 0x3a3c44188210296 0x21fc3d4870112e6) (w 0x222c246800f1316 0x24044328b7100e6 0x1ce07d8373111e 0x226c3498c1919f1)))) (q (q (q (w 0x1e02057c91715e2 0x1c5405781fd184e 0x52c02a877f0f52 0x223c007898b08ce) (w 0x2dc4487803304fe 0x1cc1b989011652 0x2be07d8e8f12e6 0x1e0420281611919)) (q (w 0x243c057818b03fa 0x24040a58b711652 0x3c4c584671d1e 0x1cc1b9888f01f6) (w 0x281c3c587f680e7 0x1ea434b89c10cca 0x161c3c58862815f 0x199458f810f1496))) (q (q (w 0x163207dc69712be 0x108c377416190d6 0x6c3668955051e 0x287c37283e1043e) (w 0x2af424c88f3074e 0x1c044c381090cd2 0x1bd463e8bd515e6 0x21a443c87df0d2e)) (q (w 0x2caa0c5c86d103a 0x10450e864d1532 0x6bc0bd82250442 0x33415882910d1a) (w 0xc0c50680b5018e 0x23cc1368677050a 0xd4197862f0f2a 0x10142078417086e))))))))) (q (q (q (q (q (q (q (q (w 0x2ae45a7828e84ff 0x13345798a7104fe 0x1fa4243427f80e6 0x44c5148a1f06ea) (w 0x2f5455e810f022a 0x1c942748e9d032e 0x23cc34b89b3148a 0x2bc1488665140e)) (q (w 0x62c13f818f0d2e 0x33f2057c57f00e6 0xa3c391800b081e 0x2d3c55c400b942a) (w 0x29c4005818b86b2 0x2e2668af303de 0xc0c5e48911103d 0x1e2c22f869f0f46))) (q (q (w 0x2f54084893902b6 0x45c327415b90f2 0x2f2440f84050082 0x29fc22f869f11be) (w 0x26ac4d4867d0e92 0x4a427480e102b6 0x1df45ea85c710da 0x21e43ca8a0d148a)) (q (w 0x21ac1bb8ae881c3 0x31c455e847701c2 0x291437089870efa 0x21ec34b8c7d0b8e) (w 0x15fc274886910f2 0x3862668abb0016 0x47c24b884108fd 0x4a600c80d6822f)))) (q (q (q (w 0x1b5c39286cf0c7d 0x28a4161812882b7 0x2f5408a8113096a 0x210c45788e911ee) (w 0x26cc14984e911a6 0x69a094c4410d2e 0x6dc00c827f8516 0x44c4ad8375050b)) (q (w 0x2f5425a8a29022a 0x26cc14984e9032e 0x6447941978d2e 0x2e9c63a89c31216) (w 0x77c185879b18e2 0x228c41388a91162 0x65e52286d7032e 0x2bc005857f0252))) (q (q (w 0x4a603984cd1576 0x196c145c02b1395 0x2f543578115055b 0x234c42188af11ee) (w 0x1ea44e08a450e4a 0x4a401a8197065f 0x133455d800b0afe 0x2be03980af01c2)) (q (w 0x133405783570315 0x92440140af80e6 0x38643c88610fea 0x4a6579847f14e1) (w 0x1bd407d81c118dd 0x38452286d7031e 0x4a207dc6970cca 0x2c7a094c4cd169e))))) (q (q (q (q (w 0x119c32281cd194a 0x38407d8129006a 0x1a5c33287a91382 0x1dba070c073015e) (w 0x218447b82490616 0x291436b819d10f2 0x2da207dc0af00e6 0x1d2a0c5c84b0a5e)) (q (w 0xd4c5bb419787da 0x121c38484df09b2 0x6408a8113000a 0x28a45ea8375143e) (w 0x29143928abd096a 0x1a5c4d98795141a 0x3ec0c586f70882 0x13a409480e9033a))) (q (q (w 0x2bc52286d70afe 0x5ac04e401980e6 0x39ac10f8e4d0806 0x257c14882b3085e) (w 0x10dc50a862f0606 0x2ae41ac8439086a 0x27657981ef14e2 0x3a407d827d02c1)) (q (w 0x38400c8035013a 0x13a40578a450dae 0x2e4c0e5401980e6 0x21e44778a350456) (w 0x21d204ec843115e 0x28a2057c8690dba 0x8ac46588e5090e 0xdd450f81150226)))) (q (q (q (w 0x2f5425a8abd029a 0x1c9434b89b309d2 0x27405786df148a 0x6600c807309d2) (w 0x2be1e38bed15a5 0x38626d84dd156d 0x3ee24f81ff12f5 0x28a200cc15d0031)) (q (w 0x454089895b050a 0x13a41498bd5096a 0x1a5c4d9887f1042 0x10142338c8c82c3) (w 0x2bcc0948a71006a 0x1bbc23589ca8253 0x4a20c5c6af157a 0x90c44887a90e2a))) (q (q (w 0x223c4448161109a 0x1cc410888310ca 0x2bc652867e8253 0x222c31c8c8f08d6) (w 0x58442682430252 0x220c41084cd157a 0x21fc444888f10ca 0x270452287610e4a)) (q (w 0x1cc00c87a90e02 0x30644a88bc0815f 0x37401085fd0016 0x141c67e8dd30a12) (w 0x28a410f81990a02 0x21942668abb12b6 0x29143be8889111e 0x125a005c6971366)))))) (q (q (q (q (q (w 0x32342028c910212 0x3c4c587a90e2a 0x69c6408dfa8043 0xeac1b2836d00ea) (w 0xdfc11382230752 0x12344ad8b791452 0x840fe800b1116 0x3a3c480897308ce)) (q (w 0x2bc0a5800f1316 0x1ea434b87011366 0x2194447888910fe 0x13a400c88211106) (w 0x2bd459b400b80e6 0x6620c8b8509d6 0xd2010c3ed16e5 0x150a03ac8af0032))) (q (q (w 0x4243a78a351756 0x23a42628bd5030a 0x1fd2057c07313ee 0x2d940878d4d03de) (w 0x2bc55d832f17aa 0x21e44fb800b00ea 0x27dc274809d00e6 0x4cc2ce407580e6)) (q (w 0xa5a04ec41916ce 0xc2c31f80af9596 0x291436b809d11ee 0x234c421856b043e) (w 0xd406784b4813b 0x21e44fb800b013a 0x276457807510c2 0x2d40678a8b0069)))) (q (q (q (w 0x27450988f308be 0x1d443089f70016 0xfa4250892880eb 0x287c085810d019a) (w 0x2f5425a8b911272 0x6401a886b013b 0x21b403a800b0fbe 0x42e0398869103a)) (q (w 0x106458a86d917f1 0x1dd44f786688253 0x13ac2f785230b52 0x158c43d41339416) (w 0x4a401a886b0266 0x1d4005857f0216 0x1cc434881d10da 0x25604a88688217))) (q (q (w 0x190c398822b0dc9 0x21d41f58095006a 0x21b440e88690216 0x2f52085c0750016) (w 0x4ce00581299596 0x22a466f8ad715c1 0x72e274827c833b 0xd20cec073033a)) (q (w 0x1d408581330396 0xf8c51787a68397 0x209c3d78d7f00f6 0x282c0f781cb1146) (w 0x42c0998035033a 0x12ea0cec00b00ea 0x67413e88a3104e 0xd4085800b09d2))))) (q (q (q (q (w 0x34ca099c0750266 0x6765b983eb0146 0x22ac0ef822b12e9 0x6744548cdf15ae) (w 0x5fc0c087e28397 0x72c20c8b2900ee 0x8620e5c419162a 0x26cc70a42238456)) (q (w 0x9f434b88a91156 0x1cc27481cb006a 0x4cc08580750016 0x16f203ac33502ba) (w 0x85c41d410b898a 0x1784735413382e6 0x72e318862f0ae6 0x21fc039800b0031))) (q (q (w 0x10c453f401980ea 0x1df44e1867f0e8a 0xfa41658939019a 0x23cc5228a1f17aa) (w 0xd409b8467013a 0x2c274857f0032 0x223c43288831042 0xd200cc07510fe)) (q (w 0x123409b8b730832 0x1d443f800b0032 0x44c1b6827e8033 0x2760a4844b022a) (w 0x2a8c0fd82710005 0x6dc04e814115c2 0x1c544d98219043a 0x119c3d486971382)))) (q (q (q (w 0x21fc00c800f1316 0x220c410800b09d2 0x21940ef8293111e 0xe03980751112) (w 0x23cc06580c50cb1 0xe00183348017 0x234c421808711dd 0x207404388748033)) (q (w 0x270c63a407390da 0x1d60a2812d06ea 0x10ea04ecb8f1161 0x23c4742879b0616) (w 0x4de34b88751196 0x50600184d31625 0x4c00383b702f9 0x2f520bec8791096))) (q (q (w 0x320463a424399be 0x4c32688d311d2 0xedc1f080070036 0x44c0a68499074e) (w 0x12d45ea8109022a 0x283434687a90e02 0x251c635427d8f2a 0x22a445381df098e)) (q (w 0x10143ca8a0d04fa 0x2bcc0a0817d14e2 0xba45ea427d8006 0x1714315855518d6) (w 0x29c420285b10b56 0x9f442c885b14d6 0x5043ca8a0d02fa 0x1fba0bec00315e6))))))) (q (q (q (q (q (q (w 0x271c437427d8742 0xc4c0c1865d0dda 0x172c13885ac84ff 0x7ec235827f063e) (w 0x70455e8645033e 0x73443889f516d2 0x21b440e886910f2 0x1c9436b82930c2e)) (q (w 0x1e545068a67148a 0x28ac26388e084ff 0x18bc181895f0382 0x10142d885af0b8a) (w 0x283452286d714e2 0x2bcc13f82490f2a 0x5f6001817d0282 0x35a13fc35b0069))) (q (q (w 0x45408982859646 0x5425a8bd500ea 0x291436b82930026 0x1a5c4d987a91382) (w 0x1104465883b1156 0x22ac13f84110597 0xfac364427f8006 0x11ac33342e98ee6)) (q (w 0xfac31c8c8f157a 0x9344a4432f81c2 0x3b2c1ae8034849b 0x22ac46588dd0596) (w 0x6417480190f56 0x5f4208817d0006 0x93c562417d8006 0x2f540848089092e)))) (q (q (q (w 0x1a02165c293096a 0xb2c42581cd0972 0x171c0c58c710d6e 0x21e443d887110d2) (w 0x1c9436b886d103a 0x1e545068a450efa 0x188a0e6c00302fa 0x2c444a242cb919e)) (q (w 0x1b3c16785cd048e 0x6f45ea82210212 0x23dc457863f0f36 0x1c9436b88d31086) (w 0x1972167c293148a 0x188c49782c90402 0x62c185863f18e2 0x230c41988e30b8e))) (q (q (w 0x1d4204828485d3 0x2f541d381150226 0x235c4238c2911e6 0x26cc3d489c109a6) (w 0x5417480070526 0x1e2434b86650026 0x1e52286d70e4a 0x1e6c31280fb0c45)) (q (w 0x1c2e386af0616 0x1c942bf8537157a 0x233a003ca450f12 0x189431182c90946) (w 0xc2c31f879b18e2 0x1c41388b102c6 0x1b5c2bf8537059e 0x31d2003ca450f12))))) (q (q (q (q (w 0xad466884b5119a 0x218431f879b0492 0x1b5c469884311ee 0x68c4b340fb948a) (w 0xa1647188630492 0x188c40c82c9119d 0x1abc185863f18e2 0x1bdc14285c71436)) (q (w 0x73400380e901f6 0x1e2439286d70afe 0x5f43ca865f148a 0x17fa003c0030a6e) (w 0x1e2423584710c42 0x29144cf87610efa 0x21ec438850b0b8e 0x21b440e887910ea))) (q (q (w 0x1d8419788b081d3 0x23dc4788a450e4a 0x9fa07dc53711c6 0x3a407d8019171e) (w 0x1e0be80070006 0x198c2ac822f07f5 0x26a40c585bb01ee 0x1ad435b86b10e0a)) (q (w 0xf0c33140198d66 0xc5c4ec846b1062 0x7040cf858d0bfe 0x641278293057a) (w 0x31c428885ad0126 0x1df45338a0d0e9e 0x6142bf86e1130e 0x1ea45958a450f2a)))) (q (q (q (w 0x27d407486970b8e 0x21e4439887b10e2 0x159200cc86d103a 0x270c0a687570442) (w 0x30040c683bf17aa 0x15fc00980151d5a 0x238c47584c7108e 0x19d2074c1850e9e)) (q (w 0x16b41828307018a 0x67c3718aff0b62 0x218c12482bd0382 0x1b045338a0d01d2) (w 0x1a5c26387950dc2 0x23dc46b884711d6 0x5f4003801911c6 0x156c29f40e98006))) (q (q (w 0x252448540f783b6 0x1dbc08a8113048e 0x3dc47488d315c2 0x23a426381850e9e) (w 0x64074830b11c2 0x3de001817d000e 0x128c16282c90595 0x1e6c324895f0f12)) (q (w 0x20dc07dc30b148a 0x44c0bb8728839b 0x734570876f022a 0xb2431184dd03fe) (w 0x1e6c4af8789058a 0x15fc0098015148a 0x144403e41db8616 0x29ac42c88551032)))))) (q (q (q (q (q (w 0xaf416282c9061e 0x1e2453384a3093e 0x19244af81cd0efa 0x171c1858a450f2a) (w 0x3a407b85c703b6 0x5f400380190afe 0x2d8c74d40e98006 0x22c203cc45f00f2)) (q (w 0x116203cc0790c72 0x9dc05a840508be 0xaf437185b10f8e 0xd8c03c88630492) (w 0x23c42638d4115be 0x1df447188f711d6 0x1e545068a67148a 0x155c28689aa80f3))) (q (q (w 0x23a44778a5f04f2 0x1d84469884311c2 0x160a07bca450f12 0x14420e6c8e5106e) (w 0x1cd446e8e77098e 0x128c24f81ff039a 0x171c63886490c46 0x1e6c31f81bd01ee)) (q (w 0x1e2453380790616 0x29143ca86d70efa 0x5f4001801901d2 0x1d640c64007800e) (w 0x1de42eb82e50a7e 0xc14183865d0eba 0x39200cc795141a 0x181c00c81bf036e)))) (q (q (q (w 0x204a03cc4c712be 0x300443240e99666 0x222453c81850e9e 0x7e4074820081ef) (w 0x1bb43ad40e990ca 0xf0c1c48c7708d6 0x28820bec6631272 0x219408784a90846)) (q (w 0x1d6c38f81451122 0x3a40be8b810aca 0x223c44180f70aaa 0x19943d489c10afe) (w 0x29e40c2874f0d2e 0x22440a088890006 0xcbc43f40e9800e 0x1c94443888f1116))) (q (q (w 0xc0748a450ec2 0x2192074c0070a6e 0x1d3c3ca8a0d07e6 0x29e44448145030a) (w 0x1c07487a91382 0x2c4459540e98006 0x213207bc1090b8e 0x19640058015125a)) (q (w 0x454089887f0316 0x223c43288831042 0x1c522872501d2 0x1ea44e081450006) (w 0xd46738868800f 0x21c424c8bf9074e 0xc00387a90e02 0x238467388ae8017))))) (q (q (q (q (w 0x2182074c7a90e02 0x3a401a414191aa 0x42459883a717f2 0x24dc162807481d3) (w 0x111c1c1867f0862 0xf040668497080a 0x2e4445a848b0e76 0x43c5fc803508ce)) (q (w 0x29143be87250dae 0x26cc3d487151382 0x42400580e90d2e 0x1dea005c003000e) (w 0x2c0432140e988ce 0x2e0058bd482fb 0x5fe2e1807702fd 0x257a02dc0cf00b5))) (q (q (w 0x21a20dbc861052e 0x21ac24b84051482 0x4243d4871510e2 0x2eac20441cd806a) (w 0x4245fc81cc83b7 0x27040a28003000e 0x11c05541cd8f52 0x3345f483e10776)) (q (w 0x1c0445788f306d6 0x14dc47088430f52 0x196c01540ab8226 0x1c9445786af1482) (w 0x1ea438a89c1148a 0x1014470884311a6 0x2ac26889bd139a 0x2b2c01a81150212)))) (q (q (q (w 0x2e3c07d40ab8c2e 0x33440fa818309be 0x1432986b304a2 0x6f40bc88f3019a) (w 0xb143ca8a670f36 0xe4207dc30b12be 0x3ec0fcc8a3104e 0x9443b740fb8526)) (q (w 0x23cc06680050d66 0x1e54533829302f2 0x3ec185895f058a 0xd4089811503f2) (w 0x188a055cacb0156 0x2aa07dc4df09ba 0x2c0e680070006 0x6f40fa82c68157))) (q (q (w 0x1c941768bd904de 0x1a1448486cb0dae 0xc2c0a1884f0826 0x30f20a1c84311a6) (w 0x2d422e83630792 0x22bc20c82930286 0x7d407d89648287 0x1e24162808b03f3)) (q (w 0x2a445608ba7037a 0x50c3cd8a4512be 0x7e20a1c30b0526 0x6f43c480c704de) (w 0x257c5488ac1174e 0x50c01a879b148a 0xa4c0e6830b0156 0x2fe2055c00b000e)))))))) (q (q (q (q (q (w 0xd20a1c109000e 0x212c0a181cd91aa 0x30f20a1ca910156 0x2a2c3df8361075e) (w 0x13440a180b5017a 0x212c0038003069a 0x2ac42581cd0156 0x257c05780988287)) (q (w 0x50401a40af8616 0x2c0558143015e 0xe0c2234141800e 0x125c32d84051356) (w 0x20644dd88b51722 0x42408a81411436 0x1c544e087250dae 0x29143c480fb0f52))) (q (q (w 0x50c18580af006a 0x2be003800b0156 0x2a44162808b0d8d 0x6dc14b8ac1174e) (w 0x6f43c480fb015e 0xc2c3cd8a4512be 0x1c00580ab0286 0x2ae09781448017)) (q (w 0x101401a84671481 0x221c084849717f2 0x223c5ea87a90e2a 0x21fc001800b000e) (w 0x2e0ae80078016 0x159c2db8a8904f5 0x10f462581d4815f 0x8ec16a81a917fa)))) (q (q (q (w 0x8e44a88cf9006e 0x24b41f1848d0066 0x1c0405a81fd17d2 0x52c3d480690f1a) (w 0x119c4b98e8f110e 0x1f2443f898b111e 0x2bc67c40fb801e 0x2402057c1ef1416)) (q (w 0x1c005800301f6 0x1e5088e3a8007 0x2a9c581856909ae 0x1fac148400b99ba) (w 0x9ea07dcd07043e 0x159c4bc862b0bca 0x157426b811a825f 0x33745818a2f0ad2))) (q (q (w 0x1ccc0038aa68237 0x1e28f84af0aea 0x28bc2ae8be11b09 0x336a0a0c51f19ba) (w 0x50413d84af08f2 0x16043de41418a3e 0x177416d860e8287 0x16d41588334836f)) (q (w 0x7562f2828e839b 0x7e64d983750dc9 0x1caa0ffcbdd05d9 0x2bb4424422f8656) (w 0x11441584249913e 0x212430589eb04ae 0x92426b8a831786 0x345c5e280b30f72))))) (q (q (q (q (w 0x26a059c64107c6 0x16742cf85690a52 0x45408989488493 0x38e071834284a3) (w 0xd8c5e885a91401 0x1c0c60383df074e 0x87c3d183e30dca 0x341c097897917c2)) (q (w 0x95e28f881d10da 0x311c13bc3af09ad 0x1b6213cc4970932 0x12fc0c7845f1792) (w 0x1b620c7c87b0e4e 0x63c25387df0f6a 0x4240a289090e4a 0x21ec001851f04f2))) (q (q (w 0x87c16c8762831f 0x1a5c25a81f91b22 0xc12b886d031e 0x63c01487fa831f) (w 0x2f6a0c7c00310d2 0x95e1b18b37089e 0x2dcc24983e31885 0x135c628845684ff)) (q (w 0x13fa142cb7f0a36 0x147c12bc4cd04ae 0x1e0a08006852f 0x21a4266829706aa) (w 0x17e2163c18f0006 0x21a428a809513de 0x31642ae4095912a 0xb2e44a85d9041e)))) (q (q (q (w 0x2dca167c5b315d5 0x2bac0a185b307c6 0x21b410f80588287 0x2ab40a142d5903a) (w 0xb545538cfb095e 0xb1c04a82cb09d6 0x21a4001851f031e 0x117c040409580e6)) (q (w 0x1cc41ef892b06c6 0x1b8442b40818e06 0x25e410f83e30102 0x147c12b85671a0e) (w 0xf8c08d800a831f 0x4240a2894b0102 0x63c14b851f04f2 0x3ec26680068017))) (q (q (w 0x338c06140078a3e 0x13340a6821f0ec6 0x254005800706aa 0x2cc4073400b8006) (w 0x117c26b8e7d0796 0x1ed472540c382d2 0xa12073c51f04f2 0x87c3b189410556)) (q (w 0x333c0cc81df0d4a 0x3a7407384cd1152 0x30c458830b1616 0x87c15987628187) (w 0x3ee5ec863f01cf 0x291400386d71162 0x254001800b0186 0xf))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,16644522015),(2,1805962143481282566),(3,596756921264649054714260095007),(7,1761313),(8,1139547610694656114),(9,126456119214201),(11,14362787926),(12,33067857354168633469377840186987115144480955891746),(14,4868293348386008226625727820341388),(15,15436406921),(16,945799354604838929),(17,1121515066619011186),(20,129208120172658),(21,1837523629521952844),(22,8486475169634681413782),(23,6825804264613263974432),(24,139104396075189),(26,14362820694),(27,6752269527285920596103),(30,54710497992602620552970380),(31,435805674616520401644369838214),(33,119309226369078),(37,127001244287006),(38,626459624078972236524669714566),(40,129207784038539),(41,968390482211733654),(42,1139543212648358002),(43,47834259308566),(44,3689641575108250435615),(45,103367622153035227825889311),(48,616566985867926131068355354738),(50,9334975841487306236045),(51,68724845707293),(52,463919145969901590),(55,20268326954),(56,1121528814205984944),(57,8855274860649296166943),(58,53175245827228865735690668002475499526),(59,15705194635),(60,33067857354168633469377841093755266830647962124320),(61,3689641567411534815249),(62,247613398103517349159771635746),(63,1035946122064060530),(64,8762575422779149046492013271719967),(67,4169414556357505581087),(72,2028471242300489109506482273075206),(74,69822329095734724621762591),(75,100956448816204169169461296),(76,118209714733110),(77,9187446934790850691186),(78,9297667962792822923296),(80,130306490867827),(81,16107331696),(82,76473745609606683595956338),(83,4132543599405718667321),(85,2028468760979616990043709980778522),(87,76473450479701057130610752),(88,124832733753593095369908272),(89,41875732783974291076331785669707710545),(106,1121523314298642585),(107,212942008510136900825406062598),(109,8892123343588780605472),(112,202317723639887),(113,1035946124077326450),(114,517972787999858726),(115,76171514199764856870477873),(116,4464621020429662339104),(118,1080982120619196528),(119,11806767454028502065184),(120,136904768463029),(121,616559730283776518244101374091),(122,4237311745521495003116912528498490324432592930),(123,563016481593114651),(124,12322933995829931016215),(125,53174231615183741004809050659593084960),(126,391857153348198425),(127,579392512634829878631049125920),(129,9335133469124001595504),(133,134152364900451),(136,972895731106128019),(139,118210923045003),(140,58830448975883),(142,1612416774937829446),(145,32342455257716895141478406),(147,111063157932170),(148,118205150658591),(150,96725207695357269139259419),(151,9335174030111172001937),(152,5111761478491317442441850055295002),(153,1360219033223643171),(154,886458763679773548575596142614),(155,5111761502068101079089820111126560),(158,8855405529915917942896),(160,9335174030110903517329),(161,5050916748232043366249862900482079),(162,157232310509594),(163,157232310509590),(164,157232243359766),(166,292766414593589279),(167,139104395567159),(168,1139547610090717298),(169,71946777714161043026866710741162213408),(170,292764214899236889),(171,11807051200049700929566),(172,9150643506538129285184),(173,560806111901577301636751090229828017979417),(175,1139547611097038878),(176,69822218072996160995590175),(177,1135043453391888462),(178,131953878859888),(179,35736879628313),(180,1139547611097399374),(183,129206375112861),(184,13758849163),(188,1612415116274950179),(189,91819019944070),(190,106394327382964406432743456),(191,8634094155470375796850),(192,124804368777350),(193,14905419600110310195234),(194,416),(195,9298240006262598221958),(196,74962293205176722878677106),(197,123323420671536547930693664),(198,58830449360938),(201,1117024661197291550),(202,1116992767172804638),(203,968317352741691409),(206,72543297647144006393790495),(207,13208413748962376736809),(211,10847144912192706764806),(213,20268245034),(216,626470506182407361891413753970),(217,596758430023418982762189094944),(219,1121523862712033394),(221,7302553858654636807934968194465862),(224,11806461178467179749408),(225,9187564045975429071030),(229,5132063720828075593175625917538361),(230,74055082110976197989154930),(232,309521584070644009649606156365),(233,136355549880457),(234,1139547611365736648),(237,84669308264527),(241,13355924648407215857675),(242,10994736881380184383498),(243,72544035075516254988255254),(245,34155106238985175625367582),(247,139104395567261),(248,1053936331586150541),(252,15975330763532558139423),(254,12214255649),(255,777481962011177096561924988954),(256,1414190210337841178),(257,128654740119690),(258,20771621605576233774097302412889178144),(259,1139544859902058653),(260,1058470170803470504),(262,511804786775564539324742125443552307978274),(263,139104932438130),(264,569490201209445940768171884574),(265,8892375605650315198640),(267,1360149214235279398),(273,166033839628330),(278,35737819283481),(279,76473745420448901505458290),(280,14429937811),(281,1121523864993980569),(282,9150666050919712956449),(283,2271877482961575959455378239143952),(284,72845455256526777952116872),(286,9187564034427402395801),(289,837755297832632351),(292,616566986015689261232606806130),(294,2332732150293357327472211335110666),(295,11289668611578937106450),(296,255045873415228714428810911771),(297,11289920815357093109778),(300,309519467896949264999437090848),(301,1139534963089514610),(302,517972787932479526),(303,35737886261265),(304,1017931725500735602),(305,4169432579004432842784),(306,139104932561010),(307,819754100241612915),(308,837768498751094899),(309,9187523510829668024489),(315,1121525514395902155),(316,623997044324491785663742689395),(317,132505379938449),(318,76473450479681260552118304),(319,623994626214584617020577546271),(320,2332732150294427396269865938714655),(322,5111783787106089062127956420378739),(323,139104932790386),(324,7969808679346279465096),(325,1010265462141132817909242495008),(326,465521978768795551508016021619),(327,14228750536),(328,35738154827808),(335,75263602079690012673384598),(338,9335174030110903435433),(339,75264155639667351533183090),(340,1121523866068074712),(342,479165095061079482060255141888817084227594),(352,139104395681965),(353,93545422977260571226791813042749228488081844367147018),(357,9335174030110903165042),(358,35738154893360),(359,75264524642110517118918770),(361,76171477301774759091503164),(367,5111783787106199814651092227203186),(368,136351858475181),(377,9335169526511208628397),(381,136349643120670),(398,9150287690829002579996),(399,2515266397298923014271456770277404),(408,9335174030111171772494),(411,3925385792954811919891434392708540014956527622),(415,1441187618913452080),(416,1441187618913452064),(418,68457675951880885056771376458869522464),(419,30790016876566),(421,96723363809133163582980128),(426,76171514199764864320847987),(431,1625818158386462726),(432,119311441690777),(442,2474019),(447,5369356358),(448,2398346963154150572049),(455,276899572657911084732245871725231149004965029429477410),(457,7583948870),(458,9187559539076192723097),(459,15772303499),(460,132504909906074),(461,131957033410763),(462,83568722632727),(463,9335174026811428511858),(465,170161290326085189071339062072786997805090),(466,116010691477590),(470,1486246156249423882),(473,1062978718434410635),(482,562998336295403549),(487,968386083359498375),(489,450647957437995390631431028768),(490,3209985700643714891807),(493,517972787932512298),(494,183623811194954),(495,183623811194950),(496,183623744045126),(503,111230030490288337657126976),(507,344102),(508,16107307089),(512,3991996744684384869592983271290146467577380898),(516,56630687948874),(517,1522263958689046546),(518,1522279351851835410),(520,9150666050926558060576),(522,14295916658),(524,14430134386),(526,9335174021861143281778),(527,14161174642),(528,963886882650996851),(535,1116992773347090489),(537,139104932954293),(543,4169450592853186543648),(547,1540279456911474758),(549,1540279456911376406),(550,1540278906820018198),(564,3800421135784605900825),(566,1010265462141132813510994296857),(567,75263602214811197378969750),(569,15200680102428179562528),(575,118211661627592),(577,76171477279255118197964914),(582,16106790976),(583,563012083009683516),(586,626472622171607617814081544307),(589,139103993348269),(590,108203325485551235583762487),(594,4612203994514123972650),(597,1504258906229694481),(598,4169378535256933785622),(600,4243233078744013463607),(601,176477790928928),(602,43432857034774),(606,9298240006267967348906),(608,193520221159456),(609,1139547610761756872),(612,194620672491619),(613,194621209395299),(614,15705333875),(615,129208120270962),(616,15705358563),(617,15436898419),(618,117659959230487),(619,136903762043084),(624,9335174029561348849864),(625,1139547609486778482),(626,9335174030109561127026),(627,136903761952921),(629,15705219186),(638,1121528263040491673),(641,75264192600716640591208649),(648,113652235457531251960594505),(652,13282160193960348811304),(654,13282196226605859799080),(661,9187564044322738634830),(662,7564079388915934544008),(664,1080992019110232232),(665,74962256293718157952106630),(668,15053088154683460649032),(676,309515236398254127074913951778),(677,1058472920589369458),(686,9187564043223227007144),(687,1044962122311057585),(688,277331515939561726010775109666),(700,1139544862251368652),(701,626472924144713527747822157938),(702,76473708761182569862742131),(706,3568255355512842314900971159197495528282857478),(708,75264524574524632911257745),(709,1657386792527921200),(711,1657386792259289136),(712,62129386946608),(713,5132063720829071798431397528649843),(714,9187577553474769576146),(715,98968060395688),(716,4169450606597081890848),(717,1085481871217631337),(720,108208048433061136637419590),(721,9335169526511544508531),(722,8523368657785053610098),(729,134705409843314),(731,1139543212648169641),(732,124808731189362),(735,1139547611097555058),(736,1099002567986659442),(737,124258908258418),(745,2398324453952643661847),(746,103911432658976),(748,139104933027954),(749,136905641074802),(751,139104664330354),(753,8634112117636982112294),(756,1121531011081502901),(757,1010267275345448851108805279782),(758,9335169523759611019379),(760,2535583481010959707039811879911456),(761,76171477031510404481728626),(763,112163609067634),(765,2028461336663004930983957629059078),(767,1693419988130267192),(768,1693419988130136120),(769,511804786755282129721090455014657052999714),(770,4868313150589752855071399657685104),(771,35737886392352),(772,183632065585222),(777,2028377149487147582856308617043978),(780,16106790942),(783,139102785249468),(785,1711436585663037500),(786,1711436585662906428),(787,16107044897),(790,9187577559522083528914),(793,76473560610688407267975200),(794,1382623778508455942),(795,424),(796,62128313196576),(797,563013732679901276),(798,1441187618913386528),(799,11806479192865622130720),(800,1121522765482598514),(801,1585333595127021600),(802,9334597485234819104800),(803,4295229462),(805,2398346971950310744086),(806,1751918947952836614),(808,1769933346462318598),(809,1823976541990764550),(810,14315123789751604543522),(811,2312442300355490579888528234397714),(812,1841990940500246534),(813,123623216985037856403873802),(814,15089887040847405711394),(815,3449143),(816,202317723639856),(818,3547451),(821,76171514199766513923522731),(822,9335174025161289031864),(823,3210102802481504583711),(824,9335174026808475754610),(828,20605062391052309464000715931716411420),(829,17530678889124769464139782),(831,37480390175749196260900892),(833,37783101309053562094321696),(837,487304290122605574901487157182466651111458),(839,98967590625448),(840,139100234809512),(842,1769969634775760968),(843,432),(845,3186983),(848,3186987),(849,14905446625006609326090),(851,3691274262),(852,6912663600),(853,129208119345182),(854,508963937866612774),(855,1585335793613381664),(856,3186995),(860,3383607),(861,9297704011932350480414),(864,3547447),(865,80273610948686),(866,1121498023584948377),(869,3416379),(870,1085494517279621265),(871,479138343840552070405467397469908809023513),(872,1134992873239355453),(873,183628777529423),(874,136351656296505),(877,8634112118189757825074),(879,1080906795884740639),(880,3547457),(881,30790016974870),(882,130869909614858716412379167),(883,3187043),(884,62126769537056),(885,563012083009577008),(887,1837523629186318408),(889,3187019),(892,15053047625036465766440),(893,9187577556224219463794),(895,3481935),(896,3514703),(899,3187027),(901,3318099),(903,9335174009766783688818),(904,3449175),(906,3514711),(909,1747451636638908488),(910,98967926169768),(913,98967590600871),(915,616566985867709920896671514656),(917,9335173996571838972018),(918,4169432583403486060576),(919,80273610948638),(926,183631797764175),(927,3481959),(934,3383659),(935,3416427),(936,129207046307994),(937,3481963),(943,1080944184179867760),(946,138548934844480),(947,9335174016363585175666),(949,13577366650333239574593),(950,3416435),(951,58827899101234),(952,37480722140570882396266530),(955,819754099772031030),(962,1062974317032202355),(963,594267439663627343130482303007),(965,563016481593065532),(967,11806713413031996907552),(968,28521660458),(969,129206643695786),(970,420),(971,9187537018878160076914),(972,76171514199766513923932342),(973,562985691509030944),(974,15704342561),(980,428),(984,1058472919313989746),(986,1044962121572868231),(989,1080980472493310064),(996,126458199072832),(998,12323397936965328486479),(1000,9335174026812032729202),(1004,8855491060922825105507),(1009,124259243802738),(1011,138554572242993),(1015,792358098593123057195991621664),(1017,136904366006386),(1029,10402136095),(1037,819735405792378934),(1042,4169360520860639100960),(1044,1053905541636317214),(1045,16106766385),(1047,1085497266796888209),(1050,126456051531818),(1052,563012083009585200),(1055,1116941091468476446),(1056,13758578827),(1058,124259109585010),(1065,792711609139134497),(1067,11807055747626572316704),(1071,1292580925502464031),(1075,6912663594),(1083,61146921975065661993044060364001869858),(1086,9298194926832661831741),(1088,931007081019862640065883078686),(1090,75264524660114467851730974),(1094,9335174026812502778061),(1097,15089887047994768236578),(1098,9187564043223428407410),(1099,129206845006024),(1100,61964384938171274156474513),(1102,626472924366146531271154008233),(1104,75264524642103368145567896),(1106,9150666024531299672096),(1110,131955757875312),(1113,13872496542763753201751),(1115,14430150810),(1117,63140865398124028221031242144504447048),(1118,1116992772810154000),(1119,6714970662938188447775),(1120,139101979893948),(1122,1035926881885814886),(1124,9150666024533648482336),(1128,9150666053128802877545),(1130,47832447057951),(1132,57181517660198),(1139,139102516559986),(1145,2147737622),(1146,968358042658750528),(1148,1585335794216992797),(1149,16107307057),(1151,1080992561818869790),(1152,1277985),(1153,1441214007528095776),(1154,136903627317395),(1155,2941249),(1156,3383583),(1158,8670933594925245292659),(1159,80273610948641),(1161,1139543212648112304),(1163,8892371075658583056529),(1164,2941215),(1165,2398328957551801262102),(1166,3449209),(1167,36272091640008665385730100),(1169,1139543212111134835),(1170,1058473471284658290),(1171,3383599),(1173,1585315452715278367),(1175,15089702383366206349318),(1176,55616380669045303061651592),(1177,277330306866150144393750085666),(1179,66528238829624),(1180,6174736416),(1181,5906235424),(1182,1414189110893436978),(1183,639009),(1184,9187564043225575891120),(1185,68725382578205),(1186,63779392602162),(1188,31133529438102815655477258),(1189,3547423),(1190,1360143716006101034),(1191,307042983687456028022492430370),(1192,55315034689386229911437448),(1193,1441214007528063008),(1195,189172077218226198),(1196,1040450275608043655),(1197,166033436926000),(1198,1360189349228314654),(1199,35738154893344),(1200,76473450479714802838339638),(1201,9298280541963685331113),(1202,282280554095039643588122443794),(1203,11437526296992653131814),(1204,2434154103344120398951144307089448),(1205,4169360520858424303638),(1206,8855085696818818048026),(1207,15053083657681976754216),(1209,1179681),(1211,124257096065138),(1214,1121514514984001650),(1215,292766963208470545),(1216,1139535512979595432),(1217,15435874337),(1218,4169319985712998899734),(1219,3514721),(1220,2892097),(1221,14362001441),(1223,100063678767134),(1225,1134987379708313724),(1227,1035927979517337616),(1228,14094393501),(1229,3481903),(1230,292766964349452320),(1232,11843201539279130247199),(1233,1139544861378568360),(1234,1292563332980850710),(1235,2066283055127843823638),(1236,1824026575273435208),(1238,4868347791147642144683789977378842),(1239,2066283061724913590294),(1240,14351814606019314769930),(1241,3547439),(1242,29058531366),(1243,62126769504288),(1245,1117010367546597430),(1246,14295449714),(1247,3416445),(1248,3514655),(1249,14351832620417824284678),(1250,9335174021861344510066),(1251,1837523629790265373),(1252,63140865388219903370051416335550390344),(1253,123323420671525002253295648),(1255,143617366974359995321851920390),(1256,194069171658822),(1257,9298280537558256320614),(1258,1139547610493419634),(1259,14094409915),(1260,309515236398254127075517857826),(1261,1139543210634641553),(1262,950359589014364275),(1263,12322934004626561294410),(1264,8855473083357954768918),(1265,139104932954226),(1266,103364428922913),(1267,13208413754460270542886),(1268,131950657454192),(1269,1121511768218574962),(1270,216193674982449174),(1271,8892168412026620747834),(1273,1139543210903052318),(1274,8634112156672665083962),(1275,16643981345),(1276,16912449569),(1277,12482723873),(1278,136351656124446),(1279,3481969),(1280,1058456975187476648),(1281,1117024661197946937),(1282,945818049456635935),(1284,76171477238713925323776114),(1285,139100368904306),(1286,3449203),(1288,101716705247376),(1289,1117024657037000736),(1290,1139543210299138205),(1292,66527433523256),(1294,29922832695026112912244742),(1295,5302231072),(1298,1612345298024710199),(1299,1135043453391888414),(1300,166033436925990),(1301,1117021357562339383),(1302,292766964349485088),(1303,1085494517749325969),(1304,2312442300355490579888528234397719),(1305,1116976274834137143),(1307,129207784136843),(1308,96723216208173269390852128),(1309,1139543212648317098),(1310,6491128712119761822664052644716562),(1312,12618036865563303231567),(1313,1139534964968824946),(1314,413),(1315,2312442301262406305528384630046738),(1319,1035911480870232087),(1320,1080990366620844071),(1322,15089774440959975768070),(1324,563016481593032760),(1325,139104932765884),(1326,72845344589573134576918664),(1328,1080990366620844074),(1329,1085497818096500936),(1330,7564011834922329391249),(1331,3449191),(1332,1040455773166428295),(1333,8634112154473641828406),(1334,355814609279770649),(1336,15705194700),(1337,1080990361923018823),(1338,1035927976699158551),(1339,9298280541962477576307),(1340,1053968764360220736),(1341,139104396075196),(1344,129206710386827),(1345,9187564045424129581225),(1346,139104060383445),(1347,129207113539698),(1348,139104060350578),(1349,118761685434482),(1350,15772262554),(1351,1396172513092231190),(1353,136905573990569),(1355,12618608874393092939858),(1357,8671014676762847412338),(1358,11806479192865420607517),(1359,123617277192009961460531234),(1360,9187564045425673175154),(1362,13356005721448725102666),(1363,1121528813870252208),(1365,1116976274834137118),(1367,60150102410084754279964678472482504744),(1368,139103993348301),(1369,139103993176252),(1372,1053959974777618547),(1374,1585333594590093344),(1375,126455716831366),(1376,32989308665882),(1377,103375628089503363965288518),(1379,139104932561077),(1380,132506923409578),(1382,117661972906099),(1383,1139547609352282265),(1384,1040449725651321031),(1386,1139547609419292786),(1387,85767141957691),(1388,15906521293),(1390,134155586953330),(1392,58827899101210),(1393,1121523315976364201),(1394,1121520564311597170),(1396,1044962122311319752),(1399,66526628208720),(1401,1139547061341495411),(1405,1121530461929537689),(1406,9187514494833447813320),(1409,1121528814205984976),(1410,166033168457776),(1411,309519165813032273038830600224),(1413,616566985867709920896671506464),(1415,12322888959833724805151),(1416,1261651),(1418,1040449725516931207),(1419,12323506031599903498314),(1422,139104597008541),(1430,13577366650333239771215),(1432,1654811),(1433,614427),(1436,9187564043226314358984),(1440,124259243827314),(1442,1121520564580032626),(1443,11806461178466844016657),(1444,1612345298024603689),(1445,114852565094406983399596124),(1447,1085494518957662409),(1448,1121523315976626377),(1451,2908499),(1453,6936754980772325302417),(1455,623997044287575753677314777203),(1456,1044962120432017577),(1460,544971292731113504),(1461,127558852821063),(1462,3947895998738931843120),(1463,15771844747),(1464,15771869323),(1465,945799907514777631),(1466,1378133375638200343),(1467,111838108835827811588161620),(1468,183626025787466),(1469,132506923581645),(1471,1121528813870227632),(1473,13318999609771288756258),(1474,8892371093253520957623),(1475,66526628151328),(1476,15772115083),(1477,968391028141899890),(1478,127008761258150),(1479,563012080190840864),(1480,66526292607008),(1482,1040450275608019079),(1483,68725651472416),(1486,118761685311602),(1487,9335137998015013822650),(1488,3221569574),(1489,3800421136337516027952),(1490,481941790816591927),(1491,32989308600346),(1492,9298244509318174679241),(1493,1261643),(1494,8634040081488521805939),(1495,9335169526508390031475),(1497,292764764185214993),(1499,1044962122311057576),(1500,139104597450957),(1501,1121523315238314134),(1502,136901546647641),(1503,75263048690874751508447377),(1505,1085496718383489169),(1508,1040450275608289415),(1509,1585335794150318160),(1510,1044962122311344342),(1512,139103993151661),(1514,2147737626),(1517,1121528813870399704),(1519,544997681681326112),(1520,1139547610493149365),(1521,139103993028781),(1522,139104932552885),(1523,139103993176251),(1524,1504258906229702735),(1527,1139547610761625714),(1528,1139547610493157490),(1529,139103992914077),(1531,1121523315305275561),(1532,14429667442),(1533,9335174030111171870889),(1534,65288746528717261354746001),(1535,129758144053347),(1536,1630362445917470779),(1538,1135041810835865715),(1541,12550561906),(1545,292766963946749969),(1546,1121530462130856089),(1549,391856603189739542),(1550,9335174030109628235890),(1552,76473708761163329214783603),(1554,13097638680886774136866),(1556,1058470170803519626),(1557,8892389092256384262289),(1558,13651153627726985224245),(1559,75264229273503114548084790),(1560,14020088512500852293692),(1561,129206979240051),(1562,1288077325875019807),(1565,119311374590104),(1566,14430060658),(1567,118761685704851),(1570,9187537010630480781426),(1571,76171514199764863649734771),(1572,136354006221005),(1576,1135041810433212531),(1577,1058473471284396146),(1578,2080587798),(1579,1121523315305160857),(1580,1121530463137489065),(1581,9298280537012527595635),(1582,1139547609419407541),(1584,13872514559911175979064),(1585,9187582063123053093072),(1587,292766964819165209),(1589,517973337956999210),(1590,116009685147786),(1592,11806479223652350337056),(1593,202317723697256),(1594,14315123796898967068706),(1597,14905419607257672720418),(1599,109416420787241579843117086),(1601,108207494967663784778072128),(1603,1654931),(1604,70427603630808318149271692),(1605,16979992749),(1606,12617969311018801094687),(1607,1585329197416046624),(1624,1040455772025569414),(1627,26599578134329822517215302),(1633,216195874005704726),(1634,127008760782983),(1639,1121528813870399654),(1640,562985691509047338),(1644,129207784546474),(1646,1121528813870252205),(1647,102265051004955),(1648,1080966175620202523),(1650,1085496717980573866),(1651,1504258906229694538),(1659,98967590600734),(1660,98967590600768),(1662,1040455773099180166),(1677,13557276811),(1680,13208337187767973437495),(1683,1085494518957547689),(1684,1085466478122246174),(1686,238046415151126),(1688,50583440990233),(1690,9150666051479267508390),(1691,1062978719843827884),(1699,9298240006267967209642),(1702,1116991675178483832),(1707,124806650757288),(1711,9150404784419448447030),(1716,13557522589),(1717,1139543208419590174),(1718,9150638968851158327395),(1719,1504264404861640783),(1720,136903225057464),(1721,968374535332282392),(1725,1121521114201645228),(1727,98967590600782),(1728,126456051646503),(1729,139104395829436),(1730,9187564043226314096808),(1732,1139543212648169648),(1733,963870386016215063),(1738,1117019163639873575),(1743,11437373169657520111647),(1750,13356005721448725102651),(1751,72543223797119520225738892),(1756,13208332681419566997559),(1765,29058531370),(1766,75264524660127115389788336),(1769,1040455773099180175),(1775,15237492543924315054122),(1777,1121530463808970936),(1778,139104396075125),(1780,1121528813870096557),(1781,1121528814205984849),(1782,14315231909132372639788),(1785,9335137998015349260457),(1794,891425031574052344718489354278),(1795,1396182408629731369),(1797,8276109519629990815796426610901030),(1799,2914801757321091604502),(1800,1085496717980688557),(1804,10551929466762301792281),(1805,1121530462130839705),(1807,8855256872091256086551),(1812,1657386792527716417),(1821,1121528813870317752),(1824,614091105273031192835504939157),(1829,86322065752142),(1838,824242854582894622),(1840,13872496536164938293303),(1842,13097638688034136662050),(1846,1121530463137374361),(1847,75263491412736369298186390),(1849,1080962878159519856),(1856,13208386729564038815799),(1858,1080992565912535083),(1862,10200817695),(1863,1245217),(1870,138548934844494),(1871,1135039057962598493),(1878,1135035761441079339),(1883,963872585039945786),(1885,126449676247070)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2561561 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2f42005cc8b047d 0x1d7c73980c3876a 0x46e0518bc918ba 0x355a0c7c88d09ad) (w 0x30fc62e81810186 0x30e293818f1792 0xf5a12bcbf70235 0x135c2b683af00ca)) (q (w 0xf8c1fc83eb04ae 0x8ac3dd425797c2 0x4240968bbb151a 0x252c0a38145016a) (w 0x20420786e11366 0xc04a825716e6 0x46c23f8a048103 0x149c0c780c31562))) (q (q (w 0x20600180810a4a 0x45c02f816d1911 0x28c534800b0ebe 0x13f41f183f907d6) (w 0x149427084cd15c6 0xfc4b6405f8006 0x33840b6804f0092 0x1d7c1d881170932)) (q (w 0x114c283403f9d0a 0x117c159819908de 0x8ac39682630d5a 0x2b8c534800b007e) (w 0x2dcc20d800309c2 0x13f4284852500be 0xc0038081099a 0xfe05587f08017)))) (q (q (q (w 0x18c4196816d0039 0x7627080650aee 0x39ca024c47d0a05 0xf8c1fc83eb003a) (w 0x13fc22782a8803b 0x2f84024801d16e6 0x2042668ae30016 0x2e003800309fa)) (q (w 0x766708e9f0261 0x1a14365860b03fd 0x4f40848bc9028a 0x7408b875113d2) (w 0x274c18585250a6e 0x1262024c4fb09d2 0x61c02fc3b5146e 0x126051804914d2))) (q (q (w 0x163c46b81f90ed1 0xfac032c22b160e 0xc28480490103 0x1d7c5b8801c8093) (w 0x14dc1f5801d8146 0x14dc00e40ab8f6a 0x1bcc38d401d8f6a 0xe141de83ad0856)) (q (w 0xf7c1ee892b0982 0x61c38187310082 0x281426d841b03f2 0x2ac00e822b00ca) (w 0x1c04a80490f6a 0xfa00ec5370016 0x232c41d8ce11d3e 0x12653489e8807f))))) (q (q (q (q (w 0x122055c0b70585 0x1494266803f022e 0x1c005801d0006 0x2542848081012a) (w 0x24240ad403f8016 0x2ac1128221028e 0x1f3c1858041145a 0x232c74288f10092)) (q (w 0x133427482931076 0x1c0c5b583de8093 0x8ac03284db03f2 0x1334119804907d6) (w 0xc005801d007e 0x1812005c007012a 0x59416c84e716e2 0x2d407c88fb0f9e))) (q (q (w 0x30cc25a812d1c32 0x1c044e08a450dae 0xd434b89b30f52 0x2f5400380950006) (w 0xec4270401d8016 0x22b424c8bad01aa 0x12d201fc1090146 0x18e407086790886)) (q (w 0x2f5430b803f07d6 0xfe01a8a450ec2 0x1abc066892f0515 0x20ec46588f111e6) (w 0xea41e385408093 0xc2c173867f11d6 0x323c070846108ca 0xfc02486391206)))) (q (q (q (w 0x29143b087250dae 0x7401a8bd5021e 0xc00581850e9e 0x35fa005c007012a) (w 0x30c0c7849b18ba 0x19b45b0401d8a4e 0x1e146bf8d7b0ada 0x2f841da849917a2)) (q (w 0x30fc13b8c86807f 0xfc57182088093 0x2f8402486c3076a 0x22ac04e801d0f6a) (w 0x18c42bb8d7e803b 0x22ac27085d5158e 0x13345a884cd15c6 0x76455801d013a))) (q (q (w 0x2fcc2a28ae31afd 0x2b342f380a11572 0x22c452d862f0c62 0x240c181830b15ae) (w 0x22ac00e8a450dae 0x25400180070016 0x2b646f58b72800f 0x2e20c8b850136)) (q (w 0x2c03b8a0513d1 0xc0148419162a 0xa3c20a82a6803b 0x61c0d787b1171a) (w 0xed42a582871542 0x25dc5728209075e 0x378a01fc4cf15c6 0x50c2d98c3b05b2)))))) (q (q (q (q (q (w 0x9fc2758ae9051e 0x12601f851f0596 0x1245d4814317b5 0x3ca024c03f0596) (w 0x49c3c382b1009e 0xb6450580a50932 0x1cac11f8691079a 0x83c27086330912)) (q (w 0x316401f89e309d6 0xc143845f0bb2 0x13c1ab8578809f 0x13e001803f0bb2) (w 0x1a5a040c11f1081 0x8ac03284db03f2 0xfc149813707d6 0x740018049009e))) (q (q (w 0x392a00ec095000e 0x13e20c8bf9162a 0x2dfc6ef821f08e5 0xc2c59c828f098a) (w 0x29c41678bda80cb 0x13c03283571752 0x2c2c0ef8e9d09d6 0xfc45482cb1162)) (q (w 0x2f842848598809f 0x278c6bf83030aaa 0x176462c820f04ca 0x19410288b080cb) (w 0x228c413804f1156 0x1c01f801d1152 0x1e00185f5012a 0x16c429e8273129d)))) (q (q (q (w 0x126420283a70b56 0x362443989f5092e 0x20742bf88b704f6 0x7630b8795141a) (w 0x339c0668a550055 0x88400e80350502 0x2243d1821f044a 0x1ec3728a1f0212)) (q (w 0x20744368bd5096a 0x21c43d487010d2e 0x135c53b828e803b 0x13e2698b7b116e) (w 0xf842e6836f139d 0x10141d385ab0b62 0x27d408c84970932 0x424044804f10e6))) (q (q (w 0x20741498bd5096a 0x1e5450687a90e02 0x2722032c87110f6 0x6ec2638b0f096e) (w 0x1a5460a87470b8a 0x117c2308eb708ca 0x19401a828106d6 0x1d3c00e887b0d5e)) (q (w 0x1c943c4870114ce 0x29143d48795030a 0x17d4436881d10e2 0x29ea00ec0030afe) (w 0xd4c2544065973e 0x117c39085851a62 0x6c22d865901ae 0x12641d383e106c6))))) (q (q (q (q (w 0x2d4112822106ea 0x42408781150226 0x287c36b87011366 0x1a5c5ea84b5029a) (w 0xa4c2208a450f52 0x28a204ac617003a 0xe9c20488db034e 0x5e4328869d0932)) (q (w 0x45408980cd044a 0x53453389b30212 0x1e5434b8bd5096a 0xa4c0328095006a) (w 0x2bf204ac01d09a6 0x11f453b409b881e 0x42410f83988143 0x26c1478bd5029a))) (q (q (w 0x25400e80030142 0xa2c47140a5800e 0xac14040ab9186 0x2ae0ed80aa816f) (w 0x287c08481150cb6 0x2704533817917aa 0x29143d487950e4a 0x7404a80a5006a)) (q (w 0x21c46e401d800e 0x1f3c05d8584812b 0x8ac11282211196 0x2f5425a8375029a) (w 0x1a5c36b89b3072a 0x740398003148a 0x3e447940a5800e 0x2da061c7a90e02)))) (q (q (q (w 0x30c066892f1196 0x270450f88f3028a 0x230c04a40b78f52 0x1e545338179016e) (w 0x7403980a5006a 0x276c26b401d800e 0x91c128407382d2 0xc2c454876f1452)) (q (w 0x42403988b1009e 0x5340a2821f0442 0x26cc3d489c110d2 0x229c03d87a70d2e) (w 0x13e41380031146 0x9ec672852b0b3d 0xbac73788a903ae 0xc1416c816b127a))) (q (q (w 0x1d43e2826d048e 0x33405f821f19be 0x23cc0a68145016a 0x26cc3d489c110d2) (w 0x1ec3d386970cca 0xd441380031146 0x291436b84d3009e 0x76003801d0dbe)) (q (w 0x30c0a28b33162d 0x13e3d487011382 0x29c45ce83cd18c5 0x134456e8c3d02fe) (w 0xfb43d189ef0492 0x28145b9887507c6 0x1ce20c80e313d6 0x1d62048b3317a9))))))) (q (q (q (q (q (q (w 0x1ce4388073006a 0x10642ec84e30c59 0x9243c780b2812b 0xc2c75640a587c6) (w 0x170c12082ed05e2 0x106404a80a509a2 0xd8c3048c3c814b 0x67408f813d08ba)) (q (w 0x1b2c37f86d7014a 0x51434286891212 0x28145b98bf90212 0x2fc2052c0730832) (w 0xcac294841d05ae 0x134427589c5183a 0x13c2ec85bf0c5e 0x3340bc892f0156))) (q (q (w 0x287c3928a670212 0x29143ca8bd5096a 0xc03980a5006a 0x22a2027c01d000e) (w 0x18f40ef821f0492 0x242436586d705de 0x9ec0a288690d0a 0x2fe408483810f4e)) (q (w 0x21a404a88b10616 0x138c2ca40738c82 0x21a2052c4190bb2 0x22ac05288b1171e) (w 0x15ea039c00300e6 0x1394395848505ae 0x90c572815103de 0xc2df816909a2)))) (q (q (q (w 0x85432d8e0a814b 0x8840a981df03ba 0x22c4185879b044a 0xa4c2fa857f014a) (w 0x1a5c41388691146 0x1e5453387a91382 0x229c00e8073006a 0x1e0018007009e)) (q (w 0x1ba4039c30304c9 0x22ac04e88ab0006 0x740278869000e 0x4bc2668140800f) (w 0x1c19a401d8a3e 0x276292828e809f 0x115c22d840f15a1 0x2bea055c361014b))) (q (q (w 0x349c54d40b38bb6 0x2de5bd828f0a42 0x139a05fcc490a95 0x256c3ce40e19866) (w 0x73c1cd808481c7 0x140469a84990066 0x3232079ccfd1ba6 0x1c0436940f99622)) (q (w 0x44e62a81090f52 0x16c42d684290815 0x46e240845a822f 0x2f5408486d310a1) (w 0x217408fc7a90e02 0x91c186876e824f 0x4be2138938825b 0x48a098c52914c5))))) (q (q (q (q (w 0x1a8a09bc24b048a 0x1aa402281f50ca6 0x4f606280cb10ce 0x1892088c41b0221) (w 0x129c1888943177a 0x247a0a0ca450f12 0x60429941438636 0x54e007898a829b)) (q (w 0x18420adc529051d 0x278a0b2c52503aa 0x6cc321416d8aaa 0x379449b417988ce) (w 0x2d5c206418788ce 0x180426580c90852 0x1df46dc844b088e 0x1afc35c873f0e2a))) (q (q (w 0x8c3b3418f8d7a 0x16b20cec39f0ce2 0x1aa20d9c4df09b2 0x13c3ff41bb8456) (w 0x2a2c00b41cf90ca 0x76e2d086fa83ab 0x139c059815b0c29 0x29dc04d828e82b7)) (q (w 0x15a4417409b89ae 0x1f143d3815b0166 0x20bc098859e83df 0x26240bc413184f6) (w 0x7fe1958cf682f3 0x1aea0bcc1790fdd 0x33e20c3c467030e 0x53c2db82058062)))) (q (q (q (w 0x18f407a84c08413 0x3d636b87250f12 0x74c62981c7176d 0x71439141c7899e) (w 0x74e082828905c2 0x59627381650c29 0x73a119c52704d5 0x311c24941cf93f6)) (q (w 0x90e2738e1a847f 0x38ec62b82db0ab9 0x311c22b424789ce 0x291436b80fa8493) (w 0x9463ec88dc81f7 0x4ca12bc003144d 0xc5c43b413382ea 0x2a4210426b8aae))) (q (q (w 0x9de24b81390872 0x1ce039816d087d 0xad418b876110ed 0x8ac4db86e9148a) (w 0x22ec5cb416d97be 0xfc415c878913b2 0x26dc3748a4507ea 0x155c5ef822b1072)) (q (w 0xa061f883a284ff 0x200440880731009 0xa26233864480e7 0x1dbc60082410215) (w 0x18bc31583030aaa 0x1b344ed828f0bbe 0xa2e122831e8217 0xa2a14bcb830a39)))))) (q (q (q (q (q (w 0x181c14e81fb044a 0x7ee34b86c112be 0xa2e0ec82211299 0x7140b284d71141) (w 0x36142af8571054a 0x70e28f85010386 0xd0430383150801 0x1e545338a450dae)) (q (w 0xa9615c868a838b 0xa8418a82251461 0x1b5c1a08607053a 0xa9e34b86c1148a) (w 0x66c50c81bf1741 0xe1c56142a9857e 0x88463d89330e16 0xb0e54f86f88557))) (q (q (w 0x333a149c2930669 0x11520bdc18102f6 0x24020c0c4d7081e 0x9d413542c7892a) (w 0x3164103822e84d7 0xb642ec82650e1e 0x8be2378456840f 0x2e8213ac30b0be1)) (q (w 0x13c3fe42cb8332 0xd2167c293109a 0x2d422f836308b6 0x191c31c837f0186) (w 0x222c246887f1002 0xfac11581ea8187 0x30c0038811100a 0x186411a4007859e)))) (q (q (q (w 0x30e0018801000e 0x8ac2c88509012d 0x200431b899b0dfe 0xc30c8805012f) (w 0x30e00188110186 0x8d600f8abf10a5 0xdac02b84051501 0xa0c01e42cf82a6)) (q (w 0xb3c05a82b104d2 0x52c51b8051046a 0xb644c18901127e 0x134c14981fd1d1e) (w 0xe9c68d403d921e 0xf43ce81df07b6 0x27ec480890f00ba 0x322c429403d9306))) (q (q (w 0x940d48b5f0e46 0x9a427382b100c6 0x3740198951020a 0xb64480814b007a) (w 0xa4c00381fd1d1e 0x95462d40258186 0xa3c1588531009a 0x24c45df801f0072)) (q (w 0x3406c80a91cde 0x24040a580250012 0x1c0fe8e8f05b2 0xdfa00fc0c30526) (w 0x96003893f091a 0x1e742a785551c51 0x13dc0eb81df098a 0x24fc1b589fb043a))))) (q (q (q (q (w 0x44387403982a6 0x9045988ac08023 0x18dc37f89df074e 0x4742e1403d8616) (w 0x15c22f84050c2a 0xdac15880b500d2 0x27e2026c6370e7e 0x3a3c0a98011007a)) (q (w 0xc0c13289f88023 0x1e740ef876f19a2 0x66402682410022 0x944ef83a70072) (w 0x266c37f873f003e 0xb641b5863713fe 0x24fc74789fb1306 0xa4c00381fd02a6))) (q (q (w 0x25cc00340118186 0x5245998b78803f 0xa3a012c93f1002 0xb640a58e6f0102) (w 0x4414981fd01aa 0x240474780c30c4e 0x2dba01cc01f000e 0x14242c585550f0a)) (q (w 0x9467e85050456 0x243c01c80b5055e 0x18dc37f8a450ec2 0x3541be87a91382) (w 0x189c008829303fa 0x3c747801f0186 0x27c4864025800e 0x36416c800f0562)))) (q (q (q (w 0xe6747829303fa 0x6441058ab31809 0x13ec6d780830c1e 0x8740eb8cd90f26) (w 0xa3c03180390332 0x2a40358e6f0202 0x52c012800d01b2 0x18dc4cd82d91202)) (q (w 0x4414981fd01aa 0x3a3c00f80c30c4e 0x2544134400d800e 0x6bc06e80330562) (w 0xa4c0fe814b0012 0x77c0d585068013 0xdf4006879d099a 0x18dc4cd80d50012))) (q (q (w 0x240400f8011001e 0x3a3c16c862713f6 0x30c149800703fa 0xa4c01f81fc801b) (w 0x14142848b2c804b 0x26cc3b0821d0332 0x27e449f87550e9a 0x1c4fd879d03be)) (q (w 0x25dc040890e8073 0xdf401c8dad098a 0x240414981fd001e 0x1c3ce89f913f6) (w 0x1da433282f0807b 0x87c24c858b0212 0x331428488530a5a 0x27ec007814b15d2)))))))) (q (q (q (q (q (q (q (w 0x904019890100c6 0x3a3c16c80dd0562 0xfe14981fd035e 0x300430784f90071) (w 0xb644fd84c5039a 0x155c14981fd1d1e 0x1c4fc86270f3a 0xf40d780dd007e)) (q (w 0x943ce81df0aae 0x27e406a80b3051e 0x27ec16c800d040e 0xa4c0fe8e8f1202) (w 0x1c06186270022 0x15246184007803e 0x363cd8c710616 0x15545fe8a85105d))) (q (q (w 0x1941798c7f19ee 0x1ffc269800d102e 0x34a440088090ff2 0x4c01980dd12a2) (w 0x26fc3a782930ffa 0x2af452286d7030a 0x205400387a9130e 0xd2008c003100a)) (q (w 0xf8c13d8b911716 0xf3c720401f800e 0x33dc0138bfd006e 0x4400f8239010a) (w 0x3744a88d2914ba 0x205400380130066 0x4614980030ffa 0x2d3c01d8bcd020d)))) (q (q (q (w 0x285416880ad0a42 0x29ec5d784cd19ee 0x1c14987fd122e 0xcb40ff401f8006) (w 0x2af40068817003e 0x29144c386d70f12 0x1fe43ff88150f52 0x245c40288011012)) (q (w 0xa4c00187fd0022 0x9d440b400d800e 0x200440487ff0526 0x1bc085401f8006) (w 0x61431b874f1336 0x1ffc02581df000e 0x3402581df003e 0x3600180110ffe))) (q (q (w 0x181c10f82fb01b5 0x34008caab102a 0x360018801000e 0x1c006816b0021) (w 0x1f2006c0031002 0xb24183847108d6 0x287c148883f058a 0x20243fc881504be)) (q (w 0x1e7c40283ed0452 0x3400188010ffe 0x24e41f28538801b 0x197455e89c7170e) (w 0x261c16282c90442 0x20543d4895f0522 0x200418488090ff2 0x1f5c00188050ffe))))) (q (q (q (q (w 0x2e9a006c003001a 0x864204833b008e 0x34c339800503ba 0x1c544d98a41011a) (w 0xa4c3d4869700d2 0x4c233801502a6 0x1ffc14987fd102a 0x54c40288010ff2)) (q (w 0x3ac001880d001a 0x84a008c00d1d1e 0xcfc28484cd043e 0x1c4008a19030e) (w 0x20542338a450dae 0xb2c67e40138006 0x3c3ce84cd03be 0x34dc26280f6802b))) (q (q (w 0x15842aa81f30402 0x27e412b81d10c46 0x2400a8537058e 0xacc19e82c50592) (w 0x1ffc40a857f0026 0x54c40088090ff2 0x1a5c3328a450f12 0x25cc48b8901001e)) (q (w 0x1c14980030ffa 0x540d785008013 0x28640c38509099a 0x1c004833b0672) (w 0xa4c3fe88010ffe 0xc40a815308ce 0x88411289648013 0x2b845b68273011e)))) (q (q (q (w 0xcec10c40138ede 0x1a5c4d989370026 0xcf44ae401383be 0x119c004804b0026) (w 0x20243ff88150526 0x1a5c4d981531002 0x3a3c008800d0006 0xb41174003801a)) (q (w 0x2616c8481047a 0xac377812f1481 0xd45f4865b07d2 0x1bfc38a81150012) (w 0x2f5450f80b51296 0x12d434b86370f52 0x21fc4268887000e 0x13c43288211106))) (q (q (w 0x16aa006c0030526 0x2244218806514f2 0x134c25483e90122 0x1c6449d89391396) (w 0x24bc3b685fb17f2 0x42408a810f1386 0x61450f89870176 0x1c3d4864717aa)) (q (w 0x21fc441882110ca 0x46027800d0f82 0x221c00884690069 0x34027887f0f82) (w 0x1dbc137894e801b 0x2d242a180190752 0x20a463f81df00f2 0x57c03281f3101e)))))) (q (q (q (q (q (w 0x17d4003857f0c2e 0x200440487f90ffe 0x6143a7880d100a 0x4626986370e7e) (w 0x263db8d730011 0x1e6c31f82210d9d 0x205c00880948027 0x59c4c386d70026)) (q (w 0x1fe43ff87a9148a 0x2440288011012 0xc00682930ffa 0x39747374009800e) (w 0x139c53b828f16e2 0x4e31f82b31866 0x1dbc12e81e30499 0x4c4078829025a))) (q (q (w 0x5043db87d702d6 0x88411282b30d9e 0x205c185879b0c7e 0x1fe43ff80070022) (w 0xa4c3fe88011012 0x1d3c52287250dae 0x3aec255879f030a 0x201400186370dfe)) (q (w 0x340048035101a 0x1c107815e8023 0x29c27a40138006 0x18fc357821508c2) (w 0x205c3cd827504b2 0x15fc14980110026 0x200440487ff000e 0xd475d880d100a)))) (q (q (q (w 0x1cfc52287250dae 0x2600680090c6e 0x24ec1bf84430069 0x21fc1f68647032e) (w 0x24003801d0f4a 0xab401a400d8006 0x27044c3888904f2 0x58450f8109022a)) (q (w 0x20840038bd50f52 0xa4c426887f1106 0x1abc23640119122 0x73c00680108027) (w 0x3602780030012 0x21fc426800b0091 0x1c149800d009e 0x3372005c0090006))) (q (q (w 0x36003815f13e6 0x1c00680fb102d 0x20043ff80030012 0x37a430f400d8016) (w 0x147c0af89d519ba 0x2a9c275827a8023 0xc2c609879f1a52 0x22540ef8011102e)) (q (w 0x2004006804b0d56 0x2400587fd0ffe 0x2600180070526 0x300410f859b09e1) (w 0x1c3ce80e3098e 0x346c614400b93f6 0x2fa41d383e30016 0x24044c18ce706d6))))) (q (q (q (q (w 0x1d3c3d4870109a6 0x26cc31b873f030a 0x2449f81530d2e 0x2b4031813e8017) (w 0x38ec62d84e701e2 0x52c747890105b2 0x147c149800903fa 0xc003800b003a)) (q (w 0x1e5c08e8bc28017 0x1aa006c3fd1506 0x29740418d1b0066 0xe9c00680e3043e) (w 0x26cc37f873f19ce 0x260c1b586970c6e 0x18c4fd893f02a6 0x3a3c16c815b07fa))) (q (q (w 0xa4c0fe814b1202 0x244b980070016 0x245c2ae400d8006 0x3a3c006889500c2) (w 0x7f44b9800b1202 0xa4c00180090296 0xb143b84003800e 0x261718002800f)) (q (w 0x23ac4688a2b18c1 0x29143be885b11d2 0x3619180028017 0xa00ac3210005) (w 0x7b4001401983d2 0x960928002803f 0xa013c1210005 0xc04001402d85f2)))) (q (q (q (w 0xd619480028067 0x94a01bc00903c9 0x2412740398012 0xf619980028077) (w 0xa01fc2fd0005 0xbd4001404985fe 0x13617b80028097 0xa027c3270005)) (q (w 0x2e240014051864a 0x1965f3800280af 0xa034cbe30005 0x2d14001406b97ca) (w 0x1e60048b7480df 0xa03ec9990005 0x302c001408184b6 0x216004831e8107))) (q (q (w 0xa047c0090cf5 0x5c400140959856 0x29e6b48002813f 0xa05dc9d70005) (w 0x260400140c38462 0x356004865681a7 0xa06cce110005 0x2c7400140dd9346)) (q (w 0x3c600489ce81c7 0xa07bc2c10005 0x40c00140fb82de 0x3b607680028203) (w 0x28f2001c28d0005 0x2409e41038012 0x41e0048a46820b 0xa9a085c00903f5))))))) (q (q (q (q (q (q (w 0x29ac2d840098012 0x236062808b011a 0x9845a08a090be5 0x2304249410f8832) (w 0x1dc087411580a6 0x357c2d540778832 0x2382087ca6b10c6 0x2da4400411d9ada)) (q (w 0x16c44341218ffa 0x16e447884d10fe 0x22bc43f86d50511 0x4b60908814824b) (w 0x200440b8a9d0fad 0xd02097c815131e 0x9c480413d9342 0x1b5c2c7834a827f))) (q (q (w 0x506344890913fe 0x197c14e8a4f0dc5 0x104441a41498f2a 0x2004337884c82c3) (w 0x222a0b7c0170f92 0x280c6cf41718822 0x29820cbc81114a2 0x20d431b899b0446)) (q (w 0x4140a241a983ae 0x191c443884d020b 0x14dc0b081750822 0x6ae3d489c10326) (w 0x2222082c10511e5 0x221c447884d093a 0x4cc3308086835f 0x1d840d781cd8456)))) (q (q (q (w 0x18dc39f899b148a 0x6ac0b8c19302e2 0x23642d388b2835f 0x33c0d1850b0546) (w 0x1df44008887111e 0x73e3ca865f148a 0x73c0ae81bb1019 0x24020e7c1fd02a6)) (q (w 0x125c4ee8033006a 0x279a0e8c1a9035e 0x221c44781a30f92 0x197c0cb86370e7e) (w 0x90401941dd8f2a 0x1b8c0f1c30303bf 0x6ec47082bd059a 0x8ac0fe8153019e))) (q (q (w 0x7944fe888083cb 0x54c0fe819703ba 0x1df432f81af001e 0x6a40e88a450f2a) (w 0x6be29b81048353 0x208440087a91382 0x5a0e8c84d110e 0x2f406787c10236)) (q (w 0x178c1b188f3016a 0x221c42681a303a2 0x16208dc1a91002 0x198431b899b0266) (w 0x46c52287610456 0x203458287fc80b3 0x8ac31b899b00b2 0x1b1444e40598236))))) (q (q (q (q (w 0x255c3e780cf002e 0x75c00c8e7302aa 0x294442e88110352 0x46e02c8a8d1116) (w 0x1f3c31484e71525 0xcc08081550a9a 0x2a3405182670236 0x217440881a909a6)) (q (w 0x40602c888b14a2 0x23406583130245 0x181c4f0895f044a 0xfdc145838f0216) (w 0x18dc3b6899b0e7e 0x40412888e5030a 0x217446e8a511116 0x16441d88cb1022))) (q (q (w 0x1660d485f50c2e 0x14dc44388210209 0x88a080c7a91382 0x402085c6371336) (w 0x266c5228761039a 0x21c426411b8c6e 0x46e08d811e82ab 0x68c0e6c22b0435)) (q (w 0x20343fe81d19002 0x46e31b899b0236 0x1964122870d022d 0x23406580cf0246) (w 0x129428781e111e6 0x22444448c8314f2 0x1cfc44388211106 0x9ac47141dd8c6e)))) (q (q (q (w 0x198437241e591b6 0x1a5c0ee822b0266 0x18dc4cd8a450ec2 0x47e0c2876d023e) (w 0x1dac55283d91009 0x20040d1882904ba 0x20343fe880f102e 0x29143a78761023e)) (q (w 0xa7208dc11b030a 0x6ba08fc245056a 0x7120d7c8111076 0x944472828b054a) (w 0x197c08f81af038b 0x1e544e0899b0e7e 0x294444587a90c6e 0x232c42e88dd11e2))) (q (q (w 0x17d402c811b1076 0xd413b40598352 0x52c747800f1202 0x75c25e80328237) (w 0x68c151824110ce 0x1e5432f84d3110e 0x7f40a9815d019e 0x6ee0dd88008353)) (q (w 0x189c0fe81a9101a 0xa8c1b881368353 0x68c252825d0a1e 0x220c44888891906) (w 0x54c067815d110e 0x197c31b873f03fa 0x3aec12e41378f2a 0x4dc406880f0346)))))) (q (q (q (q (q (w 0x7f40a9811b0352 0x17b202cc0590c4e 0x134c51d85670096 0x172c36d41e980b2) (w 0x2340658123048a 0x68c28983f711e6 0x213444188891906 0x1cfc4008887111e)) (q (w 0x7b63ca8a0d0c6e 0x1d142e585190bfd 0x19144d88a1d08e2 0x23429f8541008e) (w 0x17b447981450aaa 0x236c1818221042a 0x66c15e81c116d2 0x5cc6ca81a30342))) (q (q (w 0x1df436b87a91382 0x283431b8753148a 0x136c09141738f2a 0x234065822501ca) (w 0x270447986a9020a 0x197c08f8a0d0f52 0x219c0d0c1750f2a 0x7fe091821c83f7)) (q (w 0x6d4150824b0196 0x236c46282bd12ce 0x47c0fd88c311c2 0x266c2bf814f02e6) (w 0x5ce3ca865f0c6e 0xc0c14880070681 0x6342aa83bf0bda 0x291436b861718d6)))) (q (q (q (w 0x80610a81f8800f 0x172c35981030b59 0xdac091800501ae 0x23cc428808d0036) (w 0x1e545068a450dae 0x13dc42d81e11032 0x215410084f30a26 0x18dc39f8a6b0d2e)) (q (w 0x218442d800710b2 0x5cc40c885914d6 0x40e0eb81de81af 0x68c003829d0606) (w 0x203c4c781951052 0x1fe440687fd102a 0x1e5432f81ed01ae 0x244a003c05903d2))) (q (q (w 0x130c41a88bf043e 0x159c0af81d70662 0x35e06c8a3b16f6 0x78470289b10e89) (w 0x33e41fb81b511e6 0x222453c81a3029e 0x2004443884d1042 0x5ce31b873f0afe)) (q (w 0x8f20efc1a303f5 0x33c3e5801705ba 0x7a645384b514da 0x53c0ef8201918a) (w 0xefc3268dec83bf 0x874635818d034a 0xd7a0c6c6371336 0x85412e8e0506de))))) (q (q (q (q (w 0x4641128221031a 0x2f5425a88bf0112 0x10c535885b02d2 0x15fc0ef881910b2) (w 0x18dc39f85f50c2e 0x1ff40a78d6a82d3 0x17d406b817302d2 0x1e02c84d3000e)) (q (w 0x1ea44e083750209 0xca06bc6371336 0x1a3c67c859701de 0x41629b80d681df) (w 0x17fc0b4c38d0585 0xaf40e081b514b2 0x238c44388c50b8e 0x41441988c311c2))) (q (q (w 0x15fc52286d70efa 0x134c02c80d9000e 0x17fc0b4860082e7 0xaf436b877d0382) (w 0x6360eb886682d3 0x259c0dac2410066 0x257c3ca83030cbe 0x20544c788010346)) (q (w 0x1b520b9c173101a 0x13bc02385ff07c2 0x218442a894909da 0x874022803683bf) (w 0xec2d681df008b 0x88463a86a10d62 0x23cc0a281f90112 0x213442a88190a6e)))) (q (q (q (w 0x1ea438089c10d2e 0x18dc4cd8a450efa 0x31c401dc795141a 0x21846af8a450dae) (w 0x21643fe8863109a 0xa720b9c00702e6 0x60a0efc245056e 0x3a04329819f09b6)) (q (w 0x32c0f081d9098e 0xdd443380d7011a 0x18dc39f899b11e6 0x197c0d181df141a) (w 0x19642f541838f2a 0x23406581bf03c2 0x283447986a910ce 0x1cfc0d184f30f2a))) (q (q (w 0x47447482078c6e 0x4762bf81831086 0x14643a287070815 0x17fc4a28425071a) (w 0x66c14c829b14b2 0x82e2e38a450efa 0x48c15f81bf0bfd 0x82c0ef821b043a)) (q (w 0x30d404680cb0417 0x1df43d489c111e6 0x197c31b899b148a 0x236c4618795141a) (w 0x47447088e30b8e 0x136c2ff411d8afe 0x48c1b78804841f 0x16b40ef824b10ce))))))))) (q (q (q (q (q (q (q (q (w 0x20a40d1819f144a 0x20345138815101e 0x18dc39f811d1012 0x4763ca8a0d0cbe) (w 0x1e2c31183c70121 0x24604980f104e2 0x2440d2801b04b9 0x270447981450232)) (q (w 0x28342d687890f52 0x18dc39f85110f2a 0x357c42d8a450efa 0x43c4318a6b10c2) (w 0x206442a88590ffa 0x5cc3ca8a0d023a 0x802048c00700b2 0x16404880d9020a))) (q (q (w 0xf74402409389a6 0x22142a983e3074e 0x1aa4433821f03ae 0x24c3d48701101a) (w 0x24e02c809109a6 0xdd406b84c7040d 0x15fc06bc6371336 0x21f2087c5f501e3)) (q (w 0x257c3d6830316b6 0x14241598c8300f6 0x115c628860d0c22 0x2f400b87cb0902) (w 0x23cc61a88c5016a 0x1cfc3d489c103d2 0x43c46188330c6e 0x6fc0ec8296821f)))) (q (q (q (w 0x30b40b9c6a910ce 0x20a47408a25070e 0x2024406880f102e 0x1cfc506810f0ff2) (w 0x15fc04986370f2a 0x16404885f5000e 0xd9c00d83368127 0x87c2cf83e306fe)) (q (w 0x23cc0a2808903f2 0x261c38089c10d2e 0x206442a884d0f52 0x15fc06c8c2f10a2) (w 0xd04426410f8ffa 0x17342d6807904e2 0x1b5c42a81f31292 0x1acc3ca8a0d148a))) (q (q (w 0x1e640c81a5000a 0x258c10f86e51099 0x69642a88190eee 0xe1c0df865912dd) (w 0x974072821b0036 0x39403c81a481cb 0x23cc0a2808d0232 0x218c40c85f50afe)) (q (w 0x266c3d489c10d2e 0x21643ca8a0d0c6e 0x218c087885b14d6 0x24404988590ffa) (w 0x1e02c84d3000e 0x6f40fa8883046d 0x1b43548867067a 0xa84036c57f12e6))))) (q (q (q (q (w 0x197c151824502ee 0x68c0a980cf0f2a 0x260c02c800703fa 0x263c0c34079800e) (w 0x1622048c153102a 0x25cc4808e8f09ce 0x36467b809116f6 0x48c1fb409189a6)) (q (w 0x67c4c782a10192 0x18dc39f880903be 0x9741b887950cbe 0x12c440240938346) (w 0x203404880c9901e 0x1c0a981fd00f2 0x1ac0d5400780b2 0x6446a34059800e))) (q (q (w 0x246085810080f3 0x23743d489c1035d 0x16403c81d70122 0x204202cc00709a6) (w 0x16403cc80d03a2 0x217202cc6371336 0x206442a87fd02aa 0x150202cc0590123)) (q (w 0x2b1c0b840e59756 0x21c0ee4101801a 0x136c0ba8795141a 0x42e31b873f1d02) (w 0x584085818311dd 0x68410b400b8016 0x283431b899b03ba 0x222a085c1a30f2a)))) (q (q (q (w 0x20ec46588f1038a 0x40400585f50216 0x1cfc4cd826d0346 0x2b1c470400b8c6e) (w 0x254c15e830303ca 0x2374443822b0dd2 0x1d8436b800b1066 0x6ec408400b948a)) (q (w 0x164048800b101a 0x1e4431b400b800e 0x40653b85e880b3 0x221c40688bf114d) (w 0x31414d81168217 0x270438588f3186a 0x8743ca8a0d0f52 0x1b9c26486371336))) (q (q (w 0x9b40858c7b18ea 0x230c4198537000e 0x90a085c887101a 0x23ca080c4e70202) (w 0x336408087cb017a 0x1c269810b03ae 0x10ca085c80d0016 0x2c003810b0ace)) (q (w 0x42c5b488e08217 0x29140b4410f910e 0x238c2e3810f044a 0x230c419800b0afe) (w 0xc408588e1110e 0x414085c00b000e 0x319c0f18148820b 0x336408087b70576)))))) (q (q (q (q (q (w 0x2c003818d09a6 0x40608288010216 0x4bc4b380150369 0x4144008101102a) (w 0x291436b81a3000e 0xc408587950cbe 0x2132080c00b000e 0x1a5c3fe885503f2)) (q (w 0x26c2048016820b 0x25240238b7b10a2 0x11442c885509a6 0x14dc47981450112) (w 0x18dc4cd87a91382 0x213463a82210d42 0x2c003826d020a 0x4043fe88551032))) (q (q (w 0x1ff4136803a808b 0x1c02288631abe 0x1c018810110b2 0x66c30940318016) (w 0x86c47981d903c2 0x9b431b899b00b2 0xa7a01dc8c31066 0x43424087ed02d6)) (q (w 0x2f44d880170f96 0x23cc61a8145016a 0x11641987a91382 0x221c03d8c750f5a) (w 0x1c136811d0076 0x203446188330016 0x702080c03111b6 0x26c4470810d010a)))) (q (q (q (w 0x1eb44798145008a 0x1ec63a82250442 0x40430b803b110e 0x20cc461880d11b6) (w 0x1ea44e0800704da 0xee0188a450dae 0x88434540458d52 0x20244148801044a)) (q (w 0x17d402280f10ff2 0x15fc003826d023a 0xc431b873f0016 0x57a022c03b0346) (w 0x15fc0c885f501ae 0x92c00d8122810b 0x9744b382a107ee 0x20244078d6b13fa))) (q (q (w 0x2140f6822503f6 0xec0d180450d52 0x2c003826d0322 0x2e01887950cbe) (w 0x7840ec808d1291 0x266c02c821b11e6 0x9b43ca8a0d0c6e 0x216c3fe885910aa)) (q (w 0x252400d84f68077 0x51404681190ca6 0x1cfc3d489c111e6 0x31ec3ca8a0d0c6e) (w 0x216c01d884d0442 0x215442c87fd14d6 0x9b4018800b1032 0x1aa44c1400b800e))))) (q (q (q (q (w 0x1b2018c00b03fa 0xee6cf82a302ee 0x260c0d187950cbe 0x7f40a9826d019e) (w 0xa7a022c0070016 0x2b440a889909ce 0x13544808187002a 0x1e7c32f82a1016a)) (q (w 0x68c114833d0f2a 0x1c022880d1002 0x7f40a9800f0296 0xea00ac0310016) (w 0x54c06789830346 0x100201dc7950cbe 0x20040d1828b0126 0x2024406880f1052))) (q (q (w 0x266c39f803b0ff2 0x9b401880150c6e 0x2c0fe8153000e 0x6a400540158afe) (w 0xc6005811b002a 0x2a01dc9830015 0x189c0648031026e 0xc401d8153002a)) (q (w 0x65a018c00b03fa 0xc40068ac7039e 0x7f400a87950cbe 0x1e003800b02a6) (w 0x5a2005cbd50ff9 0x202c00340158b8e 0x5c04d812e8063 0x154c1d38409004e)))) (q (q (q (w 0x1c43381d719b2 0x201452286d709a6 0x113201dc031101a 0xec0054045826a) (w 0x1e201dc0070212 0xec31b899b0062 0x35aa01dc03b0122 0x73440880d90fde)) (q (w 0x291431b86d71336 0x1e63808d6e80db 0x20340d1806d1001 0xc601d84d30062) (w 0xc4003880b0ff9 0x92c00d86528063 0x5cc15e89670542 0x47c10d822b18f6))) (q (q (w 0x78434b86c11366 0x299c740838707ee 0x20040d1825d0f2a 0x20343fc8809101e) (w 0x2c01880071016 0x45a005c0070212 0x48c5bc82450a76 0x1c04441888b044e)) (q (w 0x33c3ca8a0d0f52 0x3140f080050e12 0x32c34b89b306ea 0x232c63d401b91e6) (w 0x194c00d822b023e 0x87410d81e11056 0x23cc06580c50d82 0x6e34b89b306ea))))))) (q (q (q (q (q (q (w 0x277467c804f0065 0xc6240845718ae 0x1c0443f86d31115 0x252c0a281090f52) (w 0x2864509403b8d2e 0x116c284845f0902 0x20ac3e7873d0a0a 0x6cc01d81f912a6)) (q (w 0x6c0cc829b0532 0x1ea43808a450dae 0x2f405a8795141a 0x1a5c4a581450212) (w 0x6e47980cf002e 0x239446380871111 0x1a5c4d983750036 0x32c457983ce8037))) (q (q (w 0x70c43f87c10e7a 0x1ea4380801b099a 0x252c0a28109017a 0x23cc06780170d2e) (w 0x13e2e9821a8077 0x287413680ef1a99 0x155429f8541008e 0xd0429183030c62)) (q (w 0x66414c82150a02 0x8941108109029e 0xd4c3848b76808f 0x48c0028a1d09be) (w 0x11c10e811f03c2 0xec0278221044a 0x1b5c266801b0386 0x1e5450686c1148a)))) (q (q (q (w 0x32c06281850e9e 0x252c0a289b306ea 0x1647980cf0d2e 0x23a410f80ff01b5) (w 0x291436b8a391456 0x6c26681c3000a 0x7641a240058016 0x1fe41158bdf0432)) (q (w 0x291400584e91002 0x204440786971366 0x6e0028805000a 0x14042918c2119ed) (w 0x1eda01dc4cd0332 0x92c09180c10156 0xc4c01d821d053a 0x26cc40485930fae))) (q (q (w 0x53c40786970d82 0xc0c6c18801044a 0xa244034047816a 0x1b340ca89fd008e) (w 0x13340e1812d043e 0x53c6b58b470f3e 0x144008a450dae 0xa82023c01b0016)) (q (w 0x1a5c36080470076 0x1b340ca830313fa 0x13340e1812d043e 0x53c6b58b470f3e) (w 0x144008a450dae 0x7aa002c01b0016 0x2044400822b0c32 0x1dc4072401b900a))))) (q (q (q (q (w 0x287c14482c50246 0x185c3e68017019a 0x206447980b50086 0x1a5c42a81f9044a) (w 0x514084808910a2 0x23cc3a789c10e02 0x218442681850f52 0x1ff4266800b0386)) (q (w 0x1ff4093800510b6 0x9f46b54005800a 0xee0028801029e 0x1b5c28489270161) (w 0x11e115895304c6 0x29200dc03b0035 0x353201dcaf30b46 0x87c6f98a7b001a))) (q (q (w 0x242436b87ef10ae 0xec05a814700db 0x30d2042c567029e 0x53c042801700da) (w 0x7c2a8406d8ace 0x23d40ac4085876a 0x2162b380850076 0x822044cdf30409)) (q (w 0x15441d383dd07c6 0x22410f821903ae 0x30d4344899b0dfe 0x1b443f8085002e) (w 0x159c0a7801b0016 0x12c3c9406d800a 0x17944918d71051e 0x2c0c00e862b1422)))) (q (q (q (w 0x159c03681c300e2 0x12e0058005029e 0x1f3c036ca8d0155 0x2f5400b822b0212) (w 0x2d405e80cf009e 0x1434b88f31366 0x216025801b0016 0x1b6084806d0f81)) (q (w 0x23cc5ea8a6d016a 0x14042887f0036 0x123432140898016 0x5c61a89090e4a) (w 0x6c042888f0112 0x235400b40898096 0xc400c8cf8811b 0x1f042408acf18ae))) (q (q (w 0x2f5453680b50212 0x315c500403191e6 0xe9c3e0806b00d2 0x25ac4c280fd08be) (w 0xc400b80cf091a 0x14042887f1116 0x224025801b0016 0x185452d809c8037)) (q (w 0x246c32582b30606 0x19405280b50063 0x12e426822b0086 0x59415983eb008d) (w 0x12c03280311b16 0x214442680430456 0x2fec06986308063 0xc442e85670386)))))) (q (q (q (q (q (w 0x6c3fe8043000a 0x10401b40318016 0x44432a814d0d42 0x10bc16281f712b2) (w 0x246c3258cc30372 0x19405280b51c1e 0xda023c22b0a6e 0x1a6c35081a70002)) (q (w 0x6e416281f70caa 0x383c48d864b1986 0x11c0be80168003 0x217411586e50e62) (w 0x213442a88190086 0x29ea01bc85110c2 0x410f857d009a 0x2d401d40018a6e))) (q (q (w 0x2582000c4e90002 0x16dc4b0403b9be6 0x1a400b864307c6 0x87c372873110c2) (w 0xdc03480010076 0x215440c87fd10a2 0x21840058005109a 0xeca000c01b0062)) (q (w 0x1b45ea4005803e 0x23447980b5017a 0x256402b875e8037 0x8ac05187cf0902) (w 0x23cc4d980bd009e 0x6c46a80170d2e 0x6e00d800a803f 0x4cc465801511dd)))) (q (q (q (w 0x26cc3f3822b044a 0x229434b8a45117e 0x13a400f801b0063 0x16b200fc0010016) (w 0x86c14a81d717fe 0x1ba42aa861b00b2 0x26cc0b6822b136e 0x20043ca8a0d0d2e)) (q (w 0x7c3fc88171022 0x7e005800109d2 0x33c00b84810491 0x29b447987c1016a) (w 0x2504142403790fe 0x26cc05a804f043e 0xdc046869711e6 0x87414d85b0806f))) (q (q (w 0x125c26281d7080a 0x1a5c4d98b7b1592 0x1f4a01dc795141a 0x117c3ea8a3314b2) (w 0x2d401d80a50156 0x171c10780148077 0x42401d4047857a 0x1ea405e89c1028a)) (q (w 0xde01b808d11e6 0x6a00ac2250029 0x7c000800b006e 0xdec0c0828e8037) (w 0x15c024872f1592 0x405082790186 0x151c01940378016 0x1f5c1208071004e))))) (q (q (q (q (w 0x2a743718303043e 0x1b8415d8c670c0e 0x91a01dc8010d2e 0x1f5c025c0951786) (w 0x1b8412f8a9d0f3e 0x136400851f0d2e 0x13415980e11c75 0x13201dc03b0f6e)) (q (w 0xec1ce804f01ce 0x200401b880706aa 0x205c34b89b3003e 0xde00d800b0002) (w 0x1fe440080150259 0x5640a8a451012 0x15fc00d8817006e 0x400584e9003e))) (q (q (w 0x23c404388908037 0xd8c1c9401f91ae 0x222c3e0848108b6 0x31d415a8a9c806f) (w 0xf841d589b1011e 0x1f3c240845b06c6 0x13c11588cb11ca 0x2f406280b506ea)) (q (w 0x1b8438080370196 0x30d400b801f028a 0x2d405e87a91382 0x1a5c4d9837511e6) (w 0x21fa00fc0010036 0x7c45188ab010e 0x7e34b89b306ea 0x2b405481f10005)))) (q (q (q (w 0xc740b581390276 0xb4c5a583030256 0x222444587c107de 0x1d844488109111e) (w 0x13a40188a450f12 0x27040a288f3017a 0x13a4018887f0f52 0x6c000800b003e)) (q (w 0x264c02089b08007 0x117c23589590e36 0x235c2748abd0c06 0x125c20d80bd0faa) (w 0x2d42bf80ab0772 0x2da411080bd0faa 0x1df43d48987057a 0xdd447b8891148a))) (q (q (w 0x42447986971366 0x7e3d489c1028a 0x222444185c70415 0x29143be86c1111e) (w 0x32c06286971366 0x1fd40b58a648063 0x1b844af8a9d0606 0xa640ff40378d2e)) (q (w 0xdc055403b856a 0x234c3e987b30076 0x2f406280b511d2 0x27040a281090196) (w 0x13c11282290f52 0x11c34b89b311e6 0x1df4274804f044a 0x26cc1ba88f3148a)))))))) (q (q (q (w 0x13a400f80310d2e 0x5c47987990afe 0x13343d489c1186a 0x58c10588ae803f) (w 0x7c45188a91162 0x23cc61a80c50196 0x26cc3d489c109d2 0x29143be86970d82)) (q (w 0xc26687990afe 0xe00d80010016 0x204447f816d1001 0x6c3fc800b09d2) (w 0x7e0018001102e 0x7c2bf87990029 0x6c266800b09d2 0xe0018001102e))) (q (q (w 0x1f7200ac46101e9 0x323c25383a7014e 0x218c398870316f2 0x213442a822b03f2) (w 0x206a00dc85110ba 0x29420d8569000a 0x160218457172a 0x7e1aa8dcd047d)) (q (w 0x26ec6388abd0419 0x1400f88611abe 0x261c370877d043e 0x1a5c52288bf016a) (w 0x10c27484b50f52 0x15fc42888631032 0x2c01b109a 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,139100435669024),(1,100063276097568),(2,623992812714949498424709611551),(3,126456052269171),(4,20771499876441781772478166434222194720),(5,126456051949600),(6,16980091061),(7,1761313),(8,9335174030110902599710),(9,123323420671525001648930841),(10,37635061093973893003368020397621988971997508681760),(11,14362787926),(12,15772000427),(13,9298239977119365201951),(14,9335174030110902853747),(16,945799354604838929),(17,1121515066619011186),(18,1269899),(19,1286299),(20,129208120172658),(21,1837523629521952844),(22,12685041819),(23,6825804264613263974432),(25,103366039781530),(26,16980091037),(28,1378164161628233746),(30,183),(31,1466523),(34,7261949482789720653150695157325846),(36,1400987),(37,616566986015765835068709478545),(40,12684992669),(41,968390482211733654),(42,1139543212648358002),(45,103372308198039330067316767),(47,15772434571),(48,616566985867926131068355354738),(51,68724845707293),(53,16980582581),(55,136904365744242),(57,9335174029553294376990),(58,463918595676831775),(59,76171477274748769992622194),(60,1932106369461837903),(61,3689641567411534815249),(62,1720477),(63,1035946122064060530),(64,139103388999794),(65,1204338),(70,963870379506663455),(72,131953609588768),(74,1085496714423672977),(75,1040393641698910238),(76,118209714733110),(79,1679499),(83,1654941),(87,76473450479701057130610752),(89,1121513417552896114),(91,72846451641951824230400114),(93,1720509),(95,9150643533480527052914),(105,139103456174248),(106,282280554021248159845097685010),(110,139104597336232),(113,16980541597),(116,4464621020429662339104),(118,131955824672880),(121,41210936219633878815527828817863450769),(123,16980517037),(124,12618266549144298905631),(125,15772262557),(129,103364428193835),(131,282280554353289553171869614098),(137,62127708823574),(138,9335020891779244720278),(141,139098556620833),(144,819721655856398366),(146,9335169494066018238496),(147,1080963969751187487),(148,118205150658591),(152,9187564045424397779089),(158,215421214094086426219935694879),(159,1269793),(160,710653753731583773532532113440),(161,2535598341431173753980246311804957),(163,157232310509590),(164,1035911480937472050),(166,9150666051473898553478),(167,139104395567159),(168,1139547610090717298),(169,704545),(171,11807051200049700929566),(173,9187564028380088311922),(175,1139547611097038878),(179,35736879628313),(180,4594123672187695309478365920875471600529719328),(183,8486466144287712608288),(188,42041724011791171932260833528505622560),(189,9187564043220945027206),(191,8634094155470375796850),(194,416),(196,74962293205176722878677106),(197,123323420671536547930693664),(199,423331371335540864638721484565448774582327),(201,1117024661197291550),(202,1116992767172804638),(206,9335174026807401980018),(211,10847144912192706764806),(213,9150666053678559313952),(216,626470506182407361891413753970),(219,1121523862712033394),(225,9335174030110903517366),(227,74962256311735307656568946),(229,5132063720828075593175625917538361),(233,614083548195174838264646516872),(234,972877585137418326),(237,7261719206000008070234621592002630),(243,72544035075516254988255254),(247,5050916749439382585730167891755024),(252,15975330763532558139423),(254,12214255649),(255,747748126183627401284810850310),(257,128654740119690),(264,569490201209445940768171884574),(278,35737819283481),(281,1121523315976618153),(306,139104932561010),(309,500916415729224516758209594190558925291554),(319,2535583484941518327436831996788768),(320,170161290326085189071523529513524093321250),(323,139104932790386),(324,9334597484685063290912),(325,11142315362309909176365),(327,14228750536),(328,35738154827808),(340,544983937114783785),(341,31240868792888314689201333667581379725222815866914),(353,20771459324013159049212607835098382370),(358,35738154893360),(367,5111783787106199814651092227203186),(381,136349643120670),(416,1441187618913452064),(419,30790016876566),(426,76171514199764864320847987),(447,5369356358),(459,15772303499),(463,9335174026811428511858),(466,116010691477590),(482,562998336295403549),(489,450647957437995390631431028768),(490,3209985700643714891807),(508,16107307089),(524,14430134386),(526,9335174021861143281778),(527,14161174642),(547,1540279456911474758),(577,76171477279255118197964914),(582,16106790976),(583,563012083009683516),(589,139103993348269),(598,4169378535256933785622),(601,176477790928928),(602,43432857034774),(608,193520221159456),(613,194621209395299),(614,15705333875),(615,129208120270962),(616,15705358563),(618,117659959230487),(626,9335174030109561127026),(627,136903761952921),(708,75264524574524632911257745),(722,8523368657785053610098),(732,124808731189362),(736,1099002567986659442),(748,139104933027954),(749,136905641074802),(763,112163609067634),(768,1693419988130136120),(771,35737886392352),(780,16106790942),(787,16107044897),(794,1382623778508455942),(795,424),(797,563013732679901276),(802,9334597485234819104800),(803,4295229462),(814,15089887040847405711394),(815,3449143),(821,76171514199766513923522731),(833,37783101309053562094321696),(843,432),(845,3186983),(851,3691274262),(853,129208119345182),(854,508963937866612774),(864,3547447),(871,479138343840552070405467397469908809023513),(872,1134992873239355453),(880,3547457),(884,62126769537056),(885,563012083009577008),(895,3481935),(904,3449175),(906,3514711),(910,98967926169768),(913,98967590600871),(915,616566985867709920896671514656),(927,3481959),(935,3416427),(946,138548934844480),(947,9335174016363585175666),(949,13577366650333239574593),(955,819754099772031030),(970,420),(971,9187537018878160076914),(972,76171514199766513923932342),(974,15704342561),(980,428),(996,126458199072832),(1000,9335174026812032729202),(1009,124259243802738),(1017,136904366006386),(1029,10402136095),(1042,4169360520860639100960),(1047,1085497266796888209),(1058,124259109585010),(1071,1292580925502464031),(1086,9298194926832661831741),(1090,75264524660114467851730974),(1097,15089887047994768236578),(1099,129206845006024),(1106,9150666024531299672096),(1118,1116992772810154000),(1119,6714970662938188447775),(1122,1035926881885814886),(1124,9150666024533648482336),(1130,47832447057951),(1139,139102516559986),(1145,2147737622),(1148,1585335794216992797),(1149,16107307057),(1151,1080992561818869790),(1152,1277985),(1153,1441214007528095776),(1154,136903627317395),(1155,2941249),(1156,3383583),(1159,80273610948641),(1164,2941215),(1165,2398328957551801262102),(1166,3449209),(1170,1058473471284658290),(1179,66528238829624),(1183,639009),(1185,68725382578205),(1195,189172077218226198),(1203,11437526296992653131814),(1204,2434154103344120398951144307089448),(1205,4169360520858424303638),(1209,1179681),(1214,1121514514984001650),(1215,292766963208470545),(1217,15435874337),(1219,3514721),(1223,100063678767134),(1227,1035927979517337616),(1229,3481903),(1230,292766964349452320),(1234,1292563332980850710),(1235,2066283055127843823638),(1236,1824026575273435208),(1238,4868347791147642144683789977378842),(1239,2066283061724913590294),(1241,3547439),(1242,29058531366),(1243,62126769504288),(1245,1117010367546597430),(1246,14295449714),(1256,194069171658822),(1266,103364428922913),(1270,216193674982449174),(1275,16643981345),(1276,16912449569),(1278,136351656124446),(1282,945818049456635935),(1292,66527433523256),(1298,1612345298024710199),(1303,1085494517749325969),(1313,1139534964968824946),(1314,413),(1320,1080990366620844071),(1324,563016481593032760),(1331,3449191),(1334,355814609279770649),(1337,1080990361923018823),(1338,1035927976699158551),(1341,139104396075196),(1347,129207113539698),(1348,139104060350578),(1349,118761685434482),(1351,1396172513092231190),(1355,12618608874393092939858),(1357,8671014676762847412338),(1358,11806479192865420607517),(1359,123617277192009961460531234),(1367,60150102410084754279964678472482504744),(1368,139103993348301),(1380,132506923409578),(1386,1139547609419292786),(1390,134155586953330),(1399,66526628208720),(1464,15771869323),(1465,945799907514777631),(1468,183626025787466),(1478,127008761258150),(1480,66526292607008),(1483,68725651472416),(1486,118761685311602),(1489,3800421136337516027952),(1490,481941790816591927),(1497,292764764185214993),(1500,139104597450957),(1509,1585335794150318160),(1527,1139547610761625714),(1532,14429667442),(1549,391856603189739542),(1554,13097638680886774136866),(1562,1288077325875019807),(1570,9187537010630480781426),(1578,2080587798),(1587,292766964819165209),(1590,116009685147786),(1592,11806479223652350337056),(1593,202317723697256),(1594,14315123796898967068706),(1597,14905419607257672720418),(1606,12617969311018801094687),(1627,26599578134329822517215302),(1651,1504258906229694538),(1659,98967590600734),(1660,98967590600768),(1680,13208337187767973437495),(1686,238046415151126),(1707,124806650757288),(1717,1139543208419590174),(1719,1504264404861640783),(1728,126456051646503),(1729,139104395829436),(1738,1117019163639873575),(1756,13208332681419566997559),(1765,29058531370),(1795,1396182408629731369),(1799,2914801757321091604502),(1807,8855256872091256086551),(1840,13872496536164938293303),(1842,13097638688034136662050),(1846,1121530463137374361),(1862,10200817695),(1863,1245217),(1870,138548934844494),(1885,126449676247070)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2561561 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x1b8445f8c711125 0x20640c5884d0d2e 0x261c3fe886110aa 0x214426687990f52) (w 0x2c002801b10c6 0x600080030ffa 0x26dc374876104d5 0xf40004003948a)) (q (w 0x1b3c54f83408003 0x1c940098221044a 0x69c0ff40058dae 0x2e1128c750d36) (w 0x44a009c13f0235 0x21fc0008153019e 0x7f4000862702ba 0x4c000401b8002))) (q (q (w 0x7e02584cc8027 0x147c1aa89011d1a 0x4c0008973001e 0x223c23380f88027) (w 0x315438a81090026 0x40a980cf0f52 0x4e00d800103fa 0x6e28f801f06a9)) (q (w 0x4e000815d0025 0x4c003813f0001 0x1440194013807a 0x4c04b40198032) (w 0x4c30c88051022 0x9c01e8006803f 0x7c00080079202 0x6e00e801a803f)))) (q (q (q (w 0x180440b85c501c5 0xf44c7401d94b2 0x6c40a8467003a 0x54c0078a450efa) (w 0x3a3c48089730026 0x4003801f0002 0x1e0e187988003 0x152009c36b0089)) (q (w 0xbec412401b8002 0x1e5c2928896803b 0x229200fc2331536 0x1aac3238031896a) (w 0x4c43d040378002 0x2b2201dc21f0452 0x10645fc80530092 0x10e46a88508083))) (q (q (w 0x181c004c2210011 0x21345368800808f 0x12e74787c110fe 0x1072026c0010251) (w 0x12d4021404f81ba 0x132021c01709aa 0x10e74780431d1e 0x4440a82fb0c89)) (q (w 0x1edc3fe82bb0002 0x1cc00e80ec809b 0x20147478001009a 0x1edc02587fd0576) (w 0x14116401d8086 0x20243fc8817148a 0x1edc15d8346800b 0x5241108106809b))))) (q (q (q (q (w 0x2e40b38c67045a 0x7440681a3009a 0x1fe47478001000a 0x1ff415d88051012) (w 0x7602187b70096 0x20440a782891ad5 0x7400b89b7000a 0x1edc40287fd0576)) (q (w 0xf4747804b0086 0x1ff40bc8814800b 0xfc473401d8ace 0x10e000828f0bee) (w 0x20243fc80090241 0x2fe2004c7fd0002 0x1204543404b8002 0x7c026c001000a))) (q (q (w 0x4267803d0fe6 0xa60008028803f 0x1464de803f1089 0x218442e80e910a1) (w 0x24941b18037019e 0x10c5c687230392 0x1aac24d8ab10102 0xa400b8001099e)) (q (w 0x217411583c48087 0x21343ee88631376 0x1aac0218037019e 0xde01480170002) (w 0x42678051016d 0x27b43568e1e80a7 0x74c0b588fb07f2 0x24940cc8c6d0a12)))) (q (q (q (w 0x5341478379171a 0x107c24c83b5075e 0x10c01b8483004e 0x2fc0288053038e) (w 0x133c00f8029002e 0x14000803d0d56 0x34c2b78bee8053 0x40118ad50ece)) (q (w 0x43e8839f000a 0x1d942564037800a 0x2464512404390fe 0x204453988dd186a) (w 0x1f941e288b080ab 0x15e021896b0456 0x1b5c1f586d11205 0x51c11589090282))) (q (q (w 0x246c15986150a12 0x12ca02cc0430456 0x1f5c0ab8619094e 0x399202cc059102e) (w 0xf544f684cb056a 0x20ec52888cb00aa 0x402c88111116 0x18641158ba280b3)) (q (w 0x2044034c80500cb 0x1b60678a751002 0x4240f380571359 0x117c27383af0932) (w 0x14dc002806d00b2 0xa401b804d002e 0x101450240578122 0x1d0202cc87f02de)))))) (q (q (q (q (q (w 0x26a4017406d80f2 0x132c28487370c2a 0x306c0368db91a42 0x200440b880d100a) (w 0x429b88f31012 0xa401b804d002e 0x29d40348800805f 0x5c014802f019e)) (q (w 0xad4612402f809a 0x383c4d384cb03ea 0x33c61a885f12ae 0x22ac52888cb00aa) (w 0x4408888b1076 0x13400b8537005e 0x15c07d84e70052 0x1542017c091000a))) (q (q (w 0x139c1e884990092 0x197c0224055800a 0x34b434387170e86 0x21fc44387c9186a) (w 0x5454e4057819e 0x1fb443e84a711f2 0x1c9400988c311c6 0x197c3888a670dae)) (q (w 0x51c35386871212 0x2b2200ac0cf1836 0x7bc0ad823b0e3a 0x25fc09e87a70566) (w 0x400a8d810da2 0x5c067800501d6 0x2544624015809a 0x2ecc1ea81a3132e)))) (q (q (q (w 0x3ec0ad82b305ba 0x5c06780050002 0x5c02b8015009a 0x27442604015809a) (w 0x267410f888507c6 0x140118319094e 0x125a02bc8050002 0xb7467b8019188a)) (q (w 0x1f5c01380fb02b6 0x205c40681a300ae 0x8c00a88011d76 0xbc01b80050002) (w 0xa401e804d002e 0x2a5c6e58716802b 0x167424b821f080a 0x2b2402a81d70092))) (q (q (w 0x117c2738569075e 0xf40268017000a 0x76c4838a9c8093 0x1405985db0566) (w 0xec45f40558002 0x843d0403b80aa 0x1ddc00c8095188a 0x9c07d815b05ba)) (q (w 0x218c1b5803b0fba 0x1ff4426885110b2 0x5c0248023002a 0xf401b802f009a) (w 0x5601480050002 0x6600a80290355 0x2e7406f847b0081 0x106403f83970312))))) (q (q (q (q (w 0x234010c0050002 0xbe01480150032 0x740d18047102d 0x202440089fd101a) (w 0x5c000802f0ff2 0xa400a80190042 0x8a441787a0803b 0x159c54488bf043e)) (q (w 0xf4c431402f8002 0x214442c836b005e 0x743fe884d1376 0xa40008021002e) (w 0x5601e8019002a 0x67200cc2bd1b29 0x243a00ec0050002 0x2dc40798083035a))) (q (q (w 0x3c0a58005004e 0x54480801d12e6 0x33e400d8001099e 0x4267849b0102) (w 0x12343e48cb68037 0x2bc20283a7127e 0x25cc007807d014e 0x744fb815308ce)) (q (w 0x6c00a80011202 0x1e0a00dc01502ba 0x68c2858e61136a 0x2004355880d0456) (w 0x27dc53d86270036 0x44808035003a 0x6e00a815303fa 0x3cc2418c6d03a5)))) (q (q (q (w 0x14013805f00a2 0x40e380bf099e 0x25cc480800f0296 0x14c00a801f0036) (w 0x1c4453380448037 0x35bc38186fd0d82 0x54c007893f0f92 0x6c0a980cf1306)) (q (w 0x33e2007c01503fa 0x1400085890046 0x3c31380950092 0x6c00a89731202) (w 0xe9c2628552801f 0x8746738db903ae 0x1c4c4d986ff0e7e 0x54c49f805b0e2e))) (q (q (w 0x3c00a81fd0346 0x57400a801b1306 0x194313400f802a 0x1aac406880102a6) (w 0x6e000801503fa 0x2542c4802319ed 0x3ec273893f0036 0x25cc0008901000a)) (q (w 0x170200dc00f002a 0x36e42e28405098a 0x1c445338601152e 0x9043ca8001123a) (w 0x24fc75d818f12ce 0x20340d188010a6e 0x27f40fe80010d56 0x54c00d89f708ce))))))) (q (q (q (q (q (q (w 0x3e01e800f002a 0x1ac2ec8e6d009d 0x2dca00ac0050002 0x123443f80cf074a) (w 0x5444580010086 0x17645dc84e68037 0x760028001050e 0x2414025802502f5)) (q (w 0x234000800512fa 0x12a00dc01b003f 0x33c3234021804e 0x6e00d8021002e) (w 0x42ec8add00b1 0x8e445800f09a2 0xe241f8842d0285 0x250c033863b091e))) (q (q (w 0x222c01188910eca 0x3c44485f50002 0x121427240238fc2 0x140a781510ece) (w 0x752012c00100de 0x23cc22f80b5019e 0x8c01288911286 0x3c26880010fc2)) (q (w 0x33c5fc80168047 0x8c01388f3004b 0x22c200dc0010036 0x22a43688e9d0d06) (w 0x420c80ed140a 0x125a011c08d002a 0x42dc8029807e 0x7e00f8022805f)))) (q (q (q (w 0x7e00f80210119 0x25f420c890502fd 0x234010c001000a 0x8200fc01f09a2) (w 0x7c00d402189a2 0xc431401b801e 0x17d442e80150456 0xe274885b1032)) (q (w 0x5625383190e4d 0x5ac030823b1aad 0x147c0db800705be 0x1e8200fc0050002) (w 0x543ee801f00f6 0x2064001801d10c6 0x992001c84d10aa 0x1d4428401d806a))) (q (q (w 0x5c001802390b2 0x3c000801b0132 0x6e00080728007 0x9fc40b40378006) (w 0x1fe440880370077 0x1ff440080011012 0xde0078003101e 0x56c335809f0405)) (q (w 0x181c18182b30066 0x14013802f0522 0x8a40008011000e 0x543eb801f0f3e) (w 0x401b8011102e 0x1e00780031002 0x1fe4408801b0075 0x203c40080011012))))) (q (q (q (q (w 0x53c0af4011801e 0x5c0158210802b 0x205c00088090042 0x19741dc87fd002a) (w 0xae415a828b02b6 0x18dc023899b0566 0x68c0088015102e 0x1ff44078007101a)) (q (w 0xc3fc88091002 0xe00780050002 0x420c8a0510fd 0x119c4b5887e800b) (w 0x223c0028017019e 0x232407640059116 0x33c01840078002 0xc0028007002e))) (q (q (w 0x10640144005824e 0x360c2d240078002 0x1c47380bb0362 0x492003c0010832) (w 0x1c00b80cf096a 0x72a008c0050006 0x3dc5178777001a 0xa2403d83e3117a)) (q (w 0x404c80171722 0x213442a8819000a 0x16008800310c2 0x4479880b0049) (w 0x31c400581f8801b 0x1b5c4cd80cd018e 0x291431b869711e6 0x21844318099002e)))) (q (q (q (w 0x206442a884d10b6 0xc0078001001a 0x51a002c00509d2 0xb408a400b934a) (w 0x2c006c0b5004a 0x68c12080010832 0x644d74011910e 0x43f182410016)) (q (w 0x1064006800f09a2 0x134400087e31486 0x290c3f18011001e 0x3c00184d10002) (w 0x8a005c08d000a 0x404c8017000a 0xda44d4400b8016 0x7e42028c7b088e))) (q (q (w 0x1b5c3ee8c7100fa 0x1a5c5cb89430e2a 0x21644dd87a9148a 0x2154426886110c6) (w 0x1dc00b88d51032 0x3c26880010016 0x2a3a002c003000a 0x1c545880d016a)) (q (w 0xa24322801708be 0x40c987950cbe 0x20544fe87fd1002 0x5a430d8aae800f) (w 0x68c10a82210e9e 0x61452289b70336 0x205c0048121032a 0x1ff440088090ff2)))))) (q (q (q (q (w 0x3c407881513fa 0xf40018005000e 0x16000801c8007 0xdfc5e581bf12d1) (w 0x123463986eb16f2 0x1d843928153127e 0x7c3138557148a 0x27e42fa89730f3a)) (q (w 0x240400286370dfe 0x24fa002c00f0006 0x33c00289830026 0x1e5453387110cbe) (w 0x574001815303fa 0x7448040058006 0x1daa003c0030002 0x240400f86270c32))) (q (q (w 0x29143b0880112e6 0x1e74002800713f2 0x24fa002c003001e 0x1e740028983174a) (w 0x3c001815303fa 0x17403183b6800b 0x3c01a80a713ca 0xc480802712e6)) (q (w 0x3234202807c800f 0x1c4400289f708ce 0x24040a981fd0f2a 0x145c14040098006) (w 0x189c47f822b0ed6 0x286440088090ff2 0x29143b0815308ce 0x40c154400b8f3a)))) (q (q (q (w 0x2bbc1c582c31c0e 0xaac16683030c3a 0x197c50c8001004e 0x17442e787950e22) (w 0x18d2006c467126e 0x22c01c81e101a2 0x66c70382a90542 0x463ca865f0002)) (q (w 0x2004404800d1201 0x1c4fc800b0afe 0x27dc00487f913fa 0x54c00781fd000a) (w 0x22c06a400b8006 0x68c14589670542 0x266c2e880110016 0x1e5431b89370cbe))) (q (w 0x27f4233800713f2 0x243fc88091002 0x40fe800513ee 0x3c001879d02a6) (w 0x7a 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [41, 49] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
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
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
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
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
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
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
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
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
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
  intro h7 h23 h48 h55 h59 h61 h79 h95 h96 h97 h103 h109 h110 h112
  have u7 := negOk (f:=f) (i:=7) (fun eq => h7 ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u87 := (R u23 Z1129 23)
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2561561 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z3966 u79 79) u96 96),(R u1 Z8 1),(R u1 Z8 1)⟩,(R u18 Z1094 18),(R (R Z2058 u103 103) u112 112),(R Z3094 u59 59)⟩,⟨⟨Z402,(R Z4068 u96 96),Z402,Z402⟩,(R u82 Z1319 82),Z2259,Z3456⟩,⟨Z614,(R Z1498 u125 125),(R (R Z2642 u119 119) u123 123),Z3686⟩,⟨(R u82 (R u65 Z866 65) 82),Z1799,Z2871,Z3861⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z3987 u96 96),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u23 Z1184 23),(R Z2114 u97 97),(R Z3198 u61 61)⟩,⟨⟨(R u65 Z450 65),(R Z4103 u103 103),(R u65 Z450 65),(R u65 Z450 65)⟩,(R (R Z1366 u31 31) u59 59),(R u48 Z2342 48),Z3517⟩,⟨(R u109 Z654 109),Z1532,Z2679,Z3749⟩,⟨(R u23 Z934 23),(R u98 Z1840 98),(R Z2911 u128 128),Z3901⟩⟩,⟨⟨⟨Z194,Z4012,Z194,Z194⟩,Z1235,Z2170,(R u63 Z3269 63)⟩,⟨⟨Z520,Z4123,Z520,Z520⟩,Z1404,(R u48 Z2459 48),Z3579⟩,⟨Z725,(R Z1629 u31 31),(R (R Z2724 u55 55) u61 61),Z3791⟩,⟨(R u18 Z985 18),(R u34 Z1916 34),(R Z2963 u125 125),(R Z3925 u96 96)⟩⟩,⟨⟨⟨Z287,Z4048,Z287,Z287⟩,Z1280,(R u48 Z2224 48),Z3335⟩,⟨⟨Z548,Z4156,Z548,Z548⟩,(R Z1442 u96 96),(R u98 (R u82 Z2577 82) 98),Z3619⟩,⟨(R u48 Z790 48),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2776,Z3826⟩,⟨(R u23 Z1039 23),(R (R Z1984 u7 7) u55 55),Z2998,(R Z3946 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3973 u79 79),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z1109 82),Z2080,Z3113⟩,⟨⟨(R u1 Z417 1),(R Z4074 u96 96),(R u1 Z417 1),(R u1 Z417 1)⟩,(R u82 Z1328 82),(R Z2271 u112 112),Z3464⟩,⟨Z618,Z1503,Z2647,Z3703⟩,⟨(R u82 Z903 82),(R u34 Z1810 34),(R Z2880 u55 55),Z3873⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z3994 u103 103),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u23 Z1190 23),(R u34 Z2125 34),Z3221⟩,⟨⟨Z486,(R Z4109 u103 103),Z486,Z486⟩,(R u95 Z1372 95),(R Z2354 u45 45),Z3540⟩,⟨Z671,Z1536,Z2690,Z3760⟩,⟨Z951,Z1855,Z2932,Z3907⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4016,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1248,(R Z2193 u59 59),(R u63 Z3273 63)⟩,⟨⟨Z528,Z4144,Z528,Z528⟩,Z1412,Z2511,Z3589⟩,⟨(R (R Z750 u7 7) u31 31),(R u34 (R u1 Z1666 1) 34),Z2736,Z3799⟩,⟨(R u82 Z1000 82),(R u34 Z1924 34),Z2968,Z3932⟩⟩,⟨⟨⟨(R Z296 u66 66),(R Z4053 u103 103),(R Z296 u66 66),(R Z296 u66 66)⟩,Z1286,(R u48 Z2230 48),Z3359⟩,⟨⟨(R Z564 u79 79),Z4160,(R Z564 u79 79),(R Z564 u79 79)⟩,Z1464,Z2594,Z3635⟩,⟨(R u48 Z797 48),Z1754,Z2782,Z3832⟩,⟨Z1058,(R u48 Z2016 48),Z3007,Z3953⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3977 u79 79),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z1121 82),Z2093,(R (R Z3120 u123 123) u128 128)⟩,⟨⟨(R u1 Z424 1),(R Z4078 u96 96),(R u1 Z424 1),(R u1 Z424 1)⟩,Z1337,(R u109 Z2320 109),Z3489⟩,⟨Z624,Z1510,Z2655,Z3719⟩,⟨(R u82 Z910 82),(R u98 Z1826 98),Z2897,Z3881⟩⟩,⟨⟨⟨(R Z165 u2 2),Z4003,(R Z165 u2 2),(R Z165 u2 2)⟩,Z1197,(R u34 Z2134 34),(R (R (R Z3227 u110 110) u125 125) u128 128)⟩,⟨⟨(R Z509 u66 66),(R Z4113 u103 103),(R Z509 u66 66),(R Z509 u66 66)⟩,(R Z1391 u123 123),(R u63 Z2399 63),Z3553⟩,⟨Z695,(R Z1552 u96 96),Z2696,Z3764⟩,⟨(R Z964 u87 87),(R u109 Z1887 109),(R (R Z2938 u59 59) u61 61),Z3915⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4038 u103 103),(R u65 Z232 65),(R u65 Z232 65)⟩,Z1259,Z2200,Z3319⟩,⟨⟨Z532,Z4148,Z532,Z532⟩,Z1423,(R Z2537 u97 97),Z3602⟩,⟨Z780,(R u34 Z1723 34),(R (R Z2750 u119 119) u125 125),Z3805⟩,⟨(R u82 Z1011 82),(R u98 Z1943 98),Z2978,Z3937⟩⟩,⟨⟨⟨(R Z378 u7 7),Z4059,(R Z378 u7 7),(R Z378 u7 7)⟩,(R u18 Z1293 18),(R u48 Z2240 48),Z3424⟩,⟨⟨Z594,Z4164,Z594,Z594⟩,(R (R Z1473 u31 31) u61 61),(R (R Z2615 u55 55) u59 59),Z3651⟩,⟨Z830,Z1766,Z2793,Z3839⟩,⟨(R Z1072 u87 87),(R u48 Z2025 48),Z3016,Z3957⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3983,(R u1 Z102 1),(R u1 Z102 1)⟩,(R (R (R u23 (R Z1153 u7 7) 23) u31 31) u55 55),(R u109 Z2102 109),Z3194⟩,⟨⟨(R u65 Z443 65),Z4091,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1349,(R (R (R (R u109 Z2326 109) u110 110) u111 111) u125 125),Z3496⟩,⟨Z650,Z1516,Z2670,Z3742⟩,⟨Z917,(R u98 Z1836 98),(R (R Z2907 u119 119) u128 128),Z3885⟩⟩,⟨⟨⟨Z184,Z4008,Z184,Z184⟩,Z1224,(R u98 Z2152 98),(R u63 Z3265 63)⟩,⟨⟨Z515,Z4119,Z515,Z515⟩,Z1399,(R u48 Z2448 48),Z3572⟩,⟨(R Z720 u110 110),Z1618,Z2707,Z3774⟩,⟨(R u18 Z972 18),Z1905,Z2958,Z3920⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4044,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1267,(R Z2220 u123 123),Z3325⟩,⟨⟨Z541,Z4152,Z541,Z541⟩,Z1430,(R u34 (R u18 Z2551 18) 34),Z3615⟩,⟨Z785,(R u98 Z1736 98),Z2761,Z3813⟩,⟨(R u23 Z1027 23),Z1959,Z2992,Z3941⟩⟩,⟨⟨⟨Z395,Z4063,Z395,Z395⟩,(R u18 Z1303 18),Z2252,Z3434⟩,⟨Z606,Z1479,Z2623,Z3670⟩,⟨(R u18 (R u1 Z840 1) 18),Z1782,Z2802,Z3849⟩,⟨(R u18 Z1083 18),(R u48 Z2031 48),Z3087,(R Z3961 u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z3967 u79 79),(R u1 Z9 1),(R u1 Z9 1)⟩,(R u82 Z1103 82),(R (R Z2059 u103 103) u112 112),(R Z3096 u59 59)⟩,⟨⟨Z403,(R Z4071 u96 96),Z403,Z403⟩,(R u82 Z1322 82),Z2265,Z3460⟩,⟨Z615,Z1500,(R Z2644 u123 123),Z3688⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z1800 34),Z2872,Z3864⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z3988 u96 96),(R u65 Z125 65),(R u65 Z125 65)⟩,(R u23 Z1186 23),Z2117,(R Z3199 u61 61)⟩,⟨⟨(R u65 Z452 65),(R Z4106 u103 103),(R u65 Z452 65),(R u65 Z452 65)⟩,(R (R Z1367 u31 31) u59 59),(R u48 Z2343 48),Z3524⟩,⟨(R u109 Z663 109),Z1533,Z2680,Z3756⟩,⟨(R u23 Z935 23),(R u98 Z1841 98),Z2912,Z3902⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4013,(R u1 Z199 1),(R u1 Z199 1)⟩,Z1236,Z2179,(R u63 (R u48 Z3270 48) 63)⟩,⟨⟨Z522,Z4141,Z522,Z522⟩,Z1406,(R u48 Z2460 48),Z3582⟩,⟨(R Z747 u31 31),(R Z1630 u31 31),(R (R Z2726 u55 55) u61 61),Z3792⟩,⟨(R u82 Z997 82),(R u34 Z1917 34),(R (R Z2964 u123 123) u125 125),Z3926⟩⟩,⟨⟨⟨Z288,Z4049,Z288,Z288⟩,Z1282,Z2226,Z3337⟩,⟨⟨Z554,Z4157,Z554,Z554⟩,Z1447,(R u98 (R u82 Z2583 82) 98),Z3620⟩,⟨Z791,Z1746,Z2778,Z3829⟩,⟨Z1043,Z2011,Z3001,Z3947⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3974 u79 79),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z1113 82),(R Z2086 u45 45),Z3117⟩,⟨⟨(R u1 Z420 1),(R Z4075 u96 96),(R u1 Z420 1),(R u1 Z420 1)⟩,(R u82 Z1329 82),(R Z2272 u112 112),Z3465⟩,⟨Z619,Z1504,Z2652,Z3704⟩,⟨(R u82 Z906 82),(R u34 Z1811 34),(R Z2881 u55 55),Z3874⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3995,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u23 Z1191 23),(R u34 Z2128 34),(R (R (R Z3224 u110 110) u125 125) u128 128)⟩,⟨⟨Z489,(R Z4110 u103 103),Z489,Z489⟩,Z1375,(R u63 (R u48 Z2388 48) 63),Z3542⟩,⟨Z681,Z1545,Z2691,Z3761⟩,⟨Z952,Z1868,(R (R Z2933 u59 59) u61 61),Z3910⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4034,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1251,(R Z2195 u59 59),(R u63 (R u48 Z3274 48) 63)⟩,⟨⟨Z529,Z4145,Z529,Z529⟩,Z1413,Z2512,Z3591⟩,⟨Z777,(R u34 (R u1 Z1668 1) 34),(R (R Z2747 u119 119) u125 125),Z3800⟩,⟨(R u82 Z1007 82),(R u98 Z1932 98),Z2969,Z3934⟩⟩,⟨⟨⟨(R (R (R Z352 u79 79) u87 87) u103 103),Z4054,(R (R (R Z352 u79 79) u87 87) u103 103),(R (R (R Z352 u79 79) u87 87) u103 103)⟩,Z1287,(R u48 Z2235 48),Z3372⟩,⟨⟨Z565,Z4161,Z565,Z565⟩,(R (R Z1469 u31 31) u61 61),Z2597,Z3637⟩,⟨Z814,Z1763,Z2783,Z3833⟩,⟨Z1059,(R u48 Z2019 48),Z3010,Z3954⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R Z3978 u79 79),(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z1126,Z2094,(R Z3121 u123 123)⟩,⟨⟨(R u1 Z426 1),(R Z4079 u103 103),(R u1 Z426 1),(R u1 Z426 1)⟩,Z1341,(R (R (R (R u109 Z2323 109) u110 110) u111 111) u125 125),Z3491⟩,⟨Z630,Z1512,Z2656,Z3721⟩,⟨(R u82 Z912 82),(R u98 Z1827 98),Z2898,Z3882⟩⟩,⟨⟨⟨Z172,Z4005,Z172,Z172⟩,Z1199,(R u34 Z2135 34),(R (R Z3228 u110 110) u125 125)⟩,⟨⟨(R Z510 u66 66),Z4116,(R Z510 u66 66),(R Z510 u66 66)⟩,Z1394,(R u63 Z2401 63),Z3559⟩,⟨Z697,(R u127 (R u95 Z1592 95) 127),Z2697,Z3765⟩,⟨(R Z966 u87 87),Z1888,Z2946,Z3916⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4039,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1260,Z2211,Z3321⟩,⟨⟨Z533,Z4149,Z533,Z533⟩,Z1424,(R Z2538 u97 97),Z3604⟩,⟨(R u48 Z781 48),(R u34 Z1726 34),(R (R Z2752 u119 119) u125 125),Z3806⟩,⟨(R u82 Z1012 82),(R u98 Z1944 98),Z2989,Z3938⟩⟩,⟨⟨⟨Z383,Z4060,Z383,Z383⟩,(R u18 Z1297 18),(R u48 Z2241 48),Z3427⟩,⟨⟨Z598,Z4165,Z598,Z598⟩,(R u95 Z1474 95),(R (R Z2616 u55 55) u59 59),Z3661⟩,⟨(R u18 (R u1 Z833 1) 18),Z1770,Z2794,Z3841⟩,⟨Z1076,(R u48 Z2026 48),Z3017,Z3958⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3984,(R u1 Z103 1),(R u1 Z103 1)⟩,(R (R (R u23 (R Z1154 u7 7) 23) u31 31) u55 55),(R u109 Z2103 109),Z3195⟩,⟨⟨(R u65 Z446 65),Z4095,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1355,(R (R (R u109 Z2327 109) u110 110) u125 125),Z3498⟩,⟨(R u109 Z651 109),Z1519,Z2671,Z3745⟩,⟨(R u23 Z922 23),(R u98 Z1837 98),(R Z2908 u119 119),Z3886⟩⟩,⟨⟨⟨Z185,Z4009,Z185,Z185⟩,Z1227,(R u98 Z2157 98),(R u63 Z3266 63)⟩,⟨⟨Z517,Z4120,Z517,Z517⟩,Z1400,(R u48 Z2453 48),Z3575⟩,⟨(R Z721 u110 110),Z1620,Z2719,Z3784⟩,⟨(R u18 Z974 18),(R u34 Z1906 34),(R (R Z2959 u123 123) u125 125),Z3921⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4045,(R Z270 u2 2),(R Z270 u2 2)⟩,Z1268,(R (R Z2221 u111 111) u123 123),Z3327⟩,⟨⟨Z542,Z4153,Z542,Z542⟩,Z1436,(R u34 (R u18 Z2557 18) 34),Z3616⟩,⟨(R u48 Z786 48),(R u98 Z1737 98),Z2762,Z3816⟩,⟨Z1032,(R Z1979 u55 55),Z2994,Z3942⟩⟩,⟨⟨⟨Z399,Z4064,Z399,Z399⟩,(R u18 Z1305 18),Z2253,Z3445⟩,⟨Z607,(R u95 Z1484 95),Z2624,Z3680⟩,⟨(R u82 (R u65 Z859 65) 82),Z1792,Z2804,Z3854⟩,⟨(R u18 Z1087 18),Z2034,Z3091,(R Z3962 u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R (R Z3969 u79 79) u103 103),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z1107 82),Z2064,Z3111⟩,⟨⟨Z404,(R Z4072 u96 96),Z404,Z404⟩,(R u82 Z1323 82),Z2269,Z3462⟩,⟨Z616,Z1501,(R (R Z2645 u119 119) u123 123),Z3692⟩,⟨(R u82 Z901 82),(R u34 Z1801 34),Z2875,Z3866⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3991,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u23 Z1187 23),(R u34 Z2119 34),(R Z3200 u61 61)⟩,⟨⟨Z455,(R Z4107 u103 103),Z455,Z455⟩,(R u95 Z1368 95),(R u48 Z2344 48),Z3536⟩,⟨(R u109 Z664 109),Z1534,Z2681,Z3758⟩,⟨(R u23 Z936 23),Z1850,Z2920,(R Z3903 u96 96)⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4014,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1239,Z2185,(R u63 Z3271 63)⟩,⟨⟨Z524,Z4142,Z524,Z524⟩,Z1407,Z2488,Z3586⟩,⟨(R (R Z748 u7 7) u31 31),(R Z1631 u31 31),Z2732,Z3793⟩,⟨(R u82 Z998 82),(R u34 Z1918 34),Z2965,(R Z3928 u103 103)⟩⟩,⟨⟨⟨Z289,(R Z4050 u96 96),Z289,Z289⟩,Z1283,(R u48 Z2228 48),Z3339⟩,⟨⟨Z558,Z4158,Z558,Z558⟩,Z1452,(R u98 (R u82 Z2586 82) 98),Z3632⟩,⟨(R u48 Z793 48),Z1751,Z2779,Z3830⟩,⟨Z1048,(R u48 Z2013 48),Z3003,(R Z3949 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z3975 u79 79),(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z1115 82),(R Z2089 u45 45),(R (R Z3118 u123 123) u128 128)⟩,⟨⟨(R u1 Z421 1),(R Z4076 u96 96),(R u1 Z421 1),(R u1 Z421 1)⟩,(R u82 Z1332 82),(R Z2274 u112 112),Z3467⟩,⟨Z620,Z1507,Z2653,Z3706⟩,⟨(R u82 Z907 82),(R u34 Z1813 34),(R Z2883 u55 55),Z3875⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3996,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u23 Z1192 23),(R u34 Z2131 34),(R (R Z3225 u125 125) u128 128)⟩,⟨⟨Z497,(R Z4111 u103 103),Z497,Z497⟩,(R u95 Z1379 95),(R u63 (R u48 Z2390 48) 63),Z3543⟩,⟨Z690,Z1546,Z2692,Z3762⟩,⟨Z953,(R Z1877 u45 45),(R (R Z2934 u59 59) u61 61),Z3912⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4035 u96 96),(R u65 Z227 65),(R u65 Z227 65)⟩,Z1254,(R Z2196 u59 59),Z3317⟩,⟨⟨Z530,Z4146,Z530,Z530⟩,Z1415,Z2513,Z3594⟩,⟨Z778,(R u34 (R u1 Z1669 1) 34),(R (R Z2748 u119 119) u125 125),Z3801⟩,⟨(R u82 Z1008 82),(R u98 Z1937 98),Z2972,Z3935⟩⟩,⟨⟨⟨Z353,Z4057,Z353,Z353⟩,Z1288,(R u48 Z2236 48),Z3392⟩,⟨⟨Z588,Z4162,Z588,Z588⟩,(R (R Z1470 u31 31) u61 61),Z2598,Z3639⟩,⟨(R (R (R Z826 u79 79) u96 96) u112 112),Z1764,Z2787,Z3835⟩,⟨Z1069,(R u48 Z2020 48),Z3013,Z3955⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z3979 u79 79),Z88,Z88⟩,(R u23 Z1130 23),(R u109 Z2096 109),(R (R Z3122 u123 123) u128 128)⟩,⟨⟨(R u65 Z440 65),Z4081,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1343,(R (R (R u109 Z2324 109) u110 110) u111 111),Z3493⟩,⟨Z632,Z1513,Z2664,Z3722⟩,⟨(R u82 Z914 82),(R u98 Z1828 98),Z2901,Z3883⟩⟩,⟨⟨⟨Z173,Z4006,Z173,Z173⟩,Z1200,(R u98 Z2145 98),(R (R Z3229 u110 110) u128 128)⟩,⟨⟨Z512,Z4117,Z512,Z512⟩,Z1395,(R u63 Z2402 63),Z3560⟩,⟨Z718,(R (R u95 (R (R Z1600 u79 79) u87 87) 95) u96 96),Z2699,Z3771⟩,⟨Z970,(R u109 Z1898 109),Z2947,Z3917⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4042,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1264,(R (R Z2217 u111 111) u123 123),Z3323⟩,⟨⟨Z534,Z4150,Z534,Z534⟩,Z1428,(R Z2539 u97 97),Z3613⟩,⟨Z783,(R u34 (R Z1729 u2 2) 34),Z2753,Z3809⟩,⟨Z1021,(R u98 Z1950 98),Z2990,Z3939⟩⟩,⟨⟨⟨Z391,Z4061,Z391,Z391⟩,(R u18 Z1299 18),(R u48 Z2242 48),Z3428⟩,⟨⟨Z600,Z4166,Z600,Z600⟩,(R u95 Z1475 95),(R (R Z2619 u55 55) u59 59),Z3665⟩,⟨(R u18 (R u1 Z836 1) 18),Z1780,Z2795,Z3847⟩,⟨(R u18 Z1077 18),(R u48 Z2028 48),Z3071,Z3959⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3985,(R u65 Z115 65),(R u65 Z115 65)⟩,(R (R (R u23 (R Z1155 u7 7) 23) u31 31) u55 55),Z2106,Z3196⟩,⟨⟨(R u65 Z447 65),Z4097,(R u65 Z447 65),(R u65 Z447 65)⟩,(R (R Z1363 u31 31) u59 59),(R (R (R u109 Z2328 109) u111 111) u125 125),Z3500⟩,⟨Z652,Z1521,Z2673,Z3746⟩,⟨(R u23 Z924 23),(R u98 Z1838 98),(R (R Z2909 u119 119) u128 128),Z3896⟩⟩,⟨⟨⟨Z186,Z4010,Z186,Z186⟩,(R (R Z1229 u87 87) u96 96),(R u98 Z2158 98),(R u63 (R u48 Z3267 48) 63)⟩,⟨⟨Z518,Z4121,Z518,Z518⟩,Z1401,(R u48 Z2456 48),Z3577⟩,⟨(R Z722 u110 110),Z1623,(R (R Z2721 u55 55) u61 61),Z3787⟩,⟨(R u18 Z981 18),(R u34 Z1910 34),(R (R Z2960 u123 123) u125 125),Z3923⟩⟩,⟨⟨⟨Z275,Z4046,Z275,Z275⟩,Z1274,(R (R Z2222 u111 111) u123 123),Z3328⟩,⟨⟨Z546,Z4154,Z546,Z546⟩,Z1440,(R u34 (R u18 Z2560 18) 34),Z3617⟩,⟨(R u48 Z787 48),(R u98 Z1739 98),Z2767,Z3817⟩,⟨(R u23 Z1037 23),(R (R Z1982 u7 7) u55 55),Z2995,Z3944⟩⟩,⟨⟨⟨Z400,(R Z4065 u96 96),Z400,Z400⟩,(R u18 Z1306 18),Z2257,Z3449⟩,⟨Z612,(R u95 Z1485 95),Z2630,Z3683⟩,⟨(R u82 (R u65 Z862 65) 82),(R (R Z1794 u97 97) u103 103),Z2805,Z3858⟩,⟨(R u18 Z1088 18),Z2053,(R Z3092 u59 59),(R Z3964 u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z3970 u79 79),(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z1108 82),Z2067,Z3112⟩,⟨⟨Z405,(R Z4073 u96 96),Z405,Z405⟩,(R u82 Z1325 82),(R Z2270 u112 112),Z3463⟩,⟨Z617,Z1502,(R (R Z2646 u119 119) u123 123),Z3697⟩,⟨(R u82 Z902 82),(R u34 Z1802 34),Z2878,Z3868⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z3993 u103 103),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u23 Z1189 23),(R u34 Z2122 34),(R Z3201 u61 61)⟩,⟨⟨Z478,(R Z4108 u103 103),Z478,Z478⟩,Z1370,(R u48 Z2345 48),Z3539⟩,⟨(R Z665 u79 79),Z1535,Z2682,Z3759⟩,⟨Z941,Z1852,Z2921,(R Z3906 u103 103)⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4015,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1242,(R Z2191 u59 59),(R u63 (R u48 Z3272 48) 63)⟩,⟨⟨Z525,Z4143,Z525,Z525⟩,Z1411,Z2499,Z3587⟩,⟨(R (R Z749 u7 7) u31 31),(R u34 (R u1 Z1663 1) 34),Z2733,Z3794⟩,⟨(R u82 Z999 82),(R u34 Z1922 34),Z2966,Z3929⟩⟩,⟨⟨⟨Z293,Z4051,Z293,Z293⟩,Z1285,(R u48 Z2229 48),Z3341⟩,⟨⟨(R Z559 u79 79),Z4159,(R Z559 u79 79),(R Z559 u79 79)⟩,Z1455,(R u98 (R u82 Z2587 82) 98),Z3633⟩,⟨(R u48 Z796 48),Z1752,Z2781,Z3831⟩,⟨Z1057,Z2014,Z3004,Z3950⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z3976 u79 79),(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z1120 82),(R u109 Z2091 109),(R (R Z3119 u123 123) u128 128)⟩,⟨⟨(R u1 Z423 1),(R Z4077 u96 96),(R u1 Z423 1),(R u1 Z423 1)⟩,(R u82 Z1334 82),(R Z2275 u112 112),Z3488⟩,⟨Z621,Z1509,Z2654,Z3716⟩,⟨(R u82 Z909 82),(R u34 Z1814 34),(R Z2884 u55 55),Z3880⟩⟩,⟨⟨⟨Z139,Z4002,Z139,Z139⟩,Z1196,(R u34 Z2132 34),(R (R (R Z3226 u110 110) u125 125) u128 128)⟩,⟨⟨Z498,(R Z4112 u103 103),Z498,Z498⟩,(R u95 Z1384 95),(R u63 (R u48 Z2392 48) 63),Z3547⟩,⟨Z694,(R Z1547 u96 96),Z2693,Z3763⟩,⟨Z963,(R u109 Z1886 109),(R (R Z2935 u59 59) u61 61),Z3914⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4036,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1256,Z2198,Z3318⟩,⟨⟨Z531,Z4147,Z531,Z531⟩,Z1418,Z2525,Z3596⟩,⟨Z779,(R u34 Z1719 34),(R Z2749 u119 119),Z3803⟩,⟨(R u82 Z1009 82),(R u98 Z1938 98),Z2977,Z3936⟩⟩,⟨⟨⟨(R Z377 u7 7),Z4058,(R Z377 u7 7),(R Z377 u7 7)⟩,(R u18 Z1290 18),Z2239,Z3395⟩,⟨⟨Z593,Z4163,Z593,Z593⟩,(R (R Z1471 u31 31) u61 61),Z2610,Z3641⟩,⟨(R (R (R Z827 u79 79) u96 96) u112 112),Z1765,Z2788,Z3837⟩,⟨(R Z1070 u87 87),Z2021,Z3015,Z3956⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),(R Z3980 u79 79),(R u1 Z92 1),(R u1 Z92 1)⟩,(R (R (R u23 Z1151 23) u31 31) u55 55),(R u109 Z2097 109),Z3177⟩,⟨⟨(R u65 Z441 65),Z4088,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1344,(R (R (R (R u109 Z2325 109) u110 110) u111 111) u125 125),Z3495⟩,⟨(R Z643 u45 45),Z1515,Z2665,Z3724⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z1829 98),(R (R Z2906 u119 119) u128 128),Z3884⟩⟩,⟨⟨⟨Z175,Z4007,Z175,Z175⟩,Z1208,(R u98 Z2151 98),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨⟨Z513,Z4118,Z513,Z513⟩,Z1398,(R u48 Z2446 48),Z3561⟩,⟨(R Z719 u110 110),Z1617,Z2700,Z3773⟩,⟨(R u18 Z971 18),(R (R Z1901 u97 97) u103 103),Z2948,(R Z3919 u79 79)⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4043,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1265,(R (R Z2219 u111 111) u123 123),Z3324⟩,⟨⟨Z536,Z4151,Z536,Z536⟩,Z1429,Z2541,Z3614⟩,⟨(R u48 Z784 48),(R u98 Z1735 98),Z2755,Z3810⟩,⟨Z1023,(R Z1955 u110 110),Z2991,(R Z3940 u79 79)⟩⟩,⟨⟨⟨Z392,Z4062,Z392,Z392⟩,(R u18 Z1302 18),Z2243,Z3432⟩,⟨⟨Z604,Z4167,Z604,Z604⟩,(R u95 Z1476 95),(R (R Z2620 u55 55) u59 59),Z3668⟩,⟨(R u18 (R u1 Z838 1) 18),Z1781,Z2799,Z3848⟩,⟨(R u18 Z1081 18),(R u48 Z2029 48),Z3086,Z3960⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z3986,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1182,(R u109 Z2109 109),Z3197⟩,⟨⟨(R u65 Z449 65),Z4101,(R u65 Z449 65),(R u65 Z449 65)⟩,(R (R Z1364 u31 31) u59 59),(R u48 Z2341 48),Z3505⟩,⟨(R u109 Z653 109),Z1525,Z2678,Z3747⟩,⟨Z926,(R u98 Z1839 98),(R (R Z2910 u119 119) u128 128),(R Z3897 u79 79)⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4011,(R Z191 u66 66),(R Z191 u66 66)⟩,(R (R Z1230 u87 87) u96 96),(R u98 Z2163 98),(R u63 Z3268 63)⟩,⟨⟨Z519,Z4122,Z519,Z519⟩,Z1403,(R u48 Z2458 48),Z3578⟩,⟨(R Z723 u110 110),(R Z1628 u31 31),(R (R Z2722 u55 55) u61 61),Z3789⟩,⟨(R u18 Z983 18),(R u34 Z1911 34),(R (R Z2961 u123 123) u125 125),Z3924⟩⟩,⟨⟨⟨Z277,Z4047,Z277,Z277⟩,Z1277,Z2223,Z3333⟩,⟨⟨Z547,Z4155,Z547,Z547⟩,(R Z1441 u96 96),(R u34 (R u18 Z2561 18) 34),Z3618⟩,⟨Z789,(R u98 Z1742 98),Z2768,Z3823⟩,⟨(R u23 Z1038 23),(R (R Z1983 u7 7) u55 55),Z2997,Z3945⟩⟩,⟨⟨⟨Z401,(R (R Z4067 u96 96) u103 103),Z401,Z401⟩,(R u82 Z1316 82),Z2258,Z3452⟩,⟨Z613,(R u95 Z1487 95),(R (R Z2641 u119 119) u123 123),Z3684⟩,⟨(R u82 (R u65 Z864 65) 82),(R (R Z1795 u97 97) u103 103),Z2859,Z3860⟩,⟨(R u18 Z1089 18),Z2056,(R Z3093 u59 59),(R Z3965 u79 79)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
