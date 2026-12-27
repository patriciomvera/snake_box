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
private def s2253971 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 20267221030) (lf 8389369941) (lf 3547567)) (node (lf 6493974569610265067656) (lf 12416524441) (lf 136904835915977) (lf 3375481)) (node (lf 1269787) (lf 5436416071) (lf 134706483716307) (lf 131951865233436)) (node (lf 1482925) (lf 14430150867) (lf 8658034801) (lf 827470))) (node (node (lf 13355901063) (lf 63225610018867) (lf 12987084340327049003088) (lf 3277139)) (node (lf 12013723795) (lf 68723570860061) (lf 130307900334283) (lf 3539327)) (node (lf 85837127663781805736280084) (lf 12175202411205714526218) (lf 112434676543674628493180980) (lf 16643981342)) (node (lf 3825541159) (lf 14564368595) (lf 3490065) (lf 15435874405))) (node (node (lf 10403029131) (lf 7852204085) (lf 893029) (lf 3162467)) (node (lf 47830836387863) (lf 1450145) (lf 132507057873101) (lf 133050571571216)) (node (lf 1288081172555055126) (lf 13758980237) (lf 9298276040562678857908) (lf 16107462768)) (node (lf 7181017131) (lf 118761685926086) (lf 3227941) (lf 138554169589866))) (node (node (lf 112710479126669) (lf 31339772698647) (lf 1044962122311188646) (lf 3244397)) (node (lf 31338296188951) (lf 125358554317000) (lf 13577380161132188991536) (lf 131951596797976)) (node (lf 319523) (lf 7583965261) (lf 68727329366109) (lf 16912449590)) (node (lf 7315267629) (lf 136903762043093) (lf 3359031) (lf 7315267629)))) (node (node (node (lf 1204363) (lf 7583703081) (lf 8389369885) (lf 3260741)) (node (lf 7674638256168252850312) (lf 33539064487963) (lf 136905372803241) (lf 3187075)) (node (lf 32437539397643) (lf 7047159881) (lf 134156727894226) (lf 286750)) (node (lf 1368103) (lf 14295916691) (lf 3187075) (lf 16107044942))) (node (node (lf 84122371432583) (lf 63225610002451) (lf 1859683) (lf 3424599)) (node (lf 14161436819) (lf 16980091061) (lf 129758144315562) (lf 9663963152)) (node (lf 103914654638221) (lf 129206375243915) (lf 136905641320629) (lf 475171)) (node (lf 7046897705) (lf 14564368533) (lf 3244315) (lf 16241279077))) (node (node (lf 11476787339) (lf 12685058227) (lf 1941733) (lf 3408231)) (node (lf 47832446984211) (lf 614467) (lf 139104396091597) (lf 10200793112)) (node (lf 2214846493) (lf 1062963875027697804) (lf 13872528070710125199448) (lf 16912769148)) (node (lf 7181000715) (lf 118211594469526) (lf 3309867) (lf 136355683172466))) (node (node (lf 918828892453707914) (lf 1396146674501730326) (lf 66528037642343) (lf 3375473)) (node (lf 119307280507029) (lf 56630687948871) (lf 132506789224625) (lf 10469228572)) (node (lf 1368227) (lf 7583965201) (lf 14020102025498824900668) (lf 1876026)) (node (lf 11611234445) (lf 136903762043033) (lf 3506487) (lf 11611234445)))) (node (node (node (lf 1105927) (lf 16174686381) (lf 778271) (lf 3162443)) (node (lf 5570224147) (lf 1414163272303001626) (lf 8855486620552901755048) (lf 3416479)) (node (lf 10537361555) (lf 13490512009) (lf 133605831098546) (lf 639006)) (node (lf 3691307015) (lf 16309182611) (lf 3326211) (lf 14362124374))) (node (node (lf 92919001391241) (lf 133052988022946) (lf 106994141370980030466244642) (lf 3244381)) (node (lf 99516339658901) (lf 139100905971869) (lf 62129722712109) (lf 9664225296)) (node (lf 846764701413228692) (lf 5436448843) (lf 139104933028053) (lf 1335374)) (node (lf 15637749927) (lf 48934106587207) (lf 3440927) (lf 128658296356966))) (node (node (lf 13624500363) (lf 12416622741) (lf 1612345848116297798) (lf 3178857)) (node (lf 47832446984199) (lf 696397) (lf 8855504637150434525356) (lf 10201022488)) (node (lf 2214830097) (lf 1504253957957607494) (lf 136905641238745) (lf 14362001462)) (node (lf 94569476931722) (lf 8120901719) (lf 3457327) (lf 94569476931722))) (node (node (lf 1187857) (lf 66524279136309) (lf 66528037642313) (lf 3539313)) (node (lf 119309428007061) (lf 98531217821732469624815622) (lf 132506722107568) (lf 10469457948)) (node (lf 434221) (lf 114912656949392) (lf 16980541676) (lf 16241279034)) (node (lf 15906250925) (lf 977398781112287384) (lf 3391803) (lf 15906250925)))) (node (node (node (lf 10134610055) (lf 16174686353) (lf 6241853521) (lf 3457359)) (node (lf 10134659219) (lf 33539064504349) (lf 1630362445917470794) (lf 3408255)) (node (lf 33537319477275) (lf 15638143177) (lf 66528306159669) (lf 15435874334)) (node (lf 92370185240710) (lf 6241820755) (lf 3514795) (lf 131955757547606))) (node (node (lf 2885902347) (lf 3825639475) (lf 1089999767986790562) (lf 3440993)) (node (lf 954862087519248530) (lf 1548465) (lf 110016382146554406048989228) (lf 15369109520)) (node (lf 18144022454295) (lf 7315529805) (lf 9298276040563618513108) (lf 1335397)) (node (lf 15637749897) (lf 12617996333166656798742) (lf 3244321) (lf 138553901154406))) (node (node (lf 95117487743115) (lf 16443154581) (lf 128108608643271) (lf 3441003)) (node (lf 118207768879239) (lf 1876169) (lf 70926084186217) (lf 10201374744)) (node (lf 10805813401) (lf 5436465225) (lf 136905574121656) (lf 15704342582)) (node (lf 1417261) (lf 66526426865689) (lf 3244337) (lf 1417261))) (node (node (lf 114910844559503) (lf 11511025036863824265240) (lf 108807751488355205353373736) (lf 3539315)) (node (lf 7969822190145161576596) (lf 127008023044231) (lf 1666395641519816786) (lf 10469810204)) (node (lf 1482915) (lf 63227757764691) (lf 25636634718) (lf 14362001475)) (node (lf 3288686631) (lf 1720474) (lf 3522875) (lf 3288686631))))) (node (node (node (node (lf 1138823) (lf 1450033) (lf 6241820701) (lf 3178821)) (node (lf 7674566190327676371080) (lf 16711622825) (lf 136904835915945) (lf 3408249)) (node (lf 17044376608779) (lf 5973286983) (lf 134706483716275) (lf 133051376877596)) (node (lf 1876141) (lf 133605092925651) (lf 1056889) (lf 1876046))) (node (node (lf 13356032135) (lf 63225878454323) (lf 12987084340327049003040) (lf 3293523)) (node (lf 14161207443) (lf 68723570810909) (lf 130307900137643) (lf 83572547584016)) (node (lf 86322065875085) (lf 12175328511995280900106) (lf 112434676557187076642734132) (lf 16912449566)) (node (lf 7046766631) (lf 16443416787) (lf 3522833) (lf 15436914790))) (node (node (lf 11476770955) (lf 7852236853) (lf 958565) (lf 3309923)) (node (lf 47832447000599) (lf 12685090993) (lf 132507057873069) (lf 136349106503696)) (node (lf 1318945) (lf 15906513101) (lf 2039929) (lf 16241279011)) (node (lf 58827831877675) (lf 972895731106496662) (lf 3260709) (lf 133057014022256))) (node (node (lf 112711552868493) (lf 30239992635415) (lf 127558852591782) (lf 3309933)) (node (lf 48932092846103) (lf 1630279) (lf 13577380161132188794928) (lf 133051108442136)) (node (lf 352291) (lf 5436448785) (lf 68727329366077) (lf 639034)) (node (lf 7315365933) (lf 119311441764505) (lf 3408183) (lf 7315365933)))) (node (node (node (lf 1335435) (lf 7583703057) (lf 12839492372788570325020) (lf 3293509)) (node (lf 7674638256168252833928) (lf 33539064422427) (lf 132506789159081) (lf 3219847)) (node (lf 32437673615379) (lf 14027399367) (lf 134156727894194) (lf 1335326)) (node (lf 3691323431) (lf 16309215443) (lf 3195139) (lf 16241279054))) (node (node (lf 110510650499207) (lf 92487031301390908245950482) (lf 63229100089443) (lf 3473751)) (node (lf 1220629) (lf 12684992669) (lf 129207784521898) (lf 10939924496)) (node (lf 103914386137229) (lf 15772246155) (lf 139104664576213) (lf 1335354)) (node (lf 11879653543) (lf 16443416725) (lf 3391773) (lf 16242221170))) (node (node (lf 13624270987) (lf 12148170901) (lf 2007269) (lf 3424615)) (node (lf 30238650327047) (lf 680003) (lf 139104396091565) (lf 10200834072)) (node (lf 2214846489) (lf 44535523139655) (lf 13872528070710125199416) (lf 475190)) (node (lf 58827831861259) (lf 1777753) (lf 3359023) (lf 138554706460786))) (node (node (lf 9664848010) (lf 1396146124410372118) (lf 62129454243881) (lf 3441009)) (node (lf 101715094462601) (lf 47834057990151) (lf 132506990739664) (lf 10469269532)) (node (lf 1400995) (lf 132505178579089) (lf 14020102025498824769596) (lf 15435874362)) (node (lf 15906218155) (lf 136903762026649) (lf 3522871) (lf 15906218155)))) (node (node (node (lf 4764917767) (lf 132503030833297) (lf 6376054863) (lf 3244363)) (node (lf 3422773267) (lf 1414163272302936090) (lf 9150634525732254580904) (lf 3441021)) (node (lf 10537361547) (lf 14564335817) (lf 2007157) (lf 14362001438)) (node (lf 6912663591) (lf 1089988771796639890) (lf 3350935) (lf 15369683030))) (node (node (lf 110512261243017) (lf 1089970077883973778) (lf 133606435250403) (lf 3342685)) (node (lf 117108525703317) (lf 139100905906333) (lf 68726792478765) (lf 9664315408)) (node (lf 846764701413228684) (lf 6241755211) (lf 139104933028021) (lf 14362001443)) (node (lf 11879653513) (lf 48934106488855) (lf 3473695) (lf 131956831289446))) (node (node (lf 7453250302387237781643) (lf 16443187381) (lf 1612345848116297766) (lf 3309929)) (node (lf 84023517438318590189256710) (lf 11953940565911115726914) (lf 9298226494919463764140) (lf 10201096216)) (node (lf 2214797329) (lf 1504253957890457670) (lf 136905641238713) (lf 827446)) (node (lf 128654404575394) (lf 5973401625) (lf 3506479) (lf 128654404575394))) (node (node (lf 10035389090458612408332) (lf 31339772715033) (lf 66528037642281) (lf 3359091)) (node (lf 119309428007049) (lf 127008023060679) (lf 1085497268139327664) (lf 10469531676)) (node (lf 10773348927599370633250) (lf 131955422757008) (lf 139104597409980) (lf 16643981370)) (node (lf 15906349229) (lf 1117012018828214424) (lf 3440955) (lf 15906349229)))) (node (node (node (lf 11208351879) (lf 1080961228892078224) (lf 6241853473) (lf 3490127)) (node (lf 10403094675) (lf 68723570860085) (lf 1630362445917470762) (lf 3441023)) (node (lf 51129505521691) (lf 15638012041) (lf 68727329415221) (lf 15704342558)) (node (lf 1035920284480454790) (lf 7852433491) (lf 3547567) (lf 133055269191766))) (node (node (lf 5033385995) (lf 4094074931) (lf 1876069) (lf 3490145)) (node (lf 1237015) (lf 1548449) (lf 110016824868412175078228012) (lf 126453501706256)) (node (lf 10551960966121102983190) (lf 7315628109) (lf 9298276040563618513076) (lf 15436374118)) (node (lf 8560118009301034123400) (lf 12617996332616565440534) (lf 3293473) (lf 131957099724906))) (node (node (lf 95118293049483) (lf 9002857885867424759956) (lf 128108608413863) (lf 3457387)) (node (lf 83573018345606) (lf 1745101) (lf 62129722695761) (lf 15369175064)) (node (lf 10805813393) (lf 7583965263) (lf 136905573990584) (lf 16107044918)) (node (lf 3288703019) (lf 8120901705) (lf 3162419) (lf 3288703019))) (node (node (lf 97316510998665) (lf 12416622745) (lf 136905372803303) (lf 3277173)) (node (lf 7969822186296669536392) (lf 117661167575174) (lf 1666395641519816754) (lf 15369207836)) (node (lf 1417385) (lf 63227757748243) (lf 8658067577) (lf 1876035)) (node (lf 166029477363750) (lf 1654938) (lf 3277117) (lf 166029477363750))))) (node (node (node (node (lf 1204359) (lf 3288702993) (lf 8389369933) (lf 3195205)) (node (lf 7674638247921714299016) (lf 16711622809) (lf 128108608430249) (lf 3424633)) (node (lf 32437673631771) (lf 7047028807) (lf 134706483585203) (lf 136349911810076)) (node (lf 1876149) (lf 118211795902611) (lf 1056881) (lf 15435874382))) (node (node (lf 7305658333200028598407) (lf 32439284424723) (lf 12987084340327048937504) (lf 3342675)) (node (lf 12013756563) (lf 11658900734476825231388) (lf 129758144512202) (lf 85771570872336)) (node (lf 103914386186389) (lf 15772262603) (lf 139104933028083) (lf 442403)) (node (lf 3825606697) (lf 14295916693) (lf 3211543) (lf 15705350250))) (node (node (lf 13624254603) (lf 93091568025198314593337364) (lf 1876195) (lf 3342691)) (node (lf 30238650327059) (lf 103366442483872) (lf 139104127639757) (lf 138548129792016)) (node (lf 18144022470681) (lf 14027432077) (lf 66528306077785) (lf 16241680498)) (node (lf 3959775243) (lf 118761685926038) (lf 3309861) (lf 136355548954736))) (node (node (lf 112711552966797) (lf 1396146674501828646) (lf 127008761233574) (lf 3342701)) (node (lf 84122774184073) (lf 47834058006599) (lf 13577380161131920359472) (lf 136349643374616)) (node (lf 417827) (lf 7583965257) (lf 68726792364093) (lf 14362001466)) (node (lf 11879686315) (lf 136903762043081) (lf 3424567) (lf 11879686315)))) (node (node (node (lf 1335443) (lf 11216124826914660876304) (lf 778327) (lf 3342661)) (node (lf 1204243) (lf 32439015923739) (lf 136904835670185) (lf 3375485)) (node (lf 32437673615371) (lf 14564270279) (lf 134156727763122) (lf 442398)) (node (lf 6912548903) (lf 14430134419) (lf 3227907) (lf 16643981390))) (node (node (lf 92919001325703) (lf 92487031319405306755432466) (lf 106993846205060452603936802) (lf 3490135)) (node (lf 86321931657363) (lf 16980091053) (lf 1941613) (lf 9664118800)) (node (lf 6936696433977169445004) (lf 128656552321162) (lf 139104664576181) (lf 1335363)) (node (lf 12416524455) (lf 1098997070630109332) (lf 3359007) (lf 16644874360))) (node (node (lf 11476885643) (lf 16443154611) (lf 1892455) (lf 3457383)) (node (lf 47830836371463) (lf 811075) (lf 132507057627309) (lf 10939990040)) (node (lf 2214846481) (lf 12322848423588720623686) (lf 13872528070710125068344) (lf 548918)) (node (lf 90068884532266470469812234) (lf 5973401685) (lf 3408175) (lf 138555109113976))) (node (node (lf 9664848006) (lf 1515577) (lf 66527500755017) (lf 3457393)) (node (lf 101715094446217) (lf 56630151012359) (lf 132506990739632) (lf 10940022812)) (node (lf 1466531) (lf 132505178546321) (lf 14020102025498287898684) (lf 15704342586)) (node (lf 12685025453) (lf 136903761928345) (lf 3211577) (lf 12685025453)))) (node (node (node (lf 10134560903) (lf 11879653521) (lf 6376054815) (lf 3342667)) (node (lf 5570256915) (lf 1414162721943142426) (lf 9150666052578913616040) (lf 3359103)) (node (lf 85772310036618) (lf 15638077641) (lf 68727597867123) (lf 827422)) (node (lf 6912532487) (lf 1744981) (lf 3449251) (lf 126458199326806))) (node (node (lf 900812294115631238) (lf 133052920774802) (lf 1053968771944571042) (lf 3318163)) (node (lf 117110136348821) (lf 1135011022027194524) (lf 68727060930637) (lf 117657408552976)) (node (lf 846763051944411276) (lf 7315497035) (lf 136905641074869) (lf 14362632278)) (node (lf 15637815465) (lf 12617996333166656897094) (lf 3490079) (lf 133056342933606))) (node (node (lf 1155085) (lf 12685058197) (lf 1612345848116068390) (lf 3342697)) (node (lf 84023517546404981246148614) (lf 1679561) (lf 9298240007367613317292) (lf 10201186328)) (node (lf 10625473221738958618640) (lf 1712209) (lf 136905641107641) (lf 1876022)) (node (lf 1053936882281627786) (lf 8120901717) (lf 3522863) (lf 1053936882281627786))) (node (node (lf 10035389090458612408328) (lf 66524279136297) (lf 108807456308923179341512744) (lf 3391859)) (node (lf 6789122479188201341064) (lf 118210990497927) (lf 1990771) (lf 10469621788)) (node (lf 1384611) (lf 131955422724240) (lf 16980541628) (lf 16912449594)) (node (lf 15906218125) (lf 14161633435) (lf 3473723) (lf 15906218125)))) (node (node (node (lf 13355835527) (lf 1466419) (lf 6241787937) (lf 3539279)) (node (lf 12013707411) (lf 33539064438813) (lf 1630362445917274154) (lf 3473791)) (node (lf 51131384569883) (lf 8560262142083443769480) (lf 68727597867093) (lf 16107044894)) (node (lf 126455045701766) (lf 6241853525) (lf 3383707) (lf 136353804124246))) (node (node (lf 5033517067) (lf 7852171315) (lf 827491) (lf 3514795)) (node (lf 17044108140563) (lf 1515697) (lf 110016824881924623227781164) (lf 128652524994576)) (node (lf 1288081172622204954) (lf 14027432139) (lf 9150688575524852891828) (lf 15704342563)) (node (lf 1400875) (lf 119311441748167) (lf 3178789) (lf 133056611369066))) (node (node (lf 112710479093899) (lf 31339772796967) (lf 127558852821190) (lf 3506539)) (node (lf 117657878806662) (lf 1876173) (lf 62129722695729) (lf 126454038577176)) (node (lf 10805780625) (lf 5436465169) (lf 136904768684216) (lf 16241279030)) (node (lf 7315234859) (lf 5973286937) (lf 3309875) (lf 7315234859))) (node (node (lf 114910844559501) (lf 16711622837) (lf 132506789404873) (lf 3342709)) (node (lf 7969822190145161576584) (lf 126457260597382) (lf 1666395641519685682) (lf 126454307012636)) (node (lf 1482921) (lf 12470386349580669698066) (lf 8658067569) (lf 16241279043)) (node (lf 20267270186) (lf 14094516378) (lf 3309885) (lf 20267270186))))) (node (node (node (node (lf 1335431) (lf 7583703085) (lf 6241755165) (lf 3227973)) (node (lf 7674638256168252850316) (lf 33539064487979) (lf 136905372803273) (lf 3449251)) (node (lf 32437539397651) (lf 7047094345) (lf 133605898215603) (lf 138548935098396)) (node (lf 1026919682631073954) (lf 16309199059) (lf 3162371) (lf 15704342606))) (node (node (lf 13745036271623) (lf 63225878470707) (lf 12987084340326780502048) (lf 3359063)) (node (lf 14161240211) (lf 12685058205) (lf 129758144512170) (lf 9663922192)) (node (lf 103914386186381) (lf 13758980235) (lf 136905641320661) (lf 1335350)) (node (lf 7046832169) (lf 16443449557) (lf 3293463) (lf 16108003440))) (node (node (lf 10403045515) (lf 12416622771) (lf 1908965) (lf 3359079)) (node (lf 47830836371475) (lf 581699) (lf 139104127639725) (lf 85772107743256)) (node (lf 18144022470673) (lf 15906480269) (lf 66527500640313) (lf 16644333688)) (node (lf 7181131819) (lf 118761685827734) (lf 3326245) (lf 138554572243056))) (node (node (lf 918828891648401546) (lf 1396146674501828630) (lf 1908841) (lf 3285391)) (node (lf 101715094462613) (lf 56630151028807) (lf 132507057856689) (lf 138548666662936)) (node (lf 811043) (lf 5436416017) (lf 14020102025498824900700) (lf 827450)) (node (lf 12684992683) (lf 119311441666201) (lf 3473719) (lf 12684992683)))) (node (node (node (lf 89070240874630) (lf 11879686289) (lf 778319) (lf 3211591)) (node (lf 1812127763) (lf 1414163272303001642) (lf 9150666052579048063176) (lf 3391869)) (node (lf 10404224881745549475850) (lf 15638012103) (lf 1099011914909499570) (lf 475166)) (node (lf 56628540153895) (lf 133605092909203) (lf 3293443) (lf 16912449614))) (node (node (lf 110511187370119) (lf 98968060313746) (lf 106994141352965631956762658) (lf 3539287)) (node (lf 117108257235091) (lf 16980091037) (lf 68727060930667) (lf 9664151568)) (node (lf 720662262378037388) (lf 1679437) (lf 134706483601589) (lf 639011)) (node (lf 11342766217) (lf 1761367) (lf 3408159) (lf 16913309820))) (node (node (lf 13624369291) (lf 12685090997) (lf 57731273482279) (lf 3539303)) (node (lf 47832447049751) (lf 630857) (lf 139104127393965) (lf 10200989720)) (node (lf 2214830105) (lf 1504253957957607498) (lf 13872528070709319761976) (lf 639030)) (node (lf 129204227498123) (lf 5973401673) (lf 3440943) (lf 129204227498123))) (node (node (lf 9597698182) (lf 31339772813337) (lf 66527500754985) (lf 3482023)) (node (lf 119307280490633) (lf 56630687883271) (lf 132506990543024) (lf 10469425180)) (node (lf 1859747) (lf 131955422757064) (lf 139104664527037) (lf 16107044922)) (node (lf 11879686285) (lf 1117012018962530504) (lf 3309881) (lf 11879686285)))) (node (node (node (lf 13355786375) (lf 16174686377) (lf 6375989279) (lf 3359055)) (node (lf 5570453523) (lf 1548349) (lf 1925227) (lf 3383707)) (node (lf 1286173) (lf 14027399305) (lf 66528306159701) (lf 1875998)) (node (lf 127004935774343) (lf 5973385299) (lf 3482023) (lf 128657222615126))) (node (node (lf 900812294652502150) (lf 1482805) (lf 1089997568963535010) (lf 3375457)) (node (lf 954862087250813074) (lf 1548473) (lf 68727060930605) (lf 9664503824)) (node (lf 846764701413179532) (lf 6241787981) (lf 139104664330421) (lf 1876003)) (node (lf 15637881001) (lf 12617996333166656897046) (lf 3522847) (lf 136354877866086))) (node (node (lf 86321394720907) (lf 16443220149) (lf 1612345298024710182) (lf 3391851)) (node (lf 118207768879251) (lf 1745097) (lf 1974385) (lf 117657945423896)) (node (lf 88521223381137) (lf 5436465229) (lf 136905574121688) (lf 15435874358)) (node (lf 128654337392778) (lf 5973385241) (lf 3178801) (lf 128654337392778))) (node (node (lf 79724190736521) (lf 66524279136281) (lf 108807751456828358694338600) (lf 3424627)) (node (lf 7969714099905612644488) (lf 127007083520135) (lf 63228563054643) (lf 117658213859356)) (node (lf 1417379) (lf 1728595) (lf 16980476092) (lf 639043)) (node (lf 8707709976289488486540) (lf 1720522) (lf 3506491) (lf 8707709976289488486540)))) (node (node (node (lf 11208417415) (lf 32439284441139) (lf 5973352481) (lf 3162451)) (node (lf 10403111059) (lf 68723570860077) (lf 1630361895557480490) (lf 3506559)) (node (lf 51131384602653) (lf 1663051) (lf 68727597867061) (lf 16241279006)) (node (lf 1384489) (lf 7852499029) (lf 3457297) (lf 138552827412566))) (node (node (lf 9597722763) (lf 4094107701) (lf 860261) (lf 3539297)) (node (lf 30238650343447) (lf 1515681) (lf 139104396091627) (lf 131951059927056)) (node (lf 1288081172622204950) (lf 15906480331) (lf 9298262528114529304756) (lf 15704809578)) (node (lf 3959791659) (lf 118211661586583) (lf 3195173) (lf 136355146301546))) (node (node (lf 95118293082253) (lf 31339772796951) (lf 127558852821158) (lf 3539307)) (node (lf 1253401) (lf 1876181) (lf 13577380161132188991568) (lf 128653061865496)) (node (lf 1335331) (lf 62127843434513) (lf 2072701) (lf 16643981366)) (node (lf 4094042157) (lf 8120901657) (lf 3424565) (lf 4094042157))) (node (node (lf 114910844690577) (lf 136901614280857) (lf 132506789404841) (lf 3252619)) (node (lf 7969822190145161560200) (lf 1646665) (lf 1666395090623021106) (lf 128653330300956)) (node (lf 1876137) (lf 12470512450370236071954) (lf 1056893) (lf 14362001486)) (node (lf 20267270182) (lf 14094516378) (lf 3350935) (lf 20267270182))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xb823e7c4410975 0x1a5c32347d18626 0x16b634b85ac8c8f 0x192c3e9c6870b9d) (w 0x1f5e34386848fab 0x19ae34286870cd5 0xb82342c43308b9 0x1a5c2e547d987ce)) (q (w 0x1f6e23485488b97 0x15e23eec5ad0c6d 0x18da3efc59d0d2a 0x1a5c34a47e18d2e) (w 0x1f962bc86370fc7 0x191c34047e7884e 0x1c741b486a68c8f 0x1fae2cb864c8fd3))) (q (q (w 0x1f8c34047ed88ae 0x1fbe0d884948fc7 0x19a23e8c33d0fa1 0x16da3f8c6950d2e) (w 0x19fc33047f38b36 0x12ee16984bb0c0e 0x7ea2d0c63d0b41 0x1a7c2bc46618326)) (q (w 0x15e42cd86a08feb 0x19bc2d945b78b6e 0x3641e347f78ba2 0x1fee0e381fc8ff3) (w 0x1a242ed47fd8e1e 0x1ffe12985408bb7 0x15ec28f829b0ad1 0x82423984e09003)))) (q (q (q (w 0xc2c18983c69007 0x201e3fb813c900b 0x20260a580bf027d 0x13aa405c247045d) (w 0xabc099480d897e 0x20461f4855c901f 0x1dd2409c5250a19 0x1cd40074815855e)) (q (w 0x16762ce868c902f 0x18ea40cc2af0e45 0x19bc30c481b8c7a 0x186e31e861a8c33) (w 0x16542f2481d8ba6 0x207e34885f08b2b 0x1d2400748218b5e 0x1cae395800e9047))) (q (q (w 0x171c16985930c19 0x1a6e34d8578904b 0xf023ecc3e30fb1 0x165c2e848278716) (w 0x1c4420a877e9053 0x1a5c2f0482b881e 0x20b610e82908bc3 0x20be224844b0ae1)) (q (w 0x16c4314c6870c51 0x189a419c3b91063 0x16542d846278d2e 0x1c9e393800e906b) (w 0x15e42e8866f0d39 0x166c2ea45d183fe 0x1d7a41bc1ff0bab 0x1a3a41cc75107a2))))) (q (q (q (q (w 0x16642da483b8d22 0x20fe1f4855a907b 0x16662cc863b0849 0x18ee3c98735030d) (w 0x15ca39ac60305a5 0x61a420c4490896 0x171a3a4c7af0e92 0xfe22c9c1730b26)) (q (w 0x14942ad45c78146 0x1114225850a9087 0xa4440f85e2908b 0x1494285484784d6) (w 0x212e21984a69093 0x18dc30bc6970c2d 0x213629285568d2f 0x213e3cc847b0f29))) (q (q (w 0x13ba428c5830e41 0x160c3af48538992 0x17963e985e490ab 0x11523e9c833027d) (w 0x1cc4007485788d2 0x2166215871a8e63 0x142242dc5830f6d 0x4fa42ec4450896)) (q (w 0xf1242fc1ff0fee 0x13c21c2c3e3070a 0x124a430c1ab0362 0x218e27784ed062a) (w 0x1dac38c81050df9 0x1a7e31e869e90cb 0x16dc09f45b58b6a 0x16142c187c490cf)))) (q (q (q (w 0x111c225855890d3 0xc4c18c84f090d7 0x19b62cb866c90db 0x21be02784a90871) (w 0x21c60f381f30951 0x21ce224834309a9 0x17cc43ac6870ced 0x10c024808090ef)) (q (w 0x21ee25684ec90f3 0x21f6208840f0e21 0xb821e1c3810785 0x1a442f1487f8702) (w 0x167433948818cea 0x19ce340854e8b3b 0x1a0a269c44909a5 0x1a0e2a585671076))) (q (q (w 0x161a2f2c5e50401 0x42de88838d12 0x7040e4888582e6 0x221e233854a8393) (w 0x1c82444c3df0a99 0x1a4433a488b8a2a 0x13ec4408266911b 0x223e0e382009103)) (q (w 0x2445c88b0e45 0x19222c3c5890b0e 0x144c2b44589903e 0x224628a84fc8c93) (w 0x17c4449c6910b99 0x22560e387728be3 0x22222cdc59b0bf1 0x64c22b45f984ee)))))) (q (q (q (q (q (w 0x5bc22284369113 0x165e2cb85e6886f 0x225e026804f0955 0x13b4277831506e1) (w 0x12402584aa9133 0x226e25f84a68093 0x227628982970ae9 0x14f244fc4bf0ae1)) (q (w 0x1a242de48a1874e 0x19d2451c1730c3e 0x144c2ba46759126 0x196e337865a914b) (w 0x229e2bb82570ae1 0xa422cbc5970c99 0x1a4432b464d844e 0x202455c5e31153))) (q (q (w 0x12b42bb48ad842a 0x19dc3438658915f 0x22c62cd828e8cef 0x195a230c18908c1) (w 0x64c13246579126 0x187e344861e9127 0x1842459c46708a1 0x14543c746118d12)) (q (w 0x22de2988574916b 0x22e6188830f0375 0xffa45dc4af0ad9 0x12bc27143ff8716) (w 0x192e343864a917b 0x13ac27781b50925 0x23061d382e0917f 0xf12461c04f0659)))) (q (q (q (w 0xc3417048c587ea 0x1574129853e918f 0x165c13442538aae 0x2326233855c8b2f) (w 0x155c2ad81b70921 0x1b36366800e9197 0xb4c00088830c05 0x87c11288848c07)) (q (w 0x16c155812c9107 0x5d60ba800e919b 0x233e2ab844b04a5 0x5ca468c4670ab1) (w 0xe9c2b84825904a 0x10d6222843491a7 0xf1246ac369084d 0xc941fd48d78716))) (q (q (w 0x236e3ec87f891b3 0x156a46ec38707f1 0xf1246fc557036e 0x1532470c3c9061a) (w 0x14543f1c5790fc6 0x23963f2842291c7 0x239e18a830b08c5 0xfda474c4330a11)) (q (w 0x4fa461c3f91186 0x13b2475c267106a 0x11ec27848ed842e 0x23c623384f091df) (w 0x21b427684cd05c1 0x4f43ee842691e7 0x4ea47ac35d0fbb 0x16d409e48f7820a))))) (q (q (q (q (w 0x131425245b58af2 0x109c34b834c91f3 0x23f61ad84de91f7 0x117a419c8330275) (w 0xd6421348ff88fe 0x15e434f862c9203 0x1a642bc469f8772 0x241620488e49207)) (q (w 0x15e434786910d31 0xb4a34cc5670d1f 0xa407a460d8c1a 0x24263468568920f) (w 0x61c26a819711fd 0x1a543f0842091ff 0x18b631e862c8d2b 0x1a8231ec0cf0d3d))) (q (q (w 0x15e414a869f8b36 0x242e17e83c08fc3 0x1a842f5c6010bd5 0x9dc486c57904ce) (w 0x841e2490f8186 0x242e48589118782 0x4ea489c33f07ed 0x1fc42bc4915819e)) (q (w 0x117c0d6855c8fe3 0x181c16949178906 0x117c01182fa8c0f 0x119248dc45d1233) (w 0x155a3f7c45d0fde 0x14942b8491d88f6 0x182e30582d2923f 0x1502490c32507ed)))) (q (q (q (w 0x248e2848511049a 0x11e225dc1e10975 0x68e22884570346 0x156a34ac6950af1) (w 0x1a7c2bc492587d6 0x249e05983ac8d3f 0x242a34fc69f0521 0x119c2764929874e)) (q (w 0x24b619282e09257 0x10d2497c47b09d5 0x5b4119443582de 0x6660b481988467) (w 0x14e20cec1690339 0x112c29e45398896 0x14fe225853e8a7b 0x74221cc16f0871))) (q (q (w 0x5ac0e941d182d6 0x7560b581d483a7 0x8d20cdc1690335 0x112c29d423582da) (w 0x8c60b682308a77 0x1ffa117c16d045d 0x112c2a047ff8896 0x75e0b581d68a83)) (q (w 0x123a268c44909a1 0x111c248448f888e 0x125622384948923 0x124a26ac44909a9) (w 0x5b44054493888e 0x228622588a09017 0x11d23edc5810fb5 0x110c2904475887e))))))) (q (q (q (q (q (q (w 0xbc616382f08a43 0xc82191c2c90645 0x58c0e643218592 0x11de21f8476839b) (w 0x148a23cc43f08f1 0x59411645238886 0x8ae0b2822a845b 0x12e225ec4410979)) (q (w 0xb2c1bf44b98882 0xdf6165837c86ff 0x10b2217c167085d 0x59c218442d82ce) (w 0x104620888088863 0x17e21c2c0d70709 0x160440145f98b06 0x20262c288d49007))) (q (q (w 0x722437c16f10dd 0x103c47d41c982c6 0x23d620b88f491ab 0x247dc00711fd) (w 0x1644000458f8b1e 0x162e2c580008b23 0x5ca000c58d0001 0x16fc0b9458d8b7a)) (q (w 0x16fe2e081728b7b 0x5ca2e0c5c302e5 0x177c12241738b8a 0x170e30282d2848b) (w 0x15e2169c60905a5 0x1a742bc45c58d42 0x16ae34885aa8af3 0x167a122c6870489)))) (q (q (q (w 0x18042d1459f8cde 0x177e34486408b47 0x16f22c5c68b0b15 0x1a2c2e145bd8d16) (w 0x633f80008b87 0x181a2dfc67f0b7d 0x199c2e046018cfe 0xb4e33382d28b83)) (q (w 0x16ea2d3c6350b4d 0x18d431145bb8c6a 0x163e31a858e8c0b 0x1642303c6350c15) (w 0x5a400745918bfe 0x5e60bc800e82d3 0x3a0b7c16f001d 0x5ac007415f82be))) (q (q (w 0x5b60b6800e82d7 0x3a0bbc177001d 0x1ce400745ff8e5a 0x182e385800e8c13) (w 0x3a311c73b001d 0x1d0400746358e8a 0x199e376800e8c83 0x3a337c747001d)) (q (w 0x1aac007467f8e7e 0x1e0038186801f 0x61a005c00b030d 0xb34217400d801a) (w 0x10b6166842c830f 0x61a217c2cd0861 0x10f42164187887a 0x10be21e842e885b))))) (q (q (q (q (w 0x2452218c4450871 0x1344374439882a 0x1a260a688f48d0f 0x23ea31ec4150c79) (w 0x1c0b6468b8892 0x11bc41246918016 0x1fc4271446d88da 0x1a8619383fa8d3b)) (q (w 0x1aae28583a30a21 0x13ac27881f109a5 0x1c2e32d85788ddb 0x13462ba81f309a1) (w 0x4fc06680c70b21 0x1cb6293891c818f 0xfe234ec4af0d39 0x1cee080873986ee))) (q (q (w 0x1cfe3fa883d0275 0x194a3a0c0bb078d 0x181c33147458c0e 0x209225cc1e30972) (w 0x137a3a3c4b7096a 0x12bc26f486f8fe2 0x1346268857091eb 0xc7c47dc10107f5)) (q (w 0x245618f83f691ff 0xf12498c47b1235 0x95c29e493386ee 0x4cc04d80b6926b) (w 0x741e440b7826e 0x15c449a8576926f 0x24e630782f0926b 0x11d234ac35b0d29)))) (q (q (q (w 0x10a427f44758352 0x14ac1c189269277 0x24f60dc80fc924f 0x152a49fc8d31269) (w 0x250623984e5034a 0xbcc4a1c47d08b9 0x251e21684fa928b 0x13aa4a4c2f308b9)) (q (w 0x13b24a5c30f0616 0x1fe24a6c4ef062a 0x86427847f985f2 0x25462198922929f) (w 0x142a4a9c4330949 0xccc1a649558a5a 0x2441bf4957866e 0xfea4acc3b50772))) (q (q (w 0x15324adc1130656 0x15a223ac54908ea 0x102a4aec4e303be 0xdf2300c6010c62) (w 0x25e27d84f9012e 0x1304318c3250949 0x2586153800a92bf 0x137c272833b0975)) (q (w 0xccc24c44bb88d2 0x86416249638676 0x259e0f381d092cb 0x25a6232830f08bd) (w 0xf1a4b5c0bb0791 0xc64406496d85f2 0x29c1c9496f8626 0x404416497187f6)))))) (q (q (q (q (q (w 0x152a416c3f90a1a 0x2ec499497389ba 0x25de1bb84fc92eb 0xfea4bcc31f07f5) (w 0xe4c00480a7065a 0x11f4406432d9186 0x3fc04c80b88727 0x102421240b981fa)) (q (w 0x25f6289855892f7 0x11da2ccc5990fe9 0x158424c497f8e8a 0x117401181989303) (w 0x261648b898388be 0x261e260836b09d5 0x94c4c4c48705c1 0xf941f082e09317))) (q (q (w 0x263e02681d0931b 0x10824a4c4811291 0x246a4c8c401079a 0xb824c9c45d061a) (w 0x94a4cac3ed07d6 0xfda4cbc2d7090e 0x1314170497192e2 0x266e142855c9333)) (q (w 0x25a4cec11107f1 0x68c174834b1302 0x267e15785769303 0x94a47cc32511f1) (w 0xd42129c2d7062a 0x95c29f49a185d2 0x131c15985769347 0x26961aa84ee8567)))) (q (q (q (w 0x26124d3c3910a21 0x7cc2ba49a98866 0x4ee05f813a9357 0x26b61c589131319) (w 0x247a47ac35b11e9 0x17c04049ad935a 0x26c62658572935f 0xb824a4c4331291)) (q (w 0x7ac0e849b38982 0x26de29a855a936b 0x232e16b85311195 0x15ca4dcc3a305c1) (w 0x40c06349bb898e 0x14542b54103827a 0x11bc0c78452937b 0x11be067813e831f))) (q (q (w 0x14224dfc0a507f1 0xcfc27549c18a4e 0x26a623d89a89387 0xb824e2c3870a11) (w 0x234e25f896f11a6 0x25be16a82db07dd 0x8ba4e3c31907dd 0x270c37649c98492)) (q (w 0x272e23f88ec9387 0x1fba4cec3911339 0x15223f7c45d0632 0x132449a49cd8d02) (w 0x14cc2ad493585b6 0x27462998572939f 0x23aa4e9c2bf0ab9 0x14b42ba48eb817e))))) (q (q (q (q (w 0x275e296857293ab 0xa4a32ec61b0cb9 0xa0c2ae49d98b36 0x15c42a884ea93b7) (w 0xe9c29f49dd8992 0x114a4f0c55913bf 0x6d424a49e38852 0xd0403349e58632)) (q (w 0x7c051816893cf 0x27ae21984aa93d3 0x1d1a4f6c2a10ad9 0x16424f7c47108e6) (w 0x214a4f8c10b021a 0x2c393485386d6 0x27ce0038755001a 0x27d61d383a10a11))) (q (q (w 0x9242ba49f78866 0x1f4e06087d293f3 0xfe24d2c4ad1349 0x1a5c1a749fb8742) (w 0x27ce3aa89f293fb 0x27ca4ffc14b0e19 0x1152500c2ab054e 0x4da323c54f0c8e)) (q (w 0x15da04dc1330136 0x66a501c1ed03e2 0xd6c3a7419b8362 0x281e18c82e0940b) (w 0x264e21989f71326 0x27ca2a2c5450acd 0x1ba2504c27b0502 0xa84374415182a2)))) (q (q (q (w 0x283611384fa9417 0xf1a507c5bf0c25 0xdc24f4c3c113d2 0x2840b64a11867a) (w 0x2856126822e9427 0x15a250bc5110a12 0xe2c2884a198966 0x142412685109437)) (q (w 0x8bc2884a1d8716 0x66250ec38b143a 0x287e22e84650362 0x12922f8c5f1051d) (w 0xb82510c4ab136a 0x6344424a2385e6 0x21dc27e4a25832a 0x28a610586ae944f))) (q (q (w 0x13f2515c86b0f59 0x89c1324a2d911a 0xb3421e8884945f 0xc6418783c6859b) (w 0x28ce0c9842c9463 0x11922f8c5f10401 0x138251ac01b003a 0xbcc1e34a3788ce)) (q (w 0x28c6518848e9473 0x117a51dc8dd05c1 0xd544784a3d88f6 0x87c14d828e91e3) (w 0x26ce43689b2947f 0x156a459c8b30aad 0x281c2ac4a419016 0x281e117880b030a)))))))) (q (q (q (q (q (q (q (w 0x142c28480a91482 0x13142b84a438a4a 0x29044fa8a42948b 0x142c28480a9148a) (w 0x2a45034a438a4a 0x281e4fa850b0a12 0x2916253833f0955 0xc50f83bd05f5)) (q (w 0xb54260849103a2 0x2914117818102fa 0x202c2ac86310152 0x142c28480a9140e) (w 0x12461af84e4877b 0x16141ad89fd084d 0x27f606783b68c63 0x1d8c38881050de9))) (q (q (w 0x291e2048422940f 0x2902524c4c3094d 0x142c28480a9077a 0x29062be84de877b) (w 0x23f2525c35b069d 0x22c42e248fd8b0a 0x2c00386349163 0x1c3954a4d8f56)) (q (w 0x2a527c7690016 0x1c5c0034a518e2e 0x294c528860a94a7 0x293e0068a4e94a3) (w 0x294638b800d14a1 0x294e28586ab0ffd 0x13b4278834309a5 0x295e4b482fa94ab)))) (q (q (q (w 0x14ea4d5c9ab0ae1 0xda43c4453b8aee 0x18c0454a5986ba 0x296e25f84ec80c7) (w 0x164c52ec645030d 0x9f4141800694bf 0x22d645a878a94c3 0x1d3a531c5250ae5)) (q (w 0x10ac3ab4a6585d2 0x2241a2806894cf 0x12bc38d40698102 0xf1448880da94d3) (w 0x29b60f58a5094d7 0x29be16b82db06e1 0xdce1b982d506e9 0x10920d1c2e90345))) (q (q (w 0x11a4270437586b6 0x1174185886094e3 0xb12430c48b08be 0x13b2539c1ad0356) (w 0x13c08a4a7588f6 0x29e61fb83f914ef 0xab42bb4a7b870a 0x21d427f4a7d8996)) (q (w 0x2a061aa859894ff 0x15d2541c48913b5 0x15ca542c533049e 0x2a142ad4a87897e) (w 0x2a0c5288a858a66 0x2a2e15485749513 0x2a242448a510aa2 0x2a3e10b84f0951b))))) (q (q (q (q (w 0x14c4548c2830ab1 0x85c27684c905c2 0x294454783130e2e 0x1562544ca8d1512) (w 0x2a242998575049e 0xdb41704a89951a 0x15f4257886e951b 0x2a3e0e3849a90df)) (q (w 0x2a4e18c830d0d09 0x2a5611780091441 0x10cc28485110a52 0x2a562198a94952f) (w 0x26fa54cc05103a1 0x5ec0e84a9b8152 0xa3c09a8a0a953b 0x240c3f0881f0202))) (q (q (w 0x2a7452881e903ce 0xeac29587230af6 0xb841c385090a5e 0xbe417b882b064a) (w 0x1c5c3878a9b0c16 0x1440de87210866 0xe3c3054135843a 0xe44305438f85f2)) (q (w 0x1444355892d05ee 0x10cc38b8051026a 0xe44195860a826b 0x2a6e004822e9417) (w 0x93454d89bf0c15 0xbdc50585090a22 0x292424a4a9b8866 0xbe4345891b02f6)))) (q (q (q (w 0x14bc29589bf0c16 0x129c19583870a12 0x291454d82e10d56 0x4d62198717026a) (w 0xe0c284852f1529 0x248a4dfc4330d56 0x1c5c1c789bf1332 0x266609a89530866)) (q (w 0x1424297852b0d15 0xd42345c2db070e 0xd7c26f86690c2e 0x16040da80850d4e) (w 0xd1c1a1871d092a 0x5c34582e112be 0x246c17d8467146a 0x1c4417187171056))) (q (q (w 0x254c0f584ad0e42 0xbee21981350956 0xbec1ff804d1331 0xbee21981350956) (w 0x214353835d06a1 0x185e0d5898286bf 0x8042e9861b06be 0x1c4417180490086)) (q (w 0xc2c09a84ab037a 0xbcc4158311061e 0x10cc17d89690312 0x144405283fc8d17) (w 0xbdc345860b0722 0x4d6219813505f6 0x7ac17dc91714a1 0xbdc50589530956)))))) (q (q (q (q (q (w 0x4d42948433061a 0x254c2418a6c85ef 0xb84496891b148a 0x10cc38b838f05ee) (w 0xbde09a85290a4e 0xb841928a970269 0xe3e09a85270e2e 0xbec219817b1305)) (q (w 0xbdc1c7830d0902 0xbde09a84330a52 0x8ba17dc4330779 0xbdc17d438f8152) (w 0x10cc52142f7826a 0x24294822e85f7 0x10cc1de813505ee 0x2074100468b826a))) (q (q (w 0x6ac0d7835f103b 0x7ac0218a5110e6 0x6be0c48711037a 0xbdc0018a0b0955) (w 0xd7e219868b0a22 0x124171887d035d 0x120c22f805112a6 0xbdc1af81cf14a2)) (q (w 0x1a2c285852905f6 0x245a0d7c433026a 0x6bc26082e110da 0x2944241845f0356) (w 0xd7c02881cf12a6 0x1a2c28586ab0a52 0x10cc38b813505ee 0x130423e82e0826b)))) (q (q (q (w 0x10cc0018a1e835f 0xd7e4da82f7826a 0x7422edc5db0b19 0x24b2345c2f70302) (w 0x142c35585410902 0xd7c4a98717071e 0x1a14219868b0abe 0x1450f435f826a)) (q (w 0x269c439c22f1057 0x24b609a84330d16 0x172c33484910e21 0x214353820b03f6) (w 0xc5418d860b146a 0x1c7424a892d0b02 0x1c8c292872114fa 0x21cc285851106be))) (q (q (w 0x1a2c52881e503d2 0x62423381bd05ee 0x1a1421984650362 0x19f429041e9826a) (w 0x152c103859307b2 0x1a0427088030a9e 0x9942f385e10cda 0x7c07d86c904ee)) (q (w 0x62438a8709143e 0x92c386858108ca 0x14b4285821d048e 0x1fbc528831b046e) (w 0x131c390871d092a 0x1c5c2af82fb097e 0x11940d8846709ea 0x129c25681350d0a))))) (q (q (q (q (w 0x21ca07dc43303d2 0x15042858433026a 0x11940d8849505ae 0x13540c081350d0a) (w 0x7a425380fb148a 0x149c4e240fb8866 0x1c5c07d848105c2 0x7a452281350d0a)) (q (w 0x14bc4e240fb8866 0x3ec52481af14a2 0x1a1423281b10e2e 0x10cc0f484a7026a) (w 0xf442ae872081f7 0x160c3e641358796 0x1fb42bc41b18afe 0xc5424a41e98856))) (q (q (w 0xf441e986e4848f 0xd7e1ef86d685ef 0x8ca1ecc3df0d91 0x8ce12685050152) (w 0xbde17b835f0f39 0xc3e1e0830f1215 0x1a9c374836912f5 0xd7e0a1815d02b2)) (q (w 0x124615582a714a1 0x1416138821f1219 0x148601680d901f9 0x153e10b821114a1) (w 0xf1428480a11429 0x172e35589f50706 0x1786141827d14a1 0x26ca345c0fb0e3d)))) (q (q (q (w 0x157452a8559074e 0x1fb62448a548f9b 0x19fa09dc1450275 0x1e94530800b001a) (w 0x15e23f7c28304fa 0x7f2439c5850c32 0x15e41918829007a 0xb244c887350c22)) (q (w 0x138c21f84b50fca 0xb943f8858509ca 0x103c439834f06a2 0x25fa01ec35b0b0a) (w 0x1f9621f82c705ca 0x21ce3ed87df0d01 0x18403d87d901fd 0xd6c34e803c925b))) (q (q (w 0x19a445784e2807b 0x1d844bdc35b0fbe 0x21f442a874f007a 0x1d6c07f8751132a) (w 0x80c10c807b125a 0x4da496c0610eaa 0x1844f9897f8162 0xae4160820f042a)) (q (w 0x1cc2cf85b29333 0x4dc0808055027a 0x1d3a2cfc14d0262 0x21f42cf89a786ba) (w 0x85c10889f28b3f 0x40402a81329367 0x1fcc2d1813d00e6 0x1d6c1b488090c7e))))))) (q (q (q (q (q (q (w 0x5342cf80b11366 0xb0410189990d5a 0x26541e5870d0572 0x15da2cfc87d0eaa) (w 0x1d643b085a3898a 0x7f421181c70812 0x16cc2d688290c6e 0x52408283cb027a)) (q (w 0x13244e889b28c7f 0x15fc2c287610eb6 0x167c377863f8c7e 0x80c3aa899510fa) (w 0x167e3a5870d0572 0x202626083250951 0x1c3415c82030c7d 0x28143ad463f8e96))) (q (q (w 0xc9425484c11333 0x168c3b0857f084e 0x7f40de81c70eb2 0x16cc2d688290c6e) (w 0xd0409949b58796 0x26d409e810107f6 0x80c31f86ef0296 0x1d2c38682b90582)) (q (w 0x1cfa31fc59f0d9e 0x1d84098857f0202 0xb0417088b70752 0x26d63aa870d0572) (w 0x1f4e3ab8a650fa5 0x26d418c830d08c6 0xf2c101885f0312 0x52c4c687510182)))) (q (q (q (w 0x167c36787550c7e 0xf2c3e949b58e1a 0x1f4e38687510296 0x1d6c3b08585148d) (w 0xf2c2a8847b0aea 0x118c1d388c6937f 0x6243e989bf0ab2 0x23dc2d6863710be)) (q (w 0x1d44060814b0e96 0x1bbc3868755131a 0xaf4101863f136a 0x21f42cf86cf0572) (w 0x41409986ee8b3f 0x1fcc09e863f8202 0xda40f784e50ce2 0x80c356821b029a))) (q (q (w 0x13920f7c75b0b0a 0x1f7c3348671940a 0x7ba3e9c75b0b0a 0x80c3e941ef841e) (w 0x21f415e855d08ce 0x14d417047d38b3e 0x1d543e989b3090e 0xaf42cf855d0ab6)) (q (w 0x6fc0858a248a6b 0x7f40ff813d038a 0x15e43fa8829107a 0x1d5c0a687610afe) (w 0x11ec35682370a66 0x1c943a682191366 0x1bba3e9c2030ea6 0x4f408081050262))))) (q (q (q (q (w 0x21f412c82b9136b 0xaf42cf855b0582 0x19c24dfc70d0e96 0x19c62c285b30cda) (w 0x4b405d81010281 0x1bbc367806101f2 0x19c44df81490296 0x80c0c082590436)) (q (w 0x6d429a84670572 0xb0443e87d30eb6 0xaf42cf855b0aba 0x27ca10dc70d0e96) (w 0x21f43e9821b03de 0x156c2ae8467036a 0xae415e82c10b3e 0x18fa0f7c74b0e1a))) (q (q (w 0x20f4039813d00aa 0x1ab41b487f50b42 0x8544f940558b02 0x80c02a4073841e) (w 0xb0403989b30eb6 0x7bc3af874b0572 0x1ab4386814d0e1a 0x5401a405580e6)) (q (w 0x14d605880fe8437 0x8742cfc51304b5 0x484148856b0156 0xa842d5881f1076) (w 0x3e4496821a8243 0x5f40588535026e 0x1ab4344874e8523 0x16d22d5c1010e1a)))) (q (q (q (w 0x1b3c08085b58296 0x1c3443e81ef10aa 0xae443e80550522 0xfea148c2c1057a) (w 0x4cc05a82e10682 0xae43aa82910262 0x2d6160887d00aa 0xa461d480b107e5)) (q (w 0x16ac49685b50d9d 0xa4409881370202 0xae415e80b50796 0x2154386887d00aa) (w 0x4f205ac1ef0582 0x1d8420481210b5e 0xae415e82590aea 0x7bc42a887d00aa))) (q (q (w 0x1c340a4874b020a 0x1fd441e89b48243 0x2d437781490242 0x1c3443e874b0572) (w 0x2d60f782c110aa 0x524148c1050279 0x16dc3a5870d10fa 0xd060f7885510fa)) (q (w 0x52c3a7835b0fb9 0x24b43ad86cf07be 0x40402080670432 0xd043778131026e) (w 0x6043af82b9057a 0x2154386887d00aa 0x2d416a81ef0582 0x1d6c1ad84268683)))))) (q (q (q (q (q (w 0x1ab42d682190c6e 0x21543a78689027a 0x52c0f7875f07be 0x48437780b10d9e) (w 0x1c341a0887d00aa 0x1d6c318874e8753 0xc7c02280670432 0xea4080813307f6)) (q (w 0x2c436783df0296 0xb541a081210dde 0x7bc3af82b9016a 0x1c3443e80550302) (w 0x53438640558582 0x15d41a188c0816b 0x14d2090c3130aee 0x3fa0f7c99504fe))) (q (q (w 0xd0624983190636 0x15c21d4c04513cd 0x15f445e45ab8a56 0x16d600686908b5b) (w 0x22ea2dbc57b1379 0x10544fe46318afa 0x19c622286868c7f 0x2642343c3e3124d)) (q (w 0xb644cb4689881a 0x11be20a846e8d23 0xdd2166c1670599 0x11240d743758b0a) (w 0x1f4e42e8922835f 0x23d216fc2df1195 0x5ec3f647dd8b0a 0x1f9617487e48fdb)))) (q (q (q (w 0x7ba439c58110e5 0x15ec47141ef830a 0x22f60c188f29177 0x250234ac5850d29) (w 0x11043a348c18b02 0x232e21f89ee8e8f 0x11b2471c1611449 0x1054063446d887e)) (q (w 0xd7e2c2835e818f 0x25ea01ec57d0079 0xc03648f3881e 0x15fc344406b80d6) (w 0x1a262078a4a80db 0x1a521bac40f06e9 0x160425d4695881e 0xf6206803c8977))) (q (q (w 0x1c1a206c58511e5 0x1da452748f38292 0x1aac2a0850a91eb 0x249e00c89369247) (w 0x246634284331231 0x114a496c4690eb5 0x116c0cd49378856 0x7ac0ea40238046)) (q (w 0x1c420cdc4a300a2 0xb5426941d586ba 0x116e174845483d7 0x13b2251c645085d) (w 0x124a269c4470892 0xba438841eb83d6 0x117c4b484949283 0x16f42f68278892b))))) (q (q (q (q (w 0x17b61ad87108b7b 0x25ee2538a990949 0x254c02881e503a1 0xb0c2b949919096) (w 0x26ce12b8558932f 0x13562538a4509a9 0x26d63da84690f91 0x1c005800d0cdd)) (q (w 0x295c23249bd8f5a 0x1e6c28a879e937f 0x27461d183c4938b 0x26c6265853b1361) (w 0x1eb43d585150f5d 0x208c28a8a4c8f5f 0x1c005800d0cde 0x340b748238f5e))) (q (q (w 0x279e22280070016 0x14fa0b4c00d02d1 0x14543af453f8746 0x27d6234854a93df) (w 0x182a4fec38b1221 0x281600c809f008e 0x2092505c30d07e5 0x12c1fd48258a3e)) (q (w 0x13540f884a68097 0x289610586a6942b 0x295251ac09f0c15 0x1a3c2db41eb83d6) (w 0x3ec38d468f8af6 0x277c2ae40fb8e3e 0x277e14184830ab2 0x279a523c22704cd)))) (q (q (q (w 0x292e2ac8a9104fa 0x293e026805107fd 0x4041bb8a270529 0x19fa513c3fb07ee) (w 0x1e94006800b000e 0x34003816a8f4b 0x2c003873094af 0x1d3a536c783001a)) (q (w 0x13b2548c7850326 0x13c254ac5590ade 0x122454bc55d0242 0x2a5a54cc17f042e) (w 0x15da54bc5431456 0x2a761708a9b8992 0x2a5c24385750a62 0x156254bc5431456))) (q (q (w 0x2a7e54b857309ce 0x10ac547867709f5 0x11ec4c14677844e 0x13ec33a81fa9543) (w 0x188c21581930ceb 0x80c02a82271542 0x1cac10881c713ce 0x29340b5889b0f4a)) (q (w 0x279c006800b000e 0x144c22585250a66 0x2a5c1088a99153e 0x13ec233897c952f) (w 0x1fac43a845312fb 0x17d42f9842b0326 0x71c550828f0c46 0xa5c44d87a5044e))))))))) (q (q (q (q (q (q (q (q (w 0x2124526816b11ea 0x2c00389e70b6a 0xab42a18a2b001a 0xab44f98a970552) (w 0xdc2515ca970552 0x112426984eb0432 0xb7616c82dd088e 0x2a5254cc5250ab1)) (q (w 0x2a5c51582170912 0x2a3c45582649457 0xadc51548ab8326 0x28ac2a98574952b) (w 0x10ac4554a95952a 0x188c47a88ab844e 0x212431a8a951306 0x16d400680070f4a))) (q (q (w 0x132c4f989e70016 0x9b422484ad097e 0x2a56515828304fa 0x11e419a839b0e89) (w 0x13fc27d8305034e 0x7ec2298457093e 0x20a421581c71156 0x22342f3865b0fd6)) (q (w 0x64c11382650bc6 0x1d1444d87ee8e8b 0x212452688f51157 0x5ac30485ff0c46) (w 0x9b42a184d702da 0x9f414189e713e6 0x22ac52645ff9456 0x135c40581d11092)))) (q (q (q (w 0x279c4f9826d0a86 0x1da4515827d0506 0x1c21d877b0f46 0x28ac141827d0bfe) (w 0x1fbc4cb8a5a8bff 0x202c4248a4d0e8a 0x111c3bd87a311ea 0x17fc005844b0876)) (q (w 0x2a54136854309ae 0x9f414189e713e6 0xb0c27645ff9456 0x2a542ff800d088e) (w 0x15cc515827d0506 0x2a542ff800d0896 0x2a84515828304fa 0x28ac13e828313ce))) (q (q (w 0x33c05f86d68587 0x15cc2a984ec8bff 0xb0c15682111456 0x71c3ac42c3952a) (w 0x2ec1e247ef8e96 0x265e2c185989157 0x4dc098804100cd 0x1b3c060875080cf)) (q (w 0x2c00740c18bfe 0x28ae0068a4c8bff 0x2936256831f0939 0x209a54ac38b07f1) (w 0x15e254bc30b0626 0x33c1344a9f8afa 0x99413682c49547 0x1a6c09e85950286))))) (q (q (q (q (w 0x4ea552c2970516 0x894135413b820a 0x5ca554c08f154f 0x68622181a10482) (w 0x7fa4edc48313b5 0x113c5174aab8316 0x171434085eb0a96 0x111c2ab444f8fbe)) (q (w 0x64c3d84aad8896 0x2abe0ff87fb0eb2 0xf12558c4af151d 0x8642774ab38142) (w 0x21f43ef4ab5897e 0x2ae62008606956f 0x2aee20284010c19 0x2ae2480c3db1201))) (q (q (w 0x7743e74ab9880a 0x77627284e106c2 0x164a2a2c5450841 0x1dfa3e7c27504e2) (w 0xcac40b4abd8d12 0x2af618f8abc902f 0x2afe234819308a5 0x28363cd89c51419)) (q (w 0xdf2560c65b0935 0x4342c348a39146 0x2b1623d85589587 0x2b1e2578ac1153d) (w 0x21ea4ecc9d90b89 0xf2c396487b88ce 0x2b2e1a584509593 0x2b3615382ab0c75)))) (q (q (q (w 0x2b3e294827d0ab5 0x221a568c0cb0b0d 0xa2448648878a26 0x2b561cd852295a7) (w 0x1a7c446873b09f9 0x144c4bb4ad79206 0x2b66292857492ef 0x27d214ec29d0b19)) (q (w 0xab431d4adb8b02 0xa4641e829095bb 0x1f342ae83a71179 0x1e644278a75158a) (w 0x2a3a427c7950f26 0x12b432448bd8852 0x11e2324c84b077a 0x11e62298457060a))) (q (q (w 0x17ac1128aa90d3d 0x10bc0c74aa98b8a 0x161c2c7858d0c86 0x1926219864895bf) (w 0x5cc216851b09f5 0x23c2c8858f0c8a 0x28bc52381910316 0xa442fb451b844e)) (q (w 0x56437b81050526 0x2212148c87d0286 0x95c1624ae184ea 0x10cc2858a531246) (w 0x87410181930f2a 0xa3c0fe82010522 0x5040658ade8523 0x2b82529c21f051a)))))) (q (q (q (q (q (w 0x9ac13280cb04e2 0x20f40c98aa914a6 0x192c2e285eb0fea 0x294e0df81c50d36) (w 0x287c09e801113e1 0xc04171841d1576 0x12b41a783530ada 0x10cc4f5884b063e)) (q (w 0xa440de8a530f2a 0x1de43bf84110dae 0x1e743a887330f22 0x17543fa861b107a) (w 0x1f7c34685c50b36 0x13d43cf857f10fa 0x144054011892e 0x9ec21989bf1246))) (q (q (w 0x6240c982c50f2a 0x1d440fe82010406 0x62c132429182b2 0x161c2c6830184ea) (w 0xa1c0a080c50196 0x1b5c14881c50516 0xa7c14d86f70822 0x1de400882970542)) (q (w 0x1e743a887330f22 0x17ac2ea87f5107a 0x1e7c2bf887d0b8a 0x64c10040118eca) (w 0x2a3a20ec7950523 0x19142c6818703c2 0x6440c589f10b0e 0x107422687fb0402)))) (q (q (q (w 0x1de4149810b021a 0x28fc27a87330f22 0x7863cf8797038e 0x15940a68a8109dd) (w 0x2a3c3cc820d095a 0x19142ec81871562 0x80c0c585930b7e 0x1ccc3c887fb0402)) (q (w 0x28fc48188a90baa 0x15fc2e2859b038e 0x8943f045d9853e 0x11342ec477f8216) (w 0x1e5c0e381e1083a 0x17543a884f50022 0x240c45485c50b36 0x1d9443e879f0afe))) (q (q (w 0x6440c582cc8023 0xa3c086829f0402 0x175451f877f0fc2 0xb320f0c5c50b36) (w 0x9ac13a80c50196 0x17142f58193089e 0x62c517441d844e 0x10b432287cf0b26)) (q (w 0x125c56b829b083a 0x17142f587330f22 0x89c0f081bf038a 0x71c3cb441d8e26) (w 0x283411381e1083a 0x21d4008879b138a 0x1d943a8879d0d36 0x1e7c2bf887d0e26))))) (q (q (q (q (w 0x1634103884e8023 0x6440c582850b0e 0x80436b82030326 0x1de4086841103fa) (w 0x5020f0c7330f22 0x7843f0820104c6 0x17543fa883d0efe 0x15fc2e2859b147e)) (q (w 0x7863b2879f0ea2 0x2b3220ec10b1585 0x220c16286f7033e 0x4f406581430292) (w 0x1e443bc828d0282 0x11e2227c87d0e66 0x10bc2b4845309ba 0x19442c686430482))) (q (q (w 0x32c0d285870b1e 0xa14227826b04ca 0x10440ff86d70406 0x150c39987910ef2) (w 0x20f40df81c5038e 0x17142f585d50fea 0x1a6c32587df0d1a 0x15fc43e81931552)) (q (w 0x13d43a886490f2a 0x1a340e38797037a 0x113e2bf887d0fbe 0xb142c682031555) (w 0x32c0a182850b0e 0x50409e86d7018a 0x1ccc3c887790822 0x104614b829b0516)))) (q (q (q (w 0x171441e85d5089e 0x1e7c2bf87510fea 0x21f40f081bf038a 0x10742c641e18eca) (w 0x80414f81910316 0x17543f0828f147e 0x2b5a227c5c50b36 0x32c20e858d0482)) (q (w 0x28bc13581ff034a 0x113c0df85eb0baa 0x1de43c88733044e 0x1c4c2e2859b0c9a) (w 0x19140d0894688f3 0x64428d89f10b1e 0x193408584790326 0x21d42e2859b0bd6))) (q (q (w 0x71c0df81c50d36 0x1c4c2bf8227089e 0x10443bc87910e66 0x175422781c5037e) (w 0x89c3fa85c5107a 0x15fc00881e10f36 0x1ccc3c8877910fa 0x1c4c3b2879f0ea2)) (q (w 0x7860628ad08023 0x220a208c42f08a5 0x6fc0e281910316 0x146e0e388b088f3) (w 0x220c2c884a3031d 0x177c21644a3844a 0x87428d45d98b1a 0x10a452188490f2e))))))) (q (q (q (q (q (q (w 0x14942ac846708a6 0x1d4434d864b0326 0x1b5e52d87988c93 0x1dfe27d8ad509fd) (w 0x177c3cfc67d085a 0x802427c58d0b26 0x221c22f4883850e 0xdf2443c4330a16)) (q (w 0x13fc28b88b18122 0x1814481888d09f6 0xec457849c928f 0x1bdc0828712938b) (w 0x119c23486d68def 0x4c0ff84550406 0x7fc1018a5a8daf 0x114c23384690f32))) (q (q (w 0x9a43e78645085e 0x7140df84a30dae 0x1e443bc87970522 0x2212148c1930e66) (w 0x7140df82710dae 0xa3c180826504d6 0x64c39987910ef2 0x128c11382908947)) (q (w 0x17ac325888f0f2e 0x1a6c554881f0baa 0xa460c989030b8a 0x205a251c2a915b9) (w 0x18ec4b481970722 0x27ac52284c705c2 0x1aac10081bd1096 0x1e4c10e89550a22)))) (q (q (q (w 0x175444787970866 0x160c14887950b8a 0x1b5e0f08712832f 0x6fc40bc2710b1a) (w 0xc04132826b038a 0x1e443bc8197051e 0x17ac481881f0e66 0x2a3a0cbc5830b8a)) (q (w 0x163c3218187115e 0x1e5c37b82af138a 0x97423c88870526 0x1e443bc821d044a) (w 0x6243ca84f50e66 0x13843cc46f78322 0x117c44d84ad08ce 0x7e4442c4331096))) (q (q (w 0x146c1478797037a 0x1e540cb81890dee 0x240c454881f0522 0x1f7c334869b0fae) (w 0x205c13541978b06 0x1ccc3c88779145e 0x13ea37bc2270602 0x190c0b9842d0a32)) (q (w 0x163c0858712902f 0x6fc37b8191102e 0x146c1478301038a 0x65c3cd82270c9a) (w 0x171440f888d0bd6 0x1e443bc82911206 0x443a887650e66 0x65e3ce858310fa))))) (q (q (q (q (w 0x11a43cc821714b5 0x12fc4eb429188ce 0xa443cc84a30c76 0x84452d429188d2) (w 0x119c23482910f32 0x19360a087128523 0x10d237bc9f10e25 0x8745318849098e)) (q (w 0xa0c13284a30c76 0x1134324826d04fa 0x1d442e285eb0326 0x6f455e84aa8c77) (w 0x89c28d828f0f2e 0x207c31d879b086e 0x11343fa89030c36 0xb0c3cc85850ea2))) (q (q (w 0x19262418a4a8c77 0x298a251c2ad0946 0x10a42518a8f095a 0x2a2c11749558a4a) (w 0x196c4aa85090152 0x149410e828f0bea 0x4417d8797038e 0x1c2c4aa49eb8eca)) (q (w 0xbec3cb89eb1092 0x1e5416187990b0a 0x1d94008887d0c76 0xe6c451470b832e) (w 0x10a427d84ff0482 0x7fc1048abd0956 0x1ccc3c88a2f1552 0x175444687f50c36)))) (q (q (q (w 0x146c3cb85c50bd6 0x207c14781bf037a 0x12ae11385851206 0x131c0ee84671495) (w 0x128c2c785730cc6 0x13ec27f8513012a 0x157c39987790852 0x1e5c16187990b0a)) (q (w 0x117c2568a3683bb 0x6440fc81dd094e 0x6f40e284ab0312 0x22343348797051e) (w 0x1f7c28d869f103e 0x1c2c3cd82271206 0x1d443b2863b0f2a 0xb0c3cc858510fa))) (q (q (w 0x7ea0cbc011032e 0x220a0eec1df037e 0xa4420841fb8326 0x1e5a148c4f5092e) (w 0x1f3c3228291111e 0x192c0ee81fb04ca 0x171434d85d50bd6 0x1ccc3c8879d0b06)) (q (w 0x1d9456c819310fa 0x1d440cb82970022 0xa462ea820083f7 0x71436b44118b8a) (w 0xc04138858d0822 0x77451784a384d6 0x160c2e285d50bd6 0x1ccc3c887790f3a)))))) (q (q (q (q (q (w 0x64c0ff44ab844e 0x80c55287128c77 0x20f42ea84110c76 0x1e642c287f50b8a) (w 0x1e6c11384ab0586 0x1d443b2819303f6 0x7ee0cb887d0022 0x160c2e285d51105)) (q (w 0x1d9443e81970f3a 0x12ac25182648957 0x1ccc3c8877903ba 0x17ac2ea81970ea2) (w 0x21f43ce85830b8a 0x77c3fd44a38eca 0x1fec28989728957 0x12b419a8573097a))) (q (q (w 0x19940c38a8f093e 0x12ac2c685930bbe 0xa1c12e88870f2e 0x1ccc3c8821d043e) (w 0x6243ca82970abe 0x15d212ec4f50316 0x25a447c82e10a56 0x12f2143c7930866)) (q (w 0x144c332854b09ba 0xcd401d85730b22 0x157c547849f095a 0x1fec255859114ba) (w 0x1ccc3bc8267011e 0xa9225ec297138a 0x161c31dc5fb020e 0x12ac331c58d0b82)))) (q (q (q (w 0x1e5c4e284bd04e2 0x1e443bc87e1050e 0x1e5414b855f0e66 0x17ac2ea89031152) (w 0x13d434d87d70b8a 0x7e44428796850f 0x97414381bd038e 0x175448188a90f2a)) (q (w 0x19a434d87d70b8a 0x62c0c881890fbe 0x164c12185f884bb 0x10b4086864501a6) (w 0x205c2d389470b1e 0x1de404781fd03be 0x240c44687330f22 0x1a6c3eb85c50baa))) (q (q (w 0x34e2c182270fc2 0xdf2143c1df03f9 0x13ec27f81070a2e 0x19142fd842d054a) (w 0x205c3e785c10c0a 0x34c5698505050e 0x157c3998791092e 0x17142ea8903111a)) (q (w 0x34e2c182270fc2 0x1f8c27e83d506f9 0x77c312858d0486 0x23c3fd85910b0e) (w 0x1ccc3c88779148e 0x17ac2ea8903111a 0x23e11385830b8a 0x198c0f188ff0939))))) (q (q (q (q (w 0x1e5c4e2808f04e2 0x1e443bc87e101a6 0x22a414b855f0e66 0x1e6c11385831206) (w 0x191428c8592811f 0x251c048842d09fa 0x1934481888d102e 0x6fc14588170b1e)) (q (w 0x89c04781c7038a 0x6440c5825d0f36 0x240c41e888d0946 0x1de43ce85830fea) (w 0x1d443b287330f22 0x7ec0cb887d0022 0x21244aa8796811f 0x874113879b05f6))) (q (q (w 0xa5c56c40d38ea2 0x9760478011032e 0x7fa251c6450f3d 0x71c2518593034a) (w 0x774132823f0822 0x240c44687330f22 0x16142e285eb0baa 0xa140ae82c483bb)) (q (w 0x82c35a87130182 0x1bda132c1fd0406 0x11da255c7330ef2 0x78c27184e1060e) (w 0x18ec166447783be 0x1dfc4e284770b82 0x12ac32a867d0946 0x1f841328ad3047e)))) (q (q (q (w 0x157c3a887330f22 0xb0c3cc8543052e 0x19a42e285d5111a 0x240c45480d30fbe) (w 0x24452342658f2a 0x10b43228591047e 0x213c12184fb09fa 0x9940e381c5037e)) (q (w 0x1e6c0ee81910316 0x22342f580d304ba 0x1de448185c51152 0x1d443b287330f22) (w 0x1e540cb887d0abe 0x1e642c281fb0a86 0x46008808f0586 0x1c4a047c4bf09dd))) (q (q (w 0x1fdc0fe40d38182 0x7940f884a8832f 0x13c4266898883bb 0xdac54641fb89de) (w 0xa3a132c1fb04bb 0xd641a64477838e 0x1854306832305ce 0xd3610187fa85cf)) (q (w 0xdb623e836d09e1 0x4da251c4c70aed 0x1f3427644ab80be 0x138628a8706897b) (w 0x43e00085a9021d 0x141609f87f70401 0x222228bc9a70d59 0x7b453a45a785d2)))))))) (q (q (q (q (q (q (q (w 0xc6c01a41ed83e6 0x1acc1ad86be8637 0x30c36445a994b2 0x295a2e0c3af0182) (w 0x9fc2ad45f98016 0x1fc4272427f8a66 0x17460c985d08bf7 0x28aa302c85d0f55)) (q (w 0x1234536463b8f56 0x100c306464d85c2 0x10fc2a44655880e 0x11ec2ae46638886) (w 0x19f60de82008ccb 0x159c2b583390971 0x12e601880808673 0x159e003800d0bfd))) (q (q (w 0x3722ffc24d0b69 0x2cc09746b58032 0x2c415881308daf 0x44c08887308563) (w 0x1c2e44a87be8def 0x352398c47f09e1 0x179413540d58b4a 0x1796113869e8b4b)) (q (w 0x116a399c03101e9 0x34333445b8326 0x1902333c00b000e 0x1d460058007001a) (w 0x1de627681f314a9 0x15623bfc4ad125d 0xde430147918a52 0x13fc43b82948f27)))) (q (q (q (w 0x1e6618880fc8f2b 0x1bc20f2c1e50bf1 0x64c49b479d8292 0x1f3615689b08f3f) (w 0x1f043dd82c30f7d 0x1fde10889e68fe3 0x213e15682a913cd 0x1a960a4814d0d49)) (q (w 0x1f1a42eca250e39 0x1c8a3e3c5850afe 0x71c3dd487791e6 0x54435348838ede) (w 0x16b439141518d4a 0x17c60e385f08b5b 0x1aca352ca290edd 0x25ea359c7890416))) (q (q (w 0xcac0ba48858892 0x52c0a486c6910f 0x1b240a786e88d8f 0x12fc4e546c78d8e) (w 0x1d463d38750912b 0x1d422b3c6b90acd 0x1b2235cc20f0432 0x1a8a451c14d02a6)) (q (w 0x1a8e45186a70296 0x228e0ad820f0589 0x2122479c2a70c75 0x6043e648ff8b6a) (w 0x251e25f897a8f9b 0x228a4aac35b0fcd 0xb6c1f948a38556 0x2586155896087e7))))) (q (q (q (q (w 0x25ce3c5835d0d81 0x26263ba81c70f81 0x5a6005800702d1 0x26ea339c7df0ce5) (w 0x282c1e447df855a 0x11a433949a7878a 0x131c29d87de9363 0x274429e453b855a)) (q (w 0x56c09848a19142 0x85c23f8a549377 0x17b438e49c582f6 0x5644b082c48bdb) (w 0x27ae089812c93a3 0x11a42fd4a0b80ae 0x283625786988bf7 0x199a403c80703f9))) (q (q (w 0xc944b846678df6 0xc5c01b46fb85b6 0x190201bc081010e 0x21e311866f1362) (w 0x1ae20d0c1610341 0x104c4d04623842a 0x19be16187cc8827 0x277a29dc1810a75)) (q (w 0x103c48046b982fa 0x24062c08a708f9b 0x94a431c4d310c5 0x59423c425385b2) (w 0x7ee0c181fa88f3 0x219a132c18304c9 0x10540814417882e 0x105626984bc8207)))) (q (q (q (w 0x1f3225ec5830a89 0xc4c12945458b06 0x1a762be869c84a7 0xb9a109c21304c9) (w 0x250438c4265881e 0x220c10586bc85cf 0x51447b440f838e 0x1f3615382c4828b)) (q (w 0x200c400843d14bd 0x1f6a401c4af1562 0x1d92335c9010cd6 0x7ac431476587a2) (w 0x1ecc10586ba83d7 0x1d0617187408fb7 0x1c6a4a0c38b07ed 0x1d943b947fd8ffa))) (q (q (w 0x268610a82c48ecb 0x104a4efc16b09a9 0x4a40424a2586b6 0x55c07a40858112) (w 0xe0c2864129815a 0x28ae0ab812c9453 0x251a455c3cb1155 0xbf251bc89b03ce)) (q (w 0x9344fc4a538622 0x294053851093f3 0xdee1bd8792814f 0x1e4e22281831109) (w 0xfda442c52b1451 0xcfc4b84a29864e 0x11242754a5785b6 0x28a44614449888e)))))) (q (q (q (q (q (w 0x230c19583f69453 0x34e2e080d294b3 0x118a52dc2110bf1 0xe1c4614a5f8036) (w 0x5dc4ef4a6385b6 0x288c41349df82de 0x117c0d587ec94e3 0x21fa540caa108f6)) (q (w 0x641e3425384a6 0x14a448e4a8b803a 0x21f40c98410951b 0x2a96050880a8823) (w 0x2aa62ab84590a11 0x236a534ca690e39 0x111c4c148db85ea 0x3da555c44502fe))) (q (q (w 0x253255ec0ad01ae 0x208414a4ac3897e 0x2b362c1878c9043 0x1c2a568c5831379) (w 0x8442794ad38b06 0x192421a44f38996 0x29ae5598a6a95ab 0x2882559c57f0f1d)) (q (w 0x64c3ad4ad78852 0x85c52d4add8f66 0x2b7e25f857694b7 0x1e3247fc9e711fd) (w 0x21f409f48b5916a 0xed643e83b4827f 0x108a213c87d084d 0x21f409e442390fa)))) (q (q (q (w 0x50643e8140827b 0x1082212c87d0849 0x21f41dc442190fa 0xeee43e83ba8773) (w 0xd3a1dbc87d076d 0x21f41a8434f90fa 0xd4e43e835286a3 0x217a433c87d10cd)) (q (w 0x21f4472485f90fa 0x22ee43e88ba91cb 0x243247bc87d11ed 0x21f4487490d90fa) (w 0x1f8e43e87e2921f 0x1a6a2e2c87d0b89 0x21f4481469b90fa 0x1fd643e87f49207))) (q (q (w 0x1f822bcc87d0af1 0x21f44ac47e190fa 0x1cfe43e873e92b3 0x1f9a4abc87d12ad) (w 0x21f443747e790fa 0x7a643e81e890df 0x21ca2ccc87d0b31 0x21f41af487390fa)) (q (w 0x1a6643e869886bf 0x1a7a347c87d0d1d 0x21f409d469f90fa 0x265e43e89968277) (w 0x2b1a54fc87d153d 0x21f428d4ac790fa 0x1a7643e869c8a37 0x12f2227c87d089d))))) (q (q (q (q (w 0x21f42e844bd90fa 0x276643e89d88ba3 0x1792475c87d11d5 0x21f440345e590fa) (w 0x26c643e89b0900f 0x1412506c87d1419 0x21f4043450590fa 0x51643e8144810f)) (q (w 0x2412339c87d0ce5 0x21f44aa490590fa 0x17ee43e85fa92ab 0x1f2a419c87d1065) (w 0x16142bf87c30586 0x26de13e89b690fb 0x122414189e11505 0xee24f0c2c302fa))) (q (q (w 0x34c3864ae18c5a 0x64c2d240c18182 0x7ee10881fa81a7 0xd42571c4c30869) (w 0xf7430647418e82 0x1d0409f43d787ae 0xe0419f82e08e83 0x4f408083f907f6)) (q (w 0xcec271433f8f56 0xd8431b8669084a 0x156c24389b88677 0xcf41b743618aba) (w 0x26e6082813c86df 0x164205ec0bd0b21 0x10941a78abb0076 0x65e0cb813e95cb)))) (q (q (q (w 0x2561cc80950c05 0x23ba301c05903ed 0x29d20f8c92f03e2 0x206c2104ae78986) (w 0x2ba62c183d10fea 0xa9c09388ad0c75 0x85431d48ad8556 0x39c05880811146)) (q (w 0x9ec31d4aeb81ca 0x2bbe575813695db 0x12b4231866b0f69 0x144c1d38539127e) (w 0xf2c4f2823504b6 0x9ec0f780ff0f92 0x86410a87c30c76 0x18402f88ad0406))) (q (q (w 0x2bb20f7c7030246 0x7bc16285398502 0x844568aef00be 0x18d400c801f002a) (w 0x1b04371809f0226 0x27ec1f7401f8e06 0x22407f89950626 0x563d5801501b2)) (q (w 0x540f7c5c70c69 0x18402b82c50256 0x26ea00ac05f0a72 0x85431d80b1054e) (w 0x56381805f002a 0xa9c31d82150971 0x54575812d0556 0x12c31a40158e06))))))) (q (q (q (q (q (q (w 0x26600c812f0132 0x6404c803f03dd 0x1b04381801f002a 0x52c0a681490dc6) (w 0x4ca00ac1430e3e 0xfea00fc05f0556 0xc407e808b0fa2 0x2cc058863b042a)) (q (w 0xfe00f85390f56 0x3d4096803111e5 0xfe00f8539007e 0x2c409589a10c75) (w 0x1f3431d40998a72 0x26407a803100f6 0x7e00f8539007e 0x5340a486c10e06))) (q (q (w 0xfe00a81430e3e 0x48c162807b01e9 0x64c3234099824e 0xf443da89b505d2) (w 0x6c3cd878b08c6 0x91c31a8a8b003a 0x3c4040808b008e 0x1f0c13680ed015a)) (q (w 0x974045401d8f92 0x4dc07680b3003a 0x228c14287c90b06 0x5ec107805f0556) (w 0x18ea00ec75d0f56 0x14e415381250e66 0x8544bf863a83df 0x14e404c81ef058a)))) (q (q (q (w 0x5243608703003a 0xfc00a8143029a 0x52c38f40158e3e 0x4da00ac0150dc6) (w 0x4040a0401d80fa 0x5043f985c4807f 0x7be23888248133 0x22a1f7c3430951)) (q (w 0x18425cc12f01de 0x18ee0e387e08c6b 0xd6c213869706a1 0x19ae10581fc8c8f) (w 0x1a5e2c1887d0f91 0x1c82360c1df0b25 0x1fcc09e47c39512 0x20d452347c98c3a))) (q (q (w 0x209641883b68f9b 0x19d241ac9dd11a5 0xd2233ac193044e 0x9aa021c04300a2) (w 0xc3c2ab4051844e 0x22b6215867490fb 0xd3a230c2e308c1 0xfe418f81010f92)) (q (w 0x40409e47c987ee 0xd4a479c3fb0fe6 0xfec17189a1863e 0x1dac2e8874a936b) (w 0x154c2b949e5955e 0x15ce25089708aa7 0x2a2648d830b08b9 0xeea336c66d0af1))))) (q (q (q (q (w 0x28b44814aaf8c5a 0x58c0b3849e945b 0x1841b5808a95d7 0x2bbe05d813e95db) (w 0x155a4d9c24f1365 0x9f43c84af188b2 0x2bce32d85788f23 0x12bc2be8ab71211)) (q (w 0x2bd600d819c9213 0x15d257bc35b084d 0x186c3fa4af98a66 0x2bf618f834e95f7) (w 0x7fc100840f0d49 0xcc61988320881f 0x2bfe3fa883d0279 0xf361e683cf0c19))) (q (q (w 0x2c062bf84090b31 0xba4570cae10fe9 0x1a6628a86989607 0xd8e1b183670e69) (w 0x1f821b3caf3093d 0x79c25347e1844e 0xcfc2bb4af38aee 0x11dc22782970f96)) (q (w 0x8040c4826312d2 0x1fcc2cd87b50f36 0x171420880cf0baa 0x1d0c3d4877d082e) (w 0x10c40e3871f002a 0x98e3ae8697092e 0xf1c17085390f31 0x1f641c082b302b2)))) (q (q (q (w 0x41446c83f90e06 0x1b8c3cd813d0202 0x2ec05f80cf0fe6 0x1eac34b84170b8a) (w 0x1ef438f875d002a 0xc0c572426384c6 0x7c4b98351084e 0x404082870302b2)) (q (w 0x1fcc30d86e3027a 0x2fc06280cb0c6e 0x2adc2e287f50176 0x1ea43be857f082e) (w 0x1c7c3ae80150e86 0x1dc43c582630f96 0x7e04f85c6802b 0x98e04781b51019))) (q (q (w 0xc7219fc2d511b5 0x1fc00e4477890a 0x14c4463855c803b 0xac041407f8ab2) (w 0x12160ae808a8057 0x1c7229cc35b0d39 0x52c36e46978b0a 0x1f7439146e38e32)) (q (w 0x1c0e38d87110e3a 0x2e21f7c33d07dd 0xca4254471f8372 0xc5618a836e8e87) (w 0xde0018059006d 0xdbe56682c31565 0xfc23aec57f0e45 0x2b1433283a710da)))))) (q (q (q (q (q (w 0xf4c06183b88ee3 0x5ae052816a8efb 0x201a3c4c5850f11 0xf44211478b820a) (w 0x40e08186548f33 0x14323cdc38107f1 0x1eae29587a9870e 0x1ed610a82810589)) (q (w 0x1ed23dec5250a11 0x161457b47b582ba 0xcee2c2833a8f97 0x22fa01bc17b006d) (w 0x15f450647dd8892 0x201e2bf89048afb 0x2522fdc5810bf5 0x55c31a40958596))) (q (q (w 0xb2e165837a8c6b 0x2b92129c33d04a5 0xb6419f437b8afe 0xcfe2c089b085b3) (w 0x1a62323c5850c8d 0x16144aa457b8af6 0xa0413d80068d33 0x960358024901b)) (q (w 0xf02436ca1b0021 0xa7c50c48c78a02 0x24160de850491b7 0x27524aac4cd09dd) (w 0xb9c42b49738552 0x1c4c390871d0e32 0xde02380369363 0x2aa24eac13d0ff9)))) (q (q (q (w 0x27e42da4a0d8a4e 0x2aa613b87e29433 0x2b360a6835d0b31 0x132412e830b06e1) (w 0x247a1b8c4ed09e2 0xd3a572cad903e6 0x2bde24c865d8cba 0x1bd2582c0d70251)) (q (w 0x2bec3444b0786b6 0x2c2617483b495f7 0x2c2e3ab80cf0e31 0x25c425484c51319) (w 0xfdc1fd83a1009a 0x259c2544b0d8656 0x2c3419284c50aee 0x2c364ca899a92cf))) (q (q (w 0x1dba587c0cf0021 0x5bc2884b1186b6 0xf141fc8a13013e 0x25041c589110656) (w 0x2c4e29382e09427 0xed431f8a651615 0x29961da82e7076e 0x108c21383591575)) (q (w 0x244451a83c48847 0xf444fe8010946b 0xa44d74b0b8796 0x119c2568682962b) (w 0x2902341c4f109de 0x94407b4a41895e 0x149446f4b1781fa 0x27660e389d89633))))) (q (q (q (q (w 0xd4258dc2170e61 0x2c7e2318b1d85c6 0x1042348c4f50d21 0x3245534b21838a) (w 0x2a9e2638af28193 0x2bce53a834311dd 0x2c64556824f11fd 0x29a591cad91086)) (q (w 0xf8c1e24b258866 0x27143fb4b278706 0x1db4215876a8fef 0x299e53387589653) (w 0x732595c3d10fcd 0x2b9459141cd8b92 0xc6e0dc831a8b93 0x2a4e4fb8a9305c1))) (q (q (w 0x54e1ae81530fcd 0xc82336c66d09c9 0x110419a81e3141e 0x160c2bf87f083c7) (w 0x10041ea86948fe3 0x117c0db8494941f 0x294e00b8a52836f 0x2242572c607102d)) (q (w 0x25743e74b2386ee 0x1a545078abb1196 0x1a34334827106b6 0x2adc340854908e2) (w 0x108426d857a92bb 0x1bc2596cab70c6e 0x15a411f8593053e 0x6a437586f909b6)))) (q (q (q (w 0x138c11f86c089b7 0x8e440b46c18ad2 0x1b0425784b71196 0x11c455d8ab909b6) (w 0x1be443985490352 0x100428a86f30dd6 0x2adc34686810cd2 0x12be2c0869b10ea)) (q (w 0x12dc26dc7cf0ddd 0x106455d88c10d82 0x1a0434684af07b6 0x1bac37c8ab70cd2) (w 0x12be28a85810de6 0x1be4378829f09b5 0x22ec38244db8dd6 0x224445882668d83))) (q (q (w 0x77c2c9823b0dde 0x25c21689090d3a 0x171434d85eb10ea 0x1a042a589f508e6) (w 0x1cd4321861f156e 0xf6c20c8abb1572 0x101425786c107a2 0x1bcc37586f90802)) (q (w 0x99e38285150b02 0x11cc465823b102d 0x14542c0854b13ea 0x183430384db096e) (w 0x1a3c2bd8875096a 0x1bcc37586f90d36 0x1a0428a857d0b02 0x16041ea83db156e)))))))))) (q (q (q (q (w 0x273211dc2670e0a 0x99c11d8ab7165a 0x8ee38285150b02 0x16342ef8411030d) (w 0x2ac43fd82070412 0x21bc38e4267838e 0x231c4a244198e46 0x252437682e10616)) (q (w 0x1cb448e884d05c2 0x11ec2698af3131a 0x5a44f38a3c88e7 0x12d630b845e895f) (w 0xf02269c31f1281 0xaac00644db95e2 0x28341e04581854e 0xf2230bc98d05c2))) (q (q (w 0x142428684590142 0x9e01380748d3b 0x4fa03ac39b06fd 0x25e4344437f817e) (w 0x55e0ab84b88d83 0xd420cbc1bd032d 0x11ec54444b98766 0x2f41eb41f183e2)) (q (w 0xf5e14885c4817b 0x54289838b1059 0x1cb6150868e8ddb 0x264a3e7c5151211) (w 0x113a416c43312be 0x6f4227484d838e 0x213436f832b00a6 0x21be36586d30db2)))) (q (q (w 0x1242148a7f0d35 0x15fc42686df10de 0xddc113880f0dce 0x44c54a83f9002a) (w 0x1b6436986cb00ae 0x12636486d10d9e 0x224437288d91319 0x1b6c4938a8b06ee)) (q (w 0xe341fc486f80de 0x94c015887e9163 0x1b942148a2111b2 0xfe41bb889109fe) (w 0x89c43788b10d9a 0x1b9c00a86cf0da2 0x2b8db6 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14647012050793696149510),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(8,1753174),(10,1982578),(14,7711585796857854591121),(15,1237139),(17,15637995687),(18,7305658333200162816135),(19,82209907429036953385967623),(21,4125980906567935358268421867713934221999423512),(27,53199119357154349924098187),(30,563012081667399728),(31,157240564899862),(33,1062963875027443851),(36,64985666469538619309776920),(37,10335936651),(40,11437499272096353927190),(42,1450038),(49,62871706577759590912499848),(51,61662153550824910076674192),(52,435806883542358030672054009992),(53,1179791),(54,1585335794150318160),(57,98967925956662),(58,1522281003132542994),(63,76473745614134474224230584),(66,62871116281940435107168392),(67,5030631862443092946351995080081464),(71,1139543212648169648),(74,2028471242300489109506482273075206),(75,111838108835827811588161620),(76,70370824765462),(77,846764701413171340),(83,133605830647955),(90,3624149009),(91,64080005226082965445083276),(92,534854176828936409132123234440),(94,16617155269953007911884985071055224838),(96,14362542103),(99,1012721393541574235948188950538),(100,11437373171306787553299),(105,463901001544712214),(106,118477903405421912725274630),(125,127001244287006),(129,47521929320554251723639249329365180445),(135,163425615864559321056148537350),(144,1139536064614637756),(148,55616380669045303061651592),(154,1044936274593112094),(157,10551803352778528759833),(158,157232310509594),(159,157232310509590),(160,157232243359766),(162,10551803339584254976022),(168,10470162465),(169,576509136116850705),(171,537328847686436063783228153996),(175,80273610948643),(180,1026919682631073959),(181,806238351946498182),(182,98416089710726),(183,124804368777350),(185,14905419600110310195234),(186,92918531571846),(187,95117554827398),(188,99515601338502),(195,194621209362531),(199,13208413748962376736809),(203,770141926707159062),(204,11275657350),(205,15906463915),(206,15436406918),(208,1819518574713471015),(209,59822521210098784730603259450071048264),(215,8892398125847945208020),(216,16913465473),(219,9150666051479267647654),(228,264949393987766173110248816646),(230,14905446625006609326090),(232,11544125578),(233,15704883371),(234,5436063761),(235,15704875146),(238,129206173704365),(240,117570471175457090184601610),(241,269894505384981744420605149194),(242,1026919682966642856),(244,4722884455657577693222),(245,623996742093032377854448730280),(246,1121528813870096557),(247,1393961291016005291199540440142141565838884898),(248,9187564043226314358957),(253,1121528812595183789),(265,1121528812594897041),(269,900812294585450633),(277,11289920813158069854226),(278,11289920815357093109778),(279,12081062034),(280,16241819827),(281,16443400371),(282,16241811602),(285,9150287690829002579996),(290,127243722429311588778786836),(291,1117024664621293736),(302,1085492868750647441),(305,1139543212648169641),(306,67797402372312751034098613982509678602),(307,4036845963303466798325424248663477506529460258),(319,1139547609419391129),(323,166030349803562),(328,29058482214),(334,960671695881713977011655163933),(344,9334867740801054752921),(345,139103992914077),(353,16980582641),(357,2332724718724998253256490438705158),(358,29922832695026112912244742),(361,14794739153262386675778),(364,118210990121095),(366,1974501),(367,9335174029561080512725),(371,126449676247070),(376,12027736550504451858438),(379,136353804386393),(381,1139547611231772903),(384,1396182408629731369),(391,1049465171511795922),(394,131957033410763),(397,128102769434758),(400,1486230763086635018),(401,1486246156249423882),(406,1089999767047143628),(408,1486232412488294410),(412,4237315833064222388369022851401518292576829506),(413,1855545174051389472),(415,544997684231733304),(416,614088687900872197106937569428),(422,166038134939707),(423,183623811194954),(424,183623811194950),(425,183623744045126),(431,12987232991552560046110),(432,75264524628593670587252920),(433,14315123807346273828881),(435,576519582752784426),(438,1085494517279621265),(439,16174293070),(440,76473450466229295408275632),(441,16107839632),(442,1585329197416046624),(445,32156760415885819247750630546248960433189923471366),(446,1522263958689046546),(447,1288059732145463321),(450,118211795427475),(455,14161445043),(457,9335137998015349522633),(468,111611974123661),(474,1540279456911474758),(475,1540279456911474710),(476,1540279456911376406),(477,1540278906820018198),(478,1121530463943221474),(481,972895731307823254),(486,15052993573043837698114),(491,8590278694),(492,83571004612638),(503,129206643695786),(505,1117012018358452376),(511,133605092835482),(518,1139514067401695280),(519,1360219044565876774),(520,70375656841258),(521,1504258906229702735),(522,76171514199765411257778348),(523,576504185160458262),(524,9298239935891034996766),(526,117570471193471488694116358),(528,1585337443753328720),(529,8276094666767776804778915037462560),(530,1585337443753263136),(531,1585337443484827680),(534,194620672491619),(535,194621209395299),(536,16242262243),(538,15705358563),(539,16242229475),(540,10551929453568162258970),(548,16175112400),(551,21270183481367067735327128899945775135),(557,13208337187767973437495),(560,1044962122310148135),(566,2454431560583041301546289728946210),(567,1288077325875019807),(569,9187573055923462791344),(570,7627077366491404415415201427030088),(571,69823436013043914066174088),(572,30225580726326077035995175),(578,7674638252319962136712),(583,1117024664621465800),(584,103915124400158),(585,1117020816129196200),(586,9150666051479267508390),(593,139103993036973),(597,6936754982421794029713),(599,75264524642111064458494120),(602,127558852821169),(604,12322825909438941618199),(605,4103505916690493054526937070523963172245274690),(606,940940819941246109653683372112),(616,1139544862251368652),(617,16309215307),(618,9298240006267967209642),(621,75264635322574959376261330),(624,9297861641219789971484),(633,1139543212446843053),(642,189172077218226198),(651,9664340022),(653,576519580202524722),(656,65289927187896921448718471),(657,13724936103172250435636),(666,65288783476248604570755208),(668,563012083009577008),(669,1139547061408850093),(670,1117027414004367540),(671,1135041812513841332),(672,1135043461982617780),(674,1585333594590093344),(679,132503232192542),(681,9335174027362258354361),(691,810742502202146832),(697,8929291613994961518804),(700,3473536),(701,563016481593196636),(702,563013732679901276),(704,1026924630164873363),(707,14351864145614343323654),(708,2941243),(709,14499438098204019736582),(710,14315123789751604543522),(711,14942159955973048975366),(712,15089733908562725388294),(713,15089887040847405711394),(714,3449143),(715,1616823056242884630),(716,70374918848544),(717,3547451),(718,3121523),(719,6936804533563976482933),(720,3514641),(721,139103993176252),(722,247725470114955286),(723,13208332681419566997559),(724,16107307089),(725,139104530301141),(726,111230473072524620821037086),(730,1026919683100868776),(731,14020088512500852293692),(733,3318049),(734,247605237042488134778759692312),(735,14647165183078376472610),(736,83568722632727),(737,14499591248083033849922),(738,3539072),(739,10336002195),(740,139104933011672),(741,133605831139541),(744,70375656841264),(746,3547439),(748,262474119626695491017844785186),(749,11326751249810657181730),(751,3187043),(752,136901614207006),(754,4722884429816101527578),(757,3547447),(758,16106790942),(760,481918149437308966),(764,1026919682631098536),(765,544997684231667760),(767,1103507265045233832),(768,307039356319737415769300418588),(769,71333560125763489681776779),(770,15369650290),(771,14942313105852063088706),(772,80273610948709),(773,80273610948638),(774,15052993570294320398402),(776,3187019),(779,616567590331083666602575102152),(780,3481935),(781,3514703),(783,3187027),(785,98967925956720),(787,3383639),(788,3449175),(790,3514711),(792,14020088508102268911676),(794,537328848756432790100636803217),(797,576519580135342106),(798,4722762847470307696671),(799,12617969311018801094687),(800,1080944184179867760),(803,508955141706661920),(804,9187577554025263235241),(805,3449191),(806,616564567905782101944015618126),(810,15052993575241854238749),(811,2973999),(813,3481963),(814,199566729797706),(816,1360143716006101034),(817,1693423836756484184),(818,1121528813870317752),(819,810742502202245148),(821,166033839439889),(822,576522881690370096),(823,139104463233197),(824,1090000867430719627),(825,576527279736946744),(826,287236849531992808752303964202),(827,35063092006408789804146743),(830,20268277798),(831,1053922586415644778),(833,4888575750733854282908680588066872),(834,1094503917638443206),(835,9335146994218279608473),(836,183626025787466),(837,129208119345182),(839,563016481593065532),(840,9298280541962477576307),(842,62128581705807),(843,16107184158),(844,62128313196576),(845,3440768),(846,73753441163577923699622035),(847,576493741612089370),(848,13758578827),(849,10201727009),(850,131951059484721),(853,133605831123122),(857,131951059648561),(858,117657878806671),(860,1135044011537260713),(864,183628777529423),(867,10470228001),(870,684627416971264024),(875,7859033637662647066764),(881,126454038577185),(886,11585523616538564198459),(891,86322065752142),(893,133056679297229),(897,13577938677313427013662),(901,136355146301483),(911,4726336291827668145193789743661209),(915,80273610948662),(917,80273610948666),(918,4612231017210392829981),(920,1085494517749383337),(921,55616823422429918951276689),(922,14315123807345938333762),(924,1261651),(925,679963),(927,576478346570055702),(928,827030392408698227366784401439),(929,1062978718434410635),(930,19940752691209069401735408180678557751),(931,2535581007851665260734022372622370),(932,1135006073687965820),(936,1080962878159519856),(942,16912490526),(946,136353803870266),(952,75264524642103368145567896),(956,9298244509318241558704),(958,1540278906014588953),(959,1121528813870252141),(964,16107184206),(965,2176931996571732795421),(968,136905507012789),(969,1925349),(970,34760233245086644238106650),(972,12987084355170455969824),(973,14430150810),(974,85765799551007),(975,13208386729564038815799),(978,1053941280395296874),(980,134156727787698),(981,139104530112690),(983,1135043461781430389),(986,103365435662481),(990,1139547611231699154),(993,1139543208419590174),(995,16913399937),(996,945799907514777631),(997,1585329197147611168),(998,10588949044705781800982),(999,4612231017211802509372),(1000,1026940026280878283),(1001,9298276039463033012434),(1002,2941231),(1003,3449209),(1004,1026940026482163865),(1005,1080990364070625329),(1006,9150670557827942711496),(1007,139104597401773),(1008,4722884429266077171738),(1009,576527280542253112),(1010,297137346941367964621597106216),(1011,70374650413088),(1012,131951059673118),(1013,3481959),(1014,9298280541963685331113),(1015,15703916587),(1016,128651518410858),(1017,3547423),(1018,3506304),(1019,76171219020334487643259057),(1020,1040450275608043655),(1021,166033436926000),(1022,166041959661598),(1023,1135043461982617785),(1024,14020088512500382261301),(1025,4237642543515028428393852329292736487647182882),(1026,118211527385238),(1027,68725382578205),(1028,132506923409578),(1029,12416606354),(1030,1026922431410020487),(1031,1139498677192310924),(1032,1121523864993988761),(1033,1139547611231568050),(1034,103914385932346),(1035,549957784193497929607120731413282958934050),(1036,103914385932318),(1037,3514721),(1038,22481813542),(1039,3416379),(1040,1292565532004139034),(1041,76171477310752275358351477),(1042,1292581477406097430),(1043,133605160050886),(1044,3481903),(1045,127008761233555),(1046,73451135930705171694952662),(1047,2072805),(1048,2810143),(1049,26599578080260235488083990),(1050,76473745654670720772022480),(1051,29058531366),(1052,136353803870262),(1053,3416445),(1054,3514655),(1055,1121530462063755417),(1056,16980418748),(1057,1139547611231617208),(1058,16309330098),(1059,18136064257745605194104854),(1060,1139547611231699122),(1061,1094504467595583658),(1062,21270183498708504413061611276277661727),(1063,139103456174248),(1064,16644055070),(1065,1139543210634641553),(1066,16644055094),(1067,13208413754460270542886),(1068,1053905541636317214),(1069,136354877939814),(1070,131951059410974),(1071,216193674982449174),(1072,1085494518957547689),(1073,9150670557827942449320),(1074,126454307012635),(1075,70370891915286),(1076,16644964481),(1077,16711983288),(1078,133605830836310),(1080,129206173802669),(1081,544999334170386520),(1082,3449203),(1083,138548935098401),(1084,6494024117452704669832),(1085,132502963200105),(1086,9187577553474769576146),(1087,1026938926702100680),(1088,35063091961344752762634262),(1089,131957099724843),(1090,1139544310817661106),(1091,1058457524204880006),(1092,1612345298024710199),(1093,1135043453391888414),(1094,3416435),(1095,166033436925990),(1096,13651153631026661179442),(1097,1396172513092231218),(1098,1139543212648358057),(1099,129207784136843),(1100,1085497266260017296),(1101,1139543212648317098),(1102,16979501117),(1103,139104597450987),(1104,9150688575523980214422),(1105,101166680875153),(1106,16980082805),(1107,16980476085),(1108,3416427),(1109,118211593576471),(1110,287236849679589279340117229610),(1111,16980082797),(1112,14429667475),(1113,108208048433055081740124230),(1114,1135043461780512846),(1115,139104932765884),(1116,7416487435123968778406),(1117,563016481593032760),(1118,1630427866926506043),(1119,74962293209726508034818248),(1120,113652604392412726822567977),(1121,15705194700),(1122,972895730636382358),(1124,136903694680169),(1125,2535600816102142132265419658395682),(1126,6383294111765882896523),(1127,9298280542513307254996),(1128,136905573728361),(1129,9335137998015148269772),(1130,38688873214956512337248288),(1131,133605160050838),(1132,15772262554),(1133,114852675792886373519155245),(1134,16309199002),(1135,136905573990569),(1136,118211594494102),(1137,255045873673483131460744527882),(1138,70374918914080),(1139,127007620407462),(1140,1099011915513651410),(1141,2066283061724913590297),(1142,132506990739625),(1143,1121528813870252208),(1144,132502963167313),(1145,238057823666207),(1146,98967590600762),(1147,10551803340134145040406),(1148,139103993348301),(1149,1654811),(1150,1657386792527921231),(1151,76473745663674068514472104),(1152,13577348635934797389872),(1153,3408000),(1154,770136429149020182),(1155,55616491349509745386070151),(1156,563013732679901244),(1157,1035946675981140168),(1158,576491542320398358),(1159,4722911466257004249113),(1160,118761685926023),(1161,15906521293),(1162,1720395),(1163,1121523315976634537),(1164,8966176093294126874824),(1165,1044962122311319752),(1167,139104933011692),(1168,15772303565),(1169,9298276039463032750258),(1170,1121530461929537689),(1172,9039940542243771400392),(1173,132506990280809),(1174,1080930438069674038),(1175,1121528814205984976),(1176,9187564043226314358984),(1177,118761685434451),(1178,1139547061408899277),(1179,13208386729564038815782),(1180,14462706768234112671750),(1181,1666456664415027250),(1182,70427898814747242860322966),(1183,1139547061408858329),(1184,16309215434),(1185,1085494518957547718),(1186,1085494518957662409),(1187,1139543212648317100),(1189,132506990485703),(1190,132506990485680),(1191,132506722107537),(1192,623996742166823858302160109778),(1193,1094504467595583690),(1194,1085481873164337325),(1195,1504253408134668358),(1196,103375628089503363965288518),(1197,15771869323),(1198,1427417853996346825855569099161556176100319266),(1199,132506923581645),(1200,1026924630164873355),(1201,1630361895557636173),(1202,1085470876638642321),(1203,76473745659174320399392973),(1204,127008761258150),(1205,118211594469399),(1206,1040450275608019079),(1207,136354006221005),(1208,133055269994698),(1209,16980533429),(1210,118761684885527),(1211,1666466566462398514),(1212,1261643),(1213,129758144512172),(1214,111834825621627466419028018),(1215,6936791011218813034636),(1216,1247046469598402444111371694857565554346160134192789567779444947017800),(1217,127558852821160),(1218,1121523866068074712),(1219,1085496718383489169),(1220,138554169589803),(1221,623997044361412293759726158028),(1222,1121521666105204940),(1223,11544125595),(1224,1094504467595583665),(1226,1121521666105114777),(1227,66526628151328),(1228,16106790966),(1229,136904768684185),(1230,16308740243),(1231,16980476061),(1232,183632065585222),(1233,1135041812513849533),(1234,132502963200081),(1235,9150553451042148909206),(1236,9187573055923731357912),(1237,16980541613),(1238,9335174031210213744855),(1239,53199119357155448965939336),(1240,108208011521560239841525790),(1241,136904768463029),(1242,183631797764175),(1243,136903694917813),(1244,1288061931168718877),(1245,846763051944411281),(1246,1116991675178483832),(1247,1040455773099180166),(1248,1121529913046376658),(1249,9298244509318241714379),(1250,1135039612953878697),(1251,1117020815256895700),(1252,12685041810),(1253,132506990731433),(1255,1139547609419415733),(1256,68915560912578892004532363),(1257,136904768684193),(1258,11143121578660079075354),(1259,1139544312226742453),(1260,576519580202524698),(1261,136904701575337),(1262,9335174030109963845837),(1263,9298240006262598221958),(1264,136905439977641),(1265,1612413468148555814),(1266,1360215745762426928),(1267,124806650757288),(1268,972895730300936330),(1269,6936696433976766726283),(1270,114852675792881974466011165),(1271,1116961434917298230),(1272,123615100291544634567647238),(1273,98967590600758),(1275,1094503917571219669),(1276,16980025523),(1277,14564368538),(1278,133605160050823),(1279,3624149017),(1280,103915124400182),(1281,16979992749),(1282,85222285762590),(1283,10469621787),(1284,101716369547318),(1285,6936696433976766767243),(1287,563016481458790479),(1288,114912589840528),(1289,133606435127511),(1290,9298240006267967250602),(1291,133605831098514),(1292,1139536062064197800),(1293,133605831139506),(1294,133605831139474),(1295,127008761233542),(1296,129207784521866),(1297,8523422700980582056135),(1298,1504264404861640783),(1299,7453007086561312260138),(1300,15705194635),(1301,56825306493165181198278796),(1302,576524531696025650),(1303,11437499272096421175334),(1304,9150666052579047956630),(1305,1594332548849655847),(1306,7969961829221534875678),(1307,1139543212648317117),(1308,1040450275608436886),(1309,1094500067468443802),(1310,1121528813870399654),(1311,11585118260682304167978),(1312,13577366650333239771216),(1313,1139547611231772898),(1314,129207784546474),(1315,11437499272096421175318),(1316,1085496717980573866),(1317,1121530463204958380),(1318,1630433370859986986),(1319,133605092581515),(1320,98967590600734),(1321,15436669065),(1322,9298244509318241452204),(1323,133056813514957),(1324,14094532747),(1325,1085492866602901675),(1326,224308023312483),(1327,1044962120431689863),(1328,1121521663957368967),(1329,16309371093),(1330,1540357522304196690),(1331,1053968764360220726),(1332,1080992561818869790),(1333,972895731106341016),(1334,98967590600782),(1335,14295900304),(1336,73450766964290252902662348),(1337,103365435777184),(1338,1121528814205984944),(1339,111610900471954),(1340,14094139538),(1341,968391031967154329),(1342,16980517037),(1344,9298280541963685781730),(1345,136905372663977),(1346,139104932790453),(1347,1139544862318485692),(1349,118761685377159),(1350,9187573055923462799541),(1351,1630362445917470779),(1352,15435677735),(1353,8966176092744169758924),(1354,16309215386),(1355,133605092892873),(1356,1139547611231748280),(1357,139104395829436),(1358,9335137994165783691452),(1359,28455182449),(1360,1121528813870399656),(1361,11437373169657520111647),(1362,12416606359),(1363,139103993348269),(1364,4722911482202137485337),(1365,1892581),(1366,16711983320),(1367,1932092074401251350),(1369,16912490574),(1370,1139543212648169617),(1371,3383424),(1372,14942425704639981224002),(1374,65289927079803932852248712),(1375,13208413754460270772279),(1376,1914089222441812010),(1377,1139543212648112304),(1378,1121530463808970936),(1379,563012083009732650),(1380,9187573055923462774873),(1381,108202698242201285848326219),(1382,576511335140155409),(1383,136905506881717),(1384,1116991675178483841),(1385,136355146375211),(1386,9187577555674530676905),(1387,129206173384803),(1388,139104933011644),(1389,13872496542763753201720),(1390,131956831289383),(1391,139104396075196),(1392,576509136654090262),(1393,1085497817761079469),(1394,276877924064535709366595673838073737355698426647740450),(1395,9187564045425672847533),(1396,66526628208720),(1397,199018785882147),(1398,72845344589573134576918664),(1399,157240296472607),(1401,1121528813870227632),(1402,15436406927),(1403,3984978658962830909514),(1404,139104932561077),(1405,70376328126538),(1406,183632065593423),(1407,70370891915290),(1408,68724845707293),(1409,4722830402015615115286),(1410,64986551913254707258335368),(1411,85769490931740),(1412,12618036865563303231567),(1413,133599723462745),(1414,1121523865866567833),(1415,117651435413527),(1416,131946831798330),(1417,9187582064222027743432),(1418,435807185773817442327222927495),(1419,7969808679346279465096),(1420,1139547611231617193),(1421,132506654998697),(1422,183631797157967),(1423,12323470003356264169551),(1424,576517381112127499),(1425,13651540942794041221170),(1426,1094503917570711699),(1427,1094492921246458006),(1428,1053968764360220730),(1429,576527278596030496)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2253971,get4 s2253971 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2253971 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf94530836109a9 0x13fc17086e50852 0x1b6c1bb83811122 0x1b4436782270dce) (w 0x22c4366425387f2 0xac02f806104a6 0x6f434d88750092 0x1b6400a8227089e)) (q (w 0x15fc36586d30da2 0xae36486cf0dce 0xf2417189a107ed 0x94e36a80990176) (w 0xddc1fa8ad709fd 0x21d4015810104a6 0x89c3fa869b0c36 0x1b2436886cf002a))) (q (q (w 0xae373857f0092 0x9ac04c828d0821 0x115c17183c90176 0x10a421986dd0326) (w 0x1b443678005143a 0x1fac2e285eb0716 0x267436640058af2 0xac373857f000a)) (q (w 0x127a002c0490d92 0x5450d842909a6 0x213432d821d044e 0x99a015c1c70af2) (w 0x175432d8227043e 0x87e2e28579109a 0x10d4250899f0009 0x1b7a129c99d143a)))) (q (q (q (w 0x1b9c002857f109a 0x1b3c36c86d30d96 0x2bea133c6c90da2 0x226c36a86e10b0a) (w 0x66c28986770dbe 0xabc2bb8575095a 0x5421b822704ce 0x1b44367831f04a6)) (q (w 0x10ac3ca419b8dba 0x89c51086df038e 0xddc0808015086e 0x1b441fb83fb1282) (w 0x286c00a42538dba 0x1b3c0cd825284cf 0xac36f419b8092 0x1b2c37380050afe))) (q (q (w 0x1b4436786d90da6 0x1f8400a40058d92 0xc7c1fd89410202 0xae2bc865b093a) (w 0x161437282c30dc1 0x71c01542538b06 0x1f8439d8a2c8057 0x2a4c50943f5844e)) (q (w 0xc7c34486d489a7 0x21d427d84291442 0x89c3fa869b0c36 0x12fc37084d3002a) (w 0x94c01586df0b46 0x15dc2ba84ad0a26 0x1240cd8005055e 0x1b6c36886c70d46))))) (q (q (q (q (w 0x12f2002c1430d9e 0x107c20d83d51196 0x18dc28a88bb0a96 0x15fc55b868d0d02) (w 0x15fc12986e68057 0x1d6c56e85a48093 0x16143ad419b8b0a 0x1c840a686c284a7)) (q (w 0x19de13e825a89a7 0x2b4c16185851105 0x1b2e2c287f08d87 0x1b0e361857f1311) (w 0x1ee2366c57f0e91 0x15fc36246d38afe 0x19843ea879e8db3 0x1b9e2bf87608dbb))) (q (q (w 0x1d723cac8d10db9 0x1d723eac6e7019e 0x4441f8049017e 0x173c2ca826b0faa) (w 0x1b4c37386610326 0x1b3413e824d158a 0x85c101821d0362 0x85c50c47f18422)) (q (w 0x1b0c3f881850422 0x2154067885090df 0xb0c4378ad09107 0x85c10886c30fe2) (w 0x112e22585fe8fe3 0x1e2a2ffc7f10f8d 0x2b644344147828e 0x1e2e2ba824d0462)))) (q (q (q (w 0x216a2ffc7f10bfe 0x112c067886101a6 0x253447084cb0022 0x15d4281852b05c2) (w 0x215442085ff043a 0x1b0c3c582c310a2 0x27e411780a90142 0x8c2225c78b1536)) (q (w 0x1b9a225c44b13f2 0xa14024814b11d6 0x1d740d8821d04da 0x140c21845ff8896) (w 0xf12281ca81158a 0x441f4883f0466 0x2ec05f80cf0092 0x17fc28186d301a6))) (q (q (w 0x6c43e3821d0d86 0x8ce225875d0dce 0x42225c5830ee5 0x17dc41e8a9508de) (w 0x8cc14b86c3051e 0xa043994503843a 0x140c0a186c702a2 0x284052809d0896)) (q (w 0x8c4568885510a2 0xabc15682c31392 0x1b4a04ec2330492 0x17c415a819303da) (w 0x28637381b1052e 0x1b320f6c57f0ee9 0x64c15586d3138a 0x1b9c0f685f10142)))))) (q (q (q (q (q (w 0x92414b821d013a 0x279a04ec6cb0466 0x14943de84350c92 0xab44e482310152) (w 0x27412488690f8e 0x1e44218409d8466 0xee2050c47b1502 0x239c17182e11592)) (q (w 0x126a054c18908c6 0x193c32f893710f6 0x1b0c00a842b0522 0x8c637381930d96) (w 0xd54559841310d9 0x1fb429486cd03f6 0x6c404e850b0d56 0x1c1a119c44d086a))) (q (q (w 0x207411942918afe 0x8c437381930d86 0x1a8c05f885e8463 0x22b400a45038092) (w 0x2c433b85130a52 0x7b40a382910a06 0x86410886d90d9a 0x64c1188203042e)) (q (w 0x6c4365809d0d86 0x2a8a0a3c75d0dce 0x9b42f586290152 0x3043b8865f0cb2) (w 0x11cc586849b0022 0x10a42188af3095a 0x1fdc55584ed09e2 0x2a623d8a810142)))) (q (q (q (w 0x1de400a8467126d 0x173c32582b90466 0x51c10085d30c36 0x1d7405486d30326) (w 0x1b0c37386cb0362 0x51e52e849a8153 0x15d2118c5110029 0x2b4417082a90a6e)) (q (w 0x20bc16184cb0992 0x272c4538ad08467 0xa3a281c2330586 0x144611389370b12) (w 0x14de15682a915a1 0x64c14b85110895 0x272c233885b0aee 0x1446161885511da))) (q (q (w 0x404008831f07fd 0x186c1498413069e 0x8042e685d3103e 0x5442a819306aa) (w 0xa5c22584ef0a22 0x1b0c4e5885b0aee 0x1b2c1b780a90586 0x23c42094511842e)) (q (w 0x186c50d801108b6 0x8042e785d30c96 0x85c1b7809d0d86 0x2a416188550326) (w 0x2bda2bfc44d086a 0x166c149810112f2 0x142c214849b0cbe 0xdbc04e86c30ade))))) (q (q (q (q (w 0xd5428884ad0d96 0x216c22582170e62 0xa4e05482c30afe 0x141224ec65d0939) (w 0x29cc00888830286 0xb844738a970312 0x27436187ab10a2 0x1cc428884c902fe)) (q (w 0x2a4161857f10b6 0xa5c14944c9842e 0x11841a842938992 0x11fc39883550be2) (w 0x196c24d842b10b6 0x89c14785f50c32 0xb0c42a82970896 0xfc1fe4461842e))) (q (q (w 0x12442883a3017e 0x18743da85750fe6 0xb8c1b8835114de 0x85c0bf82c310aa) (w 0x80432b849a86e3 0xdc21d1c1930856 0x11741aa849d063e 0xe8c42d847f0e62)) (q (w 0xa4c00a843108c2 0x1b0c10b8511095a 0xb0c42a86cb06de 0x89c51342938152) (w 0x25cc28980150896 0x132c56888550aea 0xd5424e831f0a6e 0xb0c365836f0d86)))) (q (q (q (w 0x14dc2bb80a90526 0xdc605482930586 0x143c1bb88830775 0x119c2798ad10a5a) (w 0x286c00882e908b6 0x542e786290c96 0x216c0c983a30402 0xdbc04e86c3086a)) (q (w 0xb0c14988550d96 0x260a1d1c3710152 0x1734454849b0852 0x11f4278820303fa) (w 0xdc414986cb0d86 0x19bc28143bb8746 0xeec14980a909ea 0x1aac54e43a38746))) (q (q (w 0x13ba1fec2c30a6e 0x17540fe82030466 0xff4214849b0cbe 0xeec22483a3002a) (w 0x1b2c04e86c306e2 0x14dc45780a90526 0x2a605482c30526 0x1c02119c5850edd)) (q (w 0x13dc11842938b0a 0x1d421b8c3770852 0xaa457c43a38b0a 0x9b428987948777) (w 0xb2426c87450cea 0x10fc454849f0936 0x198421586dd0b9a 0x16143d943fd8a86))))))) (q (q (q (q (q (q (w 0xe8c26785768893 0x117c4b4848305c2 0x22dc0cd85050312 0x1a5c42083bb0d86) (w 0x1a5c05f81430152 0x8cc00a82270862 0x20844dc419b8152 0x1240ac8293020a)) (q (w 0x1a5c36181430336 0x2a41198015044e 0x120c50183a28337 0x80c1fe8449096a) (w 0x5421883bb0d86 0x15da1fec0a90466 0xa4c080880f03ea 0x20f440f813b052a))) (q (q (w 0x2fc52385e90bc6 0xa0c14283a30092 0x66c1fe82c504da 0xeec3618015044e) (w 0x2b6405486970466 0x66e05482530d96 0x23fa1fec0a904a5 0x112e424852515aa)) (q (w 0x120c1f683e91235 0x25f43cf43ed922e 0x1241f684490856 0x1fac41e88750276) (w 0xa3c2fa85f70be6 0x542188697044e 0xa4c0bf82830896 0x1b0c36582330746)))) (q (q (q (w 0xab414b80a9013a 0xff40cd82af0552 0x2a43e380a910d2 0x116c10188f0813b) (w 0x18643f581ff0826 0x64c317862b0baa 0x4ee219897a8153 0x604567843712f5)) (q (w 0xcf458984368337 0xb140f388711492 0x66c366821109de 0x274161855b0f26) (w 0xb821f6c6651506 0x13041fec6cd136e 0x2a0c24383ed0986 0xfb604e87930586))) (q (q (w 0x15bc1d181b50589 0x112e3e3809d098e 0xab4157871f0745 0x14cc298844b0aee) (w 0x266c2ad83ed0f8e 0x15442b843ed850a 0x2743c98995098a 0x2a644b3444b8f8e)) (q (w 0x1e4c4ca82850896 0x112e1f687c7013a 0x2a617480a90771 0x1304162899112e1) (w 0x118623d89b3013a 0x29d42308a5b07dd 0x2a4369892f0fa2 0x265406784c11566))))) (q (q (q (q (w 0x112c161875d0dce 0xf2c1f483eb0022 0xa1404e879307da 0x2acc17486d287db) (w 0x26540828af31066 0x1d740f682910faa 0x50c04e87930586 0xf2c1f681590582)) (q (w 0x2652160c3e90022 0x1e4c16087c70b46 0xb061f682bb013a 0x131c170848d0745) (w 0x6f421484a7148a 0x207c446829509f6 0x26e400a85af044e 0x273c4218531020a))) (q (q (w 0x1f1c11986970526 0x50c04e879304a6 0x144c4cd83ed02b2 0xa5614282c10ab6) (w 0x6f45228a4907f9 0x20a422982010852 0x64c2d885b30c96 0x7b414886d31372)) (q (w 0x1994243875d0dce 0x119c14a82c31506 0x50c0ac82c11336 0x2743c9828507da) (w 0x2b3c4db898a8523 0x278c52442958586 0x34c2f381bd0fd6 0x34e0c9809d04d6)))) (q (q (q (w 0x89c00a85270f51 0x1b4c23380d3043a 0x253453a84ed05c2 0xa5436682110986) (w 0x7b4541809d0f26 0xb0c373875d017e 0x12a214ac2910092 0x7ec19e814b120a)) (q (w 0x11340c9819b0d9a 0x1b9c3ae80bf1506 0xb6c14880490586 0x7ee04e82950982) (w 0x1b4c4d4847b119d 0xb0c14a82db03f6 0x10a444041fb813a 0x15744c1851304da))) (q (q (w 0x154a14ac9db0aae 0xab42d142c1856e 0x131416089cf0746 0x8cc113829513b6) (w 0x1f1c04e82fb002a 0xa440248697017e 0xe8a160c1fb04a6 0xb8429889b70fbe)) (q (w 0x89c14a82c10902 0x1e4c17d89db002a 0x2fc11987c7013a 0x1240fd82530d2e) (w 0x9f41d142958522 0x2743ef855b11be 0x2a9c32642c18f8e 0xf04008845b0df6)))))) (q (q (q (q (q (w 0x290c00a84fd06ee 0x114c22a842905c6 0x179c2f187eb111a 0x2fc04e879304d6) (w 0xb7c14880490d2e 0x94c14a84490326 0x1f1c16085330a26 0xe8a16fc46703f6)) (q (w 0xb7c2ae8283154e 0x149400a8437044e 0x8cc14a82c10a66 0x2740fd82530f8e) (w 0xe8c15684a283f7 0x51214ac7c7013a 0x13ec14986790fe6 0x25ec2bb8429055e))) (q (q (w 0x1a5c05f87c7013a 0x5161298233044e 0x1e22160c5730139 0x17a431683b905d2) (w 0x1174224819304d6 0x263403f80110582 0x541138145098a 0x144c1d385510a4a)) (q (w 0x1a5c05f82330796 0x5ec148804904a6 0x1f1c1dd82950506 0x1fe04e879303f6) (w 0x87411388130029 0x64c08283a1108e 0x1314224829305c2 0xc642418297055e)))) (q (q (q (w 0x1fc2ac85750ae2 0x2fc1dd82950506 0x94c3e382330d2e 0xa44024809d0f26) (w 0x116c1b7407f83f6 0x64c13585e70fd6 0x2b142ac86d308ce 0x278411386cd04fa)) (q (w 0x1d7405f81ed002a 0xa4402482c30dce 0x13044c680110986 0x2743c9807f03f6) (w 0x1b4c0548ab2828b 0x263400881451526 0x7ec1e587930982 0x1b9c3ae80bf013a))) (q (q (w 0xa44024807f0586 0x50c4b286a28153 0xe841c583f0828b 0x17ac135821d0a1a) (w 0x119c18c84530c9e 0x1243ae80bf03f6 0x1b4c0c984290522 0x1b9c04e83bd0866)) (q (w 0x13b2119c07f0586 0x34a129c559057a 0x10dc00a897b044e 0x119c23d82330da6) (w 0x7b404e80a904a6 0xb0c373875d017e 0x2a6148804900fe 0x1f440a281970951))))) (q (q (q (q (w 0x13b427582030572 0x1d7405f809d0f26 0x1b4a069c0490dce 0x217c0c4819308c6) (w 0x80c15c830d028a 0x130c260841505c2 0x15541d3855101a6 0x1d7437380bf0152)) (q (w 0x1240fd807f0586 0x12604e87930522 0x21a444a853715bd 0x1fe02481b1013a) (w 0x1240d88adf10d1 0x21a404e8a37013a 0x12a2054c0490362 0x14ac12e8a110cfa))) (q (q (w 0x114c32785d5113e 0x98c4768ac308ce 0x6c425f884f042e 0x216c0c98869013a) (w 0x1114214804910aa 0x2b7c03f80a9086e 0x27402488690362 0x19b203fcaff0093)) (q (w 0xd14033409d8092 0x2a6128824f026e 0x2c418b821b01f1 0x1692069c17d0a6a) (w 0x5960b1816502c2 0x65e4a8852f11d1 0x2a1a0d8c84b0029 0xf6439041ed8a26)))) (q (q (q (w 0x86e1c5801483f7 0x52119c5290029 0x142c00a424f8a5a 0x94e284801484a3) (w 0x5213ec50d0029 0x13d429e42918866 0xa5627a84308527 0x5215cc5070029)) (q (w 0x12421342c18a02 0xbee024854c85bf 0x152a18bc0490a91 0xe0c00a43198092) (w 0xe0e1c3801486df 0x138a1c3c3910029 0x12426f438b8092 0xe8e024856c8723))) (q (q (w 0x10921dcc0490ad1 0x12421043bd8092 0xfb6024856a87b3 0x5211ac4f50469) (w 0x12427243ef8a4e 0xff6024886687e3 0x52210c4f50ce1 0x13d421b43ff87fe)) (q (w 0x109e02488e4884b 0x52218c8dd0029 0x12446a44338fa6 0x1126024890c886f) (w 0x243a225c91f0029 0x12431e44558092 0x1186342801488bb 0x1f8a231c049156d)))))))) (q (q (q (q (q (q (q (w 0x12423a449d8092 0x128e343801488eb 0x1a6a25ac0490b89 0x12448144c38092) (w 0x132602487f4898f 0x52265c0490af1 0x12439f44d98b56 0x138e4a9801489bf)) (q (w 0xcb2272c8270029 0x26b400a432d89ea 0x13de27a897089e7 0x24d227ec4f5127d) (w 0x27dc00a450189ea 0x14164ce80148a07 0x1f9a283ca1d0029 0x28ec00a45098092))) (q (q (w 0x143627a89a28a17 0x520f4c04903d1 0x248c00a450f9092 0x149648c80148a23) (w 0x1662293c9fd0029 0x13d43d745298092 0x14b627a88228a57 0x1ae2297c5cb0029)) (q (w 0x285c00a453789ea 0x152652780148a7b 0x522a5c0490d3d 0x12428d454d952a) (w 0x113e024844e8a37 0x17422a8c0490cc5 0x12419c45538092 0x105e02484168673)))) (q (q (q (w 0x22822aac0490bc9 0x13d429d455789ea 0x15a647480148a77 0x19ba043c049010d) (w 0x124339456b89ea 0x15be02489ec8adb 0x522b8c4f50df5 0x13d452b4573910a)) (q (w 0x29e05380148af3 0x52208c0490821 0x250400a457f94c6 0x161654680148b07) (w 0x22d22c4ca710029 0x13d44f0459989ea 0x169602489e48b47 0x522d5c7bd0029))) (q (q (w 0x13d429f45af959e 0x14fe02487e089eb 0x522d8c0491605 0x1241b345b38f22) (w 0x1716024879886cf 0x2b8204cc0490131 0x12451645cb8092 0x173e42280148b9b)) (q (w 0x522e8c04911b5 0x284c00a45d39382 0x17964b980148bc7 0x18ea2f3c0490d05) (w 0x12455445e98092 0x17ce58c80148be3 0x52211c0490845 0x12459045f59616))))) (q (q (q (q (w 0x17fe02489d88bef 0x52315cb250029 0x2a4c00a462f8d3a 0x18f60248acc8c77) (w 0x5230bc6170029 0x235c00a45c98b92 0x193659380148c93 0x52327c04912b9)) (q (w 0x1240a9447388e6 0x195e0248b2a82a7 0x521ebc04907ad 0x1244264659905a) (w 0x87e024821e8cbb 0x52024c04907e9 0x4ec00a43f593ae 0x560cb80148277))) (q (q (w 0x2b020cbc5150631 0x1daa32fc4cb0856 0xe2a0f4c76d03d2 0x24da330c71d0fd2) (w 0x1e7c3a5466388d2 0x10da336c76d0ed6 0x1a643b1466f86b6 0x89c22446718ede)) (q (w 0x1bfc0a4871a8ce7 0x19de11385e88ceb 0x12ae15784ab1411 0x19e613e85130939) (w 0x109c33ec1490e19 0x1a160a788068d07 0x1d6c343c6990e9d 0x1a6e3e5874e8d2f)))) (q (q (q (w 0x2b2a1f9c2d507e5 0x70c28c833108da 0x197c04b84990396 0x192c392875714ce) (w 0x132c32d84c310ea 0x1cd430882d30c42 0x72e24b874d0ea6 0xa540e589450d2d)) (q (w 0xf2c28483af092e 0x234c34b41cb85fe 0x1d540e5875905ff 0x1d5417f41cb8796) (w 0x2c6c53342ff8796 0xbfc3ac84d10932 0xfdc154831f13e6 0xe9c1c085751356))) (q (q (w 0x12b41f981cb05c2 0x101c201835509fa 0x109c284865b0ec2 0x1d543af84cb0d0a) (w 0x53c06f874b0796 0xb0c34b41cb8dde 0x53c1e586850ec2 0x2a020a7c1cb0dde)) (q (w 0x102439641cb8586 0x1d6c33e868685ff 0x1d7c17f87610a02 0x53c36787d907d2) (w 0x1bbc1e587550e96 0x1d3c2a28102829f 0x1d3439287530e1a 0x230c1d0832c8207)))))) (q (q (q (q (q (w 0x12d43f981028663 0x1bbc0a780110ebe 0x1d5c53381a28207 0x130c2bc864b125e) (w 0x53c00887530662 0x194c3a785430eb6 0x1d4c3a783590c0e 0x20d420184070e9a)) (q (w 0xb7c1aa875b0206 0x40e3aa86ef0796 0x53e3ab80c10b61 0x40e1e5869b0205) (w 0x19f408184630c6d 0xf2c34141038dde 0x201a081c1030dde 0x1d8437783cb0cfa))) (q (q (w 0x15416241038206 0x100e31484c28347 0x52c36782850345 0xabc2db876088db) (w 0xa6c2de4499852e 0x1a3c18b81a9053e 0x1c943a989ef1176 0x12aa268c75f0796)) (q (w 0x1ab43b081a301e2 0x52c0a686cf09a2 0x40c1e584270932 0x118c34686810ebe) (w 0x9b4452849c8933 0x13461e582af0346 0x11c425b822315c9 0x1d6c46588730f9e)))) (q (q (q (w 0x28041dc84ad11da 0x1c943a981a3052e 0x9b40d484670e9a 0x22ec2028401062e) (w 0x1264268876113de 0x1a043af81030796 0x130c43a84630d1a 0x1d6224cc74b0e1a)) (q (w 0x1f943ab8a4109c6 0x186c20083510826 0x118c26486950cd2 0xd0c19e874f09ee) (w 0x44242875b06aa 0xfac197806115da 0x1d541e5899507d2 0x67c15787610a86))) (q (q (w 0xa141628a010062 0x12de19e83fa8827 0x4ac059848505c2 0x157407f848d024a) (w 0x1bbc50080310826 0xa14162870d0292 0x2012209c1430eaa 0xd0c25582e101ce)) (q (w 0x128c0398577058a 0xd0e15787550bca 0x9ec25583ab0525 0xd0c23681a30aea) (w 0x1bbc36786ad055e 0x1c340a4814b029a 0x27fc36743438286 0x144c41c849c8757))))) (q (q (q (q (w 0x17c24285750686 0x12ac504807301da 0x68c3af826d04f6 0x50c38682af08da) (w 0xd0e33e86ee8347 0x1ab20d1c3ab0346 0x68e0d180b5816a 0x8643ad803d0e9d)) (q (w 0x1d5407f87d90022 0x80c0d187610286 0x1216058807288db 0x20c044806108da) (w 0xb12041c3430286 0x11b61a181430256 0xe84162812707f1 0x11b407f831305c2))) (q (q (w 0xd0c1a281430eaa 0xa9c039407d80fa 0x2042428343003a 0xd0c0a1808300fa) (w 0x271c24c8582803b 0x640dd80fd062a 0xb141a18a010036 0x12c393401b8286)) (q (w 0xb1420981250036 0x1e405980ad04ba 0x1d540a18343003a 0x27c00c87268037) (w 0x4bc07a8079808e 0xd0c0a1807d0036 0x7c393401b803a 0x740a180f50032)))) (q (q (q (w 0x15c023812e80fb 0x741a1814300fa 0x50c236808a803b 0x2c4039801d0036) (w 0x4da00dc343003a 0xd0c0a182811402 0xd0c504805f01e2 0x17c504401d8036)) (q (w 0x4b203ec01b0686 0x1cc500808100f2 0xd0c0a1827b0502 0x1e600d807d01ce) (w 0x1274104840503dd 0xf45078ae90ada 0x1d843a687250ea6 0x2a2c00888390346))) (q (q (w 0x764142875f04da 0x2041aa801b1412 0x22c3a7825d0eb6 0x1d5403e8b1700e6) (w 0x50c03c80f70166 0x4ca01ec343003a 0x20401e8727008e 0x2b414080731402)) (q (w 0x1f403c80f7162e 0xd0c0a1801b003a 0xc450083428037 0x1cc162401d8036) (w 0xd0c0a180b101da 0x1ec50482c4807b 0x7401e813700be 0x2d41a181430036))))))) (q (q (q (q (q (q (w 0x7610e827c8037 0x155200dc01b0755 0x252c4a1403d8202 0x203401480fe80e7) (w 0x9ec140800a80f3 0x3e0a6800e80fb 0x662041c3d1067d 0x288c50f40b594e6)) (q (w 0x8240ff412d8006 0x7be0f0858d0316 0xa2c11f82870549 0x10b40d084fa850f) (w 0xa1c147851b037e 0x6442c786430bfa 0x9ac086810b0326 0x175411380990892))) (q (q (w 0x21d425a859b0bd6 0x28cc27d41a18986 0x190c11f8243145e 0x6fc0e2858f03de) (w 0x4e42f485550a7e 0x21d40d080cb018a 0x12d426185d50bd6 0x1bc43808139844e)) (q (w 0x52437586f90de6 0x4fa0d0c1a30abe 0x29c2a641a3904a 0x22fc3ad42438a0e) (w 0x263421b835506b6 0x1d3c21a83250942 0xf2417182f505f2 0x90c10d87550036)))) (q (q (q (w 0x149c1e58583063e 0x6c26f870c850f 0xfe408082870176 0x19bc3ad42878436) (w 0x1d3c17e845909d6 0xe9c3e882e11226 0x9f4171830d0796 0x27c05283c90c92)) (q (w 0xc7c02782870e4e 0x1d5400d858307f2 0x72027c2430436 0x186c1a8401d8a26) (w 0x132a143c35b0992 0x6b44f9428b8c32 0x161451e81f10cca 0x2564418813c835b))) (q (q (w 0x183439a89f10c3e 0xe4c3b041f1819a 0x7c41ca840105c2 0x151416f833706aa) (w 0x1d3439287530b8a 0x13c00887550036 0xb82152c29112be 0x257c25f84d900e6)) (q (w 0xb5c29240738522 0x1cc18b843308ce 0xed41bb85690a26 0x18dc31c86270fae) (w 0x6b43af8839054a 0x443aa82910cb2 0xd5c0f84073809e 0x1d7c41c86570a8a))))) (q (q (q (q (w 0x6c3a687250ea6 0x132440d804f0022 0xfbc21488b2835b 0xe0c0d683eb0ba6) (w 0x192c02780c1072a 0xd541a841f18986 0x10a4228846709d6 0x2c22152c95f0982)) (q (w 0x20e40d685c50732 0x13c008801b0ebe 0x6b6264881b0c5a 0x6b424387551619) (w 0x192c0f882a505c2 0x1d5426484c30c36 0x1d6c03987570182 0x1ce3a5804f050e))) (q (q (w 0xecc3ad801b0d31 0x6b6039804f0022 0xb841c1882b0a79 0x11840d6895f08fa) (w 0xb8c17487570522 0x13c008875500e6 0x6b6329847480e7 0x1f5c18b83070c0e)) (q (w 0x130c28483370802 0x2a043af89ef084e 0x6c3a68753089a 0xa543ad855f0796) (w 0x6c1aa850883e3 0x53c00842878796 0x864477414f8796 0x26544c68287029e)))) (q (q (q (w 0x1ab41ad875b0eaa 0x6c284874f06ba 0x8fc13c414f8796 0x17bc32984750f9e) (w 0xc5c18381a90c0e 0x1d4c20089ef1176 0x1d7c19b83cb0e9a 0x8fe4ee85008353)) (q (w 0xd5411f81f10ec1 0x6c34c875b0a12 0x27bc0d6423f8796 0x1d7c3a687531572) (w 0xb844a28330835b 0x53c0d68601072a 0x1d4c2268295047e 0x40c08b87550e9a))) (q (q (w 0x109c19b84c30fae 0x6c28486990eb6 0x56c28b423f8796 0x14240a781030932) (w 0x1d3a0a7c01b0796 0x10a447c8a67047e 0x18041cf839909f2 0xcbc08b874d0ea6)) (q (w 0x109c3b0814f0206 0x130c43a801b0796 0x8fc1ac874e847f 0x8fe00d83cb0a12) (w 0xfcc06f842b0351 0xc1c1698621012e 0x14243af87d7062e 0x21d43a6832f0ea6)))))) (q (q (q (q (q (w 0x27bc21384010986 0x25bc1d7801b0796 0x257c49640df829e 0x10a406f8759085a) (w 0xb4c3218621012e 0x21d418b83071572 0x130c28484010fae 0x25bc4f783af084e)) (q (w 0x1d343a983cb0ebe 0x8fc0a7832f0036 0xf2c00d8686812f 0x257c0f88a6681bf) (w 0x1d6c11f814f0852 0x26043ab41a981be 0x25c2a1875903e2 0x22a426188750c96))) (q (q (w 0x2ae432981a9098e 0x1d3c1ac82d30c42 0x10043a9850901be 0x8fc00d83cb084e) (w 0x25e3a6814f065e 0x25c19284c10691 0x1d3c1ae86ad00c2 0x14241aa80df0eb6)) (q (w 0x53c081801b0796 0x37e00d8696812f 0x3d2081c5eb0969 0x119c18c402d805a) (w 0x20ec263414f8fae 0x18120f8c6310353 0x8fe0c285cf071e 0x21aa13cc14b0e2d)))) (q (q (q (w 0x9e434c4287850a 0xf2c14386db0f4e 0x22ea13cc783155a 0x1dec39b843b0c9e) (w 0x6140c187490eaa 0x9e429587ad02fe 0x1e9c3c1823f105e 0x151c3a388fc850f)) (q (w 0x1d543bd873704e2 0x6140c18749141e 0x19a434088c102fe 0x8fc417852b08c6) (w 0xf6c3d3878306b6 0x5fe13c87ad050e 0x28bc3d1818908bd 0x1a042f5817f15b6))) (q (q (w 0x1eb42958463096a 0x1e9c3b4823f04f2 0x20bc3aa8447088a 0xfc502417f85ba) (w 0x100c1db41838176 0x616389872107a2 0x132211fc46707e1 0x1e7c35e4279955e)) (q (w 0x4ba143c6ad0d76 0x3c30542a582b2 0x1c3c0a586d0801f 0x1af410f86c485bb) (w 0x1abc35886b70d52 0xbf602e82a485eb 0x3a4089817f0fb2 0x3a600180db01ba))))) (q (q (q (q (w 0xcc170838114b1 0xc06d80dd05fa 0x5fc4b0403382fe 0xbf40ac813085fb) (w 0xce00180db0066 0xcc07f88cd00f9 0x3a400180db02b2 0x175425a403382fe)) (q (w 0xa5409683078b4a 0x16c099412d82fe 0x114099430d82b2 0x4b2022c15907fe) (w 0xfec0018327110e 0x2c10180b3008a 0x56407382c50162 0x174099404582fe))) (q (q (w 0xd4454881fe825b 0x132425a861b0baa 0x3741868044862b 0x11600180db0066) (w 0x6d418e83bf07f1 0x2b740fc866a861b 0x139420785a5050e 0x1754261864b12b6)) (q (w 0x22e40dd8467096a 0xbf4001819d061a 0xbcc23b428786e6 0xa1e1b982fd050e) (w 0x256c19381d300a5 0x1ac14382e100a7 0x3a406e817f0556 0x36c05980e501ce)))) (q (q (q (w 0xcc022812b0006 0x854025808081d3 0x11417e812b01d2 0x36c0ac803301ca) (w 0x2042019c1130006 0x256c3bc40458912 0xa0410b82c5055e 0xe9407f404b82b2)) (q (w 0x5fc3ec82e11216 0x1ac089805281cb 0x6e4072805d15da 0x85c025847f0916) (w 0x14e0ac817b0502 0x14d43ec805d13d5 0x5fc0588003006a 0x17416a806680bb))) (q (q (w 0x864108800b0162 0x5fc17e815913a2 0x1f402d89ea80bb 0x14c17e805d01ce) (w 0x37406d81590066 0x99a019c17f0006 0x9b4405872b0ce6 0x2ec06c872702de)) (q (w 0x7d444c40538066 0xaac4d7813700ca 0x14c06e8019101a 0x5fc07580e702b2) (w 0x3640bb4019857a 0x176571886280a7 0x1ae0ad821915d9 0x36e43184c103d5))))))))) (q (q (q (q (q (q (q (q (w 0x36a072c21112a9 0x2da06dc863099a 0xaac03282c5050a 0xb6c0cd8a5b0bf2) (w 0x2a0c404817f0982 0xa9c4c7813281d3 0xcf425483450302 0x5fc26082d5117e)) (q (w 0x5ec4ad81d08337 0x12a40cd8a5b10c6 0xb5407488bf067a 0x2022074c17f0982) (w 0x5fc26089cb0bf2 0x138c4b685708337 0xcf40e781770032 0xb140fb809b016e))) (q (q (w 0x844155806501ca 0x130407482db0336 0xb141b580a88137 0x2a6153818109de) (w 0x260c254842103a1 0xcf41a284e90266 0xa9c0c084c11396 0x66e0e8880881cb)) (q (w 0x13040cd80430e85 0x60409d80e50302 0x1304074809b0152 0x29b41ae83508087) (w 0x119426482e30c36 0x5fc14a856702d2 0x2a60bf82e08137 0x1f62072c17f0fa1)))) (q (q (q (w 0x5fc43f40e982fe 0x360bf800c8337 0x1a005c17f0015 0x5fc4c6400782fe) (w 0x73e0bf84f28373 0x16d20e8c17f1329 0x5fc28541d382fe 0x4860bf812083d7)) (q (w 0x16220fac17f0bf1 0x5fc12e428782fe 0xb860bf836084bb 0x5a20f2c17f03c9) (w 0x5fc406416982fe 0xc760bf8b0c861b 0x185a198c17f0c75 0x5fc257433782fe))) (q (q (w 0xd0e0bf8580867b 0x1e200ac17f0029 0x5fc03e407982fe 0x2624130819680fb) (w 0x7fc1fe87ef0e16 0x1f5c2ea87fd03fa 0x2af435184c3096a 0xb540bc8035137e)) (q (w 0x3042e5417f852a 0x840088b1705ee 0x86171801705f2 0x840bf81130259) (w 0x119c04d82a70046 0x62441b84b48043 0x267c14a802108ca 0xa544c181cb09ce))))) (q (q (q (q (w 0x86410b82030086 0xabc54d40218422 0x1ff406781408047 0x132425a883d0baa) (w 0x29c0bc85270022 0x4dc09880410202 0x96412582508083 0x612020c2030082)) (q (w 0x4417b80c10346 0x9f41bb84e50137 0x29e058824b0d46 0x96c1d482b907ed) (w 0xfda053c0a7026e 0xb0412c81370752 0x29e2758459014e 0x40441e85d513a9))) (q (q (w 0x4cc35184c9096a 0x104053834501a6 0x279c12840418406 0x154020854103a6) (w 0x85c02182db057a 0x8401182110432 0x8e4c183068043 0x8c27380210925)) (q (w 0x10c10b820305aa 0x26a011c2a70b5e 0x86c09b80b1028a 0x84489834706ee) (w 0x10c1538435057a 0x75a010c0230b5e 0x8e1558133009a 0x146c2c382990539)))) (q (q (q (w 0x19dc1138109020e 0xc62020c18b0322 0xf2c2e4404d84c2 0x29d405087f68137) (w 0x44409840a19502 0x34e1458352814f 0x41e16482c70eee 0x1442084c25d09dd)) (q (w 0x52c391412d8522 0x2a41988a3882ff 0xbe410d83c8832f 0x65c1b783c48347) (w 0x5ac13341978662 0x65c52285490a9a 0x7820b5c2910346 0x65e083807f0072))) (q (q (w 0x143416b83811251 0x5412785688347 0x72e32b8720802b 0x24e20e9c3d305bd) (w 0xd3c1a9858b06b2 0x13241fe861b0196 0x53438e41d7820e 0x1c040a4871c8497)) (q (w 0x96e1f48648849f 0x6a628981a907d9 0x2a2130c297051d 0xa2e1fc85710712) (w 0x72214cc0d70789 0x41c00041c9820e 0xa76083858e8003 0x31a15cc1070b21)))))) (q (q (q (q (q (w 0x41c25d40c7820e 0xb260838600858f 0x181a169c10705a5 0x41c39a42db820e) (w 0xbde083860c85bf 0x161a183c1070b85 0x41c2c54331820e 0xd1e0838746868b)) (q (w 0x238a1a4c10713e1 0x41c55c4361820e 0x996083826486d7 0x7821b9c107089d) (w 0x41c20e41e1820e 0xe3e08384788713 0x43a1c9c1070ca9 0x41c19c410f820e))) (q (q (w 0xdee083837a8673 0xd8a1cac1070799 0x41c2114363820e 0x87e083821e873f) (w 0xaa05ec1070179 0x41c32e402b820e 0x7be08381ee874f 0x10209cc1070271)) (q (w 0x742244041820e 0x24019401d893a 0x1afc17a86a68013 0x21743f485ac8067) (w 0x41e0a6871d0e36 0xbd63748b010e45 0xb8c05d859710ad 0x16321d5c4e50c92)))) (q (q (q (w 0x92c35f43b58662 0xefe148853c8497 0x34a1e6c35b0f91 0xccc29440d385d2) (w 0x132430d8357069e 0x3561a280d4869f 0x1c3a1a2c4c10151 0x52c39043eb8f3a)) (q (w 0x22942f843f18dca 0x52c45d817f1032 0x5fe00d82770d8e 0x269c37185030afd) (w 0x87453580bb1126 0x6c10d827d003a 0x17c428984b50bd6 0xfc40fd817f04ee))) (q (q (w 0xed20bfc01b0296 0x38413543b5838a 0x2a2070c227145e 0x157452883ef091a) (w 0xfc60dc85af0ab6 0x27430d8467163d 0x119c04e43f38992 0x7fc0c483f287ff)) (q (w 0x12d42a985d50dc6 0x514101871d0bda 0x1c4400d8491058a 0x52c2f081430d8e) (w 0x64c07043f382fe 0x14dc25a87190bd6 0x13741dc44038036 0x15644c385130e3a))))) (q (q (q (q (w 0x2914214845308ce 0x104444781bd0e36 0x1754231868d0aa6 0x64c261864b096a) (w 0x156428989088827 0x11cc24180fb0e3a 0xfc435184130dc6 0xa5c15788190806)) (q (w 0x17841f98215058a 0x1a8c36382dd0036 0xfc60a5814302fe 0xdc1d283e11469) (w 0x83c0998137016e 0xfc40c082ab00be 0x52c0bf86a30d8e 0x7140f740378286))) (q (q (w 0x155429f85d50536 0x6c09c8099096a 0x2dc14f8554816f 0xb1205bc01b0272) (w 0x2afa0bfc2150506 0xdc00241ef8852 0xcc4221858c800b 0x89c0df81c509f6)) (q (w 0x9dc45d403782c6 0xf861a3838a8507 0x94425685130771 0x8ec38043f192f6) (w 0x240ba423b8e0e 0x78404c417581b2 0x55c25b80e883c3 0x3d409280fd0256)))) (q (q (q (w 0xc41408b0502ea 0x50c00282150f6a 0xa9c155874882af 0x4dc0788a8a87e7) (w 0x21a201c05f02ee 0x3b4045825d036e 0x21e13681370166 0x3dc05d87cd0305)) (q (w 0x18403b812301d2 0x23d40b48243010e 0x9b420189e7061a 0x444162827b050a) (w 0x3a446240778226 0x19fc00c88091442 0x57c05b86770c82 0x23d40fa82430c12))) (q (q (w 0x6c52889e7061a 0x404002827b022e 0x5da043c1130222 0x106c03b8087162a) (w 0x55c00d81110226 0x1de0028143058a 0xf1c185806f0111 0x3b4073830d0152)) (q (w 0x17c02b80b301e2 0x1dc09989bb00c2 0x15e0a18005058a 0x20fc113852d0b99) (w 0xfe2037c37709ea 0x90c15b806f007a 0xa9c15589e711ea 0x6c02b8297055e))))))) (q (q (q (q (q (q (w 0x68a01ec157000a 0xe9c33f89df067a 0x18241138285107e 0x26f202bc00702be) (w 0x23d412180570d1e 0xbf41a183f313ce 0xabc15382ab0922 0x55c00d8005052e)) (q (w 0xf2c4ba403d807a 0x145424e84490b9a 0x155a02bc8f5044e 0x4e432085750032) (w 0x18240af80570e92 0x23d400389bd0486 0x6c528807d13ce 0xa141368157022e))) (q (q (w 0x50c01e82c504f6 0x100c4d74019800a 0x4ca02bc1770052 0x6402f80570226) (w 0x50c01e82c5000a 0x6405680a68033 0x660a18005007a 0x29a01ec0d9120d)) (q (w 0x282c0bc40578162 0x9ec058803d00ae 0x157c50a867e80af 0x6c1218139043e) (w 0x279c0f288f5022e 0x34005815f0c12 0x188c528800d800e 0x55c0a1800500ae)))) (q (q (q (w 0x15e00c820f0432 0xa9c248800d0c45 0x6410c820f00ae 0x524528400d82ae) (w 0x48403140198cce 0x2a202bc0e901e6 0x22c0fb830b099e 0x5dc075805910f2)) (q (w 0x16648883c50782 0x14c25688790c05 0x107c20d84bd01d6 0x1ffc24e83190c9a) (w 0x9b40a1827d0a26 0x1a3434086370abe 0x22ac523406388c6 0x202c031406f9176))) (q (q (w 0x147c06583b480c7 0x127400e83730602 0xf1413e83cb043a 0x2341c280d70a82) (w 0x76400d806f00c6 0x83c162828504da 0x17ac2af80050286 0x89c2e6401d896a)) (q (w 0x741bb821b09c2 0x1be4375801b0abe 0x83c16282850e0a 0x1ed400c81430de2) (w 0x760a4800d000a 0x162037c41b0939 0xf1406b8aa50ae6 0x29f402b81a10436))))) (q (q (q (q (w 0x83c162801d0e0e 0x143da80190286 0xeaa00ec149001a 0x1a3a02cc33f0796) (w 0xae204802b0546 0x3ec38c819300b1 0x102401582a103e2 0x35c53c402b8e12)) (q (w 0x155a02cc21b0c92 0x89c22485750176 0xac43b805700b2 0x1c8400d86e904da) (w 0xfac10782c5050a 0x143da80190286 0x13b202bc01d001a 0x144c02e80630c5e))) (q (q (w 0xfb4121821b095a 0xbfc231868d0ade 0x29f443b84090542 0x1c841f580570e3a) (w 0xb14142801d0dd2 0x50c3da8019041e 0xadc00ec00d000a 0x16dc2ce84fa80af)) (q (w 0xf0202cc7211116 0x266c41f845909ea 0x10a4212805907d2 0x89c28d871b094e) (w 0x2724052854c80b3 0xfb410d851304fa 0x17614b84630d1a 0x21dc1f5840900b2)))) (q (q (q (w 0x6c15681e703e6 0x1ba400e8297000a 0x17ca02cc057001a 0x2bc4e4406387d2) (w 0x1de05c80ff0ae6 0x86c1fb83250e35 0x18dc1ec811b0bfe 0x3a442985ed08c6)) (q (w 0x1ba414b80770796 0x85415a83eb0062 0x74006814314a2 0x21e002805700b2) (w 0xf643cd83cb0171 0x155431b81010236 0x1ba414b85ed08c6 0x50c52883eb0062))) (q (q (w 0x15c02c801d001a 0x15e00d8087000a 0x2264a388950849 0x89c28d871b00ae) (w 0x294415a83eb010e 0xa5c006801b00b2 0x68415a4057803a 0x166006801d00ae)) (q (w 0x3fc05783a514f1 0xad442980e90172 0x854018828100b2 0x3400281430032) (w 0x89c1d34059803a 0x5241f586eb0df2 0x21c2043c6750036 0x1bd4264861b15fa)))))) (q (q (q (q (q (w 0x21c27783550292 0x21dc0f9820f00ae 0x7402c82ad001a 0x143427a8a7a814b) (w 0x52411d8285107e 0xab402b800d000a 0x166052801d00b2 0x2bd40ce800300d1)) (q (w 0x4ea001c48f0376 0xfa41e04069898a 0x115c23482e30e0a 0x90c10d842908a6) (w 0x1bf454f81930fd6 0x1c04002801b0362 0x166c37640a58292 0x29433a84b51212))) (q (q (w 0xab40f381f310ee 0x52438083eb052e 0x29e080854c814b 0xc03486750bfe) (w 0x1dc03183e701d2 0xad410a80310502 0x50c1f580a50032 0x7414b800d000a)) (q (w 0x242a001c05900ae 0xdbc29783c108b2 0x2534277825d07c6 0x16400e81f309da) (w 0x15e00280030432 0xa0442980e900ed 0x15c00c82b50062 0x7402c80030432)))) (q (q (q (w 0xe00680050286 0x15ea00ec21b04f9 0x21c37487210812 0x13c42568341035e) (w 0x20fc00e825d09de 0x95c12a824910ee 0xb14154800d02fa 0x50c002827b0432)) (q (w 0xe041d640578006 0x95c12a805707c6 0x9ec0a18219058a 0x7202bc0050006) (w 0x17202cc1490476 0x1c3c390840905fe 0x20fc43b80590dd2 0x16615482570492))) (q (q (w 0x9ec0068143058a 0x17602b80050006 0x14001827b00b1 0x1bf202cc00d00ae) (w 0x54129806383de 0x87c32586750436 0x20fc11d87050986 0xfac02b824f0036)) (q (w 0x9ec0a486f90dd6 0x3443b80050006 0x54031823080d3 0x87c32586750436) (w 0x6c11d87050986 0x1be437583eb049e 0x173200ac8770292 0x8cc11380b70e76))))) (q (q (q (q (w 0x1a4289824d002a 0xfac02b824f0036 0x340a486f90dd6 0x2c1c1c540158006) (w 0xfd425684630cd2 0x52402c80150342 0x15c12782030006 0xd1a00ac05d001a)) (q (w 0xac2fd827506ca 0xe8c1f687190a3a 0x7c417f868d01f6 0xa84384872108c6) (w 0x6a441f402b8812 0x6c15084090056 0xae002827b046e 0x1c6202cc3e904fd))) (q (q (w 0x13ec4808429092a 0x15d42bb8513095a 0x18e390801b044e 0x15d40cc82590079) (w 0x19a443a85e500c6 0xaa402c84630986 0x1ba4387802b10ee 0x50c02e8203002a)) (q (w 0x14001827b02fa 0xe0068057049e 0x3618085d909f5 0x6442c6838903c1) (w 0x7fc0e281bf0316 0x5625a85d503fa 0x53435b86a90d5e 0x13ec11a859e8057)))) (q (q (q (w 0x1914198842d011a 0x6441c785930b1a 0x7140df80fb0316 0x21d40fe87fb03fe) (w 0x1c6425a84c30baa 0xac38a87090e1e 0x2c411b801b0aa6 0x54415382c50406)) (q (w 0x50c002827b0006 0xc3401680068057 0x24007402d81b2 0xc0a8800501ae) (w 0x44c088800e807b 0xea41fd405782a2 0xaac0168057054a 0xc0a880050286))) (q (q (w 0xf0c05440598056 0x3a407b802f002e 0x15c06c802d00ca 0x50c02c8131026e) (w 0xac0018151000a 0xb6406d80a8805b 0xb1414080f112da 0xf2c17d402f81b2)) (q (w 0x1c34985210fae 0xa5c15582b707da 0x2cc0158143005e 0xc0a88005005a) (w 0x1a4a017c55f0a86 0xbf41f6804b029e 0x8c0fb404b852e 0x20140548043099a)))))))) (q (q (q (q (q (q (w 0xb14078807d00b6 0xbc01e800f0096 0x2b40a180b30bce 0xc0a88005005a) (w 0x153c0a685668047 0x3a017c2170422 0x8a003c0070016 0xc015802f00de)) (q (w 0x2b4117801c8017 0xc0a88005005a 0xbcc054401d8056 0x7628a801c8047) (w 0x2cc2af85410016 0xc0a88005005a 0x72005c02b0a86 0x1401680b30a82))) (q (q (w 0x544015855f0a86 0x24ac18b401d8006 0xfb41dc841b095a 0x118c340868d003a) (w 0x2c13682c5052e 0x50c001802b005e 0xb1414080068017 0x5440a182af14fa)) (q (w 0x534391401d805e 0xaac00340438d8a 0x134c1428045058a 0xbc00e80430016) (w 0xb4056802b0286 0x2e0018151000a 0x266c14281751279 0x5c18d401d87d2)))) (q (q (q (w 0x14a017c0fd078e 0x74003802f0012 0x50c1f482851336 0x1401680ad0056) (w 0xf200ec00302a2 0x1a82017c00501b2 0xd40d982c5024a 0x2cc1e383110152)) (q (w 0x3c0a1802f01fa 0x544002802d015a 0x5c1e340358006 0x140a180fd006a) (w 0xa6c1224017805e 0x62401240358a3e 0x80c25a85d503fe 0xbe42d48314804b))) (q (q (w 0x3bc017802505c6 0xb14101800b002e 0x2b400382ab0286 0xc0a8802b005a) (w 0xca40ee4025800a 0x1160838032807b 0x6c2318669007a 0xb14012800f0abe)) (q (w 0xac0a180070556 0x2c0a8802d015a 0xc002801701d2 0xe3c1388034804b) (w 0x130c35386af002a 0x17540fe816303fe 0x10a422f4015896a 0xe3c345856109f6))))) (q (q (q (q (w 0x1c3c38c866107b2 0x7fc00a814d06d2 0x92c022855303fa 0x1a042ea88750aa2) (w 0x12d426186370cd2 0x80c0da81ab08c6 0xd62af83cb09a6 0x6241b483ff0375)) (q (w 0x17542a881ff002a 0x92c23184b50d02 0x145409640158036 0x157c2338a31062e) (w 0x14540b587da807b 0x5ca025c31708a6 0x137440083a306d6 0x1354214804b08e2))) (q (q (w 0x6ec0c48201037a 0x1a342ea864b007a 0x1adc35480330d02 0x118c25a84c3040e) (w 0x5ec017824b029a 0x21741628297033e 0x8bc01a80150d4a 0x6c015855f015a)) (q (w 0x134c00b83cb01de 0x54401680ab003a 0x50c00280250006 0xd4435940158016) (w 0x16a426483150c36 0xb8c001800b12da 0xb400a80f1078e 0x4ca00bc02f000a)))) (q (q (q (w 0x186c2d483510dee 0xb8c0a881430992 0xf1c00b800f00b6 0x2c07882b7005e) (w 0x2b400a8281000e 0x5440158005005a 0x118c33440078006 0x15dc256838b001f)) (q (w 0x2c12587e910ba 0x1c0218151055e 0x244c07440158006 0xbc2bb86490436) (w 0x92c35b86af0272 0x540a686a90016 0x544157801b022e 0x1400180070086))) (q (q (w 0x1c3c2ff871a8007 0x1e2c982f6800b 0x2e36f814b0e35 0x2b4094809f025d) (w 0x49407283fa802b 0x1ad407e80f50166 0xc040808b002a 0x1e9414082150062)) (q (w 0x560a182ab054e 0x21418989fb0151 0x1e9410a80030d6a 0x3d42e382ab054e) (w 0x4ac093806101fe 0x1e941408031002a 0x560a182a70556 0x20f438d803f0261)))))) (w 0x1ec07a84c90176 0x1e9413d80b1058a 0x543da814300be 0x2f))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1787947744971800582),(1,1761313),(2,128646887227418),(3,247613398103517349159771635746),(4,10537328779),(5,128653061865505),(6,33800682143498843958459825928895316611495287423010),(7,369),(8,1753174),(10,70729134023864932799168545),(11,70727953414225418563436577),(12,810742502202245153),(13,442401),(15,1237139),(16,596752388493792801547799994482),(17,1040449725651321031),(19,82209907429036953385967623),(27,61479127524810860449049739063277535238),(32,284758551490926711916334432285),(34,111230473644551596780478497),(36,522480782653448234),(38,113643491678315715204800535),(39,14429339702),(40,11437499272096353927190),(42,1450038),(51,61662153550824910076674192),(53,1085480220675416200),(54,1585335794150318160),(57,8670483168435342925847),(58,1522281003132542994),(60,65288340659811394471993479),(63,2147737626),(65,544997684231725112),(68,9335137998011389780083),(71,1139543212648169648),(74,2028471242300489109506482273075206),(75,14563565622),(76,2080587798),(77,139104931954777),(78,62129386946608),(80,9298280541963820024039),(83,14429339675),(84,14228750536),(90,103365301502086),(94,2028461336663004930983957629059078),(96,14362542103),(99,123623216985037856403873802),(100,11437373171306787553299),(105,56630687948874),(106,212942008510136900825406062598),(111,16106848310),(112,93695994037013331371630617),(116,119311441690777),(129,311),(132,1085497266796888209),(135,17530678889124769464139782),(154,1044936274593112094),(158,157232310509594),(159,157232310509590),(160,157232243359766),(162,1085470876638576673),(163,123323789556871279865020458),(168,10470162465),(169,48383813427217),(178,3691274262),(181,1058472920454709362),(182,98416089710726),(183,124804368777350),(185,14905419600110310195234),(191,1121499672650973329),(194,1117010360835227670),(195,194621209362531),(199,13208413748962376736809),(203,117570065293044273113194519),(205,118211661627592),(214,62478746148992522211933150871177199670),(220,136903762043084),(228,32342455257716895141478406),(229,1116940541712662558),(230,14905446625006609326090),(231,1139547609486778482),(232,136903761952921),(233,1585314902959194137),(234,5436063761),(235,16949401429100484787227941645626523658),(241,269894505384981744420605149194),(244,8634112117636982063142),(245,112163609067634),(246,1139543212648005749),(253,136349643120670),(265,1121528812594897041),(269,14430134386),(271,309519165923802806174831886367),(277,11289920813158069854226),(278,11289920815357093109778),(279,12081062034),(280,124258908258418),(287,1657452763560935472),(289,15168364658),(291,1117024664621293736),(296,134155586650226),(301,1121514514984124530),(302,132505379938449),(304,1414234190802993194),(305,1139543212648169641),(306,8276050094276458866467115964661770),(307,124259243802738),(316,47834259308566),(321,4612231017210124361753),(323,8523368657785053610098),(325,8670933594925245292659),(328,129208120270962),(329,1117027411990839411),(330,15705333875),(332,972895731106128019),(334,1823976541990764550),(344,9334867740801054752921),(345,139103992914077),(348,1841990940500246534),(352,134705409843314),(353,16980582641),(355,500916249596007452945182747866694723174472),(356,37480390175749196260900892),(357,2332724718724998253256490438705158),(358,29922832695026112912244742),(361,1805998431794724936),(365,1824012830304206920),(366,10201022497),(367,1747451636638908488),(368,9187564034978970435768),(371,126449676247070),(376,12027736550504451858438),(378,1134992873373302814),(379,1837523629186318408),(383,563016481592795165),(384,1396182408629731369),(387,1769969634775760968),(391,1049465171511795922),(398,136904768585881),(400,1486230763086635018),(401,1486246156249423882),(406,1053959974777618547),(411,75264155635162102235725938),(412,63140865388219903370051416335550390344),(413,1855545174051389472),(418,1085497818096500936),(420,15089702383366206349318),(422,166038134939707),(423,5302231072),(424,183623811194950),(425,183623744045126),(431,12987232991552560046110),(432,31133529438102815655477258),(433,1747451636638949393),(435,58830449360938),(437,1824026575273435208),(438,1085494517279621265),(440,97863179329587),(441,309515235143798960621990723615),(442,1585329197416046624),(445,3925385792954811919891434392708540014956527622),(446,1522263958689046546),(447,1288059732145463321),(449,14295916658),(451,14161174642),(452,14351832620417824284678),(456,1657386792527921232),(457,1837523629790265373),(458,1837523629521952844),(463,123323420671525002253295648),(467,309517352276634317415055114271),(475,1540279456911474710),(476,1711436585663037500),(477,16980582581),(478,193520221159456),(479,1058472920119132274),(486,945818049456635935),(491,344102),(496,61147023387106425884889307076400316450),(501,10469457953),(502,1711436585662906428),(503,136905641074802),(504,940905462587521425004127207484),(506,1139540460714762354),(510,2147737622),(518,1139514067401695280),(519,1360219044565876774),(520,6912663594),(522,76171514199765411257778348),(523,43432857034774),(524,9298239935891034996766),(530,15436898419),(531,6174736416),(534,194620672491619),(535,194621209395299),(536,14295449714),(538,15705358563),(540,10551929453568162258970),(548,30790016974870),(549,139104932954226),(554,544983387359035417),(557,13208337187767973437495),(558,396364600662482975),(561,413),(567,1288077325875019807),(569,9187564043225575850098),(570,931039717331005828323848421448),(584,103915124400158),(590,66528238829624),(602,432),(604,12322825909438941618199),(609,420),(611,416),(612,428),(613,424),(620,139104060350578),(621,75264635322574959376261330),(623,17594266632214),(640,1139547061341495411),(642,10537295986),(644,5906235424),(647,1139547610090455154),(648,9298276030114096889970),(653,58827899101234),(657,13724936103172250435636),(660,6174670880),(667,1135044010798555251),(668,563012083009577008),(669,1139547060938580083),(670,124258907996274),(674,1585333594590093344),(677,32989308665882),(678,14429667442),(679,132503232192542),(681,6912663600),(693,139104395567219),(694,66527433523256),(695,14020088505352482938909),(696,129206979240051),(702,563013732679901276),(703,15705219186),(705,14430060658),(710,14315123789751604543522),(713,15089887040847405711394),(714,3449143),(716,1135043453391888462),(717,3547451),(720,3514641),(721,136905372278899),(722,166041961152560),(723,13208332681419566997559),(725,1139547610090717298),(728,463919145969901590),(729,136904768397426),(733,3318049),(735,14647165183078376472610),(736,83568722632727),(738,1585333595462623264),(740,139104932790386),(742,63779392602162),(744,14020088509751536082989),(746,3547439),(749,11326751249810657181730),(751,3187043),(753,129207113539698),(754,16980025458),(756,58827831918618),(757,3547447),(758,16106790942),(762,74225155981401),(763,56628808704011),(767,58827899101210),(773,80273610948638),(780,3481935),(781,3514703),(783,3187027),(788,3449175),(789,1058472916428152946),(790,3514711),(794,537328848756432790100636803217),(798,50582836731921),(799,12617969311018801094687),(803,508955141706661920),(804,118761685434482),(805,3449191),(811,66526292607008),(815,517973337956999210),(817,108203325485551235583762470),(818,1121528813870317752),(822,13208922725540399218746),(824,131947301388320),(825,517946396499173398),(826,128653330300961),(827,517972784979566618),(828,7748434218219788238904),(831,1053922586415644778),(836,183626025787466),(837,129208119345182),(840,9298280541962477576307),(842,62128581705807),(844,62128313196576),(848,13758578827),(849,10201727009),(864,183628777529423),(867,10470228001),(875,7859033637662647066764),(881,126454038577185),(897,13577938677313427013662),(915,80273610948662),(917,80273610948666),(924,1261651),(928,827030392408698227366784401439),(946,136353803870266),(958,1540278906014588953),(959,1121528813870252141),(973,14430150810),(978,1053941280395296874),(986,103365435662481),(993,1139543208419590174),(996,945799907514777631),(997,1585329197147611168),(1006,9150670557827942711496),(1014,9298280541963685331113),(1015,15703916587),(1017,3547423),(1020,1040450275608043655),(1021,166033436926000),(1025,4237642543515028428393852329292736487647182882),(1034,103914385932346),(1035,549957784193497929607120731413282958934050),(1036,103914385932318),(1037,3514721),(1052,136353803870262),(1054,3514655),(1055,1121530462063755417),(1063,139103456174248),(1065,1139543210634641553),(1068,1053905541636317214),(1070,131951059410974),(1074,126454307012635),(1081,544999334170386520),(1082,3449203),(1086,9187577553474769576146),(1092,1612345298024710199),(1093,1135043453391888414),(1094,3416435),(1095,166033436925990),(1096,13651153631026661179442),(1098,1139543212648358057),(1099,129207784136843),(1102,16979501117),(1103,139104597450987),(1105,101166680875153),(1107,16980476085),(1108,3416427),(1111,16980082797),(1117,563016481593032760),(1118,1630427866926506043),(1121,15705194700),(1124,136903694680169),(1132,15772262554),(1136,118211594494102),(1143,1121528813870252208),(1144,132502963167313),(1145,238057823666207),(1146,98967590600762),(1147,10551803340134145040406),(1149,1654811),(1150,1657386792527921231),(1160,118761685926023),(1161,15906521293),(1162,1720395),(1168,15772303565),(1170,1121530461929537689),(1176,9187564043226314358984),(1177,118761685434451),(1181,1666456664415027250),(1186,1085494518957662409),(1191,132506722107537),(1195,1504253408134668358),(1196,103375628089503363965288518),(1197,15771869323),(1199,132506923581645),(1201,1630361895557636173),(1204,127008761258150),(1205,118211594469399),(1206,1040450275608019079),(1207,136354006221005),(1211,1666466566462398514),(1212,1261643),(1213,129758144512172),(1215,6936791011218813034636),(1217,127558852821160),(1218,1121523866068074712),(1227,66526628151328),(1228,16106790966),(1229,136904768684185),(1231,16980476061),(1232,183632065585222),(1234,132502963200081),(1237,16980541613),(1239,53199119357155448965939336),(1240,108208011521560239841525790),(1242,183631797764175),(1244,1288061931168718877),(1249,9298244509318241714379),(1250,1135039612953878697),(1257,136904768684193),(1261,136904701575337),(1263,9298240006262598221958),(1267,124806650757288),(1268,972895730300936330),(1283,10469621787),(1284,101716369547318),(1288,114912589840528),(1298,1504264404861640783),(1300,15705194635),(1301,56825306493165181198278796),(1303,11437499272096421175334),(1307,1139543212648317117),(1311,11585118260682304167978),(1315,11437499272096421175318),(1317,1121530463204958380),(1318,1630433370859986986),(1320,98967590600734),(1321,15436669065),(1322,9298244509318241452204),(1326,224308023312483),(1327,1044962120431689863),(1330,1540357522304196690),(1331,1053968764360220726),(1332,1080992561818869790),(1339,111610900471954),(1340,14094139538),(1342,16980517037),(1344,9298280541963685781730),(1346,139104932790453),(1351,1630362445917470779),(1352,15435677735),(1360,1121528813870399656),(1361,11437373169657520111647),(1363,139103993348269),(1370,1139543212648169617),(1377,1139543212648112304),(1378,1121530463808970936),(1379,563012083009732650),(1390,131956831289383),(1391,139104396075196),(1395,9187564045425672847533),(1396,66526628208720),(1397,199018785882147),(1399,157240296472607),(1412,12618036865563303231567),(1415,117651435413527),(1416,131946831798330),(1421,132506654998697),(1422,183631797157967),(1425,13651540942794041221170),(1428,1053968764360220730)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2253971 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x50c451897f0f49 0x7600b80150f6a 0x5400b8143026d 0xb8c52f867e804b) (w 0x186c0998351008e 0x91c04184c90f62 0xd5412e87870f76 0x2cc07689af0116)) (q (w 0x1efc3d2820f004a 0x74136828504f6 0x1ed400180110286 0x28aa00ec017002a) (w 0x5c00e80ad0222 0x1c6a005c00b002a 0x19d400586bd029a 0x2c10d87c88017))) (q (q (w 0x19943c387bb06b6 0x561f482850e36 0x5600a84350485 0x23dc33f80090dfd) (w 0x5e48880bb01ae 0x89c2e68377078a 0x54264883d0eda 0xfa4142883f0a26)) (q (w 0x5638d87590016 0x244406b80090cfd 0xabc2ba4009878a 0x17343e08513003b) (w 0x223400483771122 0x1d643b68227098e 0x2c3b689b90dfe 0x1efc25a87f30e36)))) (q (q (q (w 0xddc2e64025802a 0x430983228057 0x42c08681d70196 0x1cf43c3807f082e) (w 0xebc38d87590016 0x113401280e9065e 0xb634c87868003 0x18d2000c0010ed9)) (q (w 0x1fc37f82190202 0xd541ae89b90d7a 0x1e1c25a85090fe6 0xf2c38d800b0eda) (w 0x1bfa017c02501d2 0x1f043b6801d1372 0x12d428985150fe6 0x1ec401787bb10e6))) (q (q (w 0x1efc38d800b0002 0x601283cb002a 0x45200ac4350486 0x1534514800901ae) (w 0x41e5821b0c92 0x1e92004c00b005a 0x25aa00eca7d0bca 0x4044e184df08b2)) (q (w 0x90c10d854d0b06 0x14241aa8b1b003a 0x54000871b0016 0x86c00b8648802b) (w 0x243dd80150796 0x1c6c00584c9107a 0x1e1a000c76d0002 0x1e5c067800b082e))))) (q (q (q (q (w 0x638d87590002 0x9dc28488f10ad9 0x20f41bf871a8013 0x1b7c3ac800b0992) (w 0xec1b340018002 0x8741b840158072 0x5e0c985a704d6 0xd644ac861f05bd)) (q (w 0x18a430c89570802 0x130c26584270a12 0x4f401d80d2803b 0x255c1ac8b090596) (w 0x3343f986290c32 0x130c26584270a12 0x9617485b1096a 0x1eca016c0cf00a1))) (q (q (w 0x1422017c7850d32 0x584100403186ca 0x20e406f403382c6 0x20f409f8720806b) (w 0x1e3201ec4c90cae 0x195c30d83b306a2 0xf6264803d0a12 0xfe06780730e9d)) (q (w 0x12e2021c3d10039 0xae432240478c36 0x42028c42f0097 0x14e05d80cf02d6) (w 0x3e401480a301b9 0x10141de405781fe 0xf2c3a0405986ae 0x132428487f30c36)))) (q (q (q (w 0xfc1fe405b896a 0x17647d807e807f 0x10c41c1862b077d 0x2ba4346833880c3) (w 0xb44202851508c6 0x1a840cd4063859e 0x230a032c11307f2 0xa544a285010336)) (q (w 0x16e1ae805a80d3 0x1be21f844111f9 0x151417b83d5073d 0x29c03f407780b2) (w 0x5b40b7826680f7 0x1f610d85051452 0x42040c0cb027d 0x10a412840838a9a))) (q (q (w 0x174425985130936 0x31415c40858386 0x9aa043c3fd0196 0x144c024408b851a) (w 0x27e0748932811b 0x19a41ea83db058d 0x70c259849a8147 0xa2459183f8814b)) (q (w 0x29e08085150772 0x2ae46c8ac303d5 0x227c2bb82c1146d 0x33c04140af897e) (w 0x284405783f68107 0x1364561808f0212 0x90c587408f897e 0x2ce1e687c4815f)))))) (q (q (q (q (q (w 0x2de3e583cb0bc5 0x265a05cc22b0a35 0x28e23186990146 0x12fc13184d904b9) (w 0x35e29880a881a7 0x366319834f0815 0x1d8a007c00f00dd 0xc0c1a8406f9622)) (q (w 0x42c1b040db860e 0x1fcc57740dd821a 0xd441e5861d078a 0x1722072c35b0c8e) (w 0xf9414340e7839e 0x1a82075c2d505ae 0x1a4405440ed8226 0x10944af879b0372))) (q (q (w 0x3c651b8ade81df 0xc3a012c3950049 0x6e2079c55d05c2 0xddc26d80f59242) (w 0xa5427d84ff0a26 0xe7406c40f78852 0x266425c83fc81b3 0x132430d874f01be)) (q (w 0x11ec4a786ac81bf 0x1d3c1aa899906ba 0xdd41ce840a81f3 0x834007821f0d32) (w 0x223c3fd818b03be 0x175c0eb83230a36 0xe2408686150c66 0x1fc1a789b90692)))) (q (q (q (w 0x20f42ea800f8066 0x132425a805b0c6e 0x33c226822708c6 0x13207dc0cb018a) (w 0xe44a7820108ce 0xdec15c835500de 0x1ca43b380770a2a 0x1404338404d8a8a)) (q (w 0x26d41e383cb01d2 0x1fc080804d0eea 0x1a0430d85d50d5e 0x132425a805b0c6e) (w 0x2ec06580c508c6 0x4407d86d10ee6 0x8a026c0bf019e 0x8e1e283c70702))) (q (q (w 0x12a026c04d082d 0xdcc27d842d038a 0x1e043c78599074e 0x130c43a82270e5e) (w 0x15d415882928097 0x281c3cd82af02b2 0x1b54025807f0202 0x31406580bf0022)) (q (w 0x1343b1844d019e 0x33c008807b07fa 0x25dc1e2404b87fa 0x13614283e9107e) (w 0x18dc2268227001d 0x20425a85d508c6 0x4402d84c9107a 0xf1c0378b1c801f))))) (q (q (q (q (w 0x1b4414283e90cca 0x31405f8011001e 0x132430d80bb019e 0x1b52007c4170096) (w 0x33c05f8011009a 0x1363b182270176 0x130c43a800f07fa 0x394370400f8096)) (q (w 0x244c1f482e30142 0x3ac19b86490792 0x2fc008821b01ce 0x12c05d8053019e) (w 0x1b52029c3fd001e 0x33c05f801104b6 0x3c02983fd0176 0xc9c02e400f8096))) (q (q (w 0x8c1e2838d0e4e 0x12e05d809712da 0x230c50483a500ad 0x15ac55a815d065a) (w 0xd743b086ad0a02 0x171426b81ad06aa 0xd441c80c10cae 0x25c226804b0022)) (q (w 0x118c31b85450d02 0x105c007875f0e9e 0x1872025c00f0e9e 0x1c9c193835111e6) (w 0xf1c1e282e3071a 0x3e43a7896d0046 0x132402385088047 0x1d3c05d80230022)))) (q (q (q (w 0x3c02580f9012e 0x8e007874f082e 0x1fbc2568349028d 0x22a402a84ef00fe) (w 0xd432b84c706aa 0x113403980cd0eb2 0x44392874b0e9e 0x3c011804f0ebe)) (q (w 0x11c20b403587fa 0xd407c84c90a12 0x1d3c011804f0022 0xfbc492400f801e) (w 0xd9c15c8a5c8047 0x131c45481c715d6 0x266c2b881d0806b 0x12e1f4899a808f))) (q (q (w 0x7f43fd842d006d 0x12d42ea84c310ea 0x7e413082c4806f 0x90427d40538406) (w 0x14c3fd8037085a 0x6440c583490c8a 0x166c1368165005a 0x42c2ca88750baa)) (q (w 0x26426184b50892 0x50c2268227006f 0xc008801b019e 0xccc04a4055801e) (w 0x1a5417282eb0c7e 0xec264862d08ba 0x16e28985cc80af 0xa14087855b0452))))))) (q (q (q (q (q (q (w 0xf2c3b283b105d6 0x1a2401d805706a2 0xb7404c84c90c36 0x1d8c3b7835b0292) (w 0x33c02a87670e52 0x3c00180110036 0x33c0a180368077 0x6c11380030022)) (q (w 0x1d9439c863e806f 0xdb431682951262 0x1abc0a081010432 0x132441e80cf029a) (w 0x15400d80030022 0x1e202bc00f0076 0xe841d286d700be 0xa2c1fc80a90e56))) (q (q (w 0x40402b895b0ae2 0xb7406781430282 0x534357821906da 0xfac264883d0076) (w 0x6c001801100aa 0x25e401a403b801e 0x434085888f0322 0xd625a85d50202)) (q (w 0xec067844d0132 0x6c00180110016 0xa34100400b801e 0x2a44b4818904d6) (w 0x33c08083fb064a 0x12d42ea84c30b2a 0x33c04c80030022 0x6c00180110522)))) (q (q (q (w 0xec005800f00c2 0x1844af80a88017 0x186c36040558522 0x1d8c04c81010992) (w 0xc008801b019e 0x2c3b7800f0016 0x1ac014872a80af 0x15fc28280a901da)) (q (w 0xec02b821906da 0x53435782dd07d6 0x152014c00b001e 0xa402b821906da) (w 0x3c0a686af0076 0x2b1c3b0400b8016 0x299c3ac875b0fde 0x1e841d387b8801f))) (q (q (w 0x89c10081610326 0x12d42ea81c7001e 0x12b44cf86ee801f 0x71c3ab865f1372) (w 0xbc06c83748053 0x2b740c98a91010e 0x804082810d02c2 0x18dc0e380290cee)) (q (w 0x1754264883d08c6 0x4007855f096a 0x64c016400f8016 0xc008801b006e) (w 0x130c2ca800f0053 0x90c06f8010801f 0xb60058435001e 0x16ac2878387045d))))) (q (q (q (q (w 0x267c52683fa805f 0x44237802c806f 0x132441e800f0486 0xd2016c00b086a) (w 0x33c04c81c70822 0x90c008802d0036 0x3c000800b086a 0x13ec1cd837c801f)) (q (w 0xddc02d402d89fe 0x1b841f483c6806b 0xc8c1a9868905c6 0xcc1a783490c2a) (w 0x2ec06580bf009a 0x130c43a84c90c36 0xee08684b50baa 0x13620b8a9104d5))) (q (q (w 0x9043c6802b0165 0x6fc0d282cd04e2 0x64c2088553145e 0x1914312802d085a) (w 0x42c01983490076 0x175443a8497021a 0x33c00880cb096a 0x1654113800f009a)) (q (w 0x20f409e800b0986 0x20c1fe400f8992 0xee03f802b8202 0xea028c16700a1) (w 0x1b043a7400f801e 0xf6c01840558202 0x186c02a807e8063 0x3e007875b0992)))) (q (q (q (w 0xa202ac1010105 0x1b043c240298206 0x2c264861b0f66 0x22c20840578202) (w 0x33c02b805b8326 0x130c2ca801b0022 0x26202bc00f0006 0x4402b805d819e)) (q (w 0x3e007801b0006 0xc00880cf00b5 0xe9c01b87b880af 0x5840c987a110ca) (w 0x19dc11381010402 0x22a425a85d5038e 0xac02dc00b098e 0x10e412180108057))) (q (q (w 0x132441e805b0056 0x146a015c00b086a 0x35202dc2230536 0x105c1cf8025017a) (w 0x185401b83210ec2 0x43408583490dde 0x1c943a98101020a 0x197c19a84630c6e)) (q (w 0x131c45481c70eae 0x223c0ca807f0016 0x299c25a83670baa 0x2c0158757038e) (w 0xd8c1ca850880bf 0x8f41f68401080a 0x3741c4829b0a36 0x223c0638205019a)))))) (q (q (q (q (q (w 0x1d5c35685a507fa 0x1a3408687250ea6 0x1754264883d08c6 0xa7c05c4061896a) (w 0x175c2ee820d02e2 0x223c1c4829d031a 0x1c943ab80cd0b4a 0x13c008810b021a)) (q (w 0xdc3b084b50baa 0x1bbc00584c71152 0x4fc0e38101020a 0xdc3b0806100e2) (w 0x1324263883d1152 0x414377804f0022 0x71c00584d70202 0x403f805f0056))) (q (q (w 0xe64213402b801e 0x9042e6837d072e 0x28bc0df81a502e6 0x10b40c984110aa6) (w 0x1914312802d087a 0x32c0198349053a 0x1654085810d044e 0x12d42ea84c310ea)) (q (w 0x130c2ca804d019e 0xac03f8227092e 0x12843ee402d8016 0x238428483550b06) (w 0x90c324821b0796 0x13602a807e8067 0x1292016c02d0075 0xd2425680131342)))) (q (q (q (w 0x92009c077014e 0x1d7c0778011018e 0x1d3c20b834f0026 0x1c943a98101021a) (w 0x1d84231868d0c6e 0x186c41e842501e2 0x1d5c26188750992 0xfc008401380fe)) (q (w 0x3c0168013009e 0xa4009c02b0016 0x8340c380a4804b 0xd243dc85d70c8a) (w 0x62c0c880370712 0x5940fe888f10ca 0x44067810100ae 0x130c2ca81c70036))) (q (q (w 0x131c45484b50baa 0x20f40a0800b0006 0x3c26b80010992 0x6c0018011019e) (w 0xa60128013029a 0x105408484870689 0x86414280230426 0x189403a84748047)) (q (w 0xb941c483490ca2 0xedc3c2810b05d6 0x8c3db83d108ba 0x1b8c35d82190156) (w 0x1a04316859500ae 0x118c26484c302ca 0xc00880cf09ae 0xa4005814d0036))))) (q (q (q (q (w 0x4c080800f004a 0xc02e8010801f 0x3e009800f0036 0x84442783f513cd) (w 0x12fc078808f042e 0x4402586d08027 0x1dcc1fe80cf017e 0x1db4336866308ce)) (q (w 0x1d2c0c984c30c96 0x2ba00dc00b0ed6 0x8e3a5800b086a 0xff4007876f0036) (w 0x17943da88f48037 0x15f2012c775102a 0xddc289863f0836 0x228c012823104a2))) (q (q (w 0x2a8c135826d043a 0x1324316876d086a 0x1dbc00584c30b2a 0x1d2c0018011019e) (w 0x53435782dd07d6 0x1dac0c9800f0036 0x96007800b0e96 0x8841eb82ef0391)) (q (w 0x9ac0f4846b0452 0x1dac3b381930cda 0x192c2ca876d0e96 0x4406780250986) (w 0x1d2c3b7801b0006 0x8a00dc00b001e 0x18f2011c3fd001e 0xae42eb820d0726)))) (q (q (q (w 0x7040cb81a7021e 0x1fc2088553002a 0x19b40f483050ec6 0x1dac39487670326) (w 0x135c261864b0eda 0x2c0118b290036 0x3c3a580c50196 0x19b4288402387fa)) (q (w 0x23d452a87ed08ce 0x228c16282a7055e 0x9ac134821d04da 0x33c35782190326) (w 0xc008814d07d6 0x192c00d80230286 0x1dac21a84c30b2a 0x6e007874b0016))) (q (q (w 0xff4007804d0e95 0x76c10485da8047 0x24c2088553045a 0x9ac13482390132) (w 0x1dac39487670326 0x1d2c0018011019e 0x130c2ca876f0046 0x1d8a012c00b001e)) (q (w 0x20541f884290b4e 0x9b445182c5052e 0x192c1358269043a 0x118c261868d0b2a) (w 0x1abc01282190326 0x440a683eb019e 0x1dac01181430006 0x6c007874b0016)))))))) (q (q (q (q (q (q (q (w 0x76c14e81cc8047 0x32c20885530072 0x1dac394813d018a 0x132441e801b092e) (w 0x96007874b0016 0xff2014c2b904c9 0x28943b14025804a 0x186c01280030022)) (q (w 0x2c3b5876f0992 0x168c3b9402b801e 0x12b41dc88f50a2a 0xb144bd8297054e) (w 0x1654134826d1146 0x1dd423184c30d1a 0x1abc07882190326 0x440a683eb019e))) (q (q (w 0xac01281430006 0x1dac00d8023084a 0x2e007874b0016 0x166c224826d00a5) (w 0x284534400f896a 0x1c6200dc723095a 0x960e380238822 0xae008835503a5)) (q (w 0x4407e8a53078d 0xf2c0718a250d92 0x186c38c87110d32 0xb613680bb0992) (w 0x9dc448809f0d91 0x1c840dc80f28073 0xe7a01cc26d0072 0x34423382b9026a)))) (q (q (q (w 0xe400880c908b6 0x1c744af80f10e46 0x1c2438a8425005a 0x132440d87110bee) (w 0x2ec26188750c96 0x28bc136822704d6 0x64c38784b50bd6 0x72a016c00b0e32)) (q (w 0xe3414c40398bda 0xddc49d88968077 0x182c19583f707f6 0x4401fc7f90076) (w 0x1c3c113803903f6 0x1a641e584c310ea 0x12e00587110e3a 0x2a1407b8aa714a1))) (q (q (w 0xe3400f83c4809b 0xddc49d8464803f 0x277c17c891113d2 0x13417a895b003e) (w 0x8fa00fc4c310ea 0x1b24135899b001e 0x132430d83d30972 0x118c33484b50bd6)) (q (w 0x7c008404d8796 0xf2c02589db009a 0xb438e85ed0d32 0x2c388870f044e) (w 0x213c0f684fa803f 0x12e44a80f10852 0xdac16d8397084d 0x224427d842d0c86))))) (q (q (q (q (w 0x1c5439085451116 0x1c8c02c84c310ea 0x2b9a026c4c91036 0x144c5628a4b057a) (w 0x11ec550842909f6 0x7c025804d0a6e 0x1c4411384c310ea 0x125c016844d0e1e)) (q (w 0x12c42c9401f8016 0xe7447e82f70a32 0xc40c7896309f6 0x216434c837508d2) (w 0x1c6438e8721044e 0x1c54384870f0e22 0x118c33484c91036 0x22a426188750c96))) (q (q (w 0x4005802d898e 0x28940084031803e 0x144c1bb887d0097 0x21641e584fb09fe) (w 0x1c6438e82270d32 0x132430d870f0e22 0xc4026c4c310ea 0xb2018c01f0016)) (q (w 0x25a4032402d809a 0x1fe405680b50c16 0xa5401c81fb0022 0x1c4438e86990796) (w 0x22bc1c8404d8016 0x1344c284670832 0xa5c08e86e90262 0xdd414781010796)))) (q (q (q (w 0x71c33b82270d32 0x1c3c388871d0bda 0x206c14a80010016 0x19a425a859b0992) (w 0xc6018801f08c6 0x12d42ea8041111d 0x4040e38036809b 0x1da027c4c71152)) (q (w 0x1c8c02d829f0b26 0xc0402686e9009e 0x146c33b87090e2a 0x17ac264881b044e) (w 0x168c550404d896a 0x1c44012804d0e42 0x414a80310e1e 0x12a00fc00b003e))) (q (q (w 0x132430d881b016e 0x34400b82788063 0x169c2fb80c900a2 0x17ac24b819305d2) (w 0x5e261864b096a 0x160c03e803b14ed 0x7ec2fa80110a9a 0x1c8434c86570796)) (q (w 0x1c44018871c8097 0xc6005868b0e32 0x222411282ed0571 0x90c05d842904d6) (w 0x17ac2fb81930066 0xce261864b096a 0xcc00882e70085 0x1c2438a872100ee)))))) (q (q (q (q (q (w 0x1a2c38c87110e1e 0xce00584c91036 0x222417180f50781 0x44121821b0852) (w 0x130c3258033002e 0x1c4438780130e46 0xc4005868b0e32 0x12c04d86988027)) (q (w 0x28fc00340318016 0xe741848209040e 0x106429c859b080a 0x1c5425a86990a52) (w 0x1c8c38e81c70e12 0x1c743878031000f 0x438885ed0016 0x24541b340318016))) (q (q (w 0x71c121821b0852 0x294424580a88067 0x179410c8853129e 0xd541ae86a70afe) (w 0x1c8401980110cae 0x1c3c38882c314fa 0xcc38740438016 0x61c1b340338016)) (q (w 0xdac1a582e90c86 0x195c1e885c5003a 0x76264881b0a8a 0x8c540801b1179) (w 0xcc008801d0e42 0x1c4438a80430e46 0x1c3c26388a9038e 0x4018801d8016)))) (q (q (q (w 0x2c386801f0026 0x8e204856e803f 0x28c008803f0e31 0xf2c38a87210072) (w 0x21d4388871d0d32 0x157c24b85ed0986 0x20fc01a8a788067 0x10b427f40358076)) (q (w 0xb6c1a886430762 0xd40088a25079e 0x1ba42038033050a 0x186c1e5871502b2) (w 0xe7426188750992 0x1c7434c85ed0a52 0xce24b800b0e22 0x56c164885d0675))) (q (q (w 0xd638e8715022e 0x173452382410a45 0xf041e383770176 0xb4c1a8867b05c6) (w 0x1c5401a86e9080e 0x186c1e58463044e 0xe7425a85eb0992 0x4438e86990a52)) (q (w 0x1b241e983dd07be 0x89c2f6855f0066 0x1c4438e86990e1e 0x154c17840338016) (w 0x183c1a8885d004e 0x36c35383d307ba 0xd7c202815b0d92 0x7c019872305ea))))) (q (q (q (q (w 0x206c30d85a10e2a 0x17b4294839d0992 0x2c388871d0d32 0x1ba4020840e804f) (w 0x1c5400f815d02b2 0x12d42ea870f0e12 0xce00580270002 0x29444d581c70119)) (q (w 0xcc0fd83bb13b6 0x1a641e5870f005a 0x400587110e3a 0x9c0008007004e) (w 0x2c38787110bda 0x146c44e8048800f 0x4a013c227038e 0x1e0038031000e))) (q (q (w 0x1c00f82bb15bd 0xbd44d28022805b 0x1c8c10c815b0dd2 0xa0a018c4630d1a) (w 0xce364872103f6 0xf2c4af82bf01e5 0x2c0a98710806b 0xf4c01a80108073)) (q (w 0x1c8c36480330072 0x1c3c01680310d4e 0x1094005801f000e 0x5640ea82f4806b) (w 0xb401886a7006a 0x2c00f80070e1e 0xf2c4e940138026 0x1b24019803908f6)))) (q (q (q (w 0xb401886a70e46 0x1a2c00f80070e1e 0x1c82018c00b0026 0xbfc01183550efe) (w 0xc40ac86e905ea 0x118c34680130d16 0x1c00f802d0e46 0x1c3a009c00b0e1e)) (q (w 0x96000800b004a 0xd7417a402d8026 0xc60ae81590d4e 0xd7401e80690021) (w 0x22019c7110d4e 0x8640ae86c903f6 0x24019801c8013 0xb40098001003e))) (q (q (w 0x1c53e87c30586 0x54c353401d8016 0x1b24390800903f6 0xce14a8a808013) (w 0x153c47784730055 0x2423d80330b66 0x1324018881b0d92 0x7400f800b0e22)) (q (w 0x1e0038013005a 0x26c2004c0030021 0xc261864b0326 0x46003800b0e32) (w 0x54400c808901a5 0x29f425f899f114e 0x3440144013800e 0x17dc30d809106f2))))))) (q (q (q (q (q (q (w 0x132403185cd0b62 0x1c3c113888b0e22 0x125c38c87150e12 0x1c8c26b872107a2) (w 0x17dc02840198016 0x16c404880d10b4e 0x18a4325871114ca 0x125c38c870f0986)) (q (w 0x4c00c872107a2 0x1c004800b0022 0x116c0e888c88023 0x4e388826d0d92) (w 0x186c38c8a250e21 0x6638e80090992 0x6200bc0170e21 0x4a00cc0070016))) (q (q (w 0x109451780e112be 0x192c25a85eb0e1e 0x640c980090986 0x2c38c80070022) (w 0x1c643878009002e 0x4601280070016 0x205a009c5e5005d 0x55420685bb040e)) (q (w 0x1c5438481171032 0x5e26188750abe 0x6608f811b0a95 0x206400b820b0819) (w 0x1c4434a80190dd2 0x12d422a85eb0602 0x1c3c1138497089a 0x2c1e880110d16)))) (q (q (q (w 0x5e2af80070012 0x12fc04488a714a1 0x1a2c29d80170e3a 0x5e00587210022) (w 0x340df829f051d 0x17ac2cd887504e2 0x89c25a84c31176 0xf4400b87231116)) (q (w 0x113400380090e42 0x1c3c24b87150e12 0x3600580110d16 0x5fc2ba853314a1) (w 0x5e2af88190566 0x74424080d70ab5 0x1b1a00cc285063a 0x15c400c86a3002e))) (q (q (w 0x5e34580030286 0xb1423382030139 0xf8200cc285063a 0xb940c5800f04de) (w 0x17043be80e10ce6 0x89c38481430d92 0x18a425a85eb0cd2 0x118c31b806d0986)) (q (w 0x15c400c400f8012 0x124438885ed001e 0x1a2c38780030286 0x742007c00b0e3a) (w 0x144c254855b064a 0x12b414783ed037a 0x10242b782a1050a 0x3c00cc6e90d8e))))) (q (q (q (q (w 0x118c34684b50b36 0x5c29b82270e46 0x2c34580070e1e 0x19ca007c011001a) (w 0x11c2e0814504da 0x64248800f08f6 0x14dc39182270006 0x1a34006870f002e)) (q (w 0x1a2c25a859b08c6 0x1c004800b0022 0x9b41a682c4801b 0x71c01b87231176) (w 0x131c45484b50baa 0x146c14b81010e42 0x19dc28d81190dd2 0xf440008143044e))) (q (q (w 0x612007c0090e42 0x10a412f853d06ee 0x17a42898a8f093a 0x4040888575095a) (w 0xc40c8037133e 0x131c4548001038e 0x3c004872107a2 0x2c003870f001a)) (q (w 0x46c00240178abe 0x2942002c00b023e 0x17b458d8a7d0bca 0x1ba40028ae906aa) (w 0x1c840088009002e 0x1c387800d001e 0x87428d40058016 0x2ba200bc29f010a)))) (q (q (q (w 0x542b281e306ba 0x5540c38a8f093e 0x16fc2c685b90bbe 0x17a428d84550602) (w 0x28fc26388a90bd6 0x71c00484b50b36 0xe0c12e894e802b 0x9b42b6867908ce)) (q (w 0x144200cc219058a 0xc7c05883670852 0x127200ec3fb0262 0x10a41368a8f0ac6) (w 0x22a42a78511058a 0x7e3918721098e 0xb14033896f0041 0x7c0c0827b0162))) (q (q (w 0x71c00e81010bfe 0x5410e80190d46 0xc0a181170922 0x1c744e283d10e2a) (w 0x1c2439180171006 0x1c84226800f0d1a 0x22a423186690002 0x2ba2001c009098e)) (q (w 0x10242b78219134a 0x1c7400186e902a2 0x1439180171006 0x19a40008709089a) (w 0x131c45484630d1a 0x3400787210012 0x4400580070e1e 0x2a3c256844a8007)))))) (q (q (q (w 0x1c3c01380130852 0x2c26388a90002 0x260c2338702800b 0x10a454086690a6e) (w 0x6c26388a9151e 0x3e005870f08c6 0x62c13980c304d1 0x19142dd859302aa)) (q (w 0x3c0c380170c86 0x10a4540804500e2 0x6c51f8a8f0046 0x1c2422680050e46) (w 0x1c3c00081c70e2a 0x17ac231868d0cd2 0x131c45484b50b36 0x1c004800b001a))) (w 0x2c38680110006 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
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
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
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
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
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
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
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
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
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
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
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
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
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
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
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
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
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
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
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
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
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
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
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
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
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
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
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
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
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
  have u32 := (R u96 Z1606 96)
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
  have u93 := (R u127 (R u96 (R u95 Z1583 95) 96) 127)
  have u91 := (R u127 (R u96 (R u95 Z1586 95) 96) 127)
  have good : Claims4 f s2253971 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R (R (R u23 (R Z1155 u7 7) 23) u31 31) u55 55),(R u48 Z2341 48),Z3620⟩,⟨Z400,(R u96 Z1437 96),Z2681,Z3858⟩,⟨Z618,(R u34 Z1800 34),Z2946,Z3957⟩,⟨(R u82 Z910 82),(R u109 Z2091 109),(R u63 Z3269 63),(R Z4106 u103 103)⟩⟩,⟨⟨(R u65 Z129 65),Z1239,(R u48 Z2456 48),Z3703⟩,⟨(R u65 Z446 65),Z1510,Z2732,Z3886⟩,⟨Z694,(R Z1874 u45 45),Z2990,(R Z3979 u79 79)⟩,⟨(R u18 Z972 18),(R u98 Z2145 98),Z3397,Z4141⟩⟩,⟨⟨(R u65 Z225 65),(R u18 Z1303 18),(R u34 (R u18 Z2560 18) 34),Z3765⟩,⟨Z519,(R u96 (R u95 Z1640 95) 96),Z2782,Z3915⟩,⟨(R (R Z750 u7 7) u31 31),(R u98 Z1938 98),Z3017,Z4010⟩,⟨(R u23 Z1027 23),(R (R Z2217 u111 111) u123 123),Z3491,Z4161⟩⟩,⟨⟨Z288,Z1349,(R Z2643 u119 119),Z3813⟩,⟨Z571,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R Z2881 u55 55),Z3936⟩,⟨(R u18 (R u1 Z833 1) 18),(R u48 Z2025 48),Z3194,(R Z4049 u91 91)⟩,⟨(R u18 Z1089 18),Z2252,Z3572,(R u18 Z1089 18)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u23 Z1189 23),(R u48 Z2345 48),Z3637⟩,⟨Z404,Z1453,Z2691,Z3866⟩,⟨Z626,(R u34 Z1813 34),(R (R Z2959 u123 123) u125 125),(R Z3961 u79 79)⟩,⟨Z917,(R u109 Z2097 109),Z3318,(R Z4110 u103 103)⟩⟩,⟨⟨Z172,Z1251,Z2488,Z3719⟩,⟨(R u65 Z452 65),(R u96 Z1539 96),(R (R Z2750 u119 119) u125 125),Z3898⟩,⟨Z711,Z1888,Z2995,(R Z3985 u93 93)⟩,⟨(R u18 Z985 18),(R u98 Z2158 98),Z3445,Z4147⟩⟩,⟨⟨(R u65 Z232 65),(R u82 Z1319 82),(R u98 (R u82 Z2586 82) 98),Z3786⟩,⟨Z528,(R u34 (R u1 Z1666 1) 34),Z2793,(R Z3919 u79 79)⟩,⟨(R u48 Z781 48),(R Z1955 u110 110),(R Z3092 u59 59),Z4016⟩,⟨(R u23 Z1039 23),(R (R Z2222 u111 111) u123 123),Z3524,Z4165⟩⟩,⟨⟨(R Z298 u66 66),(R (R Z1366 u31 31) u59 59),Z2652,Z3826⟩,⟨Z595,Z1763,Z2904,(R Z3940 u79 79)⟩,⟨(R u82 (R u65 Z859 65) 82),(R u48 Z2031 48),(R Z3199 u61 61),(R Z4058 u93 93)⟩,⟨(R u82 Z1108 82),Z2259,Z3578,(R u82 Z1108 82)⟩⟩⟩,⟨⟨⟨Z88,(R u96 Z1223 96),(R u63 (R u48 Z2392 48) 63),Z3661⟩,⟨(R u1 Z421 1),(R (R Z1470 u31 31) u61 61),Z2696,Z3875⟩,⟨(R u109 Z651 109),(R u98 Z1829 98),(R (R Z2964 u123 123) u125 125),(R (R Z3969 u79 79) u103 103)⟩,⟨(R u23 Z934 23),(R u109 Z2109 109),Z3327,Z4116⟩⟩,⟨⟨Z184,(R (R Z1283 u91 91) u93 93),Z2513,Z3745⟩,⟨Z497,Z1545,Z2757,Z3904⟩,⟨(R Z720 u110 110),(R u34 Z1906 34),Z3003,(R Z3994 u103 103)⟩,⟨(R u82 Z1000 82),Z2172,Z3463,Z4153⟩⟩,⟨⟨(R u65 Z239 65),(R u82 Z1328 82),(R (R Z2615 u55 55) u59 59),Z3793⟩,⟨Z532,(R u34 Z1723 34),Z2802,(R Z3924 u93 93)⟩,⟨(R u48 Z792 48),(R (R Z1983 u7 7) u55 55),Z3111,(R Z4039 u91 91)⟩,⟨(R (R Z1070 u87 87) u93 93),(R u48 Z2229 48),Z3540,(R (R Z1070 u87 87) u93 93)⟩⟩,⟨⟨Z353,Z1398,Z2664,Z3832⟩,⟨Z607,Z1770,(R (R Z2910 u119 119) u128 128),(R Z3945 u93 93)⟩,⟨(R u18 Z894 18),(R (R Z2059 u103 103) u112 112),(R (R (R Z3224 u110 110) u125 125) u128 128),(R Z4062 u93 93)⟩,⟨(R u82 Z1115 82),(R Z2271 u112 112),Z3591,(R u82 Z1115 82)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u96 Z1228 96),(R u48 Z2446 48),Z3684⟩,⟨(R u65 Z434 65),Z1506,(R (R Z2721 u55 55) u61 61),Z3882⟩,⟨Z674,(R u98 Z1839 98),Z2969,(R Z3975 u79 79)⟩,⟨(R (R Z964 u87 87) u91 91),(R u34 Z2122 34),Z3337,Z4120⟩⟩,⟨⟨(R u1 Z211 1),(R u18 Z1290 18),(R Z2539 u97 97),Z3760⟩,⟨(R Z510 u66 66),(R u96 (R u95 Z1634 95) 96),Z2776,Z3911⟩,⟨Z725,(R u34 Z1917 34),Z3012,Z4003⟩,⟨(R u82 Z1012 82),(R Z2195 u59 59),Z3471,Z4157⟩⟩,⟨⟨Z276,(R u82 Z1334 82),Z2623,Z3805⟩,⟨Z547,(R u98 Z1737 98),Z2870,Z3932⟩,⟨(R u96 Z815 96),(R u48 Z2016 48),(R (R Z3119 u123 123) u128 128),(R Z4045 u91 91)⟩,⟨Z1076,Z2239,Z3547,Z1076⟩⟩,⟨⟨Z389,(R Z1415 u32 32),Z2673,Z3841⟩,⟨Z614,Z1792,(R (R Z2933 u59 59) u61 61),Z3953⟩,⟨(R u82 Z903 82),Z2067,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),Z4081⟩,⟨(R u23 Z1130 23),(R (R (R (R u109 Z2325 109) u110 110) u111 111) u125 125),Z3596,(R u23 Z1130 23)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1182,(R u48 Z2342 48),Z3632⟩,⟨Z401,(R u96 Z1438 96),Z2682,Z3859⟩,⟨Z620,(R u34 Z1801 34),Z2947,Z3958⟩,⟨(R u82 Z912 82),Z2093,(R u63 (R u48 Z3270 48) 63),(R Z4107 u103 103)⟩⟩,⟨⟨(R u65 Z130 65),Z1242,(R u48 Z2458 48),Z3704⟩,⟨(R u65 Z447 65),Z1519,Z2736,Z3895⟩,⟨Z702,(R Z1877 u45 45),Z2991,(R Z3980 u79 79)⟩,⟨(R u18 Z974 18),(R u98 Z2151 98),Z3399,Z4142⟩⟩,⟨⟨(R u65 Z226 65),(R u18 Z1306 18),(R u34 (R u18 Z2561 18) 34),Z3773⟩,⟨Z522,(R u96 Z1643 96),Z2783,Z3916⟩,⟨Z777,(R u98 Z1943 98),Z3071,Z4011⟩,⟨Z1032,(R Z2218 u111 111),Z3493,Z4162⟩⟩,⟨⟨Z289,Z1355,(R (R Z2645 u119 119) u123 123),Z3816⟩,⟨Z575,Z1746,(R Z2883 u55 55),Z3937⟩,⟨(R u18 (R u1 Z836 1) 18),(R u48 Z2026 48),Z3195,(R (R Z4053 u93 93) u103 103)⟩,⟨(R u18 Z1094 18),Z2253,Z3574,(R u18 Z1094 18)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u23 Z1192 23),(R Z2354 u45 45),Z3639⟩,⟨Z405,Z1455,Z2692,Z3868⟩,⟨Z630,(R u98 Z1826 98),(R (R Z2960 u123 123) u125 125),(R Z3962 u79 79)⟩,⟨(R u23 Z922 23),(R u109 Z2102 109),Z3319,(R Z4111 u103 103)⟩⟩,⟨⟨Z174,Z1259,Z2499,Z3721⟩,⟨Z459,(R u96 Z1540 96),(R (R Z2752 u119 119) u125 125),Z3899⟩,⟨Z714,(R u109 Z1898 109),Z2997,(R Z3986 u93 93)⟩,⟨(R u82 Z997 82),(R u98 Z2163 98),Z3452,Z4148⟩⟩,⟨⟨(R u65 Z233 65),(R u82 Z1322 82),(R u98 (R u82 Z2587 82) 98),Z3787⟩,⟨Z529,(R u34 (R u1 Z1668 1) 34),Z2794,Z3920⟩,⟨(R u48 Z784 48),Z1959,(R Z3093 u59 59),(R (R Z4034 u91 91) u93 93)⟩,⟨Z1043,Z2223,Z3536,Z4166⟩⟩,⟨⟨(R (R (R Z350 u79 79) u87 87) u103 103),(R (R Z1367 u31 31) u59 59),Z2654,Z3828⟩,⟨Z599,Z1764,(R (R Z2906 u119 119) u128 128),Z3941⟩,⟨(R u82 (R u65 Z862 65) 82),Z2053,(R Z3200 u61 61),(R Z4059 u93 93)⟩,⟨(R u82 Z1109 82),Z2265,Z3579,(R u82 Z1109 82)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1224,(R u63 Z2399 63),Z3665⟩,⟨(R u1 Z423 1),(R (R Z1471 u31 31) u61 61),Z2697,Z3876⟩,⟨(R u109 Z653 109),(R u98 Z1836 98),Z2965,(R Z3970 u79 79)⟩,⟨(R u23 Z935 23),(R Z2114 u97 97),Z3328,Z4117⟩⟩,⟨⟨Z187,(R Z1286 u93 93),Z2525,Z3749⟩,⟨Z498,Z1546,Z2762,(R Z3906 u103 103)⟩,⟨(R Z721 u110 110),(R u34 Z1910 34),Z3004,Z3995⟩,⟨(R u82 Z1008 82),Z2179,Z3464,Z4154⟩⟩,⟨⟨Z244,(R u82 Z1329 82),(R (R Z2616 u55 55) u59 59),Z3799⟩,⟨Z534,(R u34 (R Z1729 u2 2) 34),Z2804,Z3926⟩,⟨(R u48 Z795 48),(R (R Z1984 u7 7) u55 55),Z3112,(R Z4042 u91 91)⟩,⟨(R (R Z1071 u87 87) u93 93),(R u48 Z2230 48),Z3542,(R (R Z1071 u87 87) u93 93)⟩⟩,⟨⟨(R Z377 u7 7),Z1402,Z2665,Z3833⟩,⟨Z611,Z1780,(R Z2911 u128 128),Z3947⟩,⟨(R u18 (R Z900 u2 2) 18),(R (R Z2061 u103 103) u112 112),(R (R Z3225 u125 125) u128 128),(R Z4063 u93 93)⟩,⟨(R u82 Z1120 82),(R Z2275 u112 112),Z3593,(R u82 Z1120 82)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z1231 u87 87),(R u48 Z2448 48),Z3686⟩,⟨(R u65 Z437 65),Z1507,(R (R Z2722 u55 55) u61 61),Z3883⟩,⟨Z675,(R u98 Z1841 98),Z2972,(R Z3976 u79 79)⟩,⟨(R Z967 u91 91),(R u34 Z2125 34),Z3339,Z4121⟩⟩,⟨⟨(R u1 Z212 1),(R u18 Z1293 18),Z2541,Z3762⟩,⟨Z512,(R u96 (R u95 Z1635 95) 96),Z2778,Z3912⟩,⟨(R Z747 u31 31),(R u34 Z1922 34),Z3013,Z4006⟩,⟨Z1021,(R Z2196 u59 59),Z3473,Z4158⟩⟩,⟨⟨Z281,Z1337,Z2630,Z3806⟩,⟨(R (R Z559 u79 79) u91 91),(R u98 Z1739 98),Z2871,Z3933⟩,⟨(R u96 Z817 96),(R u48 Z2019 48),(R (R Z3120 u123 123) u128 128),(R Z4046 u91 91)⟩,⟨(R u18 Z1077 18),(R u48 Z2240 48),Z3553,(R u18 Z1077 18)⟩⟩,⟨⟨Z391,(R u96 Z1432 96),Z2678,Z3847⟩,⟨Z615,(R (R Z1794 u97 97) u103 103),(R (R Z2934 u59 59) u61 61),Z3954⟩,⟨(R u82 Z906 82),Z2080,(R u63 Z3265 63),Z4088⟩,⟨(R (R (R u23 Z1151 23) u31 31) u55 55),(R (R (R (R u109 Z2326 109) u110 110) u111 111) u125 125),Z3602,(R (R (R u23 Z1151 23) u31 31) u55 55)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u23 Z1185 23),(R u48 Z2343 48),Z3633⟩,⟨Z402,(R u96 Z1439 96),Z2683,Z3860⟩,⟨Z621,(R u34 Z1802 34),Z2948,Z3959⟩,⟨(R u82 Z914 82),Z2094,(R u63 (R u48 Z3272 48) 63),(R Z4108 u103 103)⟩⟩,⟨⟨Z139,Z1247,(R u48 Z2459 48),Z3706⟩,⟨(R u65 Z449 65),(R Z1526 u32 32),(R (R Z2747 u119 119) u125 125),Z3896⟩,⟨Z703,(R u109 Z1886 109),Z2992,(R Z3983 u91 91)⟩,⟨(R u18 Z981 18),(R u98 Z2152 98),Z3424,Z4144⟩⟩,⟨⟨(R u65 Z227 65),Z1311,(R u98 (R u82 Z2577 82) 98),Z3774⟩,⟨Z524,(R (R u96 Z1658 96) u128 128),Z2787,Z3917⟩,⟨Z778,(R u98 Z1944 98),Z3085,Z4012⟩,⟨(R u23 Z1037 23),(R (R Z2219 u111 111) u123 123),Z3495,Z4163⟩⟩,⟨⟨Z293,(R (R Z1363 u31 31) u59 59),(R (R Z2646 u119 119) u123 123),Z3817⟩,⟨Z593,Z1751,(R Z2884 u55 55),Z3938⟩,⟨(R u18 (R u1 Z838 1) 18),(R u48 Z2028 48),Z3197,(R Z4054 u93 93)⟩,⟨(R u82 Z1103 82),Z2257,Z3575,(R u82 Z1103 82)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z1208 u32 32),(R u63 (R u48 Z2388 48) 63),Z3641⟩,⟨Z406,Z1464,Z2693,Z3873⟩,⟨Z632,(R u98 Z1827 98),(R (R Z2961 u123 123) u125 125),(R (R Z3964 u79 79) u91 91)⟩,⟨(R u23 Z924 23),(R u109 Z2103 109),Z3321,(R Z4112 u103 103)⟩⟩,⟨⟨Z175,Z1260,Z2511,Z3722⟩,⟨Z486,(R u96 Z1541 96),Z2753,(R Z3901 u91 91)⟩,⟨Z718,(R (R Z1901 u97 97) u103 103),Z2998,Z3991⟩,⟨(R u82 Z998 82),(R Z2166 u110 110),Z3460,Z4150⟩⟩,⟨⟨(R u65 Z237 65),(R u82 Z1323 82),Z2594,Z3789⟩,⟨Z530,(R u34 (R u1 Z1669 1) 34),Z2795,Z3921⟩,⟨(R u48 Z786 48),(R Z1979 u55 55),(R Z3094 u59 59),(R Z4036 u91 91)⟩,⟨Z1048,(R u48 Z2224 48),Z3538,Z4167⟩⟩,⟨⟨(R (R (R Z351 u79 79) u87 87) u103 103),Z1394,Z2655,Z3829⟩,⟨Z605,Z1765,(R (R Z2907 u119 119) u128 128),Z3942⟩,⟨(R u82 (R u65 Z864 65) 82),Z2056,(R Z3201 u61 61),(R Z4060 u93 93)⟩,⟨(R u82 Z1113 82),Z2269,Z3582,(R u82 Z1113 82)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u96 Z1225 96),(R u63 Z2401 63),Z3670⟩,⟨(R u1 Z424 1),(R (R Z1473 u31 31) u61 61),Z2699,Z3880⟩,⟨(R (R Z665 u79 79) u93 93),(R u98 Z1837 98),Z2966,(R Z3973 u79 79)⟩,⟨(R u23 Z936 23),Z2117,Z3333,Z4118⟩⟩,⟨⟨(R Z190 u66 66),(R (R Z1287 u91 91) u93 93),(R Z2537 u97 97),Z3756⟩,⟨Z504,(R Z1551 u93 93),Z2767,Z3907⟩,⟨(R Z722 u110 110),(R u34 Z1911 34),Z3007,Z3996⟩,⟨(R u82 Z1009 82),(R Z2191 u59 59),Z3465,Z4155⟩⟩,⟨⟨Z247,(R u82 Z1331 82),(R (R Z2619 u55 55) u59 59),Z3800⟩,⟨Z536,(R u98 Z1735 98),Z2805,(R Z3928 u103 103)⟩,⟨(R Z798 u32 32),Z2011,Z3113,(R Z4043 u91 91)⟩,⟨(R Z1074 u93 93),(R u48 Z2235 48),Z3543,(R Z1074 u93 93)⟩⟩,⟨⟨(R Z378 u7 7),Z1403,Z2670,Z3835⟩,⟨Z612,Z1781,Z2912,(R Z3949 u103 103)⟩,⟨(R u82 Z901 82),(R (R Z2062 u103 103) u112 112),(R (R (R Z3226 u110 110) u125 125) u128 128),(R Z4064 u93 93)⟩,⟨(R u82 Z1121 82),(R u109 Z2320 109),Z3594,(R u82 Z1121 82)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1235,(R u48 Z2450 48),Z3688⟩,⟨(R u65 Z440 65),Z1508,(R (R Z2724 u55 55) u61 61),Z3884⟩,⟨Z681,Z1850,Z2977,(R Z3977 u79 79)⟩,⟨(R (R Z969 u87 87) u91 91),(R u34 Z2128 34),Z3341,Z4122⟩⟩,⟨⟨(R u1 Z213 1),(R u18 Z1297 18),(R u34 (R u18 Z2551 18) 34),Z3763⟩,⟨Z513,(R u96 (R u95 Z1637 95) 96),Z2779,Z3913⟩,⟨(R (R Z748 u7 7) u31 31),(R u98 Z1932 98),Z3015,Z4007⟩,⟨Z1023,Z2198,Z3488,Z4159⟩⟩,⟨⟨Z282,Z1343,(R (R Z2641 u119 119) u123 123),Z3808⟩,⟨(R (R Z564 u79 79) u91 91),(R u98 Z1740 98),Z2872,Z3934⟩,⟨(R u96 Z820 96),(R u48 Z2020 48),(R (R Z3122 u123 123) u128 128),(R Z4047 u91 91)⟩,⟨(R u18 Z1083 18),(R u48 Z2241 48),Z3560,(R u18 Z1083 18)⟩⟩,⟨⟨Z395,(R u96 Z1433 96),Z2679,Z3849⟩,⟨Z616,(R (R Z1795 u97 97) u103 103),(R (R Z2935 u59 59) u61 61),Z3955⟩,⟨(R u82 Z907 82),(R Z2086 u45 45),(R u63 Z3266 63),Z4097⟩,⟨(R (R (R u23 (R Z1153 u7 7) 23) u31 31) u55 55),(R (R (R u109 Z2327 109) u110 110) u125 125),Z3603,(R (R (R u23 (R Z1153 u7 7) 23) u31 31) u55 55)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u23 Z1186 23),(R u48 Z2344 48),Z3635⟩,⟨Z403,Z1452,Z2690,Z3861⟩,⟨Z624,(R u34 Z1811 34),Z2958,Z3960⟩,⟨(R u82 (R Z916 u66 66) 82),(R u109 Z2096 109),Z3317,(R Z4109 u103 103)⟩⟩,⟨⟨Z146,Z1248,(R u48 Z2460 48),Z3716⟩,⟨(R u65 Z450 65),(R u96 Z1538 96),(R (R Z2748 u119 119) u125 125),(R Z3897 u79 79)⟩,⟨Z705,(R u109 Z1887 109),Z2994,(R Z3984 u91 91)⟩,⟨(R u18 Z983 18),(R u98 Z2157 98),Z3428,Z4146⟩⟩,⟨⟨(R u65 Z231 65),(R u82 Z1316 82),(R u98 (R u82 Z2583 82) 98),Z3784⟩,⟨Z525,(R u34 (R u1 Z1663 1) 34),Z2788,Z3918⟩,⟨Z779,(R u98 Z1950 98),Z3091,Z4014⟩,⟨(R u23 Z1038 23),(R (R Z2221 u111 111) u123 123),Z3496,Z4164⟩⟩,⟨⟨(R Z296 u66 66),(R (R Z1364 u31 31) u59 59),Z2647,Z3823⟩,⟨Z594,Z1752,Z2898,Z3939⟩,⟨(R u18 (R u1 Z840 1) 18),(R u48 Z2029 48),(R Z3198 u61 61),(R Z4057 u93 93)⟩,⟨(R u82 Z1107 82),Z2258,Z3577,(R u82 Z1107 82)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R u96 Z1222 96),(R u63 (R u48 Z2390 48) 63),Z3644⟩,⟨(R u1 Z417 1),(R (R Z1469 u31 31) u61 61),Z2694,Z3874⟩,⟨(R Z643 u45 45),(R u98 Z1828 98),(R Z2963 u125 125),(R (R Z3965 u79 79) u93 93)⟩,⟨Z926,Z2106,Z3325,(R Z4113 u103 103)⟩⟩,⟨⟨Z176,(R (R Z1282 u91 91) u93 93),Z2512,Z3724⟩,⟨Z489,(R u96 Z1542 96),Z2755,(R Z3902 u93 93)⟩,⟨(R Z719 u110 110),Z1905,Z3001,(R Z3993 u103 103)⟩,⟨(R u82 Z999 82),Z2170,Z3462,Z4152⟩⟩,⟨⟨(R u65 Z238 65),(R u82 Z1325 82),Z2598,Z3792⟩,⟨Z531,(R u34 Z1719 34),Z2799,(R Z3923 u91 91)⟩,⟨(R u48 Z790 48),(R (R Z1982 u7 7) u55 55),(R Z3096 u59 59),(R (R Z4038 u91 91) u103 103)⟩,⟨Z1059,(R u48 Z2228 48),Z3539,Z1059⟩⟩,⟨⟨(R (R (R Z352 u79 79) u87 87) u103 103),Z1397,Z2656,Z3830⟩,⟨Z606,Z1766,(R (R Z2909 u119 119) u128 128),(R Z3944 u91 91)⟩,⟨(R u82 (R u65 Z866 65) 82),(R (R Z2058 u103 103) u112 112),Z3221,(R Z4061 u93 93)⟩,⟨(R u82 Z1114 82),(R Z2270 u112 112),Z3586,(R u82 Z1114 82)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u96 Z1226 96),(R u63 Z2402 63),Z3680⟩,⟨(R u1 Z426 1),Z1500,Z2700,Z3881⟩,⟨Z671,(R u98 Z1838 98),Z2968,(R Z3974 u79 79)⟩,⟨Z953,(R u34 Z2119 34),Z3335,Z4119⟩⟩,⟨⟨(R Z191 u66 66),Z1288,(R Z2538 u97 97),Z3758⟩,⟨(R Z509 u66 66),(R u96 (R u95 Z1633 95) 96),Z2768,Z3910⟩,⟨(R Z723 u110 110),(R u34 Z1916 34),Z3010,Z4002⟩,⟨(R u82 Z1011 82),(R Z2193 u59 59),Z3467,Z4156⟩⟩,⟨⟨Z275,(R u82 Z1332 82),(R (R Z2620 u55 55) u59 59),Z3803⟩,⟨Z542,(R u98 Z1736 98),Z2859,Z3929⟩,⟨Z814,(R u48 Z2013 48),(R (R Z3118 u123 123) u128 128),(R Z4044 u91 91)⟩,⟨(R (R Z1075 u87 87) u93 93),(R u48 Z2236 48),Z3545,(R (R Z1075 u87 87) u93 93)⟩⟩,⟨⟨Z380,Z1404,Z2671,Z3837⟩,⟨Z613,Z1782,Z2932,Z3950⟩,⟨(R u82 Z902 82),Z2064,(R (R (R Z3227 u110 110) u125 125) u128 128),(R Z4079 u103 103)⟩,⟨Z1126,(R (R (R (R u109 Z2323 109) u110 110) u111 111) u125 125),Z3595,Z1126⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z1236,(R u48 Z2453 48),Z3697⟩,⟨(R u65 Z443 65),Z1509,(R (R Z2726 u55 55) u61 61),Z3885⟩,⟨Z687,Z1852,Z2978,(R Z3978 u79 79)⟩,⟨Z970,(R u34 Z2134 34),Z3395,Z4123⟩⟩,⟨⟨(R u65 Z221 65),(R u18 Z1299 18),(R u34 (R u18 Z2557 18) 34),Z3764⟩,⟨Z518,(R u96 (R u95 Z1638 95) 96),Z2781,Z3914⟩,⟨(R (R Z749 u7 7) u31 31),(R u98 Z1937 98),Z3016,Z4008⟩,⟨(R u23 Z1025 23),Z2211,Z3489,Z4160⟩⟩,⟨⟨Z287,Z1344,(R (R Z2642 u119 119) u123 123),Z3809⟩,⟨Z565,(R u98 Z1742 98),(R Z2880 u55 55),Z3935⟩,⟨Z830,Z2021,Z3177,(R Z4048 u91 91)⟩,⟨(R u18 Z1087 18),(R u48 Z2242 48),Z3566,(R u18 Z1087 18)⟩⟩,⟨⟨Z399,Z1436,Z2680,Z3854⟩,⟨Z617,Z1799,(R (R Z2938 u59 59) u61 61),Z3956⟩,⟨(R u82 Z909 82),(R Z2089 u45 45),(R u63 (R u48 Z3267 48) 63),(R Z4103 u103 103)⟩,⟨(R (R (R u23 (R Z1154 u7 7) 23) u31 31) u55 55),(R (R (R u109 Z2328 109) u111 111) u125 125),Z3613,(R (R (R u23 (R Z1154 u7 7) 23) u31 31) u55 55)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
