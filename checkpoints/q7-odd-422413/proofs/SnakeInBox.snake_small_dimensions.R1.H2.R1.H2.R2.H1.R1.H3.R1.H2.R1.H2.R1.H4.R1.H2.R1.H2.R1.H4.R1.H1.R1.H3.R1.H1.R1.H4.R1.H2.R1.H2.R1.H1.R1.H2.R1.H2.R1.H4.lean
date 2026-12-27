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
private def s2253971 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 133052988022946) (lf 127008761233574) (lf 3441023)) (node (lf 7674638256168252833928) (lf 1548465) (lf 1085497268139327664) (lf 15435874334)) (node (lf 10537361547) (lf 12322848423588720623686) (lf 8658034801) (lf 15435874405)) (node (lf 3825606697) (lf 5973286937) (lf 3162443) (lf 3825606697))) (node (node (lf 13355901063) (lf 16443187381) (lf 136905372803241) (lf 126453501706256)) (node (lf 86321931657363) (lf 1876173) (lf 66528306159701) (lf 15436374118)) (node (lf 1288081172555055126) (lf 131955422757008) (lf 3211543) (lf 136355548954736)) (node (lf 3959775243) (lf 2072789) (lf 3375457) (lf 3959775243))) (node (node (lf 9597722763) (lf 66524279136297) (lf 1941613) (lf 15369175064)) (node (lf 47832446984199) (lf 126457260597382) (lf 9298276040563618513108) (lf 16643981366)) (node (lf 319523) (lf 5973385299) (lf 3309867) (lf 319523)) (node (lf 12685025453) (lf 1585337443887546400) (lf 3391851) (lf 12685025453))) (node (node (lf 112711552966797) (lf 1414162721943142426) (lf 139104127393965) (lf 15369207836)) (node (lf 119309428007061) (lf 58829174317131) (lf 136905573990584) (lf 827470)) (node (lf 1482925) (lf 12617996332616565440534) (lf 3506487) (lf 1482925)) (node (lf 16174686381) (lf 893029) (lf 3342709) (lf 16174686381)))) (node (node (node (lf 1204363) (lf 3825639475) (lf 66527500754985) (lf 83572547584016)) (node (lf 3422773267) (lf 103366442483872) (lf 1666395641519685682) (lf 16643981342)) (node (lf 86322065875085) (lf 1712209) (lf 3187075) (lf 16242221170)) (node (lf 12416524455) (lf 136903762043081) (lf 3457359) (lf 12416524455))) (node (node (lf 110510650499207) (lf 9002857885867424759956) (lf 8855486620552901755048) (lf 136349106503696)) (node (lf 954862087519248530) (lf 47834058006599) (lf 68727597867061) (lf 16644333688)) (node (lf 2214846493) (lf 63227757748243) (lf 3408159) (lf 138555109113976)) (node (lf 129204227498123) (lf 2072733) (lf 3539297) (lf 129204227498123))) (node (node (lf 11476787339) (lf 16711622837) (lf 68727060930605) (lf 133051108442136)) (node (lf 118207768879239) (lf 14027399367) (lf 2039929) (lf 827450)) (node (lf 1368227) (lf 16443416787) (lf 3457327) (lf 1368227)) (node (lf 3288686631) (lf 1859683) (lf 3309933) (lf 3288686631))) (node (node (lf 9597698182) (lf 33539064438813) (lf 1974385) (lf 133051376877596)) (node (lf 7969822190145161576596) (lf 13758980235) (lf 14020102025498824900668) (lf 16107044942)) (node (lf 1368103) (lf 118761685926038) (lf 3440955) (lf 1368103)) (node (lf 16174686353) (lf 1941733) (lf 3424633) (lf 16174686353)))) (node (node (node (lf 4764917767) (lf 7852204085) (lf 108807751456828358694338600) (lf 10939924496)) (node (lf 12013707411) (lf 811075) (lf 134706483585203) (lf 475171)) (node (lf 10537312397) (lf 5436465169) (lf 3326211) (lf 131956831289446)) (node (lf 15637815465) (lf 136903761928345) (lf 3293523) (lf 15637815465))) (node (node (lf 110511187435657) (lf 1396146674501828646) (lf 59930565173323) (lf 10200834072)) (node (lf 47830836387863) (lf 56630151012359) (lf 136905641320661) (lf 639030)) (node (lf 2214830097) (lf 133605092925651) (lf 3522847) (lf 2214830097)) (node (lf 7315234859) (lf 778327) (lf 3359079) (lf 7315234859))) (node (node (lf 7453250302387237781643) (lf 16711622809) (lf 139104396091627) (lf 10469269532)) (node (lf 48930482233367) (lf 14564335817) (lf 13872528070710125199416) (lf 16107044922)) (node (lf 434221) (lf 2007253) (lf 3244337) (lf 434221)) (node (lf 20267221030) (lf 106994141370980030466244642) (lf 3457393) (lf 20267221030))) (node (node (lf 97316510998665) (lf 11658900734476825231388) (lf 13577380161132188991536) (lf 1335326)) (node (lf 1269787) (lf 7315529805) (lf 139104664527037) (lf 14362124374)) (node (lf 3691307015) (lf 5973401685) (lf 3277117) (lf 3691307015)) (node (lf 63225610018867) (lf 1612345848116297798) (lf 3375485) (lf 63225610018867)))) (node (node (node (lf 10134610055) (lf 12685058227) (lf 132506789404841) (lf 9664315408)) (node (lf 12013756563) (lf 1679561) (lf 1099011914909499570) (lf 14362001443)) (node (lf 18144022454295) (lf 7583965201) (lf 3514795) (lf 131957099724906)) (node (lf 1400875) (lf 1728667) (lf 3473751) (lf 1400875))) (node (node (lf 900812294652502150) (lf 1515577) (lf 129758144512170) (lf 10201096216)) (node (lf 47832446984211) (lf 118210990497927) (lf 134706483601589) (lf 15435874358)) (node (lf 10805813401) (lf 14430134419) (lf 3227941) (lf 10805813401)) (node (lf 11879686315) (lf 6376054815) (lf 3539303) (lf 11879686315))) (node (node (lf 112710479093899) (lf 32439015923739) (lf 139104127639725) (lf 10469531676)) (node (lf 101715094462601) (lf 14564270217) (lf 136905641238713) (lf 639043)) (node (lf 1482915) (lf 48934106488855) (lf 3359031) (lf 1482915)) (node (lf 7583703081) (lf 1089999767986790562) (lf 3391859) (lf 7583703081))) (node (node (lf 7674566190327676371080) (lf 16980091053) (lf 132506990739664) (lf 639006)) (node (lf 32437673615379) (lf 15906513101) (lf 25636634718) (lf 131955757547606)) (node (lf 92370185240710) (lf 8120901717) (lf 3178821) (lf 92370185240710)) (node (lf 63225610002451) (lf 128108608643271) (lf 3539325) (lf 63225610002451))))) (node (node (node (node (lf 1138823) (lf 1089970077883973778) (lf 1908841) (lf 3473791)) (node (lf 1204243) (lf 1515697) (lf 1990771) (lf 15704342558)) (node (lf 1286173) (lf 1504253957957607498) (lf 1056889) (lf 15436914790)) (node (lf 7046832169) (lf 8120901657) (lf 3342667) (lf 7046832169))) (node (node (lf 13356032135) (lf 12685058197) (lf 132506789159081) (lf 128652524994576)) (node (lf 117108257235091) (lf 1876181) (lf 66528306159669) (lf 15704809578)) (node (lf 1318945) (lf 131955422724240) (lf 3293463) (lf 138554572243056)) (node (lf 7181131819) (lf 1745053) (lf 3440993) (lf 7181131819))) (node (node (lf 11476770955) (lf 66524279136281) (lf 68727060930667) (lf 126454038577176)) (node (lf 84023517438318590189256710) (lf 1646665) (lf 9150688575524852891828) (lf 16912449590)) (node (lf 352291) (lf 7852433491) (lf 3359023) (lf 352291)) (node (lf 15906250925) (lf 1585337443887480864) (lf 3441003) (lf 15906250925))) (node (node (lf 918828892453707914) (lf 1548349) (lf 8855504637150434525356) (lf 126454307012636)) (node (lf 119309428007049) (lf 12175202411205714526218) (lf 136904768684216) (lf 1876046)) (node (lf 1876141) (lf 119311441748167) (lf 3522871) (lf 1876141)) (node (lf 132503030833297) (lf 958565) (lf 3252619) (lf 132503030833297)))) (node (node (node (lf 1335435) (lf 4094074931) (lf 66528037642313) (lf 85771570872336)) (node (lf 5570256915) (lf 581699) (lf 1666395090623021106) (lf 16912449566)) (node (lf 103914386186389) (lf 5436465229) (lf 3195139) (lf 16644874360)) (node (lf 11342766217) (lf 119311441666201) (lf 3490127) (lf 11342766217))) (node (node (lf 92919001325703) (lf 31339772796967) (lf 9150634525732254580904) (lf 138548129792016)) (node (lf 1237015) (lf 56630151028807) (lf 112434676543674628493180980) (lf 16912769148)) (node (lf 2214846489) (lf 12470386349580669698066) (lf 3440927) (lf 2214846489)) (node (lf 94569476931722) (lf 16980287645) (lf 3162467) (lf 94569476931722))) (node (node (lf 13624270987) (lf 136901614280857) (lf 110016382146554406048989228) (lf 136349643374616)) (node (lf 83573018345606) (lf 14564270279) (lf 66528306077785) (lf 1876026)) (node (lf 1400995) (lf 14295916693) (lf 3506479) (lf 1400995)) (node (lf 166029477363750) (lf 63229100089443) (lf 3342701) (lf 166029477363750))) (node (node (lf 1187857) (lf 68723570860077) (lf 62129722695761) (lf 136349911810076)) (node (lf 7969822186296669536392) (lf 129206375243915) (lf 1711438235534524476) (lf 16241279054)) (node (lf 3691323431) (lf 118761685827734) (lf 3473723) (lf 3691323431)) (node (lf 1080961228892078224) (lf 2007269) (lf 3449251) (lf 1080961228892078224)))) (node (node (node (lf 9597689991) (lf 7852236853) (lf 108807751488355205353373736) (lf 9664118800)) (node (lf 10403111059) (lf 630857) (lf 134156727894226) (lf 1335354)) (node (lf 12684861589) (lf 62127843434513) (lf 3350935) (lf 133056342933606)) (node (lf 15637881001) (lf 1117012018962530504) (lf 3342675) (lf 15637881001))) (node (node (lf 110512261177481) (lf 1396146674501828630) (lf 1630362445917470762) (lf 10939990040)) (node (lf 47832447000599) (lf 56630687883271) (lf 136905641320629) (lf 14362001462)) (node (lf 2214797329) (lf 118211795902611) (lf 3293473) (lf 2214797329)) (node (lf 4094042157) (lf 778319) (lf 3408231) (lf 4094042157))) (node (node (lf 86321394720907) (lf 33539064487979) (lf 132507057873101) (lf 10940022812)) (node (lf 48932092846103) (lf 15638077641) (lf 13872528070710125068344) (lf 16241279034)) (node (lf 10773348927599370633250) (lf 1745045) (lf 3162419) (lf 10773348927599370633250)) (node (lf 1450033) (lf 133606435250403) (lf 3482023) (lf 1450033))) (node (node (lf 114910844559501) (lf 12685058205) (lf 13577380161132188794928) (lf 442398)) (node (lf 32437673631771) (lf 14027432139) (lf 16980549821) (lf 15369683030)) (node (lf 6912663591) (lf 5973401673) (lf 3309885) (lf 6912663591)) (node (lf 63225878454323) (lf 1612345848116297766) (lf 3391869) (lf 63225878454323)))) (node (node (node (lf 11208351879) (lf 12148170901) (lf 136904835915977) (lf 117657408552976)) (node (lf 14161240211) (lf 1745097) (lf 133605831098546) (lf 14362632278)) (node (lf 10551960966121102983190) (lf 132505178579089) (lf 3547567) (lf 136355146301546)) (node (lf 3959791659) (lf 1663131) (lf 3490135) (lf 3959791659))) (node (node (lf 2885902347) (lf 31339772813337) (lf 129758144315562) (lf 10201186328)) (node (lf 30238650327047) (lf 127007083520135) (lf 139104933028053) (lf 15704342582)) (node (lf 10805813393) (lf 133605092909203) (lf 3260709) (lf 10805813393)) (node (lf 12684992683) (lf 6375989279) (lf 3178857) (lf 12684992683))) (node (node (lf 95118293082253) (lf 1414163272303001642) (lf 139104396091597) (lf 10469621788)) (node (lf 119309428007063) (lf 15638012041) (lf 136905641107641) (lf 14362001475)) (node (lf 1417385) (lf 12617996333166656897094) (lf 3408183) (lf 1417385)) (node (lf 7583703057) (lf 1876069) (lf 3424627) (lf 7583703057))) (node (node (lf 7674638247921714299016) (lf 16980091037) (lf 132506990739632) (lf 14362001438)) (node (lf 32437673615371) (lf 14027432077) (lf 8658067577) (lf 133055269191766)) (node (lf 1384489) (lf 5973385241) (lf 3293509) (lf 1384489)) (node (lf 92487031301390908245950482) (lf 127558852821190) (lf 3359103) (lf 92487031301390908245950482))))) (node (node (node (node (lf 1204359) (lf 133052920774802) (lf 66528037642343) (lf 3506559)) (node (lf 1812127763) (lf 1450145) (lf 63228563054643) (lf 16107044894)) (node (lf 33537319477275) (lf 1504253957957607494) (lf 1056881) (lf 15705350250)) (node (lf 7046897705) (lf 136903762043093) (lf 3359055) (lf 7046897705))) (node (node (lf 7305658333200028598407) (lf 16443220149) (lf 136904835670185) (lf 131951059927056)) (node (lf 99516339658901) (lf 125358554317000) (lf 68727329415221) (lf 16107462768)) (node (lf 18144022470681) (lf 1728595) (lf 3244315) (lf 136355683172466)) (node (lf 7181000715) (lf 2072781) (lf 3490145) (lf 7181000715))) (node (node (lf 13624254603) (lf 11511025036863824265240) (lf 68726792478765) (lf 128653061865496)) (node (lf 84023517546404981246148614) (lf 7047028807) (lf 9298262528114529304756) (lf 639034)) (node (lf 417827) (lf 14564368595) (lf 3408175) (lf 417827)) (node (lf 15906349229) (lf 12987084340326780502048) (lf 3457387) (lf 15906349229))) (node (node (lf 9664848010) (lf 33539064504349) (lf 9298226494919463764140) (lf 128653330300956)) (node (lf 6789122479188201341064) (lf 12175328511995280900106) (lf 2072701) (lf 15435874382)) (node (lf 1876149) (lf 118211661586583) (lf 3211577) (lf 1876149)) (node (lf 11879653521) (lf 1876195) (lf 3375481) (lf 11879653521)))) (node (node (node (lf 1335443) (lf 7852171315) (lf 66528037642281) (lf 9663922192)) (node (lf 82814444134824463330082835) (lf 614467) (lf 134706483716307) (lf 442403)) (node (lf 10537361549) (lf 5436465225) (lf 3227907) (lf 16913309820)) (node (lf 15637749927) (lf 136903762043033) (lf 3539279) (lf 15637749927))) (node (node (lf 110511187370119) (lf 31339772698647) (lf 9150666052578913616040) (lf 85772107743256)) (node (lf 17044108140563) (lf 56630687948871) (lf 112434676557187076642734132) (lf 475190)) (node (lf 2214846481) (lf 12470512450370236071954) (lf 3473695) (lf 2214846481)) (node (lf 1417261) (lf 16980222109) (lf 3309923) (lf 1417261))) (node (node (lf 11476885643) (lf 12416524441) (lf 110016824868412175078228012) (lf 138548666662936)) (node (lf 117657878806662) (lf 15638012103) (lf 66527500640313) (lf 15435874362)) (node (lf 1466531) (lf 1777877) (lf 3522863) (lf 1466531)) (node (lf 20267270186) (lf 106993846205060452603936802) (lf 3285391) (lf 20267270186))) (node (node (lf 97316511015053) (lf 68723570860061) (lf 62129722695729) (lf 138548935098396)) (node (lf 7969822190145161576584) (lf 15772246155) (lf 1711438235534458940) (lf 16643981390)) (node (lf 6912548903) (lf 118211594469526) (lf 3506491) (lf 6912548903)) (node (lf 1466419) (lf 1892455) (lf 3187075) (lf 1466419)))) (node (node (node (lf 10134560903) (lf 93091568025198314593337364) (lf 136905372803303) (lf 9664151568)) (node (lf 12013723795) (lf 696397) (lf 134156727894194) (lf 1335363)) (node (lf 12684861581) (lf 7583965261) (lf 3449251) (lf 136354877866086)) (node (lf 15637749897) (lf 977398781112287384) (lf 3359063) (lf 15637749897))) (node (node (lf 110512261243017) (lf 1396146674501730326) (lf 1630361895557480490) (lf 10200989720)) (node (lf 30238650327059) (lf 98531217821732469624815622) (lf 139104664576213) (lf 827446)) (node (lf 10625473221738958618640) (lf 16309199059) (lf 3178789) (lf 10625473221738958618640)) (node (lf 7315267629) (lf 778271) (lf 3424615) (lf 7315267629))) (node (node (lf 95117487743115) (lf 33539064487963) (lf 132507057873069) (lf 10469425180)) (node (lf 84122774184073) (lf 14027399305) (lf 13872528070709319761976) (lf 16643981370)) (node (lf 1384611) (lf 1761367) (lf 3309875) (lf 1384611)) (node (lf 3288702993) (lf 1053968771944571042) (lf 3506545) (lf 3288702993))) (node (node (lf 114910844559497) (lf 16980091061) (lf 13577380161131920359472) (lf 475166)) (node (lf 32437539397651) (lf 1679563) (lf 16980484285) (lf 126458199326806)) (node (lf 6912532487) (lf 8120901719) (lf 3350935) (lf 6912532487)) (node (lf 32439284424723) (lf 1612345848116068390) (lf 3416479) (lf 32439284424723)))) (node (node (node (lf 13355835527) (lf 16443154611) (lf 136904835915945) (lf 9664503824)) (node (lf 14161436819) (lf 1876169) (lf 2007157) (lf 1876003)) (node (lf 1288081172622204954) (lf 132505178546321) (lf 3383707) (lf 138554169589866)) (node (lf 7181017131) (lf 14161633435) (lf 3539287) (lf 7181017131))) (node (node (lf 5033385995) (lf 66524279136309) (lf 1062978719843958954) (lf 117657945423896)) (node (lf 47830836371463) (lf 127008023044231) (lf 139104933028021) (lf 16107044918)) (node (lf 10805780625) (lf 16309182611) (lf 3309861) (lf 10805780625)) (node (lf 11611234445) (lf 5973352481) (lf 3309929) (lf 11611234445))) (node (node (lf 112710479126669) (lf 1414163272303001626) (lf 139104396091565) (lf 117658213859356)) (node (lf 101715094446217) (lf 8560262142083443769480) (lf 136905574121688) (lf 1876035)) (node (lf 1482921) (lf 12617996333166656897046) (lf 3424567) (lf 1482921)) (node (lf 11216124826914660876304) (lf 827491) (lf 3473779) (lf 11216124826914660876304))) (node (node (lf 7674638256168252850316) (lf 1135011022027194524) (lf 132506990543024) (lf 827422)) (node (lf 10404224881745549475850) (lf 1941709) (lf 8658067569) (lf 136353804124246)) (node (lf 3288670247) (lf 66526426865689) (lf 3342661) (lf 3288670247)) (node (lf 92487031319405306755432466) (lf 127558852821158) (lf 3383707) (lf 92487031319405306755432466))))) (node (node (node (node (lf 1335431) (lf 1482805) (lf 62129454243881) (lf 3539327)) (node (lf 5570224147) (lf 12685090993) (lf 1666395641519816754) (lf 16241279006)) (node (lf 33537319477269) (lf 1504253957890457670) (lf 3162371) (lf 16108003440)) (node (lf 11879653543) (lf 119311441764505) (lf 3440975) (lf 11879653543))) (node (node (lf 84122371432583) (lf 16443154581) (lf 9150666052579048063176) (lf 133050571571216)) (node (lf 117108525703317) (lf 1630279) (lf 68727597867093) (lf 16241680498)) (node (lf 18144022470673) (lf 63227757764691) (lf 3359007) (lf 138554706460786)) (node (lf 90068884532266470469812234) (lf 1679517) (lf 3514795) (lf 90068884532266470469812234))) (node (node (lf 10403045515) (lf 12416622745) (lf 68727060930637) (lf 131951596797976)) (node (lf 118207768879251) (lf 7047094345) (lf 9298276040562678857908) (lf 14362001466)) (node (lf 811043) (lf 1745107) (lf 3440943) (lf 811043)) (node (lf 8707709976289488486540) (lf 1585337443484827680) (lf 3539307) (lf 8707709976289488486540))) (node (node (lf 9664848006) (lf 68723570860085) (lf 9298240007367613317292) (lf 131951865233436)) (node (lf 7969714099905612644488) (lf 15772262603) (lf 1711438235534524524) (lf 15704342606)) (node (lf 1026919682631073954) (lf 118761685926086) (lf 3391803) (lf 1026919682631073954)) (node (lf 16174686377) (lf 1908965) (lf 3408249) (lf 16174686377)))) (node (node (node (lf 89070240874630) (lf 4094107701) (lf 108807456308923179341512744) (lf 9663963152)) (node (lf 10134659219) (lf 680003) (lf 134706483716275) (lf 1335350)) (node (lf 103914386137229) (lf 7583965263) (lf 3293443) (lf 128658296356966)) (node (lf 12416589993) (lf 136903762026649) (lf 3162451) (lf 12416589993))) (node (node (lf 92919001391241) (lf 30239992635415) (lf 1925227) (lf 10200793112)) (node (lf 30238650343447) (lf 47834057990151) (lf 139104933028083) (lf 548918)) (node (lf 2214830105) (lf 14430150867) (lf 3490079) (lf 2214830105)) (node (lf 3288703019) (lf 138552693850268) (lf 3342691) (lf 3288703019))) (node (node (lf 13624500363) (lf 16711622825) (lf 110016824881924623227781164) (lf 10469228572)) (node (lf 31338296188951) (lf 13490512009) (lf 13872528070710125199448) (lf 15704342586)) (node (lf 1859747) (lf 16443449557) (lf 3178801) (lf 1859747)) (node (lf 20267270182) (lf 106994141352965631956762658) (lf 3375473) (lf 20267270182))) (node (node (lf 114910844559503) (lf 68723570810909) (lf 13577380161132188991568) (lf 286750)) (node (lf 7969822190145161560200) (lf 7315497035) (lf 16980549869) (lf 16912449614)) (node (lf 56628540153895) (lf 1777753) (lf 3522875) (lf 56628540153895)) (node (lf 32439284441139) (lf 57731273482279) (lf 3219847) (lf 32439284441139)))) (node (node (node (lf 13355786375) (lf 12416622771) (lf 132506789404873) (lf 9664225296)) (node (lf 14161207443) (lf 11953940565911115726914) (lf 134156727763122) (lf 639011)) (node (lf 6936696433977169445004) (lf 7583965257) (lf 3482023) (lf 138553901154406)) (node (lf 8560118009301034123400) (lf 1117012018828214424) (lf 3424599) (lf 8560118009301034123400))) (node (node (lf 900812294115631238) (lf 1396146124410372118) (lf 129758144512202) (lf 10201022488)) (node (lf 47830836371475) (lf 127008023060679) (lf 139104664576181) (lf 1876022)) (node (lf 88521223381137) (lf 16309215443) (lf 3195173) (lf 88521223381137)) (node (lf 7315365933) (lf 6376054863) (lf 3457383) (lf 7315365933))) (node (node (lf 95118293049483) (lf 33539064422427) (lf 139104127639757) (lf 10469457948)) (node (lf 101715094462613) (lf 15638143177) (lf 136905641238745) (lf 16912449594)) (node (lf 1417379) (lf 48934106587207) (lf 3424565) (lf 1417379)) (node (lf 7583703085) (lf 1089997568963535010) (lf 3359091) (lf 7583703085))) (node (node (lf 6493974569610265067656) (lf 12684992669) (lf 132507057856689) (lf 548894)) (node (lf 32437539397643) (lf 1712333) (lf 139104597409980) (lf 128657222615126)) (node (lf 127004935774343) (lf 5973401625) (lf 3547567) (lf 127004935774343)) (node (lf 63225878470707) (lf 1612345298024710182) (lf 3441021) (lf 63225878470707)))) (node (node (node (lf 11208417415) (lf 12416622741) (lf 136905372803273) (lf 15369109520)) (node (lf 1220629) (lf 1745101) (lf 68727597867123) (lf 1335397)) (node (lf 1288081172622204950) (lf 114912656949392) (lf 3490067) (lf 133057014022256)) (node (lf 58827831877675) (lf 14094516378) (lf 3318163) (lf 58827831877675))) (node (node (lf 5033517067) (lf 31339772715033) (lf 129207784521898) (lf 10201374744)) (node (lf 47832447049751) (lf 117661167575174) (lf 136905641074869) (lf 16241279030)) (node (lf 1335331) (lf 1744981) (lf 3326245) (lf 1335331)) (node (lf 15906218155) (lf 1585337443887546448) (lf 3342697) (lf 15906218155))) (node (node (lf 112711552868493) (lf 1414163272302936090) (lf 132507057627309) (lf 10469810204)) (node (lf 119307280490633) (lf 1663051) (lf 136905574121656) (lf 14362001486)) (node (lf 1876137) (lf 12617996333166656798742) (lf 3473719) (lf 1876137)) (node (lf 11879686289) (lf 860261) (lf 3539315) (lf 11879686289))) (node (node (lf 7674638256168252850312) (lf 1548473) (lf 132506722107568) (lf 1875998)) (node (lf 10537361555) (lf 15906480269) (lf 1056893) (lf 138552827412566)) (node (lf 3825541159) (lf 8120901705) (lf 3211591) (lf 3825541159)) (node (lf 98968060313746) (lf 127558852591782) (lf 3408255) (lf 98968060313746))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xfc2226c3e10899 0xfca395c28b0522 0xa92396c141028e 0x17f42d8472f85a2) (w 0x149e2fe85268b63 0x16d4398c5eb0a8d 0x17a62f585e88e67 0xa9239ac3d307f5)) (q (w 0x17f42a147378716 0x1ce629385a08a87 0x1cee28e85fb09f1 0x17ea39ec5fd0b41) (w 0x13e42d0873f8bfa 0x17923a1c3c50e83 0xc6430645b18b62 0x145c2db47458d0a))) (q (q (w 0x17923a4c3f70e8f 0x634216473f8e7e 0x1d36179872e8e97 0x1d3e2fd85fd0b9d) (w 0x72a3a8c51b0a61 0x181427c475382e6 0x13e428d86068eab 0x174c29645318a62)) (q (w 0x3241b547578a92 0x1d6e0d181cc8eb3 0x131a2a9c5ed0aa5 0x99c274475d8442) (w 0x11c23afc4fb0952 0xdaa3b0c1d9081a 0x4723b1c2c905a2 0x2bc08f47658eae)))) (q (q (q (w 0x85c0ff47678256 0x1dae22884788ed3 0x125a3b6c38d09c5 0x9ec36b476f895e) (w 0x1dce34d800e8ee3 0x1a2a28ec51d0be1 0x169c2d2477584f6 0x16262e985888eef)) (q (w 0x152c2c5c5a70b15 0x145628a855c8ef3 0x159a39cc7390785 0x1df6294877b8bea) (w 0x15f2349c693001d 0x1dfe29f82970a26 0x1cda300c60109f1 0xcdc1b34737870e))) (q (q (w 0x1e0e28b85488f03 0xecc33c83b90dbd 0x15662fe85588f0b 0x165a3c3c5190ac1) (w 0x1e2629585978bd6 0x17f42ca478b86be 0x1e3628a852a8b2b 0x3a3c7c0930199)) (q (w 0x174c301468f8d1e 0x15260e784f90a92 0xa922a6c51b0a99 0xdd43604791874a) (w 0x17d42f947938d66 0x14be28c852e8f2b 0xf0a3cbc38d09c1 0x59a28cc5190b4a))))) (q (q (q (q (w 0xa5a34dc6f30d36 0xfac27b45798af2 0x1aac0b3479987d2 0x144c29f46ab8e1a) (w 0x12bc270451382a6 0xf941f584948a7f 0x1e7625784948f37 0x16123cfc3d30871)) (q (w 0x17f62d085858bfa 0x14b23d0c4af09b9 0x105437a47a38b12 0x140c34447a58df2) (w 0x1ea622d847c8f4f 0x15723d5c5030d81 0x44c054455d8e62 0xfd2111c22306a6))) (q (q (w 0x140c38a4731880a 0xf941f584928f5b 0x73c3ab811e8f5f 0xe1c19983688f63) (w 0x61c0c6847e8667 0x11ec169842a8f67 0x3cc33147b588fa 0x18123dbc6cd0d02)) (q (w 0x14c408f46058b4e 0x141428187208a63 0xf9c1f584de8f73 0xb4416b847e8f77) (w 0x174628b85d08f7b 0x1efe0dd81c50875 0x1f061f482f908cd 0x1f0e13681a304bd)))) (q (q (q (w 0x1da2edc5eb0bb5 0x11ea3e2c0430092 0xecc33c47c78882 0xcbc15247c9876a) (w 0x17642fa855a8f97 0x147628e85d68f9b 0x11922ebc5e509a9 0x1e542f347cf87d2)) (q (w 0x7422f3c4d109ce 0x17b4283455d8aba 0x1f460a980010a6a 0x13420d2c19d034a) (w 0xe0c26947d38806 0x1f5e24f86888fab 0x8ca3ecc5f50bb1 0x7423e6c4870f9a))) (q (q (w 0x1f5c34547db8346 0x142428380008faf 0xf1e1c183c68a0f 0x13a2284c77b0b65) (w 0x127c24445b3893a 0x1f7e2fa85448fbb 0x68c36a45678ace 0x146e28d856e8fc3)) (q (w 0xfda2b7c2430fa9 0xf941eb47d582e6 0x145c2af43d7829e 0x124025843e8a2f) (w 0x1f9622884388fc7 0xb723c8c3a10f21 0x17b429a47e78806 0x17623f4c1530b1e)))))) (q (q (q (q (q (w 0x174c2e245d98fbe 0x145e28b85b68b8b 0x17022dbc1f704b9 0x1fae2ad85d38bea) (w 0x11e23f6c51b04b5 0x1f7c2e047ef882e 0x163e2f6858e8b83 0x16023efc40307e1)) (q (w 0x127c37745818bda 0x1fce22184ec8fe3 0x11ca3fac337073d 0x17ac2da47f78886) (w 0x1fe61a682a48b6b 0x137427182210989 0x145e28b82348443 0x100c27147fb87ea))) (q (q (w 0x18ce319800e8ffb 0x1ffe0f781f50fa1 0x200602b8277022d 0x8820aac155001d) (w 0x54a401c4dd07d6 0xf941ea477f8efe 0x57c01982a487ab 0x17562d385d48067)) (q (w 0x1d62402c33706d1 0xd4424947598e6e 0x64c2704807866a 0xb2c1b4480989ba) (w 0xbd41cf480b86da 0x13e439f84d2901b 0xf02407c49f0e7f 0xb241ff48118e82)))) (q (q (q (w 0xf4c249481385a6 0x8cc3c6811e902b 0x119617e84648f1b 0x11fa40bc1e708f5) (w 0x100c23f4819882a 0x11ec22f82a49037 0x3cc08d481d8f7a 0x1f40098038903f)) (q (w 0x115c21b40138102 0x16962ea85a48073 0x11ba2eac7870b35 0x1e2c08d4787861e) (w 0x208620c83fc8f17 0x166a411c30d0789 0x18161af84f90c0a 0x17fa412c5ff09f1))) (q (q (w 0x17ce27c85f30bea 0x15f414b45f589ce 0x17fe01380e48afb 0x2082413c5f109d1) (w 0x20860b3846702ee 0x17ee2fd873d077d 0x18122cdc5a70b35 0x146c3034605817e)) (q (w 0x20a627c82610e7b 0x158a415c2c106cd 0x8cc30385638aee 0x841b4457789f2) (w 0x158c11b402186ce 0x20ae010882a905b 0x13e2417c0bf0235 0x624271474f8e9e))))) (q (q (q (q (w 0xafa418c41d07fa 0xfec419c3fd0046 0xfec3a58400906b 0x20de20a84dc8e97) (w 0x20e60cc82df0875 0x131a14bc57b052d 0x15ee249849b043a 0x13822fdc5fb09f1)) (q (w 0x1cf427c483b871e 0x20f605f82328e7b 0x20aa39ec73d04b9 0xb9c152483f869e) (w 0x210e20a84789083 0x80a1eac14f07a9 0x5240bc4203829a 0x13061f584c082f3))) (q (q (w 0x1312261c3eb0985 0x53c1ec44c587d6 0x6ae0a581aa87b3 0x802102c14d0409) (w 0x5340ff4201829a 0x1d761f5875c83ff 0x118a263c3eb098d 0xf9c213446387d2)) (q (w 0x10a61f38428884f 0x119a216c3e70859 0xf9c215446787d2 0x1da60a687688857) (w 0x12aa207c3df081d 0xa2c15a44ab87c6 0xb9614682e4856b 0x69a171c28d05c5)))) (q (q (q (w 0xf7c20841a78286 0x104e1ef84128823 0x7f2256c3e30959 0x5140fd41fd828a) (w 0x113e1f0844e83f7 0xcb2225c3e10895 0xa3c195432d851e 0xcae0a383ce851f)) (q (w 0xf421e6c1470799 0xed43b343cf828e 0xcce063833287a3 0x1d822b7c5030add) (w 0x50c0d247618a02 0x1d9e0038820834b 0x2287c50f0001 0x142c00045118a22))) (q (q (w 0x628680008a17 0x54a046c51f0119 0x14dc0a9450d8a6a 0x14d629c81528a3f) (w 0x54a29bc53b02a5 0x155c10a41538a7a 0x14e630384f8842b 0x85227cc60309f1)) (q (w 0x169c04642158bd6 0x14ee2f685aa811b 0x147a285c5ef0a15 0x178c000451f8bde) (w 0x14d62f185348003 0x148a29bc5cd0a6d 0x167c29945238b3e 0x14f62cf85908a67))))))) (q (q (q (q (q (q (w 0xa5a287c59f0a1d 0x15d428842978b3e 0x5260a4800e8a23 0x3a0acc159001d) (w 0x4fc007414f829e 0x52e0a5800e827f 0x3a0a6c14d001d 0x1a54007415782ae)) (q (w 0x15d634f800e8aaf 0x3a2c8c671001d 0x1a9c007459f8d42 0x16ae352800e8b4f) (w 0x3a2e6c653001d 0x1a8c00745e38d52 0x3e308800e8bd7 0x59a003c00702cd))) (q (q (w 0x340b3400b8016 0x59e148832a801b 0xf3a195c2910799 0xf740b343cd8522) (w 0xcae1ee832a82cf 0xf621e6c3dd0799 0xee441743cf87ca 0x17b61dc860487b3)) (q (w 0x5322f7c3e90ecd 0x11f2301c00b000e 0x1d3c239460585fa 0x18462b182328c0f) (w 0x194e24a83490935 0x11e423f81c30f9d 0x1a562e284f88ce3 0x47c05e80b70a21)))) (q (q (q (w 0x1a7e2588836816f 0x119a303c4430c0d 0x2ac1b546a1837e 0x16f614b85bc8d47) (w 0x6dc22582970b91 0x1124223877e8897 0x1a9e221846e8d4b 0xdb2354c32506d1)) (q (w 0x15fc15a4767803a 0x15fe18785fa856b 0xa92207c185081d 0x3b21d5c3ab075a) (w 0x60426843ad832a 0xfea2fdc40d08ea 0x208615b877f882e 0xfea417c32b090d))) (q (q (w 0xb2423c4845856e 0xb4c23d4847859a 0x7a423f484988fa 0x21361e9857a9097) (w 0x1252427c3d3086d 0x21c1964851896e 0x134a429c35b06be 0x10da207c4cf081e)) (q (w 0x215e229885585ce 0xa2242cc2730015 0x13bc23c485b83d2 0x217e15b836690bb) (w 0xff2430c1010fe9 0xdaa431c401059a 0x1ce408d4865857a 0xb4416b876a8e73))))) (q (q (q (q (w 0x21a623684d090cf 0x21ae14c84170ce1 0x1222436c0ab0d51 0x23c054486f864a) (w 0xa92054c0ed01de 0x1a82438c3a70746 0x1a8621b843f05fa 0x1d52439c49d09bd)) (q (w 0x8c0bc45198a32 0xdaa011c3fd07f6 0x8a43ac2b70712 0xc6c23c48779062) (w 0x107c152487988a6 0xa9243ec22110f7 0x21121c2c389070a 0xdc41df48458836))) (q (q (w 0xfec165883490ff 0xe441c782a49103 0xd3417b872e9107 0xa6c20f82208e5f) (w 0x221e22b82a4910b 0xe2444c25109c5 0xb4c110403985ce 0xab418242218536)) (q (w 0x2236192880c9117 0x11f2447c2250989 0xcf424d48918612 0x21de1e988769127) (w 0x46a2d2c5a50785 0xbdc152411b815e 0x1a9e18786a6912b 0x13da44bc3a50709)))) (q (q (q (w 0xf4c422489988ba 0x226e22982a4908b 0x138244ec1bf0355 0xd24152489f897e) (w 0x228e22c84f69143 0xfca452c49f09d5 0x47a0b7c40902de 0xbd43fc4409817e)) (q (w 0x22a62588492914f 0x124a43bc41510ed 0x63c23f48ab866a 0xa6414f8392915b) (w 0x22c610c81fe915f 0x1d2a459c419102d 0x133a3a5c3fb05ae 0x9cc08b48b58bca))) (q (q (w 0x22e625e84e0916f 0x1e3245dc4bd09ed 0x12dc27b478d815e 0xa9417e8478917b) (w 0x230612784e2917f 0x1312461c1c309ed 0x231e26f88c5869e 0x1a92464c3c907e5)) (q (w 0x10fa465c4a9094e 0x9b427648cd87a6 0x102c20686a4919f 0x3e407d85108817) (w 0x234e10884ea91a3 0x1a3a3d4c31b0f51 0x1c35b800d0016 0xd3c1a2849291ab)))))) (q (q (q (q (q (w 0x224246cc3d311af 0x1adc46a48918882 0x236e095867291ab 0x237613b827311a9) (w 0x16c626a85b107e9 0xa9246fc30f0d61 0x236444088e185ae 0x132c273488187a6)) (q (w 0x91c12688d48997 0x4c6098864e91c7 0x2252472c1f7090d 0x7fa44ac39f068e) (w 0x126c24988e7843a 0x23ae22284e891d3 0x126a476c3370935 0x23be19b8493043a))) (q (q (w 0xcdc47781ff0935 0x23c640687f891df 0xfec200818d02f1 0x23d60b887d091e7) (w 0x10da2b3c56704b5 0x23c247bc43f113a 0x197247cc3691016 0xadc15248fb8752)) (q (w 0x5d40b687d091fb 0x24063dd870a91ff 0x8c2481c7d90911 0xf743e8490583ee) (w 0xb341b542918522 0x5cc195490785ae 0x242e279888e9213 0x10f617382fd0879)))) (q (q (q (w 0x10022b3c56703a1 0x23c2486c01b003a 0x23c61b68369056e 0xdaa487c40308e1) (w 0x241c2134911856e 0x241e20a83fc884f 0x96a40dc3091035 0x226a489c1ef04ce)) (q (w 0x1f7c26e489b8f7a 0x24563b484e08fbf 0x1da40b288e109bd 0x27448a88e183fe) (w 0x245e25784950926 0x246622b88b109ed 0x246448a88d7122d 0x12bc24a8493013a))) (q (q (w 0x124c04e88e0922f 0xafa470c8d7092a 0x6ac00188f306c6 0x57414c84530852) (w 0x27421e81ff02c2 0x23843b484df10aa 0xd8e24a8493013a 0xd72214c31308e9)) (q (w 0x3cc32d4855817e 0x10e2470c6c50cf2 0xd8c48a491988aa 0xd8e24a8493013a) (w 0x1e1a48ac30f0605 0x1fb429c47878a0a 0x2c00385a68fdb 0x1c349491b8e12))))) (q (q (q (q (w 0x2a48ec6cb0016 0x19fc003491f8cfe 0x248448f85909243 0x2476006891c923f) (w 0x247e33f800d123d 0x1d72261c3510985 0x1f3a490c4950ca6 0x248e23d847f05f2)) (q (w 0x39a492c863057d 0xc64374402d805a 0x17c04049278622 0x24a6228847a80bf) (w 0x144c495c5af02cd 0x9241278006925b 0x1fc63f886ea925f 0x1ac2498c4af09ed))) (q (q (w 0xf2c35c4933855a 0x1fc17d8062926b 0xbf423142fb80ee 0x24e62218682926f) (w 0x32a49bc93709ed 0x247a49dc3690042 0xa64191493d837e 0x63c23d43218642)) (q (w 0xc8e18783c2831f 0x1eca49fc40508e1 0x108c1fe83fb0592 0x4f401880e68f67) (w 0x6240c382889283 0x251620a847a9287 0x251e22e81e11091 0x1e424a4c2f7063d)))) (q (q (q (w 0x252e33f8947928e 0x1e424a6c5db0915 0x92426f494f883e 0xc2428c4951897a) (w 0x138c277818e92a7 0x22b20c7c4211012 0x22b633f872f0842 0x1cbc456885d09bd)) (q (w 0x247c210867f031e 0x217621088c0831f 0x22b620f867f0f21 0x63a4aac45109ed) (w 0x137a0c7c8ad12a2 0xc7415248ad849e 0x255e0d1843292a3 0x256616b82cb0e69))) (q (q (w 0x256e0ff800911ed 0xf4c249849b0966 0x256e1e9895a92bb 0x6aa478c8f1057d) (w 0xb34478495f809e 0x2544af815b0046 0x19fc002809d0132 0x201c152496187a6)) (q (w 0x25842c882bb05ce 0x258602783d30cfe 0xcee15e833b0b21 0x210415d833d0b21) (w 0x13c4b0849b0ca6 0x16424b0c3d30cfe 0x15ea4b1c33d05da 0x258c4b2c49309de)))))))) (q (q (q (q (q (q (q (w 0x10e433f829b0576 0x23c24b3c3d312c2 0x23c60028099012a 0x20d40ad89190859) (w 0x23c42c882bd0bde 0xcd424984b9096a 0xa94329843905da 0x19fc4b0843d12ce)) (q (w 0x12e44ad48f187a6 0xf4c32983310926 0x256c443857a92b7 0x213c1e9867f0676) (w 0x12d42f7488791e2 0xa7c19a84930972 0x173c2c283048bdf 0x1ec306831308de))) (q (q (w 0x1a1421685010322 0xa9442b82ff05f2 0x100c48680170bde 0x19fc3c28835057e) (w 0x11043448679054e 0x23c421f884f037e 0x13444342bf87a6 0x23c421f82bf0fea)) (q (w 0xc4418242bf87a6 0x8a17fc07b0c1a 0x152c2c582ff030e 0xa9c3f1804303a2) (w 0x23c421f81990cf2 0x1e1416782cd0592 0xafc4318169056e 0xcf44b2431387a6)))) (q (q (q (w 0xa6c15d83130b22 0x19fc478884f057e 0x20c448f42bf87a6 0x213c21f81bf0627) (w 0xf4c16582bb12c6 0x24f215dc2bf0966 0x20d421e884f083a 0xcec15d82a51082)) (q (w 0x12cc25883d30cfe 0x257415f42bb857e 0x12c433f82a505ce 0x56c011433b857e) (w 0xb2c20d831307a6 0xf4c25982bb0676 0xf4c1b142bb857e 0xcee04e81fe8627))) (q (q (w 0xaee15f82bb0625 0x7fa189c3d3122d 0xafc15d80090966 0x17be15f83d306c6) (w 0xbfc3c2c77903a1 0x247c3e081870316 0x19e40cc81bf0086 0x258c21f404382d2)) (q (w 0x17bc24d82bb0006 0x1f24021418b87a6 0x13c42787e3054e 0x6a448f841d07fa) (w 0x12cc18982bb0316 0xf4c15f85ef092a 0xa943de88308087 0xff40c3804308a6))))) (q (q (q (q (w 0x6a4427891f083a 0x194c259818b009e 0xafc15d85ef092a 0xa92021c3d30cfe) (w 0x23ca0c5c453082e 0x6a602183d30006 0x154c28641bf913a 0x6a40b081aa8577)) (q (w 0x131c20d8840857f 0x19fc19d84950ca6 0xafc27281bf109e 0x6fe021873507a6) (w 0x7fc17fc00511e5 0xf4c15f88930aa7 0x10a433c45ef8086 0x76c0e585430b9e))) (q (q (w 0x1644486807b0c1a 0x17bc28082d305b6 0x1a244a58685085a 0x126c0df868b095e) (w 0x6e40de8553092a 0x6640d482bf123e 0x10040c681690806 0x1ee021873507a6)) (q (w 0x144c1be85e10955 0x1d8426a84d103ae 0x15642e885e508e2 0x18bc12182310abe) (w 0x19bc479801f01d6 0x140420081690cfa 0x7b410b821b0ce6 0xb6c10384b7092a)))) (q (q (q (w 0x1a14216874b123e 0xc4c22884590d12 0x100c241867f09ca 0x10c39a8401031a) (w 0xf4c03d84390882 0xf4c021855281d7 0x10b414d84c7092a 0x10c39a8401031a)) (q (w 0x3ac21e846702c2 0x3ae1e9807b0872 0x106c15284b11155 0x10c39a867f01d6) (w 0x3ae1e9807b087a 0x62c48f84b91155 0x63433f80eb1232 0x10e402187350802))) (q (q (w 0xa92021c3d300f6 0x138c344407b8836 0x1ca2075c36f06ea 0x13e20c5c4ff0a06) (w 0x10b20c6c3cb0e92 0xddc32541a985a6 0xe0c31e41bd86ea 0xafe1c1862e837f)) (q (w 0x874248809d0405 0x6f40df86fc8407 0xd9c166882a837b 0x9dc139891e837f) (w 0x8f40f7857686fb 0xac06480ec8707 0x79c0f0891e8057 0x124c04a88e68853)))))) (q (q (q (q (q (w 0x194c46b833106d2 0x93c124891e8923 0x135602186868957 0x248c26f834f1135) (w 0x1084491454389c6 0x46e092811a8aa7 0x24bc005800d0bd5 0x49612782490e0a)) (q (w 0x1566282858909f1 0xb943c1803f0399 0x21fc2bc858109f2 0xf7c2238741051a) (w 0x1d3c282847508e6 0x156418183050552 0x181c18785050766 0x15fc358403f861e))) (q (q (w 0xdbc44187c90f56 0x7a403886bd01de 0x1e3a2acc05d0d6e 0xb6407280790032) (w 0x1adc43843938726 0x23522f7c3910b03 0xf02303c1e703c2 0xdbc08e85270b42)) (q (w 0x181a394c12901e6 0x1b0c35e845b1176 0x1ca639484ff0a0a 0x220c3e485ef0caa) (w 0x1ab433982810d6e 0x19cc14087288bdf 0x237c35e47298d5a 0x1ca42c086548e93)))) (q (q (q (w 0x219c35e45818532 0x13fc28286bb0d86 0x16840e683c10346 0x47c29685270f06) (w 0x19cc35b834d054a 0x2c4095836f0d5a 0x1adc2c083850d66 0x17bc31a867303a6)) (q (w 0x237c23a45818f92 0x141439d85cf0bdf 0x169423a47298d7a 0x77c309812d0632) (w 0x100c0e987288b4b 0x16043e4828309c6 0x107c25f82a48e53 0x138435b87290c0e))) (q (q (w 0x12fe141858109c6 0x6840cd80f911fd 0x14bc0e681cf023a 0x13fc27c87550f06) (w 0x12f435c812d0d86 0x181c20a8613040e 0x1ad434686af03d2 0x21c432a472983a6)) (q (w 0x1d2e35b811d01e6 0x1ab43e484bf0532 0x17442f7478f8ce6 0x4822f7c5050a5a) (w 0x3a408b80ab01e2 0x4ac32a863500ba 0x7ac2f7878f0252 0xa040e98161044e))))) (q (q (q (q (w 0x1af40c884bf0806 0x138c14287c90e52 0x1ab4141858109c2 0x169446a41eb8ce6) (w 0x1ca435e850503d6 0x138c20181910f92 0xa0c0e9858109c2 0x14620f5c6ad0ce6)) (q (w 0x12fe28086130632 0x16060ef81e511a9 0x160430384bf0d79 0x19cc09681eb0d82) (w 0xda25fc5810c26 0x3bc0748075002a 0x16a43a8874a80eb 0x18d22d2c12b078e))) (q (q (w 0xa6c1a985a500ea 0x1d635b872f0612 0x1aca2d2c0a501dd 0x17be05580b10ec6) (w 0xf1c2d48751023e 0xb542d286350256 0xa0c03a82a5075e 0x12fc0ae86c10d5a)) (q (w 0x1eac14286730f92 0x1adc397830903d6 0xea432a407585ee 0x18d21e3c0f3075f) (w 0xb5405585ef01da 0x18d42d286548bdf 0x17bc39c812b0252 0x1e4418487c905aa)))) (q (q (q (w 0x1adc3978075078e 0x1f2425f86ad0506 0x7ac3d582850ce6 0x1af40f4861280eb) (w 0xb561e183230622 0x1ac21e3c49d0451 0x7ac3d587c905aa 0x7ac3d587c90e82)) (q (w 0x16941c5839285ab 0x21c4052829b0062 0x19540528559022e 0x4ac09486130c6a) (w 0x1adc03a82d5025a 0x12fc0f582810506 0x1d614286730f92 0x19ca0f5c0f30239))) (q (q (w 0x92c2d242d5825a 0xd4448543939106 0x11961f48464897f 0x180a2acc4fd0fed) (w 0x13ec45245ef801a 0x181e27e87f28c07 0x21fa394c3b910a9 0xa7444247398762)) (q (w 0x10261dc84088e83 0xc8a148c1470521 0x1ebc2bd43238a0a 0x1a9e28286a68af7) (w 0xe4a2a9c15b0aa5 0x13ec407439382ca 0x1e3e0b1881c8e97 0x17ea2bfc5050afd))))))) (q (q (q (q (q (q (w 0xf8435245fb8a02 0x102e1ef840a8d4b 0x23fa3e0c3e11195 0xee405b47f38282) (w 0xfe27e803e816f 0x196032800300cd 0x2452033c4ff0e71 0xecc19143b98766)) (q (w 0x15fe1d9857e8647 0x19b201fc3b1007d 0x1b2c48e43b18252 0x194c26384948e73) (w 0x1d9e00c87668fef 0x203e39a83d31065 0x19e240ec3cb07e5 0xa643e748338622))) (q (q (w 0x210615683f48f9f 0x11ea427c5af0799 0x10aa42ac3e707d2 0xab433c442b8f9e) (w 0xff4431842c8f9f 0x147c2b28244885b 0x147e1878678848b 0x159621c895f086d)) (q (w 0x119a433c28709ed 0x1c92233c439087a 0x178a43fc713080a 0x1c2c003800b001a) (w 0x100649284008bc7 0x221637d849f0dfd 0x1c2c384849f0e19 0x2c006814e8e1b)))) (q (q (q (w 0x522443c3e5000e 0xd242624149801a 0x131624f86c08693 0x82449c40509a1) (w 0xb2c3fc489b866e 0xe5a44ec36906da 0xda41b6834d0596 0xb4c16884e2872f)) (q (w 0x119c0e18438914b 0x22ee0ed860c9157 0x180a215c42b1245 0x1a0a2f9c4fb0be6) (w 0x138a021c6870086 0x93c20e84df118a 0x232e0fb8232918b 0x137c4568249110d))) (q (q (w 0x13402787f4915b 0x2c00385ea809b 0x52a027c705001a 0x1ac2382c00d000e) (w 0x11ea46bc6e502e6 0x11fa278c4df09e2 0x108446fc4e30e5e 0x237a473c15f03ce)) (q (w 0x24044a784c91202 0x11dc26f48df8992 0x8a23bc8df09ee 0x17640e548f1882a) (w 0xf2c0b985d9890e 0x1d40fb88f10b3e 0x7840d1888703a6 0x52c3f2804f0d26))))) (q (q (q (q (w 0x3400580071236 0xfac25784bd110e 0x7844738477093a 0x100c439447791be) (w 0x176c1f98693890e 0x15a41e581730e8e 0x23c412d859f0ad6 0x1f9402781f70346)) (q (w 0x246c0a5873904c6 0x1c44385ef0f3a 0x1324480800d0016 0x235423b827504f2) (w 0x21ce23b827504f2 0x215423c81e9063d 0xa7415083e707d2 0x237e25784de8543))) (q (q (w 0x21cc0f3842109e1 0x1fac118447788ee 0x253a278c17312ae 0xf2c27847eb87d2) (w 0x167c39c84f183ee 0x1e742d387eb0046 0x17bc0068007009e 0x117446a88870016)) (q (w 0x8e41f4844108a2 0x1fae23b824f0492 0x104c17783430b79 0x122c24382c50306) (w 0x72c1f983f7086a 0x1e0c1e581a309e2 0x1f642af85c50e8e 0x5cc0fb82310ab6)))) (q (q (q (w 0x13c43f2812489e3 0x1e7448d87390ab7 0x52c2ba85570b3e 0x8e42648469029a) (w 0x924127888711aa 0x156c48d414d88ee 0x11a43b481ab0f3a 0x221c46a82390992)) (q (w 0x1b2c23b8249049e 0x1c1ed86dd0e06 0x11dc1278249029a 0x4944338928829b) (w 0x1da43ce891b09e2 0xf9c36e87030e72 0x53400583eb07b6 0x1fac11c84c908d2))) (q (q (w 0x924127888711aa 0xa1c23d412588ee 0x1fac092800d07ce 0x13dc23b8249049e) (w 0x1fac092800d07d6 0x23c423b824f0492 0x11dc124824f110e 0x2fc057863c824b)) (q (w 0x13dc26c847a829b 0x49413c81e108ee 0x5cc3fd41258fd6 0xa1e05583688357) (w 0x53431a80b10d65 0x536005800e8163 0xc0a1edc00d1235 0x23e223bc1cd0ef2)))))) (q (q (q (q (q (w 0xb5c3c044d9866e 0xb443c044f1859a 0xfe40df45578592 0xa9445388070f02) (w 0xcdc40687f509e2 0x167e27e84f88ab7 0xa222dec0bf0469 0x145409182310472)) (q (w 0x98c12b8601023a 0x46e079811a8ef3 0x2143f5c1f5046d 0x5fc10881528ff7) (w 0x1074460417f87c6 0x219e0b581ce901b 0x158c26883ef1209 0xfbe39d85390bca))) (q (q (w 0x21ce1f583e709b9 0x1d6c35d81730e1d 0x110c4ab470f839e 0x23063e4873a914f) (w 0x1132411c37f1045 0x11d423883150362 0xc5626583be8363 0x1136120823d0a25)) (q (w 0x1dca265c3b90dbd 0xb7c26546df85da 0x10140b983f28997 0x1bec44288e48ee7) (w 0x239e2e2843291cb 0x141a3f4c7e9051d 0x105426f48ff81f6 0x1f1e20187c69203)))) (q (q (q (w 0x1a6a485c36f0d3d 0x1382486c27304ee 0x141a48ac4b30492 0xc4438491b8176) (w 0x15b4297811c923b 0xed413680f304ba 0xed624e87d284bb 0x1f4e27a88490f21)) (q (w 0x12b212ac2550aed 0x127443744ad8686 0x2496134850c90df 0x1a6a49ec5011125) (w 0x14bc0f5494b84f2 0x253e16b879083d7 0x150c271834f0f1d 0x1be43d289451202))) (q (q (w 0x255a3c7c6f50de6 0x11042d947a58792 0x104a2d9c79f06c6 0xb161f983f7058a) (w 0x158c0fa87fb0e79 0xf340b744138a72 0x141c287850d0b5a 0x1ef417e82a48ff7)) (q (w 0xf4c2d9495b88fa 0xcac25284868b67 0x144428785af02a6 0x232c0b8816b010a) (w 0x15b2252c1f7120a 0x1974079825f03d6 0x7ae3e481230272 0xa224aec2410fa1))))) (q (q (q (q (w 0x125449087f7044a 0x74c0b986f507a6 0x7340e881eb03da 0x2ec3fd41eb84b6) (w 0x1fee0f782590242 0x8c405d823d12b9 0x5cc20987fb046e 0x14e42b187550a5e)) (q (w 0x66c0d086010b6a 0x1e7c22084ec8ff7 0x7ac0cc87fb0dea 0x1bc436d83d10c7a) (w 0x14bc37e86b30d32 0x14e428d854d0eaa 0x13fc3e4873b0be2 0x7ae21784830dfe))) (q (q (w 0x10043fb80050ed1 0xa2437a824707a6 0x7440e9816902e6 0x100609c86b3039a) (w 0x1fee120816b0461 0x2d405d85070a1a 0x68412b82530242 0x19741e8863d0802)) (q (w 0x98c136826b04ce 0x1a6437886db03d6 0x1d5429786fd0d66 0x1f2429c85630a9a) (w 0x7ae36386ff09fe 0x1bd4200c17303a1 0x59c0da89569243 0x234428385af0a1a)))) (q (q (q (w 0x1d6c0e8817102d6 0x3e407d892107da 0x1a6437886db04be 0x1bdc0d189130906) (w 0x254c23e41b58dfe 0x1be40ee8441025a 0x15440b388a712ae 0x5ac28985350b5e)) (q (w 0x1bc43ad81d103a6 0x20942e9854d0d32 0x14e428d81a31226 0x20a229ac26b09fe) (w 0x14d22a8c0f903ea 0x68c0da892107da 0x1acc24181eb0dee 0x174c29c851b0a9a))) (q (q (w 0x1f2437f84ff104a 0x5ac14841b58d8e 0x3ec13581d102e2 0x244c2a8882904b6) (w 0x7ae29c851b0a9a 0x90405a80bb0521 0x158c0b983ef046e 0x24121f7c1f70a72)) (q (w 0x16bc226851302d6 0x17cc13383ef0656 0x158c34c86f1085e 0x7ac0cd81a10a72) (w 0x1bda1f7c67b03ee 0x7dc0f583ef0346 0x6d437d888511ca 0x1acc37e86010bb6))))))))) (q (q (q (q (q (q (q (q (w 0x13fc3e4867b0d8e 0x75c3c741b58dfe 0x5ac12885070a1a 0x18f40e9817302e2) (w 0x3ec1e881cd03a2 0x7ae34c86f10db6 0x20a40e8822f0241 0x1d54297855103d6)) (q (w 0x14e428d89130a9a 0x1b1c37f86b309fe 0x8be07c88fe83d7 0xa2432e817b1219) (w 0x2ec09181290ffe 0x1b6c12c8121023a 0x5ee3e486990de2 0x13a41f9846d0589))) (q (q (w 0x14342d68211079a 0x604283850f0b76 0x5ec11b82310176 0x73c31e81d304a2) (w 0x1a6437886db07a2 0x66c0d081a30992 0x158c2a687550a5e 0x16d439d85f10a72)) (q (w 0x1f240b984130c02 0x1acc2d986f509fe 0x68c37b81990906 0x13fc3e4873b0be2) (w 0x14340e9886682f7 0x48c12885070512 0x47431e80b50176 0x1bc436d83d10242)))) (q (q (q (w 0x98c13382570d32 0x14bc2a6817b058b 0x13fc35987550a72 0x7ac0cd81a10dfe) (w 0x14320bdc6c70f92 0x9ac0b8816b045e 0x20a412d891303a2 0x7ae29c851b0a9a)) (q (w 0x2ec11788d30a19 0x241411b81cf0302 0x1cec2f885630a9a 0x1a640fb81eb0336) (w 0x146c2db86db0de2 0x20ba1e8c67b0a72 0x234428785af02fe 0xf440b98171094a))) (q (q (w 0x146c2b185b701f2 0x68430085db0a72 0x7dc0f581a30336 0x1bc434c867b09fe) (w 0x6840cd82c50db6 0x14e4297854d03d6 0x5ec37d81f70eaa 0x1b6c3e484ff036a)) (q (w 0x1bfc35986990de2 0x246a0bdc67b0d8e 0xf341f941b5816a 0x5c40b587fe858b) (w 0x1fb21e8c19b0342 0x7643e043ef8346 0x1444427816e894b 0xcaa0b7c1f50ffe))))) (q (q (q (q (w 0xfba29ac50d0a76 0x245c3ce86f703da 0x137c20183f30792 0x18042da8173095e) (w 0x24a437c45518d66 0x121c256848a8b67 0x18f62f0832b095b 0x1bfe28685130a76)) (q (w 0xff23c7c25303a1 0xed61e98495076a 0xa3a3e0c8630755 0x121c24584a1010e) (w 0x1fb629e88250fb2 0x20be32e80f30cf5 0x74c20184050b65 0xfd600881cf07ea))) (q (q (w 0x1be40e781d31251 0xf341f98403080a 0xfd411a844d0b5e 0x10040d0819b02de) (w 0x1a6437886db0dee 0xfd43e8416f82e6 0x8dc0d0819b047a 0x1b6c12d87fb0462)) (q (w 0xfd60b986990de2 0x1bdc1fa81f702dd 0x15342b185b50fb6 0x14e430084130ef6) (w 0x252a0b7c173104a 0xcf436f43f584ea 0xa9434d886302ee 0x1e7c466843d08b2)))) (q (q (q (w 0x126c32981d10332 0xf4c37981ed10a2 0x14e42a687db0dee 0x5de281816f0dea) (w 0x143419ec1b50cf5 0x6840cd8401847a 0x96c3fd8231046e 0x1a6437886db02ee)) (q (w 0x14e42b188250ef6 0xea441741778a06 0x1bc436d83d104be 0x11c437c45b38d32) (w 0xff43f284410806 0x72436fc3d30f3e 0xfbc12d86f70332 0x1bd40bb81690b66))) (q (q (w 0x173c412877b02de 0x8da0bbc5030e76 0x1bc436d89050802 0x10060fb87fb0d32) (w 0x54c19584a3090d 0x3e433d45b38b5a 0x10040b885b30a1e 0x96c3fd81a10336)) (q (w 0x1bec0fb85b707de 0x1dec3ec856302ee 0x1b6c0b788250a72 0x1acc36386990de2) (w 0x1bf428187c902f6 0x1be40f3892882df 0x22f20bbc403080a 0x1be41fa869b08a2)))))) (q (q (q (q (q (w 0x24a20bbc40502ee 0x10140bb86f903c2 0x48433d41778806 0x16de468867a8803) (w 0x24c43ce845907a9 0x8c41fa869b03da 0x154411c8249049e 0x14e42b1817307da)) (q (w 0x132c21f45518d66 0xfbc12d86f70332 0x154437d83d703ee 0x1d54412858b0ef6) (w 0x1be428286b307da 0x10744564551824a 0xfd613c83f50fa3 0xfd44ab84411261))) (q (q (w 0x1e42417c4af0792 0x2743b488df0836 0x15ac2e2882f0926 0x12bc37981ed04b6) (w 0x5ec18986f70346 0x1a54417484f8d8e 0xc4c37b884f0f3a 0x1bd409286f90a0a)) (q (w 0x1b1c0bd87c90aa2 0xd0c3f4469582de 0xf24243848b0422 0x73c0ec84cb087e) (w 0x1a6437889050826 0x15343ec87550b16 0xfbc37b85390ac6 0x1dec12d819b0332)))) (q (q (q (w 0x104e0fb8505104a 0x11640d884031159 0xfd428784f70b92 0x121c245849d0116) (w 0x139434c86db0792 0x1bdc09286f90a0a 0xff4220890e8117 0x5c40e4808b0872)) (q (w 0x6640d0841302d2 0x1f642e786f704b6 0x1cec1f7873d0ef6 0x1a5437d81f7104a) (w 0x1acc36385510dea 0x49437c85050f92 0x72a045c17b02de 0x1e3a0b7c1b30336))) (q (q (w 0x5dc16241b182e6 0x1bda0bbc483085e 0x11342d781770fb6 0x16d40b781b10462) (w 0x14e4300854d0ac6 0x1a6437886fd0a06 0x1a6a0bbc1730f92 0x100c46f8249049e)) (q (w 0x245c22c83c907e6 0x124c0b0833a8363 0xf540e5c4630f3a 0x141430085b50362) (w 0x12bc49886f905fa 0x5ec3638177024a 0xfb404582630f92 0x7420bbc6b302e6))))) (q (q (q (q (w 0xb1629c81b18a9a 0x143416281a10679 0xcf611b87fb047a 0x15342b1816f120a) (w 0x1b6c37e85030a72 0xfd60fb86990de2 0x19ea209c173039d 0xb1420981d30ef2)) (q (w 0x1d5429c852f0a9a 0xfd409286f90a0a 0x5cc0bb86fb03ee 0x1f240bd86b30d8e) (w 0x15343c741778116 0x22c37e85030a72 0x8c21fac6c70f92 0x1b6c0b783f5067a))) (q (q (w 0x22c35986990de2 0x140c29c85630a9a 0xcf636387c90dfa 0x21a21fac1b30eb5) (w 0x13dc227875b093a 0x255c21a844105de 0x144c29d85cb02ce 0xed437b83f50a1a)) (q (w 0x7b40f782530456 0x98c27286990de2 0x120c0b581690dea 0xf4c43187908457) (w 0x11b422742538de6 0x144424e85cb09a2 0x1104177803d09ee 0xed62728957086a)))) (q (q (q (w 0xed2209c0f711f5 0x1d6c1fa85111256 0x1a6436d8233010a 0x9c2119c2630826) (w 0x141c1dac57101ea 0xfd421fc50d0a6e 0x1bdc2098233047a 0x1bc436d882904a6)) (q (w 0x174c37a84e50d32 0x14e42b1854d104a 0x8ce24186010bd2 0x68c0e486df0ded) (w 0x1bd411582330332 0x14e42a688250ba6 0x1cec2e786010bd2 0x8ae0b5817102d2))) (q (q (w 0x30c28982130add 0x143c19580fb0b5e 0x6cc2d985230fda 0x1bc436d8085039a) (w 0x153441287d90d32 0x20a430085e90a72 0x732061c50303ee 0x128414742338366)) (q (w 0x9c4243848b01ea 0x14f42d785710656 0x8cc2d9844d0a6e 0x10bc06182550706) (w 0x1f6427286990de2 0x20a429c854d104a 0xa3a061c50303ee 0x84c39f848906f2))))))) (q (q (q (q (q (q (w 0x141c0d985930a1a 0x232c042875b0a22 0x1f6434c86f10db6 0x14e42b1854d104a) (w 0x1972042c1f70a06 0x10fc37982690f82 0xf3c2098085047a 0x1b6c41480c30dee)) (q (w 0x1bd427286990de2 0x21637d81f70a06 0x12242d784a30a25 0x16cc3f680870656) (w 0x143c20088250fb2 0x6840cd82570b66 0x1bec0fb80850346 0x5a40b8816b0456))) (q (q (w 0x209429787d9067a 0x1b6c37e85030eaa 0x1acc36386990de2 0x5dc04587c902f6) (w 0x1e7441786f6810b 0x7b40fb86fb0626 0x20bc0e540c38d66 0x12bc49886f705fa)) (q (w 0x22c13186c70626 0x1bd4042817b024a 0x16bc31e41cb82ee 0x144c0c081ce8457) (w 0x83c16281a30456 0x1a64378816f0462 0x158c2a688250fb2 0xa220b7c5050a72)))) (q (q (q (w 0x19ec0588251027a 0x7340e981db0c36 0x1a6436d85b68457 0x11c416384108463) (w 0x6de0d981b708e6 0x6dc29b83b50521 0x16fc2f084ad0826 0x8ac12a820f0462)) (q (w 0x1acc34c86f11052 0x1be4264826309ca 0x14e42a687d9024a 0x174c061873b0b9e) (w 0x232a0dbc6f5104a 0x16bc288820f010e 0x84c24384890656 0x68c0d0819b0dfe))) (q (q (w 0x5bc0b8816b036e 0x158c06181cb0df6 0x209429c85d30fb2 0x1b1c34c86f10db6) (w 0x22c3e484e50d66 0x14140bb84c90dea 0x5ec04281250df2 0x22e058867a810b)) (q (w 0x732061c34d12b5 0x70c21d416f8eae 0x117c43d41778372 0x25420bdc47d08fe) (w 0x72e0bd81b78636 0xb94155830d0601 0x1d6a115c5830afa 0xc7423f423183a6))))) (q (q (q (q (w 0xb2c1ff4253882e 0xaae2a1847a84ab 0x3f2163c49f0cd9 0x742000c0010a4a) (w 0x1f5207ec11f0eae 0x7044a24301855a 0xb6c01b41c1838a 0x186418786248637)) (q (w 0xb5c1ca433d924e 0xe0e27084df069a 0xd5405880b30c5d 0xed6005870486ab) (w 0x92e25e824b09c1 0x15221fac74f08e9 0x1ebc384440182e6 0xf6e38483da8823))) (q (q (w 0xf7e1f183df099d 0x112a209c41509c5 0xbc627384eb05e2 0x3a221fc02f00ed) (w 0x340a6444b819a 0x8742f7414d800e 0x118e00c80cc889f 0x11fa238c7e10e35)) (q (w 0x148406244898832 0x7e00f80ec818b 0x1cf2250c55d046d 0xbc07244a383ee) (w 0x132e19186bc895b 0x39a273c1731081 0x1ba2290c34d06a6 0x1732291c6e70886)))) (q (q (q (w 0x14960058007001a 0x2c003800d0b55 0x11ec0e289228a6f 0x150e184807c8a7b) (w 0xed22a4c4b309bd 0x4a432b43b58372 0x15760b9881c8aa3 0x1c7438c81250e35)) (q (w 0x15c60f088868adf 0x16ae13c8275110d 0x16de094812d0c15 0x16fe0b08275126d) (w 0x1c8a2e4c8bb0d09 0x1a2a2e5c50509fe 0x68c38c43b18762 0x4c430645e18da2))) (q (q (w 0x156434541318b6e 0x159e0d185668ab3 0x18622dbc3e90ac9 0x552305c679025a) (w 0x4a4316461985da 0x4bc327461b8256 0x22ca097c61b0c5e 0x1c1c29b461b88a2)) (q (w 0x53630f814c8a6f 0x187e0ef81e90a6d 0x18b609681330c5d 0x18b4306812b0c11) (w 0x4ec0ef82888c13 0x18f613983da8c5b 0x159232ec5ef0f39 0xc3c3a1469588a2)))))) (q (q (q (q (q (w 0x18b613b862c8d33 0x189a34dc27710b1 0x1c72359c6eb0622 0x52236dc6d70346) (w 0x175a0a4c00b000e 0x230c49b45d78e76 0x1ba613c88a28dbf 0x1ba2378c4050bad)) (q (w 0x106449144c38986 0x1a12379c15b03ce 0x1a6c144451f8a3e 0x40408b46f58272) (w 0x1f237ec0530df3 0x76c23a46ff80d2 0xfd2382c4050632 0x110c2fa43f5880a))) (q (q (w 0x1cee3b281cc8e47 0x156a292c6610a49 0x5040bf455b87ce 0x187e0f2861e82ff) (w 0x130a1dbc3b71115 0x57446244c382c2 0x1d5e1d988228e9f 0x1c123b2c501127d)) (q (w 0x21543da47058a02 0x88614e82208ef3 0x9721e8c14507a1 0x5143ff425d8252) (w 0x5ee0b1817a8f1f 0x14c20e5c1630395 0x215415543bb8776 0xc5628183148557)))) (q (q (q (w 0x8823abc5030ead 0x2154061422185a2 0x72e0f181ca8187 0x1e420f1c3b30455) (w 0x1f3c340422b82ca 0x1ebe13982888767 0x1d843af83dd1259 0x1b1a3afc443114e)) (q (w 0x10ac3bc46c786ea 0x1c440ed86208857 0x1a8e15386a283b7 0x134423a84a508dd) (w 0x11be202872b0e5a 0xa22252c6c70da9 0x52c23346c783ca 0x1cb618783b68e57))) (q (q (w 0x1d86050813701c9 0x125a3dac02f0015 0x4dc08b47cf8662 0xa1e1b782868fc3) (w 0x1fa63f281bb0d29 0x126a160c2cf0581 0x20aa04dc0990136 0xe2c43847ed869a)) (q (w 0xf940b185b68fff 0x1f3e25a87ce8b6f 0x11e21b2c365073d 0x171a1f4c3e707d2) (w 0xd5404546118c22 0x53c0ab872a8117 0x1cae47e8780829f 0x10541fe81870aa5))))) (q (q (q (q (w 0xb241b3418791e2 0x88611087ca9047 0x20be00e801906d5 0x20da3e1c7c30c9d) (w 0x5cc16248418966 0xbdc30242c58f92 0x213e17a81770c0b 0x124a428c0950ed1)) (q (w 0x1a1242cc4dd07f2 0xae43ac48679272 0x57c1f380228573 0x1144424475987ca) (w 0x1df63be826090d3 0x178a43dc5030dd9 0x79c0f088858a06 0x11c628184709117))) (q (q (w 0x1692240c1e10901 0x1202451c1ff0ed2 0x1f441ea448188ba 0x230e27f86ee9177) (w 0x1bbc37385230865 0x23161e488f68a47 0x1af23f6c3470fd9 0x45a466c71102e6)) (q (w 0x1e643c848d381ae 0x1976443865c91bf 0x47a3f8c7f10dd9 0x1f241ad411f8f92) (w 0xf163e483c486b7 0x4721e0c7c90781 0x1f24090411d8f92 0xf0e3e483c28243)))) (q (q (q (w 0xd7a1dfc7c9077d 0x1f241b0435f8f92 0xd763e4835c86c3 0xc12181c7c90605) (w 0x1f2418343058f92 0x14c63e48530860f 0x20423d8c7c90f61 0x1f243a548118f92)) (q (w 0x207e3e4881e8e97 0x1cfa2bbc7c90aed 0x1f2429c473f8f92 0x18063e486008a73) (w 0x1d52412c7c91049 0x1f2427c47558f92 0x20a63e4882889f3 0x1d0a429c7c910a5))) (q (q (w 0x1f240c647438f92 0x14663e48518831b 0x17d223bc7c908ed 0x1f242f945f58f92) (w 0x1cf63e4873c8be7 0x167a08dc7c90235 0x1f241f7459f8f92 0x7ae3e481ea87df)) (q (w 0x100218ac7c90629 0x1f243c644018f92 0x128e3e484a28f1b 0x1bc239dc7c90e75) (w 0x1f2439146f18f92 0x3f63e480fc8e47 0x1a622ebc7c90bad 0x1f241fa46998f92)))))))) (q (q (q (q (q (q (q (w 0x1e2e3e4878a87eb 0x13fc38f81250e4d 0x92444f47c98a0a 0x93c463885c913f) (w 0x231e092815d0842 0xd7a416c82d0b71 0x22c33948e58b36 0x5cc250408b8162)) (q (w 0x5ee0f0817a8163 0xc1247dc45507a9 0xe042be46a38d46 0x1a8c08f437b86f6) (w 0x1a8e2d083c28703 0x138c270841f1141 0x23fe079811c9143 0x47a056c0ad0a21))) (q (q (w 0x1540e3416f82de 0x243e2fe83c2921b 0x70e42181c31031 0xefa421c4551289) (w 0x140c1ba87550eee 0x18b40f283da922f 0x35406b80a500ee 0x248612383da9237)) (q (w 0x1cbc0ef81e501de 0x1c2448d807900ee 0x4360868668924f 0x249a490c24d1241) (w 0x169c00c8015021a 0x189c32480930202 0x454144410d8cd2 0x24a602d8921124f)))) (q (q (q (w 0x8a4496c0950409 0x16941a683a90982 0xf6c05282730726 0x248449481e500e2) (w 0xe4e334805b00ba 0x9cc1ed81e5087d 0xe4c48d811704ee 0x1cbc07743938cd2)) (q (w 0x10fc0478222887f 0xbc08a87090102 0x2484144827307b6 0xf6c05288b69237) (w 0x22de48d806d03ca 0x16c13b88d30c59 0x19a40868393116e 0x4b409486490c4e))) (q (q (w 0x43609186870256 0xa943b189170df5 0x1c94040830905ee 0x45c128835301ba) (w 0x77c02d82770c5a 0x1d3444a42f78e12 0xbc076808105a2 0x29c05283db03ca)) (q (w 0xb4617b89210e12 0x39408b802f0c79 0xb4617b892105a2 0x29408786c707b5) (w 0x1ebc1ed43939242 0xe4c072802f00e2 0xb4617b892105a2 0x4b409486270cd2))))) (q (q (q (q (w 0xbde08681230d0e 0x21fc15681730b61 0x1bac1ff83750e26 0x20bc00e801b0df6) (w 0x20402381a90b4e 0x37405080e100ee 0x6e392871f0472 0x76073872f0101)) (q (w 0x2020d4c709123a 0x374053801b036e 0x94439285030352 0x56c0ef805b0c5a) (w 0xf6a00dc6bf0e12 0x2484139810b095a 0x29448e80e48217 0x42c14481e507b6))) (q (q (w 0x189c334801b1242 0x48c384812d0252 0x6e34382f7021a 0x6c324812b0d0d) (w 0x4843a885388037 0x4360d188288217 0xc3c1e285fd0609 0x140c3e487248353)) (q (w 0x63e0c7868885ef 0xe4e0b981f70bb1 0xe4a1edc1f7046d 0x3c408e43938796) (w 0x16c616f83068b4f 0x1c3c36684010d59 0x20d416483fa8bb3 0x17462e884f88bfb)))) (q (q (q (w 0x2092313c59b06c1 0x51c21a463d9206 0x6407346c78286 0x9c040807f0212) (w 0x1bee055811e8213 0x13e22a4c2490a91 0x230441347098b8a 0xe0a221c44309fa)) (q (w 0x24da1c1c53f1106 0x30a387c161097a 0x204c3c840c38e5e 0x1c7e16f83028e27) (w 0x1c963aa852f0239 0xdce1b883730af9 0x1d523d7c4ff0a31 0x17d23e4c2ad11ca))) (q (q (w 0x1c2421a45f5893e 0x71427a8464886b 0x1c260fb882888cb 0xd7c1b083410659) (w 0x3cc1d48668904f 0xbdc29c8751023a 0xf0a17bc6870036 0x19a409c82d10d66)) (q (w 0x192408e80f101e6 0x2ac05785a10ea2 0x13fc1dd88c10a72 0x1c9c34386bf0036) (w 0x6e36986eb05ee 0x204020c04100c5 0xa6415c42d180fe 0xbde0cc84768573)))))) (q (q (q (q (q (w 0x39407482d90ff1 0x6ae20281aa85b3 0x202014c02900f1 0x14143424649827a) (w 0x1a0409586428cd3 0x1a14353868a8d0f 0xc1a353c6830cf2 0x230a359c11f0f46)) (q (w 0x1a2a35fc87b024a 0x1ef41ca46d389fe 0x1bae4808413069e 0x1c9e1bb80b306bd) (w 0x1b7a0a5c0990295 0x3cc39d47a3895e 0x1ef614d87908e77 0x125a414c3750781))) (q (q (w 0x21fe25a887b866a 0x22560f2824d0511 0x225245bc4af0925 0xa8c3de4895827a) (w 0x30e42a80c28547 0x4223dec29b0fd9 0x13f43914109826e 0xfd628083f4826f)) (q (w 0x11ba110c2f30441 0x13fc1e1446f89f6 0xa7614e82b889fb 0x6a215cc5010de1) (w 0x13ec2fa41a98a0a 0x17d6282869889f7 0x1a661268247000d 0x92378c2fd1261)))) (q (q (q (w 0x23b4042402580ca 0x123624683668e47 0x3f23f6c26b11d5 0xecc39848d38332) (w 0x19ec34486850d02 0x216625888588cf7 0x239609683110a31 0x116c0db82c9063d)) (q (w 0x1d82475c47b08fe 0xc3c32d4761818e 0x8dc2ea83609207 0x1ae405f86808bab) (w 0x247644188889237 0x22fe1a6872f117d 0x2182490c0bf0109 0xc3c368486185da))) (q (q (w 0x1ca4499891a9253 0xd6c1d9835d06b6 0x100c22085e68767 0x39a2f3c47f08fa) (w 0x1fa10fc0ed043e 0xcc16840418082 0x79c244403383ca 0x246e153830485a3)) (q (w 0x120c3a0493387fe 0x24de0d082c48e83 0x206205cc0b90fd5 0xda217cc94505f2) (w 0x15c23f5c331070e 0x24d435d45718de6 0x24e61ba8742926b 0xe0a0d3c541034d))))) (q (q (q (q (w 0x65418d4383895e 0x23644ac82a48637 0xc4409987428a83 0x17462e884748267) (w 0x18603082fd038d 0x15be28184ff0add 0x10b246cc3790afd 0xb020c9c3fd0326)) (q (w 0x11ac27d42c1802e 0x10b646085a1077e 0x195c135844d0ca9 0x16ca226c6510cbe) (w 0x224c206840b0416 0x112424f850109a2 0x111c2be8297089a 0x18042f984fb0bb6))) (q (q (w 0x140432c86510cbe 0x23042f2849f026e 0x19ac280837906fe 0x230421688b48417) (w 0x19ac24f85010416 0x14ec16281668417 0x1d6c0eb81d90a1a 0x2082206c1a3114e)) (q (w 0x19c415282c9091a 0x20dc3d082a5108a 0x215417c83850d3e 0x221c483442d882a) (w 0x208c41541498292 0x9cc13b800c888f 0xa9442c83668893 0x2541b6444d870a)))) (q (q (q (w 0x11ae249849707f2 0x47a196c3430659 0x2fc07e448d815e 0x14ee0cc816e8a03) (w 0xe7c16f890f0605 0x47429386a28b67 0x1e422d9c5b301e2 0x212446f469f90d2)) (q (w 0x20861ac83048d47 0x70e0e184150bf9 0x14e2056c0ad06f5 0x9b42f9437b8362) (w 0xf4c42b88808bfb 0x20de0d181ea9047 0xbb4028819903d5 0x18e431f88370c8a))) (q (q (w 0x253430048458c62 0x191442287e30792 0xea432684ff106e 0x23e400d832503ee) (w 0x14c08080cb09b2 0x18e431880030012 0x18dc31a86410c7e 0x10f41c247e38c5e)) (q (w 0x1f74245864b0792 0x19043b3882f064a 0xa042a1406980d2 0x23c16f81170606) (w 0x23e19c88f9073e 0x541d1874d00f1 0x5647c839f1276 0x10f411080290f95))))))) (q (q (q (q (q (q (w 0x122c32583c911ee 0x18cc00a83250fba 0x7dc034863b011e 0x193400d86350c6e) (w 0x228423340158c82 0x192c1e48389125e 0xcbc3ee848b054a 0x7dc3268641064a)) (q (w 0x191a014c6370c6a 0xb5c034c3b91096 0xb7c43883a30e9a 0x14014839f1276) (w 0x216c32340298c82 0x4542bb83b90472 0x23e41cf80ab05be 0x17401486330672))) (q (q (w 0x190431d801500b6 0x176c3aa858b0fc6 0x7dc0f581990c02 0x18e431b863f0036) (w 0x18d432684ff0c62 0x202c43840158c5e 0xa6320810b0156 0xc941ce88c50915)) (q (w 0x176c00a80f10052 0x18d400d81f70c02 0x13fc3f1862f0c6e 0x96416240158c9a) (w 0xdb405582370216 0x190c0b983f7054e 0x1447783c907a6 0x158c19b86370c6a)))) (q (q (q (w 0xa627c87470a72 0xb7c31d855700d1 0x3fc3fa855b10e2 0x1d542c580290c66) (w 0x5432684ff0c82 0x103200ac7e30c5e 0x15342e281f703de 0xa629c84f9106e)) (q (w 0xe9c1d183850e55 0x1914014864680d3 0x193400a867109fe 0xe9c1d4855709e2) (w 0x18fc31c863110e2 0x18bc31b86350c82 0x13fc41b8644811f 0x18e4318864d002a))) (q (q (w 0x18bc31b86350c7e 0x23c00d81f70752 0x6a00ac6370c6a 0x494323408f91da) (w 0x7be28185050c96 0x48c09780150c11 0xde42058314802b 0x127c3a584d1077a)) (q (w 0x23042f885e50b42 0x7bc326422189fe 0x83c28641ef89fe 0x1af446684a08673) (w 0x141435e439d8a0a 0x1a2409686288747 0x103612482288817 0x11c409285050bc1))))) (q (q (q (q (w 0x13c6282856e88e3 0x11c623884ff0db5 0x1c5a2a1c4ff0d55 0x13fc315455b89fe) (w 0x1d4c399855c8adf 0x178627f86c28b8b 0x18a62f080bf0da5 0x1e5c0f780af0da5)) (q (w 0x145411b8629010a 0x17843a981730a8e 0x92410e89010ab6 0x74c0f6818b0a86) (w 0x7ba318c1e103ce 0x1e9c22d80af05b2 0x4943d5828509ee 0x86c10e81650156))) (q (q (w 0x1e9a10dc4710c62 0x86a16cc7ab017e 0x18c40928885042e 0x85e0f381e108e2) (w 0x11c43d3840b02dd 0x18c410b8503024a 0x5be0e981e908e2 0x172a10bc3eb089d)) (q (w 0x49c39d421b82de 0x8043d187b8824f 0x5bc10d86df043a 0x10cc045861082df) (w 0xe0c1e4823904a2 0x274220889d0926 0x12bc3788931012a 0xe8c387820103fe)))) (q (q (q (w 0x13c43cc81ed0f72 0x8dc0b487128437 0x10cc05f85c70ac6 0xf241ea808505a2) (w 0x124c220889d0bde 0x1e640f684f71132 0xb460ff809d012a 0x2fc3d980b10f59)) (q (w 0x202c22e8085042e 0x123c25a82a51092 0x1e640b781ed05a2 0x4943d387ab09e2) (w 0x27404a84710436 0x204c3d6421783fe 0x1eac25080b102d2 0xb643b1808485a3))) (q (q (w 0x1afa168c2d10156 0x21405f85d5055a 0x124c0b983250f02 0x105c16683d50f5a) (w 0x30c3c882d108fe 0x7b41d28217043a 0x1e9c3d5879902de 0x85e238821b024a)) (q (w 0x100c0b9882d0ab9 0xb44431847f0f5a 0x21405f87910f56 0x2743028179113a) (w 0x814496815d000a 0x85c00d83cf0402 0x86c09287ab0f4e 0x7b4238879909e2)))))) (q (q (q (q (q (w 0x1e342f0400582de 0x8e412881ef0256 0x14369818b03da 0x240424783ce82bb) (w 0x80c1b4416f830e 0x7bc042838d0f2e 0x2c405580af017e 0x11c40ae816f0ab6)) (q (w 0x17840c585cb03da 0x1b52002c0050da6 0x1024042415d8a06 0x96c2b6852f09b2) (w 0x7b4002826308e2 0x4c412684ac82df 0x5740b78123025e 0x25404c809102be))) (q (q (w 0x80444287ab0f4e 0x9ec13c81251162 0x156a048c0050432 0x159c13e81730382) (w 0x5be2f0818b04c6 0x150a0bcc4ff0dad 0x5cc13b855b0de6 0x17840bc856702de)) (q (w 0x86413181ed0122 0x221a048c4f1000a 0x12bc45b83d50fa2 0x9e44588201013a) (w 0x24410c87b90b96 0x15241e74005800a 0xd7a048c415030e 0x204c15382a51216)))) (q (q (q (w 0x10ca04ec16907fe 0x16e42e3881d0f8e 0x11c400d83cb0362 0x5be2f0817309e2) (w 0xc2446183b70e45 0x154c259854302f6 0x62c00284950ca6 0x19b20d8c3ed07aa)) (q (w 0x1e140d841c189fe 0x5bc2f0817308e2 0x182405787b082df 0xe4c00d420183de) (w 0x294206849d0966 0x5e409381c10402 0x7a40f0856f0a86 0x5cc0b781d303ce))) (q (q (w 0x62c278800508e2 0x16f2093c6d30bc2 0x8e42b18597013a 0x22c37585c70b86) (w 0x10b448e8433010a 0xf241e782f90882 0x15c43ac847b08fe 0x27620a81870122)) (q (w 0x14f400d84031039 0x151c2da82810362 0x49c0e8854b0b16 0x1b4c04e855b02e6) (w 0x11c42f084f10316 0x49e24d801a813b 0x7dc40e850904b5 0x9e413a888482df))))) (q (q (q (w 0x98c0b7815c8363 0x100c3d688df02e6 0x1eac40b88b31092 0x1a8a0b7c1e7024a) (w 0xb7c3fa420183ce 0xedc18180f1010a 0x152c3bd858b04be 0x5cc18481d10a8a)) (q (w 0x11f40b7801b0f56 0x1eb4100826302ba 0x27409284711166 0x5be0f384f10d7e) (w 0x214273881b076d 0x152c2da858b11da 0x1423881d10a8e 0x1eac0b981e70d7e))) (q (q (w 0xfb41ea809d024a 0x80e232816e8403 0x21416c812301f9 0x204c2ab81691286) (w 0x11c443f87a7054a 0x5bc22d815f000a 0x49410087ad0912 0x80610181e7013a)) (q (w 0x79c0af83a111d5 0x7442e084328407 0xfea10bc1730796 0x85c3d684190406) (w 0x1104100801b079e 0x1eac278847102de 0x237a0b7c09d024a 0x80e09282018362)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,163425615864559321056148537350),(2,15704940673),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(9,515043509127709532471063355532),(10,118207700803608),(13,1982578),(14,4624825192889087474409777593942152),(15,65288783413198209518993543),(16,118761685926023),(17,127558852821160),(18,7305658333200162816135),(20,21270183513565901759080624585122791455),(21,65289927187896921448718471),(22,65289410570967669760229511),(25,524949448326667491403189420177),(28,139103993348301),(31,563012081667399728),(32,4219246330294658346999938901188744),(33,127001244287006),(38,133605092581515),(39,1053941280395296874),(47,62871706577759590912499848),(48,7564011843719496286365),(50,1179791),(51,1585335794150318160),(52,9187573050425703325853),(58,1450038),(61,9187528014429429596364),(66,1753174),(69,14362542103),(70,129660319644891343849947155),(71,124259243802738),(72,9298280541963685781685),(77,133605830647955),(78,138554640253057),(84,534854176828936409132123234440),(86,16617155269953007911884985071055224838),(88,463901001544712214),(91,1012721393541574235948188950538),(92,11437373171306787553299),(97,16175014064),(98,118477903405421912725274630),(117,1044936274593112094),(126,189172077218226198),(132,534852967607865303783185719431),(133,70370824765462),(134,576519580135342106),(141,10551803352778528759833),(142,157232310509594),(143,157232310509590),(144,157232243359766),(146,16980582641),(147,124258908258418),(151,10470228001),(152,10470162465),(153,576509136116850705),(155,68727262290027),(159,80273610948643),(164,75264524642111064458494120),(165,806238351946498182),(166,810742502202146832),(167,9298240006262598221958),(169,14905419600110310195234),(170,92918531571846),(171,95117554827398),(172,99515601338502),(174,16644055098),(179,194621209362531),(183,132506856005761),(187,129206173704365),(188,16912490554),(189,1121528812595183789),(191,1819518574713471015),(195,9298280541963685781730),(197,16913465473),(198,4722884455657577693222),(199,1139543208419590174),(201,9150666051479267647654),(210,264949393987766173110248816646),(211,14905446625006609326090),(212,508955141706661920),(213,36574175471412439178207254),(216,1139547057851531393),(218,117570471175457090184601610),(219,1085492868750647441),(222,136353804386393),(223,1049465171511795922),(224,138548935139356),(225,9187564043226314358957),(229,1121528812594897041),(237,1080990364070625329),(241,67797402372312751034098613982509678602),(245,21270183481367067735327128899945775135),(247,10201604120),(253,11289920813158069854226),(254,11289920815357093109778),(255,12081062034),(256,1139547058589728897),(257,1139543210299031681),(258,16241811602),(261,9150287690829002579996),(266,127243722429311588778786836),(267,4243237584543737634858),(271,7969808679346279465096),(272,2535600816706752440369544352251937),(273,12684796050),(277,16980181173),(279,117570471193471488694116358),(280,166038134939707),(281,166030349803562),(290,247605237042488134778759692312),(293,1139547609419391129),(297,1085494517279621265),(298,1044962121707233446),(302,562982392370028573),(323,118211593576471),(327,1522263958689046546),(328,29922832695026112912244742),(331,14942313105852063088706),(334,118210990121095),(336,1974501),(337,2072789),(341,76171514199765411257778348),(346,14462706768234112671750),(348,544997684231733304),(349,11326751249810657181730),(351,83571004612638),(352,15436669065),(354,70375656841258),(355,9297861641219789971484),(362,3624149009),(364,136348099600407),(369,1486230763086635018),(370,1486246156249423882),(376,517250467903347459517702984785826153037890),(379,770159522047672368),(380,1121528813870227632),(381,435806883542358030672054009992),(383,127008761233555),(384,13208332681419566997559),(385,183623811194954),(386,183623811194950),(387,183623744045126),(393,1139547611231772903),(394,114860939934234144244834384),(397,128102769434758),(400,16107839632),(401,193521630437408),(405,194620672491619),(406,1522281003132542994),(409,118211795427475),(412,117269494126184688160931874),(413,14161445043),(414,16107307089),(420,1135041812513841332),(426,83568722632727),(429,1540279456911474758),(430,1540279456911474710),(431,1540279456911376406),(432,1540278906820018198),(433,1121530463943221474),(434,968384983914987671),(441,15052993573043837698114),(445,8590278694),(446,103915124400158),(448,827030392408698227366784401439),(450,1121521666105204940),(459,1117010919181975702),(462,8855473054216735768598),(465,16107184182),(469,139103523373213),(470,70427898814747242860322966),(471,16978984988),(472,138548935098401),(473,1540357522304196690),(474,1026919682966642856),(475,1504258906229702735),(476,183626025787466),(477,576504185160458262),(479,193522637144144),(480,193522637144096),(481,193522637078560),(482,1585337443484827680),(483,6936804533563976482933),(486,194621209395299),(487,16242262243),(488,30225580726326077035995175),(490,15705358563),(491,16242229475),(492,10551929453568162258970),(493,11437499272096353927190),(495,1693423836756484184),(500,16175112400),(503,576519580202524722),(506,544997684231667760),(512,70375656841264),(517,136349106503713),(519,7627077366491404415415201427030088),(520,15369650290),(521,1121528813870317752),(531,9150666052579047956630),(532,132503232192542),(533,623996742093032377854448730280),(534,9187573055923462791344),(538,576519582752784426),(542,129207784546474),(543,68916483285806976186089608),(545,563013732679901244),(547,1035946675981140177),(548,1026924630164873363),(549,534854781291756140605335552134),(550,616567590331083666602575102152),(561,117657878806671),(563,9298240006267967209642),(565,73753441163577923699622035),(567,62481180615028041366011207636954447928),(568,15704530987),(571,360331405865386026),(576,1139543212446843053),(582,1288059732145463321),(584,133605831139541),(592,247725470114955286),(593,4722884429816101527578),(594,136353803870266),(597,136901614207006),(607,16443654333),(608,1135043461982863572),(609,1139547061408850093),(610,1116961434917298230),(611,1135043461982617780),(613,1585399015531790368),(618,129208119345182),(620,1094500068206264470),(627,13208337187767973437495),(632,15704531050),(636,3473536),(637,68727597850732),(638,193522435751968),(640,3209981189897261940767),(643,14351864145614343323654),(645,14499438098204019736582),(646,14315123789751604543522),(647,14942159955973048975366),(648,15089733908562725388294),(649,15089887040847405711394),(650,3449143),(651,1616823056242884630),(652,8590589984),(653,3547451),(654,3121523),(655,16106790942),(656,959354691829022856),(657,109417084915129649931599914),(658,810742502202245148),(659,3383583),(663,3514655),(664,70370891915286),(665,3318049),(666,262474119626695491017844785186),(667,1080962878159519856),(668,3539072),(669,770141926707159062),(670,9298244509318241558704),(671,1139547611231617208),(672,8966176092744169758924),(673,1135006073687965825),(676,136905507012789),(678,3547439),(680,85765799551007),(681,9298280541963685331113),(683,133605092892873),(684,111230473072524620821037086),(685,138553901195366),(686,13208386729564038815799),(689,3547447),(690,129758144512172),(696,76171219020334487643259057),(698,80273610948709),(699,576491542320398358),(700,14315123807345938333762),(701,9298276039463033012434),(702,15052993570294320398402),(703,7584022607),(704,98967925956662),(706,3383631),(708,3481935),(709,3514703),(711,3187027),(712,80273610948638),(714,3383639),(715,3449175),(717,3514711),(719,28455182449),(722,65288783476248604570755208),(723,157240564908063),(725,139103456174248),(728,183632065585222),(729,7748209015696082075679),(730,3449191),(731,1925349),(734,11437373169657520111647),(735,1139544862251368629),(738,34760565385583352403591210),(740,131951059410974),(741,16913399937),(742,702641815480746012),(744,576522881690370096),(745,3416427),(747,576527279736946744),(748,1360215745762426928),(749,3449203),(752,16912490550),(753,1116991675178483832),(755,596749969572003696644126048312),(756,3449209),(757,1053922586415644778),(758,4722762847470307696671),(761,68727597850684),(762,62128313196576),(765,113652604392412726822567977),(766,563016481592795165),(767,55616491349509745386070151),(768,3440768),(769,1711436585998639164),(770,16174915760),(771,1711436585461702716),(772,10201727009),(773,9664315425),(780,1058457524204880006),(781,1139543212648358057),(783,98967925956720),(787,1932092074401251350),(788,138547122855959),(790,101166680875153),(798,576524531696025650),(804,7674638252319962136712),(814,76473745663674068514472104),(820,16107184158),(829,108208011521560239841525790),(835,126454038577185),(839,80273610948662),(841,111834825621627466419028018),(842,1139543212648317100),(844,1026922431410020487),(845,1026924630164873355),(847,1139543212648333488),(848,1135039063265132746),(849,1139543212715114672),(850,2535581007851665260734022372622370),(851,13577938677313427013662),(852,118761685434451),(853,1135006073687965820),(857,2914918868503589281814),(863,16174293070),(867,199018785882147),(873,16912490526),(884,139104597401773),(888,1139547611231527100),(890,68915560912578892004532363),(892,6936696433976766726283),(893,157240296472607),(894,6936696433976766767243),(895,62870636594530327215554694),(898,1657391190909968401),(900,4722884429266077171738),(902,1135043461781430389),(911,183632065593423),(914,70370891915290),(915,1540278906014588953),(916,12617969311018801094687),(917,73450766964290252902662348),(918,1504264404861640783),(919,15302598865),(920,13208413754460270542886),(922,1094503917638443206),(923,1026940026482163865),(924,98967590600762),(926,576493741612089370),(927,576527280542253112),(928,9298280541962477576307),(929,70374650413088),(930,131951059673118),(931,3481959),(932,16106790966),(933,563016481593032760),(934,1026940026280878283),(935,1135044011537260713),(936,3547423),(938,3506304),(939,1585333594590093344),(941,166033436926000),(942,1135043461982617785),(943,4237642543515028428393852329292736487647182882),(944,64986551913254707258335368),(945,118211527385238),(946,13577348635934797389872),(948,12416606354),(949,1139543212648366288),(950,1121523864993988761),(951,1139547611231568050),(952,103914385932346),(953,13208413754460270772279),(954,103914385932318),(955,3514721),(956,9150670557827942449320),(957,3416379),(958,1292565532004139034),(959,1085494518957547718),(960,133605160050886),(961,3481903),(962,22481813542),(963,1657386792527921231),(964,2810143),(965,26599578080260235488083990),(967,2028404386284037923462673126735878),(968,16980410568),(969,136353803870262),(970,3416445),(971,1121530462063755417),(972,16980418748),(973,16309330098),(974,1139547611231699122),(975,1094504467595583658),(976,1139547611231748312),(978,1630427866926506043),(979,16644055070),(980,1139543210634641553),(981,16644055094),(982,136354877939814),(983,8389263392),(984,216193674982449174),(985,1085494518957547689),(986,68915413320603656676008073),(987,126454307012635),(988,16644964481),(989,16711983288),(990,15436800213),(991,129206173802669),(992,9335092958170449232029),(993,94906432786908168847605786),(994,6494024117452704669832),(996,4722830402015615115286),(998,35063091961344752762634262),(999,1139544310817661106),(1001,1139543212178251952),(1002,1612345298024710199),(1003,1135043453391888414),(1004,3416435),(1005,166033436925990),(1006,13651153631026661179442),(1007,108208048433055081740124230),(1008,56825306493165181198278796),(1010,1139543212648317098),(1011,7969930299079226622057),(1012,1139543212648317117),(1013,1094492921246458006),(1014,114852675792886373519155245),(1015,1085497268072218825),(1016,1135043461780512846),(1017,255045873673483131460744527882),(1018,133605092835482),(1019,9298276039463032750258),(1020,125358889861320),(1021,1396182408629731369),(1022,136903694680169),(1023,1026940026481778841),(1024,6383294111765882896523),(1025,9298280542513307254996),(1026,133605160050838),(1027,16309305557),(1028,136905573990569),(1030,136904701575337),(1031,8966176093294126874824),(1032,8590655520),(1033,127007620407462),(1034,1099011915513651410),(1035,132506990739625),(1036,1121528813870252208),(1037,132502963167313),(1038,13208386729564038815782),(1039,10551803340134145040406),(1040,12322825909438941618199),(1041,73451135930705171694952662),(1042,3408000),(1043,103375628089502813068115986),(1044,1585337445699477536),(1045,1035946675981140168),(1047,118761685377159),(1048,1121523315976634537),(1049,5436063761),(1050,1044962122311319752),(1051,21270183498708504413061611276277661727),(1052,129758143275051),(1053,1121530461929537689),(1054,11437373169657520209951),(1055,9039940542243771400392),(1056,9187573055923462799541),(1057,9187564045425672847533),(1059,132506990485703),(1060,132506990485680),(1061,132506722107537),(1062,623996742166823858302160109778),(1063,132506923409581),(1064,12416606359),(1065,103375628089503363965288518),(1067,132506923581645),(1069,1085470876638642321),(1070,136905372663977),(1071,1040450275608510665),(1072,1094503916496986251),(1073,127008761258150),(1074,1040450275608019079),(1075,1080992561818869790),(1077,9298244509318174605513),(1078,118761684885527),(1079,1666466566462398514),(1080,15302459549),(1081,16711983320),(1082,1121523315238314134),(1083,9187573055923731357912),(1084,1085496718383489169),(1085,134156727787698),(1086,623997044361412293759726158028),(1089,1121521666105114777),(1090,1116991675178483841),(1091,124806650757288),(1092,136904768684185),(1093,1117025210820075649),(1094,13758578771),(1095,1135041812513849533),(1096,132502963200081),(1098,103365435662481),(1099,1139547610224992471),(1101,133605160050823),(1103,136903694917813),(1104,75264524628593670587252920),(1105,65288598914230625764524168),(1106,136903225057464),(1108,1121529913046376658),(1109,9298240006267967250602),(1110,1121530463204958380),(1111,136354006221005),(1112,12685041810),(1116,1139547609419415733),(1117,9187577555674530676905),(1118,1139544312226742453),(1119,1085495068847710408),(1120,3383424),(1121,16912490574),(1123,136905439977641),(1124,1612413468148555814),(1125,11437499272096421175318),(1126,131956831289383),(1127,14020102025498287628317),(1128,123615100291544634567647238),(1129,770136429149020182),(1130,98967590600758),(1131,15435677735),(1132,66528037478479),(1133,3624149017),(1134,103915124400182),(1136,10469621787),(1137,101716369547318),(1138,70374046031889),(1139,1914089222441812010),(1140,133605831098514),(1142,133605831139506),(1143,133605831139474),(1144,1121528813870399656),(1145,127008761233542),(1146,16616688722534411402086033104557981706),(1149,1085497817761079469),(1150,8523422700980582056135),(1151,1288061931168718877),(1152,1121530463808970936),(1153,85769490931740),(1154,11437499272096421175334),(1155,1121528813870399654),(1156,1594332548849655847),(1158,71333560125763489681776779),(1160,1040450275608436886),(1161,11585118260682304167978),(1162,136905506881717),(1163,8120885328),(1164,1085496717980573866),(1165,183631797157967),(1166,1121523865866567833),(1167,98967590600734),(1168,117651435413527),(1169,9298244509318241452204),(1170,960671695881713977011655163933),(1171,828759099198120077),(1172,131946831798330),(1173,224308023312483),(1176,1139547611231781052),(1177,12323470003356264169551),(1178,1053968764360220726),(1179,576517381112127499),(1180,576527278596030496),(1182,13872496542763753201720),(1184,7969898747490334834833),(1186,1121528814205984944),(1187,139104396017837),(1188,14027391120),(1191,139103859146969),(1194,1139544862318485692),(1195,1630362445917470779)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2253971,get4 s2253971 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2253971 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x85c1e780230f59 0x13c423887ab0906 0x86e04e816f024a 0x5a43d381310a01) (w 0x155c04287ab1026 0x5cc3c283b684bf 0x155c042825f0f5a 0x1eac1d4821b0036)) (q (w 0x11c41848203063a 0x2740b781250d7e 0x2740b7820305a6 0xc9416c83608407) (w 0x120444284b70932 0x21415684e70806 0x151c2cb85b511da 0x5cc10b81d10036))) (q (q (w 0x1423883d50f5a 0x5bc3d584f10d7e 0x85e101809d024a 0x174c21983c90045) (w 0x11fc0e981cd0a8a 0x5bc2788471082e 0x27210bc2170406 0x80c1f482170f22)) (q (w 0x22143f7822a8407 0x11e210bc12503c2 0x85c3d685c50806 0x11c40e987ab09e2) (w 0x78444288bd0036 0x5bc0d882030882 0x57210bc09d024a 0x12740aec48703ee)))) (q (q (q (w 0xc2423b843109ee 0x1f6445e801b042e 0x7840e688850a8a 0x1eac278847103a6) (w 0x5bc0d882030882 0x1a8c04e81250d7e 0x5bc0d882030882 0x1b4204ec09d024a)) (q (w 0x1414333416f8a0a 0x85e3c7825a8407 0xc941e48485024d 0x8ae28285368437) (w 0x1f0212fc5050e21 0x11c41ce80fd02d2 0x48c04e86690f32 0x46c079877c81fb))) (q (q (w 0x11c405780fd0406 0x6c0fb83cf0cd2 0x23fa07ec09d02de 0x4e410180f30efa) (w 0x11c409180fd03de 0x5bc00d81f70cd2 0xea410140fd813a 0x1dec13080f3059b)) (q (w 0x11c40e981cd0a8a 0x5bc00d81f70cd2 0x46c16642d1813a 0xb4e2b0852f059b) (w 0x9440f780af1196 0x3f416882890472 0x274334816f0036 0xe24394808481fb))))) (q (q (q (q (w 0x170c26e859706de 0xd1c15284330836 0xf241ea8441064a 0x24c4257876f0de2) (w 0x11c433480fd0f3a 0x13c43cc809d000a 0xe8a07ec09d0746 0x22ec32e42d1813a)) (q (w 0x20d216cc79d095e 0x20c420e8391071a 0xf2c349855c863b 0x46c0f7831d04be) (w 0x15a43a3852f0bb6 0x7dc12d856b0ada 0xb6400d83cf0cd2 0x8ac101815f049e))) (q (q (w 0x1423884f102de 0x9d413c8263013a 0x1616880fd04f6 0x1ee207ec4b70b7d) (w 0x2742e5809d000a 0x139c0e9881a800b 0x16243a381cf076e 0x5cc2ce85990a9a)) (q (w 0x10e416f82f6813b 0x1ec1eb42d1886e 0xed421d843905ea 0x13bc27982890322) (w 0x16dc2e584bd0a7e 0x1ee2708351000a 0x10dc2a1891507ad 0xa9422982f5109e)))) (q (q (q (w 0x49442e8413083e 0x142db835100f6 0xf5c2b2407b89c2 0xa920b0c161122a) (w 0x222216cc543113e 0x220a03dc25100f6 0x172c00285b7074a 0x2741af42f780f6)) (q (w 0x105445f409d855a 0x2fc461809d0ab6 0xbdc09286d30bc2 0xdbc1c8838d010a) (w 0x1ee00285b700f6 0x1e2c46182ad0ab5 0x18a444180f305f2 0x49436981790382))) (q (q (w 0xa1409180050b6e 0x2141b7807b0272 0x1e442e542f7871a 0x142db839105ee) (w 0xa94212822a85ef 0xf2421c843d08b2 0x1f6413084870332 0x6c29481f70ef6)) (q (w 0x14fc25d80f311fe 0x5bc33482031172 0x142db83a30b96 0x222403d81390246) (w 0x94417b84e1093a 0x10f448c82d884c3 0xfcc0e883c90332 0x14ac29685b50f06)))))) (q (q (q (q (q (w 0x7042ad88ff02e6 0x107c36985e102f2 0x984092885d0826 0x4e417b88890806) (w 0x16dc128807b0246 0x227c43e407b800a 0x24620e0c125122a 0x157c0cc87471192)) (q (w 0x5cc00282370162 0x6c258887a84c3 0x100c13081ed03ee 0x251423d82a50ab6) (w 0x150c0f084551092 0x217400285b70382 0x178436980af02f2 0x70603d81ef024a))) (q (q (w 0xbcc09588d30875 0x5cc0b0854302f6 0x1b4c057885d07da 0x1ec0f781250bc2) (w 0x140e08453053e 0x21dc20a880282c3 0x70414f81610ab6 0x1f320b0c005024a)) (q (w 0x8c24e82390792 0x5ee40684dd09c6 0x142db82990f21 0x8aa0e0c1610b96) (w 0xa9425d889f0dd2 0x7dc0bd81c10836 0x16dc189880d0036 0x2bc0b785cb000a)))) (q (q (q (w 0x7bc0b083a30cd2 0x924115417b80f6 0x1437484e11012 0xb4c11b41c18b96) (w 0x704257801b03ee 0x2bc0bd825f02e6 0xe8c2e5816f0cd2 0x58603d81ef02c2)) (q (w 0xf5c21c81990161 0xe8c33480af07da 0x8ac002845903de 0x1d4416640b18b96) (w 0x8c1e484870bbe 0x6c0fb80b104be 0x1ba424e84d7095e 0x172c0b080050456))) (q (q (w 0x7bc1d1866902de 0x115c3fc40b180f6 0x12f426f84f705ae 0x137a0bdc24904ea) (w 0xeaa0e0c5b7129e 0x8dc101816904aa 0x177c3a885630236 0x7dc1e483d7090e)) (q (w 0x12bc277801b0aca 0x5bc0e0849d09ae 0x7bc1d18669015e 0x2c4127815b00f6) (w 0x16dc0b085cb02f6 0x139c35f40b1800a 0x5cc11b855f0e8e 0x240426f855b0806))))) (q (q (q (q (w 0x231c0fb85430492 0x1b4c05781790036 0x1ec0f781250bc2 0x114c1c2808508aa) (w 0x142db80b102c2 0x156c04e88c28237 0xe14042811b0a82 0x5841b785b708a6)) (q (w 0x178436980af000a 0x1ec0f780b1024a 0x48c42d8608813b 0xd1419b83948237) (w 0x158c11b81ed092e 0x100c16b83f30b72 0x7bc36980af02c2 0x156c0b983c900f6))) (q (q (w 0x1784002836307a6 0x11ea0b7c0b1024a 0x9820bdc4df0506 0xf5c00d856503ee) (w 0x100c20a816f0ab6 0x5e4002809d02f6 0x4942f086d3015e 0x27603d81ef0162)) (q (w 0x1d3408d853b0875 0x11ec23c81d30502 0x1b4c05780050b6e 0x156a0b7c1ef0bc2) (w 0x1ec40b4817307fe 0x74c14082cb0236 0x115422982ab054a 0x136c1a784d702de)))) (q (q (q (w 0x1b4c2f080af013a 0x7bc0b080b1024a 0x1ee00285b700f6 0x143dc861b0401) (w 0xc0a04ec07b0316 0x15342c481cd1072 0xc240e985df0bba 0x1a7c04e86bf0fde)) (q (w 0x186c0d884510f32 0x1ec3dc818b000a 0x12740ae87aa8163 0x221445e801b12aa) (w 0x6c43cc869f03c2 0x140c584510c36 0x2c6058807b0f72 0x1afc05883c905a1))) (q (q (w 0x74c04e87ef0612 0x186c0d887990d3e 0x1ee4002818b08a2 0x7842b2409d80f6) (w 0x1ee422887990d3e 0x1fa4002807b0316 0x1ec0c587b9000a 0x79c1f287d28163)) (q (w 0x62c05887b90b56 0x22f4445415d80f6 0xf941eb815d0d3e 0x62c228809d0162) (w 0x16002807b0f72 0x142e8407b8e4a 0x5140a084a0813b 0x12e440a40b18286))))))) (q (q (q (q (q (q (w 0x1e7c00d4145909a 0x58624e895482bb 0x6a0b7c2bf0d11 0x12cc00d4179866e) (w 0x62e25b801a82f7 0x6a0d8c4950035 0x125c00d41c18926 0x8061e9801a83df)) (q (w 0xf3a101c4830981 0x141e2422b8906 0x93e00283c08493 0x133a12ac00509a5) (w 0x14268425f800a 0xa06198801a84c3 0x11ca14fc3350035 0x1427642bf800a))) (q (q (w 0xb3600284e88597 0xefa168c0050785 0x1427542d3800a 0x816241820485af) (w 0x11d216cc4b10035 0x1429842f3800a 0xbe63fa801a85ef 0x204218ec48307ad)) (q (w 0x201c00d4331800a 0xcde2bd801a866b 0x17b21a2c0050aed 0x1cd400d4347800a) (w 0xd4600288c0869f 0x103a1afc0050e7d 0x1429c4361800a 0xe0e002860086c7)))) (q (q (q (w 0x1d521c9c0051049 0x1427c4395800a 0xe8e3c0801a873b 0x1d0a1d5c8ef0035) (w 0x120c44743b7800a 0xf0624184be877f 0x6a0c6c0050319 0x203c00d43c38fee)) (q (w 0xf3e44d801a878b 0x1c321e9c0050a31 0x124400d43d78906 0xfae241874e87d3) (w 0x6a1fdc8e90035 0x1439e404d809a 0x10362ab801a8813 0xfba207c4d90035))) (q (q (w 0xc4c00d43ef800a 0x7ae00281ea8627 0x10021efc00507bd 0x141784401800a) (w 0xeee00283ba85e3 0x130a218c0050945 0x205400d444f8906 0x115e00285d688ab)) (q (w 0x6a22cc005119d 0x26c00d445b8f9e 0xb1600282c48137 0x6a22ec8410035) (w 0x120c3f844658e56 0x11ce24188c688e3 0x6a23ac0050bb1 0x245400d44778f42))))) (q (q (q (q (w 0xd2624183488903 0x1f22241c0050e11 0x152400d4485800a 0x10d600284348913) (w 0x42a247c0051051 0x1431e410b800a 0x124e3cd801a8923 0x6a24ac0050fd9)) (q (w 0x142f344979152 0x436002810c8933 0x24da24dc8610035 0x11ac00d44a1800a) (w 0x128e2a0801a88d7 0x6a256c00511c9 0x201400d444d889a 0x12c63f5801a895f))) (q (q (w 0x4ca216c42d0035 0x142d94133800a 0x12d600289388967 0x6a1bdc00506f5) (w 0x1441b44b79046 0x1600280288973 0x6a014c0690035 0x3f400d4069917a)) (q (w 0x6e0a2801a81fb 0x5161ce83cb11cd 0x636367818d0d99 0x1ab21e5c4051039) (w 0x12ee36786cd0aba 0x1a0a25ec1f70689 0x43225fc6650252 0x4a433944c183ee)))) (q (q (q (w 0xcc2267c3310987 0xdbc26744d186de 0x1d414444cf8caa 0x1d6095863504a2) (w 0x23742c0802f0c91 0x18d4309811504e6 0x1344095812d00ea 0x1adc3978673099e)) (q (w 0x9ac133824480eb 0x1d2c2f9825f030a 0xdbc34686b5098a 0xea436141858d82) (w 0xcc42f2812b030a 0x133c1b7807506a2 0x18d203ac6ad0ce6 0x130c1d7418591b6))) (q (q (w 0xebe2618654848b 0x1ac216ac2d50c25 0x2140f486bd007e 0x48c35b80ef0e6e) (w 0xfe0e982450d86 0xfc261c0a50b01 0x48c03c807f00ba 0x43c144403f875e)) (q (w 0x10fc02ec3af0246 0x1ce03981230d6e 0x10fa03cc2730b01 0x1dc26181230d6e) (w 0xebc091803f00e6 0x1bc0898288807f 0x1be09183af007e 0x11c04980190d1d)))))) (q (q (q (q (q (w 0x1adc037843e80e7 0x1e43f0406f8246 0x1e61d781230102 0x24c03c806d124d) (w 0x6403783af0d1e 0x1b601f812301ca 0x11c066807505f1 0x6403680090096)) (q (w 0xfc09180ef01ca 0x48c02e8080807f 0x2942c0803f00de 0x7201fc3af007e) (w 0x48c35b82470b02 0x238c02d80e101b6 0x238a00ec03f075e 0x12e01f83af00b6))) (q (q (w 0x237403b8073022d 0x48c123824d0b02 0xfc02580d7075e 0x1b648b808480bb) (w 0xfc12886c1105e 0x160404080770612 0x48c02e804b043e 0x1d8c036406f803a)) (q (w 0x1a3c0248061054a 0x20403b830900de 0x238c2c086c111ba 0x29c0508251049a) (w 0x12c02e80e7043e 0x48c35b803f003a 0x21c41d7401d875e 0xb5400e80310d6e)))) (q (q (q (w 0xfe0f681ee803b 0x251a00ec01d0309 0x211c3bf404982c6 0x19fc09486608097) (w 0xa94018864880bb 0xe84030c1e9036e 0x1ea2036c00900c6 0x1b4097406f83d2)) (q (w 0x124098806f00ba 0x9c077406d8752 0x93400540738d32 0x9d43da4075848e) (w 0x164403a828901de 0x1e61a6835300e6 0xa9403080310081 0x1b40978079036e))) (q (q (w 0x4c403781e900ba 0x3ba020c0490246 0x30c23d800b032a 0xa2427a822304ea) (w 0x4a42e6407980ea 0x148400c82fa80ff 0x18c03f802700c2 0x124020812f00f2)) (q (w 0x4c402e81e900de 0x3a00cc06d0246 0xea400c400f825a 0xc47e88f28033) (w 0x1861d4812e8083 0x14340b581d9039d 0x8cc1384063836a 0x121a036c257041e))))) (q (q (q (q (w 0xfbc0cd832b02fe 0x16b42b9806d04b6 0x3e40b981710a1e 0x42c1a2823701f6) (w 0x146c2b1854d03ee 0x1b61c185db06c6 0x84c4828909090d 0x143c03185ad041e)) (q (w 0x10c4241819b0342 0x2ec05a8119021a 0x15342b185db00da 0x1b60fb83630706) (w 0x197c32c86570cce 0x91427281290ca2 0x2a43a6803280df 0xbc1d083a50876))) (q (q (w 0x247c0cc8683049a 0x13d413a825b07de 0xce33a826304f2 0xd1411b824111e9) (w 0x3b412580ab0d12 0x158c33786770cfa 0x238203cc20706c6 0xc403c836f0afe)) (q (w 0x3dc07a819b0f22 0x19d4327840904b6 0x19e203fc3630a36 0x36e1b780c38afe) (w 0xca4340885f0109 0x8dc0468173064a 0xc403c80ed0156 0x120c0d080db0f22)))) (q (q (q (w 0x1fc1348105020e 0x158c1ca864f048e 0x19d40fb868506c6 0x174122801900de) (w 0x1e609180610262 0x5cc11581930d01 0x944482844f02d2 0x247c0ef82890472)) (q (w 0x146c019889500f2 0x19d40fb83630ac6 0x6402e824500de 0xce09880610246) (w 0x23c04d8095081d 0x1e635b805d8756 0x103a01fc49d007d 0x16a43a8839b0df6))) (q (q (w 0xdbc00e86b7049e 0x169c17c407f8ce6 0x16a43a8867300fe 0x1fe1b7801d049e) (w 0x1164361876b0995 0x14a429387950b42 0x195421d881f0882 0x126c02686ad0ce6)) (q (w 0x741cd80930d1e 0x1ac425780ab079e 0x1e41008447037e 0x1aca046c17900fe) (w 0x1ac405582a7003a 0xbe433982df0746 0x23603f84af011a 0x17e43a8881f0ce5)))))))) (q (q (q (q (q (q (q (w 0x12bc055801d05ae 0x1b0c438865504da 0x1e41ea82b70f22 0x24e35b807f0746) (w 0x7bc0f6825d0ce5 0x5e43568093093a 0x1e4436188710caa 0xe8c03c83d5056e)) (q (w 0x1e604686b700fe 0xc3c1ca858b0609 0x2362c4839c80ff 0x70c209818911a9) (w 0x472049c45d120e 0x23442c788530f12 0x25605e857d0af2 0x1e4042801d091d))) (q (q (w 0xe8402582a48137 0x12e100885708a2 0xcdc201829b0789 0x115424e804b04be) (w 0x16542f4835b064a 0x1e4c04d85a10b46 0x80425b80930d82 0x12e03c80850d6e)) (q (w 0x12d43ab830b0129 0x1a3435a86c10f26 0x1e4042801d0d5e 0x1f7a049c3950eee) (w 0xe3c24b82d90792 0x22c19f829f0126 0x24e1c185b500f2 0x100c23c83090609)))) (q (q (q (w 0x215c22983c907e2 0x7424786c0812b 0xe543bb8079010a 0x107c35b891c8137) (w 0x24c04a82a50136 0xe541c1858b0b6a 0x12c35c808b0d6e 0x1ab403c807f0d7a)) (q (w 0x1af400e85f48097 0x12c03c808506b2 0xa7c17f83fa80ff 0x1fc42b8417054a) (w 0xab435c8201069e 0x21435b804b054e 0x74198404b80f2 0x158c1b1407f86de))) (q (q (w 0x24e3ca83928117 0x3cc33f40958c0e 0xcec208409b8862 0x26c06dc1650926) (w 0x198413186cb0d6e 0x19fa04dc79904f6 0x9443dd41078256 0x1c1c08385f4821b)) (q (w 0x21cc1b7810d0c82 0x15fc37141078dc6 0x1a943c3410d8e0e 0x1b7434e823d099a) (w 0x58c35588d90d6e 0x17942fd815f02ca 0x26c1eb83510b9e 0x1c1c371830f01b6))))) (q (q (q (q (w 0x41c385810d06fe 0x1c0c0b483fc821b 0x158c086893d120a 0xf5c1a883630bca) (w 0x1b2c06d81070e16 0x1adc1f383e50e0e 0xe5204dc2a10136 0x3c2c840db8c4e)) (q (w 0x19d40958636801f 0x188c002862a820f 0x185430b861d0c1e 0x131c45181ee821b) (w 0x45c1a980d5014a 0x33404d87fe821f 0x21c208cc0030196 0x26c00180cb006a))) (q (q (w 0x58e04d869a82bf 0x8141d482030451 0xb3c44481658746 0x14c01b831b0536) (w 0x58c08b80570016 0x4e406680d902be 0x26c08c80030196 0x3bc400807480a7)) (q (w 0xc065813900a6 0xd8a029c09b0232 0x8ac02084750a9a 0x11941ea40418136) (w 0xbd417680410756 0x6e4316806500a2 0x4e414481d300ae 0x222408740518136)))) (q (q (q (w 0x5e417c83a9008a 0x186402040458272 0xb72020c00305d2 0x104438832106ca) (w 0x74c05380d5008a 0x2940058191112a 0x26c09c80d70512 0xc1446b81ce8083)) (q (w 0xe541b1858b0a9a 0x3340288040808b 0x14c05380d70232 0x14c08980030196) (w 0x10843b640418202 0xd4017831e80a3 0xd408980ee806b 0x14f423f84530e6e))) (q (q (w 0x79c144827b102e 0xd604d8139049a 0xa94415834b01dd 0x654302809b0e6e) (w 0x79c01a84190846 0x1be201ac139049a 0xc6c2d2873700b2 0x14e04d80a50006)) (q (w 0xc01b88bf0b49 0xb3c0b240378136 0xdc14d838b01de 0x2c05280530eda) (w 0x4e437a81e903c2 0x1be201bc09b02c6 0xdc06b807500ae 0x4e4020803502c6)))))) (q (q (q (q (q (w 0x26c00180cd0196 0xd606481568007 0x10aa01bc8fb0ef1 0x1de422f877908a6) (w 0x14e04d82a48083 0x1e4202bc09b0e6d 0x26c00640598136 0x2e04d800a801b)) (q (w 0xe12003c09b000d 0x26c44b40658136 0x32e04d872e80eb 0x220a06ac09b10e1) (w 0x26c20740d78136 0x44e04d8464821f 0x10fa08cc09b036d 0x26c45041398136))) (q (q (w 0x59604d83b482bf 0x22fa0bfc09b1239 0x26c25141858136 0x64604d869e8313) (w 0x5220c9c09b0899 0x26c22441498136 0xa604d8028832b 0x1ca00dc09b0035)) (q (w 0x26c02e40738136 0x141c132892480bb 0x7dc07b80f507de 0x26e0b581710982) (w 0x15c207ac22d04c1 0x2460c389450122 0xa2c36c808d060d 0xea4019408d851a)))) (q (q (q (w 0x6de08c847c81ef 0xb420e1c41707fd 0x8041e142038616 0x84e095868a841f) (w 0x87e02981891221 0x8a615e817906d9 0x62410f828106d1 0x43c0a5808e843f)) (q (w 0x8a410f843d009a 0xec0da404d8402 0x20fa047c08d00f6 0x52e1df829b065e) (w 0x6e00d818b08a9 0xad20c5c3770491 0xc0c183850b061a 0xe5417b858b0176))) (q (q (w 0x4b4342421f811a 0x199c09486848453 0x8ce1c684ae845b 0x24e24e809305ad) (w 0x14a122c26304b5 0x2340d24249874e 0x95e046850e834b 0x2da12ec08d0a21)) (q (w 0x23414b40b7811a 0x9a6046857884cb 0x141a138c08d0af9 0x234285428b811a) (w 0xa5e04686a4851b 0x1fca150c08d11a1 0x2340f142a5811a 0x7ae04681ea83c7))))) (q (q (q (q (w 0x1e3a0dac08d0369 0x23411742b5811a 0xb5604683d0845f 0xbc2000c08d0001) (w 0x2341b942dd811a 0x16046800485d3 0x2b210bc08d042d 0x23411040ad811a)) (q (w 0xbb604684b88443 0x1b2031c08d00c5 0x23404d406d811a 0xd7c01f8344811b) (w 0xe0048002807f 0x26312810d0c19 0x183434087050d11 0x1d142ac409b8d0a))) (q (q (w 0x4b434286830b92 0xbc61d48130821b 0x1cc217ac7af0d15 0x12bc15380ab0a2e) (w 0xa2c28642fb8746 0x8a6114862485ff 0xf4a181c30f0965 0xa34062430b8616)) (q (w 0xa362298052818b 0x1a22186c5510ce9 0x84a18fc64b0256 0x74121874b00c2) (w 0xfc055839680c3 0x184121801d02f2 0x74095831f02de 0x84e0d082fe80c3)))) (q (q (q (w 0x7dc48280cf046d 0xb642128052819f 0x120427084e3123e 0x100c49942ff80ca) (w 0xc7e1ca809d0b16 0xc7a190c4030139 0x153434381cf02d2 0x1a1428f83630802)) (q (w 0xdf4144811b03a6 0x48c0978679003a 0xc7e030812b0956 0x1a042b18173019d) (w 0xca600e83eb06c6 0x1274342846d0599 0xfcc20184df10f2 0x664341843d0792))) (q (q (w 0x17c420082c50fb6 0x16d41b1854d06a2 0x110a19bc1730706 0x10c34284df093a) (w 0xcdc343842d083a 0x1dd419482ff0c12 0x794144826304f6 0x41c00e84ab063e)) (q (w 0x48c0308609025e 0xf3c37f42ff8256 0xf54032840d0936 0x17401483a701aa) (w 0x4c18482d28053 0x33c0b9868710ea 0x168405580d10ac6 0xa41a884bd06c6))))))) (q (q (q (q (q (q (w 0x16c0ef862d0472 0x4bc08382ff02b6 0x7409180610c12 0x99c0d080628027) (w 0xd8c21884830a9a 0xa600e806d0216 0x1b4014826b0861 0xf243b94029803a)) (q (w 0x4e009801480c3 0x121c14583e30a19 0x50c0fb819b0342 0x18e14b82be802b) (w 0x6c4220849d0599 0x80401140d18aca 0x19b4105866685ff 0x32400181548417))) (q (q (w 0x6d60da810a82ab 0x1d840aa822301c9 0x4c44a802f049a 0x9dc35540e58246) (w 0x5240a5422384e6 0x1e5c17685eb029e 0x4fc2ba81f704a2 0x17cc2f14149800e)) (q (w 0x221c39c805d0292 0xdf40b181950446 0x98c13d827304ee 0x526072801d0026) (w 0xd14248836f10d9 0x1ce40fb849f06be 0x52c1d486aa8297 0x7444385e300ba)))) (q (q (q (w 0x91c128823901ca 0x4c09181490512 0x55c14e80d48297 0x3743b18080829f) (w 0xc080811701aa 0x4c0a5805b029e 0x40609181490512 0x28406a838b1281)) (q (w 0x4060098101018e 0x35208bc0c90bfd 0x5620a4c7610062 0x29408b81490dfa) (w 0x22ac2f54117848e 0x174036800509ca 0x59439c8103003a 0x2c09f8575110e))) (q (q (w 0x247c006c007001a 0x48c00981170c3e 0x4040ef81e901ca 0xdf4006861e80db) (w 0x7a40ef806d04e6 0x247a006c0e50202 0x17a036c5250252 0x17e02b80e30196)) (q (w 0x71c164846100a5 0x36402a87c50102 0x841b4836702ae 0x11043e2890c80ab) (w 0xef418a80d9006a 0x1d741af82610962 0x8e409181ef093a 0x17c42f285a109ca))))) (q (q (q (q (w 0xa1c46540d986a2 0x1da406c40e58e96 0x12a405d821281b3 0xd7c01f81eb0ff6) (w 0xda40f7836f03da 0x20c19980c7098e 0x6b400e80e501b2 0x77c14482510472)) (q (w 0x158c27280130246 0x7dc248403f86c6 0xfc1928179058e 0x197c328801d09ca) (w 0x77c14482510cd6 0x225403681230cae 0xfe094800d0026 0x31c428845b00a9))) (q (q (w 0x17c037817906d2 0xa2401f866d0092 0x2254036812303be 0xfe094800d0026) (w 0x15615c836f05f5 0x396110826f0be5 0x10c340817300a9 0x19bc072826d012a)) (q (w 0x39615b805880ab 0x6ac34041018746 0x12bc08082a70156 0xec402f80330746) (w 0x74327823900aa 0x77c14482510d12 0x22540368123061a 0x17e01f800d0026)))) (q (q (q (w 0xdc06c846b08f5 0x1740bc8441093a 0xd442f8845905ae 0x1241d8826d0bfa) (w 0x1a24186805f0d0a 0xa24128803f0c9e 0x48c44a806d03be 0x9fc01bc00d0026)) (q (w 0x180c28e8486807f 0xd9a02fc6890fae 0x22243cb83f90692 0xf2418e805f071a) (w 0x7dc1f786830872 0x264063810e80bf 0x5e424e81ef1162 0x98c1a885f105ae))) (q (q (w 0xec4186805f0133 0x7413c81bb038a 0x3401b82630026 0x28c458405f807e) (w 0x28e05480ef08b6 0x147c1a885a105a5 0x28c1b780570f52 0x247c0f2827d005e)) (q (w 0x17c01b800d0246 0x2a206cc013007e 0x168416982a306de 0x9f4017851f06a2) (w 0xdc0068123123e 0xfe009803f00be 0xfc34a861b0639 0x3640fb83ef0d06)))))) (q (q (q (q (q (w 0x17c48f827d061a 0xdc131800d003a 0x34019827c807f 0x7dc176405f806e) (w 0x4a418686510cbe 0x1efa054c4bf003a 0x196c1ca858b0e3e 0x2a423e83090252)) (q (w 0xec40e281df007e 0xdc02f8279001a 0x9441e087968153 0x3400981290416) (w 0xdc02f8279007e 0xe341b3405f8152 0xfdc20282a70cd6 0x1740bc83c907e6))) (q (q (w 0x198c2cf81730e8e 0x199c009801d02ba 0x25425f40a98252 0x6ec0e283b10152) (w 0x4a4333826304f2 0x3661c580588153 0x9f4017824d0146 0x4c09180a900da)) (q (w 0x17c01f8037001a 0xd9c1fc882a807f 0x4641c3828107d2 0x71423d884908fa) (w 0xfc0f4805f006e 0x15c05140a98026 0x9f4017824d0f52 0xfc0f480a900da)))) (q (q (q (w 0x4c091803700be 0x5e40f74037801a 0x1a24094866a807f 0xec43cb803f0be6) (w 0x98c13a82250432 0x3409181e90512 0x17e0098037048e 0x1b6094820b007d)) (q (w 0x19d434485fd0131 0xec4009806d0c9e 0x9d411282190f2e 0x34091828900db) (w 0x17c0098037048e 0xdc123806c8133 0x1b6006805f0026 0x704030c0610cc5))) (q (q (w 0x16d425f81790036 0x82c3358383000a 0x17c116801d0f2e 0x4a432f8651061a) (w 0xec40098037048e 0x18409340a3801a 0x16d425f81790036 0x82c3358383000a)) (q (w 0x1944186822d003a 0x6e1d881290cbe 0x1244078888d00a5 0x3bc0fb80290062) (w 0x6c1c6889f02f6 0x28c24e821d044e 0xc3402f822d003a 0x34094865f0ca2))))) (q (q (q (q (w 0x48c0098037048e 0x173c48182be8037 0x1bc034844106a2 0xdc094806d0036) (w 0x3402f822d03a6 0xc5c14b401b8132 0x129c02a83f50482 0x10c16582d70d02)) (q (w 0xd4404a85fd0be2 0xa6136866f0d12 0x9b401480930f2d 0x4c1238207003a) (w 0x1561c6824a8053 0x110426a87650d01 0xcc13a806901fa 0x15434483510b9e))) (q (q (w 0x193c33a80290762 0xdc04c81d30036 0x3402f822d0026 0x1fec29a8486801b) (w 0x143411781b48037 0x6840cd816b02e2 0xd8c2a681cd039e 0x187430786150053)) (q (w 0x8141e34033825a 0xa2c1958083090e 0xb54289850d0b5e 0x66c021816b02e2) (w 0x7343ad81cf0342 0xd8c1c1854d0bb6 0x19f433786750d02 0x81c00e84010066)))) (q (q (q (w 0x9cc14481d3014a 0x4c123800d0262 0xc00740338246 0x340988013018e) (w 0xe2c064802c806f 0x39c167836a805b 0x3541c5802d006e 0x3409880130246)) (q (w 0xa740208052805b 0xa2412680e110ca 0xdbc12a40418192 0x1c2fb802b0bd2) (w 0x98c13b827f05ae 0x29c01981230082 0x340988013005a 0x2522015c4e50992))) (q (q (w 0x126401580370ec6 0x4b40a6402b801a 0x1060f381e10852 0x1e003800b001d) (w 0x3401980410055 0x2840ff803e8017 0x340988013005a 0xadc029402b8066)) (q (w 0xae24f802a807f 0x29c27284c70016 0x340988013005a 0xaa005c0330992) (w 0x4c01680a7098e 0x4c401984e50992 0xd442f882d7001a 0x2c11c828904c6))))))))) (q (q (q (q (q (q (q (q (w 0x48c00680330082 0xa2412680068017 0x4c4091827b0092 0x4b4345402b8082) (w 0x9dc00340438c56 0x102c12880510512 0x10401580430016 0xb405080330246)) (q (w 0x2e00681310026 0x222412881550759 0x5c18d402b871a 0xd200bc0ed06d6) (w 0xac00380170006 0x48c1c682511112 0x4c01680a10066 0xda00bc00d0262))) (q (q (w 0x352015c0130192 0xac076836b059e 0x3409880130246 0x12a41338214806b) (w 0x73c0b48024806f 0x960e983630a9a 0xa9c15e833d0089 0xd406f802b004a)) (q (w 0x48c14481d30016 0xb4050800704ee 0x4c00681310066 0x1061758176804b) (w 0x104022c10d0011 0x139400e83510b9e 0x9dc1448025001e 0x2840198123000e)))) (q (q (q (w 0x15c0058131005a 0x1e0068013006a 0xa416a823d006d 0x73c1c1860d0c2a) (w 0xd8c2a681cd0286 0x3c18c82d2801f 0x16842f283df0452 0xdbc20581d306a2)) (q (w 0xc641908196804b 0xf7c0e7800f02d2 0xd441b185e50a9a 0x83a007c01d0452) (w 0x100c213825f093e 0x1340ed402989ca 0xde12f83f3093e 0xf2401b846d0595))) (q (q (w 0x5a40e8819908ce 0x15342da8029032e 0xe0c00485e50be2 0x8a4096835106c6) (w 0xa24131815b0056 0x7fc012800f0b92 0x7401984e50142 0x102c01a836f01be)) (q (w 0x4c4016809f002e 0x48c0098007001a 0x4b404d40078016 0x92409840098c42) (w 0x173c2378008801f 0x161c2c285e90b6a 0xadc19e860b060a 0xdac153800f0586))))) (q (q (q (q (w 0xac00b840b014e 0x2c11480e10472 0x4c4009802d000e 0xbc40214007801a) (w 0x1f9a003c00d000e 0x74c18282f3054e 0x4ac34140098102 0x28409c400b8c8a)) (q (w 0x118c06580ec801b 0x1c03b8081001a 0x13c12681e5005e 0x454091827704e6) (w 0xdbc2bf86e6801b 0x1c438c85a5001f 0x13c123828903d2 0x3444a812300b6))) (q (q (w 0x18b4039844a8027 0x7a40528719001e 0x48c3168289009e 0x3e0068895000e) (w 0x5e06580e30c91 0x1f408480470bd5 0x2fc46581ee804b 0x1aec34186cf0ed2)) (q (w 0x17a412a849d0472 0xb4c2d485a30ac6 0xe6400b80250612 0x8e400981230fc2) (w 0x214128871b06ea 0x91c02781df000e 0x5e0068895001e 0x464373857f0e31)))) (q (q (q (w 0x5c05380dd0102 0x1c6c027837503be 0x48c0078251048e 0x3444a8007010a) (w 0x3fc3f0400f8026 0x34009800f0142 0x4b4341400b8016 0x2e25f800b0c46)) (q (w 0xc3c00581790965 0x1a0c20986e70e32 0x172006c38d04a2 0x1992006c00d07aa) (w 0x31c40f85eb0006 0xda4007c0210156 0x1b3c0fb8491064a 0x127400683950a5e))) (q (q (w 0x2c1c682510f2e 0x17aa006c6830d76 0xda401080c70006 0x1f741d4871c8007) (w 0xe4c3ec8003064a 0x199435d86cf03ee 0x1a0c00586cf11fe 0x3438d83630ea2)) (q (w 0x3619284908007 0xdbc009c00b0661 0x3c25740038006 0x14bc009836f02f2) (w 0xc341800b072a 0xeec37340038d9e 0xc37b80bf0016 0x115a001c6830d76)))))) (q (q (q (q (q (w 0x3e12183b71036 0xe54297848d0d05 0xc32286bb0016 0x11dc20d80588007) (w 0x8dc0f6821a8027 0xf6a00bc1730602 0x5040e84021817e 0xc2443540258286)) (q (w 0xae06a82d10053 0xb605f804b0d61 0x2082017c3750661 0x9742d740338b16) (w 0x21201bc3cd006b 0x10605580bf009a 0x3a401380970199 0xdbc1c0402781de))) (q (q (w 0xe541db87510b16 0x3c403d404386c6 0xb601682f6808f 0xcd2025c02f0109) (w 0x17c416e404d8402 0xa5424f8351122e 0xc44021404f8526 0x9c41bc824e8087)) (q (w 0x47a028c2030eae 0x43c04240558176 0x10cc1e481b080b7 0x67c24a8445093a) (w 0x18612c823680bf 0x10ca02bc0570d51 0x212034c19f088a 0x2fc02d406d891e)))) (q (q (q (w 0x174490405b8156 0x1c6181872080df 0x1b12039c1fb07dd 0x3e415240779252) (w 0x1d441c0407d81f6 0x2062d085850b52 0x16341b487510df5 0xc3c0d4830506de)) (q (w 0x1d603a80128107 0xa6414d83890225 0x1943a080528127 0x25618e88570f7a) (w 0x1f9434a81b90321 0x2661748330812f 0x26e271815f037d 0xc4420a884b0c25))) (q (q (w 0x27e35883090e92 0x5ac0d9832303b9 0xb941f787db0eb6 0x3ec2c1854f043e) (w 0x1ec18582a1045e 0x16842a680a1804a 0x7dc1a883630086 0x2ec05a80bf07da)) (q (w 0x74420180f48147 0xc2403b803b1096 0x14424f84fd04ba 0xdaa052c6910d92) (w 0x29436b80e501b2 0x17942a6861500f6 0xd441b180430b42 0x1b5405580bb016a))))) (q (q (q (q (w 0x2fc04280a30c6e 0xcbc01f40a3815e 0xeea01fc36906d6 0x68401a40a38146) (w 0xbb40f584870656 0x1a5c37086ef08e2 0xd61c185db03ee 0xd403d83a911c1)) (q (w 0x1b141f680b50176 0x43a01ac2f70146 0x2fc0428035008e 0xda201ac2f70156) (w 0x9441c6879710de 0xfb40fb80a0808f 0xd8c2a683510b42 0x10c1ca852f00aa))) (q (q (w 0x1dc48d4043810a 0x9441c6841306d6 0x2bc04280430c6e 0x162c05580bf016a) (w 0x10e1dd8035072a 0x2bc04280470c75 0x1b140fb80ab017e 0x176c02182f7008f)) (q (w 0x191a021c0350706 0xe3415380910106 0x64c257836d05fa 0x2140bc80750126) (w 0x2ac02080bf015e 0x10617b8043006a 0x2bc04282330c75 0x10417b80ab017e)))) (q (q (q (w 0x195201ac0350086 0x1fc01f88ff074e 0x1b405583950a5e 0x1b041a885a10d5a) (w 0xd435883bb006a 0x1ac404082d0807f 0xcc1db4041813e 0x1ac40208085072a)) (q (w 0xd401f809f00fe 0xce01a86b10776 0x24aa01ac2d91075 0x68c363843504ba) (w 0xbfa01fc3930ba6 0x215c02984170f66 0x622020c201009a 0xe440c24043915e))) (q (q (w 0xe3444440559112 0x1de3ad800a80eb 0x7343ad832b0029 0xd8c2a683830bb6) (w 0x7241228288802b 0x844243407f83a6 0x1fc3ad80150656 0x5c40b582a10b5e)) (q (w 0x146c11c80b10042 0x3e428a85db0a9a 0x42c1c18363068a 0x48c1f681f7002b) (w 0x1c042801d017e 0x127424840818066 0x94400084e103f2 0xdbc2528357055e))))))) (q (q (q (q (q (q (w 0xee401e857f060a 0x41c08583950b16 0x1b14368830f0252 0x7405f80810d22) (w 0x60198007010a 0x21405f81230029 0x5600e81f7000e 0xf60f4825301a9)) (q (w 0xc34000812d0c2a 0x20f2000c0330102 0xad410b822f0672 0x197c0be81d702e2) (w 0x3ec05881cd0fb6 0xe0c28a80bf01e6 0x2141b1851b0a9a 0x9a2040c1a3000e))) (q (q (w 0x1ca417083e106e2 0xc9429189570552 0x164c1cf8167104e 0x8bc15082df0b5e) (w 0x2c43ed8171007e 0x2fc07880fb01f2 0xe542cd800b0346 0xe4c2e983630a9a)) (q (w 0x2fc0908007010a 0x1c04283950a5e 0xea4040822c8107 0xfb404180818216) (w 0x2140058001017e 0x20e019801d000e 0x5a411b825903a1 0x1a84173805310c6)))) (q (q (q (w 0x15341c18515017e 0x42c003808506c6 0x1c0428201017e 0x23cc16d801e8127) (w 0x1ca415381bd069e 0x8e4093832501b6 0x5a411b823503da 0xe4021805310c6)) (q (w 0x166c28a80930626 0x2fc09183950706 0x8040038085003a 0x40418033009a) (w 0xa9c0e18052803f 0xe7c413829f0c0a 0xfc15082df0b26 0x1f6c0e9816902e2))) (q (q (w 0x3ec07c80b100ee 0x2c05f83ed01e2 0xd8c2a683950b36 0x2fc0858007010a) (w 0x1c042801f0002 0x40208033003a 0x106c4444001803e 0x15fc06a836f094a)) (q (w 0x4083830d000e 0x1b4400086c50066 0x1854186803d0002 0x60008033025a) (w 0x744466832311ad 0x15341a885a10346 0x2e000800306c6 0x7400a81730041))))) (q (q (q (q (w 0x2c00ac007010a 0x1c5a00fc3830a2a 0x2c43888701000a 0x20400e81a3058a) (w 0x214005801d017e 0xc00083d500ba 0xd0c1474005803e 0xdaa005c48b090e)) (q (w 0xee41538647071a 0xa842c182e5060e 0x2bc02380250616 0xe542c580ab0176) (w 0xd8c2a683830bb6 0x235c11b401f81f6 0x3403840218776 0xa4411e82110dda))) (q (q (w 0x1004482819b0302 0x2c1958173058a 0xa8400f85af0b26 0x10bc07d80f9004a) (w 0x2ec1b1854d0bb6 0x1401080bf010a 0x41c1851503ee 0x161ca852f023a)) (q (w 0x36078805b05ed 0x51c01b401f80f6 0x16002801e8067 0xd442d083230d61) (w 0x16a002c0050d7a 0x22c00a403781e2 0x1b941ba857e802b 0x2201cc7110e2a)))) (q (q (q (w 0x9c01888a50222 0x15fc1cf80d506de 0x94418783b905be 0x1a1c3db86e50c42) (w 0x173c09681230e22 0x1c1ca858b06a2 0xb12004c0f10002 0xe2013c17300c2)) (q (w 0x400380850012 0x7404280bf004e 0x1400383830a2a 0xc605f810a8013) (w 0x7400380850012 0x2fc0134005800a 0x1c5a004c007010a 0x1c043db82ed0752))) (q (q (w 0x7dc0e8814102e6 0xd8c2a681a30982 0x3600680278002 0x341ec805d0109) (w 0xf541ca852f004e 0x99c1f7400d8002 0x2b4062402783e6 0xb8c1dd824f0132)) (q (w 0x3ec07c82a10b06 0xd442d0868d0d6a 0x68c35c814505de 0x1f6c0ba807b0002) (w 0x24d41b184350a9a 0x400686b90346 0xfbc10682d68073 0x1f6c0ea807d04ce)))))) (q (q (q (q (q (w 0x1ad435c861308ea 0xd8c2a683510be2 0x5441358072807b 0x5b42a7855503ba) (w 0x11d43ed822f04ae 0x3ec34686b9017a 0x153403c808501f2 0x41d486c306c6)) (q (w 0x1ac08f80f30caa 0x14bc1d486c3007a 0x11a40798655072a 0x1ec01c800d0002) (w 0xcc2006c0050006 0x124414780398682 0x66c0c081530422 0x5cc1628401120a))) (q (q (w 0x164c00583dd0656 0x9415082570b5e 0x3e407d81f70176 0x15341c185db0a2a) (w 0x145401080bf06c6 0x1ec0fb842f0706 0x12ba005c001001a 0xdc03d402189a2)) (q (w 0x2e005801e804b 0x110400885b1086d 0x4602884fb0542 0x25404280b70131) (w 0xeec18580110d82 0x1a3435a80fb0d62 0x25c36183510b42 0xe542c5852f063a)))) (q (q (q (w 0xb4042401180f6 0x14005801100f2 0x54005c00d0002 0x7740b38068801b) (w 0xa8438b854f0b5e 0x5ac0b883a9045e 0x2c40e687db0f6e 0x7404280bf0012)) (q (w 0x15341c185150346 0x1c1c985d306c6 0xe5429781210002 0x2fc00284690006) (w 0x4b400e8007010a 0xa32008c00d0016 0x72c15581b7083e 0x560f48251006a))) (q (q (w 0x16ec2c9832d06c1 0xabc154822f0542 0xd1c1ae86e501f2 0x64400a871506ea) (w 0x24343862103d2 0x2c42f2859b0a2a 0x11a41a883950706 0x740038085017e)) (q (w 0x340088001025a 0x212002c00b000a 0x1400e80070062 0x1d431b40058016) (w 0xbdc05f80af010a 0x12ec1e584030daa 0x5cc1c185b50d9e 0x2600086cd0d5a))))) (q (q (q (q (w 0x1ab400083d500dd 0x1436880090017 0x225439c400985ee 0x3636b877101fa) (w 0x340d8849d026d 0x8dc11c81ed0c5a 0x145436783d50b7a 0x2fc36880010706)) (q (w 0xc343568007010a 0x240968615020e 0x1ab43668173000a 0x692006c0050002) (w 0x7e40f8837b0566 0x12ec11b818d080e 0x1ab436686c902e6 0xe0c2da85150d9e))) (q (q (w 0x1c04280bf001a 0x1435686d10012 0x1400540098002 0x12b40ee400b85ee) (w 0x67404781830a9e 0x12ec36282c50802 0x16d436786cd0d22 0x2c00484690706)) (q (w 0xbdc00286ad0002 0x100c25d83c28017 0x9ec39c89230aa6 0x8e4316828904e6) (w 0x5cc11b823503da 0xc3405f861503d2 0x48c0038085025a 0x14542da80090016)))) (q (q (q (w 0x436683d50706 0x1ab2004c0050d5a 0x2e17b8005004a 0x7f40d781d90575) (w 0x42c04482c50802 0x5cc11b82350412 0x2fc36686910d92 0x2c3568007010a)) (q (w 0x141c185150da2 0xc04362400d8002 0x98c3b880d10792 0x7b411c862d0512) (w 0x14542da8237046a 0x5cc1a883830be2 0x2fc30a800d03d2 0x1c042812d061a))) (q (q (w 0x4366800b0246 0x2e00480050d5a 0xec0d78257034d 0x2d405d82c50802) (w 0x10bc3668691023a 0x41ca852f0012 0x78a006c0050d5a 0x3417b401184ba)) (q (w 0x21439686c4801b 0xe542c5800d000e 0x1400086cd0da2 0x127c23986d4802b) (w 0x9cc22082cd0e72 0x18b4144856504c6 0x17c428a82350472 0x5cc36b83510706)))))))) (q (q (q (q (q (w 0x2fc30a809703d2 0x1c042812d061a 0xc7400a800d0246 0x436680090016) (w 0x1fa000c0050d5a 0xd8c28d83450472 0x11040488866800b 0xb1434040098d16)) (q (w 0x62a006c1a30017 0xdaa00ac0850612 0x18bc04280ed0582 0x17d41b780d30e5a) (w 0xe542c586810cf2 0x18ba00ec2390156 0x7e12187dd00ae 0x7c34480650135))) (q (q (w 0x3ac127401f8472 0x7c04284e70806 0x1a1442b80970d16 0x1ddc33c831d003a) (w 0xe0c2ed85b5072a 0x8e40fb82370156 0x19d41b18563120a 0x76000868102e6)) (q (w 0xe543bb83230d09 0x121a00fc0010cf2 0x25c1e485ab02c2 0xe413240258c36) (w 0x1f74243832b0b5a 0x19f434487570fae 0x1a2c10183830bb6 0x210a016c3950eee)))) (q (q (q (w 0x127448088ad0506 0x105447883c9090e 0x7c012802d07d6 0x19e40fb83830bb6) (w 0x10bc00e83ed0cea 0x2343ed401d8002 0x142012c3630a9a 0x1a2c013826b0a26)) (q (w 0x1fec012864f0752 0x7dc1f7866f0cfa 0xd8c2b183950eee 0x1a2423988f0804b) (w 0x19d433c800d004a 0x74001822b003e 0x5c06d401d8002 0x128405c80330182))) (q (q (w 0x10bc0b982ad0602 0xe0c2da83630ac6 0x7d4158825c802f 0x2ac1e482370faa) (w 0x12840b9802100ba 0xe0c2da83630ac6 0x19f434480510096 0x1a0433c86750cde)) (q (w 0x41ca877709aa 0x19421486048043 0xa9c20183670912 0x5e41e487d507e6) (w 0x8400b808500ba 0x19e433a83830b6a 0x426a868102e6 0x10343f74021803e))))) (q (q (q (q (w 0xf544ab844100b2 0xe4c2e9805d0792 0x1ddc092868900da 0x960008675072a) (w 0xbe401580f10f85 0xf241ea843505be 0x1ddc33a81a300ba 0x1a2c1b1851b072a)) (q (w 0x243d240278002 0xbc344800b030e 0x68c0128027010a 0x433a83930ba6) (w 0x740108003003e 0x642005c0010ce6 0x7600f800b050a 0x193c17a889108b1))) (q (q (w 0x17c434581e90276 0x20cc17a402186a2 0x19d400e80210c1a 0x76000800b003e) (w 0xc000800d0ce9 0xbd2010c01d001b 0x9609e860d0622 0x1ddc306831105a1)) (q (w 0x3a013c679072a 0x7a409e862f02de 0x4940058027001f 0x400f8049031e) (w 0x5bc099860c804f 0x3e3178689001e 0x52015c22b030d 0x12242148819085a)))) (q (q (q (w 0x18bc00784150056 0x19e41ca80250eee 0x84013800b0002 0x212005c01f003a) (w 0x5cc33d400f800e 0x1a0400383830b6a 0x2a003c00b0002 0x30400840158032)) (q (w 0x12842c58087064e 0xe540278491090a 0x19d40fb87d70cf2 0x10bc340867d0cde) (w 0x1a2c234868906ea 0x128401940118002 0x121404380c10602 0x165c2da86790766))) (w 0x10bc34086750706 0x54008868906ea 0x2c0078001000e 0xf))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,31),(1,1917034),(2,48359209748111335300063254),(3,136355214311479),(4,9298280538115192758302),(5,450592),(6,15705358391),(7,704545),(9,1139547610426310770),(11,71028598223926865468809271),(12,16980516897),(13,33800682143498843958459825928895316611495287423010),(17,127558852821160),(20,9298244509318174548049),(34,111230473644551596780478497),(42,136905372795033),(44,2072776),(47,940943844211168035737010921517),(49,61147023387106425884889307076400316450),(51,1585335794150318160),(78,62129386946608),(97,7584022558),(103,93695994037013331371630617),(106,1638557),(107,136903761952921),(123,16979484705),(141,1085470876638576673),(151,10470228001),(152,10470162465),(179,194621209362531),(191,136904768585881),(195,9298280541963685781730),(280,166038134939707),(363,208915598835772),(398,15436898419),(424,413),(426,83568722632727),(433,432),(446,103915124400158),(449,420),(457,416),(458,428),(501,1135044010798555251),(503,58827899101234),(556,1711436585125765149),(606,517946396499173398),(608,517972784979566618),(618,129208119345182),(627,13208337187767973437495),(649,15089887040847405711394),(653,3547451),(655,16106790942),(665,3318049),(678,3547439),(689,3547447),(709,3514703),(715,3449175),(730,3449191),(745,3416427),(749,3449203),(851,13577938677313427013662),(915,1540278906014588953),(918,1504264404861640783),(933,563016481593032760),(943,4237642543515028428393852329292736487647182882),(1003,1135043453391888414),(1022,136903694680169),(1067,132506923581645),(1096,132502963200081),(1154,11437499272096421175334),(1161,11585118260682304167978),(1163,8120885328),(1195,1630362445917470779)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2253971 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (w 0x18bc27380d70ff9 0x19e2008c6790472 0xe542c586810e5a 0x19e200ac685001e) (w 0x400a4017802e 0x215c00840158016 0x19d418e8905019e 0xe0c2da83630ac6)) (q (w 0x1c00a8173001e 0x5c00086810016 0x43408675001e 0x30a003c00d0016) (w 0x2c007800106ea 0x3400c8684801b 0x3600086890016 0x6c0cd826b04b5))) (q (q (w 0x158c28d85db047a 0x7dc1b183830e96 0xdd4006868b0fae 0xfb4005800f0d12) (w 0x19d4217867d0cde 0x46000800709aa 0x27200ac0f709a9 0x5fc144840303a6)) (q (w 0x8ec031401784a2 0x12f4154816b000a 0x18bc1aa8727019e 0x173c0fb866f0246) (w 0xe0c2cb83630ac6 0x3c1a885a100ce 0x141d38016800b 0x48c1be86790a3e)))) (q (q (q (w 0x434284d50cea 0x138417380d6800b 0xb5c0cc849d0876 0x9b4128844104b6) (w 0x5e327812f08b2 0x17c41b1851b000a 0xfac0fb868b06a2 0x13540058675002a)) (q (w 0x1600380110002 0xd5408d82390979 0xdf4002841500aa 0xfac34581f7002e) (w 0x17c40088675002a 0x13541b1851b06a2 0x2c0078001000e 0x8e41188288800b))) (q (q (w 0x15341d4868b0e96 0xfbc131868906c6 0x13041f781050c9e 0xdd4001812303ee) (w 0xfba008c00f0d12 0x56135805f03da 0x1a1406a8029122d 0x19bc34580150ebe)) (q (w 0x1a241f680110be2 0x174c1a885cf0006 0x245a00bc00f0726 0x4c422c81e91122) (w 0x1d7c34280170c9e 0xfb4006868b002a 0x17c42e780030cde 0x3c1c985d306a2))))) (q (q (q (w 0x19d400280110d12 0x3600380010016 0x1641d48391025d 0x2c00380f70026) (w 0x8c20186a68023 0xf240c385cf07d6 0x241c985d312ae 0x4e000867506a2)) (q (w 0x5ac11f80b30469 0x16bc2998513026a 0x4c0b380150b5a 0xf240c3804500d6) (w 0x24489895708b2 0x19bc1f680110d16 0x19d400181a30cfa 0x158c1a885f10b9e))) (q (w 0xe4c2e983630a36 0x2c0078001000a 0x43398007001a 0x0) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H4 := by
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
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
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
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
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
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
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
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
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
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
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
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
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
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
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
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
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
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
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
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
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
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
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
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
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
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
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
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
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
  have u46 := (R u110 Z2329 110)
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
  have good : Claims4 f s2253971 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R (R Z1283 u91 91) u93 93),(R (R Z2646 u119 119) u123 123),Z3883⟩,⟨Z405,(R u96 (R u95 Z1634 95) 96),(R Z2911 u128 128),(R Z3975 u79 79)⟩,⟨(R u109 Z653 109),(R Z1979 u55 55),(R u63 Z3269 63),Z4141⟩,⟨(R u18 Z981 18),(R u48 Z2241 48),Z3661,(R u18 Z981 18)⟩⟩,⟨⟨(R u65 Z129 65),(R u82 Z1329 82),Z2691,Z3912⟩,⟨Z486,(R u98 Z1740 98),Z2968,Z4006⟩,⟨(R (R Z750 u7 7) u31 31),(R (R Z2061 u103 103) u112 112),Z3424,Z4163⟩,⟨(R u23 Z1037 23),(R u110 (R u109 Z2361 109) 110),Z3758,(R u23 Z1037 23)⟩⟩,⟨⟨(R u65 Z221 65),Z1403,Z2753,Z3933⟩,⟨Z532,(R (R Z1795 u97 97) u103 103),Z3012,(R Z4048 u91 91)⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z2119 34),Z3524,(R u18 (R u1 Z833 1) 18)⟩,⟨(R u82 Z1113 82),(R u48 (R Z2458 u46 46) 48),Z3803,(R u82 Z1113 82)⟩⟩,⟨⟨Z293,(R (R Z1473 u31 31) u61 61),Z2799,Z3954⟩,⟨Z607,Z1855,(R (R Z3120 u123 123) u128 128),(R Z4106 u103 103)⟩,⟨(R u82 Z910 82),(R Z2196 u59 59),Z3578,(R u82 Z910 82)⟩,⟨(R u96 Z1223 96),(R u34 (R u18 Z2560 18) 34),Z3849,(R u96 Z1223 96)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u18 Z1290 18),Z2656,Z3895⟩,⟨(R u1 Z423 1),(R (R u96 Z1658 96) u128 128),(R (R Z2935 u59 59) u61 61),(R Z3979 u79 79)⟩,⟨Z702,Z2011,Z3318,Z4148⟩,⟨(R u82 Z998 82),Z2257,Z3684,(R u82 Z998 82)⟩⟩,⟨⟨Z174,Z1337,Z2696,Z3916⟩,⟨(R Z510 u66 66),Z1751,Z2978,Z4014⟩,⟨(R u48 Z781 48),Z2080,Z3462,Z4167⟩,⟨Z1059,(R u110 (R u109 Z2365 109) 110),Z3764,Z1059⟩⟩,⟨⟨(R u65 Z232 65),(R u96 Z1433 96),Z2768,Z3937⟩,⟨Z547,(R u98 Z1826 98),Z3071,(R Z4057 u93 93)⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z2151 98),Z3540,(R u82 (R u65 Z859 65) 82)⟩,⟨(R u23 Z1130 23),Z2488,Z3816,(R u23 Z1130 23)⟩⟩,⟨⟨(R (R (R Z352 u79 79) u87 87) u103 103),Z1508,Z2859,Z3958⟩,⟨Z614,(R u109 Z1887 109),(R Z3199 u61 61),(R Z4110 u103 103)⟩,⟨Z917,(R (R Z2219 u111 111) u123 123),Z3593,Z917⟩,⟨(R u96 Z1228 96),(R u98 (R u82 Z2586 82) 98),Z3860,(R u96 Z1228 96)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u18 Z1303 18),Z2671,Z3899⟩,⟨(R u65 Z440 65),(R u34 (R u1 Z1669 1) 34),Z2948,(R Z3985 u93 93)⟩,⟨(R u110 Z715 110),(R u48 Z2020 48),Z3327,Z4154⟩,⟨(R u82 Z1009 82),Z2269,Z3704,(R u82 Z1009 82)⟩⟩,⟨⟨Z185,(R (R Z1363 u31 31) u59 59),Z2706,Z3920⟩,⟨Z519,Z1765,Z2994,(R (R Z4038 u91 91) u103 103)⟩,⟨(R u48 Z792 48),Z2093,Z3467,(R u48 Z792 48)⟩,⟨(R u18 Z1083 18),(R u63 (R u48 Z2388 48) 63),Z3784,(R u18 Z1083 18)⟩⟩,⟨⟨Z244,(R u96 Z1439 96),Z2781,Z3941⟩,⟨Z572,(R u98 Z1836 98),(R Z3093 u59 59),(R Z4061 u93 93)⟩,⟨(R u18 Z894 18),(R u110 (R u98 Z2160 98) 110),Z3547,(R u18 Z894 18)⟩,⟨(R (R (R u23 (R Z1155 u7 7) 23) u31 31) u55 55),Z2513,Z3829,(R (R (R u23 (R Z1155 u7 7) 23) u31 31) u55 55)⟩⟩,⟨⟨Z391,(R Z1526 u32 32),(R Z2881 u55 55),(R Z3962 u79 79)⟩,⟨Z618,(R u34 Z1917 34),Z3221,Z4116⟩,⟨(R u23 Z934 23),(R u48 Z2224 48),Z3602,(R u23 Z934 23)⟩,⟨Z1239,(R (R Z2615 u55 55) u59 59),Z3873,Z1239⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u82 Z1319 82),Z2680,(R Z3906 u103 103)⟩,⟨(R u65 Z449 65),(R u98 Z1735 98),(R Z2963 u125 125),Z3995⟩,⟨Z725,(R u48 Z2031 48),Z3337,Z4158⟩,⟨Z1023,(R u110 (R u109 Z2309 109) 110),Z3721,Z1023⟩⟩,⟨⟨(R Z191 u66 66),Z1394,(R (R Z2748 u119 119) u125 125),Z3926⟩,⟨Z528,Z1781,Z3001,(R Z4044 u91 91)⟩,⟨(R u96 Z815 96),(R u109 Z2103 109),Z3491,(R u96 Z815 96)⟩,⟨(R u82 Z1103 82),(R u63 Z2401 63),Z3792,(R u82 Z1103 82)⟩⟩,⟨⟨Z282,Z1464,Z2788,Z3947⟩,⟨Z599,(R u98 Z1840 98),Z3112,(R Z4079 u103 103)⟩,⟨(R u82 Z903 82),Z2179,Z3572,(R u82 Z903 82)⟩,⟨(R u23 Z1189 23),(R Z2539 u97 97),Z3835,(R u23 Z1189 23)⟩⟩,⟨⟨Z401,(R u96 Z1541 96),(R (R Z2906 u119 119) u128 128),(R (R Z3969 u79 79) u103 103)⟩,⟨Z630,(R u98 Z1943 98),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),Z4120⟩,⟨(R (R Z964 u87 87) u91 91),(R u48 Z2235 48),Z3632,(R (R Z964 u87 87) u91 91)⟩,⟨Z1251,Z2623,Z3879,Z1251⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z1286 u93 93),Z2647,Z3884⟩,⟨Z406,(R u96 (R u95 Z1637 95) 96),Z2912,(R Z3976 u79 79)⟩,⟨Z671,(R (R Z1982 u7 7) u55 55),(R u63 (R u48 Z3270 48) 63),Z4142⟩,⟨(R u18 Z983 18),(R u48 Z2242 48),Z3670,(R u18 Z983 18)⟩⟩,⟨⟨(R u65 Z130 65),(R u82 Z1331 82),Z2692,Z3913⟩,⟨Z489,(R u98 Z1742 98),Z2969,Z4008⟩,⟨Z777,(R (R Z2062 u103 103) u112 112),Z3428,Z4164⟩,⟨(R u23 Z1038 23),(R u110 (R u109 Z2362 109) 110),Z3760,(R u23 Z1038 23)⟩⟩,⟨⟨(R u65 Z226 65),Z1404,Z2755,Z3934⟩,⟨Z534,Z1799,Z3015,(R Z4049 u91 91)⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z2125 34),Z3536,(R u18 (R u1 Z836 1) 18)⟩,⟨(R u82 Z1115 82),(R u48 (R Z2459 u46 46) 48),Z3805,(R u82 Z1115 82)⟩⟩,⟨⟨(R Z298 u66 66),Z1500,Z2802,Z3955⟩,⟨Z611,(R Z1874 u45 45),(R (R Z3122 u123 123) u128 128),(R Z4107 u103 103)⟩,⟨(R u82 Z912 82),Z2198,Z3579,(R u82 Z912 82)⟩,⟨Z1224,(R u34 (R u18 Z2561 18) 34),Z3854,Z1224⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u18 Z1293 18),Z2664,Z3896⟩,⟨(R u1 Z424 1),(R u34 (R u1 Z1663 1) 34),(R (R Z2938 u59 59) u61 61),(R Z3980 u79 79)⟩,⟨Z703,(R u48 Z2013 48),Z3319,Z4150⟩,⟨(R u82 Z999 82),Z2258,Z3686,(R u82 Z999 82)⟩⟩,⟨⟨Z175,Z1343,Z2697,Z3917⟩,⟨Z512,Z1752,Z2990,Z4016⟩,⟨(R u48 Z784 48),(R Z2086 u45 45),Z3463,(R u48 Z784 48)⟩,⟨(R (R Z1070 u87 87) u93 93),(R u110 Z2374 110),Z3765,(R (R Z1070 u87 87) u93 93)⟩⟩,⟨⟨(R u65 Z233 65),Z1436,Z2776,Z3938⟩,⟨(R (R Z559 u79 79) u91 91),(R u98 Z1827 98),Z3085,(R Z4058 u93 93)⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z2152 98),Z3542,(R u82 (R u65 Z862 65) 82)⟩,⟨(R (R (R u23 Z1151 23) u31 31) u55 55),Z2499,Z3817,(R (R (R u23 Z1151 23) u31 31) u55 55)⟩⟩,⟨⟨Z353,Z1509,Z2871,Z3959⟩,⟨Z615,Z1888,(R (R Z3200 u46 46) u61 61),(R Z4111 u103 103)⟩,⟨(R u23 Z922 23),(R (R Z2221 u111 111) u123 123),Z3594,(R u23 Z922 23)⟩,⟨(R Z1231 u87 87),(R u98 (R u82 Z2587 82) 98),Z3861,(R Z1231 u87 87)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u18 Z1306 18),Z2673,(R Z3901 u91 91)⟩,⟨(R u65 Z443 65),(R u34 Z1719 34),(R (R Z2959 u123 123) u125 125),(R Z3986 u93 93)⟩,⟨(R u110 Z716 110),Z2021,Z3328,Z4155⟩,⟨(R u82 Z1011 82),(R Z2270 u112 112),Z3706,(R u82 Z1011 82)⟩⟩,⟨⟨Z186,(R (R Z1364 u31 31) u59 59),(R (R Z2722 u55 55) u61 61),Z3921⟩,⟨Z522,Z1766,Z2995,(R Z4039 u91 91)⟩,⟨(R u48 Z795 48),Z2094,Z3473,(R u48 Z795 48)⟩,⟨(R u18 Z1087 18),(R u63 (R u48 Z2390 48) 63),Z3786,(R u18 Z1087 18)⟩⟩,⟨⟨Z275,Z1452,Z2782,Z3942⟩,⟨Z575,(R u98 Z1837 98),(R Z3094 u59 59),(R Z4062 u93 93)⟩,⟨(R u18 (R Z900 u2 2) 18),(R u110 (R u98 Z2161 98) 110),Z3553,(R u18 (R Z900 u2 2) 18)⟩,⟨Z1182,Z2525,Z3830,Z1182⟩⟩,⟨⟨Z395,(R u96 Z1538 96),(R Z2883 u55 55),(R (R Z3964 u79 79) u91 91)⟩,⟨Z621,(R u98 Z1932 98),(R u110 Z3222 110),Z4117⟩,⟨(R u23 Z935 23),(R u48 Z2228 48),Z3603,(R u23 Z935 23)⟩,⟨Z1242,(R (R Z2616 u55 55) u59 59),Z3874,Z1242⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u82 Z1322 82),Z2681,Z3907⟩,⟨(R u65 Z450 65),(R u98 Z1736 98),(R (R Z2964 u123 123) u125 125),Z3996⟩,⟨(R Z747 u31 31),Z2053,Z3339,Z4160⟩,⟨(R u23 Z1025 23),(R u110 (R u109 Z2311 109) 110),Z3722,(R u23 Z1025 23)⟩⟩,⟨⟨(R u1 Z211 1),Z1397,(R (R Z2750 u119 119) u125 125),(R Z3928 u103 103)⟩,⟨Z529,Z1782,Z3003,(R Z4045 u91 91)⟩,⟨(R u96 Z817 96),Z2106,Z3493,(R u96 Z817 96)⟩,⟨(R u82 Z1107 82),(R u63 Z2402 63),Z3793,(R u82 Z1107 82)⟩⟩,⟨⟨Z287,(R (R Z1469 u31 31) u61 61),Z2793,(R Z3949 u103 103)⟩,⟨Z601,(R u98 Z1841 98),Z3113,Z4081⟩,⟨(R u82 Z906 82),(R Z2191 u59 59),Z3574,(R u82 Z906 82)⟩,⟨(R u23 Z1192 23),Z2541,Z3837,(R u23 Z1192 23)⟩⟩,⟨⟨Z402,(R u96 Z1542 96),(R (R Z2907 u119 119) u128 128),(R Z3970 u79 79)⟩,⟨Z632,(R u98 Z1944 98),(R u63 Z3265 63),Z4121⟩,⟨Z970,(R u48 Z2236 48),Z3639,Z970⟩,⟨Z1259,(R (R Z2641 u119 119) u123 123),Z3880,Z1259⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z1287 u91 91) u93 93),Z2652,Z3885⟩,⟨(R u1 Z417 1),(R u96 (R u95 Z1640 95) 96),Z2932,(R Z3977 u79 79)⟩,⟨Z674,(R (R Z1983 u7 7) u55 55),(R u63 (R u48 Z3272 48) 63),Z4144⟩,⟨(R u18 Z985 18),Z2252,Z3680,(R u18 Z985 18)⟩⟩,⟨⟨Z139,(R u82 Z1332 82),Z2693,Z3914⟩,⟨Z497,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2972,Z4010⟩,⟨Z778,Z2064,Z3445,Z4165⟩,⟨(R u23 Z1039 23),(R u110 (R u109 Z2363 109) 110),Z3762,(R u23 Z1039 23)⟩⟩,⟨⟨(R u65 Z227 65),(R Z1415 u32 32),Z2762,Z3935⟩,⟨Z536,(R u34 Z1802 34),Z3016,(R (R Z4053 u93 93) u103 103)⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z2145 98),Z3538,(R u18 (R u1 Z838 1) 18)⟩,⟨(R u82 Z1120 82),(R u48 Z2460 48),Z3806,(R u82 Z1120 82)⟩⟩,⟨⟨(R (R (R Z350 u79 79) u87 87) u103 103),Z1506,Z2804,Z3956⟩,⟨Z612,(R Z1877 u45 45),Z3177,(R Z4108 u103 103)⟩,⟨(R u82 Z914 82),Z2211,Z3582,(R u82 Z914 82)⟩,⟨(R u96 Z1225 96),(R u98 (R u82 Z2577 82) 98),Z3858,(R u96 Z1225 96)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u18 Z1297 18),Z2665,(R Z3897 u79 79)⟩,⟨Z429,(R u34 (R u1 Z1666 1) 34),Z2946,(R Z3983 u91 91)⟩,⟨(R u110 Z706 110),(R u48 Z2016 48),Z3321,Z4152⟩,⟨(R u82 Z1000 82),Z2259,Z3688,(R u82 Z1000 82)⟩⟩,⟨⟨Z176,Z1349,Z2699,Z3918⟩,⟨Z513,Z1763,Z2991,(R (R Z4034 u91 91) u93 93)⟩,⟨(R u48 Z786 48),(R Z2089 u45 45),Z3464,(R u48 Z786 48)⟩,⟨Z1076,(R u110 Z2375 110),Z3773,Z1076⟩⟩,⟨⟨(R u65 Z237 65),(R u96 Z1437 96),Z2778,Z3939⟩,⟨(R (R Z564 u79 79) u91 91),(R u98 Z1828 98),Z3091,(R Z4059 u93 93)⟩,⟨(R u82 (R u65 Z864 65) 82),(R u110 (R u98 Z2154 98) 110),Z3543,(R u82 (R u65 Z864 65) 82)⟩,⟨(R (R (R u23 (R Z1153 u7 7) 23) u31 31) u55 55),Z2511,Z3823,(R (R (R u23 (R Z1153 u7 7) 23) u31 31) u55 55)⟩⟩,⟨⟨Z382,Z1510,Z2872,Z3960⟩,⟨Z616,(R u109 Z1898 109),(R (R Z3201 u46 46) u61 61),(R Z4112 u103 103)⟩,⟨(R u23 Z924 23),(R (R Z2222 u111 111) u123 123),Z3595,(R u23 Z924 23)⟩,⟨Z1235,Z2594,Z3866,Z1235⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1311,Z2678,(R Z3902 u93 93)⟩,⟨(R u65 Z446 65),(R u34 Z1723 34),(R (R Z2960 u123 123) u125 125),Z3991⟩,⟨(R u110 Z717 110),(R u48 Z2025 48),Z3333,Z4156⟩,⟨(R u82 Z1012 82),(R Z2271 u112 112),Z3716,(R u82 Z1012 82)⟩⟩,⟨⟨Z187,(R (R Z1366 u31 31) u59 59),(R (R Z2726 u55 55) u61 61),(R Z3923 u91 91)⟩,⟨Z524,Z1770,Z2997,(R Z4042 u91 91)⟩,⟨(R Z798 u32 32),(R u109 Z2096 109),Z3488,(R Z798 u32 32)⟩,⟨(R u18 Z1089 18),(R u63 (R u48 Z2392 48) 63),Z3787,(R u18 Z1089 18)⟩⟩,⟨⟨Z276,Z1453,Z2783,(R Z3944 u91 91)⟩,⟨Z593,(R u98 Z1838 98),(R Z3096 u59 59),(R Z4063 u93 93)⟩,⟨(R u82 Z901 82),Z2170,Z3560,(R u82 Z901 82)⟩,⟨(R u23 Z1185 23),(R Z2537 u97 97),Z3831,(R u23 Z1185 23)⟩⟩,⟨⟨Z398,(R u96 Z1539 96),(R Z2884 u55 55),(R (R Z3965 u79 79) u93 93)⟩,⟨Z624,(R u110 (R u98 Z1936 98) 110),(R u110 Z3223 110),Z4118⟩,⟨(R u23 Z936 23),(R u48 Z2229 48),Z3613,(R u23 Z936 23)⟩,⟨Z1247,(R (R Z2619 u55 55) u59 59),Z3875,Z1247⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u82 Z1323 82),Z2682,Z3910⟩,⟨(R u65 Z452 65),(R u98 Z1737 98),Z2965,Z4002⟩,⟨(R (R Z748 u7 7) u31 31),Z2056,Z3341,Z4161⟩,⟨(R u23 Z1027 23),(R u109 Z2320 109),Z3724,(R u23 Z1027 23)⟩⟩,⟨⟨(R u1 Z212 1),Z1398,(R Z2751 u125 125),Z3929⟩,⟨Z530,Z1792,Z3004,(R Z4046 u91 91)⟩,⟨(R u96 Z820 96),(R u109 Z2109 109),Z3495,(R u96 Z820 96)⟩,⟨(R u82 Z1108 82),(R u48 Z2453 48),Z3799,(R u82 Z1108 82)⟩⟩,⟨⟨Z288,(R (R Z1470 u31 31) u61 61),Z2794,Z3950⟩,⟨Z605,Z1850,(R (R Z3118 u123 123) u128 128),Z4088⟩,⟨(R u82 Z907 82),(R Z2193 u59 59),Z3575,(R u82 Z907 82)⟩,⟨(R Z1208 u32 32),(R u34 (R u18 Z2551 18) 34),Z3839,(R Z1208 u32 32)⟩⟩,⟨⟨Z403,(R Z1551 u93 93),(R (R Z2909 u119 119) u128 128),(R Z3973 u79 79)⟩,⟨(R Z643 u45 45),(R u110 (R u98 Z1948 98) 110),(R u63 Z3266 63),Z4122⟩,⟨(R u18 Z971 18),Z2239,Z3641,(R u18 Z971 18)⟩,⟨Z1260,(R (R Z2642 u119 119) u123 123),Z3881,Z1260⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1288,Z2654,Z3886⟩,⟨(R u1 Z421 1),(R u96 Z1643 96),(R (R Z2934 u59 59) u61 61),(R Z3978 u79 79)⟩,⟨Z683,(R (R Z1984 u7 7) u55 55),Z3317,Z4146⟩,⟨(R u82 Z997 82),Z2253,Z3683,(R u82 Z997 82)⟩⟩,⟨⟨Z172,(R u82 Z1334 82),Z2694,Z3915⟩,⟨Z498,Z1746,Z2977,Z4012⟩,⟨Z779,Z2067,Z3460,Z4166⟩,⟨Z1048,(R u110 (R u109 Z2364 109) 110),Z3763,Z1048⟩⟩,⟨⟨(R u65 Z231 65),(R u96 Z1432 96),Z2767,Z3936⟩,⟨Z542,(R u34 Z1811 34),Z3017,(R Z4054 u93 93)⟩,⟨(R u18 (R u1 Z840 1) 18),(R u110 (R u98 Z2148 98) 110),Z3539,(R u18 (R u1 Z840 1) 18)⟩,⟨Z1126,(R u48 (R Z2461 u46 46) 48),Z3809,Z1126⟩⟩,⟨⟨(R (R (R Z351 u79 79) u87 87) u103 103),Z1507,Z2805,Z3957⟩,⟨Z613,(R u109 Z1886 109),(R (R Z3198 u46 46) u61 61),(R Z4109 u103 103)⟩,⟨(R u82 (R Z916 u66 66) 82),(R (R Z2217 u111 111) u123 123),Z3591,(R u82 (R Z916 u66 66) 82)⟩,⟨(R u96 Z1226 96),(R u98 (R u82 Z2583 82) 98),Z3859,(R u96 Z1226 96)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R u18 Z1299 18),Z2670,Z3898⟩,⟨(R u65 Z434 65),(R u34 (R u1 Z1668 1) 34),Z2947,(R Z3984 u91 91)⟩,⟨Z714,(R u48 Z2019 48),Z3325,Z4153⟩,⟨(R u82 Z1007 82),Z2265,Z3697,(R u82 Z1007 82)⟩⟩,⟨⟨Z184,Z1355,Z2700,(R Z3919 u79 79)⟩,⟨Z518,Z1764,Z2992,(R Z4036 u91 91)⟩,⟨(R u48 Z790 48),(R u109 Z2091 109),Z3465,(R u48 Z790 48)⟩,⟨(R u18 Z1077 18),(R (R u110 Z2381 110) u112 112),Z3774,(R u18 Z1077 18)⟩⟩,⟨⟨(R u65 Z239 65),(R u96 Z1438 96),Z2779,(R Z3940 u79 79)⟩,⟨Z571,(R u98 Z1829 98),(R Z3092 u59 59),(R Z4060 u93 93)⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z2157 98),Z3545,(R u82 (R u65 Z866 65) 82)⟩,⟨(R (R (R u23 (R Z1154 u7 7) 23) u31 31) u55 55),Z2512,Z3826,(R (R (R u23 (R Z1154 u7 7) 23) u31 31) u55 55)⟩⟩,⟨⟨Z389,Z1519,(R Z2880 u55 55),(R Z3961 u79 79)⟩,⟨Z617,(R u34 Z1911 34),(R u110 Z3220 110),(R Z4113 u103 103)⟩,⟨Z926,Z2223,Z3596,Z926⟩,⟨Z1236,Z2598,Z3868,Z1236⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u82 Z1316 82),Z2679,Z3904⟩,⟨(R u65 Z447 65),(R u34 (R Z1729 u2 2) 34),(R (R Z2961 u123 123) u125 125),(R Z3993 u103 103)⟩,⟨Z718,(R u48 Z2028 48),Z3335,Z4157⟩,⟨Z1021,(R Z2275 u112 112),Z3719,Z1021⟩⟩,⟨⟨(R Z190 u66 66),(R (R Z1367 u31 31) u59 59),(R (R Z2747 u119 119) u125 125),(R Z3924 u93 93)⟩,⟨Z525,Z1780,Z2998,(R Z4043 u91 91)⟩,⟨Z814,(R u109 Z2102 109),Z3489,Z814⟩,⟨(R u18 Z1094 18),(R u63 Z2399 63),Z3789,(R u18 Z1094 18)⟩⟩,⟨⟨Z281,Z1455,Z2787,(R Z3945 u93 93)⟩,⟨Z594,(R u98 Z1839 98),Z3111,(R Z4064 u93 93)⟩,⟨(R u82 Z902 82),Z2172,Z3566,(R u82 Z902 82)⟩,⟨(R u23 Z1186 23),(R Z2538 u97 97),Z3833,(R u23 Z1186 23)⟩⟩,⟨⟨Z400,(R u96 Z1540 96),Z2898,(R Z3967 u79 79)⟩,⟨Z626,(R u110 (R u98 Z1942 98) 110),(R (R Z3225 u125 125) u128 128),Z4119⟩,⟨Z953,(R u48 Z2230 48),Z3620,Z953⟩,⟨Z1248,(R (R Z2620 u55 55) u59 59),Z3876,Z1248⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u82 Z1328 82),Z2690,Z3911⟩,⟨Z459,(R u98 Z1739 98),Z2966,Z4003⟩,⟨(R (R Z749 u7 7) u31 31),(R (R Z2059 u103 103) u112 112),Z3408,Z4162⟩,⟨Z1032,(R (R (R u109 Z2328 109) u111 111) u125 125),Z3756,Z1032⟩⟩,⟨⟨(R u1 Z213 1),Z1402,(R (R Z2752 u119 119) u125 125),Z3932⟩,⟨Z531,(R (R Z1794 u97 97) u103 103),Z3007,(R Z4047 u91 91)⟩,⟨Z830,Z2117,Z3496,Z830⟩,⟨(R u82 Z1109 82),(R u48 (R Z2456 u46 46) 48),Z3800,(R u82 Z1109 82)⟩⟩,⟨⟨Z289,(R (R Z1471 u31 31) u61 61),Z2795,Z3953⟩,⟨Z606,Z1852,(R (R Z3119 u123 123) u128 128),(R Z4103 u103 103)⟩,⟨(R u82 Z909 82),(R Z2195 u59 59),Z3577,(R u82 Z909 82)⟩,⟨(R u96 Z1222 96),(R u34 (R u18 Z2557 18) 34),Z3841,(R u96 Z1222 96)⟩⟩,⟨⟨Z404,(R u96 (R u95 Z1633 95) 96),(R (R Z2910 u119 119) u128 128),(R Z3974 u79 79)⟩,⟨(R u109 Z651 109),(R u98 Z1950 98),(R u63 (R u48 Z3267 48) 63),Z4123⟩,⟨(R u18 Z972 18),(R u48 Z2240 48),Z3644,(R u18 Z972 18)⟩,⟨(R (R Z1282 u91 91) u93 93),(R (R Z2645 u119 119) u123 123),Z3882,(R (R Z1282 u91 91) u93 93)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
