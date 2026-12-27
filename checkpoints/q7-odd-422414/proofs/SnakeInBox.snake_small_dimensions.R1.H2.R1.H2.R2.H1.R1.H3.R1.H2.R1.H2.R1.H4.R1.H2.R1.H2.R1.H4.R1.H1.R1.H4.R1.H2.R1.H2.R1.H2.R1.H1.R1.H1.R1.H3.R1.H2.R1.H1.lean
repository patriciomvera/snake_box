import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s2546772 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 34638441930775) (lf 133056343859362) (lf 3440987)) (node (lf 99516339626131) (lf 139101174472877) (lf 139104396091565) (lf 1278053)) (node (lf 1482915) (lf 14027432139) (lf 1135041812513849524) (lf 12886392886)) (node (lf 26941189316623) (lf 14564384919) (lf 778303) (lf 131956025983066))) (node (node (lf 13355835527) (lf 66524279136309) (lf 1044962122311188646) (lf 3391851)) (node (lf 729111) (lf 581699) (lf 1974385) (lf 14631026778)) (node (lf 8486285992611741450374) (lf 5436465225) (lf 13872528070710125199416) (lf 119859250413626)) (node (lf 96218677297294) (lf 1794139) (lf 3522823) (lf 136355146301546))) (node (node (lf 10403045515) (lf 33539064422427) (lf 1117024664621220008) (lf 3375481)) (node (lf 120407194820747) (lf 118210990497927) (lf 64329148424243) (lf 1335363)) (node (lf 58827026571307) (lf 133605361361107) (lf 8255332443) (lf 16241918066)) (node (lf 1466419) (lf 68725718605909) (lf 3424567) (lf 1466419))) (node (node (lf 86871016292486) (lf 1548349) (lf 129758144315562) (lf 3408255)) (node (lf 87421510402190) (lf 15638143177) (lf 68727597867123) (lf 16912769148)) (node (lf 6862972516324592599178) (lf 16443449557) (lf 139104664395965) (lf 15704342606)) (node (lf 8929043885775664726162) (lf 9298154428528259072156) (lf 3375433) (lf 8929043885775664726162)))) (node (node (node (lf 1204363) (lf 11437260579666835849238) (lf 893029) (lf 3514795)) (node (lf 3691175955) (lf 7084401006900703232156) (lf 1135037413930401964) (lf 16241623154)) (node (lf 98967590600866) (lf 15906513101) (lf 2040023) (lf 119858981978166)) (node (lf 91276186993368266130636814) (lf 66526426882133) (lf 8658034801) (lf 15435874405))) (node (node (lf 7305658333200028598407) (lf 106115288719541) (lf 66527500754985) (lf 3375473)) (node (lf 87421711769747) (lf 11953940565911115726914) (lf 111225898279995991998988336) (lf 16107421808)) (node (lf 7046766631) (lf 16174948553) (lf 16712114361) (lf 131953878499386)) (node (lf 62125695688745) (lf 104576584825608357357961242) (lf 3309861) (lf 138554572243056))) (node (node (lf 13624369291) (lf 94905178124558541550665754) (lf 58830516477995) (lf 3473785)) (node (lf 6862900449933387776138) (lf 5436416071) (lf 13651140117478999998514) (lf 14362632278)) (node (lf 58827026554891) (lf 133605361344659) (lf 8255135803) (lf 14362001475)) (node (lf 63225878470707) (lf 14832853197) (lf 3359035) (lf 63225878470707))) (node (node (lf 1812127763) (lf 106115557187765) (lf 68727060930667) (lf 3539327)) (node (lf 87421510402190) (lf 58829979639883) (lf 68727597867093) (lf 11677491246)) (node (lf 3288703019) (lf 16443416725) (lf 139104597278908) (lf 16912449614)) (node (lf 7852171315) (lf 14832836817) (lf 3457359) (lf 7852171315)))) (node (node (node (lf 1105927) (lf 12416639143) (lf 57731273482279) (lf 3359079)) (node (lf 47832446984199) (lf 4228341807) (lf 7584211023) (lf 1335454)) (node (lf 30239724199943) (lf 61028197556295) (lf 1990839) (lf 131953610063926)) (node (lf 91277957943849737030778894) (lf 8120901717) (lf 3326211) (lf 16912449637))) (node (node (lf 1138699) (lf 136902151184553) (lf 136905372803303) (lf 3482023)) (node (lf 102814874558611) (lf 14228750536) (lf 132507057660081) (lf 11677319203)) (node (lf 15637749927) (lf 63227757764691) (lf 136905641238745) (lf 1572931)) (node (lf 132503030849709) (lf 121510733439131) (lf 3359023) (lf 132503030849709))) (node (node (lf 5301723147) (lf 103916399648923) (lf 109412288176132714901618730) (lf 3375485)) (node (lf 846763051944411276) (lf 7047159881) (lf 16443662515) (lf 15436374118)) (node (lf 102816082665643) (lf 1744981) (lf 68727329366109) (lf 16107044931)) (node (lf 100617462112403) (lf 121510733455517) (lf 3522875) (lf 100617462112403))) (node (node (lf 12013707411) (lf 103916399665309) (lf 68727060930637) (lf 11678220334)) (node (lf 811043) (lf 129207314768011) (lf 139104664576213) (lf 11677769774)) (node (lf 12684992683) (lf 52232641470487) (lf 1056879) (lf 128657222615126)) (node (lf 16443154611) (lf 1769680) (lf 3359063) (lf 16443154611)))) (node (node (node (lf 4764917767) (lf 12282290327) (lf 13208364209916567142438) (lf 3539303)) (node (lf 118208171532423) (lf 106115490054320) (lf 7449960495) (lf 1573022)) (node (lf 127005338443943) (lf 100949364644899552838074382) (lf 1117025763931635894) (lf 12886425658)) (node (lf 96218744414351) (lf 16711885015) (lf 3482023) (lf 136354877866086))) (node (node (lf 5033517067) (lf 1116998273120764072) (lf 132506789159081) (lf 3424627)) (node (lf 120409073885339) (lf 56630687948871) (lf 132506990543024) (lf 12482723875)) (node (lf 15637881001) (lf 63227757748243) (lf 8389615723) (lf 1572965)) (node (lf 132504104607917) (lf 120960977617050) (lf 3506479) (lf 132504104607917))) (node (node (lf 43433863536651) (lf 103366643826858) (lf 129207851638955) (lf 3473789)) (node (lf 8117414155484147122316) (lf 15638012103) (lf 16309182643) (lf 16241279011)) (node (lf 102816082649227) (lf 14564368595) (lf 114852675792889672658288700) (lf 14362001486)) (node (lf 133603213631667) (lf 14832803997) (lf 3178821) (lf 133603213631667))) (node (node (lf 12013756563) (lf 139100906021021) (lf 132507057873069) (lf 1278019)) (node (lf 1859747) (lf 5436448843) (lf 139104664330421) (lf 133052584837166)) (node (lf 15906250925) (lf 12617996333166656798742) (lf 1007711) (lf 138552827412566)) (node (lf 12685058197) (lf 106994141352965631956762658) (lf 3490135) (lf 12685058197))))) (node (node (node (node (lf 1138823) (lf 31339772698647) (lf 133056612294818) (lf 3490139)) (node (lf 117108525670547) (lf 139101174472861) (lf 132507057627309) (lf 15436316774)) (node (lf 1417385) (lf 14832738507) (lf 1135043461982617780) (lf 12214362166)) (node (lf 34637770743847) (lf 14430134423) (lf 14093889000143992897598) (lf 133055537627226))) (node (node (lf 11208417415) (lf 3825655849) (lf 1908841) (lf 3441003)) (node (lf 729145) (lf 614467) (lf 62129722695761) (lf 1294437)) (node (lf 8486322021408760414342) (lf 7583965263) (lf 13872528070710125068344) (lf 12483076154)) (node (lf 1450033) (lf 51133398278219) (lf 3178789) (lf 138554169589866))) (node (node (lf 11476787339) (lf 32439015923739) (lf 1925227) (lf 3408249)) (node (lf 120409073901723) (lf 117661167575174) (lf 67627683438675) (lf 639011)) (node (lf 58827831877675) (lf 120410819158163) (lf 8255332411) (lf 16644571256)) (node (lf 32439284441139) (lf 68725718605901) (lf 3473719) (lf 32439284441139))) (node (node (lf 95667109314694) (lf 68723570860085) (lf 1062978719843958954) (lf 3441023)) (node (lf 10671571094) (lf 14564270217) (lf 66528306159701) (lf 100067235512366)) (node (lf 8633859947400709554314) (lf 14564368533) (lf 139104127525053) (lf 16107044942)) (node (lf 8929061900174174208146) (lf 6376087639) (lf 3359055) (lf 8929061900174174208146)))) (node (node (node (lf 1335435) (lf 11437260579116744491030) (lf 958565) (lf 3162467)) (node (lf 5838659603) (lf 9298010295745849426076) (lf 1135039063399170220) (lf 16644276344)) (node (lf 1368103) (lf 14027432077) (lf 2039991) (lf 12214640694)) (node (lf 91277957943850287122169894) (lf 5973401685) (lf 3162371) (lf 16107044965))) (node (node (lf 73735) (lf 106115288719529) (lf 66528037642313) (lf 3408241)) (node (lf 87421711769739) (lf 1679561) (lf 111225898279995991730552880) (lf 16241639538)) (node (lf 3825606697) (lf 131955422757064) (lf 16712016089) (lf 133053390143546)) (node (lf 7583703087) (lf 104576584825608357357895706) (lf 3326245) (lf 136355683172466))) (node (node (lf 13624500363) (lf 94905178124558541550600218) (lf 109412288176133265261609034) (lf 3539321)) (node (lf 8043492070650799079562) (lf 5973286983) (lf 13651140116928103333938) (lf 14630469667)) (node (lf 58827831861259) (lf 981902380739747986) (lf 2072701) (lf 14630469699)) (node (lf 63225610002451) (lf 16980353243) (lf 3391803) (lf 63225610002451))) (node (node (lf 5570256915) (lf 106115557187757) (lf 62129722712141) (lf 1294492)) (node (lf 319523) (lf 50033081278475) (lf 68727597867061) (lf 11677581358)) (node (lf 4094009387) (lf 1761367) (lf 139104060407996) (lf 119861129461846)) (node (lf 4094107701) (lf 14765719760) (lf 3490127) (lf 4094107701)))) (node (node (node (lf 1543626759) (lf 12416639127) (lf 57731273252903) (lf 3424615)) (node (lf 100615985488019) (lf 4228309039) (lf 7584210991) (lf 11678236718)) (node (lf 56628540203047) (lf 100949364644900102929465414) (lf 1892567) (lf 133053121708086)) (node (lf 97318524510375) (lf 8120901705) (lf 3350935) (lf 128658296356966))) (node (node (lf 1812062219) (lf 1116998273120780468) (lf 132506789404873) (lf 3539313)) (node (lf 120407060603027) (lf 1630279) (lf 132506789224625) (lf 11678277678)) (node (lf 12416589993) (lf 63228026200147) (lf 136905641107641) (lf 1572942)) (node (lf 106114751783081) (lf 121510733373595) (lf 3408175) (lf 106114751783081))) (node (node (lf 3154239495) (lf 103916399583387) (lf 130307900334283) (lf 3391869)) (node (lf 990878240020267148) (lf 99135754527527676485877768) (lf 134706483716307) (lf 15704809578)) (node (lf 96218878664843) (lf 5973385299) (lf 68727329235005) (lf 16241279043)) (node (lf 102816485367955) (lf 139103053766861) (lf 3326269) (lf 102816485367955))) (node (node (lf 10403111059) (lf 139100906021045) (lf 68727060930605) (lf 12215091254)) (node (lf 1368227) (lf 119860459298954) (lf 139104664576181) (lf 126455514972206)) (node (lf 15906218155) (lf 47834326425623) (lf 1056863) (lf 131955757547606)) (node (lf 12685090997) (lf 1859683) (lf 3408215) (lf 12685090997)))) (node (node (node (lf 79187223900077411688054791) (lf 828762948696850582) (lf 13208364209366475784230) (lf 3211625)) (node (lf 118209782210711) (lf 12953551032) (lf 7449927759) (lf 1294403)) (node (lf 100617059360903) (lf 1712209) (lf 2039929) (lf 12482797626)) (node (lf 96768768688294) (lf 16711885013) (lf 3514795) (lf 138553901154406))) (node (node (lf 9597722763) (lf 1531963) (lf 1117024664621465768) (lf 3506547)) (node (lf 102815008776339) (lf 47834057990151) (lf 132506722107568) (lf 12483584058)) (node (lf 8560118009301034123400) (lf 63228026183699) (lf 8389615707) (lf 15436611686)) (node (lf 132504104607913) (lf 120960977551514) (lf 3522863) (lf 132504104607913))) (node (node (lf 43433863536647) (lf 103366643826842) (lf 129758144512202) (lf 3506557)) (node (lf 990895282651824268) (lf 14564335817) (lf 133605898215603) (lf 16241680498)) (node (lf 129205167055019) (lf 14832804051) (lf 114852675792889672121417788) (lf 14630469710)) (node (lf 133603213598867) (lf 16980353229) (lf 3227973) (lf 133603213598867))) (node (node (lf 14161240211) (lf 106115557138589) (lf 139104127639757) (lf 1278030)) (node (lf 10773348927599370633250) (lf 6241787981) (lf 1135043461982863572) (lf 136351119769646)) (node (lf 12684992653) (lf 12617996332616565440534) (lf 1007679) (lf 14630559834)) (node (lf 16443220149) (lf 106994141370980030466244642) (lf 3539287) (lf 16443220149))))) (node (node (node (node (lf 1204359) (lf 11437260579666835947558) (lf 827491) (lf 3244381)) (node (lf 116560313360530) (lf 139100905971869) (lf 139104127393965) (lf 15704752234)) (node (lf 1482921) (lf 15906480331) (lf 2040051) (lf 12214452278)) (node (lf 25841409253391) (lf 972895731106496662) (lf 8658067577) (lf 136354072559706))) (node (node (lf 13355901063) (lf 66524279136297) (lf 66528037642343) (lf 3457387)) (node (lf 1269787) (lf 680003) (lf 111225898279995991999184976) (lf 15436333158)) (node (lf 1384489) (lf 7583965257) (lf 13872528070709319761976) (lf 126456320278586)) (node (lf 3288719405) (lf 52232909905947) (lf 3195173) (lf 133057014022256))) (node (node (lf 13624270987) (lf 67623924949035) (lf 59930565173291) (lf 3424633)) (node (lf 120409073868947) (lf 126457260597382) (lf 13651140117479000129618) (lf 1335374)) (node (lf 32438747488267) (lf 133605361377491) (lf 8255266907) (lf 16913006716)) (node (lf 63225878454323) (lf 1567303803656110156) (lf 3506487) (lf 63225878454323))) (node (node (lf 401423) (lf 68723570860077) (lf 129207784521898) (lf 3473791)) (node (lf 10671571086) (lf 1663051) (lf 66528306159669) (lf 102266258800686)) (node (lf 8633913990596238000266) (lf 16443482325) (lf 139104597410012) (lf 16241279054)) (node (lf 1482805) (lf 6376087631) (lf 3408207) (lf 1482805)))) (node (node (node (lf 1335443) (lf 101717107957911) (lf 1892455) (lf 3309923)) (node (lf 5838921751) (lf 9298023808193998979228) (lf 7584211051) (lf 16912711804)) (node (lf 30239724216359) (lf 15906611405) (lf 1990887) (lf 126456051843126)) (node (lf 91277957943850287122169870) (lf 66526426882121) (lf 3187075) (lf 16241279077))) (node (node (lf 598025) (lf 136902151184567) (lf 66528037642281) (lf 3441009)) (node (lf 102815008792731) (lf 1745097) (lf 132507057856721) (lf 16644292728)) (node (lf 11879653543) (lf 1728595) (lf 16712016057) (lf 136351925076026)) (node (lf 7583703081) (lf 104576584825607806998102042) (lf 3244331) (lf 138554706460786))) (node (node (lf 112161729912970) (lf 94905178124557991190806554) (lf 109412288176133265261609002) (lf 3187075)) (node (lf 8043618171440365453450) (lf 7047028807) (lf 16443662563) (lf 14631067738)) (node (lf 90068884478223274941366282) (lf 1089988771796639890) (lf 70926889558125) (lf 15435874371)) (node (lf 63225878437907) (lf 14832853149) (lf 3440955) (lf 63225878437907))) (node (node (lf 10134659219) (lf 106115557187741) (lf 62129722712109) (lf 1277987)) (node (lf 352291) (lf 58829174300683) (lf 112434676543674628493180980) (lf 117659421818926)) (node (lf 4094042157) (lf 52232775721043) (lf 1139544861982818492) (lf 14362124374)) (node (lf 12416622771) (lf 1802456) (lf 3539279) (lf 12416622771)))) (node (node (node (lf 4764852231) (lf 12282388647) (lf 13208364209916567371846) (lf 3457383)) (node (lf 118208171532435) (lf 106115557171377) (lf 7449960551) (lf 12215107638)) (node (lf 56628540137479) (lf 100949364644900102929465358) (lf 1892535) (lf 136351656640566)) (node (lf 97318524510351) (lf 14564384981) (lf 3416479) (lf 131956831289446))) (node (node (lf 2885804043) (lf 1116994424628740264) (lf 132506789404841) (lf 3359091)) (node (lf 102814874558603) (lf 47834058006599) (lf 132506990739664) (lf 12214255651)) (node (lf 11879653513) (lf 63228026216531) (lf 1121530463204868280) (lf 14362869846)) (node (lf 132503030849705) (lf 120960977617098) (lf 3440943) (lf 132503030849705))) (node (node (lf 5301723143) (lf 102816351084699) (lf 130307900334251) (lf 3416479)) (node (lf 990895282651873428) (lf 14027399367) (lf 16309313747) (lf 16107044899)) (node (lf 129204361732267) (lf 6241820755) (lf 114852675792889672658419804) (lf 16643981379)) (node (lf 133603213615283) (lf 139103053766813) (lf 3350935) (lf 133603213615283))) (node (node (lf 12013723795) (lf 103916399599773) (lf 139104396091627) (lf 12483526714)) (node (lf 1400995) (lf 128656552321162) (lf 139104933028053) (lf 128654538260526)) (node (lf 12685025453) (lf 12617996333166656897094) (lf 1056831) (lf 133055269191766)) (node (lf 12416622741) (lf 63229100089443) (lf 3424599) (lf 12416622741)))) (node (node (node (lf 10134610055) (lf 1515577) (lf 15638257831) (lf 3342697)) (node (lf 963870385950048390) (lf 12953551024) (lf 7449927727) (lf 1294414)) (node (lf 127005875364007) (lf 5436465229) (lf 66528306077753) (lf 12482887738)) (node (lf 96768768688270) (lf 16711885001) (lf 3547567) (lf 131957099724906))) (node (node (lf 10403029131) (lf 33539064487979) (lf 1080992019110232232) (lf 3342709)) (node (lf 120407194820755) (lf 56630151012359) (lf 1085497268139327664) (lf 1572899)) (node (lf 1400875) (lf 102157552558725185994768402) (lf 8389615675) (lf 15705047146)) (node (lf 1080961229026328744) (lf 120410617757850) (lf 3359031) (lf 1080961229026328744))) (node (node (lf 96217938911371) (lf 103366643761306) (lf 129758144512170) (lf 3359103)) (node (lf 87421577519247) (lf 15638077641) (lf 1099011914909499570) (lf 16643981347)) (node (lf 129204361715851) (lf 16443416787) (lf 139104664527069) (lf 827470)) (node (lf 6863008549520194945170) (lf 14832738461) (lf 3293509) (lf 6863008549520194945170))) (node (node (lf 14161436819) (lf 139101174472885) (lf 139104127639725) (lf 14362574934)) (node (lf 1384611) (lf 7315529805) (lf 1135043461982863540) (lf 138550143057966)) (node (lf 15906349229) (lf 14564384979) (lf 909407) (lf 126458467762266)) (node (lf 1499191) (lf 133606435250403) (lf 3359067) (lf 1499191))))) (node (node (node (node (lf 1335431) (lf 11437260579666835947542) (lf 860261) (lf 3318163)) (node (lf 1237015) (lf 139100905906333) (lf 1080994218401956012) (lf 16107405424)) (node (lf 1482925) (lf 14832771277) (lf 2040039) (lf 117659958689846)) (node (lf 34637770711055) (lf 1777753) (lf 8658067569) (lf 138553095848026))) (node (node (lf 13356032135) (lf 8120639543) (lf 66527500755017) (lf 3506539)) (node (lf 50031738707987) (lf 811075) (lf 111225898279995991999184944) (lf 15704768618)) (node (lf 3288670247) (lf 16174948557) (lf 16712114393) (lf 128655343566906)) (node (lf 3288719401) (lf 104576584825608357357961290) (lf 3227941) (lf 136355548954736))) (node (node (lf 11476885643) (lf 94905178124558541550665770) (lf 67627146567723) (lf 3449251)) (node (lf 120409073868939) (lf 1646665) (lf 13651140117479000129586) (lf 14362001443)) (node (lf 58827831894059) (lf 120410953375891) (lf 8255266875) (lf 639043)) (node (lf 32439284424723) (lf 14832853205) (lf 3522871) (lf 32439284424723))) (node (node (lf 1204243) (lf 1423171021246464044) (lf 1941613) (lf 3506559)) (node (lf 10671538318) (lf 50033081294923) (lf 68727329415221) (lf 12886327342)) (node (lf 1417261) (lf 14832803989) (lf 139104597409980) (lf 16643981390)) (node (lf 4094074931) (lf 6376054863) (lf 3440975) (lf 4094074931)))) (node (node (node (lf 89070240874630) (lf 12416639155) (lf 57731273482311) (lf 3342691)) (node (lf 47832446984211) (lf 4228341815) (lf 7584211047) (lf 1294371)) (node (lf 56628540153895) (lf 14832738445) (lf 1990871) (lf 128655075131446)) (node (lf 91277957943850287122137102) (lf 8120901719) (lf 3293443) (lf 16643981413))) (node (node (lf 13423149193) (lf 136902151184565) (lf 108807456308923179341512744) (lf 3457393)) (node (lf 120407194837147) (lf 1745101) (lf 132507057856689) (lf 16912728188)) (node (lf 12416524455) (lf 50033618231379) (lf 16711884985) (lf 138550948364346)) (node (lf 106114751783085) (lf 121510733439179) (lf 3309867) (lf 138555109113976))) (node (node (lf 1171471) (lf 103916399648939) (lf 109412288176133265261412394) (lf 3219847)) (node (lf 121508719730843) (lf 5973352521) (lf 16443662547) (lf 15435874339)) (node (lf 90068884532266470469812234) (lf 1089990970819895442) (lf 70926889558077) (lf 15704342595)) (node (lf 102816619602099) (lf 139103053766869) (lf 3473723) (lf 102816619602099))) (node (node (lf 10403094675) (lf 139101174472891) (lf 68726792478765) (lf 1335452)) (node (lf 417827) (lf 129207314784459) (lf 139104933028083) (lf 119858445107246)) (node (lf 11879686315) (lf 52232775720983) (lf 1056891) (lf 126458199326806)) (node (lf 12685058227) (lf 1802448) (lf 3293523) (lf 12685058227)))) (node (node (node (lf 2617434119) (lf 12282388631) (lf 13208364209916567371814) (lf 3506535)) (node (lf 100615985488007) (lf 106115490054320) (lf 7449960527) (lf 12483543098)) (node (lf 100617059377319) (lf 100949364644900102929432590) (lf 1761463) (lf 138550679928886)) (node (lf 97318524477583) (lf 14564384969) (lf 3449251) (lf 133056342933606))) (node (node (lf 2885902347) (lf 1116998273120780456) (lf 136905372803241) (lf 3391859)) (node (lf 120407060603019) (lf 56630151028807) (lf 132506990739632) (lf 12215148598)) (node (lf 15637815465) (lf 50033618214931) (lf 8389615731) (lf 14631305306)) (node (lf 132504104607919) (lf 990912328639266970) (lf 3457327) (lf 132504104607919))) (node (node (lf 5301985295) (lf 846779546229620890) (lf 130307900137643) (lf 3441021)) (node (lf 990895282651873420) (lf 14564270279) (lf 16309313715) (lf 16107462768)) (node (lf 129205167038635) (lf 7852466261) (lf 114852675792889672658419772) (lf 16912449603)) (node (lf 102816619585683) (lf 16980353237) (lf 3547567) (lf 102816619585683))) (node (node (lf 14161207443) (lf 139100906021037) (lf 132507057873101) (lf 1573020)) (node (lf 1466531) (lf 1679437) (lf 139104933028021) (lf 131953073193006)) (node (lf 11879686285) (lf 12617996333166656897046) (lf 1007727) (lf 136353804124246)) (node (lf 16443187381) (lf 106993846205060452603936802) (lf 3473751) (lf 16443187381)))) (node (node (node (lf 11208351879) (lf 3825655861) (lf 15504007335) (lf 3359083)) (node (lf 466967) (lf 12953518256) (lf 7449731119) (lf 14362591318)) (node (lf 127005338427527) (lf 62127843434569) (lf 13872528070710125199448) (lf 117660227125306)) (node (lf 96768768655502) (lf 1117012018962530504) (lf 3383707) (lf 133056611369066))) (node (node (lf 13624254603) (lf 33539064487963) (lf 1117020816129196200) (lf 3252619)) (node (lf 102815008776331) (lf 56630687883271) (lf 1990771) (lf 1573027)) (node (lf 32438747504683) (lf 120410953392339) (lf 8255332459) (lf 16107700336)) (node (lf 1080969475564863656) (lf 1810525) (lf 3408183) (lf 1080969475564863656))) (node (node (lf 96217938911367) (lf 102816283967642) (lf 1062978719843958954) (lf 3383707)) (node (lf 87421510402190) (lf 14027399305) (lf 2007157) (lf 16644333688)) (node (lf 129205167022219) (lf 14832836821) (lf 139104664527037) (lf 15435874382)) (node (lf 8929061901273753084066) (lf 16980353181) (lf 3342661) (lf 8929061901273753084066))) (node (node (lf 7748434236364146507923) (lf 106115557073053) (lf 139104396091597) (lf 14631010394)) (node (lf 1417379) (lf 7315628109) (lf 1117027414004367540) (lf 102266795671606)) (node (lf 1433647) (lf 14564384967) (lf 909375) (lf 128657491050586)) (node (lf 31339772796951) (lf 128658297348258) (lf 3391835) (lf 31339772796951))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ec624784910ebd 0x1bca3d9c2db0561 0x1bda3dac7950926 0x1ed63da848f093a) (w 0x16d23dbc65f0c21 0x1eee30987b98c8e 0x19123dec0a504b5 0x191c31647bf8c8e)) (q (w 0x1f0625586458c8a 0x1bca2d8c65f0b61 0x109428f47c3884a 0x167c32e85828f8b) (w 0x1f2632f86408f8f 0x19023e5c65f0cb9 0x197c2e447cd8f6e 0x1f3e2cc86148b93))) (q (q (w 0x1f2c32047d18836 0x16f23e9c5830f97 0xc043d947c98f92 0x1f5e32f86288fab) (w 0x56c0d0465d8cba 0x1f6e089818a8fb3 0x18a23eec4d308b5 0x199c2c147df8b62)) (q (w 0x1a4c0ad86968fc3 0x1f9614886e68fc7 0x1f9e2a285470e41 0x1fa624684950f29) (w 0x3a3f5c1470319 0x155a3f6c0f703b6 0x1fbe2c284eb04c6 0x129a3f8c7d70c21)))) (q (q (q (w 0x11a421285250c8a 0x1ef23f9c4950b0a 0x7b40ee47bd84c2 0x1cdc1e587448feb) (w 0x1fe623a84b48fef 0xfb41f783590fa9 0x176a3fdc3bb0772 0xf1415486050c7e)) (q (w 0x1d14136872e878b 0x18160db829e8bb7 0x176c14182790e31 0x1ff6364800e8bb7) (w 0x1b8c35b805d001d 0x1a6414186ae8fff 0x200e31885e89003 0x17aa402c32907e1))) (q (q (w 0x20262dc88078c12 0x1a5a405c5970b81 0x2dc007480d851e 0x197c2fe40b78166) (w 0xf7c14180da8bfb 0x1c8429d872e901f 0x204e32a85ca9023 0x205635d80b70e41)) (q (w 0x2d4366c6cd001d 0x205640a80b90162 0x3a40bc6e1001d 0x1aec00748198d7e) (w 0xaa42c985de8d77 0x198c2c1481b8b56 0xf6c1eb82b0903b 0x20860bc829c903f))))) (q (q (q (q (w 0x208e1f283e70ed5 0x16da412c3cb0ff5 0x87410448278b32 0x1a741f3869e9053) (w 0x2f4060800e9057 0xf9c364876b105b 0x197c2de482f87ca 0x166e2cd85c49063)) (q (w 0x17c2419c6470be9 0x20d632085f18cbe 0x159241bc52306f2 0x20e615884ff0612) (w 0x20ee255859d0c65 0x199235bc6b7001d 0x160c2db883d8c62 0x16ea41fc18f0b6f))) (q (q (w 0x17ec0c788418b3a 0x211641985e69087 0x6bc14e484786f2 0xac2425c2811093) (w 0x195432943d387a6 0x1bf40d78108909b 0x14dc2ac484f8dc2 0x213c0d986fc90a3)) (q (w 0x1b263648108909f 0x422429c5d90551 0x124434e46e18dc2 0x127421748558d52) (w 0x164c2d548578926 0x174072459381f6 0x2166137825a8b57 0x1b3242dc0c301d1)))) (q (q (q (w 0x217606180bf0176 0x2fc42fc05d01d1 0x218e14986e690c3 0x219605f80bb1031) (w 0x219e05f80bb001d 0xa62434c15b08c1 0x204c2df486b836e 0x21be105824910db)) (q (w 0x3a438c0bd01c5 0x197c2f14873817a 0x21de194881e90eb 0x17cc2ffc6550bfd) (w 0x1aba43dc3a910f3 0x21dc354487d8b0a 0x16143a1487f8d5e 0x220e2c487429103))) (q (q (w 0x207c442c32707dd 0x1d14443c73f0562 0x1dcc218876e9113 0x22363e785f69117) (w 0x22461bc888f8832 0x63c3dcc7b90b81 0x22560dc829c9127 0x1f9c39385490efd)) (q (w 0x1a4c14886968fcf 0x1aa424686a6912f 0x1a9424d869c9133 0x227619a877c9137) (w 0x125c353489f8f2e 0xcd43a048a18d3a 0x127c39948a38e6e 0x109420c48a58dce)))))) (q (q (q (q (q (w 0x1fc63f884aa914f 0x1dba454c6b3001d 0x3a455c7590936 0xfd435346c58d8a) (w 0x672457c6ab115b 0x3cc09048b182b2 0x12dc16e843e8243 0x123c3ce48b38972)) (q (w 0x182433348b5892a 0x9a40e78258916f 0xb6c17084ba9173 0x18be2cc862e9177) (w 0x22f63ce84990ded 0x22f4249848d0de9 0x22fe184848a917b 0x1904460c65f0c3d))) (q (q (w 0x231632285249187 0x41411948c7894a 0x41c11a4233846e 0x191c31c42378206) (w 0x187e3eb861e8c73 0x1222464c65f0c69 0x232e25d84b70612 0xc0c17a48cd8272)) (q (w 0x1df2467c3b9077a 0x16fa468c7090226 0xa2a469c6370caa 0x190429248d583e6) (w 0x12a430f844e91af 0x144c28787968c3f 0x1dbc286877491b3 0x109446348db91b2)))) (q (q (q (w 0x231e2be857308d2 0x23760f681f304b5 0x14842aa884d0c85 0x39404c885c91bf) (w 0x1ee410248e181ce 0x642472c19111c7 0x19342c548e78f72 0x3ec00085a311d3)) (q (w 0x5060a0814911d7 0x18da0a4c4e10d59 0x234c10348ed8caa 0x23be2c08579098e) (w 0x16fc291836f040d 0x18dc2cf85950c82 0xdbe2c085730c6a 0xdb410387c90a45))) (q (q (w 0x15cc1b784c906e2 0x6421b6c5810af2 0x24c071436f828e 0x82a2cac0bd06e3) (w 0x16042bc84c711a6 0x234e05e87fc8c6b 0x23c63cc85130eed 0x23c428385090edd)) (q (w 0x5260a486ae91e3 0x23ce28285090ee9 0x23cc3d5850f0eed 0x1c1c288877491e7) (w 0x145c287871291eb 0x162c00048f591ea 0x2bc072458b8b1a 0x89c0e488f28b1b))))) (q (q (q (q (w 0x18aa47bc2090416 0x1384264462b909a 0x23ee0b7816491f3 0x172c47ec6550b65) (w 0x68447d819e8b97 0x3cc07a81a091ff 0xa6247fc8ff1203 0x40c08281bb0516)) (q (w 0x1cb40a386fa9207 0x15e40e4824c920b 0x44c0c849078b02 0x16762ce85d09213) (w 0x10022e8c1130835 0x16642e1490b81f2 0x11c0248464921b 0x10c0228464921f))) (q (q (w 0xdb6270836c9223 0x1492489c07701c5 0x11d422e4915884a 0x246626f84c6922f) (w 0x15922f1c7d70bc5 0x4d401747d789be 0xa61bf802905c6 0x812017c8c50955)) (q (w 0x11d42b2413590da 0x142c284870686ff 0x246e0e484ca918b 0x2476023804301c9) (w 0x247e28385050801 0x248628885150801 0x24221e7c3cf07a5 0x13fa1e9c5810afa)))) (q (q (q (w 0x6dc354492386c2 0x18de47e8636924b 0x91a493c0c50771 0x18c4312492990da) (w 0x15ac0fd85648c4b 0x5c40ba819c9257 0x24be096819c925b 0x68409680230245)) (q (w 0x11c0d04931833a 0x185249ac8ff1267 0x724124490d921a 0x24e60a3844e926f) (w 0x16fc49dc6550c41 0x13740f781dc927b 0xa6249fc5110ad2 0x12c424349418456))) (q (q (w 0x25162ce82469287 0x6324a3c4330969 0x23f431047df8fbe 0x23f604a80e28c43) (w 0x15aa4a4c4670969 0x1d4071494b86ca 0x253e2708768929b 0x18a439c8730f09)) (q (w 0x9bc2b4495182b6 0x25560d184a892a7 0x24524abc4bb0e7d 0x11a42ad49598ae6) (w 0x2576072869892b7 0x1a624afc2270e85 0x6ac39f496181ce 0x259641680e292c7))))))) (q (q (q (q (q (q (w 0x12a24b3c3450779 0x191c309496988d2 0x25b61e482b092d7 0xfb24b7c04701c9) (w 0x1114253497186b6 0x10fa222c18b082e 0x25ce25a84b9026e 0x25d639983e50e6d)) (q (w 0x25de1ca83970561 0x62a4bcc0c30d31 0xe74158497b8f72 0x25fe4bb83f092fb) (w 0x19da4c0c9770709 0xc041f74983879a 0x25924c3c303130b 0x1a644b086bf0042))) (q (q (w 0x258639983e50e6e 0x259618183af1301 0x26164b289851301 0x26144c4c37d07d9) (w 0x1cdc39a896112ca 0x259639983e507ce 0xed24c2c4650e79 0x1cca4b2c9651312)) (q (w 0x25944c4c73507ce 0xec4071496592ea 0x1a6439b83c91302 0x26244b2873307ca) (w 0x25d61e3896c92cb 0x148a4c5c07901c5 0x25844b2498d871e 0x25960e0825e92c3)))) (q (q (q (w 0x263e39d83f50e79 0x8224c8c86d040d 0x1854222490d921a 0x165c2cc86290b6a) (w 0x16f42e085c30b3e 0x15cc11384250412 0x6ac08985810afa 0x165e0ae81a0888b)) (q (w 0x1cda2ccc36507d9 0x26441683b91306 0x1ccc1f286990e6e 0x26244b083830d7e) (w 0x16f6312844e8b3f 0x170645f817d1041 0xa7a2ddc83b0b75 0xf9433f46bf8346))) (q (q (w 0x241c0e489909043 0x7cc14e482d8b02 0x19ea45fc29f1077 0x19442ad48219042) (w 0x447485d892c3 0xf7441048e98552 0x70c0e388ea9313 0x44c3f884169323)) (q (w 0x7ec28147f1884a 0xf943c245038ac2 0x15cc3f849938ece 0x3f400747f18afa) (w 0x1b341f286c481fb 0x19be337800e932b 0xa7414d81330469 0x266619482b0932f))))) (q (q (q (q (w 0x266e38483e50e09 0x26761f8830707d9 0x267e15582af073e 0x208c3ad83e30eb1) (w 0x26862e589069047 0x268e072807301cd 0x269636283e70ff9 0x3ea4d3c26b04b9)) (q (w 0x5d414d481b9036 0xb6c1f649a9853e 0xd842b249ab87de 0x26a409b81bc935b) (w 0x1bac1f386ec935f 0x1dcc1f387629363 0x26d61f3867c9367 0x19ea4dbc2dd07e1))) (q (q (w 0xf8c37749b5936a 0xb5c16149b98dda 0x26f623a832a9377 0x15a24dfc26f0dcd) (w 0x94406449c18796 0x1f2c29140c980f2 0x270e27087cb8b06 0xe9c4e2c5ff0cc1)) (q (w 0x144c20049c78b06 0xbac47444018a1e 0x12417a49c985ce 0x12224e5c3b9076a) (w 0x30c12d49cd861a 0xef422c825e939f 0x6ec25b49d18186 0x1234234844a93a7)))) (q (q (q (w 0xcbc47449d58a72 0xe6c4be49d7866e 0x2666193899892fb 0x1f54158830908bd) (w 0x24bc0d049d985b6 0x276e23d845a925f 0x81c2cdc59b0bf1 0x1bdc23a86fc93bb)) (q (w 0x27862c4858513bf 0x105429d842513bd 0x199e33386170b06 0xa7a4efc2830535) (w 0x27960dd89e38456 0x19c24f3c20106f1 0x3662ab826101b2 0x22de2c188b70bf1))) (q (q (w 0x5824f4c6610b05 0x19824f5c7ed02e6 0x160c329c6530caa 0xaa2330c5550cab) (w 0x19442ab45df8bbe 0x160c41e861493db 0x1bdc3da8425082a 0x27be18d83ea907b)) (q (w 0x109420a87cd0a49 0x1f3637986f70f6a 0x27aa32dc6090cb5 0x27ae26b84650086) (w 0x27c6245817308c9 0x156a4f9c6090bf1 0x1fb2329c5830ca6 0x219c12f49f582be)))))) (q (q (q (q (q (w 0x16624fbc28f0dca 0x240b0459986c2 0x15a40f7824f03ba 0x11940b9848b103e) (w 0x89c3e649f989ba 0xabc35989f907e6 0x243c07249f98dc6 0x11944f589f502c2)) (q (w 0x2341bc49eb89ba 0xae433386090bf2 0x27dc2fcc49b07ca 0x27ac1f984d708aa) (w 0x16644fc84790d26 0x1bb428286fb0572 0x1bcc37786eb0a1e 0x199e35985110dc6))) (q (q (w 0x9344f5c59d0cd1 0xe3c33349f58b06 0x143c37685050df6 0x2de05b86708ccf) (w 0x2dc1de49f78d66 0x36205bc6b30cce 0x191425240d98a76 0x1bdc3da84250f8a)) (q (w 0x196c06c46458de6 0xc4c487803f0bd6 0x1bac179849b0572 0xabc23383eb0636) (w 0x1bb422982e50de6 0x137c28789b90dde 0x1bf41b2836906c2 0x175c2e3403f89e2)))) (q (q (q (w 0x160c103866901b3 0x171e02280e486d3 0x1a4c37288670fda 0x17ae37186b3051e) (w 0x196e046822706d1 0x143c37686678dc6 0x17ac0e085050df6 0xfba433c51109ba)) (q (w 0xf6433849fb86be 0x219c24d86ea93fb 0x1b92433c6f30a76 0x1ed43338549137e) (w 0x1bf440f84750ad2 0x1bb428885eb10ce 0x26e437785050df6 0xfc26e81c10a1e))) (q (q (w 0x19c201fc0b708a6 0x27dc1dc40b787a2 0xed201fc03f016e 0x89c41b40b7816e) (w 0x1bac15c838f011a 0x144437186f31372 0x141437d850f0dda 0x18c42fb43d189be)) (q (w 0x23442345eb86f2 0xfac18d8313071e 0x1bac4d8849b0572 0xd941e883b505ca) (w 0x144437186f306c2 0x141437d850f0dda 0x199e10e829e87a3 0x1baa41bc139053d))))) (q (q (q (q (w 0x144437989f90572 0xf4428286fb0dda 0x6ec14e48478a1e 0x93c08486e710cf) (w 0x1acc26e846503aa 0x27de0568670937f 0x26fc26b845504be 0x17e24dfc69308f2)) (q (w 0x584147846507e6 0x11e437589bf0dca 0xc37986b3108e 0x1bec37685110dc6) (w 0x1bbc01f83d10a0a 0x1bec376838f0a1e 0x15a22fcc50f0a0a 0xbcc2fc4847903e))) (q (q (w 0x17e601f8003055e 0x41c24540b7816e 0x1a4c06181dd127e 0xabc35983c70772) (w 0x1a4a49fc4dd0a22 0x14f432d49bf8186 0xee44df86e5051e 0x24fc23a86fd078e)) (q (w 0x1bac4d881c10936 0x17e405b845309ba 0x1b8c37686fb07a2 0x14288850f0a0a) (w 0xfe28686f3007e 0x1bea05bc0d90415 0xfe01f89e10a0a 0xfba1e8c39907d5)))) (q (q (q (w 0x24fe18685f98612 0x1f1201fc03f0562 0xc241f549e18fa6 0x26fc37249f9861a) (w 0x197632e858293ff 0xaa4305864d0bb1 0xac41ac89708bb3 0xfe01f893f12e3)) (q (w 0xa7a49fc4250829 0xb942324a018962 0x129431585549407 0x281e2778564940b) (w 0xdea504c28f13fd 0x282e4eb89c9011e 0xed2506c3bf07d9 0x39a507c2ef0792))) (q (q (w 0x191c2fa8379010e 0x17a418b804f0cc6 0x284615c86650c62 0xaa2509c38707d9) (w 0x9b433842a98bba 0x28564cc89728bbb 0xef2301c6090c05 0x27ac2c14609818e)) (q (w 0x1bdc3da89e093d7 0x20f641e86f293c3 0x1b924f0c9e10de5 0x12c1794a17851e) (w 0x92250cc45d08b6 0x1ed449f49eb93d6 0x159250dc6f30dee 0x287e2788a1d87ae)))))))) (q (q (q (q (q (q (q (w 0x1492510c5850dfa 0x17dc1c789e793ce 0x185432f86310c82 0xfcc50d883d0c22) (w 0x1b8c1d0853b1432 0x109437582b9055e 0x19c2511c6f30dee 0xee43498a25815e)) (q (w 0x288c37783c7144f 0x1bf428286fb0a22 0x143c376803f143a 0x19042fb89e69447) (w 0x184430a865f0c62 0x184615c849b082a 0x42413489f704b5 0x108c25b89d30372))) (q (q (w 0x1b9c372838f0c22 0x1bac34986b3051e 0xb9c50546118dc6 0xc4c213811505d6) (w 0x184c2f484150836 0x199432386310bea 0x135c30885830cc6 0xe8429d8a1907e6)) (q (w 0x1b8c37886b10dd2 0xabc28286fb0a22 0x126c50e86fd06a2 0x143c37686eb0572) (w 0x160c29e89fe89af 0xc4c2f486310cca 0xed41dc82e51412 0xc6c26b86ef078e)))) (q (q (q (w 0x126c15c8a2312e6 0x144437186f30dd6 0x1bf4282850f0dda 0x1bb226bc03f143a) (w 0x17aa2f4c6fb071e 0x286c3e686150402 0x160c4e283a88403 0xfbc1af83f08bd7)) (q (w 0x1846136825a8beb 0x116a309c423096d 0x1b8c10083f3130e 0x193418f88528403) (w 0xfec349860b1422 0x160c4f0883d09d2 0x1bc435886e90a76 0x1bdc37982b90936))) (q (q (w 0x182e40f8564863f 0x8061c78201063d 0x1bac15c82f70886 0x283c3778a150de6) (w 0xfc25f860b0dfa 0x1bec28786ed0a22 0xc7e26b82b10a0a 0xac226bc2b90625)) (q (w 0x133422d8599130e 0xfc28789b1063e 0x288450a86f6863f 0x141437d831f0b12) (w 0x12d218fc50d007e 0xf7433844cd8862 0x18564b8831e8b33 0x78a1ffc0f907fd))))) (q (q (q (q (w 0x3e420141e381ee 0x78607b81e08807 0x5920b0c0f502c1 0x3d40b1416581ea) (w 0x48e079812282c7 0x7720efc0f703bd 0x3dc3fa41dd81ee 0x191e07c891e8c63)) (q (w 0x2482326c0f511f5 0xd94281465f81f2 0x100607c84008a07 0x1f120a6c0ed0299) (w 0x101c21746638b12 0x13b620584ec885f 0x53a359c53d0fdd 0xa9419e414f81da))) (q (q (w 0xfe607883f8867b 0xfea1fbc0f107ed 0x101c42b43fb81e2 0x165e02e85968f8b) (w 0x21ca3e6c9011261 0xa3c47b47ef8dbe 0x214e1ec83ec8feb 0x50242bc28f10dd)) (q (w 0xe04014414181da 0x21be15189c88053 0x2439c2a513ad 0x1644000458f8b1e) (w 0x6e2d0801a8003 0x3ea2c8c5a301f5 0x169c07d45a18b4a 0x3ee2d480fa8b47)))) (q (q (q (w 0x160a169c5e105a5 0x19942c145a58cd2 0x6e2eb801a8b07 0x168a2d0c64f0b41) (w 0x181c2f745a38c7e 0x163e303858e8b4f 0x174a154c6070551 0x175400045a98baa)) (q (w 0x3ce079800e8003 0x3a080c101001d 0x3d400740f981f2 0x3de07b800e81eb) (w 0x3a07fc0ff001d 0x1a4400745d38d82 0x175e368800e8bab 0x3a2f0c6db001d))) (q (q (w 0x1b7c00745ef8dae 0x3e369800e8c0f 0x422003c0070211 0x34084400b8016) (w 0x42615383f8801b 0xfea1fbc2a707ed 0x101408443f9854e 0xfde20283f68213)) (q (w 0x250a1fcc40507f1 0xe2415443fb8612 0x25cc1004389871a 0xbbc18082b90dde) (w 0x1bf44d886eb0b0a 0x182c37686fb08b6 0x133c287850509aa 0x1bcc30a82f70a22)))))) (q (q (q (q (q (w 0xc7c01f8443097e 0xba426b403f8a1a 0x17fc2f24201892a 0x135e18d83ee871b) (w 0x185618d82010dd5 0x5e4081843f0975 0x27f41f6463f8912 0x83610686308c9f)) (q (w 0x3da332c36107d9 0xfba334c00b000e 0x16641f74691877e 0xb3e167881a8d83) (w 0x1b4621384291035 0x394071801d0139 0x1b5e02381628da7 0x97c12d817102c5))) (q (q (w 0x1b7e004807b0db7 0x15643dec7bd0751 0x1f1c4f486510bfe 0x23ee32e84a891ef) (w 0xdda480c241089d 0x1bd248fc523106a 0x1bbc376803f0c2a 0xac2490c50f1372)) (q (w 0x2b406a493193fa 0xd8c338894384da 0x1b9c1f686930dca 0xac428886e3051e) (w 0x70432d49719262 0x24841f5835909ba 0x25c42c188030cca 0x1bcc24a83ff1262)))) (q (q (q (w 0x1bec37685110dc6 0x143c4dc82b10a0a 0xfc37a86ef0a8a 0x248614186708ccb) (w 0x207c27889718ad2 0x19942c286fd0dce 0x199615885050df6 0xf1c1a0803f1395)) (q (w 0xc6201fc6650562 0x14144cf4665908a 0x25ca01fc50f007e 0x21e41d6498788fe) (w 0x13c05280e49363 0x12ec0bc8488938b 0x5f424349c9896a 0x28744f3c56913af))) (q (q (w 0x39401d80d293fb 0xf0c43949ff8156 0x39405283ab075a 0xad402780510d26) (w 0xc6c18983150576 0x282635886f107de 0x212505c0770695 0x34c06b806d03f2)) (q (w 0x1c45441f981c6 0x281a508c00b001a 0x89c3e545f98bf2 0x286e00280cc942b) (w 0x194a50ec9210dcd 0x1bd437b88bd08d2 0xed41a2899e8ca7 0x288649d844a917b))))) (q (q (q (q (w 0x23ea511c26f0ad5 0xc041da48fb88d2 0xfe286803e9453 0xa7250eca1d0ad1) (w 0x28b60d18a2b84c2 0xe9a517c84d0ab1 0x119c50c4a31871a 0x13142aa83f31467)) (q (w 0x18042fe86390ca2 0x247a51ac5410752 0x87414d491f811a 0xba451085e4946f) (w 0x1bd41fa84690402 0x1bbc2a086eb1432 0x8bc1188a109443 0x28ee0d186669473))) (q (q (w 0x281251ec93107d9 0x242c2128a1908ce 0x13842a083a10de6 0x281637584910df2) (w 0x23dc47681c10991 0x122a47bc54113d2 0x119c2524a3f82e6 0x138423486449483)) (q (w 0x290e00f80f28c8b 0x1bca48fc227123d 0x1b8c28a865f1442 0x152c27085c1123e) (w 0x1bf2510c31b0dee 0xe84510897192e2 0x2886373857f066a 0x2784522c5150dc5)))) (q (q (q (w 0x248437e4a47923e 0x150419a8a4709c2 0x138437e85690dce 0x24c42fa8a21148e) (w 0xd841c385410df6 0x28f41ca86ed066a 0x288601f86f90562 0xaec523c2b510dd)) (q (w 0x8745008a189493 0x190430a85230dea 0xdd42fb85f11006 0x145432f86f30572) (w 0x1bac1d0891f0dc6 0x185427089708c2b 0xd841c389310bea 0xac41ca86ed066a))) (q (q (w 0x28f4373803f0df2 0xdd230aca210df6 0x186c2174971908a 0x18942fb442f8b42) (w 0xae41fa83750896 0x168619a854105d2 0x275230dc6450ded 0x13841fa86631186)) (q (w 0x230e4df83b88c8b 0xee44618a25112d 0x24c415883ed06b2 0x1bd2461c6150dde) (w 0x285452249bf88b6 0x278629b84e113c2 0x5a401a801511d5 0xc4c21681cd038a))))))) (q (q (q (q (q (q (w 0x12a4124824b062a 0x18a42ce8807094a 0x150c3e385a50fc2 0x98413784670dca) (w 0x278437e89c10aca 0x124435886e90de2 0x1bac37384d70dee 0xee405283b505ca)) (q (w 0x1b8c0e4865a806b 0x7361c38034838b 0xae437985150389 0x201c06183130dca) (w 0x71618d87e10d26 0x1a4c0e480c30dc9 0x148c32580d9040e 0x14543718227011a))) (q (q (w 0xfbc0e2849b0de6 0xdfc37e853709c2 0xb941dc86eb1396 0x1bb40e681c5876a) (w 0xe1c1ca835906c2 0x185437788c3147a 0x1be437d89310562 0x25c07341cd807e)) (q (w 0xd6451389b88c2b 0xac40e683ed072a 0x11c440d41cd9262 0x68c255481b88e6) (w 0x230e10e851d053e 0xa7c14d81750379 0x190446185249373 0x230e320851f0c52)))) (q (q (q (w 0x2944f0c08701c5 0x2856130829a9403 0x28860dc826b0539 0x28f2512c65d0949) (w 0x289e15881cd0736 0x159251ec49b0de5 0xb941da49e793ce 0x292e4ce8a26948b)) (q (w 0x20e2526c1fb0ad5 0x7ec27f492b9256 0x35c0378084949f 0x1664513406f81b6) (w 0x100430d89be8b33 0xc24193899f0a26 0x16641f7831b0602 0x1bec513803f0df2))) (q (q (w 0xc244954599870e 0x166437e83db07de 0x292c51382af007e 0x147c21184b48b33) (w 0xaa230dc6010f7e 0xfdc1d3860d0782 0xdd42628311056a 0x19042f888c90f8e)) (q (w 0x25cc211840d0a3e 0x110c23b861b096a 0xcd4270854105ee 0x1594527856a85ef) (w 0xf0615d88e88623 0x186e24b82e9138d 0xcb422d82e5074d 0x1f8218fc31f07fa))))) (q (q (q (q (w 0xd7c4d6492b8a82 0x15524dfc311135b 0xa0c14e49c788d2 0x29462898972949f) (w 0x28624a4c4231291 0xb5425a4a538556 0xb7425b4a5585b2 0x294c18f4a578972)) (q (w 0xc6218fc3a107fa 0x294e15d83790026 0x116a52cc3fd08b5 0x271a52dc47705de) (w 0x21c1bb49c789c2 0x297e137825c94bb 0x1f7623a87dd06fd 0x974530c1ef03c1))) (q (q (w 0x1fe2532c25f14c7 0x81a533c2db05c2 0xd32534c0d90382 0x283c535c3bb00f6) (w 0x29b615783c905de 0x26641f583870389 0x73401a81c5855a 0x1bb41c786fb0dda)) (q (w 0xf3433840358df6 0xd3403d87fa94df 0x13ec537803514e3 0x1be453681cd055a) (w 0x292c1c382f6806b 0x1bec37486f1064e 0xfba0e6ca270dde 0x26ac2cc42f79332)))) (q (q (q (w 0x38c2f88a5c9497 0x1a4c23385550ca2 0xe1c17080a5096a 0x13844cc83f1146a) (w 0x156251ac6ef066a 0x213426483a9047e 0x20744f486390bfe 0x124451a86f694bb)) (q (w 0xf7449883d914ba 0xcd43388a4b077e 0x138437680350dde 0xd637d86fd0df2) (w 0x2cc157834d0769 0xfbc3fd8a270602 0x2ce53786711356 0xba430d83bf1411))) (q (q (w 0x201c05986ef066a 0x125c4f487e10bfe 0x1be437680350dea 0x255414e40358dfa) (w 0xd601a86e48167 0xbda498c9ab007d 0xae441e4955855a 0x29bc498483d8de6)) (q (w 0x14443714a09806a 0xfc41c38379011a 0x126c15c881d1066 0x2664376850d0de6) (w 0xd451ac03f055a 0x59c093859294bb 0x119c24586b3094e 0xfe420c860f1432)))))) (q (q (q (q (q (w 0x20f415c842507e6 0x1bc4221850d0de6 0x1bb437e86fb0d62 0xfc15584bf0dca) (w 0x20744b58a09006a 0x160c31789e9109a 0x49e52e86f70922 0xba423489010755)) (q (w 0x1bf409386f50ca6 0x17fc50486ef0dca 0x1bdc24889e91276 0xefc4d5412794ba) (w 0xd601a803f024e 0x1be43768a6d0399 0x22145134127944e 0x1bbc19a861a82cf))) (q (q (w 0x1bd40b383bf0792 0x1be43768a27024e 0x1bec53881c4824f 0xab415586f90dda) (w 0x49c15684fb14de 0x145451e41678dfa 0xe1c48f86e311ee 0xcd44aa83bf07e2)) (q (w 0x138437681670dde 0x49c19486fb0df2 0xdd2093c6fd006a 0x28d409341678572) (w 0x71603e86de824f 0x21420e6ca6f1355 0x7044d583bf0f7a 0x73437783350992)))) (q (q (q (w 0x18e401a86ed0b32 0x27a442685ff103a 0x138409386f70922 0x13ee37d86fd0df2) (w 0x98405946b19262 0x1bdc37a865308d2 0x1ac2059c5830c5e 0x1434379465394de)) (q (w 0x1bdc1c38525084a 0x1f0a359c81d0f7e 0x170405984ab063e 0x87435983f10636) (w 0x9b414e829b0346 0xd437e86fb0dce 0x160c31789e90bfe 0xefc09386f70922))) (q (q (w 0xaac15686b107c2 0x194c37784fb007e 0x14ec0e686ee806b 0xd429b86f9007e) (w 0xe541f640358dfa 0xe5c40240b385ee 0x10cc4e441278b32 0x49c01a431f8556)) (q (w 0x13ee5378a4a824f 0x144c1f8831b1409 0x271c37a84fb0dde 0xaac1cb8a4b077e) (w 0x12444f4884d0b32 0x1be429b81270dee 0x143c01a86fd0df6 0x299c4024035806a))))) (q (q (q (q (w 0x13ee1ef8670824f 0xeea01ac0351496 0x2403d82f585ea 0x1f1a2ccc9cb069a) (w 0xc3451f46538a86 0x532358c45b08ca 0xed20a6c5a30b5a 0xc1c3d945a3865a)) (q (w 0x11dc25a45ad86be 0x1b7e53583b48d67 0x782378c2ef13b5 0x1bd612c825d00f2) (w 0x1ece3778a6f07d9 0x1ef640e86390989 0x1f0e36f87d507dd 0x1bbc4be83c90736))) (q (q (w 0x1ece01a87b30732 0x289a41ec1fb0a01 0xdea442c2ad055e 0xae43f089f3011a) (w 0x142c37986e30936 0x1ecc2a083350a0e 0x1bb23d9c0350df2 0x1ece01a87b30a12)) (q (w 0x1fe247bc2e508c5 0x207c1f649019332 0x59e19a81669263 0x59a359c9990d65) (w 0x25562a0849b116e 0x159a4e4c17d0ad1 0xc141da49db88ce 0xefc2ad4a05861a)))) (q (q (q (w 0x17662ec83f89413 0x290251ac4810acd 0xb541f84a3d8c5e 0xd428287b2947f) (w 0x1ece0b98160806b 0xc42520c47d0acd 0x2142525c2b108f6 0x43c20b485189c2)) (q (w 0x26b415844298852 0x18fa52ec47514ce 0x7bc0ee463f860a 0x29be0be829c94d7) (w 0x274a31fc63f12e5 0x76c12f4a71886a 0x29d60a5845094e7 0x18ea03fc0a900fd))) (q (q (w 0x11fc1884a7793e6 0xc241584a79855e 0x159418489d694f7 0xabc24349d78ad2) (w 0x29fe19a837694fb 0x247a540c33506e9 0xdea541c4e1066a 0x1b7a542c3a710f2)) (q (w 0x2a1e4be83990792 0x2a261ce881f07dd 0xfba525c81f1495 0xd43754a8b8796) (w 0x2a3627b8566806b 0x161437d86c112f9 0x1b0637e83f1006a 0x1bec4cc839b0c9d))))))))) (q (q (q (q (q (q (q (q (w 0x161c37b86c10b0a 0xfc2327c0350dfa 0x1bec32786c19512 0x15aa544c0350b12) (w 0x25f42d683091242 0xba451882009243 0x248427d83ec9463 0x162437d86e71512)) (q (w 0xd632780350dee 0xfba490c4f30ad1 0x13cc2b344fb89f6 0x13ee27d864e9513) (w 0x26641eb83611439 0x2a3e4038626943b 0x26641eb8a1d07d9 0xd6327803509f6))) (q (q (w 0x12d227dc59d0495 0x272a327c2b1061a 0x7dc14d4a1d86b2 0x2a4e0bc85669523) (w 0x29be0dc8a6f096d 0x110254ac1f70acd 0x206a54bc2e1026e 0x1ada54cc4eb09d2)) (q (w 0x2a760208a9b8152 0x38a54fc4910e09 0x56c12f4aa1803a 0x10ac216881a9547) (w 0x206e24689688857 0x97a4b4c0ab1535 0x14e44ad4a9b82be 0xf741ec82b092b7)))) (q (q (q (w 0x9740f7825e954b 0x3400586b6954f 0x2aae1eb856a9553 0x22ec556c1b70e01) (w 0x1244388849f0dc6 0x2ac605c825c955f 0x66a557caaf0e09 0x125c3824ab3836e)) (q (w 0x1c5544ab58e1e 0x2ade29584b49553 0x2ad455b847712f9 0x11dc4fd82b0956f) (w 0xe9a4fdcab5155e 0xfcc22d82e50d22 0x15f42bb8335098a 0x1a4452887068d23))) (q (q (w 0x147c32085fd1192 0x2ad42b8838709c2 0x27ec25a84230e26 0x17f65578ab70e2a) (w 0x1c5c52e881f14f1 0x2ad45578ab70bfa 0x1b8c55684b88bfb 0x10740cd4691893e)) (q (w 0xefc1ac83b508ae 0x11dc25785550562 0x190c426869108ce 0x15c41c384e10a3e) (w 0x126c3868aaf0aee 0x115e211849f0dc6 0x1a4652e83cf14f1 0x12d423b85f50561))))) (q (q (q (q (w 0x1a4438b871308ae 0x2ad42fe87090a36 0x1c342838715155e 0x1c1222bc7050936) (w 0x115c286870d0936 0x115c54f871088af 0x115e2488711064e 0x274c0cd84550841)) (q (w 0x9ec11a84350232 0x1c040db829d053e 0x126c386839b0ce6 0x127c37184910e22) (w 0x115e55784570562 0xa7c2fec83b0469 0x1b8c2488711036e 0x972348c701093e))) (q (q (w 0x115c382483b82b6 0x27ee0d8819c88af 0x68222bc4571569 0x15a254fc92f0246) (w 0xcd443d4ab583de 0xd7c4b6487b9502 0xeec03d83b492db 0xe6c359897c956f)) (q (w 0x125c38784311573 0x1244388849b0e1a 0x11dc25c4abb8e0a 0x125c38784910e22) (w 0x127c3718327155a 0x2ab638284910e22 0x9c0cf81b50d21 0x2ab44bb82c30042)))) (q (q (q (w 0x127c3718457155e 0x1c1424887111576 0x115e05680e4804f 0x1a461af83590771) (w 0x1462505c3591415 0x235a556c3ff09ba 0x26ac1cf4aaf8be2 0xae433281669577)) (q (w 0xcd44d881668ccb 0x2af60ea82589363 0x119422e830505e5 0x2b0613d829a957f) (w 0x2b0e13f827b1551 0x27c2562c1310245 0x66a4f8ca5907fa 0x9a45544a598232))) (q (q (w 0x1e412c4ac784d6 0x5ec0264ac984ba 0x1c42565c0d301aa 0xf3c1dc4acd8646) (w 0x24f649e8208959f 0x3da568c1c9098d 0x22ca569c075003a 0x63256ac1030362)) (q (w 0x16ec0c74ad79082 0x206c0a387de8b77 0x2b6604a88708fbf 0x241a146c1ef0519) (w 0x1d407b4907827a 0x2b7606080e495b7 0x68256fc15914c9 0xa72570c0f501e6)))))) (q (q (q (q (q (w 0x170423c84b111aa 0x2b9604c80e695c7 0x78209ac1350491 0x2b9e12e825f04d2) (w 0x2ba60c685cb048d 0x15f42c089a10319 0x6f4099829a9343 0x11943d9845a95d7)) (q (w 0x1886310844e8f67 0xfd42624aed831a 0x2bc60e484c895df 0x62c105813d12c9) (w 0x2bce47684c892cb 0x62a3f8c1ab0fe1 0x7241024af59082 0xa9c20288ea95ef))) (q (q (w 0x15862b0883c95f3 0x15e42be858115d1 0x2f403b80e8907b 0x2bc1ea83ba95d3) (w 0x25c04987fc95f7 0xd341ad83ba95fb 0x272580c60915ff 0xdb2581c0030012)) (q (w 0x98c123436d8392 0x1e1a582c28f0386 0x2bba583c78309c2 0x7bc0f14aef8af2) (w 0x2c2e05580e49613 0x121a586c3f5098d 0x15a412c817307b6 0xc142324b0f8ace)))) (q (q (q (w 0x15c34e4b1188ba 0x2c5619184aa9627 0x1a52431c8630e01 0xf241dd4b178526) (w 0x2b40714b1985de 0x2c7623c845c9637 0x1692349cb170d25 0x130c3e34945928a)) (q (w 0xdd420a8419030e 0x21d42f887b7062e 0x163c2d741878572 0x2c00385e08987) (w 0x6cc0d780068b5f 0x2c00386ba962f 0x2c86061825e963f 0x39a591c28f0d75))) (q (q (w 0x2c8c35b4b2580be 0x1c8414787089647 0x20364068694964f 0xc5250bc293142d) (w 0x15ec1d58b29871a 0x66a595c5810afe 0x2c00380f501e6 0x66c0208a42965b)) (q (w 0x3458f4a43833a 0x2cc605f825c965f 0x2cb2599cac91485 0x2ccc12e4b2d801a) (w 0xec41ad834e9667 0x1c00585d4966b 0x206c2f183148bab 0x175259bc32305d2))))) (q (q (q (q (w 0x3440c45d5801a 0x2cda59cc0070016 0x2cde2c0857f0aea 0x40259dc05f1031) (w 0x2cea59ec05d00be 0x1f9438c4b3f80ba 0x1cec15c87348fcb 0x2d0e286850f1683)) (q (w 0x66a5a2c1f304b1 0x1bd25a3c133025e 0xd6c1a5427784ee 0x252e4a584fe9693) (w 0x2d2e0d0815511fd 0x2b524b8c971062d 0x11f422e4ad58902 0x24b412e4b4d82aa))) (q (q (w 0x7b45a24b4f82a2 0x13f64a584fc968b 0xcd419784270bb1 0x25ac1d484190836) (w 0xb9c2f285e70bfe 0x15fc2bd8b2b062e 0x22ca2ecc2b90b02 0x266425d494b88f2)) (q (w 0x17449980e896a3 0x1c64147870096a7 0x17c02e8b2296ab 0x2c7c1478aa896af) (w 0x38c54e8672963f 0x2d6613f8674953b 0x2645adc9690ce5 0xa3c28b80e701ca)))) (q (q (q (w 0x116c23d898096bb 0xc5418b82e50566 0x12da4c0c5810afe 0x25454e4b5f88ea) (w 0x1b8c5ae805f0ffe 0x1ffe14785170522 0x66c02f812f0245 0x183c0844a9d833a)) (q (w 0xf5c5a841098b26 0x1c925aec1b70166 0x2d7439484250a26 0xc4a5b0c72d0846) (w 0x24d40724b6385d2 0xc8c174831496cb 0x42c5b2804f0e3a 0x15fc39383f5082e))) (q (q (w 0x2d9e3db88750b02 0xc8c071807b1301 0x13c5ab871d012a 0x1f324c0c6ff142e) (w 0x2645918b69808e 0x2dae07380e5012a 0x260456c8b67164d 0x1cac4858b6b16ae)) (q (w 0x2d7439485130e4a 0x2d5443a86ff142e 0x6dc289843a9303 0x4e411a81f3053a) (w 0x14245b0850f1302 0x2d543ff86ff142e 0x2a5c4db443b8a2e 0x7cc14e81b70882))))))) (q (q (q (q (q (q (w 0x23f24c0c139046a 0xa2c5ab89b78152 0x6cc097829d033e 0x285c2848237046a) (w 0x145c5aa87ff0dfe 0x6842898122952f 0x25404c86bb008e 0x14925aec0e701ca)) (q (w 0xf7c32083ed070e 0x8742ba8b610876 0x1bfc50b85090e5a 0x145c5aa87ff0cea) (w 0xfbc18580da8877 0x2a40684b6187ba 0x2d7402e8b57009a 0x4140fa81f316c2))) (q (q (w 0x8dc33a843b152e 0x1ffc37f8a170a12 0x94c14e443b8a2e 0x23f605d88fc8fff) (w 0x2a5e04c805f01d1 0x2a5c07a8347119d 0x2a5e0ad81590186 0x2d7628b85090465)) (q (w 0x2d9e1178231000d 0x56447e805f01e9 0x2dbe056866e96db 0x2db407380e50132) (w 0x2db621d815911fa 0x39404c80bf16dd 0x2dc621d88fd01ce 0x2dc402e805f16dd)))) (q (q (q (w 0x7825b8c43b11fa 0x2dc446e825f0a1e 0x10ec47e8b6d0a2e 0x2dc6061825c96db) (w 0x8b455482931471 0x3d25b9c231045e 0xa4c35b4b758096 0x253c3b248a99152)) (q (w 0x2dde28b88a8929f 0x2fc072804304b9 0x2dee1cb803e96f3 0x2df633982930ce1) (w 0x26407180ad0a2e 0x97a5bfc43b16da 0x26741f04b8183c2 0x9b45be4b8387da))) (q (q (w 0x2fc071809b16ba 0x10ec47e8b7f16ee 0x7b412b4b5d96da 0x10c5ae825c970b) (w 0x2dfc5bb80bf01ca 0x2d7621d8b6d11fa 0xe3c2c085751505 0x2db60568b7c9507)) (q (w 0x2b4c12b4b7791ba 0x5bc4fb8b7d81ca 0x2dfe14e81331422 0x2b4e0728ad304b5) (w 0x2d745818b7f10c5 0x13bc2b34b7f96ee 0x2e260568672970f 0x4cc554816f16fa))))) (q (q (q (q (w 0x2ddc5bf8293053a 0x2dde5ae8b0310c6 0xb4a5bec3f50e19 0xb4213831710ea) (w 0xb62c0857f0642 0x19ca169cb890d25 0x38c5bb842784da 0xb4e349886305a6)) (q (w 0xb4c14989f70d25 0x38c2ee8b7693ef 0xb4c149869310c6 0x10c57342d393ee) (w 0x2b4a2eec8631152 0x1144b349f796f2 0x7447e88a90bba 0x2c0c34980e301ca))) (q (q (w 0x74031869301c6 0x177634980e301ca 0x22a603180e50d25 0x3924b3c0e30d25) (w 0x259e3498967003a 0x272213c42710c5 0x2e0c12f81e116f6 0x10c2138293110a)) (q (w 0x1774349857501ca 0x9b44b388a90012 0xa6c431826904de 0x1a4c07182d310c6) (w 0xa6a169c69316da 0xb9c439442784d2 0xc3424345dd85d6 0x15a42b3815b10c7)))) (q (q (q (w 0x259e0fb8b451153 0x654569c0f704bd 0x74c12b4ae780ba 0x6bc0d9800d04d2) (w 0xc3c0264b6d832a 0x115a187c0d101aa 0xa5a5bbc2d3167e 0x97214bc05f15ce)) (q (w 0x38a573c29d032a 0x17c14b8b5d013a 0x2b45bb826d01ca 0x56c55f429785a6) (w 0x17c02e866e96ef 0x2de6072829705a6 0x19da5bdc38707e1 0x56c2324b7f852e))) (q (q (w 0x39c01187d89713 0x3e455f4b8b80be 0x2ab25c5c15b1716 0x2e2c3424aad8a1a) (w 0x30c05f829705a6 0xc8c30f4b8b96f2 0x15fc2bd857505d2 0x100c21085188c3f)) (q (w 0x2e0c156832a971b 0x2c3e587899f07e2 0x2c3c5c68a0b1559 0xa6c16981b71302) (w 0xa5c07380250046 0x2e2c2218b790186 0x6bc5b38b5d00be 0x9a414d81f703da)))))) (q (q (q (q (q (w 0x282e1698b7f162e 0x2de450587ff1485 0x2cb23ffc2d316fe 0x282e1358269168e) (w 0x2de405f87ff0cdd 0x2ec0724297852e 0xfba587c2970fff 0x2de60698acb0616)) (q (w 0x4ea5bfc009077e 0xe7417082e30466 0xf641ee82b107e2 0xcd451842e387de) (w 0x15ec39a87370e82 0x1414283873b0b02 0xb7c16e813b0466 0xc6c1ec83dd0562))) (q (q (w 0x34c1858aca8277 0x233c5bf82e30276 0x1cf4071807700da 0x56c0ca81991672) (w 0x96c12f827504e2 0xa5c47e80bb0012 0x4ee1698b0f0e66 0x15944d68527073d)) (q (w 0x2448988ce8467 0xfb44d5823285bf 0xaac15683e08467 0x253409d867685c7) (w 0xa7209dc2970176 0x9bc52f8913832a 0x2b9e05d8ae69463 0x17d2171c2e31355)))) (q (q (q (w 0x12dc17182b10656 0x4e4118899f0912 0x65416f829f001a 0x2ec51888fd02b6) (w 0x2b9c134826d04d6 0x4ec1698297161e 0x4ec4a6825e8277 0x1a6209dc2970176)) (q (w 0xa7a14bc13b053a 0x9b43354a318462 0x4ec34c8297852e 0x24058830e95cf) (w 0x9a40d781f50cd6 0x2dfe23486a6961f 0x17541348b0f0535 0x1a6457381af0366))) (q (q (w 0x15a2573c13b05a6 0x7dc431c56710c6 0x2e0e1df8a12961f 0x2e2e0cd815b1195) (w 0xa6a5bdc31b16f5 0x1a724b3c26912ce 0x18bc2548b8f8646 0xec45a446598cb2)) (q (w 0xffa5c8c4dd0a1e 0x271c3558b910a1a 0x1a9c2bd8575077e 0x2e564cf832a9727) (w 0xfb41f789ab0052 0x7dc0f688dd1726 0x64c0ca822f0d5a 0x56457380f50cb2))))) (q (q (q (q (w 0x1a9c4b386af08d2 0x6cc2ea82690536 0x1a640db86a9035e 0x15fc09d81a305a6) (w 0xa6c0f682590aea 0x6bc0d985d504d2 0xa609d869905a6 0x7b401487e304b1)) (q (w 0x9a40bf823b0536 0xb4c0d781b30baa 0x67a014c13b0d32 0xa414b4193823e) (w 0x67a014c13b0d32 0x2c7209dc01d0046 0xbec167429782aa 0x12940b6812b03d6))) (q (q (w 0x161c25385570aaa 0x5b624984aa8257 0xb3e0cf804302c9 0x4cc0978103168e) (w 0xbee21284a685a7 0x19661ba88450625 0xa623f1c2791561 0x15043504ae784de)) (q (w 0x266418f4b938d56 0x29341bf431f855a 0x207c2b54a4d88ea 0x10c621884b6972f) (w 0xba449588070629 0xe744024b9987ca 0xfaa5cec81f1737 0x11d42b34b9f9332)))) (q (q (q (w 0x2e8e17486a09743 0xee25d2c2e90755 0x11a45124ba78172 0xa142b44a258b0e) (w 0x2eae17084409753 0x63a5d6c1470899 0x14f42c14baf9012 0x247e1c7891e9763)) (q (w 0x135a276c63d09d9 0x14f4357463d877e 0x1f442c14bb38d2e 0x1cb23e8c53f07ea) (w 0x145c2f44bb5871e 0xea22f4c6e30a16 0xcd415c8317071a 0xefc3cc87ab0ece))) (q (q (w 0x17418d80a50fde 0x1454288804f00be 0x39c1f880e307da 0xe1c1c787150d5a) (w 0xa4414785e90af6 0xa742b18ae2976f 0x11940cc81950436 0x2cac17487711432)) (q (w 0x2f405482f30ed6 0x2943fe875900f2 0x38c027805f00ba 0xefc18d851701ce) (w 0x165c02e8b6495c7 0x2b8c10c8afd1657 0x242c4ce83f107da 0x145c28a87350d3e)))))))) (q (q (q (q (q (q (q (w 0x9f41714ae3870e 0x2b64561800d0656 0x2d5c0d981b702ea 0xfc45b5829b053e) (w 0x2034289843b133a 0x12fc57187010e0e 0x1c5221dc38711ea 0x2cac3034ae3871e)) (q (w 0x2edc04980970432 0x16042bf838f0d5a 0xa442f4843b15c6 0x1ac221dc28f0476) (w 0x2b0c13e80cd0766 0x6cc58b81b70536 0x2d2c5b2819f16ce 0x2c0c0398ae10046))) (q (q (w 0x242c28480e701ca 0x2cae28585050a0e 0xcd459383cd0ce5 0x20cc1f6808706f6) (w 0x15fc02783170bce 0xc6c11d828f0e0a 0x2a43394bb78b02 0xae45db8bb981c6)) (q (w 0xfb45958b570e0a 0x1c04406871307e2 0x142c28288c50e1a 0xe1c2f4843b0a0e) (w 0x10ee14782910476 0x181a220c2dd0881 0x6cc4f145e9871e 0xab4157832a9657)))) (q (q (q (w 0x2f406080f2976f 0x2ef617487a29777 0x2efe0d782810531 0x66a5e0c17d1659) (w 0x9ec2ea4bc38086 0x2f0c0cf4bc584fe 0x6ec0dc85d49787 0x8c411785d4978f)) (q (w 0x2f2e28686aa9793 0xcd453f8a770995 0x4dc098819e94ef 0x2f3e21b88ca979b) (w 0x2d9c005800d001d 0x22c25e8c231045e 0x123c3e948b180ba 0x6e455447d38cc6))) (q (q (w 0xf343fd4bd38376 0x2f5e4cc81bc97ab 0x25b23f5c4990fd5 0x5e41fd496d872e) (w 0x15861b2856087f7 0x2bf259ac07b1669 0x161c40d4afd8136 0x19a600686689037)) (q (w 0x2142582c53d1609 0x161c4ad48518b0a 0x29fe1f18a7e92b7 0x2c7a5abcb571019) (w 0xf941004b1f801a 0x59e1f281668403 0x2c5257cc0f115f1 0x151c5d64b158922))))) (q (q (q (q (w 0x29462848a50975b 0x25524e3c53f138d 0x41c4b3495587ca 0x252e081894a92cf) (w 0x2f3a16fc0bd05bd 0x16243e94bcf8206 0x270e2c289c28fa7 0x186a529c3e714a5)) (q (w 0xf944d8461b8a8a 0x21ee2a0887a9363 0x1992542c3e31509 0x101c21546658936) (w 0x10262048a988857 0x2032368c4070da1 0x125c5cc4a9996d6 0x28962468a2496d7))) (q (q (w 0x19623e8c4950fa1 0xadc016465987ce 0xade1cd8a86805b 0x61a3efc4990fbd) (w 0x16244614187893e 0x2a061f18a809187 0x271a543c4991759 0x2456f49c78b12)) (q (w 0x270e29b89c295bf 0x26c230dc3e50c35 0xf8c43d49b18a82 0x19961f3866490f7) (w 0x289254cc5131531 0xe4c0164a258a72 0x16861f385a0805b 0x61a3efc5870fbd)))) (q (q (q (w 0x2f41de418787ce 0xddc53f832d164e 0x230a5ccc80d0b02 0xb44394bad884a) (w 0xba41d185d9002e 0x2f438482eb05ce 0x1c2c35a8703014a 0x20cc1ba8379051e)) (q (w 0xae42bf83170bce 0x1c5407185810876 0x20cc1bc80870a0a 0xae42bf83170bce) (w 0x10ec389850d0e1a 0x5e14788f50b02 0xde40438b5b01c5 0x1c342f382b91066))) (q (q (w 0x23d400b850d062a 0x10ec2c0857f0e26 0x17c5ab8705009e 0xa3c40682910dc6) (w 0x2c9c0438870805b 0x179c4198a8106f2 0x20342c0857f062e 0xb4c5af871685cf)) (q (w 0x7cc2918b2d09c2 0xa7410e8981046e 0x10ec2ba81b7053e 0xa3c14886e316aa) (w 0xa0c33943a38a36 0x276c25445d9853a 0x1c5c2ec81a3052a 0x87429184df09c2)))))) (q (q (q (q (q (w 0xe8c38886290aea 0xb45aa857f0c82 0x19ca1d1c28f0876 0xa6c0d985d99586) (w 0xa4437183a3053e 0xb9a1d1cb55051e 0x141c462870d0572 0x10ec01683a30e2a)) (q (w 0x1b8c5ab8705009e 0xb611d828f0522 0x67c0db8bad0e21 0x1c540238b230046) (w 0x1434282870d0f9a 0xa44371843b0afe 0x39c0728073051e 0xb411d880d16aa))) (q (q (w 0xe8e13d867285cf 0x148c2b384e10e2d 0xe8c14d821d03ee 0x8ec5aa843b0aea) (w 0x25f2438c467051e 0x7ec066853514da 0xa6c56080470c9a 0x1c54283822f0f9a)) (q (w 0x12a458f842310e2 0x68c0d781b30956 0x1904314857f0aea 0x1c4c07380e500e6) (w 0x2d544068a9905ce 0xa3c14886e3005a 0x8c04e42e78476 0xb9c388464d833e)))) (q (q (q (w 0x1b8c54c864d036e 0x394039828f0522 0x8ec4068b5501ce 0x2d74326402d805a) (w 0x39c0728073053e 0xa6a173c80d16aa 0x2a418743a38746 0xc3e004827b0102)) (q (w 0x17c421d8b99002d 0x15fc2c0831505ca 0x1c1c043802d10ea 0xa3c11d880d012a) (w 0x2c7c1878672802f 0x2d5440681af0366 0xa3c14886e30476 0x21c654a829a8c9b))) (q (q (w 0x1c4c40789f10e19 0x13417982b911fe 0x1c1c4cf837914fe 0x2640118b6703ea) (w 0x25a405587090536 0x10ec2c0858d04f6 0x6bc0d98b1f036e 0x39414782910dc6)) (q (w 0x20345aa80e7010e 0x19345ab86730476 0xb42f882910dc6 0xe8a016c28f0476) (w 0xb438243a3845e 0x5c5ab402d851e 0xb41738705009e 0xa3c14886e30476))))) (q (q (q (q (w 0xb41738b571772 0x8ec40682910dc6 0xfd420b4017851e 0xb9e0018a1a805b) (w 0x2b32326c2370531 0x4e45e0480f836e 0xa7445f84b90976 0x203c1918711053e)) (q (w 0x1b8c00b831b0e0a 0xa3c148823b16aa 0x5f45968a10802f 0x22fc115828f8972) (w 0x5c148829f053a 0x5cc0b2480f8636 0x2cb243ac19b1786 0x10fa462c22b0452))) (q (q (w 0x12ec36083f11176 0x12e443a8117023a 0x8ec3f280170636 0x142c21f48f5901e) (w 0xfc24c0c4890556 0x47421f89db92fa 0x5c11d87e5022e 0x27c417083f093e3)) (q (w 0x47408b89810906 0x5c25d84b910ea 0x23d411d87e50636 0xcc41e24483901e) (w 0x21341ba81670aaa 0x147c32086430be2 0x1d0439a84e10572 0x145c18e83210e76)))) (q (q (q (w 0x15ec2ba85150a22 0x1cc400b843b0b02 0x1d1439984670e72 0x120c18d84b908ea) (w 0x203c3a18423101e 0xcc618d84ba8643 0x5c198850b0641 0xcc630783f88643)) (q (w 0x2ce433b808100fd 0x1a640498117042a 0x8ec3f2865f052e 0x165439b407f802e) (w 0xc5c2f3883302ce 0x67c02787330572 0x10ec2c0857f00fe 0x8ec3f286990642))) (q (q (w 0x14443a085150e76 0x1fe00b85170e6a 0x13c39982b912e1 0x206196807b01d2) (w 0x145c39d873500fe 0x10ec2c0857f0a2a 0x5c34c80930642 0x16042bf808080ff)) (q (w 0x1cec34c80930876 0x5c28b87350a2a 0x85617486648103 0x13c39988cf0e6e) (w 0x1cca1e2c73d01d2 0x22ca241c04f042a 0x67408b816502e6 0x2f439b8483033e))))))) (q (q (q (q (q (q (w 0x1d0439a8081078a 0x144428585170e76 0x1f94190843b0a2a 0x1a6404980090476) (w 0x1fe03f873d002e 0x67c08d896f1031 0x1fc59f8017033a 0x1fe34c823b0fca)) (q (w 0x20611582291421 0xa7a190c8bf00fd 0x47421f83c5845a 0x5f40cd84b714ae) (w 0xc84596801702e2 0xae43cd432180fe 0xc8414e44838ed2 0x1fc00b89e300fe))) (q (q (w 0x267c1948a268643 0x2d74115822d051e 0x15d414f829d117e 0xc8403f80170522) (w 0x41428a8120851f 0xa5c43a88b28243 0x231428a865f0422 0x1fc14788970456)) (q (w 0x22ca147c23b002e 0x2c2214bc11d022e 0x1400e821b0a22 0x1fc147829e8643) (w 0x1fe00b807f078a 0x5a147cbc50cd5 0x2a41b843c58a16 0x1ce605586768aab)))) (q (q (q (w 0x67408d804701ed 0x203e03c8b3f033e 0x15fc15c888f02cd 0x23d60548676911f) (w 0x2eec39b888f0e65 0x1cd421d810b0236 0x1a6411d87e50a2e 0x1cec21285110e82)) (q (w 0x1fc39f80170a2a 0x59a447c3c50e86 0x1ccc2928737106a 0x86c59f821d017a) (w 0x1d04212888f033e 0x15d428a85110e76 0x1cd440787430876 0xf1403f873f0a2e))) (q (q (w 0x5c34c823b0fca 0x223e0238a42901f 0x203c04b80931032 0x8ec3f28699002e) (w 0x16042bf8890901f 0x224415c87329123 0x42c08e873b084a 0x24c39a8b3f033e)) (q (w 0x5c21d80870136 0x1d0c11d87e50d32 0x26e1e2807f0e7e 0x26c08ec0e30d31) (w 0x145400b409b901e 0xde415c86c48fcb 0x203e043809315fa 0x2312448c29f0135))))) (q (q (q (q (w 0x66c448829d02e2 0xde24b7c09b002e 0x15d415c8425155e 0x28f432449718b02) (w 0x1e6c21287ae9303 0x25bc108889093c7 0xcac1f54891802e 0x25be15682af06b6)) (q (w 0xefc42885110df1 0x9844cf8a271356 0x5c14f829d16ba 0x213411d88970136) (w 0x1bdc21285250c86 0xf1444886fb00fe 0x1fe21d85750522 0x5c03f85150de5))) (q (q (w 0x20203fc2911122 0x1bf414f829d0502 0x224404d801700fe 0x12c0b0407f8522) (w 0x1fa1e2c45d08b6 0x159a03fc09b0cce 0x20414d409b852a 0x27c619186ea9123)) (q (w 0x2045088ac10ce1 0x1fc00b81b90376 0x6f250dc2910dce 0x1bda51ec105020e) (w 0x27c61488a1b13e2 0x230c2f881670dd5 0x1b9c21d857f13e2 0x1bb428886f90dde)))) (q (q (q (w 0x142c37d84250a2e 0x1bdc3f286f3002e 0x1b7a379c2911436 0x1f5401f88390732) (w 0x9f41f789ab07da 0xec031403f8796 0x2bc2c681f90642 0x2844145812d079a)) (q (w 0xa6c01f8a3d02ea 0x267c0e68a26807f 0x221401f822d16ba 0x5c2ba8a1b0de6) (w 0x1b9c11d889700fe 0x25c570403f8522 0x1b120e6c0e70126 0xa4607389a3012e))) (q (q (w 0x39c07282191265 0x1bce01f801700ba 0x86a148c3230521 0x3403c86f78452) (w 0x1b143f2c09306e2 0xa4402f81970646 0x6cc0d786f3002e 0x2062148c07f007e)) (q (w 0xc8c39946158c2a 0xa6a148cb8f0522 0x198c0a486f384fa 0x1094255862d0f7e) (w 0x142c35286ab0d5a 0x175411485150a22 0x15d434c81af0366 0x68c00b843b0afe)))))) (q (q (q (q (q (w 0x2216148803f00fe 0x7360ca815d0399 0x24ce22e8b110915 0x2d924f8c65f039a) (w 0x1eaa10cc0e70432 0x1e8250dc797084a 0x206c4f88793084a 0x15fc2ba84ab13c6)) (q (w 0x128401f807f0346 0x142c28a88850522 0x203c10d4a81802e 0x160402e805f032e) (w 0xfc03f80170876 0x27c64f88218901f 0x203c2eb80930435 0x27c402e805f032e))) (q (q (w 0x7bc54086290be2 0x1fc11d829b04fa 0x145444284a1007e 0x20624f8c107002e) (w 0x8640498097121e 0x86632f80e701ca 0x41408389f1037d 0x2b820dfc4a100fe)) (q (w 0x2c5c00589f1801a 0x230a540c1af0366 0x203c2128a958be2 0x3454085d70c0e) (w 0x15fc58b800b0cd2 0x145444282910876 0x6bc0df80170a16 0x6fe03f803f0366)))) (q (q (q (w 0x24c1b880790435 0x6fc10c8b3f032e 0xfc03f80170476 0x342eb41bf910a) (w 0x6cc0d78b170016 0x181c212802e901f 0x10ec2bf85750bae 0x1454148807f0346)) (q (w 0x84c5a9821d0a16 0x5c0df8211007e 0xfc1098b25110a 0x8464428017037e) (w 0x10ec2bf8575005d 0xbe148807f0346 0xa4639d8229101d 0xa4410e8425005d))) (q (q (w 0x1fc01f8515037e 0x8a4006402f802e 0x8440178743035e 0x5c28581bf0266) (w 0x181a017c03f00fe 0x6fe003800b001a 0x4cc0d78229045a 0x10ee02e8adc8423)) (q (w 0x1a0a442c2e90759 0x10242ad4a999582 0x1de2566c559155f 0x1142584c77509c2) (w 0x23d45704b2385d2 0x39439c80e5007e 0x2cfc47a83708e73 0x1ce601f80170e72))))) (q (q (q (w 0x8ec39c805f0431 0xfa10cc03f002e 0x74437b47398b56 0x1f942f741d1801a) (w 0x1ce4072805f032e 0x6dc0d981af002e 0xbc03f803f0432 0x3740e885ee8def)) (q (w 0x6cc0d7805f032e 0x2a434341d1836e 0xbc0db86f70bde 0x1ce610c807f007e) (w 0x46c0d081cd11fd 0x5c11d81d10e72 0xbc03f803f0432 0x2ac34340178dee))) (q (w 0x8640db86f7002e 0x5e017803f00fe 0x1a6208dc2290535 0xfc0178017124a) (w 0x1780fe 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,15089733908562725388294),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,1053922586415644778),(11,516155),(13,130868802688602808906743815),(19,119309226336310),(20,12550848575),(22,108203104102101054196080678),(26,95663820357678),(55,8117522258919379148940),(64,7121276478999942758446),(77,9335151509361437122737),(89,16175038679),(91,15975159621249294188566),(100,6973675491067398676618),(108,3547447),(121,91819019944070),(122,94018043199622),(123,98416089710726),(124,124804368777350),(125,14905419600110310195234),(126,92918531571846),(127,95117554827398),(128,99515601338502),(132,282281160255261575416230772770),(141,106115490046133),(142,12886163606),(144,824258249289425030),(145,1035927981128999046),(147,139104396075209),(149,2329668603827992449123508991316224334333540157312899424290),(154,2474607494346439441127606554247194),(157,96768768532615),(160,2170465435547780508135207559380998),(164,1135043456143368307),(166,2150183021712667094620374800023562),(167,10994736881380184383498),(176,837765199746654346),(177,1053937981860438154),(178,1053944578930204810),(179,103367400792108542938767439),(182,111225898279992691584794671),(195,68623991715583194259846392105979732015),(201,1040428282691043463),(223,1116991675178483832),(226,1053958323832209555),(238,837769598330101906),(239,1089973376620331187),(240,1089971177462849682),(241,1089973376486105234),(252,8117522242974917017740),(256,100949254004974105169363023),(262,837771247530205330),(264,7121276479000144109688),(266,284758551601751309691831050254),(281,139104060408022),(283,136351858475181),(315,76473487157030168680571050),(326,9298023808193931870364),(327,106115557032094),(328,8486335540454650929254),(331,74962293209700666021634215),(340,14942313105852063088706),(347,1121529362820833482),(359,70729023428980979902275750),(361,1053944579802652841),(367,128657558593683),(369,138553096478876),(371,981886983818403975),(378,8634067138824306376842),(379,16175038676),(381,911162559004888583535338512432),(391,7121258458553112567955),(392,9335169527061367455956),(399,1135039612953878729),(400,57128607994349596349423751),(408,224308023345251),(414,12470404365078758055954),(436,2596450519885927753594450164989974),(438,309521584070567438007828676663),(439,747749033136291575730863915022),(440,100615985512595),(447,1139544862318485724),(452,122408203798455938494070850),(454,2842959),(465,1121502422302629942),(480,136127403826747570550662301185919206703114),(482,8707921672960638042284),(487,139103053766856),(488,136903963369680),(489,91277699838055891182370830),(507,194620672491619),(508,194621209395299),(509,130307833077937),(511,15705358563),(512,1859799),(513,16242262243),(516,2535600817311215543840439949131810),(531,106115422945461),(532,108203325463027739284398121),(533,2535600816102142132265419658395682),(535,2271889873848535090615370251567138),(536,1121528814205984944),(541,120408268595339),(544,1117024664621293736),(546,299615645609533294565730410518),(555,102815008792718),(577,1135033558256771143),(609,11031450212346624032774),(614,1121528814205984976),(619,1802321),(630,15053101674829869383732),(637,130870721258093759498108954),(638,9150688575525389566132),(641,136355885326525),(682,100615985537171),(688,134706416558269),(705,15643415502335595233342),(709,14351864145614343323654),(710,120407194837134),(711,14942159955973048975366),(712,14315123789751604543522),(713,15089887040847405711394),(714,120408805466259),(715,1058442130840871051),(716,73148646153823890047664332),(717,2810167),(718,3547451),(719,1572959),(720,2332749483873530079161968570851407),(721,120960977551443),(722,15938563407514948059198),(723,3318099),(724,3350845),(725,96217939001483),(726,14832836817),(727,8929034874177625145458),(728,3383599),(731,11179303436497883742270),(733,21269940117222110271070761202089246734),(734,128452869835063674763034666),(736,1135039063399211201),(739,111611101790347),(740,3383611),(741,2580783),(744,108202919603130169624551471),(745,80273610948675),(746,98967590600862),(747,1035908187906162790),(748,869298644146520118),(749,103914385932346),(750,2028466291749516073564784185065478),(751,15052993570294320398402),(752,1089951383434608754),(753,3023183),(756,9150242661980829327447),(757,2596450519885927888721682251628570),(759,1080944184179867760),(760,3383639),(762,1745104),(764,1139547611231649997),(766,9150454357005060931752),(767,3416411),(769,3514715),(770,132504104665263),(771,1116972981198831736),(772,986403780672577675),(773,139104597409992),(776,869297544366366874),(777,132506990280809),(778,7084373970457250087050),(781,38689574245281106435366974),(783,279807093823638639889791451178),(784,91580632336817484934496298),(786,3481963),(789,3121521),(791,3481969),(792,837771247731761298),(794,287236849347511855016967454742),(795,3039535),(796,3449203),(798,761937),(799,623996742093032377856596467912),(802,309521584070648513799190675530),(803,2040035),(806,9150454358654328373421),(807,8892375600151817486536),(809,124826313759667768529502267),(810,14056995511996573794366),(812,272373408220917990300324544582),(813,2596450523211064197477270076973106),(814,13614273654227544555582),(815,1859767),(816,2596457951153752797660602337820734),(817,13872496542763753201752),(818,284757342233196325944452268046),(819,12953452601),(820,98968060395688),(823,85771705991302),(840,120411087610010),(841,100067236364351),(856,9298240006267967611082),(857,1085496718383546573),(859,819735405792378934),(861,837749804301860922),(863,12953518129),(864,16980582608),(866,80273610948686),(868,963869287847886934),(870,981864992377716826),(872,2454431560583041301546289728946210),(873,963870386486984850),(875,1053937981860438171),(877,8633918497494601515146),(879,8929215044004330766538),(880,1135006073687965820),(888,1139539913509396685),(889,139101174431925),(890,8929070911221921120426),(984,15435964527),(985,8670987639222433071242),(986,131956831797359),(987,3383655),(988,2548015),(989,2941231),(990,2596450521700091462463364203692094),(991,3449209),(992,113945981374128907373641776),(993,8929215044004532109524),(994,13282155690358707970088),(995,15237587132713985097790),(996,3088695),(997,2596450523211285630467598665105464),(998,8486322025257252348046),(999,3481959),(1000,316947410622438425180156444710),(1001,302093943871829718097587798078),(1002,119311240405195),(1003,139104060407925),(1004,1058448728514674830),(1005,747749032988717620942231429162),(1006,76473524293741835720483018),(1007,2535581007247054731934273276076046),(1008,15790989454925271646270),(1009,1139531114798727325),(1011,128657491705979),(1012,131956831281259),(1013,91277847263391892245962766),(1014,1094477525801844870),(1015,74959267578856266007511130),(1016,299615645461936823979594932271),(1017,309521583996834513706558095408),(1018,11437368667707160182806),(1019,121508920787034),(1020,1139543212648366288),(1021,14765744282),(1022,963850593868234838),(1023,102815008710798),(1024,103914453311612),(1025,3481935),(1026,16175005897),(1027,3514703),(1028,2744623),(1029,3449143),(1030,102266796490815),(1031,8486371567602402451558),(1032,1135026965348048954),(1033,3416379),(1034,707150362641645626),(1035,1134987379708313724),(1036,105562915291270),(1037,13577366650333239574576),(1038,15495841549745918820414),(1039,16980353224),(1040,14631010399),(1041,14631485535),(1042,16980336794),(1043,3481903),(1044,11437814525719537303574),(1045,14362591327),(1046,284754923200821343185946230806),(1047,7895922621109584519247),(1048,3383607),(1049,3449175),(1050,3088727),(1051,128106058088617),(1052,626472622208433566263493066932),(1053,1058449279075868826),(1054,235226743528457478738983337998),(1055,2596450519885927753590051581509646),(1056,3547439),(1057,103669447594900236162875406),(1058,2810191),(1059,139104597115068),(1060,106115489980589),(1061,139101174358189),(1062,3416445),(1063,9298028306845622304814),(1064,14020088512500852293692),(1065,14497259677),(1066,16107421807),(1067,302075505649890532680580415510),(1068,1139516821147631770),(1069,986391133402873998),(1070,842260551895662682),(1071,788217356300238987),(1072,842269348257251467),(1073,9335151511563211866284),(1074,864793943463911558),(1075,132504104698025),(1076,1062978718233223343),(1077,1085473625686343855),(1078,2580791),(1079,2028466290842674116885172300431366),(1080,1139540461050364085),(1081,2028466291749516060052333485178886),(1082,8744810635517526139046),(1083,139104395960529),(1084,2842967),(1085,34760011924706101771681818),(1086,138549069357177),(1087,995410427218198640),(1088,136352327803005),(1089,136352327802993),(1090,856691383371008016592122011674),(1091,1139527267380625520),(1092,954873085051240560),(1093,9187528005075795230806),(1094,2941271),(1095,792729752087707787),(1096,7121289989798824869934),(1097,93998041037983202765225998),(1098,132504104698029),(1099,102266259619903),(1100,131957100101743),(1101,15436333167),(1102,8486484121853924925523),(1103,8929260079443331440723),(1104,15704768623),(1105,1089990969476702291),(1106,12886327407),(1107,108203325476542386792874022),(1108,626471413208682846405227020459),(1109,126458199400534),(1110,1053929181941653603),(1111,1089999763288154211),(1112,842269899086880907),(1113,9150670557827942449320),(1114,131957099716711),(1115,12655042962394647871550),(1116,869297544702107818),(1117,132505715417264),(1118,9150679556230366208202),(1119,12953493680),(1120,3383659),(1121,1020120927506570785450281861200),(1122,7121276479000077000876),(1123,2535600816102068336287974356025400),(1124,3383667),(1125,9298244509318241452204),(1126,76171219020309195453202601),(1127,1053962723422060682),(1128,8486484158686758821927),(1129,66196584546522057168437334),(1130,9298010295746184970396),(1131,15200693644016407478328),(1132,14429339750),(1133,7651246166),(1134,102816753819802),(1135,2596457951153937292122937868648504),(1136,968376734893326426),(1137,11179006162634902224934),(1138,2231218577893545975447024340090894),(1139,93998041037982652673867790),(1140,2028448957264014187361744988487686),(1141,2028404384168011861222355525255174),(1142,3416435),(1143,287236849347511855567058911254),(1144,8053899350),(1145,8053997654),(1147,1062978719843696715),(1148,111830250549877308759097394),(1149,21270183535850636224066439779113746480),(1150,118210050646163),(1151,8633913992245169733770),(1152,1139543212648366292),(1153,76171218835662161023672476),(1154,9150422825756194070571),(1155,94906986144187786790887450),(1156,747749032988717620942164279310),(1157,16242229475),(1158,13245041498890371907606),(1159,129207784136843),(1160,129207784038539),(1161,869298093920968847),(1162,113643749955255696299327544),(1163,1139543212648317098),(1164,13651694063531701583922),(1165,111830139837875022511693879),(1166,11476918411),(1167,38690090862203210962714679),(1168,1139544311153000629),(1169,1117027414004408500),(1171,990912328639144083),(1172,93998483759847569669636138),(1173,129359785583222627934887998),(1174,103915594293390),(1175,96218677321870),(1176,16980312264),(1177,9298240006267967209642),(1178,8633913992245169840270),(1179,777463221151747451945881100314),(1180,896305464738883709021490470959),(1181,3416427),(1182,13392615451480048320534),(1183,108203325476542386793103430),(1184,869298094457880745),(1185,8117436689975294009492),(1186,2596450519885927753596649456681002),(1187,1085497268072218825),(1188,132505110683753),(1189,9150670557278186635437),(1190,98416962257043),(1191,1135040155125456974),(1192,8670811981791649415302),(1193,1139544860908855483),(1194,316947410474810426097557692478),(1195,1044949475645587568),(1196,113643491664804369251631160),(1197,14020088508102268911676),(1198,12886163598),(1199,136352327213111),(1200,124524082349806705519067196),(1201,131954280636463),(1202,422000317131996489931496581726536313651222),(1203,9335133471323024957615),(1204,6715331001493094449206),(1205,3449191),(1206,121510733488343),(1207,131955892592851),(1208,2454451367623817491130021256298518),(1209,9150670557827942711496),(1210,14832853192),(1211,14564384972),(1212,120409409675419),(1213,93998041037983202765258790),(1214,16711885004),(1215,14430109900),(1216,113950002831892620136742992),(1217,14832853184),(1218,1017924579346432106),(1219,76473708761179823231574216),(1220,121510666281055),(1221,98416962224275),(1222,13872528070710125060152),(1223,1053968769527734371),(1224,16616688732438838669006218255830958086),(1225,136354072559711),(1226,981864992377716831),(1227,1116998823077920948),(1228,16174973137),(1229,119858982019126),(1230,1769677),(1231,16644751565),(1232,2332712330861091518368676564910094),(1233,10671513742),(1234,963850593868234847),(1235,869297544030929050),(1236,12953518253),(1237,1802441),(1238,139104060383445),(1239,8855486600208983662766),(1240,284757342233196325944452268058),(1241,131955757547615),(1242,14362574943),(1243,118208171581587),(1244,1080970025790455976),(1245,119311374540934),(1246,9335119983615363612872),(1247,9335169527061367455961),(1248,139104597270716),(1249,309521584070634995852476137528),(1250,10670530575),(1251,114852565094406983399596124),(1252,1139544862049927341),(1253,1053963273782313164),(1254,1135037413930541228),(1255,986391685037965471),(1256,71032767710572707816292511),(1257,1085497268139204777),(1258,13356005721448725102666),(1259,9335151511563212128465),(1260,8670987647470515396778),(1261,16711811276),(1262,12654745688531666354198),(1263,139101174431901),(1264,10671570967),(1265,9298276032309361516649),(1266,132504104657065),(1267,9335151511563212128460),(1268,15348267597156242407486),(1269,2596450519885927753596649456680986),(1270,124524082349806706056069180),(1271,14765719633),(1272,54408119017795615619891334),(1273,3514711),(1274,2596450519885927753596099096821786),(1275,846779544954421399),(1276,15906570445),(1277,1085463729074946190),(1278,76473561182725833756418252),(1279,990879339733221515),(1280,10670530583),(1281,129207784259659),(1282,130306826453197),(1283,1139547611231781084),(1284,114856106900799831187226684),(1285,58337644507940566846529706),(1286,1769565),(1287,129207314825421),(1288,810743601982406702),(1289,1802329),(1290,12953518141),(1291,102266258841655),(1292,1062978719844090060),(1293,9150675058121249792105),(1294,8634067138825179275468),(1295,139104530301141),(1296,132504104689837),(1297,1139540462862344379),(1298,37783101309060161110409278),(1299,918844286824349742),(1300,990912328639324365),(1301,12953452605),(1302,12952510513),(1303,126035239624324992524320828),(1304,136902151110825),(1305,1058470171877408877),(1306,1139544862318100653),(1307,12953550905),(1308,9187347845151943131182),(1309,12952477745),(1310,131953543487662),(1311,14497161415),(1312,1139544861915447469),(1313,792729753094414482),(1314,120960977616971),(1315,16617195862012337906097615151594356742),(1316,2028466291749552967052931537059858),(1317,9335169527061300281544),(1318,1139543212648267957),(1319,139101174366365),(1320,1085497266998477000),(1321,846851936235817990384456908807),(1322,132506990485703),(1323,132506990485680),(1324,1040428282691272873),(1325,1085496717980950733),(1326,1139543212648243404),(1327,1139516821147566234),(1328,1089975025887764626),(1329,73146911988722182323912850),(1330,8929066404872709161106),(1331,1139543212648243401),(1332,15975686546254390026262),(1333,851282596369686674),(1334,1090000317138518221),(1335,132506721984685),(1336,1085497268072095913),(1337,1094477525197996179),(1338,896305464738879200474060775435),(1339,2474738727476690407505014072688662),(1340,9335169527061703000269),(1341,130306356682952),(1342,1080994218402029740),(1343,12618090910408166268950),(1344,869293696008708238),(1345,37783396492986990186717239),(1346,302085178237183203214067548182),(1347,13355929156955920621615),(1348,1139544312226742453),(1349,16980336848),(1350,1139547610761625781),(1351,2974031),(1352,134703127953589),(1353,1139544858761240749),(1354,849285202085188307514202718288),(1355,8080642281020750913695),(1356,1035934029516808294),(1357,1058448728715903115),(1358,69520060742900351029821599),(1359,8486322025257252274310),(1360,87421510344839),(1361,1058448728716075162),(1362,14832697501),(1363,102816485294234),(1364,819754099772031030),(1365,139104060350652),(1366,614092012926716688527107997874),(1367,34712091304463106909084798928324087585759786500130),(1368,986391685037899933),(1369,1085473624813813926),(1370,1139544860908757171),(1371,120960977551507),(1372,1121528814138884313),(1373,1117013668431315156),(1374,1094478076094881962),(1375,1058470171877130378),(1376,106115221594269),(1377,7121294492848293650486),(1378,1049465169229701254),(1379,7121294495598012334134),(1380,103366643761299),(1381,8117486213078185050250),(1382,4237315833064344105111680793507245456410083362),(1383,1139531116342476954),(1384,111830139842387969061642295),(1385,6899847980176219652230),(1386,9335169526511208620205),(1387,130870278536229392593797134),(1388,120410952949907),(1389,98416425255046),(1390,120407194714251),(1391,8929066404873044705419),(1392,788210208669253766),(1393,1116992769119412278),(1394,118208171458695),(1395,1139516821147680944),(1396,986404327542382734),(1397,8855306453474639986860),(1398,20272958268203758727243895052895076366),(1399,111829918476951087208980562),(1400,111830139842387967987900471),(1401,15385134060407697850418),(1402,130870278536229392593797158),(1403,93695994050526330485137446),(1404,29922832695026112912244742),(1405,1139531115805270173),(1406,824246153117778006),(1407,73148092724475682144600210),(1408,599229175598864247485581377675),(1409,117659959222411),(1410,11585118260682304167978),(1411,9298249004114326233178),(1412,9298249001915302977622),(1413,87421711663243),(1414,111830139842387969665982514),(1415,76473413581726355199271084),(1416,129207784546474),(1417,10603585551),(1418,13577380161131920351280),(1419,869293696008708231),(1420,129207314784410),(1421,102815008792726),(1422,1085496717980573866),(1423,6863008549519725232191),(1424,986391134678106271),(1425,896305464738879200475201789994),(1426,96217938968711),(1427,981886985562701887),(1428,104878373558647647747260430),(1429,106115154436265),(1430,810744701695393960),(1431,837768498281513018),(1432,846779545692659851),(1433,846779546095444138),(1434,133055739748507),(1435,309519165923762284773838815246),(1436,105565197271208),(1437,7084337941660231131274),(1438,815247750492995727),(1439,864787346394071183),(1440,1035945574924935239),(1441,133603548323911),(1442,102816753819818),(1443,101716571013289),(1444,995415378779332754),(1445,6862977020473640075402),(1446,1139539913509036205),(1447,842269349196808334),(1448,132506722140336),(1450,105565600006207),(1451,6863008546769201127487),(1452,869298644414996538),(1454,118209916428351),(1455,1139543212648366256),(1456,112712559599764),(1457,826977195650700046106884694086),(1459,1121502422503882887),(1460,69519950030899164897984651),(1461,316947410622384374288650584078),(1462,58337570675922776699854991),(1463,6899798441130074390662),(1464,986391685037899935),(1465,9187347845151943131199),(1466,111611907031174),(1467,8670987648018593210506),(1468,990878240020267146),(1469,729169),(1470,8486321992267675230262),(1471,1053929182612824173),(1472,73146911988722732079726738),(1473,761945),(1474,6936818046562083356826),(1475,1139547611231781052),(1476,1058470170803527855),(1477,623994626140594960057253593254),(1478,614091408131756480685688668326),(1480,73753441132047226266411154),(1481,133055537987707),(1482,1117024663346225352),(1483,139104060244156),(1485,16712081609),(1486,139104932995293),(1487,132505916866772),(1488,1139544862318485692),(1489,981871587366658123),(1490,856691383371008017142481805338),(1491,990912328639144093),(1492,1139544860908757149),(1493,1117024664621359272),(1495,101251595955670977813463054),(1496,128150859808643995033649211),(1497,138550948642939),(1498,1116994968142667834),(1499,16107872465),(1502,9298212923638247186507),(1503,1139516820946280621),(1505,96768768655499),(1506,869298643206914205),(1507,1085473625149415582),(1508,1121502422503882910),(1509,15503442034),(1510,128104850071694),(1511,9298280541963685331113),(1512,9187532497135450030186),(1513,8892199938323725557814),(1514,14698127514),(1515,7822360836893427728552)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2546772,get4 s2546772 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2546772 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa414f8a211189 0xbe00b8697036e 0xfe13582691659 0x46a03fc07304b5) (w 0x1a4c44b811b84d2 0x6ec4a041cd805e 0x8660e68bc683a3 0x175237bc90b1431)) (q (w 0x225c14f8a210456 0x8640e6802f0d26 0x73619a84c4805f 0x86624084fd1469) (w 0x12aa349c3dd12ed 0x13842d7463d8c7a 0x2c0068607102e 0x3407c4739800e))) (q (q (w 0x19a23f2c0070016 0x13843d24897839e 0x6cc14f48f58f52 0x25060a486aa924b) (w 0x28d611881b30531 0x1482571cae30e0d 0xa44064b53884a 0x1444285894096b7)) (q (w 0x182617886089283 0x962315c62b1035 0xbc34c4b6583b2 0x2e66116829a971f) (w 0x148426283530255 0x18e431486510a3e 0x113431188c10f7e 0x1a3c34d88af084a)))) (q (q (q (w 0x15fc2bd85750d46 0x1ab435586a708d2 0x4ae357850b1282 0x4aa1a9c22b0d31) (w 0x55c0b984fd0ace 0x8a435485d502e2 0x1a941a98699005e 0x5c34b85150a22)) (q (w 0x41c587402f827a 0x175413582388257 0xbc12c8b4506a6 0x1a5c5ad850b041e) (w 0x13f42b3402f802e 0xd4e1c78a7e8473 0x218c11c8a7d09fd 0x1a5c13686988c47))) (q (q (w 0x8e24a0c66b002e 0xa6a311c62302f2 0xbe34c8941005e 0x2506499817908b9) (w 0x1f4a53ec5f106a5 0x19544284b0f871e 0x296232ac5850a6e 0x3145214b5b8366)) (q (w 0x2ee615c869c975b 0x81a5ddc15b16b5 0x2d1c3f24bc18392 0x9cc12d4bd9968a) (w 0x3042e383bc97b7 0x2c003800e8b8f 0x1c07a4bdd801a 0x1c3624bdf801a))))) (q (q (q (q (w 0x1c125f0c00d0016 0x1e4a5f1c75f0226 0x1b925f2c49d0932 0x1faa372c035002e) (w 0x12642a381470c42 0x18dc0c54621802e 0xdcc2654637898e 0x202c31c841b0416)) (q (w 0x91c2e785cd0f9e 0x2acc50881470226 0x245c5ee849507ea 0x98407980f50bae) (w 0x7242a180170fca 0x9f41378281165e 0xa0413e800697cf 0x2c5f34be98536))) (q (q (w 0x1b2428385050b5e 0x9f42858aa90a12 0x345f4829b0502 0x2fa614d827d0502) (w 0x1c9439082150e3d 0x92a10ac7270e56 0xa4c37f4beb8a8e 0x12542d04bed802e)) (q (w 0x2fbe0dd8a308b43 0x44c49e4be997d2 0x28e45b98b2f150e 0x23455983f504b2) (w 0x3cc2eb80f517ce 0x2f7455485af0d92 0x2c334800d000e 0x87423384750902)))) (q (q (q (w 0x2fa4118822d045e 0x8b628385090a0a 0x14a4116809b096d 0x96204dcbe90a5a) (w 0xa0444a422d84de 0x28e602b8764927b 0x2a1e2a1853f0e4d 0x2dce37f81470e1d)) (q (w 0x2c00680070cdd 0x35401e804c8cdf 0x5c57b403d81b6 0x2f9e1f2869c95ef) (w 0x175a5b1c49716c5 0x2fa6005800d000e 0x16ba5f8c2270f41 0x202418a45af801a))) (q (q (w 0x2bd42d24809831a 0x1c54089879895eb 0x5c2c38bb097e7 0x27ae00b89ea9763) (w 0x25ee089897b0409 0x1a45fac1c70415 0xcd45784bf7802e 0xae4174879295e3)) (q (w 0x1e4a5fcc317062a 0x1fac3878bfb8226 0x12643b04bfd831e 0xa438e4bff893e) (w 0xd841cf4c01802e 0xae424d83169807 0x161c19188fa980b 0x27a42048a2e980f)))))) (q (q (q (q (q (w 0x1dcc1588491058e 0x274c3ac83bf07b2 0x2c0c3fe806d1596 0x1d2407180e5003a) (w 0x49423380170d8e 0x27dc07149d38b0a 0x28be178846493ef 0x42627084eb0211)) (q (w 0x302611282210b25 0x155a605c0b10ff9 0x2b4228ec4a70a3a 0x1de429e87751612) (w 0x303e312844c981b 0x23ee29c848d11f5 0xd2426e84590779 0x11a46078bb088b3))) (q (q (w 0x1692608c53d091a 0xbbc23044fb89f6 0x2940744c1388ee 0x305e13f86c8982b) (w 0x296260cc12f0d91 0xf260dc119059e 0x9ec560899f03ea 0x42c0cd4c1d879a)) (q (w 0x22fc5188c16983f 0x9ec60b4c21853a 0x2c543178bb0982f 0xda2611c7591046) (w 0x39c2c680871046 0x2b04187821d167a 0x222a612c6c90e0e 0x1dc425b8235092a)))) (q (q (q (w 0x5c40aa817310d6 0x2a72445c7730d92 0x222c11a817d0862 0xb0a445c7730d92) (w 0x12ec22a842105aa 0x4bc5a3813914e2 0x12443b887731116 0x17c3ac88ab092e)) (q (w 0x67c4968c189117 0xa7414f88bf1116 0x1f1c4e989609117 0x34c1df83cd1046) (w 0x267c071804d00da 0x27ac50083689157 0x258660b867c925b 0x6dc3b984910eb1))) (q (q (w 0x222e34f87351116 0x23cc60e84251845 0x19f4560822f11b6 0x1b240d1888b0e3e) (w 0x1dcc2c381b3035e 0x274e25f8735036e 0x1dd40e48c250cf9 0x6bc3b9858713a6)) (q (w 0x1c1c00b81b70366 0x1a7c39a871f0a7a 0x2a445549d39116 0x1ddc02f85850ffa) (w 0x8c409c8bc3033e 0x5c60b827f025e 0xa74130829f0a7a 0x222c34f871f0cfa))))) (q (q (q (q (w 0x12ea445c73513a6 0x10d45af48ab85aa 0x306621288da93a7 0x2b121e7ca57079d) (w 0x4f460f4ac5803e 0x307e027819c983b 0x308e17b839b07d9 0x24da612c36301b5)) (q (w 0x19f249bc0170a86 0x7dc2b48c2787be 0x1b2413e829b1853 0x222c3bc81b3035e) (w 0x2d7c1694c2b8e6a 0x1b245ca8c2d8272 0xa744d583ef0502 0x222c3bc88bf053e))) (q (q (w 0x1de46138c2b0e6a 0x8bc14d4b959116 0x6bc364827d184f 0x308433e4c2b8366) (w 0x222c3bc8b951856 0xa04364488b8e6a 0x1bb424e88f0972b 0x2fdc4f54c2b8a36)) (q (w 0x5c2d280d9038e 0x183c0a2800097ef 0xfdc123811100d2 0x72457b8bc1126e) (w 0x1b1c3a48775181a 0x1a63bc853d002e 0x12e445d830d0561 0x26641e388229177)))) (q (q (q (w 0x5c4948204985f 0x62647181889253 0x238e112810d0409 0x2642618c1470ee1) (w 0x4fc0a28111021a 0x30d6286876e9867 0x44c1054c37893a 0x1434071876f010e)) (q (w 0x440d389909873 0x39c02080bd0ffa 0x1b1c3b6874901c6 0x30ee1138208834f) (w 0x1b2261ec0e7010e 0x6ec0dc8c17184e 0x12640a38944987f 0x30fc6104945802e))) (q (q (w 0x1dbc12189089843 0x30dc00b850d1872 0x169406c8841014a 0x208c61b853d002e) (w 0x39402787770b0a 0xf3433e4909814a 0x242605289090ff6 0x30e60c78a3b0411)) (q (w 0x394071804f010e 0x4940088990987f 0x1d240548c170ffa 0x10433e86c70eda) (w 0x874104808701ce 0x4fc0a2829d053e 0x204c1258c33187e 0x1b1c48489eb13d2))))))) (q (q (q (q (q (q (w 0x210406c87490eda 0x1ddc2c2853d0b4a 0x1cd434f8c370ef2 0x5c383888b0dda) (w 0xfe420d4c418e3e 0x30244c8860f002a 0x39c0438209044a 0x3102112c017009e)) (q (w 0x1dbc112818f0346 0x51409f8c330a1a 0x3644b5824b028e 0x20744f588131082) (w 0x1db43a489e90b4a 0x12fc29e80170d8e 0x24243bb8585186e 0x222c37687790d3e))) (q (q (w 0x81a112c71f0e0e 0x21c3fa4c41843a 0x13c0c747f581c6 0x311641182249887) (w 0x202c1e9804f1879 0x92c2e785cd104e 0x1022623c113002e 0x252c16387730352)) (q (w 0x156c2ac88d50562 0xefc1e683c7109a 0x8243fd8b190b7e 0x1b1c3a4808701ba) (w 0x161438f853d002e 0x1dbc08987790eee 0xa7444586ed0e0e 0x1a7c0d1829f043a)))) (q (q (q (w 0x5c09a494b8e6a 0x2c6611b88d4826b 0x4d40d3894b0b1a 0x68c14e829f043a) (w 0x1cd438f87790a7a 0x1c1c3b781130d3e 0x10a20d3c88b0dda 0x71c4c880010662)) (q (w 0x215c00887cf038f 0x21c06087fd0b86 0x39c07289a3187a 0x5c363876d0e92) (w 0x1fd402088d28663 0x25ac12481c70022 0x16cc2da88131016 0x69c198804f031e))) (q (q (w 0x31146238145027e 0x110c286876f0226 0x5c363876d0e92 0x1ddc61b84bf0a7a) (w 0x1bb43bc869f1212 0x89438f87071116 0xa7c0438828834f 0x62c02781a301ce)) (q (w 0xf4e08983d30663 0x236a198c3310321 0x1734413880b07a6 0x1dc40a3824b0b9e) (w 0x5c4848225034e 0x12fc38f853d0e0e 0x1bb434f8735186e 0x6220d3c7791116))))) (q (q (q (q (w 0x90411f80e5009e 0x208a0c4c017014a 0x21c112c0e3015e 0x209c40585830412) (w 0x208c2d2423f8b6a 0x13c102858d01b2 0x8fc0c5818f047a 0x5c286876f0226)) (q (w 0x1ddc11386ed186e 0x98414e81a30e0e 0x1fd608988da8853 0x16140d384290cf9) (w 0x1c7c3bc853d0eee 0x69e445869f0e6a 0x10a63b98c210cf9 0x39440980a517d5))) (q (q (w 0x644198804f0b7e 0x25f23fec147002e 0x20a61f783f107ba 0x27a20d3c505034d) (w 0x204c413880b07a6 0x5c12385cf0b9a 0x29461f43d3893a 0x234e2d289eb01b2)) (q (w 0x2426089849d002e 0x202c49b8a010415 0x252e2d985b51026 0x1d6261ec40d0a31) (w 0x5c4698c45893e 0x16143ba81c90a7a 0x169c19e48d38ef2 0x18341d2806b06aa)))) (q (q (q (w 0x21341fb84c910a2 0x21c2df863511da 0x15f405280e3187e 0x39c0d18c42867b) (w 0x215c10e8087053e 0x15f43fe833d026a 0x1de429e801711a6 0xcf658487750392)) (q (w 0x4fc110806b15f1 0x1a460684c9028a 0x204c47680d9048e 0x31144f485a513d6) (w 0x72429e8017128a 0x2c243bc85850eea 0xa7a034c10d0222 0x17340d1880b1882))) (q (q (w 0xd5600b8247107a 0x29c33e8bd50ed5 0xfdc47740a7814a 0x163c2c8860d0442) (w 0x51409f80a70b16 0x38c027808706aa 0x1db43a480a501ca 0x148a1aac1c90d8e)) (q (w 0xefc1f68387044e 0x17243df865110a2 0xd5449b83a58b9a 0x169e2c287750a7a) (w 0x5c0a383a5048d 0xe962c281c90a7a 0x72400b894b0679 0x169c034433d8eea)))))) (q (q (q (q (q (w 0xe9419e8111021a 0x1de43838775187a 0x208a034c7771612 0x36402785a50b1a) (w 0x44c11f8af7031e 0x1dca19ec017093a 0x164c1ec842d1332 0xe1c30783ed07e2)) (q (w 0x148c290814707ee 0x23b4320824d181a 0x6242df88311026 0x5c363876d15ee) (w 0xcf413182650392 0x89c33e829d0346 0x1dd42c28b0904c2 0x1f120c4c7790a7a))) (q (q (w 0x27a4291852105a2 0xb4646488ed0c82 0x51c1b48a0113e9 0xb4460683f70932) (w 0x1dd40e4853d002e 0xb4658487790b0a 0x51c3f589c51059 0x23bc2e183f7104e)) (q (w 0xb441128087040e 0x4342c9860f0c3a 0x19f40d1833d0312 0x9941318227053a) (w 0x1614584806904c2 0x5c363876d0eee 0x1dd40e487790a7a 0x16dc48440698e0e)))) (q (q (q (w 0x30bc2e04189802e 0x2c444be83ed07e2 0x5c4a5422588ba 0x4f411242638392) (w 0x1de429e83d30312 0x62608987fd0ee2 0x10a2112c01d00c5 0x242c13181890b0e)) (q (w 0x7243bc840d0226 0x1a461587070eea 0x1a7c38f86ed034e 0x146c478888b0e6a) (w 0x1c7c37681a700d2 0x62644587350d3e 0x8fc0c780570eb1 0x44c478423f802e))) (q (q (w 0x1dcc2c3823f05a3 0x19f40d1821d1842 0x624130829d0536 0x69c034851b1856) (w 0x1de429e87350d3e 0x222c37687070e3e 0x6265af877280d3 0x1d2400981a5038d)) (q (w 0xcc24e86c70eda 0x92c0c581911876 0xce089849d002e 0x68c21184250311) (w 0x4c00c818f0832 0x68c5af4013893a 0x109400a8773031e 0xfe420b841b0846))))) (q (q (q (q (w 0x4c1048c090c1e 0xcc0a2813f038e 0x1b1c3b687490ee2 0x56089849d002e) (w 0x29404380df0d3d 0x2fac0c88c3b009e 0x23aa019c017028e 0x51409f82210026)) (q (w 0x91c47182050416 0x5c363876d0e92 0x72400a40138226 0x25ac01987710026) (w 0x2fdc409884101b2 0x44c4f485a5103a 0x2e52009c017093a 0x1394263403384fa))) (q (q (w 0x37e30680fb07ee 0x10943b981bb16bd 0x11d454441898846 0x6243b980330d92) (w 0x6e45af4189884a 0x108c21281890ee6 0x69e23a84b88313 0x71e4458c370dd9)) (q (w 0x29404380e30d3d 0x202c12582218412 0x5c2d985b51026 0x69c50f8998847f) (w 0x6ac3b9433d88ea 0x8fc0c581a3067a 0xe960e48775002e 0xf4e383801311b5)))) (q (q (q (w 0x6ec0198a890d91 0xcf623a833d0372 0x20c42e487b70029 0x256200ac1c90b62) (w 0x190420cc4ab16f6 0x1dcc0c480150c52 0x7243ba8771067a 0x164c1ab84ec8853)) (q (w 0x19040d489590a42 0x236c0c480150852 0x4fc1e9833d0ee6 0x1db43b887f5074a) (w 0x1dd40e1854b0d8e 0x1a7a00ac7070392 0x51c11f81a98ffa 0x1c1c0e480150fea))) (q (q (w 0x202c1108bea802b 0x5c2d985b51026 0x22ea0d4c1470352 0x44c61a41c386be) (w 0xcf43b881a90443 0x1dd400a85890ee6 0x1a7a00ac7070392 0x5c42080d90662)) (q (w 0x16240c484188353 0x236c11fc33d0ee6 0x192c2d281ab0eea 0x16243fa81a90c66) (w 0x1c1c00b833d0ee6 0x1ec5c841a98eea 0x1dca198c56909ba 0x278410443578372)))))))) (q (q (q (q (q (q (q (w 0x16d4279880b0662 0x68c099818b046a 0xa6c286829d07fe 0x98438380170d3e) (w 0x5411e81a90fea 0x7243ba81c10eee 0x18a458a40158e0e 0x71c11380148353)) (q (w 0x1c1c38f81c90eea 0x1ddc034888b0dda 0x1fd449440158e6a 0xa7211ec4bf0e0e) (w 0x68c22e83ed0ac6 0x256411f83f3070e 0x18bc3e78641082e 0x62410285c31062))) (q (q (w 0x14343b781130026 0x1dc419e87730b12 0x5c11e813d028e 0x4e38382270e0e) (w 0x1c1c00b82210409 0x62c11f8c308443 0xa7446d81a30226 0x18bc41386410b4a)) (q (w 0x8842e1883101b2 0x98425f8707002e 0x25ec3b742218026 0x51c14e850d0346) (w 0x16243b9833d0ee2 0x98438380170442 0x1c7c0e382270026 0x1a444586ed0e0e)))) (q (q (q (w 0x4e00a87350eee 0x245c2b383f31231 0x4f40a3877108ea 0x5c40988ed049a) (w 0x49c40f8232838f 0x12643b9877108ea 0xa0c33e42218926 0x13c0c781a3053a)) (q (w 0x88400b80a501ca 0x4cc11b81bc847b 0x71c11fc29b053a 0x209c11e813504c2) (w 0x5c10285c30b7e 0x24b20e3c6ed0e0e 0x26f45c6424d802e 0x841f789ab0466))) (q (q (w 0x1d64411882f0796 0xa7414f80330272 0x13c05289a10346 0x81c04380e701c6) (w 0x5c12385cd1016 0x1a7c4cf87750e0e 0x37c044858e8467 0x2264058639040e)) (q (w 0xd542c784e501f5 0x2242e68937014e 0x8cc0a38145027e 0x1b1c3b68749049a) (w 0x1dd43bb8707002e 0x1b22119c69f0442 0x8dc099824d9852 0x8cc130829b053a))))) (q (q (q (q (w 0x42c0898111021a 0x1a7c3ba8707038e 0x98c11e41c78dda 0x163a09ac707026a) (w 0x51409f80df014e 0x204c4768247028e 0x38c04382070b7e 0x1b1c3b68749014a)) (q (w 0x8403140a7802e 0x4e44e984030842 0xce14e829f0066 0x1fac0a2813f0111) (w 0x10401981a3031a 0x21c07380e3009e 0x1734413880b040e 0x1dbc05382490b9e))) (q (q (w 0x42c0898111021a 0x1b1c3b68749026a 0x8843ba8707002e 0x16243b986ed0d3e) (w 0x932019c777038e 0xa6c14e81330372 0x16243b9803304c2 0x4c1138777038e)) (q (w 0x1c7c3bb8735002a 0x4e034888b0e0e 0x14cc1f640158a0a 0x8744ef867c8067) (w 0x146c16881348113 0x1dd4383869f0392 0x5c4498af6814f 0x68c3ac805705a2)))) (q (q (q (w 0x146c0538261053a 0x1c1c04d87730926 0x1cd400a80890eea 0x222c376871f0026) (w 0x3064292401380d2 0x1cd419e87730ade 0x151c3b885430eea 0x56034871f0026)) (q (w 0x62400a8981143d 0x1dbc1c3839f0636 0x14341f689ab07de 0x15bc3838777044e) (w 0x15243b583cb0aee 0x150c3ba833d0ee6 0x4c39a85470ee2 0x1dd4282871f00d2))) (q (q (w 0x4e38f80130a86 0x304200ac147048d 0x7cc2b3406987ea 0x29e0da8c2c8113) (w 0x22209ac2970335 0xfd4265408983ee 0x71e02780e68313 0x24e2110c4390561)) (q (w 0x8ce24f854905d2 0x51c3f585cb17d5 0x1fa445a8792847b 0x14e429d877e849b) (w 0xa5e29b878284c7 0xdea168c3350991 0xd2198c2a1054a 0x13c0858181033e)))))) (q (q (q (q (q (w 0x14ec14b41818346 0x14e429b879e852f 0xd5615c85d0867b 0x10c21d2c50d1135) (w 0x1d8a1e9c17d02ea 0x2f8220cc497091a 0x15043d644298572 0x1d7a14bc2970f0e)) (q (w 0x2f7a218c49f093a 0x2c06544ed8016 0x15143cf40cb801a 0x19740b645a78a82) (w 0x1274089883e8b63 0x1e9c23a87a08b93 0x127c24987628b97 0x187602b87328ba3))) (q (q (w 0x18ce33484ed04bd 0x18d60898baf1809 0xb420a7c4c3029d 0x14f43c342d18aee) (w 0x102c203851e8987 0x1dfc29f87828d8f 0x2d460545a78b4e 0x1ea429e87288ddb)) (q (w 0x130e2a484c28f8b 0x5b23f4c9050f41 0x239c10547f58856 0x20b60e489ea8ffb) (w 0x20be3d485390f39 0x98c3c385450f45 0x20f615c841a84c7 0x20fe3d4853b0f01)))) (q (q (q (w 0x215e3b084690ec5 0x2c003800d0bdd 0x72419a84ca9117 0x10be086842e9127) (w 0x22d625b817d1195 0x13b245dc5430e31 0x44c01648d382de 0x1cac2a3879e91b7)) (q (w 0x59c3c948e3950e 0xa0410c48e78ec2 0x23be29f87a291d7 0x1e4c3ce8b530f41) (w 0xa0413e87e491e3 0x1a9c2a38696920b 0x41c13e88629213 0x1e842a287849233))) (q (q (w 0x24b60d586a89253 0x1cba49cc53d0e4d 0x1d824a5c5470a72 0x1e724bdc71d0fd6) (w 0x1ca24c0c729028e 0x150c41649a18356 0x26f62a186aa905b 0x1a82261c4c31021)) (q (w 0x1eb2408c6970a92 0x1caa4e9c5430a7a 0x274e4e9872f0a6e 0x1caa4f0c53b0ef9) (w 0x1e0a500c5410a92 0x280650087210a86 0x2be638485490dfd 0x3400580070d99))))) (q (q (q (q (w 0x2d7e23a8a709623 0x2e925bdc2b90f29 0x13b41164b8d8a8a 0x1da25cac8971723) (w 0x215c2ad4ba590ae 0x2c242ac4baf8ed2 0x212584c7790eee 0xd9e06880d706ce)) (q (w 0x1ed249cc94b1271 0x41c4754bdf8a2a 0x2fae23a83c491d7 0xcf619e88ef0f59) (w 0x23be4a589390f45 0x24e63d489c30f49 0x252e39781470f45 0x1e843f480690f4d))) (q (q (w 0x1cb43d787ab0f32 0x24e649c87a680d3 0x218a46bc7c711ad 0xa045204a939526) (w 0x1c742a4875a9483 0x302e21288d697ef 0x13fc242835d1395 0x29021aec5690ad6)) (q (w 0x1216140847d09fa 0x40c0dd84351195 0x29060bc81bc89fb 0x12a2606c9f314fd) (w 0x2c523fac4930fea 0x19760d5849d0cba 0x2c322d8c4250b61 0x2c363d2879d11ea)))) (q (q (q (w 0x1b7a608c4690cc1 0x306615782ef0d62 0x235a0b0c91d02c1 0x9fc44a491d802e) (w 0x308602b8766912b 0x92a124c0170491 0x5c123424b802e 0x1fae00b87ea848f)) (q (w 0x4aa602c3e71809 0xf945b1412b83e6 0x23ae04d88ea96c7 0x194a242c1070909) (w 0x7c1904653802e 0x1fe03a807e8643 0xbea187c107061d 0x5c11e42fb8b12))) (q (q (w 0xd5624d8354847b 0x27f200ac5470029 0x41c10c49fd87ae 0x25be1ac896e8433) (w 0x4223efc0170fbd 0x1504578410981e2 0x25162a3894495e3 0x1722614c0ef1865)) (q (w 0x150444945c98526 0x27d600b89f49127 0x2ff2404c49f1011 0xf8c5fc4bfd802e) (w 0x2646077899097f3 0x1ff227dc01709f5 0x125c60347fd8526 0x18d624d8634980f))))))) (q (q (q (q (q (q (w 0x24fa3fac5850fe9 0x5c5e0493f891e 0xbee24782fa9783 0x525c6c3e51719) (w 0x13c44fe4015802e 0x426205810893fb 0x2ff21f1c3e314ed 0x161c47d4a7797ca)) (q (w 0x2f9629c8c0691f7 0x2c3231ac2930c69 0x296c60c482f905e 0x2c060228b00961b) (w 0x22e645c866904b1 0x2ff604b809301e9 0x1d8c3af894f0cc5 0x1e9c4178794980f))) (q (q (w 0xd6c15782f4905f 0x263217ac8cf069a 0x30663d3877311ea 0x2b4a4d7c9af053d) (w 0xdc400e8b0117fa 0x2b4e06180e501c6 0xd9c14e81770379 0x8ac056826d0aaa)) (q (w 0x5cc2764c2b8452 0x2e463348b9082e7 0x1dc43b981ab0fd5 0x30be0b78162985b) (w 0x293a379c2290de5 0x245804a4f8346 0x147c20784c49603 0x21ec30087bf0c72)))) (q (q (q (w 0x3012262c3350752 0x2ee435246018bc6 0x1c9415c871c90f7 0x18063008b149773) (w 0xfd42268183082d 0x105e0d589808307 0x1edc46081830f8d 0x14dc23482fb0c52)) (q (w 0x109434281838926 0x60a17dc6830d0e 0xbec3454183884a 0x1a24245890b1432) (w 0x1a3456981a3133e 0xa6c14f826b04da 0x30c6135866e9303 0x6f40b7820f04b1))) (q (q (w 0x8a41158c31053a 0x83e0bf89811856 0x26061f885f5073d 0x3a107c515041d) (w 0x2602618c5d70306 0x1c82619c99f0656 0x214400b865114fa 0x27fc07e4a7d8caa)) (q (w 0xfb44d5839f06c6 0xd4c00b88b6986b 0x22de53e872f0f0e 0x1e7c5d888270fd5) (w 0x30de39587ad0f4a 0x1dbc3b981830ee1 0xf3445b4c3d8ef2 0x3940278c37187a))))) (q (q (q (q (w 0x25c61a83bf019e 0xf1410d8069010e 0x122c145855503c6 0x68c0ba8a3d025a) (w 0xa6c14f89b904c2 0x242c10789d3133e 0x271a0f1c17f0f6a 0xe3c262462b8c56)) (q (w 0x138431587930efe 0x18b440d8726898b 0x270c29187bf002e 0x13141df83ed070e) (w 0xbec03444c589c2 0x2e0c4e142fb82fe 0xa7400b82610caa 0x1c72316c1a31342))) (q (q (w 0xe1c4e18017042a 0xc6c07383f1009e 0x131661884c5012e 0x1ca460c86530c81) (w 0x29405584c48ca7 0x84c07144c58aaa 0x18b461e82fb098a 0x78c10e865313a6)) (q (w 0x83c0bf80690f6a 0x278c1c7891c8427 0x84c3bc82fb8e5e 0x87432989d300d2) (w 0x5fc10787b503c6 0x131606680e48427 0x18b60de816f1281 0xa7446a817108b9)))) (q (q (q (w 0xb8c4c085c10c5a 0x5bc22e462d8456 0x22de14e81bd1482 0x5c1c789c30dc1) (w 0x9fc60b8b2f037e 0x83c109862d116e 0x8740bf87b51216 0x84e0f182290456)) (q (w 0x60e39281830e4d 0x18b600b838f0f95 0x30f417d84e10306 0x1a40d5817f0f6a) (w 0x5fc3da865313a6 0xdc400e80fe80d3 0xecc17880e501c6 0x6f4520816f08c2))) (q (q (w 0xbee5da871e8307 0x23540b8817d08b9 0x26ac1e68183053a 0x5fc10980691866) (w 0x8ac10e890b041e 0x286c46b406983c6 0x1cac3d2838f002e 0x87403487750f56)) (q (w 0x274c0bf87b503c6 0x5c33a4069841e 0x1a628a80688307 0x1ce40df862d0d91) (w 0x19ba0f1c9d3165e 0xd4c04380e3015a 0x1b244c686410be2 0x16bc39c81bf1622)))))) (q (q (q (q (q (w 0x19ba107c21d0452 0x83c14d826d04d2 0x83e4f28a2115a6 0x78c109c49f17c1) (w 0x87411481b90767 0x83c4f2829b053a 0x104031462d80d2 0x39c07183210ca7)) (q (w 0x24ac4f98353010e 0x1b2459780170426 0x27940bf81bf1622 0xf02109c29f02ea) (w 0xbfc365875b0672 0xddc1bc8031059a 0x1b1c2ab8a7f0662 0x194441981010a3e))) (q (q (w 0x1f1c40e83510c82 0x19d41f68017073e 0x21c0498a7d077e 0x86a018c38f09c2) (w 0x24aa090c1ef0242 0x1e1c1c78017181a 0x21c17180310e5e 0xc634582610242)) (q (w 0x48604b832101cd 0xc410dc49f0cf5 0x2b0433e89d302fe 0x83c31681210426) (w 0x2b04344403180d2 0xa7c0ba80310b5e 0xc6316806913ca 0x13841c781830f95)))) (q (q (q (w 0x5c30988d68307 0x1a2c0c1872f071e 0x274c0f1889502fa 0x19ec44a8be08427) (w 0x84e4b08213093e 0x84c2d788950d11 0x279410e8229052a 0xc43168069041e)) (q (w 0xd8c4ff80628063 0xf341f689ab073e 0x171c08042138b1a 0xeda14ac5f5069a) (w 0x40406080e5008a 0xb361f6839f06b2 0xb3417fc3c71331 0x84c14582950652))) (q (q (w 0xa6c14f812102ea 0x22ca109c59502fe 0x6e414e817d0a2a 0x84c10e82290766) (w 0x1a44f2820f0062 0x235c4e189e28063 0xf6461283ec80d3 0x270c1c7869e841f)) (q (w 0xbc14d821d0d5e 0x30ca109c0310d5a 0x19541df82959356 0x1ab410982610d5e) (w 0x6fa109c031005e 0x1aaa166c26b04d2 0x2ac2109c0310426 0x2f7c109434d84da))))) (q (q (q (q (w 0x197c1e2421382fe 0xc414743b38206 0x2f1a1dbc21313ca 0xc414d829d0452) (w 0xc628583b70426 0x109419181871185 0x1ca43928bb50e3a 0x14543da871f0e5a)) (q (w 0x61e14d826f02fe 0x29fc109c2b90ef9 0x194c07143b786f2 0xc6c60243c181ce) (w 0xe3c1f887991842 0x30b22e3c3b7070e 0xf0404385c700ae 0x26ac2b183b30cf6))) (q (q (w 0x1454141817f1866 0x171e14d826f0242 0x16543fd80c101f9 0x200c2e386138796) (w 0x20742c18833104e 0x1ed40c380170a86 0x9bc090817f0a2a 0x1d920c3c0310536)) (q (w 0x68c50087c70352 0x1cac00b87b5053e 0x9bc28a87a51436 0x4840c386130536) (w 0xc414d826f02fe 0x158c26b84a8830f 0x239c3bf41a988ce 0x1fa41c782150fd6)))) (q (q (q (w 0x5fc589818d12f6 0x1aa40d483b3005e 0x18a441988270d3e 0x28043e3881d0b06) (w 0xbc0bf85150f6a 0x8561e582948353 0x61c10a81a90d55 0xa6c137829f0346)) (q (w 0xa04141866f0062 0x61e01886f30536 0x11f40b988970459 0x15a20d4c2390c46) (w 0x2a4a10ac3ed1246 0x13fc0bf81bd090a 0x8ac14e821507ae 0xa5601886f3030e))) (q (q (w 0xa041d9c2830cdd 0x1bcc0c3822b052a 0xf7c33741878062 0x279449e8215052b) (w 0x24f44f283b30de6 0x142c01886f3030e 0x61e1918c048063 0x1a2a2e3c3230fbd)) (q (w 0xc8c300420f841e 0x184e19887488c03 0x24ca311cb59165d 0xe3c33e462d82fa) (w 0xa740b78b948ca7 0x1b2e379826f16ca 0x3da018c5110061 0x56c45c47b583ae))))))))) (q (q (q (q (q (q (q (q (w 0x1e5424d87628fbf 0x56c59947b18f62 0x235c0348a1a912f 0x1dbe1c7876e80d3) (w 0x1f7e3ef81af112d 0x22de135815b1265 0x195c3df866317d1 0x222c234838f0aae)) (q (w 0x2f7436487390dc2 0xcf4130826904d6 0x9a41358a108aaf 0x155c16648b98dca) (w 0x123c4454557916e 0x874114829103c6 0xba0f1c1af0366 0xd451382e315a6))) (q (q (w 0x1fca45bc99f0062 0x213c44586c9071e 0x8a4108829117ba 0x68c14d87df043a) (w 0x155c108c1af0366 0xc448588b70366 0x30ac01742918a2a 0x14541084557806a)) (q (w 0xa44136829b0aae 0x231404042118062 0x84414e829f04d6 0x2c5460340818062) (w 0x8463208629084a 0x2134317863d10a1 0x109433186430c92 0x1ca43928bb509c2)))) (q (q (q (w 0x15fc38f872f0e56 0x1f1c1084291802e 0x98414889d30d0e 0x14540f1829b0346) (w 0x1a0c04080310dca 0x1a2c32985150f62 0x1ce400b8b0e8423 0x2cbc407888b037e)) (q (w 0xa6c108827b182e 0x6bc0d989d303c6 0xc404086e50a2a 0x1cbc0c1872a83c7) (w 0x274c00b857f0e3e 0x1ec403489388307 0x274c1c78b0880d3 0x1efc2478c188423))) (q (q (w 0x84432886570f8e 0x1a41c383ed077e 0x1a6130818313a6 0x1e5c3b787b11385) (w 0x1a60c180690f36 0x1a2a0c1c22b1659 0x1b940c1827f00d2 0xa7445f80310102)) (q (w 0x14540f1829f043a 0x20645c889080d3 0x6dc0c1c8bf1659 0x4d2040c9e50102) (w 0xa74372817d02e2 0x1a404081b91442 0x5c34b40698062 0x78e2478c0a826b))))) (q (q (q (q (w 0x1a2108c27f1091 0x14dc3d740698a22 0x6ac3ca42918f56 0x18f65ac829c8aaf) (w 0xa62321c32b07e1 0x171a32bc27f035e 0xd141da45c78356 0x190e4ce86428cc7)) (q (w 0x1d7a38fc2291581 0x145c0344739892e 0xa6c11581a880d3 0x1a4137829d0236) (w 0x1bcc5ca411b8a22 0x1b2c13781d10432 0x1a4137811b03a2 0x1b9428b80308237))) (q (q (w 0x4f412340318236 0xb3c0cd41a984c2 0xb3e4de869683a3 0x1b2e59785430b5d) (w 0xa6a3efc5430e51 0x1b2c0f1821d0766 0x2cac2888b2f002e 0x2fa41c7884b0de6)) (q (w 0x2cac44586c9037e 0x46c03486f31096 0xa541f6411b8062 0x46e28b811a852b) (w 0xc40bf8ad50101 0x852018c0690236 0x15aa034c3df0506 0xa0c1f7829d07f6)))) (q (q (q (w 0x1454018411b87be 0x85659e8b0a8063 0x24ca08bc1171785 0x151439b43b381ea) (w 0x1fce05689f68d97 0x28ba407c0bb16dd 0x14fc3a0484982ba 0x152439b484d8e7a)) (q (w 0x221439948518e32 0x1e02442c73d0e6e 0x181a448c7290a92 0x1d9245bc0bb017e) (w 0x125439e48b98572 0xcd40c448c58e76 0x1d043e8873c8313 0x22e43cb48e78e76))) (q (q (w 0xac23cbca7f06f2 0x6d408b48b9930e 0x245c0b88218822f 0x158c1e7491d97d6) (w 0x7c60f88ab4879f 0x1e4a491cb410e65 0x14f45dc47398e72 0x126c3b049398906)) (q (w 0x1a9a39cc739092a 0x1da24bdc6a5092a 0x2f9c35049878a7a 0x278e05789b4937b) (w 0x145c415809701c6 0xf943af4a119046 0x11ec3054a278efa 0xf943b14a2f8556)))))) (q (q (q (q (q (w 0xf945834a7d8f02 0x145c5084ab1929e 0x2ad61e6866a9423 0x20aa569caff0779) (w 0x5f41ae4ad58a2e 0xcfc1888487020e 0x27521aec3cb1396 0x129431488c1115e)) (q (w 0x121e2be857308d2 0xed4464832d15dd 0x121c25282e50c52 0x15f42b9842509c2) (w 0x121e35586a708d2 0x22be3bb83e70ecd 0x2b52460c59515a9 0x284446089a515ba))) (q (q (w 0x2b740228ad295bb 0x284446089a50182 0x230628b8ad50a22 0x230646085171045) (w 0x97a4d2c9cd0971 0xb641624217842e 0x1c741f2872085b3 0x1e1c1f287689423)) (q (w 0xd1e1a3892695a7 0x1bae37583e50ddd 0x1bbe4e582f10769 0xe644bb8309137d) (w 0x1a5256ac3ed124f 0x18fc1da4add9182 0x19044648aef065a 0x29e435784e10a46)))) (q (q (q (w 0x25dc1cb83870ae6 0xf4435683eb044e 0x1aac3538add1056 0x28a44e543d18d4a) (w 0xc444fc835c8c7f 0x21c10e8bc086bb 0x1aa4522864493f3 0xfac1e8838706fa)) (q (w 0x1a9428486ad0d56 0xf46353882b0a26 0x121c19f89990d51 0x1ab41e8831b0c7e) (w 0x20ac28986a50a12 0x26fc1be8a0487a3 0xd72243c50912ee 0x18fc19f835d9332))) (q (q (w 0xf44357848707d6 0x283a1e8c82b0a12 0x121e1f6897706fa 0xf464de882b07a2) (w 0xf42322c39907d9 0x1a7a1e8c82b0a1e 0x2ad41e8482b811a 0x1f263e48bc087a3)) (q (w 0x26f2514c39707e1 0x15cc46f43d187a2 0x15c2e348df8af2 0x1e8437d872d0f4e) (w 0x27da2e3c7670f5e 0x2a40fc46fb8186 0x25dc1a28a0e937b 0x1dfa522c3951496))))) (q (q (q (q (w 0x25da55ac76107ca 0x25b61f7896d1312 0x38a4c4ca9704bd 0x25b41f84a97966a) (w 0xabc1a089ca92db 0x208c4ba83ee95bb 0xf9c3b44aef92da 0xfbc552868a95ff)) (q (w 0x2c2604c8384960f 0x2c221d9c0ff0765 0xf441a789950582 0xb064118397055a) (w 0xf963b283e50f05 0x28a65778a291045 0x1de21d9c0f90765 0xf9c3b24aff95fe))) (q (q (w 0x11645394b098eea 0x1bee37d83d088b3 0x2bbc4d583cd1369 0x1c124b6c96d1452) (w 0x1c1e460870707ce 0xf42514caa51041 0x2a5c1c24a738b56 0x2a5e4b683e907a2)) (q (w 0x230402e8b6914e5 0x11143754aef87a2 0x21c04a82c115de 0xca416a8a7d152e) (w 0x143c2898a271452 0x2ad441183d11326 0x14244b688c11336 0xe1c46342c19046)))) (q (q (q (w 0x89c05983ed14fa 0x266c411896d0636 0x231e56989931182 0xf4404a80991329) (w 0x2b5446349959046 0x25b42878513144e 0x19141608ab51046 0x1fc2160c2c11046)) (q (w 0x39a3f8c96d0636 0x1bd2463c9a3013a 0x25d40594ab58a0a 0x35a587c96d0652) (w 0xdf431f40d7815e 0x2d661e6868686fb 0xfb2587c2c1161e 0x25b4587837d86fa))) (q (q (w 0x1fec1604b0f8582 0x30453986f896cb 0x1e7c46c85e1088a 0x143c46087130f56) (w 0x111616083d115b2 0x29ce14f8b190539 0x1c3c39387c911e1 0x15cc53981a30c56)) (q (w 0x12844b6831b1182 0x11446748f189c2 0xf4406188e1077a 0x1c3a470c2c10742) (w 0xc6c47882270c56 0x29cc0d183bf12da 0x18ae46082c1079a 0x18ac2e38aef0c0d))))))) (q (q (q (q (q (q (w 0x2641c1844511c2 0x25d416a8a97010e 0x2b6458784a112da 0x144c16083d10b3e) (w 0xb044b6837d0a1e 0x1bf457788168707 0xb5454b87f10132 0x1c5c287896d12ea)) (q (w 0x2b64289879b1182 0x1e6c1fa837d07a2 0xe0c3d787a30f5a 0xb044b6850f0a26) (w 0x249c1ae437d961e 0xf2c31f8345067e 0x1424160896d06fa 0xb041e689b5068b))) (q (q (w 0xdb61b6871c86bb 0xb041e889e316c9 0x2a72160c34506ba 0xc24503434582e2) (w 0x17042008a1886bb 0x167c4108aa50652 0x25b418382c11046 0xe0e04c8b7486fb)) (q (w 0x1d7c21287c112b1 0xf9c113838f1366 0x1c1c00988af1332 0x15f42b9850f0a1a) (w 0x11164b6831b1182 0x2a5c22e83830d61 0xb041e88ad90802 0xf9c113836c8707)))) (q (q (q (w 0x2bfc00988af1612 0xe0a1b6c8c10e0e 0x25d44cc82d50b82 0x11141b683c712da) (w 0xf342cf8a730346 0xdf6460837d078e 0x208a1c1c50f1045 0x14244da43c78a12)) (q (w 0xdf61be83c7079a 0x38c4ec80a5120d 0x2f04263808707e6 0x190406c859d1192) (w 0xe1c1ca85230c96 0xf9455881c907da 0x15cc4c982270706 0xb044b683d10af2))) (q (q (w 0x23044cd882306fa 0xdf441186451422 0xf4405787fa87cb 0x15e62878445936a) (w 0xdb22cfc37d07ca 0xdf41f282c1090e 0x1914222436d8b3e 0xdb61b683e506fa)) (q (w 0x2c0c04e87ed08b1 0x394281801d0a1e 0x30c46086fb01c6 0xfb21bec2c107a2) (w 0xee41dd83410faa 0xf441c180c306fa 0x3921bec36d12da 0x28a21f2c90f1222))))) (q (q (q (q (w 0x237c2128a7d0652 0x10045138a1908ce 0x25b41df83070a26 0x266c11388230582) (w 0x26540e344459182 0x57c42081ab031a 0x192c53e86eb027a 0x2664184886908c2)) (q (w 0xe544bb87d50a46 0x15f42c08573070e 0x208c16083d112da 0x2ac422283ed1562) (w 0x2b4c4cd8993044e 0x71e1be836d1182 0x298412f815f01e9 0x97a222c2c11182))) (q (q (w 0x1114004807512a2 0x1bec07180e5003a 0x111616083d10186 0x71e1b6837d038e) (w 0x11141e3437d8a0a 0x71e1b681c706fa 0x25b21b6cb670535 0x26521bec1c715aa)) (q (w 0x100416a8a9707ca 0xf441c1837d103e 0x208c16081c712da 0xe0c1e585788707) (w 0xf2c1be43c7838e 0xdf61c183c7038e 0x1c745e0886d126d 0x89c1f3808d04c2)))) (q (q (q (w 0xd8445780131382 0xac44be80a50186 0x29b44d583ed0ff6 0x23041be87071612) (w 0xb041c183cb07a2 0x1a2a0e3c3c7038e 0x257c38042c18b0a 0x16242c287a886fb)) (q (w 0x1da45c687868707 0x12443ce43c78f46 0x21d425c43d18832 0x16142c387a687cf) (w 0x116613d8c26888b 0x19aa243ca2d12b5 0x9044ad4573954a 0x180c328844f171a))) (q (q (w 0x2ec43f087c70c4a 0x71c2348587002e 0x121e243881a8483 0x1cf22bcc8051549) (w 0x6422bec733092e 0x16060e381130b6e 0x167e399849b0e75 0xc1e183830d12e5)) (q (w 0x9022dbc837096d 0xf443b0424185d2 0x1d410643d18832 0x10660b88160841b) (w 0x1aa22e3c5870e7d 0xe0c3d7462b96fe 0x19160d98a308c7f 0xa6a375c4690465)))))) (q (q (q (q (q (w 0xba44ea46fb83da 0x1c1e441873e8dfb 0x1e723e0c47514ad 0x1aa23f8c7a10b12) (w 0x1a2a40dc6ad0b12 0x208e34388218b12 0x207a41bc1b70539 0x22043a24869872e)) (q (w 0x1116222863e90db 0x113231fc26d0fe5 0xf443b4876110ae 0x2d405886c490af) (w 0x171e2e3874490eb 0x258c19180570b75 0x71c2f545bb8e7e 0x22065d186a68bd7))) (q (q (w 0xe9a139c2731671 0x71c2a282e91652 0x22be4a787669107 0x23063b384970f41) (w 0xeaa1bac1c706e9 0x71c1d443ab838e 0xe9e0e383a68753 0xdea1bcc1c706f1)) (q (w 0x71c1bb437b838e 0xeb60e383ac86ef 0xc5a18ac1c70629 0x71c1894317838e) (w 0xc660e383188627 0xda246fc1c71385 0x71c32d4369838e 0x1f1e0e387c68cb7)))) (q (q (q (w 0x16923e5c1c70f95 0x71c40e45a5838e 0x23860e389e8903b 0x160a3f0c1c70fc1) (w 0x71c48f4583838e 0x241e0e389f491e3 0xd248fc1c71255 0x71c5124035838e)) (q (w 0x1f460e387d09257 0x1f4a3dec1c70f79 0x71c40447d3838e 0x19860e386609013) (w 0x1952372c1c70dc9 0x71c4f54655838e 0x25460e38be4929f 0x23ea4a2c1c71289))) (q (q (w 0x71c57a48fb838e 0x17260e385c892b3 0x60231ac1c70c69 0x71c27d4181838e) (w 0xcc60e3833089f7 0x78a416c1c71059 0x71c60841e3838e 0x19760e3865c92b7)) (q (w 0x2021dbc1c7076d 0x71c46b4081838e 0x184e0e3861291af 0x239a018c1c70061) (w 0x71c44248e7838e 0x1e5e0e38796910b 0x1f820e3c1c70b61 0x15443945b18c06))))) (q (q (q (q (w 0x80418c831d00a2 0x16ba028c2b905d2 0x1565f7889508b2 0xde218ec7410d12) (w 0x20ac34a496d93e6 0x15d44ee83769057 0x1ff608987fc9327 0xde24cac1bb0e89)) (q (w 0x15c404681131086 0x141418e48438aea 0x4cc4e684bc863b 0x2e6c4ba499b8206) (w 0x26d6071866a9367 0x15c42149c380f2 0x276625983f09087 0xfc42b084b30a69))) (q (q (w 0x12fc14d829f1846 0x25d461149dd863a 0x48a4eec9dd073a 0x20144ba49e3803e) (w 0x27764ee852f1846 0x2862421c2b91085 0x2cb24f4c327095a 0x6724f5c231045e)) (q (w 0x1dc24fac19b158a 0x18ca3b8c2e917f2 0x161c37040cb8196 0x8c411786339116) (w 0x26404a85e09423 0x2022512cb0b01ce 0xfc2513c2e9028e 0xbc457d4a298386)))) (q (q (q (w 0xbc650089d311c6 0x1f1c3e58651155d 0x5c37c8493145b 0x16bc39581250366) (w 0xa7c130827f04da 0x1b643a98ac10536 0x49400b8a2c94af 0x9ec13682350e56)) (q (w 0x89c36c875304c2 0xeaa516c7ab0e26 0x1f842f586030bba 0x2943958011002e) (w 0x1d9407284570bc2 0x28f41878b3d042a 0x1e34516829d132e 0x89c52b87830db2))) (q (q (w 0xf3414b80310e26 0x12841c18aa5058e 0x20a43d583df0f5a 0x85635583ef077e) (w 0x8541c1c4910ec9 0xe1c1f786930eea 0x116432285ae842b 0xb6c61943ab8422)) (q (w 0xc2c4de85e08f07 0x25dc1ca805d00be 0x1aac1d58783144a 0x1e0e10a85ad0942) (w 0x280438985c911b1 0x162405680af0062 0x13c18587ab03f2 0x28944bb83950732)))))))) (q (q (q (q (q (q (q (w 0x6ac10a85ad0d56 0x1eb24dec7830df2 0x12a43fa8467135a 0x1f1c3e581e90c52) (w 0x89c0578a010cb6 0x27fc4a187131596 0x16241a883630062 0x1d4c3d5899f073e)) (q (w 0xc6c1c386ab0db2 0xe0c10a82db0b5a 0x1dd43c186f90356 0x11843cf41e9937a) (w 0x98413f823d02c2 0x2b4042872b16c2 0x28e40fc80a50152 0xe6c18083090616))) (q (q (w 0x16b4355845912fa 0x1e0c37c81ab042a 0x5c4a1872a8707 0xe0c1cf81e906c6) (w 0x8542d682db137a 0x30a410441e98d56 0x196c2d284fb01b2 0x8560468017093e)) (q (w 0x85401a805f033d 0xa7c389821d025e 0x17840dd89e50b0a 0x5c2d787ad052e) (w 0xa0c05280a9015e 0x2b2c395826104f6 0x27fc4a1803d0eca 0xbdc3ba899f06c6)))) (q (q (q (w 0x22543a9878d0166 0x7a43d280550f56 0x6ec0e142158d56 0x156c0b5842e85b7) (w 0x2104328818d031e 0x17242d287c711ae 0x1e343b28a39093e 0x119c14985850db2)) (q (w 0x68c0db86f9096a 0xb6c2d781e5117e 0x16140188713044e 0x1eb414b82c705c2) (w 0xfa41ef8aa5079a 0x22543d58215077e 0xe1c0f487a500aa 0xb9409e846080ab))) (q (q (w 0x6ac51c8315031a 0x1dd20b5c7650922 0x286c2048513131a 0x1d4c2548b15085a) (w 0x161c55282c70db2 0x1eac24883df0f5a 0xa741308acc83d3 0x89c0f481a3035a)) (q (w 0xeac3d580310e26 0x121c3cf816b006a 0x210431486410ca2 0x1f842d287c7100e) (w 0xa5c1df86d90ea6 0x161c55282c7079a 0x1d9424883df0f5a 0x6b6285803082d7))))) (q (q (q (q (w 0x5ac00b872b0052 0x1eb42e087a50b0e 0xfc41ef85790636 0x156344805507da) (w 0x2a6a0b5c05d13f5 0x28241f741e9817e 0x11a43e3831b0ca2 0x223a10ac48d11f6)) (q (w 0x1543a042db8012 0xe0e0a3890680ab 0xc521d5c30105e5 0x233a1c6c3ad071a) (w 0x2632217c0c500ee 0x16be1a984e1106a 0x5c38c80930051 0x24bc00540938d32))) (q (q (w 0x1c622f0c159169e 0x85a36cc0170052 0x1c6443280e50086 0x24c04b8819002e) (w 0x24e08e86990db2 0x1c6404980ad0ced 0x2062049c699002e 0x17aa36cc099012a)) (q (w 0xde22f5c541066a 0x10d445c46f98b36 0xaac15783270d66 0x1dd611089008ea7) (w 0x15a23c1c3350759 0x52c439479f83e6 0xc9c41486768f57 0x1eb62e3886d12fa)))) (q (q (q (w 0xfc2447c30305e5 0x21c08e48b98f5a 0x20cc1d4837b014a 0xcd42f285e70bfe) (w 0x1cec39b82b9180a 0x15bc1df850712ea 0x1ccc39a886d063a 0x4762e383290636)) (q (w 0x13c45c87ad07da 0x26364ba83ec9287 0x171c45c83290f5a 0x4ec074866a937b) (w 0x56c097812305ce 0x187401a819d033e 0x12c408e85350a16 0xd944858a1913d2))) (q (q (w 0x15d42838aa512ea 0x1eb4436831d097e 0x22e44cc8329064e 0x1eb41f689430b8e) (w 0x2c00389f0823b 0x17fc50683a68247 0xcd41748b630bca 0xc742b789bd0e6e)) (q (w 0x1cd43d6886d0b8e 0x1cf445c831b0e66 0x141c39d411d823a 0x21b408e82b906cb) (w 0x21b428487330e6a 0xcd426e8740823b 0x2941d445c7865a 0x2d1437a47ad8bfe)))))) (q (q (q (q (q (w 0x22e60e4872890db 0x18da4a1c39d0e0d 0x15c42b781130392 0x26b444446378aea) (w 0xca4250811d0a96 0x2ce414286769113 0x196415984210232 0x1cd408e8571066a)) (q (w 0x47425f84030ad2 0xa161f4831b070e 0x1e414480091595 0x14343a0428983ba) (w 0x25dc2568481050a 0x272c39b82e906c2 0x1ccc1f482f706b2 0x222408e84750e7a))) (q (q (w 0x17434c4285864e 0x6740cd801f01e6 0x144414481db049e 0x120426e856903e2) (w 0xd641b183610962 0xffc19383e905ee 0x4744448475050a 0x1d042d087348cb3)) (q (w 0x1cdc142873b0cb2 0xbdc4bb83591396 0x119c23a87330e7a 0xfa41c3811d1112) (w 0x21141a94285864e 0x1c0430e808d062a 0x168439d85150e86 0x15d4142803508ce)))) (q (q (q (w 0x1ccc174831b0e6a 0xc9c08e8a5d0e7a 0x1cdc4df8571070e 0xe541cd8a5d1396) (w 0x1d0419383e9023a 0xca4443811c850b 0xd6414246598942 0x197c55642858cb2)) (q (w 0x38c415465989ba 0x179c4198379010e 0xa2415c820104a2 0xe1c28685110e76) (w 0x196408e81f10e66 0x272c2b484810e6e 0xd8c50f87350e7a 0x25dc52e836106b2))) (q (q (w 0xa1425f831d05ee 0x47418d83e9064e 0xa260468700850b 0xfba32fc2850be9) (w 0xf2c2cc488787b6 0x26fc1df83a69113 0xcd42f984670bfe 0x1cdc17481670b42)) (q (w 0x25dc39d87351112 0x1ccc1c3811d0ade 0xf6c53c41678e7a 0x36410487008b43) (w 0xdf41448a7f0bf6 0x108439b85150216 0xb8416b87351112 0x59c15889770806))))) (q (q (q (q (w 0x4742ba85a114ba 0x59e3a0865f070e 0x59c14286c10239 0x197e0e4899282cf) (w 0x59a4c9c28507dd 0x29a42e349bd8a1a 0xa241bc8a850bf6 0x15bc288870106fa)) (q (w 0x171e39a87370aea 0xae42e3855d0969 0xba44de83ff0e76 0xb8439b873d0e6a) (w 0x207c1e5886914ce 0xc743998993077e 0x4741428167097e 0xf6c2fc4167870e))) (q (q (w 0x250c383839b0562 0x2572142c11d02ce 0xfbc18d8315009e 0xe6c15883db0ae2) (w 0x4740b389430e0e 0x200c2ff83ad014a 0x15bc1bb85f70be6 0xa143a08335070e)) (q (w 0x1c1c1cc873505d2 0x13c60a43ff82ce 0x1a641b286651362 0xa143a083ff010e) (w 0x1c1c1cc8735070e 0x1f0a142c2e902ce 0xe6c4a182b107b6 0xe6408e82850e6e)))) (q (q (q (w 0xf6c2fc81670e0e 0x250c383839b0562 0x1592142c11d02ce 0x4741ed847b0a4e) (w 0x250c383839b0562 0x59c39982850e7a 0xa161ef867682cf 0x59c1f6411d823a)) (q (w 0xb7429a411d823a 0xd961df8b8c82cf 0x24c21ffc3df07d9 0x12c5c04527900a) (w 0x251c40f404b8012 0x1bfa2aec3eb0aba 0x171e53b87250b92 0xdea2fcc3350751))) (q (q (w 0x11d45cb4665866a 0x116c1808a188e0f 0x131c31c881c9263 0x25764f0879a9287) (w 0x1da24c9c62f0b05 0x27cc1bd49b18b0e 0x1dc63b88314937b 0xa7a4dfcaf311c1)) (q (w 0x56c0db8b331416 0x16f62de858293c3 0x27a60568aa108ad 0xc4364858906ad) (w 0x2e6411583578eee 0x4c38f829d0536 0x19f439a869f13d2 0x305c11583208d93))))))) (q (q (q (w 0x4c57e80e70d92 0x1cd433e869f13d2 0x161c0d643218006 0x1dcc33e82830ef2) (w 0xd5a364c96113ca 0xa6c5cc822b0452 0x972115c6c9053a 0x234c33e869f015a)) (q (w 0x4cc1158013045e 0x265a1abc29d0536 0x2721abc3570456 0x1bb434f80e3061e) (w 0x4c19083570cfa 0x9b433e43218456 0x1cd411580130642 0x8ae136825c8027))) (q (q (w 0x54413581af1665 0xd5e31285828643 0x11a42c387c713d9 0x278c0cd46c98a72) (w 0x3644b246ed833a 0x30c41249619082 0x278e03e81e092cb 0x5bc0bc8b8710d9)) (w 0x13db 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,15089733908562725388294),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,1053922586415644778),(9,1753174),(10,11585037196439035723823),(11,516155),(13,130868802688602808906743815),(19,119309226336310),(20,12550848575),(22,108203104102101054196080678),(23,1294399),(24,136352395354240),(25,136905641132217),(26,11677450286),(30,8117486230121823314068),(31,7121294495597609738408),(37,73147502307052189104947339),(40,454635521261788703245645616220853414461474),(42,1982578),(52,9335169527058481447069),(55,8117522258919379148940),(63,103366643605651),(64,1085473625350701102),(68,139104060121269),(73,1572927),(77,139104932995265),(83,9335137971074227364009),(89,16175038679),(91,15975159621249294188566),(100,6973675491067398676618),(101,65893357062023359596052636),(107,8117553784115361456268),(108,3547447),(111,4505254168279410255556399132841752717999538210),(121,91819019944070),(122,94018043199622),(123,98416089710726),(124,124804368777350),(125,14905419600110310195234),(126,92918531571846),(127,95117554827398),(128,99515601338502),(132,37783396502000237560561704),(139,1085468127255666827),(141,139103925969053),(142,1572993),(144,6973707030560253403271),(145,810744151738220686),(147,139104396075209),(149,1139542662825058485),(154,12483543103),(157,96768768532615),(160,2170465435547780508135207559380998),(164,1135043456143368307),(166,2150183021712667094620374800023562),(167,2150098843603310626698781677142022),(176,837765199746654367),(177,1053937981860438154),(178,1053944578930204810),(179,9187577545777718304952),(181,8892118868581959327883),(182,111225898279992691584794671),(185,130304208887976),(192,34088149114895),(193,869291496851210408),(195,12322934004626561294350),(196,916112505551912728359462428722),(201,1040428282691043463),(211,1139543212648169648),(212,11585406552635603378226),(214,12953510016),(223,1116991675178483832),(225,1085489020795486384),(226,1053958323832209555),(227,21270122686145945190466385291262689327),(230,111830139842387969061904471),(232,8633913992795529773222),(238,837769598330101906),(239,1089973376620331187),(240,1089971177462849682),(241,316949526759176625790363615288),(244,1058448728715944075),(248,139102986346675),(252,8117522242974917017740),(256,100949254004974105169363023),(262,102266997989527),(263,1117009818193854584),(264,106114617548957),(265,8486484108109022879815),(266,316950433490434827106942156848),(267,842273747041992855),(268,9335169527061702738093),(269,10469892143),(272,1085495617529675945),(274,95667646226570),(277,869297543829495962),(278,1139516821147631786),(281,109411771653779054783848495),(283,136351858475181),(284,9335169527061367193780),(286,32340979549718945017839630),(287,9150666030585996558510),(288,2535603291982257605525715854942267),(291,11585104750433446281258),(292,11585104750433446281242),(293,11585104750433446215706),(294,131957100691567),(305,138554170359931),(313,9334917296341887844520),(315,76473487157030168680571050),(322,16980353216),(324,105565330792471),(326,9298023808193931870364),(327,106115557032094),(328,1135043461780562040),(330,1139529465061540008),(331,138554707230843),(340,14942313105852063088706),(347,1121529362820833482),(352,136349911883901),(358,9150454359204419666040),(359,133053390504059),(360,111829918476953285426864178),(361,1053944579802652841),(364,128108541304966),(365,96768768565387),(367,128657558593683),(369,138553096478876),(371,981886983818403975),(376,8929061888627825533051),(378,73148646149317537614151818),(379,16175038676),(381,1117010367815032890),(383,132505984000209),(387,9150670554528803823816),(391,869294244556415123),(392,9335169527061367455956),(393,12322920481182758551622),(394,12322920481182758551566),(395,12322920481182758518798),(396,12322920480632667160590),(398,16712081522),(399,1135039612953878729),(400,106115422871725),(408,188022327369750),(414,138554707361915),(418,569509546642366776855586250911),(419,990912328974688403),(422,986394433816969373),(425,12618117945200271351830),(426,108202661326189092844003375),(427,1634877041667850302),(430,9335174031209676808397),(434,12766142253354638237722),(435,6936786505969716838540),(436,316949526353118546747019640854),(438,1121502422705209479),(439,747749033136291575730863915022),(440,100615985512595),(442,1540279456911474758),(443,1540279456911474710),(444,1540279456911376406),(445,1540278906820018198),(446,136352328237113),(447,1139544862318485724),(449,316949526353321210379183185946),(452,122408203798455938494070850),(454,2474726345960234597974350420459534),(465,1121502422302629942),(466,16308748399),(467,12765696388745191374922),(468,12765696388745191374874),(469,119860794843274),(470,12765696388194831515674),(473,9298240006262598221958),(475,846820508149126327687409426454),(480,95668183154822),(482,8707921672960638042284),(483,104581381609640741120475162),(487,9335137990317962666160),(488,16108044399),(489,1121528813870096557),(497,302092129818918422061672448022),(498,129207784169611),(499,72846414644858892733243558),(507,194620672491619),(508,194621209395299),(509,130307833077937),(511,16980312221),(512,1859799),(513,16242262243),(516,2535600817311215543840439949131810),(523,8855491099951259574315),(524,851282595832750239),(531,106115422945461),(532,6641602578037235966023),(533,2535600816102142132265419658395682),(535,8634062617628936134794),(536,15435948079),(541,120408268595339),(544,1117024664621293736),(546,138555110064257),(555,102815008792718),(556,136902151151773),(577,1135033558256771143),(578,9335169527061300125869),(579,940945658153299779342303985744),(609,138553096355963),(610,65893320073950822432620682),(614,1121528814205984976),(619,1802321),(630,98967590625448),(637,38690127728651067040546842),(638,9298244509318174482601),(641,136355885326525),(654,4237642504635109554163058745624980222785298480),(659,16980517080),(682,100615985537171),(683,1080990361251618863),(686,9335156015712393953488),(688,134706416558269),(697,14832697502),(700,132505983975581),(702,15705047151),(704,2596450519886259794987226644168718),(705,1909596618937450558),(709,14351864145614343323654),(710,120407194837134),(711,14942159955973048975366),(712,14315123789751604543522),(713,15089887040847405711394),(714,120408805466259),(715,1058442130840871051),(716,73148646153823890047664332),(717,2810167),(718,3547451),(719,15436611695),(720,1139547061408899277),(721,120960977551443),(722,1945625415956414526),(723,133056612221051),(724,3350845),(725,96217939001483),(726,14832836817),(727,316950433453550337364362461206),(728,1562819447629922366),(731,1085497265521819817),(733,4868253712541171467555047381262374),(734,316949526353325740368700358698),(736,1135039063399211201),(739,50183103494236468530076297548616032270),(740,38690127697123120131727374),(741,9335169524304802873450),(744,16107036719),(745,80273610948675),(746,98967590600862),(747,1035908187906162790),(748,869298644146520118),(749,103914385932346),(750,2028466291749516073564784185065478),(751,15052993570294320398402),(752,6899893027717902352523),(753,3023183),(756,9150242661980829327447),(757,316947410733069348378386087962),(759,1080944184179867760),(760,3383639),(762,1745104),(764,104576584920183949532782618),(766,9150454357005060931752),(767,3416411),(768,316946806048848149575624949774),(769,3514715),(770,132504104665263),(771,1116972981198831736),(772,1058466323049701515),(773,139104597409992),(776,869297544366366874),(777,188030850195478),(778,7084373970457250087050),(781,38689574245281106435366974),(782,12885286927),(783,279807093823638639889791451178),(784,32644945066125572801159182),(785,7121294495048122302522),(786,3481963),(789,1080992564033593453),(790,76171182140359338062487722),(791,3481969),(792,837771247731761298),(793,9298239976027773534337),(794,255041945181199821217651351566),(795,21436154476303134535663187721095340074),(796,3449203),(798,869296994476466234),(799,106115422740637),(801,16107897032),(802,136902151102633),(803,2040035),(806,9150454358654328373421),(807,8892375600151817486536),(809,117658214146137),(810,37783396492997435882717244),(811,869295894897729693),(812,74962403921718345767469234),(813,316949526759163106193643593778),(814,316949526463988188213760475183),(815,2616715591679679256470698315931670),(816,316950433490448339558178979902),(817,1094495670428688586),(818,12618090910408099020822),(819,12953452601),(820,98968060395688),(823,98967590600860),(840,120411087610010),(841,121510599254173),(856,9298240006267967611082),(857,1085496718383546573),(859,819735405792378934),(861,837749804301860922),(863,12953518129),(864,16980582608),(866,80273610948686),(867,1693423836756484184),(868,37783212016549500539093052),(869,119859653337195),(870,981864992377716826),(872,2454431560583041301546289728946210),(873,963870386486984850),(875,1053937981860438171),(876,968379483672469642),(877,8633918497494601515146),(879,8929215044004330766538),(880,1135006073687965820),(882,12483674158),(885,896306371543924372040243961903),(886,8486322025807343861928),(887,990912328639283339),(888,1139539913509396685),(889,139101174423733),(890,8929070911221921120426),(891,8929287110395535507660),(892,1400667868462891030),(893,106115490029747),(894,109412398870107956041179215),(899,1139543212648104124),(911,106115154485405),(924,15705358447),(937,9335169526511544410281),(951,1035945570160394329),(952,6774904233079173809317752112537614),(954,9335137998014074421417),(961,104576584920183399508426778),(971,103372086837060417840930838),(975,1139544860908789941),(981,145657470238023674397888280710453490106374),(982,15385282682492392530002),(984,16108011631),(985,8670987639222433071242),(986,842273747645841542),(987,3383655),(988,2548015),(989,2941231),(990,316949526574718196101484789822),(991,3449209),(992,1139543212648112304),(993,8929215044004532109524),(994,1135039059975954544),(995,1860057023036375102),(996,13909362977973501091862),(997,316949526759190140437536423992),(998,8486322025257252348046),(999,3481959),(1000,38689869460746876463071270),(1001,36876702132791713634910270),(1002,119311240405195),(1003,139104060407925),(1004,1058448728514674830),(1005,747749032988717620942231429162),(1006,76473524293741835720483018),(1007,1080966173405634672),(1008,1927611017446932542),(1009,1139531114798727325),(1010,124806650757288),(1011,128657491705979),(1012,9150639005139001606187),(1013,11142315338119512449038),(1014,1094477525801844870),(1015,74959267578856266007511130),(1016,1117024664687747178),(1017,103366643671197),(1018,500916415749506919409726149589796422803490),(1019,121508920787034),(1020,1139543212648366288),(1021,14765744282),(1022,272377940512005791109817221134),(1023,102815008710798),(1024,103914453311612),(1025,3481935),(1026,16175005897),(1027,3514703),(1028,198094285300995605387404460046),(1029,3449143),(1030,102266796490815),(1031,842260551895695494),(1032,119859250970747),(1033,3416379),(1034,707150362641645626),(1035,1134987379708313724),(1036,105562915291270),(1037,136355549266049),(1038,1891582220427968574),(1039,16980353224),(1040,136349911883889),(1041,136355549249665),(1042,16980336794),(1043,3481903),(1044,16711811229),(1045,117659959279639),(1046,38689869474234035106930714),(1047,7505115550093248009750285254524978),(1048,3383607),(1049,3449175),(1050,3088727),(1051,132504104698031),(1052,626472622208433566263493066932),(1053,1058449279075868826),(1054,108202919603130170765598758),(1055,1135039062123438192),(1056,3547439),(1057,319419663222502001200085729327),(1058,2810191),(1059,139104597115068),(1060,1058470171944280203),(1061,139101174358189),(1062,133056612008059),(1063,9298028306845622304814),(1064,119859653853307),(1065,14497259677),(1066,16107421807),(1067,896344759624742105435148501034),(1068,1139516821147631770),(1069,986391133402873998),(1070,842260551895662682),(1071,788217356300238987),(1072,842269348257251467),(1073,9335151511563211866284),(1074,864793943463911558),(1075,132504104698025),(1076,139103053750487),(1077,1085473625686343855),(1078,8929070911222122463402),(1079,2028466290842674116885172300431366),(1080,1139540461050364085),(1081,2028466291749516060052333485178886),(1082,842259452384034894),(1083,139104395960529),(1084,2842967),(1085,126454441107527),(1086,138549069357177),(1087,995410427218198640),(1088,1053962170175971403),(1089,272379150803069134022225027086),(1090,104580717454782199753228314),(1091,16980246733),(1092,76473487368719694414119116),(1093,1080962878159519856),(1094,2941271),(1095,121510666264714),(1096,1080983769819603056),(1097,111829881506892948957519927),(1098,132504104575133),(1099,1058449279075877039),(1100,131957100101743),(1101,15436333167),(1102,8486484121853924925523),(1103,8929260079443331440723),(1104,15704768623),(1105,1089990969476702291),(1106,12886327407),(1107,108203325476542386792874022),(1108,626471413208682846405227020459),(1109,1085495067035623600),(1110,1053929181941653603),(1111,1135043461780512846),(1112,842269899086880907),(1113,9150670557827942449320),(1114,9298244509318241558704),(1115,9150427321111833264248),(1116,8855274888140710928435),(1117,105565599522931),(1118,9150679556230366208202),(1119,12953493680),(1120,136355146301551),(1121,1020120927506570785450281861200),(1122,128658297061487),(1123,963870386486886534),(1124,3383667),(1125,9298244509318241452204),(1126,76171219020309195453202601),(1127,1053962723422060682),(1128,8486484158686758821927),(1129,98967926169768),(1130,9298010295746184970396),(1131,316949526759163115541237317688),(1132,14429339750),(1133,886399828804411835974293053487),(1134,102816753819802),(1135,37783396492997435614281784),(1136,1873567821918486590),(1137,133056611958907),(1138,2231218577893545975447024340090894),(1139,599233709660938544266187620390),(1140,2028448957264014187361744988487686),(1141,1139543762806513837),(1142,3416435),(1143,138554170097787),(1144,4722911482202070597687),(1145,8053997654),(1146,9298249016208954138736),(1147,1062978719843696715),(1148,111830250549877308759097394),(1149,4612194984014522073136),(1150,118210050646163),(1151,8633913992245169733770),(1152,1139543212648366292),(1153,76171218835662161023672476),(1154,1139535513248047272),(1155,38690127728650516680753178),(1156,128655343992955),(1157,16242229475),(1158,13245041498890371907606),(1159,129207784136843),(1160,129207784038539),(1161,869298093920968847),(1162,113643749955255696299327544),(1163,1139543212648317098),(1164,9335151511563211907253),(1165,111830139837875022511693879),(1166,626472622208528154501192302766),(1167,15790989451076980924478),(1168,1139544311153000629),(1169,126458200064071),(1170,106115221545129),(1171,9335142493367700218065),(1172,1117021365079072888),(1173,4612194984016132833342),(1174,131951998935087),(1175,96218677321870),(1176,1062978719844090065),(1177,9298240006267967209642),(1178,8633913992245169840270),(1179,11585073225236054728730),(1180,9298194943326745714759),(1181,3416427),(1182,139104395731117),(1183,13208413754460270772294),(1184,9298240006267967250602),(1185,316949526574718196101484625970),(1186,4722848401019082522671),(1187,1085497268072218825),(1188,132505110683753),(1189,9298212957725321977899),(1190,98416962257043),(1191,38690127728651067040612378),(1192,4612194984014454964272),(1193,1139544860908855483),(1194,316947410474810426097557692478),(1195,1044949475645587568),(1196,316949526353118542348436193318),(1197,2596457951153752811172501603975230),(1198,1135033564565299302),(1199,136352327213111),(1200,71948258463773234330868351755822088214),(1201,131954280636463),(1202,139102919286943),(1203,9335133471323024957615),(1204,6715331001493094449206),(1205,3449191),(1206,1932092624492609558),(1207,16107872467),(1208,2454451367623817491130021256298518),(1209,9150670557827942711496),(1210,14832853192),(1211,14564384972),(1212,120409409675419),(1213,128658296782959),(1214,16711885004),(1215,14430109900),(1216,136353804845256),(1217,14832853184),(1218,1017924579346432106),(1219,138546720129083),(1220,66196621566123641020866714),(1221,98416962224275),(1222,14698610888),(1223,1053968769527734371),(1224,2028404386284037923462673126735878),(1225,1661898639432073278),(1226,1135039609128165500),(1227,1116998823077920948),(1228,16174973137),(1229,623994626214584623076549796009),(1230,1769677),(1231,16644751565),(1232,1080966169043017775),(1233,10671513742),(1234,76171219020328988810018988),(1235,869297544030929050),(1236,12953518253),(1237,1802441),(1238,139104060383445),(1239,1080992016627073198),(1240,138547123069006),(1241,136905372704987),(1242,10470244502),(1243,118208171581587),(1244,1080970025790455976),(1245,119311374540934),(1246,1932092074401251350),(1247,316949526574718196100410884146),(1248,139104597270716),(1249,98416760897683),(1250,10670530575),(1251,114852565094406983399596124),(1252,1139544862049927341),(1253,1053963273782313164),(1254,1135037413930541228),(1255,986391685037965471),(1256,71032767710572707816292511),(1257,138554706968699),(1258,13356005721448725102666),(1259,9335151511563212128465),(1260,132506789281969),(1261,16711811276),(1262,136905372688577),(1263,139101174431901),(1264,1085496715766096047),(1265,1089987120515678387),(1266,132504104657065),(1267,9335151511563212128460),(1268,102815008792711),(1269,9187347845152077373612),(1270,626472922447491476327232839853),(1271,14765719633),(1273,3514711),(1274,8597218666330316988586),(1275,103366643671194),(1276,11437814574651831443511),(1277,1085463729074946190),(1278,9335147007963584700620),(1279,990879339733221515),(1280,133055538217083),(1281,129207784259659),(1282,130306826453197),(1283,1139547611231781084),(1287,129207314825421),(1288,76171514195240371220742273),(1289,1802329),(1290,12953518141),(1291,102266258841655),(1292,1062978719844090060),(1294,8634067138825179275468),(1295,139104530301141),(1296,132504104689837),(1297,1139540462862344379),(1299,2170443156859309931684232843091982),(1300,132505983910064),(1301,12953452605),(1303,139104597401805),(1304,136902151110825),(1305,1058470171877408877),(1306,1121502422705234089),(1307,12953550905),(1309,12952477745),(1310,131953543487662),(1311,14497161415),(1312,1080994214576505000),(1313,792729753094414482),(1314,76473708734152178757460168),(1315,16617195862012337906097615151594356742),(1316,2028466291749552967052931537059858),(1317,9335169527061300281544),(1318,1139543212648267957),(1319,139101174210609),(1320,1085497266998477000),(1321,846851936235817990384456908807),(1322,132506990485703),(1324,1040428282691272873),(1325,1085496717980950733),(1326,1139543212648243404),(1327,1139516821147566234),(1328,1089975025887764626),(1329,73146911988722182323912850),(1330,8929066404872709161106),(1331,1139543212648243401),(1333,851282596369686674),(1334,1090000317138518221),(1335,132506721984685),(1336,1085497268072095913),(1337,76171477090079192823234716),(1338,896305464738879200474060775435),(1339,747786514375139103323181146126),(1341,130306356682952),(1343,12618090910408166268950),(1344,869293696008708238),(1345,37783396492986990186717239),(1347,128655343706227),(1348,1139544312226742453),(1349,16980336848),(1350,1139547610761625781),(1351,2974031),(1352,134703127953589),(1353,9335151511563211866289),(1354,849285202085188307514202718288),(1356,1035934029516808294),(1358,69520060742900351029821599),(1359,8486322025257252274310),(1360,87421510344839),(1361,1058448728716075162),(1362,14832697501),(1363,102816485294234),(1364,819754099772031030),(1365,139104060350652),(1369,1085473624813813926),(1370,9187325328253854843050),(1371,120960977551507),(1372,1121528814138884313),(1373,1117013668431315156),(1374,1094478076094881962),(1375,1058470171877130378),(1376,106115221594269),(1377,7121294492848293650486),(1379,7121294495598012334134),(1380,103366643761299),(1381,8117486213078185050250),(1383,1139531116342476954),(1384,111830139842387969061642295),(1387,130870278536229392593797134),(1388,120410952949907),(1389,98416425255046),(1390,1094503367077224661),(1391,8929066404873044705419),(1392,788210208669253766),(1393,1117010367546597430),(1394,118208171458695),(1395,1139516821147680944),(1396,986404327542382734),(1397,8855306453474639986860),(1398,20272958268203758727243895052895076366),(1400,111829918476942290041921591),(1403,11437499272096421175334),(1404,981886985562972214),(1408,73148092724462484783751307),(1409,117659959222411),(1410,11585118260682304167978),(1411,136353402126456),(1414,76171255918323485374070989),(1416,981883686357368922),(1417,10603585551),(1418,13577380161131920351280),(1419,869293696008708231),(1421,102815008792726),(1422,1085496717980573866),(1423,6863008549519725232191),(1424,986391134678106271),(1425,896305464738879200475201789994),(1426,96217938968711),(1427,981886985562701887),(1429,106115154436265),(1430,810744701695393960),(1431,837768498281513018),(1432,846779545692659851),(1434,133055739748507),(1435,309519165923762284773838815246),(1436,105565197271208),(1437,7084337941660231131274),(1439,864787346394071183),(1440,1035945574924935239),(1441,133603548323911),(1442,102816753819818),(1443,101716571013289),(1444,995415378779332754),(1445,6862977020473640075402),(1446,1139539913509036205),(1447,842269349196808334),(1448,132506722140336),(1449,113643749955257346237980728),(1450,105565600006207),(1451,6863008546769201127487),(1452,131956228186224),(1453,1040437628540108969),(1454,118209916428351),(1455,9335137998015349399721),(1456,112712559599764),(1457,12322906976431257542726),(1461,316947410622384374288650584078),(1462,58337570675922776699854991),(1464,986391685037899935),(1465,8633913996085943459883),(1467,8670987648018593210506),(1468,990878240020267146),(1469,8855473044873370263623),(1470,8486321992267675230262),(1473,761945),(1474,6936818046562083356826),(1476,1058470170803527855),(1477,623994626140594960057253593254),(1478,12765628834750780792858),(1479,16174530623),(1480,9334921798841533825192),(1481,133055537987707),(1486,139104932995293),(1487,132505916866772),(1488,1139544862318485692),(1490,1135039063197065294),(1491,990912328639144093),(1492,1139544860908757149),(1493,1117024664621359272),(1494,8080516174183870578843),(1495,7707939643711617422390579887194172),(1497,138550948642939),(1498,1116994968142667834),(1499,16107872465),(1501,8671010152272834715817),(1502,9298212923638247186507),(1503,1139516820946280621),(1504,11437499272096421175318),(1505,96768768655499),(1506,869298643206914205),(1508,1121502422503882910),(1509,15503442034),(1510,128104850071694),(1511,9298280541963685331113),(1512,9187532497135450030186),(1513,8892199938323725557814),(1514,14698127514),(1515,7822360836893427728552),(1516,8375664084311025746090),(1517,1139513522210095258),(1518,1053941280395296874),(1520,98967590600782),(1521,1035927975088218151),(1524,1035926881885814886),(1525,76473450479738993033724076),(1526,102266795712559),(1527,136905372475561),(1528,1117021357562339383),(1529,9150620988537844391975),(1530,93694038682141518159069203),(1531,119859250683982),(1533,8634112112688173015079),(1534,824252750724522122),(1535,15704383535),(1536,12214452287),(1537,1117027412326662344),(1538,12322888959833724805134),(1540,123617129618052973334986786),(1543,128452869835063674763231274),(1545,1085496717511073962),(1548,7626810007715158032282966800859192),(1549,70730683680984159992774825),(1550,96768767647783),(1551,96768768688143),(1552,136347495292943),(1553,16712081628),(1555,136902151209141),(1556,247607957310063223079140941863),(1559,1053939631262097546),(1561,136355549724872),(1564,51513710602243895791330733029681446926),(1565,11437526295343385591830)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2546772 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13de08384f710c5 0x8e24f8c15b122d 0x201c3f042398112 0x1b5a505c3151413) (w 0x2245a288dd08ea 0x151417485bc8113 0x1b5c12c45bd892e 0x1ec1a546d784b6)) (q (w 0x1f6a03dc35b0762 0x2ec030434b893a 0xb6e0ce82db1486 0x2cb21adc87d0d59) (w 0x2212138c27504e2 0xeb21d8c5a71146 0x1aac1d6c33505d2 0x1f6e34e86a10d4e))) (q (q (w 0xa0c1ef84750ad5 0x161438b86730236 0x47438a85890e22 0x22161ef867290fb) (w 0x228e15889751439 0xa437f498d931a 0x105c0c84a0d802e 0x24fc39d4417831e)) (q (w 0x1d042a087369437 0x162448a870c943b 0x282410049158e2a 0x141c38a42018a8a) (w 0x4cc4694a258e1a 0x1082516c29d0536 0x27aa51cc50d0806 0xa7414f8507068a)))) (q (q (q (w 0x1f821a2c11d10fa 0x126c15c896d92da 0x38c02f8ada94af 0x2b422b8aa30b56) (w 0x8742d7871494d3 0x6cc1a2829f1462 0x1c04108830f1552 0x4c04383df0e2e)) (q (w 0x16ac35b80e3012a 0x2f5438480e500be 0x2b8c52b430f8ce6 0x1434282870d10fa) (w 0x2be41878713068b 0x1b40098bd516f2 0x17c35b8087012a 0x1c1407285ab01c6))) (q (q (w 0x4a187c673141a 0xae45124345868a 0x289619a837b06a6 0x207408e836d10f9) (w 0x9841df83ed004e 0x16742ff824b0752 0x28942fd85f31066 0x4f41a28713066a)) (q (w 0x8c00981a11696 0x2be407380870132 0x25a4057805f0e12 0x1bfc18780a50156) (w 0xc3e3398a0d0e0a 0x207438988331449 0x98c24b8013068a 0x1adc04380950e12))))) (q (q (q (q (w 0x17c13c811d0e1e 0x29a42d580e317aa 0x2b422b87f30c7e 0x1c143398a0d061e) (w 0x5c2a187c6861f 0xc4623a8310868b 0xdb629b84e10cc1 0x1112389c87306e9)) (q (w 0x1a1c1f783df1052 0x21f64d4811c90e7 0x2912439c31b10e5 0xc404949a9872e) (w 0xa72512c5750a16 0xd5c2284a4584de 0x7a40af8a6286af 0x96c28183b894c7))) (q (q (w 0x133e28284d1099e 0x13460be85631399 0x22ca05bc0b70b49 0x241a459c1030902) (w 0x259c51e49078392 0x4cc0b94a69917e 0xa6c534823910da 0x1d3a11cc26f053a)) (q (w 0x29a615182a70896 0x29e64e983cb1401 0x207a53ec90b1239 0x7144674a85824e) (w 0xd2062c009018a 0x11ec2b541c58342 0x214a54bc3d50562 0x238c54b89c106c2)))) (q (q (q (w 0x150c2a585db1402 0xf544d545db80aa 0x28b21eac5db1402 0x9744ef85db91ba) (w 0xa72429c0ad04f2 0x4b43ec48dd95d6 0x1172096c15b033a 0x7b4516419d8c8e)) (q (w 0x1141d54a978536 0x2a6e0af8b308757 0x280450e88530cfd 0xa5e02a8541052e) (w 0x2e4a429c86d0535 0x16b40e14297852e 0x28060d886688387 0x1aa24a1c3f51285))) (q (q (w 0x6243ac4a1d962a 0x1d6c3b287610ebe 0xae43324759852e 0x295c44f83768ecb) (w 0x47404987e0913f 0x2abe0ad845c955b 0x2ac647787390fc1 0x2b16392853d0f35)) (q (w 0x28e2566c323062d 0x10d452c842108aa 0xde221aca710232 0x7f40144a71811a) (w 0x2b560fe8c0095a7 0x289656a8a251419 0x2a4a56ac0bf0b55 0x16240df44ef89de)))))) (q (q (q (q (q (w 0x26c43b14a939116 0x1a638f80689363 0x1a1c22285111042 0x6b4222851100d2) (w 0x1b82410c50b00d3 0x2bbe0df8aeb8b0a 0x279449e86f317c1 0x16143b348219042)) (q (w 0x1da4285803115e7 0x2bac16648219042 0x62439b4aeb84d2 0x1cf439d87350e82) (w 0x21344a14af5852e 0x47439e873b0e82 0x262606189889287 0x2d4213bc10704ed))) (q (q (w 0xcfc56742218442 0xebc1c242ad855a 0xcf4137884c867f 0x15bc0d64acf91c6) (w 0x249c3e141ad909a 0x1f0e1f68a8b06c2 0x1bd2426c07f01d1 0x254c5488af9945a)) (q (w 0x1cf40d68acf067a 0xf2c47180550a7e 0x19da0d6c33d0b4e 0x2e4346433d84de) (w 0x1c642a3873c8a7f 0xd041ca86588b4f 0x1f9c47781ad09e2 0x1f5445e82b091c7)))) (q (q (q (w 0xfb44d581ad11c6 0x22f647787e70796 0xfb445e835d12f9 0x1f9c47781ad0796) (w 0xd7647787e71516 0xcf413c80b904b5 0x15ac2788a7a84f3 0x9e41e589ab1382)) (q (w 0x9e61ae8a8b035a 0x9e419ec6cb0e79 0x28b40db896684f3 0xa7412d8047185e) (w 0xd7413c826f045a 0x2e4061866a808f 0x14e45ee427984b6 0x13c60bf884f0366))) (q (q (w 0x1a32365c26d0d09 0x9b402386cb0a72 0x11c131827906ba 0x11c3a2427986ba) (w 0x14e439e404784f2 0x205a023c279008e 0x1aca13cc00f0a72 0x2fc407435d855e)) (q (w 0x55e0ab8b1c8a73 0x472359c2af13f9 0xf7c1f746cb9422 0x22f64ee811c901f) (w 0xd2a0a9c15302d5 0x1244566416b8526 0xf8e2a083e28697 0x2c8a453c48f114d))))) (q (q (q (q (w 0x125c44148e38a8a 0x10be004842e9107 0x2baa4eec50b1569 0x187c51249fd84de) (w 0x284659b8a248c3f 0x2c324b8c9711449 0x24c4734a7b8de2 0x160624e858091cf)) (q (w 0x266a183c2ab060d 0x5c513499b8272 0x16be2c285ae944f 0x12a076c0ed0299) (w 0x125446d40498092 0x22608380888097 0x6220a6c17513d9 0x26c45d741898a8a))) (q (q (w 0x27b62228c1891b7 0x71a4adc58712b5 0x125c12041c78b12 0x178605f85e08483) (w 0x802531c00914c5 0x24c4a14201892e 0x16ee04985ba9287 0x1112028c49b00a1)) (q (w 0x14dc47c46cb8d96 0x238e24b88e291f3 0x78a4fec9fd0239 0x47447341e38b12) (w 0x1606149858091cf 0xdb23fec49d0ff9 0x1234364436d8b0a 0x256e246895a8d93)))) (q (q (q (w 0x71a063c0c71601 0xe644d441c78926 0x90629d82409353 0x250a2f0c05d0bc1) (w 0xfa44934943918a 0x16ee24f85ba924f 0x1c6a267c4cf09b9 0x19fa2a3c74f0a8e)) (q (w 0x2bba55ac6850a8a 0xa6c14e82290372 0xf343464229888a 0xc41e58585159b) (w 0x1a2a567c3cd0d16 0x23540904aeb879a 0x1bbc53780af0fde 0xe8421f86ad0d22))) (q (q (w 0xb341ac82af1356 0xbdc1f689e50452 0x14545678031088a 0x267c45183ec8243) (w 0x111456789ab0166 0x12c41e242cd8062 0x204370817f117e 0xb342888a6f1216)) (q (w 0xfbc4f289ab087e 0x4842c28445159e 0x1fea090c5150062 0xc4090835b0186) (w 0x29744e54121959e 0x2a2c17b832706b2 0x2edc2888838859b 0xfb437989ab059a))))))) (q (q (q (q (q (q (w 0x48656781211516 0x1a463c285850f0d 0x1dc418b82130ed5 0x1dc613e89208427) (w 0x1fbe41080570101 0x15c0b889fb0069 0x27943f7893d0452 0x8a602785751042)) (q (w 0xd4595884b1525 0x8a422280570de6 0x8a601888210aea 0x1cba160c2c10d19) (w 0xc23f7c72d0b0a 0x225449e88398582 0xfbc2ff83649147 0x289c3f5831b0b66))) (q (q (w 0x20e4379866e86cb 0x2bba379c8a313ca 0x20840188365149e 0x1c7c58880810452) (w 0x228c4f281210de6 0x8a657780308243 0x1f94040817f17d6 0x279445186f30e3e)) (q (w 0xd9e01d836686cb 0x7457780630506 0x155407280e30062 0x2f7409080a50baa) (w 0x2040bf8b2f06ca 0x228c4f286f30e3e 0xc45c882288063 0x279445186f30e3e)))) (q (q (q (w 0x1e040c3877c8063 0x162439640818ed6 0xc403441218e52 0x161c34340318a16) (w 0x21141bc40698d1a 0x15c24181870453 0xd962c387790f36 0x15c60282b90451)) (q (w 0x120e50481868453 0x1a62379c0310ced 0x122c50c471f8062 0x1fae29d87168ef3) (w 0x1592410c2270f95 0x55437648399392 0x228e5de878682ab 0x1ab2490c2e91415))) (q (q (w 0xc524e4c6a516a6 0xa0c4cb49cb951e 0x44c3f588d093cb 0x13cc5d447eb92ba) (w 0x28060da8a0093f7 0x282e3b3849b0f31 0x2062527c2b906e9 0xe0a537c0c1017a)) (q (w 0x123c39d43838932 0x2dec3b14a8f8e7e 0x42c08981c4959f 0xa5c53d897c838b) (w 0x29ee28481ad0c8e 0xfb21eac3d513a5 0x1d1253cca7b14f2 0x16b43274a7b8a7a))))) (q (q (q (q (w 0x234386464f86be 0x1c7257dca4f06ee 0x14f43464987930e 0x141453c4afd8cea) (w 0x1d8c31a879494f3 0x2c0643d837495ff 0x29e439685490f09 0xdc0b480ec9613)) (q (w 0x2f52076c249048e 0xe3c52b41698172 0x2c2e017869f1056 0x23c2586c3d90441) (w 0x178c0b64b0f866a 0x167a0b6c425180a 0xd44cc81a7036e 0x15fc1eb84310e72))) (q (q (w 0x6ac31a41a78f62 0xcc2b64b1980ae 0xb74259843c8067 0x14a42b342dd87e2) (w 0x6bc4dc817502f2 0xfb221ec1030136 0x10f621e8529850a 0x15b62c188030631)) (q (w 0x24fa58ec2e90629 0x265a591c2b907ea 0x41c140829d087a 0x6dc0444b298062) (w 0x2cc624089469657 0x4741d8857d0b61 0x51c27d43b1852e 0x2cce01889e48b63)))) (q (q (q (w 0x1dd623a8a1f0ee9 0x199259bc1f71665 0x199635086ab10f6 0x1e043ce81890f29) (w 0x1df2355c7730f4a 0x1e143bf876b1646 0x2eac22083f08ed7 0x1e961c786ac8883)) (q (w 0x19ca43dc0310051 0x1e7a379c2270de6 0x45420d479f83ee 0x109a59ec571057e) (w 0x1642c04b4b845e 0x23c5fa4059828a 0x6b40ea8046811f 0xbe417e844a96cb))) (q (q (w 0x1c9c1fa872485fb 0x2da65be870e96cf 0xfba5b7c40108c9 0x201c18c4b75954a) (w 0x644223835496f7 0x200c420896b0b06 0x44c24c85ed0bce 0x11244b58354888f)) (q (w 0x111c18c8581103a 0x133a223c2b90932 0x15b2224c7ed13a2 0x1266049811d1682) (w 0x133e399804f0a1a 0x14f438c8aa10891 0xb941d087f7099e 0x14342cf43af875e)))))) (q (q (q (q (q (w 0x2a8440c43af875e 0x1c02267c3bd0692 0xc8c58c856d8a22 0xebc26747f78e7e) (w 0x293c1c38b9e875f 0x1fdc18c85e71066 0x2294286873b1682 0xd241a08b3f006a)) (q (w 0xeec1dc82e5065a 0x1cd40278093075e 0x133e00183af8e66 0x1ecc1f983550ad9) (w 0x126440e82e512d6 0xd439a811d081a 0x1cea2b6c8a50126 0x17c2b687b38a1a))) (q (q (w 0x13c53780c30082 0x24441d7456d8e66 0x260c1dd43af87fa 0xebc2cf849905ca) (w 0xebe399804f0ada 0x136c146817d08c5 0x14f438c81e91536 0xeec1e583cd0e8a)) (q (w 0xebc0218045077a 0x29ec38c43bb8a1e 0xee422483cb077b 0x133c1dd88190692) (w 0x30ca1ddc50f075e 0xbbc4d583ed14ba 0xc8c0b687b285df 0xed43ee873f12c6)))) (q (q (q (w 0x1d0c3a283cb05de 0x1c6453c80350a7a 0xeec53780c300be 0x1ccc2878735075e) (w 0x5b6049811d009e 0x1a62177c7ed1545 0xba424c416d82da 0x167c39b873d067a)) (q (w 0xdc15e88e8875f 0xb2419d833311c6 0xfd45c6831905fa 0x200c1748b1d0c36) (w 0x1f8430185830c4a 0xb941f98984806f 0x1cd424c841b088e 0x1f3c399850f1686))) (q (q (w 0x24c0bf88a50b06 0x160409e8113081a 0x280c47342bd823a 0x242c1b582b90932) (w 0x25e453242c9881a 0x51c39b8719018a 0xb94232873d05d2 0xaf4206890b03fa)) (q (w 0x5fc08e8581027a 0x10944ab43338e66 0xe1c1f5433b8846 0xdb427083bf0a3e) (w 0x119c4b189170e8a 0xcec025873d08ba 0x1d0c19983150636 0x242c16487350a12))))) (q (q (q (q (w 0xaf409e81a30e82 0x200c39985810b92 0x1f1c32085830f9e 0x474049817f114a) (w 0x1c0430e8113081a 0xaf6289873b0a2e 0x47439f84250b75 0x1cec08985090e86)) (q (w 0x1ccc28b87010a26 0xc4452a833e8593 0x57c15686d90562 0x245c23a80c308b6) (w 0x143c284891d14ba 0x100452d869902fe 0x14dc3a282970592 0x143c3a082bd035a))) (q (q (w 0xaf61348abc855b 0xb264a78c2909f5 0x1db20c9c05f0325 0x10143bd878d039a) (w 0x27220e6c2970816 0x62435343118292 0xdda199c6a50d42 0x7642d3433b93e6)) (q (w 0x76601881ad008e 0xa36551828d1075 0x19dc0188c090ce5 0x19b4340867504ca) (w 0x10ac0f380de867f 0x16242908b53085a 0x37e23984e10a6e 0x7ac19f823b04cd)))) (q (q (q (w 0x177c15485a901be 0xdb431c847308e2 0x19b4340881d0caa 0x13844ad85890cf2) (w 0x1bcc29140df8a6e 0x19ea0f3c4e10b12 0x19043e381eb8922 0x14dc345858903ce)) (q (w 0x123c289868283cf 0x99e0f3868b0ca6 0x19041c9839101bd 0x16240f382670f8e) (w 0x237a06fc68b0a6e 0xefc34586f31426 0x18b422e40df81be 0x37e0f580de83cf))) (q (q (w 0x208a0f5c8790751 0x208a133c5270a12 0x99c1cc88690166 0xaa619a865e84cf) (w 0x19640ee80751385 0x19d415486890ee2 0x29743798953011a 0xbdc157835906c2)) (q (w 0xe1c33e80310ce6 0xcfe08e809b0d16 0xde415c850d0d05 0x6dc1f3436193e6) (w 0x143434181130ce2 0x82408580310ce6 0x19ec2d683610b8a 0x89c4cf833f14ba)))))))) (q (q (q (q (q (q (q (w 0x19cc2ba809b0d16 0xdac33f811d0062 0x2cac14d4361870e 0xd84137829d132e) (w 0x19cc2828823011a 0xe9a1b0c11d0062 0xefc2ff868505d2 0xcfc2f98a5d0cf6)) (q (w 0xcd40468a7f133e 0x15bc1b583610d12 0x26c1c380310ce6 0x19f219fc67f023a) (w 0xb32133c33f04ce 0x99e13382cd8796 0x17cc47687d70991 0x1b7c33f833514fe))) (q (q (w 0x281c33a86890392 0x1b0418487d51446 0x2341cd83870ade 0xe6433e80310ce6) (w 0x99c411897d07b6 0x24ac3544267823a 0x254303433f8d5e 0x15c3b043618132)) (q (w 0x9ec13f800c86d7 0x16ac02f86ba8723 0xc6c4a4439381ca 0xeee50b8a0c874f) (w 0xf9e01883db8052 0x57435d442d8126 0x5c5ab8ae5153e 0x2ac33a44498062)))) (q (q (q (w 0xbc07289a30d76 0x118e049801710f6 0x2b04396821d0b5d 0xb9c009847388b2) (w 0x118c09d8ae5162e 0x21c072850d0e56 0xe84216887b01ce 0x12660178093002e)) (q (w 0x4ec58b847305cd 0x39c04380e508c6 0x268c24c84490026 0xbc216801710f6) (w 0x1ca2231c0930742 0x6dc5da821d12e2 0x33409d8b171582 0x1cb43e6815d01ea))) (q (q (w 0x4c231872b0a0a 0x21c24c87250892 0xc407280e71346 0xe84049842d10f6) (w 0x2c52066c02f002e 0x1094300413b8bc6 0x11260d181b70e52 0x1b43948b0d01a5)) (q (w 0x23402680e312e2 0x8d45da899f0152 0x22fc10e82370516 0x4c224829f053a) (w 0x143439687250a1e 0x1bfc51285750a0a 0x118e00b802f0062 0x1bfc5ae8a830025))))) (q (q (q (q (w 0xc45ab84630e56 0x334027802f00ba 0x24c216887b002e 0xe4433a44738a96) (w 0xa7c14d81b30933 0xc45ab872d08e6 0x10b443d8017019a 0x242c55f44738126)) (q (w 0x1741d081950a0e 0xa7451884988993 0x2d5c23184730992 0x21ec066804f00ba) (w 0xc42a5802f002e 0x19d2066c42d0126 0x8bc58f80170422 0x24c018842d0462))) (q (q (w 0x10b432b867488c7 0x11ce00b84630126 0x12660188925163d 0x11cc24c84590ce9) (w 0x5c049842d08c6 0x5c560867488c7 0x24c0d981af165e 0x11ce14f8017085a)) (q (w 0xb4c0c144998126 0xb4c2fe4183836e 0x24c018842d019a 0x272264c49908c6) (w 0x39c4d181a1023e 0x284430f804f027a 0x25c439284c90346 0x2340c1872908d2)))) (q (q (q (w 0x2d7411b801305f6 0x118c3968499043a 0xbc00b86ff0e4e 0x33421680930062) (w 0x60e51088ca819b 0x22fc51081391659 0x25fa0c1c183053e 0x225a216c0b305fe)) (q (w 0x118e0ad81e71282 0x88224ccc271459 0x2e430842218376 0x133e52e85268993) (w 0xda428bc261146d 0x6340c78c290592 0x82228fc5a51082 0xa7c130821d0592))) (q (q (w 0x36428f81a3053a 0x26cc611451f8b4a 0x162651483ee8adb 0x107c581890f10bd) (w 0xc0188a9f0a26 0x165e02e815d0b2e 0x1f622d4c0ab0b55 0x29c2011c023003a)) (q (w 0xf3c1bf45bb871e 0x17f63e0870686ff 0x4c6081813103a1 0x74628385a1099d) (w 0x27d2267c1c30af1 0x4ec1a54601895e 0xd9e1b380e48277 0x232a30fc4e10d91)))))) (q (q (q (q (q (w 0xc40db88b50c9a 0x125c5048b628c5b 0x194e1fa86fc8c9b 0x11d453389ad073d) (w 0x2bdc60e82468caf 0x197e0e480d90b3a 0x1522eec5dd06f5 0x2a407a466d8a1a)) (q (w 0x13cc45446718156 0x6cc0d78b91057a 0x19e61378a45036e 0x6dc0d989671721) (w 0x9da33ec26f053a 0xc433c867d02a2 0xa740a6899684ef 0x41c13780310536))) (q (q (w 0xc42828af8829b 0x19e613786fb04de 0x9bc33c849904b1 0x8fe018823e8cf3) (w 0x19f633c827704de 0x19f414d8089132d 0x19e413b826f0062 0x19e604687108113)) (q (w 0xdec19a838f0f09 0x1f41dc467d86f2 0xf2c0f881dd00f2 0x20a20f8c7e7008e) (w 0x1a14340c3d91332 0x2ca344c79d1846 0xaa2364c52710d2 0xe1c3648013011a)))) (q (q (q (w 0xc438782270a4e 0xb3429342a9823a 0xaa6154877f059b 0x44c15c86f90411) (w 0x4c046850d0f26 0x149c3648761070e 0x15d411382a900aa 0x252c08e80310e1e)) (q (w 0x1c9c34487e90b0a 0x47236cc79d02fe 0x2f4421346f38112 0x1e845f78a2117ba) (w 0x1b6437987a30b0a 0x82a213c11d0f3a 0x7242ba8af7013e 0x29dc08985b51016))) (q (q (w 0x15c02a85070f26 0xc438786bf0a0a 0x47425087f10ec2 0x29041f48032813f) (w 0x2f441408b29053a 0x1c9c0bf809f0462 0x1fc4360811d0112 0x109c2c387a30942)) (q (w 0x1542868724813f 0x20cc10483530226 0x2c742f685e701b2 0xc6c02b8227011a) (w 0x1c742ba857107de 0xb3439086c90026 0x3945818224884f 0x272112c03101c6))))) (q (q (q (q (w 0x89417383c100e6 0xf7c34b80738062 0x48436482cd084e 0xc45b9817f0fd2) (w 0x48604f8147023a 0x15400983351105 0x1c84282850900ae 0x109e18d83bf0796)) (q (w 0x1c8458e884514fd 0x281c04680550dbe 0x1f5402b83090026 0x2edc19583870732) (w 0xc6c21389ab07da 0x48404d86c10e3a 0x474018857116e6 0x2e42090c09f028e))) (q (q (w 0x21b40ea8133029a 0x9bc116829b053a 0x4f408e80310242 0x2cc1ee82c08243) (w 0x4841cc844512ee 0x9a45a2829a829b 0x266c14f41d5823a 0x28840ea8aef0376)) (q (w 0x109e1f4811d088a 0x17ec2f987ad12c1 0x22f4588833514fe 0x13345f4808d0226) (w 0x15bc18e8bef17a6 0x47401885750ae2 0x9b403481a3077e 0xa7c43e829b139a)))) (q (q (q (w 0xfa408e8013070e 0x4f4090814d084e 0x4f409084270a5e 0x4f408e84271696) (w 0x6ec46643e98242 0x4742228a2115de 0x1f3c1aa8be0884f 0x44c1fa82090b86)) (q (w 0x2aa4283808d17d2 0xc42ba831d1442 0x15c57f44cd823a 0x23438b452f8e22) (w 0xc4009858706ca 0x21cc2974365823a 0x474018801306ca 0x21406d806886cb))) (q (q (w 0x9ac14e81771592 0xe6c11884cd0c66 0x75404f821d084e 0x4740a6801307d2) (w 0x2f82042c13d0242 0x2f4c2838be91086 0x7541c3806917de 0x484018814d0026)) (q (w 0xa7c0d1887d027a 0x474042829b04da 0x11140dd8aee81b7 0x21414f887d01b6) (w 0x48409e811d03aa 0x36e5798768810b 0x4740dd88cd053d 0x28840ea8aee829b))))))) (q (q (q (q (q (q (w 0x24341aa41d5823a 0x2fa41fa8113011a 0x15d410e822f1552 0x14d21f4c11d0062) (w 0xa6c14f856105ba 0x27bc31a42dd823a 0x2b1c5f4805705ba 0xa7c14d81a304d2)) (q (w 0x474510803107d2 0x2f821f4c31d097e 0x75428383e91696 0x48404f813d029a) (w 0x536042811d1442 0x288401889fd10a5 0x6ec2db41d5823a 0x1224284850f03aa))) (q (q (w 0x28840a68013133a 0x214090813d023a 0x7562848012829b 0xfa6083826b13b9) (w 0xb742b081370a69 0xfa4365829f0536 0x109e222811d0a0e 0xc438b85870e21)) (q (w 0x109c1f64489823a 0x5342228505027a 0x1c72042c121010a 0x5362e187cf06aa) (w 0x2cf415f801b0c31 0x72c0a080530056 0x824105821f0446 0x1c8c2ba808d029a)))) (q (q (q (w 0xc7408981470e36 0x7540a387250fde 0x1ca418e850716ce 0x2dcc4a587ef0b0e) (w 0x4740188121010a 0x1aa200dc09f028e 0xa62015c6af0b0e 0x474018825110da)) (q (w 0x5ac3dd804a80a7 0x14241b98012810b 0x15bc1fa84cb0836 0x25ac2d988ed0ae2) (w 0x5ac2da880b0416 0x19a204fc1130aea 0x6ec0dc829b03da 0x161438a4121823a))) (q (q (w 0x262c31841418e2e 0x4720a6c031041a 0xac0b7814d07d2 0x111408e829b0d96) (w 0x28f40ef416f8242 0x206c08e803109de 0x4860b7812102fe 0x482106c031132d)) (q (w 0x4860b7811d0112 0x48414d80890299 0x472090c16f023a 0x486090814d853a) (w 0x5be2ba857111c9 0x1e428280e31035 0x9bc53581df00ea 0x87e0f7811d0062))))) (q (q (q (q (w 0x88e3cd85870f29 0x77a10fc21f0241 0x7bc08e80310a0a 0xa6413680688533) (w 0x48408e821f088a 0x9ac5f7866e843f 0xc7425f81df04da 0x4840f7811d0062)) (q (w 0x38c1ad4299843e 0x29ac03a8079057f 0x4740188aef04d6 0xdce14c812103de) (w 0x1e403884cf16f1 0xc4535828b0012 0x1c608e810303de 0x50608e80310281))) (q (q (w 0x743fe88d90139 0x38c0728087009e 0x1c412881db06b6 0x70400d8031097e) (w 0x87c08e83730242 0xafa038c2990282 0x77c0f0825100ea 0x474018829900e2)) (q (w 0x2fa2038c12103de 0x2f7418e8507013e 0x5d40dd8bd315de 0x47401880710346) (w 0x4840f781c10036 0x1d44da4071843e 0x9bc53580790506 0x1c408e80310242)))) (q (q (q (w 0x5ac51d8af680e3 0x173c2e688271016 0x4742b781c9048e 0x141402a40798226) (w 0x8d411b88cc813f 0x1762090c11d0062 0x48418e823100f2 0x474130801b0062)) (q (w 0x8c4311407983e6 0x4740f980790fde 0x19ba03cc11d053e 0x9a4135826d0462) (w 0x48608e8079053e 0xa7c09088cd13f9 0x1e608e807904d6 0x4863cd85850f31))) (q (q (w 0x47413589fd09fa 0x2fbc2838be883bf 0x474135826903be 0x7be45f811c83bf) (w 0x9fc25e843717d1 0x2c7434184670636 0x7bc3af80570466 0x91c2e788030c4a)) (q (w 0x1e4c2b681c90efa 0xc7428387250e1a 0x47401885710ade 0x1e40ef82610036) (w 0x2bbc13d868a83bf 0x9fc34541ef823a 0x48408e84fd03de 0x7be0ef858500f2)))))) (q (q (q (q (q (w 0x1a3413d827f15dd 0x77c09084fd03de 0x1e60a6811d00f2 0x6ec5f4822f1531) (w 0x47428380790372 0x44c1d18bd283bf 0x474018807903be 0x1c24174870483df)) (q (w 0x1c3c5b4856d08a2 0x47401885710ade 0x238c58841f3863a 0x47445e8b4b17c2) (w 0xe743278c22843f 0x8bc14d81fb0a6a 0x153431b4237823a 0x87c11b86e1165e))) (q (q (w 0xfd4042844d0846 0x16cc49d831d0ade 0x77c2b885750316 0x16cc49d81f30d12) (w 0x15c428381ef0316 0x6e40dd84a10aea 0x6c08e80790346 0x1e8c2c287a0810b)) (q (w 0x5fc4fe86d683bf 0x1e40dc81bb00e2 0x4a0f7c085023a 0xae40f9c0550a1e) (w 0xba4471831907ea 0x3014009421f8ae2 0x8de1f780b30636 0x27341f882e10969)))) (q (q (q (w 0x1a4411b82ff12ea 0x201c06d8057043e 0x5ac2d985b91276 0x50400d81a30242) (w 0x77c08e80790372 0x2a94160421f810a 0x94626b8a26846f 0x944348899f1319)) (q (w 0x68c02b82370166 0x7bc3f781df00f2 0x36c10f831f010a 0x2240394079810a) (w 0x1a7408d86c9059a 0x21603c817f023a 0x4720efc4bf0a31 0x272c22741ef90ce))) (q (q (w 0x19ba10fc5710ade 0x2a241ef814d0372 0x2c4211bc11d0ad6 0x15c31082e9059a) (w 0x19aa128cbdd165e 0x143c32c807b044a 0x944279877107be 0x1c40bf81a30de6)) (q (w 0x1204233811d0136 0x53403c8085046e 0x128415485ca80f7 0x8de08e80790136) (w 0x24ec11b82330d41 0x15c4589818d0b66 0x154042801b0aea 0x1b24039423788ce))))) (q (q (q (q (w 0xfec03d8237101e 0x68c0bf80710dae 0x47403c814d0902 0x25dc27c8888846f) (w 0x9ae1e589c107d6 0x1c84174805715d9 0x94413582370e4e 0x5340d183fb0dae)) (q (w 0x15bc233848108fe 0x6c0bf85750ae2 0x1ec042807900e2 0x159c43884fe80e3) (w 0x47404d811d1556 0x1c6038807b00f2 0xa0c140827d0cdd 0x47403c807100f7))) (q (q (w 0x266421c84bc80e3 0x6ec1eb84d1103e 0x8de08e807900e2 0x94608e80b300e5) (w 0xc6c3538881043d 0x5fc128805707de 0xa0c13780850036 0x8dc2b28467023a)) (q (w 0x8dc17b408580f2 0x87c4d68526843f 0xb3403c80850abe 0x1c603881ef00f2) (w 0x1e63d185870f39 0x228c042c5870f01 0x122203cc07905d2 0x46c41141ef811a)))) (q (q (q (w 0x4745488a92843f 0x10f41ef8266846f 0x4cc52081bd0066 0x4740bf80710536) (w 0x1ca019c11d053a 0xfb41cc87d50dbe 0xf2c2848072837b 0xa0c1378505037a)) (q (w 0x1ce3608bb7023a 0x202405288251101 0x1a5c589869d047a 0xc6c03986a7125a) (w 0x6c0bf85750d82 0xcc137826100e2 0x87c08e4033823a 0x2462019c0710066))) (q (q (w 0x9f4549407389e6 0x14020dec11d0502 0xfb429a83d90a0a 0x47414f821f826e) (w 0x2024057807884a3 0xe644d8822500ae 0x68c414831b04a2 0x5fc2ba89b9053e)) (q (w 0x111401584590036 0x94608e80710066 0x202403c83cd01ad 0x68c0bb89b100ae) (w 0x9fc414829d0636 0x4742ba82510d96 0xcc01584450036 0x1c4019806900e2))))))))) (q (q (q (q (q (q (q (q (w 0xae4d184c48037 0x26ba019c0850f0d 0x1c60bf811d0a5a 0xa6c29a856107d9) (w 0x17ec06c8209043a 0x1c44d882b906f6 0x47428480130aea 0xd92038c4890226)) (q (w 0x82410e829f0346 0x29fc2fd89b101b2 0x88c0898071070e 0xcd40f784890aea) (w 0x474284801300aa 0xce28280330a0e 0x25f41f6856311b9 0x1b04498847d08f6))) (q (q (w 0x1414485817f023a 0xce019801b0a0e 0xfb45db87d5056d 0x1c628283cb1516) (w 0x26c41c3831b0451 0x1a203cc3ed07de 0x4c0f78079079a 0x141c03882230a12)) (q (w 0x2c55f40338066 0x2864117847902e6 0x22f45f7899d05ba 0x12fc283890b023a) (w 0x14ac55c4079863a 0x6c0198c2300f2 0x210406c8c388067 0x1e608e85750ae2)))) (q (q (q (w 0xc4577823510f9 0xae406d4085823a 0xd5406d40d786f6 0x35c19684dd07e6) (w 0x15428688f30242 0x9a40fd87ef0392 0x70410e82270536 0x4742ba820b0412)) (q (w 0x20cc40580330282 0x12c437b40d792d6 0xc1c216897f0a1e 0x4c28984450166) (w 0x6c2da80d7011a 0xcc0a0811d117e 0x63c02b80da81af 0x15c445f81a301ae))) (q (q (w 0x35e019811d0aea 0x5ce08e827d0299 0x7be00d8a851499 0x5cc0bf8a3d01ae) (w 0x144c1cf40d781ae 0xcc1f885f5128e 0xca4552868c82e7 0x4842c2817303f7)) (q (w 0x5ce01981410226 0xfb41b1803d0d19 0x161408383271332 0x1a320b9c17307de) (w 0x4742c2817304f6 0x88e25888be82e7 0x8a60b9811d07de 0x94625684af0b11))))) (q (q (q (q (w 0x12c41f882d71301 0x4742108513117e 0x1fbc134825884cf 0x50408e81c10392) (w 0xf8c566869084b3 0xe1c009808d04b2 0xcc0a083f112fe 0xfcc22a81fb00aa)) (q (w 0x8a4286825104ce 0x42c2c2817308ee 0x50408981210036 0x5ce0f7803301ae) (w 0x9641f18aeb0d21 0x25fc1c38013011a 0x7ee0a083ef07e2 0x7ee0fd82230239))) (q (q (w 0xd641f183b50d21 0x2cc1f68013070e 0xfcc0fd422385ee 0x44c090810b04ce) (w 0x7bc0b980d70282 0x94400d84770066 0x1154128826683f7 0x48400d810b03f6)) (q (w 0xcc06b81410226 0x44c090866d03de 0x7bc01980d70282 0x22fc2598b0683f7) (w 0x4842198033023a 0x8a601981410226 0x3ec2c7806b0491 0x131c09f81450a9e)))) (q (q (q (w 0x1674476818d0996 0x15bc2f685e51082 0xd6a035c5750ae2 0xc54172846102c2) (w 0x5fc2b883f300d6 0x1543f781c90036 0x3ac0f283c50282 0x1d543d78111021a)) (q (w 0x44c090850d0f1e 0x68c0bf81070282 0x308406d831b096e 0x35c0f78229096a) (w 0x5cc019801b03f6 0x57c026820e80d7 0x47400d8269020e 0x1ac13488530066))) (q (q (w 0x8a41ae84b51332 0x4840b981fb0a1a 0xc40f781410226 0x35c00d8033023a) (w 0x15a41ef882280d7 0x6f4083823701af 0x1ae019806b088a 0xcc03581bd132d)) (q (w 0x2faa07dc11d0062 0x5fc08e87e51722 0xa042fe41738036 0x47407d81730372) (w 0x2bba07dc06b0036 0x1ac11a80fb10fa 0x1ae019811d0062 0xd6a07dc1cb029d)))))) (q (q (q (q (q (w 0x124145414f8066 0x143c5b784cf111e 0xc9c01880b3085a 0x3ea024c11d0b12) (w 0x4842868055126e 0x110c15082bb0572 0x69418b80ef0282 0xc540c781910072)) (q (w 0x16fc2f688271026 0x29410480790b86 0x15c40098225011a 0x8740a0817f0aea) (w 0x36c02b831b053e 0x1ac08e81bb0b12 0xe6019801b088a 0x94c03cc09901c5))) (q (q (w 0x7a447e804901fa 0xe405984cf0516 0x6c08181050382 0x1ac01984450376) (w 0xe608e814f04c2 0x12626583350d21 0x15402983f31642 0x92428684210fde)) (q (w 0x89415c80a50242 0xb941598b6f0026 0x204c4768315062e 0x170c2df813d1006) (w 0x15bc01c820502de 0x5040bf85750ae2 0x4e4097821d04c2 0x36c02b831b053e)))) (q (q (q (w 0x4740dd814f0b12 0xcc00d844500d6 0x25d447680488073 0x15bc10382230b7e) (w 0x1260a084450aea 0x14e2b8856f0719 0x3be3c885850f1d 0x15c418b88450cf9)) (q (w 0xfcc0e5804881f7 0xacc15a842110de 0xcd402982e501f6 0x50404680ef0742) (w 0x2bc061828a8093 0x89405280490d22 0x40c082817f0026 0xca418d812f043a))) (q (q (w 0x26641a8829f0272 0x53c2c480db00ae 0x1114035811d0376 0x143402a811101d6) (w 0x50401c81130242 0x44c09085130066 0x53401981410072 0xcc08e84450376)) (q (w 0x5fc11f403980d6 0x1ac01c8b5f0093 0x14e019811d0036 0x2d7c02982831045) (w 0x1ac00d8033023a 0x2ccc08e40538072 0x1ac08280391046 0x9bc53e40db8066))))) (q (q (q (q (w 0x6ec3a985fd0eea 0x1ac01c805301b6 0x6c0bf811d0066 0xce5488ba08037) (w 0x2a4c14d81f701ad 0x5340db81af0366 0x4742ba801b006a 0xa5404d84f68073)) (q (w 0x6c01a8039146a 0x472029c11d0aea 0x15d400d80351096 0xe74299884680d7) (w 0xe4035829b00a6 0x1c41d54053823a 0x2a0427684650d82 0x28d411789eb0fca))) (q (q (w 0xd408e80390136 0xa6c02985750036 0x6c01a884b023a 0x19ba01cc11d0aea) (w 0x15d400d80350366 0xe413e82830502 0x1ec01c4053823a 0x14c518406b823a)) (q (w 0xa7a035c11d00d6 0xd2038c11d00a6 0xa042ba801b165a 0x1ee08e803904fa) (w 0xa0c03880a71045 0x1ac03d803904de 0x15d400d803500a6 0x18142224039823a)))) (q (q (q (w 0x4742ba801b006a 0x20c06940538072 0x29cc07a8671099e 0x2d445a3803100be) (w 0xd74026819f1716 0x4bc5e181030c5a 0xd40db80530272 0x111408e85750036)) (q (w 0x14e01c835b0072 0x11140db88bf0109 0x15d400d80350072 0x1a2029c053023a) (w 0x6bc31986cb1582 0x6c01a81b70366 0x1ae01c811d0aea 0x1b2c108803900d1))) (q (q (w 0x15d400d8035053e 0x1ac01cc039023a 0x27ac1e986ec80d3 0xc414f829d17de) (w 0x1a40358053023a 0x1a62ba801b006a 0xa7c14e817113d5 0x4740db806900a6)) (q (w 0xe42ba801b006a 0x8545ee401b80d6 0x1f94445846309e2 0xa413082690dc2) (w 0x6bc0d981a30062 0x25445f040398036 0x1f94445846317ba 0x14e01880290dc2))))))) (q (q (q (q (q (q (w 0x273c034c2e31865 0xa6c029822f03da 0x68c0d981af0072 0xc402b87048073) (w 0x1ae1918b1880a7 0x1e843c289291241 0x16ac35640718036 0x1ab402f80e480f7)) (q (w 0x1ee12f807b0fda 0x2984041c0310e85 0x21612e800500f6 0x35e0428ac90c0d) (w 0x1e9c01b8a01183d 0x1e3c3aa86530aa2 0x207431c84c70dba 0xfd4174844b0382))) (q (q (w 0x36e00d85830c4a 0x36c3d78a5f0e85 0x21430381d30ece 0x282c03d80550f32) (w 0x36c467878481b7 0x214303807d0f42 0x158c2ad87ae81b7 0xae43bb8347077e)) (q (w 0x6fc096804f0632 0x2abc172846702fa 0x194406d8b8916ee 0x1d9c3f087c7100e) (w 0x1ec4858a0b0f32 0x984042860703a6 0x1a2a06bc01b01ae 0x35c14b82910fc6)))) (q (q (q (w 0x181c0eb802900f6 0x20c56f4085810a 0x1ee12f807b010a 0x1d0a041c3210e85) (w 0x6fa03dc07b1776 0x1ec0ad8aa70106 0x17c45b407b82b6 0x1ee03d86ad0107)) (q (w 0x1e9a042c87b0e85 0x35e18d83230b12 0x2db406b82df00e1 0x1d9c46086070e86) (w 0x13c02f805d0106 0xbd203dc08500f6 0x1ec3564083818e 0x1cf430f873e810b))) (q (q (w 0x33439740d78e8a 0x36e00b8b27019b 0x6c24889930955 0x5dc0ba806e81df) (w 0x446159867c81f7 0x6c19a84e10f79 0xf0c2388660823b 0x286c39f41218036)) (q (w 0x53652483148283 0x241c0e48185016d 0x2f8a05bc01b0526 0x21c05b414f80ae) (w 0x13c07280e7014a 0x5be29d8768816f 0x1520b9c4df1741 0x143c02a41778a22))))) (q (q (q (q (w 0x63626e805482fb 0x100a0d2c3fd00a9 0x136c02a41b9897e 0x72e26a8054837b) (w 0x7820e9c4d300a9 0x12fc1a741d7897e 0x7a600d852283c3 0x14820f6c01b0a49)) (q (w 0xd0402a41ef8036 0x7ee1a4805483ef 0x12a2103c4d900a9 0x6c252420f8036) (w 0x88e00d855a842b 0x1562114c01b094d 0x76c02a42378036 0x94600d84aa83b7))) (q (q (w 0xda212cc4bf1215 0x281c02a42678036 0xa2e00d865a84d7 0x152148ca1f00a9) (w 0x6c3e342958d66 0xaa600d87ca8533 0x207215bc01b0b49 0x6c47042bb8036)) (q (w 0xb0600d87e0857f 0x186a16bc01b0b05 0x6c47842dd8036 0xc7600d891e85ff) (w 0x1b7a1a0c4bf0b31 0x12fc5364349897e 0xd6e00d8954869f 0x2b7a1aec4bf1495)))) (q (q (q (w 0x12fc2b04365897e 0xdce25f8b3486d3 0x1f421c6c01b16d5 0x6c58a43a38036) (w 0x86625f82188757 0x25121e2c4bf11e9 0x6c4ac43d38036 0xe961d2805487af)) (q (w 0x17221f1c01b0d8d 0x6c27d43e98036 0xfee00d882c87d7 0x19721fec4bf13d9) (w 0x12fc24244038036 0x10ce25f89d2884f 0x20ba21cc4bf11d5 0x6c46b443d897e))) (q (q (w 0x31e25f80c6888b 0x2472228c4bf0f2d 0x12fc1674455897e 0x11c625f8926859f) (w 0x15223bc01b0b01 0x198c02a447995ba 0x11fe25f88ae88fb 0x17aa242c4bf0b41)) (q (w 0x12fc17a44898036 0x129625f886c85eb 0x171a253c4bf0de9 0x196402a44a98036) (w 0xbc625f82f08957 0x241a11cc4bf0471 0x6c52b44ad8036 0xd5e00d8356895f)))))) (q (q (q (q (q (w 0x1f6a259c01b0b79 0x12fc53144c5897e 0xd1600d8344899b 0x227a100c01b0401) (w 0x25b2268c01b097e 0x12fc57a44d38036 0x135e25f875889ab 0x287226cc4bf1285)) (q (w 0x12fc53244db8036 0x13be25f87c289bb 0x6b214bc4bf052d 0x6c55841ad897e) (w 0x13ce00d89be89e3 0x1aaa241c01b0905 0x12fc1d844f7897e 0x13e63ba80548763))) (q (q (w 0x15227dc77100a9 0x6c58544ff93f6 0xe0e00d83828a03 0x2082282c01b1391) (w 0x12fc1ea450d8036 0x143e00d8b0e87ab 0x162288c4bf0cc9 0x6c22440598036)) (q (w 0xaf615e80548893 0xb2228cc01b0b61 0x5b402a42c98036 0xde00d803682db) (w 0x732223c01b088d 0x6c18841cd897e 0xbbe17780548623 0x278a28fc01b0a3d)))) (q (q (q (w 0x12fc0e84521897e 0x4ee00d813a83a3 0x1472291c01b0c99 0x1cc02a401b8036) (w 0x1ce25f808280ab 0x782041c05f15c9 0x8b423144bf92de 0x290c07b80f9036e)) (q (w 0x14760ad80bb017e 0x17845dd825905dd 0x147455383210fca 0x2784231452582b6) (w 0x56c28e8a5f0a4a 0x6dc0c1451d8106 0x149608188cc8307 0x2b9a296c51d0305))) (q (q (w 0x14b452f826f0bb6 0x2a5c42c452d836e 0x1b32297ca5f04de 0x201c0e08b1d1312) (w 0x17bc16082670646 0xf44113800f0d8a 0x23f404386b704f2 0x13c02e807b0052)) (q (w 0xc404180e501c6 0x1424297852d0a3a 0x14e203dc0830a72 0x1ec40c451d8106) (w 0xb64455407b8106 0x1ea162c385058a 0x1ee28e85ab11fa 0xc02e815d153d))))) (q (q (q (q (w 0xb5c1fa8c0e82bb 0x1ce4512875f0ec2 0x5c066872085b3 0x1476212802c819b) (w 0x1bfa098c1370261 0x12e39387250096 0x136209acb5d0269 0x99a26cc7010392)) (q (w 0x7241c1452d8392 0xe141b9817c8707 0xaac1cc835c8a5f 0xd641a44535855e) (w 0xc2c0fc4349876a 0x2c0c565454d8562 0x1534157839506c6 0xf344d583ef01c6))) (q (q (w 0xec026454f815e 0x34c06a80e102f6 0x1e0c523870481a7 0x21c04580d3014a) (w 0x180c1ba83770032 0x4c18e833513e6 0xabc1a8839506c6 0x9c1c386b50e16)) (q (w 0x19cc2a78709141a 0x20cc15d40198d2a 0x264009808b94fe 0x100422d40d3810e) (w 0xd6c283870c81ab 0x1c3c06a8013073e 0x17c01a81ab047a 0xc243ea80e7009e)))) (q (q (q (w 0xbdc38889ab0562 0x2941f780190e0a 0x25a406980ad0dfe 0x19cc506854f0e12) (w 0x34e1c380270d2a 0x1bc0fa8ac10e01 0xc2c069826116c2 0xfbc4d580190562)) (q (w 0xfbc00c854d0ce6 0x6633986951356 0x195410e8a1506f9 0x20a438b871511be) (w 0x641df85ad07be 0x19cc5068027070e 0xf540b482968033 0x2cda00cc6730032))) (q (q (w 0xa0c1f685690a66 0x19cc38089df110a 0x1024328822280df 0x88438882990552) (w 0x2a941ee835f058e 0x283438186b5077e 0xe1c339806f0e2e 0x34e38a8125004e)) (q (w 0x356320866d1229 0x3014070c66d0e19 0x4f40cd86e300ae 0x167456580a50496) (w 0xb0415b89ff100e 0xbdc009870506c6 0x9c50680b3064e 0x9b437f812f0032)))))))) (q (q (q (q (q (q (w 0x28c406983ef0636 0x984561829f043a 0x153c384853b053a 0x1c0403787170ce6) (w 0xe1c06a40d38d2a 0x34c38882990032 0xa7c561821d1462 0x1c040138a0d053a)) (q (w 0x1a542a787090a76 0x34e03787170ce6 0xc9431484090451 0x1f4c0e384250532) (w 0x6cc371866d0e1a 0x1c544cb8ac3024a 0xe1c50687030d6a 0x1c2429d8019004e))) (q (q (w 0x1c5c33986950a9e 0x2f4c38881a300de 0x3820bdc70101a6 0x6cc37180530906) (w 0x4c07d87051552 0xe741cc839b154a 0x34c5e9871102f6 0x1c042a787090a76)) (q (w 0x283401380190d2a 0x14e339806f0e2e 0x672069c133043d 0x34c554817911a6) (w 0x34e037867300a6 0x34c38789510e09 0x1bc0d18717141a 0x34c340871081a7)))) (q (q (q (w 0x34e029867307da 0x19540d9817d0449 0x265c1308ac3019e 0x1c0438287110922) (w 0x1c541df8aa50652 0x1a5406983ed07e2 0x19cc0378717141a 0xa6406a40cf80a6)) (q (w 0x195410e817d15c6 0x1c0414e8261053e 0x1c24382853b0922 0x28341f683bf079a) (w 0x1c54339806f0e2e 0xfb2069c0cf00a6 0x2b0a06ac6730af2 0x19cc380829d1462))) (q (q (w 0x33c06a871101a6 0x9ec14e405380a6 0x14c45f8700819f 0xf641878bd681a7) (w 0x41c08283ed07e2 0x64029867301a6 0xbe418c40198d2a 0x15c15c86d1180a)) (q (w 0x119c111870504ca 0x1fcc38684b50dfe 0x194440384e90cda 0x111414c82c10552) (w 0xe1c01382e10026 0x8fc5eb880512fe 0x2a941ec830f0dc6 0x7d45b0803d077e))))) (q (q (q (q (w 0x11645608715043a 0x283438186b504f6 0x79408381050ce6 0x1c2429d801900a6) (w 0x66380806f0e2e 0x19cc00c80cf0e01 0x2bc5ea401980a6 0x1a543398019004f)) (q (w 0x5d433688b28033 0x27c24083cb0ad6 0x33e02b83e880a7 0x2e7a069c0a507f5) (w 0xf2c41c853109ea 0x3544cc84bc81ab 0x15ac41c817509ea 0x7ba06ac4810796))) (q (q (w 0x10e433b40e189be 0x14c06a8219050e 0x1ce455a82a880a7 0xe1c40f81271662) (w 0xf7c3a1887707e2 0x159c26f893d0126 0x14e02984810ad6 0x14c14382810ced)) (q (w 0x14c49e895e80a7 0x14c5ce8c2280a7 0x40c0a886ec80a7 0x5c044872481ab) (w 0x78c050826681f7 0x89c33a80170392 0x1a0c0d3868b0472 0x1b2428985090d0e)))) (q (q (q (w 0xa5c142803100de 0x22a099c3df0796 0x5e604682670146 0x89c0bdc5070d15) (w 0x27cc1a9817a833b 0x69c0ce8bc10b8a 0x19d400b81c902f2 0x4cc0098089011a)) (q (w 0xa1414b803100de 0x1be1ef83cb0cfe 0x4ce19a81eb14fd 0x1ca20bcc80305ad) (w 0x138417f417b8922 0x1e1411388de833b 0xa5c046808b0f0e 0x1d9c23f850e834f))) (q (q (w 0x18e415d41c78eb6 0x7ae05f836483cb 0x86602f811f0341 0x38a10fc0890dcd) (w 0x88e551822195b6 0x2ec56481991099 0x7ac07982730453 0x8e628a8119023e)) (q (w 0x88e0f580bb0445 0x3dc07c8b2116ed 0x7ac0ad82190446 0x88412f40f78a2a) (w 0x7ac0ca8b3b0176 0x12e439f422180be 0xe34233831b0646 0x1cdc399873d0966)))))) (q (q (q (q (q (w 0x3c17486c48447 0x29405d885d0f06 0x125c15f423d835a 0x8f400786c50bfe) (w 0x88a11ec1ad0176 0x13c110819b027a 0x88628a80890126 0x8f411082df00e5)) (q (w 0x145400981eb00be 0xec2039c0890126 0x24c07280a50186 0x4c11c80f700e6) (w 0xe2039c21f0112 0x1cc07280ad036e 0x39c3ff809c8073 0xe4018819f023e))) (q (q (w 0xfc5dd84fc8073 0x28e207bc1b7106e 0x4e4419842f0222 0xa7c15d8087013a) (w 0xf44129802901c6 0x2eec08c8a59035a 0x17c01880130a0e 0x44613480f7165a)) (q (w 0x118c19188fb17b9 0x2f843f2888b0052 0x4440d181b3109e 0xe407b803104d2) (w 0x129414d40f780e6 0xe407b89130062 0x3de19a84f28073 0x4c049823d13ed)))) (q (q (q (w 0x17c01c819b02b6 0x219412e411180ba 0xe4088819500be 0x97c4a684dc8223) (w 0x17c01c851510ca 0x108c1be81ee83d7 0xaec2708b8b0f7e 0x9842be874501ae)) (q (w 0x141c0428093035a 0x7ac0ad81950a2a 0x35e01c80730222 0x44616d82710519) (w 0x222c5ee861f0dc1 0x44411e88cb154e 0x2ddc11e411184c2 0x24c0888b7104ba))) (q (q (w 0x141c20f841d010a 0x66408c805d00be 0x1cc06b8013032e 0x86457040738072) (w 0x39405d80bf04a6 0x8a410c80f281af 0x3ce0ad87d91536 0x24c009823d01c9)) (q (w 0x44656a811f01e6 0x99c3c281c1139d 0x1084211830f088a 0x65e04584d30566) (w 0xacc21089d90881 0x99c0e089cf0cfa 0xdf40cb838715c6 0x24c00982bb1066))))) (q (q (q (q (w 0x41407981b9035a 0x4440738087033e 0x3f2082c0f30afa 0x564073807f004a) (w 0x4645e6892f0842 0x3cc0dc81051672 0x141c01c807301ae 0x14541ed40258a2a)) (q (w 0x19d2012c025006a 0x67419683b9079a 0xee201cc0170e5a 0x38c1c9807700de) (w 0x1b9400980390e5e 0xc8c0a64073802e 0x200c0e887290696 0xd4c28785f709c6))) (q (q (w 0xe4c027808700ce 0x28942bf80e501c6 0x5c39686b90e46 0x4c0398b27019a) (w 0x1b9428380170dfe 0x2bc33a4073804a 0x26ac1df8133164e 0x2ed4052857b1866)) (q (w 0x5c37f8013011a 0x36c0578a7280ff 0x2d5403f81b703a2 0x2f406086ba80ff) (w 0x141c03f8072815f 0x13ca039c0250dca 0x14dc1fd84890aa6 0x22a06bc1c9066a)))) (q (w 0xf345d3408b852e 0x41641a81ec81e7 0x23e2088c9bd0581 0x7840be41198392) (w 0x267 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,15089733908562725388294),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,1053922586415644778),(9,1753174),(10,11585037196439035723823),(11,516155),(12,1490998),(13,517290344743235864994702917160069933506608),(17,1058448728514551943),(18,69823362131476081516896302),(19,14698143901),(20,12550848575),(21,8043618173089699971210),(22,108203104102101054196080678),(23,1294399),(24,1581239),(25,9335137998012799221941),(26,11677450286),(27,11145232427239072221126087319577895095163813117966),(28,5030579855663554033967464479973431),(30,8117486230121823314068),(31,7121294495597609738408),(35,15704932475),(36,1117024661936767023),(37,7261682063565781206096727329161263),(40,55497439296893703018447289698933604386),(41,139104395567159),(42,9335133493863415980146),(44,36876037883342183842832395),(52,9298276037813228716188),(53,4169428079254035685423),(55,16980353139),(56,5030617003534884706122496200917006),(57,4766938249840539134246653371342894),(60,118208171556999),(61,118210050777247),(63,337599158743713650661550185734624940810303),(64,827016490278295077662042480654),(65,118209245339783),(66,1116995523670302840),(68,16980123835),(69,539776617804433292611333636118),(71,93694961032858202682998803),(73,1572927),(77,139104932995265),(79,2039922),(83,9335137971074227364009),(87,8080511661237051899962),(89,16175038679),(91,393701808973495738959242059791),(98,1053962721878720659),(99,8080637777418975797363),(100,6973675491067398676618),(101,65893357062023359596052636),(102,138553096355903),(103,4501469468181150433327),(105,5719008637284275150903),(106,8486344547104082747565),(107,2535585959914312179127607053705242),(108,3547447),(109,1135026965348532287),(111,9150287690829002580030),(112,1693488158186733624),(118,427414925729817454208058675220165660360744),(119,36876406930825195200954416),(121,120410617634973),(122,94018043199622),(123,302092432677648194267278458930),(124,124804368777350),(125,1139537162514776127),(126,92918531571846),(127,95117554827398),(128,99515601338502),(130,1544801199621603384),(132,37783396502000237560561704),(136,36876296173800658185994262),(139,1085468127255666827),(140,111830250545370408382062647),(141,139103925969053),(142,2535603294400293725709808716931134),(144,309521886338996907252365500478),(145,810744151738220686),(147,139104396075209),(149,1139542662825058485),(150,1058448728514699406),(152,1053970418393014441),(153,981902930495561874),(154,118209983750207),(157,4169432578455012507662),(160,108207716328598167253434438),(164,1135043456143368307),(166,3724374189013255139572726779368664047034712078),(167,1035927973007777807),(169,1085463729074856075),(170,71032878224385271357874344),(171,1085496717980688557),(174,8671005642625087955083),(176,837765199746654367),(177,1053937981860438154),(178,1053944578930204810),(179,9187577545777718304952),(180,14698373277),(181,11142297321521979711530),(182,1058466321841381490),(183,138546720235598),(185,1139543212648005749),(187,1499250),(188,184176385835070),(189,1080966172600033338),(190,1761394),(192,34088149114895),(193,9298244509315624296623),(195,12322934004626561294350),(196,111829881547431942942285874),(198,1099002567986659442),(201,1040428282691182727),(206,4612231017210057474103),(210,129208120270962),(211,5111781304270406911029643869405239),(212,11585406552635603378226),(214,15704481907),(220,15705333875),(222,124808731189362),(223,1116991675178483832),(225,132505983983792),(226,6272532552837344190503),(227,76171477202630144468566071),(229,15235440754),(230,1666451723256750181),(233,134705409843314),(234,2039894),(235,819754100241612915),(236,15704973435),(237,102816350888050),(238,837769598330101906),(239,1117019165787865203),(241,36876702119275416187813944),(242,203967595135038),(243,9298240006267967348906),(244,1693419988130136120),(246,1693419987324829752),(247,1693419988130267192),(248,1139539361068925051),(249,933974),(251,120410819158130),(252,8117522242974917017740),(253,120410684416114),(256,32342566113845914806902846),(259,14161436786),(262,136352395395252),(263,13577312605488510795824),(264,106114617548957),(265,6774904233079321851655148395945998),(266,13577312605488510992464),(267,842273747041992855),(268,1040427732599824519),(269,10469892143),(274,963876434807611546),(277,869297543829495962),(278,1139516821147631786),(281,109411771653779054783848495),(283,14020088513050675216444),(287,1117024661936767150),(288,37783101309053563839307835),(291,11585104750433446281258),(292,11585104750433446281242),(294,131957100691567),(296,13577312605488242360368),(300,15436898419),(305,138554170359931),(307,36876296061196372843839510),(309,1139547610761887858),(315,139101174456495),(316,9298212935736029659259),(324,105565330792471),(325,36876702105755819467792434),(326,623992811276126011666770133146),(327,106115557032094),(328,139104060350578),(330,1139542662825287794),(331,14630740083),(332,227057339318334),(342,14429978671),(347,237502699782206),(349,230905630015550),(350,869297544567799922),(351,228706606759998),(352,235303676526654),(354,596756620140142962901867741318),(356,20272958248384326092504419691009466394),(358,16980517083),(359,102265185591411),(360,111829918476953285426864178),(361,1053944579802652841),(363,233104653271102),(364,70730646499232096820248618),(366,3948017612972844769342),(367,128657558593683),(369,138553096478876),(371,981886983818403975),(375,71031291772857637833588850),(376,6862904954081697030259),(378,70730241085215083955568755),(379,16175038676),(381,1117010367815032890),(382,109412288176132714901676109),(387,1117025214175879373),(392,931007081019862663705517760568),(393,12322920481182758551622),(394,12322920481182758551566),(395,12322920481182758518798),(396,12322920480632667160590),(399,1135039612953878729),(400,106115422871725),(408,188022327369750),(409,916146359718113004726369574962),(413,1932092624492707862),(414,128657491755131),(415,76171181784504590567866430),(416,70730278001254219290083443),(418,227056869556283),(419,990912328974688403),(420,8117553800061971415155),(422,986394433816969373),(423,1058466323318284403),(425,12618117945200271351830),(426,108202661326189092844003375),(427,36876296263881447094861866),(429,34760417753075723381891134),(430,9335169523211465982067),(432,9150553421901131235448),(434,6899902034917157068915),(435,56826155065912769400422539),(436,134705007009907),(437,128649974374415),(438,37783396492997436956704830),(439,747749033136291575730863915022),(440,100615985512595),(441,121510196109427),(444,1540279456911376406),(445,1540278906820018198),(446,136352328237113),(447,76473561187229983072297136),(449,36876480731300742438445082),(452,122408203798455938494070850),(456,869298643206906003),(457,6862977012776253407290),(465,4243233078742872473638),(466,10604134511),(467,132498466873425),(468,12765696388745191374874),(469,1657386792259280944),(470,856691383666214468566966198298),(471,70730646931632092510543886),(472,70730204092626300297527322),(473,9298240006262598221958),(475,846820508149126327687409426454),(477,102266796621887),(478,138551351525499),(480,95668183154822),(482,9298239943588489093232),(483,104581381609640741120475162),(487,9335137990317962666160),(488,16108044399),(489,481918149437308975),(490,102265118482547),(491,36876296061191974260391974),(493,12215238719),(497,206716307021912),(498,129207784169611),(499,12953436223),(500,4501469454986541129742),(501,4501500982933449949210),(507,194620672491619),(508,194621209395299),(509,4243246565901516333082),(510,931007081019907730488117035064),(511,16980312221),(513,36876406930837839584673839),(523,6125881982250684582245295167160334),(524,851282595832750239),(531,9335169523210190692467),(532,6641602578037235966023),(533,2535600816102142132265419658395682),(534,132505849749708),(535,1053962721878532243),(536,15435948079),(537,138550948356211),(538,72846303919362302492926121),(541,120408268595339),(542,7505115550093174195750185911320626),(544,136355549880488),(546,36876702105765167061516344),(547,2474718921946960807464378894245902),(548,32071398364781043520711941292074418190),(552,103371643597288691664085014),(554,626472622171607639805522198643),(555,102815008792718),(556,136902151151773),(561,9298240006267967332527),(568,1139530017166467187),(569,106115355836479),(571,4501469454986473979918),(572,1053963273782337650),(574,990912328974811250),(575,1135043453391888462),(577,302091525798784515161350193166),(578,1139547061341495411),(579,940945658153299779342303985744),(580,34760676011998004210286618),(588,136902151209131),(595,6936818044912748806259),(596,6125867125761287662359525789655054),(597,74962403881174953736159346),(598,36876480744811541320515610),(599,36876037923889975262691350),(601,3984978655114472964138),(607,1080983771497513075),(609,138553096355963),(610,856725237389422657993330843674),(612,986394433817034909),(614,71031291804385585078034547),(615,132505983647901),(616,56829162313792727059906807295090606102),(618,916146359718113035517862764594),(619,916146359718113035512695078962),(620,70730646814520904912887867),(621,13577884589029197471792),(622,6899902032168378056819),(630,98967590625448),(631,1139545410664882291),(632,15791547962859770560574),(635,7505085835300621971024521898885170),(636,9335137998013537263730),(637,1139531664957284466),(639,1139531664151781490),(640,64684246675861310578417743),(641,136355885326525),(642,113648177664750485859344440),(646,36876702132790063360622647),(647,4464634546622512685111),(648,103371644061196288734715926),(651,12952510521),(652,36876296263860555367178266),(654,886401642377635723551718563878),(655,2152187987732175897558151072426482948590714894),(656,950359589014364275),(657,36876185511349515530584126),(658,9298244509315087335593),(659,16980517080),(660,16980312256),(662,302092130261509659496509005846),(663,8154433776309922652310),(666,9335110966520906883187),(668,102815008776326),(671,1135027515171233916),(675,128655343706179),(678,66498742439654141413531802),(679,986407627620868253),(682,100615985537171),(683,1080990361251618863),(686,9335156015712393953488),(694,16712081627),(697,14832697502),(700,132505983975581),(702,15705047151),(708,16174940336),(709,14351864145614343323654),(710,120407194837134),(712,14315123789751604543522),(713,15089887040847405711394),(714,120408805466259),(715,1058452027049500811),(717,2810167),(718,3547451),(719,15436611695),(721,120960977551443),(723,128655746875515),(724,96217939026059),(725,96217939001483),(726,14832836817),(727,37783396492986990186659862),(733,1540297598853234743),(736,1135039063399211201),(744,16107036719),(745,80273610948675),(746,98967590600862),(747,1035908187906162790),(750,465522895143705828844497698599585724940294),(751,15052993570294320398402),(753,3023183),(756,9150242661980829327447),(759,1080944184179867760),(760,3383639),(764,104576584920183949532782618),(766,1139543212648005808),(768,72846525437937515333279914),(769,3514715),(770,132504104665263),(771,1116972981198831736),(772,1058466323049701515),(773,139104597409992),(776,869297544366366874),(777,188030850195478),(778,7084373970457250087050),(782,12885286927),(783,37783396492999086156791868),(786,3481963),(789,1080992564033593453),(790,76171477306278366571667631),(791,3481969),(796,3449203),(798,869296994476466234),(799,106115422740637),(801,16107897032),(802,136902151102633),(803,2040035),(809,896306371617738378730550288463),(810,37783396492997435882717244),(811,9335169526511544508630),(815,8782719166170007879066882278883383),(819,12953452601),(822,1892466),(824,770202957992124550),(828,1080963973643952151),(830,103372308143959300899389462),(832,136905372704925),(841,121510599254173),(856,9298240006267967611082),(864,16980582608),(866,80273610948686),(868,16980517079),(873,963870386486984850),(877,8633918497494601515146),(880,1135006073687965820),(885,896306371543924372040243961903),(887,990912328639283339),(888,1139539913509396685),(894,109412398870107956041179215),(905,465522895143708307142464802077541291606022),(911,1499294),(924,15705358447),(937,9335169526511544410281),(946,103367400792108542871592982),(949,59487983428382150590640564383324520527),(951,1035945570160394329),(956,76171182131347190468673708),(975,139102986379445),(978,136350045773911),(981,145657470238023674397888280710453490106374),(984,16108011631),(986,842273747645841542),(987,3383655),(988,2548015),(991,3449209),(994,1135039059975954544),(996,13909362977973501091862),(999,3481959),(1002,119311240405195),(1003,139104060407925),(1004,1058448728514674830),(1007,1080966173405634672),(1010,124806650757288),(1011,128657491705979),(1012,9150639005139001606187),(1013,76170813119880326979903527),(1018,500916415749506919409726149589796422803490),(1020,1139543212648366288),(1021,14765744282),(1024,103914453311612),(1025,3481935),(1026,16175005897),(1027,3514703),(1029,3449143),(1030,102266796490815),(1032,119859250970747),(1034,707150362641645626),(1035,1134987379708313724),(1036,105562915291270),(1044,16711811229),(1045,117659959279639),(1048,3383607),(1049,3449175),(1053,1058449279075868826),(1054,108202919603130170765598758),(1055,1135039062123438192),(1056,3547439),(1060,1058470171944280203),(1061,139101174358189),(1064,119859653853307),(1066,16107421807),(1067,896344759624742105435148501034),(1069,986391133402873998),(1072,842269348257251467),(1073,9335151511563211866284),(1077,1085473625686343855),(1082,842259452384034894),(1085,12953542719),(1087,995410427218198640),(1091,16980246733),(1093,1080962878159519856),(1094,2941271),(1096,1080983769819603056),(1097,111829881506892948957519927),(1098,132504104575133),(1100,131957100101743),(1101,15436333167),(1102,8486484121853924925523),(1104,15704768623),(1107,13208413754460270542886),(1110,1053929181941653603),(1112,842269899086880907),(1116,8855274888140710928435),(1117,105565599522931),(1119,12953493680),(1121,1020120927506570785450281861200),(1122,128658297061487),(1123,963870386486886534),(1124,3383667),(1125,9298244509318241452204),(1127,1053962723422060682),(1128,8486484158686758821927),(1130,9298010295746184970396),(1133,940910601039015795331114319932),(1135,37783396492997435614281784),(1137,13355924648408021327914),(1142,3416435),(1143,138554170097787),(1147,1062978719843696715),(1148,13651153631026661179442),(1149,4612194984014522073136),(1150,118210050646163),(1151,8633913992245169733770),(1152,1139543212648366292),(1153,76171218835662161023672476),(1154,1139535513248047272),(1156,128655343992955),(1159,129207784136843),(1161,869298093920968847),(1165,111830139837875022511693879),(1169,126458200064071),(1170,106115221545129),(1173,4612194984016132833342),(1174,131951998935087),(1176,1062978719844090065),(1177,9298240006267967209642),(1178,8633913992245169840270),(1180,9298194943326745714759),(1181,3416427),(1183,13208413754460270772294),(1190,98416962257043),(1192,4612194984014454964272),(1198,1135033564565299302),(1201,131954280636463),(1202,139102919286943),(1205,3449191),(1208,299615645461891783584133873686),(1209,9150670557827942711496),(1210,14832853192),(1211,14564384972),(1213,128658296782959),(1214,16711885004),(1215,14430109900),(1219,138550948356174),(1223,1053968769527734371),(1224,2028404386284037923462673126735878),(1226,1135039609128165500),(1228,16174973137),(1230,1769677),(1231,16644751565),(1232,1080966169043017775),(1234,76171219020328988810018988),(1235,869297544030929050),(1236,1139539913039618263),(1237,1802441),(1238,139104060383445),(1243,118208171581587),(1244,1080970025790455976),(1245,119311374540934),(1248,139104597270716),(1250,10670530575),(1251,114852565094406983399596124),(1254,1135037413930541228),(1255,986391685037965471),(1258,13356005721448725102666),(1259,9335151511563212128465),(1261,16711811276),(1263,139101174431901),(1264,1085496715766096047),(1266,9335169500119708369053),(1267,9335151511563212128460),(1268,102815008792711),(1269,9187347845152077373612),(1272,9335137998015013806255),(1273,3514711),(1274,8597218666330316988586),(1275,103366643671194),(1276,11437814574651831443511),(1280,1085466478256726191),(1282,130306826453197),(1287,129207314825421),(1292,1062978719844090060),(1296,132504104689837),(1298,639039),(1301,12953452605),(1302,106115490021547),(1303,139104597401805),(1304,136902151110825),(1305,1058470171877408877),(1308,1053969871657287846),(1311,14497161415),(1313,792729753094414482),(1318,1139543212648267957),(1320,1085497266998477000),(1321,846851936235817990384456908807),(1326,1139543212648243404),(1332,13356496618756112220227),(1337,76171477090079192823234716),(1338,896305464738879200474060775435),(1340,16711630971),(1343,12618090910408166268950),(1344,869293696008708238),(1347,128655343706227),(1349,16980336848),(1350,1139547610761625781),(1351,131956831944815),(1354,849285202085188307514202718288),(1355,106115490013355),(1358,69520060742900351029821599),(1361,1058448728716075162),(1362,14832697501),(1363,102816485294234),(1366,235308374245486),(1367,1062978719843836079),(1369,1085473624813813926),(1371,120960977551507),(1373,1117013668431315156),(1375,1058470171877130378),(1376,106115221594269),(1378,1135033562417815654),(1381,8117486213078185050250),(1383,1080990361923018823),(1384,111830139842387969061642295),(1385,12549873719),(1387,130870278536229392593797134),(1388,120410952949907),(1389,98416425255046),(1394,118208171458695),(1396,986404327542382734),(1400,111829918476942290041921591),(1403,11437499272096421175334),(1405,103371643899028217363316815),(1406,138550948626555),(1408,12618608861198953406546),(1409,117659959222411),(1410,11585118260682304167978),(1412,119859250684024),(1416,981883686357368922),(1417,10603585551),(1419,869293696008708231),(1421,102815008792726),(1423,6863008549519725232191),(1424,986391134678106271),(1425,886401642377635721902182555727),(1426,96217938968711),(1430,810744701695393960),(1433,1139547058120065181),(1439,864787346394071183),(1442,102816753819818),(1444,995415378779332754),(1445,136902151200949),(1446,1139539913509036205),(1447,842269349196808334),(1451,6863008546769201127487),(1452,131956228186224),(1453,1040437628540108969),(1455,9335137998015349399721),(1456,112712559599764),(1458,128655411290235),(1463,129207046324394),(1464,986391685037899935),(1466,13960282269),(1467,8670987648018593210506),(1468,990878240020267146),(1469,15827801854637481967630),(1473,761945),(1474,6936818046562083356826),(1478,12765628834750780792858),(1479,16174530623),(1487,132505916866772),(1488,1139544862318485692),(1490,1135039063197065294),(1494,8080516174183870578843),(1497,138550948642939),(1499,16107872465),(1503,1139516820946280621),(1504,11437499272096421175318),(1506,869298643206914205),(1508,1121502422503882910),(1509,15503442034),(1511,9298280541963685331113),(1514,14698127514),(1516,8375664084311025746090),(1517,1139513522210095258),(1518,1053941280395296874),(1520,98967590600782),(1524,1035926881885814886),(1526,102266795712559),(1527,136905372475561),(1528,1117021357562339383),(1529,9150620988537844391975),(1531,119859250683982),(1533,8634112112688173015079),(1534,824252750724522122),(1535,15704383535),(1537,1117027412326662344),(1538,12322888959833724805134),(1545,1085496717511073962),(1549,70730683680984159992774825),(1551,96768768688143),(1552,136347495292943),(1553,16712081628),(1556,247607957310063223079140941863),(1561,136355549724872),(1565,11437526295343385591830)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2546772 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x144c2548841056d 0xf542964197806a 0xadc0a78ad68333 0xbda0a7c43107ae) (w 0x74615782ab154a 0x14620f0c08d1875 0x2cb20f5c261014a 0x87e45f829f05a6)) (q (w 0x98400d4221912a 0x87414f829b0346 0xa7413781828037 0x53418b4183836e) (w 0x104c33686a4829b 0x7842dd8353088a 0x3640fe882b044e 0xbc16089f3056e))) (q (q (w 0x88e28d869f0f4a 0x201c09e8c1f0631 0xa842a382c106ae 0x125c22182a70546) (w 0xa9c2a1891a8453 0x2341984239854a 0x19b411c863b13e6 0x8f42898748847b)) (q (w 0x1c6c0448730847b 0x6743ab423d847a 0x144c3aa8749047a 0x8f633682a50a0e) (w 0x1fe438d853d0ead 0x13c18d84230fb2 0xc4c125c4150216 0x200c3e782090632)))) (q (q (q (w 0x4442fd85f701b2 0xa9c15182a10c26 0x1d3424d8749054a 0x92c20d4111847a) (w 0x1f3c16083190626 0xa842fb89f31006 0x92e24d82a70546 0x1d243a3808d0221)) (q (w 0x126c3a3411182fa 0x150c11c88ed057e 0x8f4088874d04cb 0x9ce0db873084e3) (w 0x2abc30082818976 0x7f4138871b02b6 0x9c611e811104b2 0x1d1c24d81790625))) (q (q (w 0xa844f887570a6e 0xc6c12c874d0546 0x5e4132871a82f3 0x8f43a6811104e2) (w 0xdfc21180e08223 0x11d40d184b70bfa 0x1d543ab874b0316 0x29e429e8549048a)) (q (w 0x216c34d40e18e36 0x2c8434d4245809e 0x7041228191027a 0x8140708209010e) (w 0x19043e782d701b2 0x106c30c88410f6e 0x127408982a1054e 0x8f43a681110dd2))))) (q (q (q (q (w 0x1d5c11687308323 0x3840c8874b0a76 0x1edc32087cf05ae 0x36410281c11082) (w 0xa9c24e841b0c32 0x44437481130542 0x1cc2116c23d0e9a 0x62c0d185fd04de)) (q (w 0x14ec3ab822d027a 0x81407081910e96 0x210406c864105ae 0x106c30c87b70f9e) (w 0x444374849d0226 0x8f43a682a70542 0x7f413989f481c3 0x5f2088c15b047a))) (q (q (w 0x106c101861302f2 0xc6c18985e712d6 0xa8412581110502 0x126c07082a70546) (w 0xc62088c23d0e9a 0x185c40382a300ae 0x1ba424e81130836 0x8f43a682a1054e)) (q (w 0x62e113875482f3 0x1d1a0bcc1790e8d 0x1cc2088c1790222 0x646070821d0c0a) (w 0x1f3c16b8a790315 0x1ba424e81130836 0xa8407081110322 0x38611e874d054e)))) (q (q (q (w 0x24c38d89e10dd1 0x38607080170526 0x5c11441118306 0x1d3c0db81110e36) (w 0xe9c225411181c2 0x200c31284150626 0xa8415d82d712d6 0x62e24a82a70546)) (q (w 0x22c40618207119d 0x2d943a58a010d36 0x151c02381ad0a8a 0x1d3408880930316) (w 0x1d1c070874f047a 0x81c1dc40e182f2 0x150c0f241118796 0xa842dd418b8472))) (q (q (w 0x1d5449f888d0e92 0x1d4415382a114f2 0x5c0c5419181c2 0x79619183128317) (w 0xa8c15082d71006 0x1d3424780170e8e 0x642101c0e10ea2 0x1c6c0c5820302fa)) (q (w 0x3843a8874d091e 0x128c3ec8a688317 0xc64189810b009e 0x200c31284150836) (w 0xa8415d82d712d6 0x123c0bc82a70546 0x1d1c07087510e9a 0x201c0f241918316)))))) (q (q (q (q (q (w 0x1d3424782a30542 0x80e3a380e10ea2 0x17c2e980bb05dd 0x7f43ec869b02ba) (w 0x106c085818b02f2 0x1d4424782030c2e 0x1d3415082a701c2 0xa8c4ea85370e9e)) (q (w 0x189c0708751054e 0x62c56981910406 0x80e13b87308323 0x5e40c581910eae) (w 0x1d5c10181788317 0x19b42a1871b0a6e 0x2b4c38d41798316 0x12443a3418b802e))) (q (q (w 0x62c07087510582 0x12440f2417982f2 0x1d4415182a10e8e 0x3860bc880701c2) (w 0x38438180310e61 0x5e61d8873481c3 0xa5c29b853f0865 0x14dc07186ae8317)) (q (w 0xc43a2418b8316 0x70c16241918a6e 0x9640ab86e1132a 0x148400283470a26) (w 0x97c55384dd00ea 0xa5c29b81910866 0x144c12c4157835a 0x14fc0d6815703ce)))) (q (q (q (w 0x55e29b82970866 0xa5c0ab8b710d5d 0x205a0abc5370866 0x62c0c8c099012a) (w 0x10cc0ab815f0d5e 0x48a0abc537035a 0x56c0968b4f154e 0x4b60b884ec8247)) (q (w 0x3da0aac10302a9 0xc439f40f78a82 0xa7c0538b1e82e3 0x1bfc0db8053117e) (w 0x29ca0c5c031002e 0x6dc018856d004e 0x2e3c0c580cd0387 0xc41ed80310052))) (q (q (w 0xf9c03d802e819b 0x79e0d98b1e8317 0xc414d829f04fa 0x4d41f38203977e) (w 0x68c1d542058316 0x33400b8729144a 0x1924317829f040f 0x1384212822703de)) (q (w 0x1bfc06687290e5a 0x142400b87250062 0x81439781350a26 0x83a0c5c18b002e) (w 0xb9423383130bc6 0x28942bf846508ba 0x8a613e8498840b 0x17c411485bb0e59))))) (q (q (q (q (w 0xc8c10286ff0c52 0x4c07d82b90346 0x41c0398259144a 0x5c3948bed005e) (w 0xc40c58089019a 0x119c546872c840b 0x814103820f084a 0x28942bf81a30646)) (q (w 0x9f406680170e52 0xbc083807301f6 0xc40c5808917da 0x25c2102c27d053a) (w 0x3ec17d8227011a 0xbc396842700e6 0x3343948bed0026 0x5c0c580890dfe))) (q (q (w 0x28c458f40738062 0xc404483bb02aa 0x81c5a681e6840f 0x814039850704b2) (w 0x1ce01880890776 0xc41dd81af03cd 0x28c44258b1e83cf 0x2240f380310776)) (q (w 0x40c11a8bbe840b 0x306c07d41038062 0xbec113808d12e2 0x8143968103163e) (w 0x1ca41dd801303ce 0x62c04486ff019a 0x40e0398031002e 0x33408180730255)))) (q (q (q (w 0x22401883bb0406 0xeec03f803880e7 0xbc03980db0e5e 0x1ca417d89710e4a) (w 0x2343968227019a 0xc437f818b0026 0x47c49a407f802e 0x5c05e80af16ae)) (q (w 0x25c439280390776 0x334394872d05f6 0xbc03980db0e5e 0x1bfc0c58013011a) (w 0x5c239821d0062 0x79c31e8b1e805f 0x5c017822f0462 0x2c7a017c4730062))) (q (q (w 0x8bc11881e702aa 0x11cc017807f0a0e 0xc401480310776 0x19d2017c66d0053) (w 0x20341dd805f0b1a 0xc443d80db002e 0x5c16f83928073 0xc443d880d0776)) (q (w 0x36c4068039015e 0xe600b887b0062 0x29cc02784490025 0xecc5ea80e515b2) (w 0x1c940668a25015e 0x27c396802f02ba 0x36c40683bb0072 0x5c43d80290062))))))) (q (q (q (q (q (q (w 0x1ce17d89708073 0x21c04c82270026 0x1bfc066872901ce 0x27c396802f0e4a) (w 0xe402f80170052 0xc443d83bb101a 0x1ca4039872c805f 0x4c046821d019a)) (q (w 0x5c37f8203026a 0xeec014866d01f6 0x5e017803110f6 0x5c1178231163d) (w 0xeec017884b0406 0x5e049803110f6 0x1b3a014c42503d9 0xbe07580f1107a))) (q (q (w 0xee201cc0bd0d51 0x1ce0fd803916b2 0x2b6c03fc0e30d51 0x24e01c80050012) (w 0x1fa066c3c50f4d 0x5c4388407f8072 0x24c4e786a881b7 0x1cfc13686868127)) (q (w 0x165435440938126 0xa6c492839081f7 0x21c133873f043a 0x7243ef803901c6) (w 0x24c39480fb0e22 0x1a1c00b86a900e6 0x4ae03180e48207 0x1aa401c8009000a)))) (q (q (q (w 0x144c3b941038206 0x4d608187b10cf2 0x2541dc806f07f9 0x20c4320807f00ee) (w 0xe409a82271782 0x1c44049872900e6 0x1ec407d85070f4e 0x53201cc6a90206)) (q (w 0x1ce00b82c1100e 0x2b2a03fc66d0f61 0x6744cf87a907be 0x1e9a049c7730a36) (w 0x38c03680930a0e 0xdc438880090f62 0xe43c083350152 0x1b6343807f0ee6))) (q (q (w 0x1b603689b70d0d 0x29fc1bc866d159d 0x1e042a482c113e6 0xc6c4144093802e) (w 0xe3c1c587a700e6 0x19e4072804f0126 0x1b5403389b70ee6 0x1e042a4806d0f16)) (q (w 0x7f405487630072 0x78201cc68701b6 0x1cfa033c0170226 0x1a1c58d80750c22) (w 0xe601c87290176 0x221c4bf406d8d52 0x20fc044889080e7 0x2a600b818e8127))))) (q (q (q (q (w 0x82a06dc0170411 0x5c46f40fb802e 0x4d600b82668207 0xa620b8c0170515) (w 0x5c15b418b802e 0x67600b82ba831f 0xb020f3c017057d 0x5c16b41fb802e)) (q (w 0x81600b82dc8407 0x2103c0e10711 0x3842ef400181c2 0x82e070858a8413) (w 0xd2114c01706b5 0x3842154035802e 0x8be00b892a845b 0x1952118c0170745))) (q (q (w 0x5c4a84239802e 0x91600b88fa847b 0x30a2125c0e11321 0x5c1eb426581c2) (w 0x60600b818084cf 0x100a0f1c01703c5 0x3843fa4271802e 0x9de00b844484e7)) (q (w 0x105a140c0170911 0x5c1b64285802e 0xa2e00b84ae850f 0x802149c0170965) (w 0x5c2684201802e 0xa8600b84f08533 0x1432151c0170905 0x5c04742a5802e)))) (q (q (q (w 0x71600b81c4811f 0xda153c0e10591 0x111a01bc01701c2 0x5c19f42a9802e) (w 0x37e00b80de8557 0x38607080170a3d 0x3ba090c0170241 0x5c03840ef802e)) (q (w 0xabe00b852280e3 0x187a08ec0170239 0x5c0a742b3802e 0x65e00b8196829f) (w 0xdba0ccc0170331 0x5c0d342b7802e 0x35e00b80d6834f 0x5e20f0c01703c1))) (q (q (w 0x5c0454179802e 0x5e00b80f68117 0x22a07bc1331691 0x126c151408b8742) (w 0xa8e01888c68267 0x147215dc6811845 0xc453942bf891a 0x2600483668583)) (q (w 0x240a01bc497006d 0x1f3c10142c58a4a 0x130419d402d805a 0x234152813503f6) (w 0x144434f42c9844e 0xb5e258893085a7 0x1d9a16dc2ed14e9 0x4e411a42dd844e)))))) (q (q (q (q (q (w 0x4e614f88bf0976 0x4e2105c20b0b21 0x12442f74139836e 0x124439942e18d8a) (w 0x1efc0ce42e58e7e 0xbfe289801285db 0x7ea117c323045d 0xc2e24d82b916f6)) (q (w 0x244a187c0910e25 0x29412380e504c2 0x91e09e84ad0392 0x13ea18bcacf0b75) (w 0x1f240f443198796 0x11fc24880cc863b 0xc9645c8710819b 0xda198c411098d))) (q (q (w 0x1e02016c02d0302 0x1da201bc75b0922 0x4d20c0c7a90922 0xcee0e483fb0a2e) (w 0x86a19fc79f1665 0xcec0be421b8156 0x86c2a480e7010e 0x104060867f0cea)) (q (w 0xc400c80a50156 0x2ae284868a8083 0x150c0e48135044e 0x30601880190cea) (w 0x7e61ca869303f1 0x65c14281130aad 0x144c1ec899916de 0x21040fc83ed07e2)))) (q (q (q (w 0x5f406082f1031e 0x21c0bf80310032 0xec021804f01c6 0xee02080e5008a) (w 0xec020c5130861 0x11611381e28077 0xfa406f866d0d05 0x15c0d58afd0d1a)) (q (w 0x14d41e986848183 0x984060817d0392 0x5fc1cc8977047e 0x3020cbc4a10cf6) (w 0xfb40be806f0a12 0xc400c867b032e 0xc3452840c18cea 0x65e1cb89770b5a))) (q (q (w 0xac03182e700f1 0x2cc0cb899d085a 0xec0bf80c10d0e 0x13ac27482728183) (w 0xa9c39781978e52 0x2b9402780a901d6 0xa7c4dc81a301fa 0x21040c5862902fe)) (q (w 0x92a075c4c3031e 0x9241f5813f028a 0x65a09fc18f0b3a 0x4fc39786b91342) (w 0x8d409280fd0022 0xc41f182a501d6 0x18a40bf823f04c2 0x3ae261818b0c82))))) (q (q (q (q (w 0x6fc0088125027d 0x3ac303872d0f1e 0xa0c13d827f0986 0x153411f80a504c2) (w 0x1a4c5ba81d10636 0xe5c1cc89770a9e 0x5fc0188387072a 0x8e41b04011936e)) (q (w 0x8fc1c282610322 0x266407b82d50a12 0xf64552817d079a 0xfb41f883ff077e) (w 0x10406089b70022 0x5fc01880190076 0x5f428d80de8023 0x9b4137868d0d0e))) (q (q (w 0x440bf851b047e 0x9b411c868c8077 0x4d40e0825704c2 0x55c266804317fe) (w 0x5f40728087077e 0x2fc1e086c90166 0x64113817f0006 0x1e409540418062)) (q (w 0xe1c218810280f3 0x37401083850a26 0x14e2060c17f00c6 0x1a3406080e70132) (w 0x5fc03c80ad06e6 0x5f40188019044e 0xec02086c90166 0x2201dc0ab0022)))) (q (q (q (w 0xa6c0318043170a 0x115c056826d13d2 0x26008817f0076 0x2f7414f81a30479) (w 0x117c59982350dc2 0x3d4362810101fa 0xc0404185ef01f2 0x25dc5ba81d10612)) (q (w 0x26dc01883970732 0x3a008c2110b52 0x181c40b8651138e 0x17bc170818b0d62) (w 0x55c12c80830a12 0x144c1e682f31332 0xffc1df817d07b2 0x441f6899d07e2))) (q (q (w 0x1a1a008c9b70b52 0xb040db803b81be 0x5f4037868d0a12 0x2401a807b0022) (w 0x37c0be404187da 0x1cc09c868d0d0e 0x10401880110732 0x39a03cc009006a)) (q (w 0xa92055c0410702 0x3060f883d10fae 0xe5c1ca835d02f9 0x1ec01880c10732) (w 0x118434240c1870e 0xb040d18195048a 0x1a1c05580c10d1a 0xc9c2d687d50612)))))))) (q (q (q (q (q (q (q (w 0x25dc34580790636 0x4402083950732 0xd403d80310032 0xbb418840098012) (w 0x5f428983df02ae 0x21540fa8b61007a 0x8745e485d50d52 0xa7414d81b3036e)) (q (w 0x2840cc403d8422 0x133c05940418206 0x1040be407990aa 0xa7c356821d00f2) (w 0x2f1434b81b31462 0x19ac01e826d1002 0x10600480310032 0x1e60b587b901b5))) (q (q (w 0x9b4142823917e5 0x170411f8a1904c2 0x1abc0c785091082 0x55c4bf88050862) (w 0x144c1ef83cd04b2 0x5f455283dd0d26 0x19ac5898031077e 0x1060048041006a)) (q (w 0x1aa40f185130d49 0x11c427d40a1844e 0x2ae1cc803113ca 0x55c29d847d0d41) (w 0x1ab405080ab0d5e 0xe1c1cc89770602 0x1041f683ef0166 0xc400c80090cd6)))) (q (q (q (w 0xee01d868c8013 0x28b2020c38703d1 0x26a41f640a18832 0xe0018abe8157) (w 0x17c060c2ad0069 0x37604c80e70012 0x37406fc0090d31 0x3ae18886a881bb)) (q (w 0x206207bc2610565 0x19da06ec0dd0012 0x153c1f640fd8012 0x26dc06e4125879a) (w 0x3742d480c081bb 0x2606f80fd0012 0xb82060c5930411 0x9aa06ec49100da))) (q (q (w 0x22413140df88f6 0xc8401a40fd8fce 0x4d60a880348257 0x1c1438482290e19) (w 0x4fe0d380188273 0xcf2091c1230069 0xa643ad40fd81fa 0x234419808b8116)) (q (w 0x4e614b8139033a 0x5520a2c08d0515 0x34a0a8c031035e 0x6c406a40d384c2) (w 0x23b419284f681ab 0x5560d6824d03ce 0x61fc80010c1d 0x1e3a0abc16f0eb5))))) (q (q (q (q (w 0x90c07d416b87c6 0x13bc4eb8a8a82df 0x11320c8c3cb059a 0x8520a1c14308de) (w 0x13e20cbc2fd08d6 0x1d943c241998ea6 0x74c37841a78f32 0x14f43d741ab945e)) (q (w 0x263c0a041b18e5a 0x6ae0d58a0e8283 0x2f7458882af17c1 0x279c5028564837f) (w 0x131c26584df065a 0x7460f888ee8383 0x1c720e9c38f0ecd 0x13843c2417b82f6))) (q (q (w 0xa6a0f4c4c70f0e 0x26ac19541f183ea 0x74c18e41f587de 0x15b43b3847f05ba) (w 0x3c400041f9859a 0x44c0b784768003 0x5be229818c81e3 0x7dc37783b50192)) (q (w 0x300c1cf89c10c16 0x267c3fd83ed1356 0x74c01440c98796 0x1d8c3af876705ba) (w 0xf7c27f89e48053 0x21ac01a418d8062 0x7b611381ec83ef 0x1c9439087650e39)))) (q (q (q (w 0x44c0f0872c8413 0x1c94035871c8437 0xc042d18b0080d7 0xfb41f781f5070e) (w 0x8fe0db82c08473 0x1c9439480450e59 0x38c4fc829a808b 0xe0c00a80a504c2)) (q (w 0x34c07140158392 0x3ec10e80870536 0xa7207dc1c915ee 0x13c0d180e503d6) (w 0x63c42082b704ce 0x29c59641eb828e 0x11540db829f117e 0x2c9430340a78136))) (q (q (w 0x20c1d9424386c2 0x14c053424595b2 0x9260108384814f 0x5440db89eb053d) (w 0x28408381608497 0x1c8446880fa8143 0xa5c0c780d90062 0x38c59280ae82c3)) (q (w 0x98e0b8801284af 0x29c48280330fc9 0xa72019c05316be 0x6a60db8ab30352) (w 0x2afa133c1c902e1 0xbfa135c3e50142 0x9be0e484e1002e 0x72414b889303d1)))))) (q (q (q (q (q (w 0x9ce1f28abe83d3 0x64a0d4c1a904d5 0x5cc2634193836e 0x2d7c05383f3120a) (w 0xb7c06982f4814f 0x10ec1e8884b10c6 0x139c0a5820a81a7 0x34c3b488570286)) (q (w 0x131c26584df0672 0x43c08a84d7006a 0x72400a80fb07ea 0x1c743af875d0d86) (w 0x18e40c7859d01b2 0xf440f3893b033a 0x2ba069c013035a 0x2be56c83930106))) (q (q (w 0xc40db8a9d053d 0x22fc096829c8297 0x87a096c1b70296 0x3640334173836e) (w 0x166c2dd421f8bf6 0xfcc139426b80ce 0x9ce01a80a106aa 0x1a7435685010d49)) (q (w 0x9ee04d80311212 0xd413fc11303d5 0x7060d681c08507 0x9da0f6c1ed1611) (w 0xcc40f742a78826 0x7be0e484e115ee 0x43c0d18a2b01d9 0x2bdc26d84e50226)))) (q (q (q (w 0x3642ce82270a0a 0xd140c786290c82 0x1a5c35182cf0392 0x123c212869d0886) (w 0x3b635686a90d4a 0xc4156c17d0a01 0x3260be80c8855f 0x6340648811055d)) (q (w 0x1ab4352869d01da 0x11b416580c08193 0x1cc18d82151186 0xccc27184e50026) (w 0x43c49f8197098e 0xafc45681c90322 0x109434b868f0d46 0x25ac0c586290d4e))) (q (q (w 0x79c49d819d0c72 0x1a94247803103a2 0x3b6156869c8183 0xc40e886a50182) (w 0x30635486ad0192 0xcfa055c3cb0155 0x852064c9df07be 0xfc44ce831b1466)) (q (w 0x96421281e3070e 0xb541c2410f852e 0x2edc238808706ba 0x1ca403984bf1782) (w 0x364113810f00da 0xa5c0c58629031e 0x32434586830156 0x43e1c782c880db))))) (q (q (q (q (w 0x1ec4018806d03bd 0xd640b783b480db 0x7741588c03135a 0x26ac3fd80bd0356) (w 0xc41e5831907da 0x5ac187828a817b 0xbac16383f1070e 0xc2c619831b05f2)) (q (w 0xac0278c050102 0xa415c803102ba 0x229c18b402b8026 0xac01a81130d16) (w 0x25ac014802f0572 0x67440389f30c82 0xae00981fb0316 0x10942f8864103d9))) (q (q (w 0x2c2415c838f0b76 0x4c015809317ee 0x545fd80fa8057 0x2060c7859d01b2) (w 0xb4077409380d6 0x1c8438e8727084a 0xb639186b90e5a 0x94421280710ecd)) (q (w 0x7140cd804f0346 0xb407d82470216 0x18a40c7859d01b2 0x1a1c01881d10316) (w 0x1cc18d8191077e 0x1cc23883ec805b 0x1c4016868280e3 0xb6060824d0022)))) (q (q (q (w 0x1c9439684250095 0x25ac01880810e52 0x1a12025c24d033a 0xfb41ff83bf040a) (w 0x1dac19a8afb070e 0xb400981550052 0x3040c8804b006a 0x62c32081fb13e6)) (q (w 0xc40e8819d12d6 0x2aec1f6402d849a 0x1c614a83cb02fa 0x21040f5836b0509) (w 0xbec0224073831e 0x3be2dd87a0808b 0xdec3c780510f09 0xae4077808d0b76))) (q (q (w 0xbc15882c70d06 0x4a028c99f0052 0x5ae1e580ab0472 0x5be4968b1307d1) (w 0x123c0fd89f302d5 0x5ae53c86a90d4a 0x27c284882b05a5 0x7ec4f9816b0062)) (q (w 0x29e435486a5091e 0x7d41a780de82d7 0x24c2055c3cb0156 0x126206fc1f508f6) (w 0x5744988abf0ac6 0x29414041978062 0x65c01a822502c2 0x1ec412c80df077e))))))) (q (q (q (q (q (q (w 0x1b0428480130156 0x702055c09f02d6 0xf2c04f88ad0392 0x8040ea40df8d2e) (w 0x37c350869d0646 0x18e435486a50d4e 0x29e4055824d033a 0x4e61c3813881bf)) (q (w 0x1a0a0b5c08d0411 0x36407d811b038a 0xd40c7859d048e 0x13c01881550126) (w 0x5ac0e484d70426 0x67431c89f30026 0xc6c284809f0322 0x7ec40380df0d82))) (q (q (w 0x24e055824d14f2 0x1904356822701d5 0x1aa4352848f0316 0xc428040ab9766) (w 0x5f434e86a50d5a 0x9c2055cbb30156 0x1cb438e8035084a 0x10cc39480af0e4a)) (q (w 0x3ae21d824481bf 0x25fc0cbc5c108b9 0x1e6c47c832d141e 0xd4050811317e6) (w 0x37c0e480fb01d6 0x63c06c82590062 0x1ec4219819d0c72 0x6ae01881df0156)))) (q (q (q (w 0x70618b84250755 0xb0401481a30d16 0x7ec4f98013004e 0x1ec40c586410c52) (w 0x6ae05581ab02fa 0xc8c2dd838f1529 0x2bc20e2c9870f8a 0x4401d41d589c2)) (q (w 0x227408c879a83bb 0xc5a08cc7250f32 0x177418941ed884a 0x1e9c3c28323011a) (w 0x45461982c703da 0xae420a841b080e 0x2b420f6c7b1005e 0x1a5c35288ad0292))) (q (q (w 0x109419182aa8403 0x1a9435686a70d3a 0x44c03942058d52 0x1b14117800e80e7) (w 0x90c0418425102e 0x72401a843d0876 0x5f456c80df0096 0x814126819d0c72)) (q (w 0x1eba041c03103a2 0x37e0e087a7047a 0x3bc01382c10346 0x20c00980290572) (w 0x190431481fb13e6 0x744102824d0316 0x49434140838062 0x20e01882050106))))) (q (q (q (q (w 0x1e843d181d50efd 0x7a439641c18e4e 0x70406983f51646 0x556009803102aa) (w 0x706397822f0e39 0xe42f785a90d0d 0x4c0aa81188073 0x25ac025803503ba)) (q (w 0x814126819d0c72 0x5f4041803103a2 0xa7c0b28a9c8097 0xb8c0d182110b52) (w 0x20c3148c3301be 0xa415c80ef040a 0x12c009818b0c82 0x74412681fb13e6))) (q (q (w 0xae407782830062 0x11410281fb13e6 0x190402580130052 0xc40e8824d0316) (w 0x294c15a87aa81bf 0x16ec57d83c3089e 0x1dbc12082e908d2 0x1e643be87930f36)) (q (w 0xbc06f87950f12 0x12c00980450052 0x7ec4f988070106 0x6744b5818b0c82) (w 0x74412681e71276 0x6cc5e2404b8062 0x5445e4829f0536 0x1a94335816f006a)))) (q (q (q (w 0xda40b3408394f2 0x126419583cd11aa 0x24cc4be89db03ea 0x9640758151069e) (w 0x1c744d080ce81bf 0xd408980fb019f 0x1ec40c780d901be 0x36a075c08314f2)) (q (w 0x3ac04f40ef811a 0xc5423388f681d7 0x2842ab80b7041e 0x201c12c80df006a) (w 0x1ec40c5862903f6 0x1d7c191872514f2 0x27c07587950106 0xc34181845e816f))) (q (q (w 0x91c0cb89db07de 0x20c284801302d6 0x63c2ce81fb13e6 0x96405b8a790f62) (w 0x1424035801281bf 0xd408980fb0e52 0x63c06c808301be 0x1ae04f8a790f62)) (q (w 0x4c11280a501ad 0x1ec404180df0a12 0x1e6c05b877d0e4a 0xa3a035c09f00d6) (w 0x8f40d1829d1462 0x1abc353869d0d52 0xe1c145408380d6 0xefc009808707da)))))) (q (q (q (q (q (w 0xd424380af04ae 0x1c7439380cf0646 0x492057c7290e5e 0x34c3b040b78062) (w 0xe6c3ea8348819f 0x23fa069c3ed07de 0x276c18d8c05009e 0x10ec06780d30792)) (q (w 0x142401a810b0026 0x7ec403808101f6 0x20c057818f01b2 0x9340c586290ca2) (w 0x2f02057ca7900d6 0x8f404681a30cce 0x1c943ca87930f36 0x14240578013019e))) (q (q (w 0x9340c780d9013e 0x2be0418a7900d6 0x792069c1130d05 0x70417486fd081e) (w 0x1cbc390871d0e4e 0xc6c0df40d78e52 0x191422c88290422 0x1a140c4867e81bf)) (q (w 0x33c01a82b901be 0x142404081c90026 0x35c041819d0c72 0x201c0f3893b015e) (w 0x1ac1268a7903f6 0x84421480de8103 0xa8a067c4590c8a 0xe206fc0e505ce)))) (q (q (q (w 0x37c027805f030e 0x1cc01a80cf0cf6 0x35c040817d0026 0x79c49d81fb100e) (w 0x20c53c806b049a 0x19145f44039815e 0x1a0c01a84590422 0x1d7c3c9879b0dd6)) (q (w 0xe439287950efa 0x9340f3893b015e 0x25ca01cca7900d6 0x149c0938a5d064e) (w 0x51438e407388ea 0x2be03387a08103 0x63c06c808104fe 0x14c0b980350e72))) (q (q (w 0x15cc05985008103 0xc40db85890652 0x2cc00940cf8d4a 0xc6c1948c050ae6) (w 0x2c4c1f481a30b12 0x1a7435280cf006a 0x33e44d81fb100e 0x308406c80670025)) (q (w 0x304c1f4818f085a 0xd405081a3093a 0x35e05b81c30582 0xca455282d70581) (w 0xc1c0be897f04b2 0xd8c5bc40eb8166 0x2a9402f83ed0ce2 0x266409788d5033e))))) (q (q (q (q (w 0x162414f829d0652 0x52c096815102ba 0x1d9a092c031036e 0x4c01a827300ce) (w 0x67407580d912d6 0xd424e80d7031e 0x24e41354067824a 0x10cc0d8817d0026)) (q (w 0x19e092803500ce 0x53c054826502e1 0xb0421681a30026 0x2840188c13016e) (w 0x15c3cc87890e4a 0x2b140c788410ebe 0x49401a843100ce 0x23405280e08153))) (q (q (w 0x18e410080ec81af 0x1a94356897b033a 0x36a075c03103a2 0x6140738087044e) (w 0x53c25487e9009e 0x2dc01a82c10346 0x63c06c88410386 0xc40e880eb0e72)) (q (w 0x2e344e282a881db 0x15e2097c7210e4e 0x12a20a5c0b30d26 0xb0401a81a300ae) (w 0x21040a5867b047e 0xc40e88739031e 0x86c0f580ae82ab 0x2be0c780d90226)))) (q (q (q (w 0xd409681310c59 0x7440aa8013015e 0x2be07587390062 0x308c2b682e30ae5) (w 0x55604d81318576 0x58405286030bf1 0x4c218822503f6 0x27c01a83bf0a12)) (q (w 0x5540928c230ada 0x1c920b0c09b14f2 0x9fc342412f825e 0x4c33d812f0d06) (w 0x4b42848603006a 0x2fbc1df87390542 0x55415d8c230ada 0x4be04d8a7902c2))) (q (q (w 0xb3c42a851304c5 0x55634b8bcb0392 0x1ab20b0c50f0025 0x644336415582aa) (w 0x19b407b829c82cb 0x594357823d0346 0x1a9c35686a90d3a 0x59e13386ac81ef)) (q (w 0x4c0b3818d0cd5 0xc40e888990a26 0x2f1401e41678d2e 0x19ac09e8b5b0446) (w 0x18ac3758293006a 0x1a8434e81670d5e 0x1ab4354869701ee 0x22640f3893b0d4e))))))))) (q (q (q (q (q (q (q (q (w 0x1cb201ec03103a2 0xf2c0fa40f78592 0x59e3368513069e 0xea07bc2fb01ed) (w 0x19b40b380b7816e 0x3de07b801282cf 0x3dc0e481710d15 0x19ea0b5c013052e)) (q (w 0xd42cb805f01ba 0x32406f816b0ba2 0x3760b3866d0a26 0x81c08181ff14fd) (w 0x48400b83f70c1a 0x1cb439084e1023a 0x7ec4f987290e5e 0x91c0504017852e))) (q (q (w 0xfcc1f28abf0143 0x4c0e6801703d2 0x6742ce86390a26 0xa5c221840d031e) (w 0x5e06e866d02ce 0xd206fc15b0069 0x17c01a411d823e 0x18e0bf806280bf)) (q (w 0xd208fc19b0069 0x6dc01a4121836a 0x58e0bf816282b7 0xd20b7c1a10069) (w 0x6cc01a415982b2 0x17602e8034830b 0xd20c3c1950069 0xd9401a4189835e)))) (q (q (q (w 0x65e58b8034832b 0xd20cdca430069 0x2ddc01a419f967e 0x6be54080348343) (w 0xd201fc03f0069 0x2eb401a41b397b2 0x6de1088034836b 0xd20dfc5ab0069)) (q (w 0x45c01a41c19096 0x7364248034822f 0x1b6a0eac8610069 0x20ec01a41dd82fe) (w 0x7fe551803483cb 0xd2100c9eb0069 0x278401a415382a6 0x3160bf80c4840f))) (q (q (w 0xd2104c4350069 0xbbc01a42119402 0x86e2d48034842b 0xd2117c4630069) (w 0x8c01a4239851a 0x21604280348047 0x89211ec65f0069 0x35401a417f82fe)) (q (w 0x5760ae803481ab 0xd210cc2190069 0x88401a407b80f6 0x60e0c180348443) (w 0xd20e1c1c30069 0x2c9401a422596b6 0x5460a880348483 0xd2008c0110069))))) (q (q (q (q (w 0x5cc01a423f847e 0x90e125803482e7 0xd20c9c1930069 0x10ec01a412d825a) (w 0x91e3228034848b 0x4a01ac1250069 0x44c08c41258012 0x3c4070411981f6)) (q (w 0x1014000809100b6 0x6744b5805906aa 0x63c06c8113011e 0x18e40c780d90232) (w 0xb12000c4c3033a 0x1660ad812d0442 0x1b4a02dc557029d 0x7a40d2408f8012))) (q (q (w 0x3dc336409187e6 0x38601881d10012 0x552060c0730181 0x7240ce8639014e) (w 0x1a5c0608bcb059e 0x1ab406780aa814f 0x144c34f40ab9766 0x2ac5e581c902e2)) (q (w 0x1a5c35680a71766 0x2ae2838092814f 0x20a060c0a70136 0x29c0608507025e) (w 0x11600480448107 0x2f40c6802b0d05 0xae004808300da 0xac0d580270d05)))) (q (q (q (w 0x19410740a78106 0xcbc13b814d045a 0x2bec1138323066e 0x1df43ca876f160a) (w 0x4f43c487990f36 0x122c1f9846103da 0x5740a882f30ef2 0x27cc40386290062)) (q (w 0x267c0c7859d03f6 0x1904014802f0012 0x4940ce896b0316 0x784132805a805f) (w 0x43c4879902e2 0x29c0228029005e 0x62c0c7864101b2 0x49404184430062))) (q (q (w 0x10940e240018056 0x1f1456289390362 0x6092802b0002 0x1d7c02b80d702fd) (w 0x19c26187250f12 0x403980a9006a 0x60418009024a 0x4c052808d0675)) (q (w 0x144c0e1817f01ee 0x19b400b80330866 0x3da014c0830002 0x5c01984330a26) (w 0xae04180010cda 0x6a2017c15b023d 0x42c28980130122 0xa401581c901f6)))))) (q (q (q (q (q (w 0x67406c859d0c72 0x19b40198433031e 0x60418001002e 0x141c097809300d5) (w 0x279402840018002 0xb402a829500e2 0x27cc403818b0c82 0x7440ce896b03f6)) (q (w 0x49400480310002 0x2040648682802f 0x5c293838704f6 0x24018800103a2) (w 0x4241524017824a 0x238c086846f071e 0x1e6c0a381eb0466 0x1e643c9875f0efa))) (q (q (w 0x3ac05780590e4a 0x79c49d804b01da 0x494018800103a2 0x40b28017802e) (w 0x144c08d816a8053 0x19b40148001002e 0x2e0c0814029802e 0x194400d866d050e)) (q (w 0xc40e8818b0c52 0x1cb4393872908d2 0x400b80290e5e 0xb0c4dd8a3e8037) (w 0x86422084210a26 0x9bc3bf402b844a 0x543d087a3016e 0x28407d810b0056)))) (q (q (q (w 0x63c2ce80d90372 0xf4014803103a2 0x19b400d8001002e 0x4070401b802e) (w 0x42c017402b802e 0x36405080fb002a 0x40e8818f0b3a 0x40c23c40158062)) (q (w 0x89c1f682f7070e 0xc7c4ba86ad0d5e 0x1e8c5f88102805b 0xfb400a83870f42) (w 0xc7c4ba802d0cda 0x5c00080290036 0x2cc111402d8056 0xbe35685730d42))) (q (q (w 0x1dfc3d1826f0cd9 0x5c015802d0f42 0x19b201ec0010052 0xb4017803d002a) (w 0x74400d831f0056 0xa400b80310002 0x200ac0ab0003 0x5400080390a0e)) (q (w 0x5e283812e802b 0x2154000c001002a 0x6e0bd8000802b 0xf4400a80dd00d9) (w 0x1ec433685070002 0x4401d40298002 0x7c410640118ba2 0x8dc052826101a2))))) (q (q (q (q (w 0x7d402683bf0752 0xec0db821b133e 0x18ec46486030ca2 0x4400982d1066a) (w 0x17440c080cd006e 0x543d8857702ce 0x6c0e480290002 0x1fc283800107a2)) (q (w 0x2e82008c0010f62 0x9f452e887f0aba 0x2d7c2ea8485149a 0x12842a5805300e6) (w 0x1041f640158022 0xca411e85730c96 0xa742c4821d04c2 0x1a7424f815b053e))) (q (q (w 0x1a5c00880010aee 0x5635680150292 0xe9200dc8a10001 0x56000801b002a) (w 0x403984310069 0x82200dc0150022 0xca411a85130586 0x64c14f88bf0b12)) (q (w 0x7e2014c03102b6 0xae2898013011a 0xac3ad851302c1 0x127c38e876708fe) (w 0x400d80330052 0x8fa00ac0150022 0x56c0b982210382 0x44000801517fe)))) (q (q (q (w 0x54336801a802b 0x6c33687388037 0x4400b8001002a 0x1a64000c0310032) (w 0x78c1c385288023 0x7f439d873f06fa 0xffc0a58656802b 0xe3c0be8734802f)) (q (w 0x62c32081e303de 0x67431c818f01b2 0xdf400087450e32 0x6e0fe80010e76) (w 0x4c014c9230b75 0xa24009402b8296 0x4141bc402d8296 0x39c1c3808706fa))) (q (q (w 0x5b4009892307da 0x22ec21283cb02fa 0x439d873f10a2 0xef2017c01103fa) (w 0x400a40338002 0xa4421f8900802b 0xd623a8199024e 0x240fe81df002a)) (q (w 0x7f40ef8035005e 0x2a3c00d40158012 0xcc00a80010e7e 0xac33b401b802a) (w 0x42cf81fb13e6 0x5600a80330036 0x5600a80010e85 0x6e2058405098d))))))) (q (q (q (q (q (q (w 0xae0fe82891781 0xa2a017c0010e31 0x1ccc01582890146 0xbc0fe81250e76) (w 0x43d8818f01b2 0x5404f801514f2 0x415d86768057 0x5601580150067)) (q (w 0x1d0c2a181c904c5 0xae01780090002 0x1cda01ac00105ca 0x1d0c01687450b5e) (w 0x19dc00b802706fa 0x4008812503fa 0x19b400a4017806a 0x5600a8507002e))) (q (q (w 0x438c81c909a9 0x67431c8191002a 0x2400a8a87049a 0x4a408a820a802f) (w 0x139c11884150672 0x248c0a182db0996 0x1ccc39e898f09b2 0x7f435e873b0e8a)) (q (w 0x6c0f3893b12d6 0xbc0ce86390392 0x40048125002e 0x5e00a8a87049a) (w 0x1cf424685070055 0x5c00a80010e7e 0x7ca00dc09f002f 0x1cec1be81e3071e)))) (q (q (q (w 0x1cfc0fe87430cda 0x400a85a7002e 0x433b40178036 0x542be802a8037) (w 0xa9c2dd402b8002 0xdf414480db071e 0x63c0fd80d913e6 0x19b4009873b118a)) (q (w 0x169c0fe802b02fa 0x560008743002a 0x5600a8033002d 0x5e3ad81d308a1) (w 0xae40d3876f076d 0x1852015c67d002e 0x19dc2aa821b033e 0x5f4491402d8002))) (q (q (w 0x1874138813b0a86 0x1cec3a1842512c6 0x438c873f0e66 0x540168018805f) (w 0x6428a802f0022 0x142c00c402d802a 0x42016c02d002a 0xe3c1144011804e)) (q (w 0x439987370e76 0x43a180110a2a 0x600a8019024a 0x19f414c82b90edd) (w 0x400d4011802e 0x7ec4f9808a8003 0x415d802c802f 0x5dc00c40018036))))) (q (q (q (q (w 0x2a000c001002a 0x2005c153022e 0xd3400040158476 0x65429088ce8037) (w 0x9e0008aa704be 0x2016c1cf0001 0x57c000402f84d2 0xd606f80008067)) (q (w 0x201bc0b90001 0x2fc00040398186 0x10612a8000807b 0x2022c0b50001) (w 0x2ec000404b815a 0x1461368000809b 0x2029c0b10001 0x97c000405584b6))) (q (q (w 0x16609a800080af 0x202dc1590001 0x93c000406583b6 0x1ae13a800080cf) (w 0x2052036c2530001 0x28840004015802a 0x1ce0ca800080e3 0x203fc9f70001)) (q (w 0x269c000408184ba 0x22e0d080008107 0x2048c8fd0001 0x18240004093968a) (w 0xfe01f80008143 0x2051cbdb0001 0x6d400040a78366 0x2ae06380008153)))) (q (q (q (w 0x2056c1d50001 0x21d400040af8a72 0x2d631f80008163 0x205bc1dd0001) (w 0x129c00040b98196 0x2f60f280008177 0x205fc1ff0001 0x85c00040c1885e)) (q (w 0x31e11580008187 0x2064c6110001 0x81c00040cb92ca 0x3160628000819b) (w 0x2067c12b0001 0x137400040d1899a 0x3660b4800081af 0x206dc2bd0001))) (q (q (w 0x8bc00040dd842a 0x386264800081bf 0x2075c2390001 0x22400040238046) (w 0x3b65a580008113 0x2078caa70001 0x3540004085810a 0x3ce079800081ab)) (q (w 0x203dc07b0001 0x60c0004025804a 0x3ee3da800081ef 0xd02000c1230001) (w 0xf3c25b8ab7060a 0x28c0068121086e 0x15602a809f0a12 0x22a051c90f0115)))))) (q (q (q (q (q (w 0x27a039c0a300e6 0x2e9416c4103852e 0x1ce12c8072820b 0x2f3c100803f03ed) (w 0x14c080403f82b6 0x253406b4101808a 0x17c0004109817e 0x1eba085c15d01ba)) (q (w 0x3a2086c7850a76 0x3ea04bc09700be 0x405f805f00ba 0xd4084810a80bb) (w 0x4261d7873281d3 0x28605081cb0399 0x3ac06f81bd01e5 0x47c0cb81750422))) (q (q (w 0x44405080dd003e 0x405f80bd01e2 0x26945cf4001806a 0x1c030401f9332) (w 0x6140c480db035e 0x28401b80a90cee 0xd400481df0002 0x22434c400180e6)) (q (w 0x286066869880c3 0x29c3f28185053d 0x1a6401a815101b6 0x403080a101be) (w 0xde01b866a8003 0x407b80890409 0x248c0a040018d32 0x3b412384ec80c3)))) (q (q (q (w 0x26c01f40a180b2 0x26e06c866a807f 0x28404180c70171 0x1dfa041c0ed048e) (w 0xa041e38781090e 0x1a640448083014a 0xefc1f8831b024a 0x18a40fd860307da)) (q (w 0xa5c39c818b0ca2 0x35401f86988107 0x404d80730106 0x20e14b801680e7) (w 0x35434c8243007d 0x20ac04140a18002 0x1cc04d83870f62 0x27c0508009024a))) (q (q (w 0x4cc2f740018002 0x17c13c86c50bae 0x91407282df009e 0x272039c0390196) (w 0x1ec07180e500be 0x26ac28184aa8107 0x20c619806500ee 0x19603d807f01c6)) (q (w 0x1a603d808900d1 0x1b142f481450bad 0xa6014874280ef 0x44032807f81ee) (w 0x7ec4f9808f0182 0x2b6c05f80470e72 0x394043808500be 0x1ec00981bf01c6))))) (q (q (q (q (w 0x902008c0190002 0x8e04580f90046 0x6402580690051 0x8c39c81fb13e6) (w 0x4401c803d009a 0x1fc000807b0026 0x1ec00981fb13e6 0x13401187390032)) (q (w 0x40088039007a 0xf4026802301fa 0x4600080110072 0x28a011c0e90001) (w 0x191c011805f8072 0x2b2011c0110002 0x7a032c07b1606 0x1540c388cb0a56))) (q (q (w 0xbd403e8ae90686 0x1ec06a809f004e 0x403288cf0022 0x194c370401f8046) (w 0x2fa45ee888b17c2 0x189404f80cf1622 0x91c096824d0406 0xe4081808901da)) (q (w 0x9e00880230002 0x4c01c801f00e5 0x7e011800100f6 0x414130813d0101) (w 0xefc037821311b6 0xe1c1f883ed0636 0x7ec4038013002e 0x21c39c818b0ca2)))) (q (q (q (w 0x38c072804f013e 0x7c081800100f6 0x19da00bc0110046 0x400b804b004e) (w 0xaec01f86768003 0x44011800101aa 0x1d0a008c71f0003 0x1f3c018817700c2)) (q (w 0x1740ec824d0406 0x5e008807b0002 0xc412c805f02f1 0x7e01c80a500f6) (w 0x44000801702ee 0x16c5fe80e2802f 0x8e02b80110002 0x8c016800b01f5))) (q (q (w 0x5c0088001012e 0x40bb8011003e 0x19aa000c0010a16 0x2a5a005c6990192) (w 0x2e34c800b00ce 0x3c406b80cf0019 0x2e0058001044a 0x1a62006c06b0ced)) (q (w 0x2e000866d0016 0x1312008c0f70d31 0x5e09280a50322 0x7ec30180370989) (w 0x11c052812507a2 0x4401a800b0082 0x46000866d006a 0x7e067802f0fc9)))))))) (q (q (q (q (q (w 0x8e08080510175 0x37c053801f0535 0x40448225019e 0x2b0200fc0110d32) (w 0x8c0cd81970126 0x5c008803b00a6 0x6b41e881fb0c06 0x3a00bc00b003e)) (q (w 0x11400a80b1075a 0x19dc0d680a500a6 0xf440fd8603024a 0x4dc220400f835a) (w 0x66c0b780211472 0x5c0078005023a 0x440058001003e 0x1a6406680f6800b))) (q (q (w 0x19b40004005800a 0x141c0008515000a 0x33c01240058002 0x16410c80fe8017) (w 0x14026803d0002 0x1403d800a801f 0x34040400b8002 0x9402c800f0016)) (q (w 0x19b4002807b0002 0x14454b40018002 0xb4a002c0e10036 0x27cc33580050a0e) (w 0x1aa4415849303f6 0x1abc29b80310262 0x1a6400080090112 0x43c24f869c800b)))) (q (q (q (w 0x1abc29b80050d5a 0x1a6401880890032 0x35a002c001024a 0x41c0b1400b81ea) (w 0x3605b80d703ae 0x2a007c13d029d 0xbd2005c00501a2 0x35a008c0c50156)) (q (w 0x1e12006c00d0086 0x5614b8709021e 0x4005809102fd 0x38c072801d0062) (w 0x254006400b800a 0x38c07280310002 0x2da006c00b000a 0x3404e8b0300ea))) (q (q (w 0x7401880010016 0x2e00280e301ca 0x18c06880330185 0x38c072801d0002) (w 0x141c084400d800a 0x40068011009e 0x2c004800501ca 0x5c28a802a802f)) (q (w 0x2400880871606 0x394071801d00c6 0x2ffc55689f3000a 0x49400681ad0002) (w 0x12c33b400b8016 0x224006c0050016 0x190c09c80128023 0x10c417180310a12))))) (q (q (q (q (w 0x2fbc0388006802f 0x428380168037 0x2c01c80110096 0x2bc00d8005001a) (w 0x14005800d01da 0x3e407a8abe802f 0x2c0268039007a 0x964001401b800a)) (q (w 0x124619806d0a26 0x92407340038072 0xdcc18383e106be 0xe428980b30132) (w 0x76002800b0096 0xefc1f68387027d 0xc400980150502 0x127c0e38704802b))) (q (q (w 0xc00e8013002a 0xc405280010036 0xe4006801105c6 0x5c002800b0096) (w 0x5c05280148007 0x34001800117fe 0x1400580390022 0x14bc2d68972802b)) (q (w 0xec03880b3139a 0x26428980e70042 0x5c00180af002a 0xe4025801105c6) (w 0xe002800b001a 0x1639d821f0051 0x4a005c003013d 0x4336817d000a)))) (q (q (q (w 0x2c3a187010006 0x140018176800b 0x36001866c800b 0x14000803902fd) (w 0xde415c81568023 0x7841c785c513e6 0x25743f5810d011a 0x2404480130022)) (q (w 0xc4000866d0016 0x30ca00ac0050006 0x3a00bc00b0012 0x83414e80db0346) (w 0x1401880030002 0x87406980ee801f 0xbc00381bb053e 0x1dc00b8071001e))) (q (q (w 0x202c0bf803d009a 0x4c0008431033a 0x2d400882e3001a 0x1400580090112) (w 0x4f410e8078800f 0x22fc06d829b0346 0x244158003005e 0x1401880190226)) (q (w 0x14410686a50002 0x14001866d0cd6 0x5400340018016 0x400280310032) (w 0x0 0x0 0x0 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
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
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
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
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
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
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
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
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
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
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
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
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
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
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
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
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  intro h8 h12 h16 h95 h97 h103 h111 h112 h114 h123 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u76 := (R u12 Z565 12)
  have u80 := (R u16 Z777 16)
  have u15 := (R u16 (R u12 (R u8 Z782 8) 12) 16)
  have u14 := (R u16 (R u12 (R u8 Z788 8) 12) 16)
  have u32 := (R u16 (R u12 (R u8 Z794 8) 12) 16)
  have u48 := (R u16 (R u12 (R u8 Z795 8) 12) 16)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u59 := (R u123 Z3018 123)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u123 Z3253 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2546772 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1347,(R (R Z2538 u97 97) u114 114),Z3737⟩,⟨Z491,Z1541,Z2794,(R Z3953 u14 14)⟩,⟨(R u82 Z903 82),(R u98 Z1932 98),(R Z3016 u114 114),(R Z4035 u32 32)⟩,⟨Z1135,(R u123 Z2206 123),(R u63 Z3246 63),Z4129⟩⟩,⟨⟨(R u65 Z127 65),Z1398,(R Z2643 u119 119),Z3803⟩,⟨(R u16 (R u12 Z572 12) 16),(R u34 (R u1 Z1663 1) 34),Z2859,(R Z3971 u15 15)⟩,⟨Z966,(R u8 Z2018 8),(R Z3093 u59 59),Z4055⟩,⟨(R (R Z1181 u95 95) u119 119),Z2276,Z3349,Z4160⟩⟩,⟨⟨(R u65 Z231 65),Z1455,(R Z2699 u114 114),Z3858⟩,⟨Z659,Z1781,Z2922,Z3991⟩,⟨Z1027,Z2096,(R u63 Z3136 63),(R Z4076 u32 32)⟩,⟨Z1235,Z2335,Z3575,Z1235⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z1500,(R (R Z2750 u119 119) u125 125),Z3882⟩,⟨(R (R Z772 u80 80) u111 111),(R u98 Z1839 98),Z2966,Z4016⟩,⟨Z1070,(R u98 Z2157 98),Z3222,(R Z4109 u103 103)⟩,⟨Z1285,Z2380,Z3652,Z1285⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z1366 u59 59),(R u34 (R u18 Z2560 18) 34),Z3763⟩,⟨(R u12 Z515 12),Z1547,(R Z2804 u114 114),(R Z3958 u14 14)⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),(R u98 Z1943 98),(R u127 (R u123 Z3050 123) 127),Z4040⟩,⟨Z1150,Z2226,(R u63 Z3269 63),Z4141⟩⟩,⟨⟨Z139,Z1421,Z2656,Z3826⟩,⟨Z645,(R u34 (R Z1729 u2 2) 34),Z2883,(R Z3977 u15 15)⟩,⟨(R u18 Z974 18),(R u112 Z2054 112),(R u123 Z3101 123),Z4061⟩,⟨Z1189,Z2299,Z3495,Z4164⟩⟩,⟨⟨(R u65 Z238 65),Z1470,Z2719,Z3862⟩,⟨Z665,(R u34 Z1800 34),(R Z2935 u59 59),Z3996⟩,⟨Z1039,Z2109,(R u63 Z3140 63),Z4081⟩,⟨Z1248,(R u112 Z2357 112),Z3589,Z1248⟩⟩,⟨⟨(R u1 Z417 1),Z1527,Z2755,Z3886⟩,⟨(R (R Z776 u95 95) u111 111),Z1866,Z2977,Z4020⟩,⟨(R u18 Z1077 18),(R u98 Z2163 98),(R (R Z3226 u125 125) u128 128),(R Z4113 u103 103)⟩,⟨(R u18 Z1297 18),(R u112 Z2472 112),Z3684,(R u18 Z1297 18)⟩⟩⟩,⟨⟨⟨Z88,(R u123 Z1376 123),Z2598,Z3784⟩,⟨Z532,(R u63 Z1568 63),(R u63 Z2814 63),(R Z3962 u15 15)⟩,⟨Z934,Z1970,(R u127 (R u123 Z3057 123) 127),Z4046⟩,⟨Z1155,(R u12 Z2239 12),Z3327,Z4151⟩⟩,⟨⟨Z194,Z1438,Z2678,Z3830⟩,⟨Z650,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2901,Z3981⟩,⟨(R u82 Z1000 82),Z2067,Z3111,(R Z4065 u32 32)⟩,⟨Z1212,Z2309,Z3536,Z1212⟩⟩,⟨⟨(R u8 Z304 8),Z1479,Z2726,Z3873⟩,⟨(R Z718 u80 80),(R u34 Z1813 34),(R u123 Z2942 123),Z4006⟩,⟨Z1051,Z2117,Z3194,Z4095⟩,⟨Z1264,Z2362,Z3596,Z1264⟩⟩,⟨⟨(R u65 Z440 65),Z1532,Z2767,(R Z3943 u14 14)⟩,⟨(R u18 (R u1 Z840 1) 18),Z1898,Z2997,Z4026⟩,⟨(R u82 Z1107 82),Z2183,(R u63 Z3234 63),Z4119⟩,⟨(R u82 Z1323 82),(R (R u112 (R (R Z2486 u80 80) u111 111) 112) u128 128),Z3716,(R u82 Z1323 82)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u123 Z1387 123),(R Z2619 u59 59),Z3792⟩,⟨Z556,(R (R Z1654 u95 95) u128 128),(R u63 Z2821 63),(R (R Z3966 u15 15) u32 32)⟩,⟨Z950,Z1984,(R u123 Z3068 123),(R Z4050 u32 32)⟩,⟨Z1167,(R u112 Z2255 112),Z3335,Z4156⟩⟩,⟨⟨(R u1 Z213 1),(R Z1446 u76 76),Z2692,Z3837⟩,⟨Z654,Z1763,(R (R Z2909 u119 119) u128 128),Z3985⟩,⟨(R u82 Z1011 82),Z2080,(R u63 Z3126 63),(R Z4071 u32 32)⟩,⟨Z1223,(R (R Z2325 u111 111) u125 125),Z3542,Z1223⟩⟩,⟨⟨Z316,(R (R Z1495 u95 95) u125 125),Z2745,Z3877⟩,⟨Z722,(R u98 Z1828 98),(R u123 Z2954 123),Z4011⟩,⟨Z1063,(R u98 Z2145 98),Z3200,(R Z4103 u103 103)⟩,⟨Z1274,(R u112 Z2368 112),Z3632,Z1274⟩⟩,⟨⟨(R u65 Z449 65),Z1536,Z2783,(R Z3947 u14 14)⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 Z1906 34),Z3010,Z4031⟩,⟨(R u82 Z1115 82),(R Z2195 u59 59),(R u63 Z3239 63),Z4123⟩,⟨(R u82 Z1331 82),Z2512,Z3722,(R u82 Z1331 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1349,(R (R Z2539 u97 97) u114 114),Z3739⟩,⟨Z492,Z1542,Z2795,(R Z3955 u14 14)⟩,⟨(R u82 Z906 82),(R u98 Z1936 98),(R Z3017 u114 114),Z4036⟩,⟨Z1140,(R u123 Z2212 123),(R u63 (R Z3247 u59 59) 63),Z4130⟩⟩,⟨⟨(R u65 Z128 65),(R u12 Z1402 12),Z2647,Z3805⟩,⟨(R u16 (R u12 Z584 12) 16),(R u34 (R u1 Z1666 1) 34),Z2871,(R Z3973 u15 15)⟩,⟨Z967,(R u8 Z2021 8),(R Z3094 u59 59),Z4057⟩,⟨Z1182,Z2281,Z3488,Z4161⟩⟩,⟨⟨(R u65 Z232 65),Z1464,Z2700,Z3859⟩,⟨Z660,(R (R Z1794 u97 97) u103 103),Z2929,(R Z3993 u103 103)⟩,⟨Z1032,Z2097,(R u63 Z3137 63),(R Z4077 u32 32)⟩,⟨Z1236,Z2337,Z3577,Z1236⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z1507,(R Z2751 u125 125),Z3883⟩,⟨(R (R (R Z773 u80 80) u95 95) u111 111),(R u98 Z1840 98),Z2968,Z4017⟩,⟨Z1072,(R u98 Z2158 98),Z3223,(R Z4110 u103 103)⟩,⟨Z1286,(R u63 Z2394 63),Z3680,Z1286⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z1367 u59 59),(R u34 (R u18 Z2561 18) 34),Z3765⟩,⟨(R u12 Z516 12),Z1551,(R Z2805 u114 114),(R Z3959 u14 14)⟩,⟨Z917,(R u98 Z1944 98),(R u127 (R u123 Z3051 123) 127),Z4042⟩,⟨Z1151,(R u12 Z2227 12),Z3317,Z4145⟩⟩,⟨⟨(R u12 (R u8 Z146 8) 12),Z1425,Z2664,Z3827⟩,⟨Z646,(R u98 Z1735 98),Z2884,(R Z3978 u15 15)⟩,⟨(R u18 Z981 18),(R (R Z2060 u72 72) u103 103),(R u123 Z3105 123),Z4062⟩,⟨(R u8 Z1192 8),Z2300,Z3496,Z4165⟩⟩,⟨⟨(R u65 Z239 65),Z1471,Z2721,Z3864⟩,⟨Z666,(R u34 Z1801 34),(R Z2938 u59 59),Z3997⟩,⟨Z1043,(R Z2112 u97 97),Z3177,Z4083⟩,⟨Z1251,(R u112 Z2358 112),Z3591,Z1251⟩⟩,⟨⟨(R u1 Z424 1),Z1528,Z2756,(R (R Z3940 u14 14) u15 15)⟩,⟨(R u18 (R u1 Z833 1) 18),Z1867,Z2978,(R Z4022 u103 103)⟩,⟨(R u18 Z1081 18),Z2170,(R (R Z3227 u125 125) u128 128),Z4114⟩,⟨(R u18 Z1299 18),(R (R u112 (R Z2482 u111 111) 112) u128 128),Z3686,(R u18 Z1299 18)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u123 Z1377 123),Z2604,Z3787⟩,⟨Z550,(R u63 Z1571 63),(R u63 Z2815 63),(R Z3963 u15 15)⟩,⟨Z935,Z1979,(R u127 (R u123 Z3061 123) 127),Z4047⟩,⟨Z1156,(R u12 Z2243 12),Z3328,Z4153⟩⟩,⟨⟨(R u1 Z205 1),(R Z1443 u76 76),Z2679,Z3832⟩,⟨Z651,Z1746,Z2904,Z3982⟩,⟨(R u82 Z1007 82),Z2070,Z3113,(R (R Z4067 u32 32) u103 103)⟩,⟨Z1213,Z2311,Z3538,Z1213⟩⟩,⟨⟨(R u8 Z306 8),Z1481,Z2732,Z3874⟩,⟨(R Z719 u80 80),Z1824,Z2946,Z4008⟩,⟨Z1052,(R u34 Z2119 34),Z3196,Z4097⟩,⟨Z1267,Z2363,Z3604,Z1267⟩⟩,⟨⟨(R u65 Z443 65),Z1533,Z2768,(R Z3944 u14 14)⟩,⟨(R u82 (R u65 Z859 65) 82),(R (R Z1900 u97 97) u103 103),Z2998,Z4028⟩,⟨(R u82 Z1109 82),Z2185,(R u63 Z3235 63),Z4120⟩,⟨(R u82 Z1325 82),Z2488,Z3718,(R u82 Z1325 82)⟩⟩⟩,⟨⟨⟨Z113,(R Z1388 u95 95),(R Z2620 u59 59),Z3794⟩,⟨Z557,(R (R (R Z1655 u80 80) u95 95) u128 128),(R u63 Z2823 63),(R Z3967 u15 15)⟩,⟨Z960,Z2011,Z3071,Z4051⟩,⟨(R (R Z1177 u95 95) u119 119),(R u112 Z2261 112),Z3337,Z4157⟩⟩,⟨⟨(R u65 Z221 65),Z1447,(R Z2695 u114 114),Z3840⟩,⟨Z656,Z1764,(R (R Z2910 u119 119) u128 128),Z3986⟩,⟨Z1021,Z2083,(R u63 Z3127 63),(R Z4073 u32 32)⟩,⟨Z1226,(R (R Z2326 u111 111) u125 125),Z3543,Z1226⟩⟩,⟨⟨Z319,(R (R Z1496 u95 95) u125 125),(R (R Z2747 u119 119) u125 125),Z3878⟩,⟨(R Z723 u80 80),(R u98 Z1836 98),Z2958,Z4012⟩,⟨Z1064,(R u98 Z2148 98),Z3201,(R Z4104 u103 103)⟩,⟨Z1280,(R u112 Z2369 112),Z3635,Z1280⟩⟩,⟨⟨(R u65 Z450 65),Z1538,Z2787,(R (R Z3949 u14 14) u103 103)⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z1916 34),(R Z3012 u114 114),Z4032⟩,⟨(R u82 Z1119 82),(R Z2196 u59 59),(R u63 Z3240 63),Z4125⟩,⟨(R u82 Z1332 82),Z2513,Z3724,(R u82 Z1332 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z1363 u59 59),(R u34 (R u18 Z2551 18) 34),Z3745⟩,⟨(R (R Z509 u66 66) u76 76),Z1545,Z2799,(R Z3956 u14 14)⟩,⟨(R u82 Z907 82),(R u98 Z1937 98),(R u127 (R u123 Z3045 123) 127),(R Z4038 u103 103)⟩,⟨Z1141,(R Z2218 u111 111),(R u63 Z3265 63),Z4131⟩⟩,⟨⟨(R u65 Z129 65),Z1403,Z2652,Z3806⟩,⟨Z618,(R u34 (R u1 Z1668 1) 34),Z2880,(R Z3975 u15 15)⟩,⟨Z970,(R u8 Z2030 8),(R Z3096 u59 59),Z4059⟩,⟨(R u8 Z1185 8),Z2289,Z3489,Z4162⟩⟩,⟨⟨(R u65 Z233 65),Z1465,Z2707,Z3860⟩,⟨Z663,(R (R Z1795 u97 97) u103 103),(R Z2933 u59 59),(R Z3994 u103 103)⟩,⟨Z1037,Z2102,(R u63 Z3138 63),(R Z4078 u32 32)⟩,⟨Z1242,(R (R Z2351 u14 14) u48 48),Z3578,Z1242⟩⟩,⟨⟨(R u16 (R u8 Z361 8) 16),Z1509,(R (R Z2752 u119 119) u125 125),Z3884⟩,⟨(R (R (R Z774 u80 80) u95 95) u111 111),Z1852,Z2969,Z4018⟩,⟨Z1074,(R u98 Z2160 98),(R (R Z3224 u125 125) u128 128),(R Z4111 u103 103)⟩,⟨Z1288,(R u63 Z2396 63),Z3682,Z1288⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1370,Z2594,Z3773⟩,⟨(R u12 Z522 12),Z1552,(R u63 Z2808 63),(R Z3960 u14 14)⟩,⟨Z922,(R u98 Z1948 98),(R u127 (R u123 Z3055 123) 127),Z4044⟩,⟨Z1153,Z2231,Z3318,Z4147⟩⟩,⟨⟨(R u12 (R u8 Z159 8) 12),Z1427,Z2665,Z3828⟩,⟨Z647,(R u98 Z1736 98),Z2897,(R Z3979 u15 15)⟩,⟨(R u82 Z997 82),Z2064,(R u123 Z3106 123),Z4063⟩,⟨(R u8 Z1201 8),Z2302,Z3521,Z4166⟩⟩,⟨⟨(R (R Z296 u66 66) u72 72),Z1473,Z2722,Z3866⟩,⟨Z669,(R u34 Z1802 34),(R u123 Z2940 123),Z3998⟩,⟨Z1046,(R Z2114 u97 97),Z3188,Z4091⟩,⟨Z1254,(R u112 Z2359 112),Z3593,Z1254⟩⟩,⟨⟨(R u65 Z434 65),Z1529,Z2757,(R Z3941 u14 14)⟩,⟨(R u18 (R u1 Z836 1) 18),Z1868,Z2990,Z4023⟩,⟨(R u18 Z1087 18),Z2171,(R Z3229 u128 128),Z4116⟩,⟨(R u82 Z1316 82),(R (R u112 (R (R Z2484 u80 80) u111 111) 112) u128 128),Z3688,(R u82 Z1316 82)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u123 Z1382 123),(R Z2615 u59 59),Z3789⟩,⟨Z551,Z1643,(R u63 Z2817 63),(R Z3964 u15 15)⟩,⟨Z937,Z1982,(R u127 (R u123 Z3062 123) 127),Z4048⟩,⟨Z1158,(R u112 Z2250 112),Z3331,Z4154⟩⟩,⟨⟨(R u1 Z206 1),(R Z1444 u76 76),Z2680,Z3833⟩,⟨Z652,Z1751,(R (R Z2906 u119 119) u128 128),Z3983⟩,⟨(R u82 Z1008 82),Z2076,(R Z3123 u128 128),(R Z4068 u32 32)⟩,⟨Z1215,(R (R Z2323 u111 111) u125 125),Z3539,Z1215⟩⟩,⟨⟨(R u8 Z307 8),Z1490,Z2733,Z3875⟩,⟨(R Z720 u80 80),(R u98 Z1826 98),(R u123 Z2952 123),Z4009⟩,⟨Z1053,(R u34 Z2122 34),Z3198,Z4099⟩,⟨Z1268,Z2365,Z3613,Z1268⟩⟩,⟨⟨(R u65 Z446 65),Z1534,Z2781,(R Z3945 u14 14)⟩,⟨(R u82 (R u65 Z862 65) 82),(R (R Z1901 u97 97) u103 103),Z3003,Z4029⟩,⟨(R u82 Z1113 82),(R Z2191 u59 59),(R u63 Z3236 63),Z4121⟩,⟨(R u82 Z1328 82),Z2499,Z3719,(R u82 Z1328 82)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1394,(R u123 Z2629 123),Z3800⟩,⟨(R Z562 u76 76),(R (R (R Z1656 u80 80) u95 95) u128 128),(R u63 Z2824 63),(R (R Z3969 u15 15) u103 103)⟩,⟨Z961,(R u8 Z2015 8),Z3086,(R Z4053 u103 103)⟩,⟨(R (R Z1179 u95 95) u119 119),(R u112 Z2266 112),Z3339,Z4158⟩⟩,⟨⟨(R u65 Z225 65),Z1452,(R Z2696 u114 114),Z3849⟩,⟨Z657,Z1765,(R Z2911 u128 128),(R Z3987 u32 32)⟩,⟨Z1023,Z2086,(R u63 Z3128 63),(R Z4074 u32 32)⟩,⟨(R Z1231 u72 72),(R (R Z2328 u111 111) u125 125),Z3572,(R Z1231 u72 72)⟩⟩,⟨⟨Z340,(R (R Z1497 u95 95) u125 125),(R (R Z2748 u119 119) u125 125),Z3880⟩,⟨Z761,(R u98 Z1837 98),(R Z2963 u125 125),Z4013⟩,⟨Z1065,(R u98 Z2151 98),Z3220,(R Z4106 u103 103)⟩,⟨Z1282,(R u112 Z2370 112),Z3639,Z1282⟩⟩,⟨⟨(R u65 Z452 65),Z1539,Z2788,(R Z3950 u14 14)⟩,⟨(R u82 Z901 82),(R u34 Z1917 34),(R Z3013 u114 114),Z4033⟩,⟨(R u82 Z1120 82),(R u123 Z2199 123),(R u63 Z3244 63),Z4127⟩,⟨Z1341,Z2525,Z3733,Z1341⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z1364 u59 59),(R u34 (R u18 Z2557 18) 34),Z3756⟩,⟨Z512,Z1546,(R Z2802 u114 114),(R Z3957 u14 14)⟩,⟨(R u82 Z910 82),(R u98 Z1942 98),(R u127 (R u123 Z3049 123) 127),Z4039⟩,⟨Z1146,Z2223,(R u63 Z3266 63),Z4132⟩⟩,⟨⟨(R u65 Z130 65),(R u12 Z1404 12),Z2655,Z3808⟩,⟨Z637,(R u34 (R u1 Z1669 1) 34),Z2881,(R Z3976 u15 15)⟩,⟨(R u18 Z971 18),(R u112 Z2051 112),(R u123 Z3100 123),Z4060⟩,⟨(R u8 Z1188 8),Z2297,Z3491,Z4163⟩⟩,⟨⟨(R u65 Z237 65),Z1469,Z2718,Z3861⟩,⟨Z664,Z1799,(R Z2934 u59 59),Z3995⟩,⟨Z1038,Z2103,(R u63 Z3139 63),(R Z4079 u103 103)⟩,⟨Z1247,(R u112 Z2356 112),Z3579,Z1247⟩⟩,⟨⟨Z406,(R (R Z1521 u14 14) u32 32),Z2753,Z3885⟩,⟨(R (R (R Z775 u80 80) u95 95) u111 111),Z1854,Z2972,(R Z4019 u32 32)⟩,⟨Z1076,(R u98 Z2161 98),(R (R Z3225 u125 125) u128 128),(R Z4112 u103 103)⟩,⟨(R u18 Z1293 18),(R u63 Z2399 63),Z3683,(R u18 Z1293 18)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R u123 Z1371 123),Z2597,Z3774⟩,⟨Z528,(R u63 Z1566 63),(R u63 Z2811 63),(R Z3961 u15 15)⟩,⟨Z926,(R u98 Z1949 98),(R u127 (R u123 Z3056 123) 127),Z4045⟩,⟨Z1154,(R u12 Z2233 12),Z3325,Z4149⟩⟩,⟨⟨(R (R (R Z193 u66 66) u72 72) u76 76),Z1433,Z2670,Z3829⟩,⟨Z648,(R u98 Z1739 98),Z2898,(R Z3980 u15 15)⟩,⟨(R u82 Z998 82),Z2065,(R u123 Z3107 123),Z4064⟩,⟨Z1210,Z2307,Z3524,Z4167⟩⟩,⟨⟨Z300,Z1478,Z2724,Z3868⟩,⟨Z707,(R u34 Z1810 34),(R u123 Z2941 123),Z4005⟩,⟨Z1048,(R Z2115 u97 97),Z3190,Z4093⟩,⟨Z1262,Z2361,Z3594,Z1262⟩⟩,⟨⟨(R u65 Z437 65),Z1530,Z2762,(R Z3942 u14 14)⟩,⟨(R u18 (R u1 Z838 1) 18),Z1886,Z2992,Z4024⟩,⟨(R u82 Z1103 82),Z2177,(R u63 Z3232 63),Z4118⟩,⟨(R u82 Z1319 82),(R (R u112 (R (R Z2485 u80 80) u111 111) 112) u128 128),Z3704,(R u82 Z1319 82)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u123 Z1383 123),(R Z2616 u59 59),Z3791⟩,⟨Z555,(R (R Z1653 u80 80) u95 95),(R u63 Z2820 63),(R Z3965 u15 15)⟩,⟨Z948,Z1983,(R u127 (R u123 Z3063 123) 127),Z4049⟩,⟨Z1161,(R u112 Z2254 112),Z3333,Z4155⟩⟩,⟨⟨(R u1 Z211 1),(R Z1445 u76 76),Z2691,Z3835⟩,⟨Z653,Z1752,(R (R Z2907 u119 119) u128 128),Z3984⟩,⟨(R u82 Z1009 82),Z2077,(R u63 Z3125 63),(R Z4069 u32 32)⟩,⟨Z1217,(R Z2324 u111 111),Z3540,Z1217⟩⟩,⟨⟨(R u8 Z310 8),(R Z1494 u95 95),Z2736,Z3876⟩,⟨(R Z721 u80 80),(R u98 Z1827 98),(R u123 Z2953 123),Z4010⟩,⟨Z1058,(R u34 Z2131 34),Z3199,Z4101⟩,⟨Z1273,(R u112 Z2367 112),Z3620,Z1273⟩⟩,⟨⟨(R u65 Z447 65),Z1535,Z2782,(R (R Z3946 u14 14) u32 32)⟩,⟨(R u82 (R u65 Z864 65) 82),Z1905,Z3004,Z4030⟩,⟨(R u82 Z1114 82),(R Z2193 u59 59),(R u63 Z3238 63),Z4122⟩,⟨(R u82 Z1329 82),Z2511,Z3721,(R u82 Z1329 82)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u12 Z1397 12),(R u123 Z2635 123),Z3801⟩,⟨(R u16 (R u12 Z571 12) 16),(R (R (R Z1657 u80 80) u95 95) u128 128),(R u63 Z2826 63),(R Z3970 u15 15)⟩,⟨Z962,Z2017,(R Z3092 u59 59),Z4054⟩,⟨(R (R Z1180 u95 95) u119 119),(R Z2273 u76 76),Z3341,Z4159⟩⟩,⟨⟨(R u65 Z227 65),Z1453,(R Z2697 u114 114),Z3854⟩,⟨Z658,Z1766,Z2912,(R Z3988 u32 32)⟩,⟨Z1025,Z2091,(R u63 Z3135 63),(R Z4075 u32 32)⟩,⟨(R Z1234 u72 72),Z2329,Z3574,(R Z1234 u72 72)⟩⟩,⟨⟨Z343,(R (R Z1499 u95 95) u125 125),(R Z2749 u119 119),Z3881⟩,⟨(R (R Z771 u80 80) u95 95),(R u98 Z1838 98),Z2965,Z4014⟩,⟨Z1069,(R u98 Z2154 98),Z3221,(R Z4108 u103 103)⟩,⟨Z1283,(R u112 Z2371 112),Z3641,Z1283⟩⟩,⟨⟨Z455,Z1540,Z2793,(R Z3951 u14 14)⟩,⟨(R u82 Z902 82),(R u34 Z1922 34),(R Z3015 u114 114),Z4034⟩,⟨Z1129,(R u123 Z2204 123),(R u63 Z3245 63),Z4128⟩,⟨Z1344,(R (R Z2537 u97 97) u114 114),Z3735,Z1344⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
